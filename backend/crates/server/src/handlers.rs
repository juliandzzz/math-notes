//! HTTP API handlers.

use std::collections::HashMap;
use std::net::SocketAddr;
use std::sync::Arc;

use axum::Json;
use axum::extract::{ConnectInfo, Path, Query, Request, State};
use axum::http::{HeaderMap, HeaderValue, StatusCode, header};
use axum::response::{IntoResponse, Response};
use notes_core::api::{
    ApiErrorBody, BookManifest, HealthResponse, LeanLabelResponse, LeanModulesResponse,
    ReloadResponse, SearchLeanStatus, SearchResponse,
};
use notes_core::search::{DEFAULT_SEARCH_LIMIT, SearchError, SearchParams};
use notes_core::slug::{normalize_slug, validate_label, validate_relative_path};
use tower::ServiceExt;
use tower_http::services::ServeFile;

use crate::state::{Config, SharedState, SiteState, StateError};

/// JSON error returned by every API failure.
#[derive(Debug)]
pub struct ApiError {
    status: StatusCode,
    code: &'static str,
    message: String,
}

impl ApiError {
    fn new(status: StatusCode, code: &'static str, message: impl Into<String>) -> Self {
        Self {
            status,
            code,
            message: message.into(),
        }
    }

    pub(crate) fn bad_request(code: &'static str, message: impl Into<String>) -> Self {
        Self::new(StatusCode::BAD_REQUEST, code, message)
    }

    pub(crate) fn not_found(message: impl Into<String>) -> Self {
        Self::new(StatusCode::NOT_FOUND, "not_found", message)
    }

    pub(crate) fn forbidden(message: impl Into<String>) -> Self {
        Self::new(StatusCode::FORBIDDEN, "forbidden", message)
    }

    pub(crate) fn internal(message: impl Into<String>) -> Self {
        Self::new(StatusCode::INTERNAL_SERVER_ERROR, "internal_error", message)
    }

    fn from_state(error: StateError) -> Self {
        match error {
            StateError::PageNotFound(slug) => Self::not_found(format!("page `{slug}` not found")),
            StateError::RefNotFound(label) => Self::not_found(format!("label `{label}` not found")),
            StateError::BlueprintNotFound(part) => {
                Self::not_found(format!("blueprint for part `{part}` not found"))
            }
            other => {
                tracing::error!(error = %other, "request failed");
                Self::internal(other.to_string())
            }
        }
    }
}

impl IntoResponse for ApiError {
    fn into_response(self) -> Response {
        (
            self.status,
            Json(ApiErrorBody {
                error: self.code.to_string(),
                message: self.message,
            }),
        )
            .into_response()
    }
}

/// `GET /api/health`.
pub async fn health(State(state): State<SharedState>) -> Json<HealthResponse> {
    let site = state.load_full();
    Json(HealthResponse {
        ok: true,
        pages: site.manifest.stats.pages,
        labels: site.manifest.stats.labels,
        lean_decls: site.manifest.stats.lean_decls,
        lean_modules: site.manifest.stats.lean_modules,
        build_id: site.build_id().to_string(),
    })
}

/// `GET /api/manifest`.
pub async fn manifest(State(state): State<SharedState>) -> Json<BookManifest> {
    Json(state.load_full().manifest.clone())
}

/// `GET /api/page/{*slug}`.
///
/// The builder already wrote this page in its wire format, so the handler returns the file
/// bytes unchanged instead of parsing and re-serializing them.
pub async fn page(
    State(state): State<SharedState>,
    Path(slug): Path<String>,
) -> Result<Response, ApiError> {
    let slug = normalize_slug(&slug)
        .map_err(|error| ApiError::bad_request("invalid_slug", error.to_string()))?;
    let site = state.load_full();
    let bytes = site.page(&slug).await.map_err(ApiError::from_state)?;
    Ok((
        [(header::CONTENT_TYPE, "application/json; charset=utf-8")],
        bytes,
    )
        .into_response())
}

/// `GET /api/page-html/{*slug}` — the pre-rendered article body as `text/html`.
pub async fn page_html(
    State(state): State<SharedState>,
    Path(slug): Path<String>,
) -> Result<Response, ApiError> {
    let slug = normalize_slug(&slug)
        .map_err(|error| ApiError::bad_request("invalid_slug", error.to_string()))?;
    let site = state.load_full();
    let bytes = site.page_html(&slug).await.map_err(ApiError::from_state)?;
    Ok(([(header::CONTENT_TYPE, "text/html; charset=utf-8")], bytes).into_response())
}

/// `GET /api/ref/{label}`.
pub async fn reference(
    State(state): State<SharedState>,
    Path(label): Path<String>,
) -> Result<Response, ApiError> {
    validate_label(&label)
        .map_err(|error| ApiError::bad_request("invalid_label", error.to_string()))?;
    let site = state.load_full();
    let bytes = site.ref_bytes(&label).await.map_err(ApiError::from_state)?;
    Ok((
        [(header::CONTENT_TYPE, "application/json; charset=utf-8")],
        bytes,
    )
        .into_response())
}

/// `GET /api/search`.
pub async fn search(
    State(state): State<SharedState>,
    Query(params): Query<HashMap<String, String>>,
) -> Result<Json<SearchResponse>, ApiError> {
    let site = state.load_full();
    let query = params.get("q").map(String::as_str).unwrap_or_default();
    let limit = match params.get("limit").map(String::as_str) {
        None | Some("") => DEFAULT_SEARCH_LIMIT,
        Some(raw) => raw.parse::<usize>().map_err(|_| {
            ApiError::bad_request("invalid_limit", "`limit` must be a positive integer")
        })?,
    };
    let status = match params.get("status").map(String::as_str) {
        None | Some("") => None,
        Some(raw) => Some(SearchLeanStatus::from_code(raw).ok_or_else(|| {
            ApiError::bad_request(
                "invalid_status",
                "`status` must be one of verified, stated, none",
            )
        })?),
    };
    let part = params
        .get("part")
        .map(String::as_str)
        .filter(|part| !part.is_empty())
        .map(|part| {
            site.manifest
                .parts
                .iter()
                .find(|candidate| candidate.id == part || candidate.number == part)
                .map_or(part, |candidate| candidate.id.as_str())
        });
    let response = site
        .search
        .search(&SearchParams {
            query,
            kind: params.get("kind").map(String::as_str),
            part,
            status,
            limit,
        })
        .map_err(|error| match error {
            SearchError::Query(message) => ApiError::bad_request("invalid_query", message),
            other => ApiError::internal(other.to_string()),
        })?;
    Ok(Json(response))
}

/// Maps a state lookup failure onto the response the client sees.
fn lean_not_found(error: StateError) -> ApiError {
    match error {
        StateError::ModuleNotFound(module) => {
            ApiError::not_found(format!("Lean module `{module}` not found"))
        }
        StateError::DeclNotFound(decl) => {
            ApiError::not_found(format!("Lean declaration `{decl}` not found"))
        }
        StateError::RegionNotFound(region) => {
            ApiError::not_found(format!("Lean region `{region}` not found"))
        }
        other => ApiError::internal(other.to_string()),
    }
}

/// `GET /api/lean/modules`.
///
/// Only names and counts are needed by the listing; shipping every declaration summary
/// made this response ~2 MB, so the per-module declaration lists are dropped here.
pub async fn lean_modules(State(state): State<SharedState>) -> Json<LeanModulesResponse> {
    let site = state.load_full();
    Json(LeanModulesResponse {
        modules: site.lean_modules.clone(),
    })
}

/// `GET /api/lean/module/{module}`.
pub async fn lean_module(
    State(state): State<SharedState>,
    Path(module): Path<String>,
) -> Result<Response, ApiError> {
    validate_identifier(&module)?;
    let site = state.load_full();
    // The builder already wrote this module without its tactic states, which are served
    // separately so the module view can paint before they arrive.
    let bytes = site
        .lean_module_bytes(&module)
        .await
        .map_err(lean_not_found)?;
    Ok((
        [(header::CONTENT_TYPE, "application/json; charset=utf-8")],
        bytes,
    )
        .into_response())
}

/// `GET /api/lean/module/{module}/tactics`.
pub async fn lean_tactics(
    State(state): State<SharedState>,
    Path(module): Path<String>,
) -> Result<Response, ApiError> {
    validate_identifier(&module)?;
    let site = state.load_full();
    let bytes = site
        .lean_tactics_bytes(&module)
        .await
        .map_err(lean_not_found)?;
    Ok((
        [(header::CONTENT_TYPE, "application/json; charset=utf-8")],
        bytes,
    )
        .into_response())
}

/// `GET /api/lean/decl/{decl}`.
///
/// The builder already wrote this response, including the book targets of the declaration,
/// so the handler streams the file instead of assembling it from a parsed module.
pub async fn lean_decl(
    State(state): State<SharedState>,
    Path(name): Path<String>,
) -> Result<Response, ApiError> {
    validate_identifier(&name)?;
    let site = state.load_full();
    let bytes = site.lean_decl_bytes(&name).await.map_err(lean_not_found)?;
    Ok((
        [(header::CONTENT_TYPE, "application/json; charset=utf-8")],
        bytes,
    )
        .into_response())
}

/// `GET /api/lean/label/{label}`.
pub async fn lean_label(
    State(state): State<SharedState>,
    Path(label): Path<String>,
) -> Result<Json<LeanLabelResponse>, ApiError> {
    validate_label(&label)
        .map_err(|error| ApiError::bad_request("invalid_label", error.to_string()))?;
    let site = state.load_full();
    let names = site
        .label_decls
        .get(&label)
        .ok_or_else(|| ApiError::not_found(format!("label `{label}` has no Lean declarations")))?;
    // A label response embeds a handful of declarations, so it is assembled from their
    // pre-rendered files rather than from a parsed module; every read is a few kilobytes.
    let mut decls = Vec::with_capacity(names.len());
    for name in names {
        decls.push(site.lean_decl(name).await.map_err(lean_not_found)?);
    }
    Ok(Json(LeanLabelResponse { label, decls }))
}

/// `GET /api/lean/region?path=...&region=...`.
pub async fn lean_region(
    State(state): State<SharedState>,
    Query(params): Query<HashMap<String, String>>,
) -> Result<Response, ApiError> {
    let path = params
        .get("path")
        .filter(|value| !value.is_empty())
        .ok_or_else(|| ApiError::bad_request("invalid_region", "`path` is required"))?;
    let region = params
        .get("region")
        .filter(|value| !value.is_empty())
        .ok_or_else(|| ApiError::bad_request("invalid_region", "`region` is required"))?;
    if path.len() > 1024 || region.len() > 256 {
        return Err(ApiError::bad_request(
            "invalid_region",
            "region key is too long",
        ));
    }
    let site = state.load_full();
    let key = format!("{path}#{region}");
    let bytes = site.lean_region_bytes(&key).await.map_err(lean_not_found)?;
    Ok((
        [(header::CONTENT_TYPE, "application/json; charset=utf-8")],
        bytes,
    )
        .into_response())
}

/// `GET /api/blueprint?part=...`.
///
/// Nodes and edges are always scoped to one part: the full graph is 1.2 MB and the page
/// renders a single part at a time. The book-wide `summary` and the `by_part` index ride
/// along with every response so the reader can show overall coverage and switch parts
/// without another round trip.
pub async fn blueprint(
    State(state): State<SharedState>,
    Query(params): Query<HashMap<String, String>>,
) -> Result<Response, ApiError> {
    let site = state.load_full();
    let Some(part) = params.get("part").filter(|part| !part.is_empty()) else {
        return Err(ApiError::bad_request(
            "missing_part",
            "the `part` query parameter is required",
        ));
    };
    let part_id = if part == "preface" {
        "preface".to_string()
    } else {
        site.manifest
            .parts
            .iter()
            .find(|candidate| candidate.id == part.as_str() || candidate.number == part.as_str())
            .map(|candidate| candidate.id.clone())
            .ok_or_else(|| ApiError::not_found(format!("part `{part}` not found")))?
    };
    let bytes = site
        .blueprint_bytes(&part_id)
        .await
        .map_err(ApiError::from_state)?;
    Ok((
        [(header::CONTENT_TYPE, "application/json; charset=utf-8")],
        bytes,
    )
        .into_response())
}

const PROXY_HEADERS: &[&str] = &[
    "cf-connecting-ip",
    "cf-ray",
    "cf-visitor",
    "cf-worker",
    "forwarded",
    "true-client-ip",
    "via",
    "x-forwarded-for",
    "x-forwarded-host",
    "x-forwarded-proto",
    "x-real-ip",
];

fn has_proxy_headers(headers: &HeaderMap) -> bool {
    PROXY_HEADERS.iter().any(|name| headers.contains_key(*name))
}

fn has_valid_local_host(headers: &HeaderMap) -> bool {
    let mut hosts = headers.get_all(header::HOST).iter();
    let Some(first) = hosts.next() else {
        return true;
    };
    if hosts.next().is_some() {
        return false;
    }
    first.to_str().is_ok_and(is_loopback_host)
}

fn is_loopback_host(host: &str) -> bool {
    let trimmed = host.trim();
    if trimmed.is_empty() {
        return false;
    }
    if let Some(rest) = trimmed.strip_prefix('[') {
        let Some((addr, port_part)) = rest.split_once(']') else {
            return false;
        };
        let port_ok = port_part.is_empty()
            || port_part
                .strip_prefix(':')
                .is_some_and(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()));
        return port_ok
            && addr
                .parse::<std::net::Ipv6Addr>()
                .is_ok_and(|ip| ip.is_loopback());
    }
    let colons = trimmed.bytes().filter(|&b| b == b':').count();
    if colons > 1 {
        return trimmed
            .parse::<std::net::Ipv6Addr>()
            .is_ok_and(|ip| ip.is_loopback());
    }
    let host_only = if colons == 1 {
        let Some((addr, port)) = trimmed.split_once(':') else {
            return false;
        };
        if port.is_empty() || !port.bytes().all(|b| b.is_ascii_digit()) {
            return false;
        }
        addr
    } else {
        trimmed
    };
    host_only.eq_ignore_ascii_case("localhost")
        || host_only
            .parse::<std::net::Ipv4Addr>()
            .is_ok_and(|ip| ip.is_loopback())
}

/// `POST /internal/reload` (direct loopback only; rejects proxied requests).
pub async fn reload(
    State(state): State<SharedState>,
    ConnectInfo(peer): ConnectInfo<SocketAddr>,
    headers: HeaderMap,
) -> Result<Json<ReloadResponse>, ApiError> {
    if !peer.ip().is_loopback() || has_proxy_headers(&headers) || !has_valid_local_host(&headers) {
        return Err(ApiError::forbidden(
            "reload is only available from direct loopback",
        ));
    }
    let site = state.load_full();
    let config = Config {
        data_dir: site.data_dir.clone(),
        web_dist: site.web_dist.clone(),
        downloads_dir: site.downloads_dir.clone(),
    };
    drop(site);
    let reloaded = tokio::task::spawn_blocking(move || SiteState::load(&config))
        .await
        .map_err(|error| ApiError::internal(format!("reload task failed: {error}")))?
        .map_err(ApiError::from_state)?;
    let build_id = reloaded.build_id().to_string();
    state.store(Arc::new(reloaded));
    Ok(Json(ReloadResponse { ok: true, build_id }))
}

/// `GET /downloads/{*path}`, restricted to `math-notes*.pdf`.
pub async fn download(
    State(state): State<SharedState>,
    Path(path): Path<String>,
    request: Request,
) -> Result<Response, ApiError> {
    let relative = validate_relative_path(&path)
        .map_err(|error| ApiError::bad_request("invalid_path", error.to_string()))?;
    if relative.contains('/') || !relative.starts_with("math-notes") || !relative.ends_with(".pdf")
    {
        return Err(ApiError::not_found("download not found"));
    }
    let site = state.load_full();
    let file = site.downloads_dir.join(relative);
    if !file.is_file() {
        return Err(ApiError::not_found("download not found"));
    }
    let response = match ServeFile::new(&file).oneshot(request).await {
        Ok(response) => response,
        Err(never) => match never {},
    };
    let (mut parts, body) = response.into_parts();
    parts.headers.insert(
        header::CACHE_CONTROL,
        HeaderValue::from_static("public, max-age=3600"),
    );
    Ok(Response::from_parts(parts, axum::body::Body::new(body)))
}

fn validate_identifier(name: &str) -> Result<(), ApiError> {
    if name.is_empty() || name.len() > 512 {
        return Err(ApiError::bad_request(
            "invalid_name",
            "name is empty or too long",
        ));
    }
    if name
        .chars()
        .any(|c| c.is_control() || c.is_whitespace() || matches!(c, '/' | '\\' | '#' | '?' | '%'))
    {
        return Err(ApiError::bad_request(
            "invalid_name",
            "name contains a disallowed character",
        ));
    }
    if name.contains("..") {
        return Err(ApiError::bad_request("invalid_name", "name contains `..`"));
    }
    Ok(())
}

/// Serve the build-time MathJax/Typst stylesheet when the builder produced one.
pub async fn typst_css(
    State(state): State<SharedState>,
    Query(params): Query<HashMap<String, String>>,
) -> Result<Response, ApiError> {
    let site = state.load_full();
    let Some(path) = site.typst_css.clone() else {
        return Err(ApiError::not_found("typst.css not found"));
    };
    let css = tokio::fs::read(&path)
        .await
        .map_err(|error| ApiError::internal(error.to_string()))?;
    let is_current_version = params.get("v").map(String::as_str) == Some(site.build_id());
    let cache_control = if is_current_version {
        "public, max-age=31536000, immutable"
    } else {
        "no-store"
    };
    let mut response = css.into_response();
    response.headers_mut().insert(
        header::CONTENT_TYPE,
        HeaderValue::from_static("text/css; charset=utf-8"),
    );
    response.headers_mut().insert(
        header::CACHE_CONTROL,
        HeaderValue::from_static(cache_control),
    );
    Ok(response)
}

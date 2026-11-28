//! Axum server for a generated web data bundle.

use std::net::SocketAddr;
use std::sync::Arc;

use arc_swap::ArcSwap;
use axum::Router;
use axum::extract::{Path, State};
use axum::http::{HeaderMap, HeaderValue, Method, StatusCode, header};
use axum::middleware::{self, Next};
use axum::response::{IntoResponse, Response};
use axum::routing::{get, get_service};
use notes_core::slug::normalize_slug;
use tower::ServiceBuilder;
use tower_http::compression::CompressionLayer;
use tower_http::cors::{Any, CorsLayer};
use tower_http::services::{ServeDir, ServeFile};
use tower_http::set_header::SetResponseHeaderLayer;
use tower_http::trace::TraceLayer;

pub mod handlers;
pub mod spa;
pub mod state;

pub use state::{Config, SharedState, SiteState, StateError};

const API_CACHE: &str = "public, max-age=60, stale-while-revalidate=300";

/// Load a site bundle into a shared, atomically replaceable state.
pub fn create_state(config: &Config) -> Result<SharedState, StateError> {
    Ok(Arc::new(ArcSwap::from_pointee(SiteState::load(config)?)))
}

/// Build the application router.
pub fn router(state: SharedState) -> Router {
    let site = state.load_full();
    let diagrams_dir = site.data_dir.join("diagrams");
    let assets_dir = site.web_dist.join("assets");
    let static_dir = site.web_dist.join("static");
    let favicon = ServeFile::new(site.web_dist.join("favicon.svg"));
    drop(site);
    let diagrams = ServiceBuilder::new()
        .layer(SetResponseHeaderLayer::overriding(
            header::CACHE_CONTROL,
            HeaderValue::from_static("public, max-age=86400"),
        ))
        .service(ServeDir::new(diagrams_dir));
    let assets = ServiceBuilder::new()
        .layer(SetResponseHeaderLayer::overriding(
            header::CACHE_CONTROL,
            HeaderValue::from_static("public, max-age=31536000, immutable"),
        ))
        .service(ServeDir::new(assets_dir));
    let static_assets = ServiceBuilder::new()
        .layer(SetResponseHeaderLayer::overriding(
            header::CACHE_CONTROL,
            HeaderValue::from_static("public, max-age=31536000, immutable"),
        ))
        .service(ServeDir::new(static_dir));
    let asset_router: Router<SharedState> = Router::new()
        .nest_service("/diagrams", diagrams)
        .fallback_service(assets);
    let cors = CorsLayer::new()
        .allow_origin(Any)
        .allow_methods([Method::GET, Method::HEAD, Method::OPTIONS])
        .allow_headers(Any);
    Router::new()
        .route("/api/health", get(handlers::health))
        .route("/api/manifest", get(handlers::manifest))
        .route("/api/page/{*slug}", get(handlers::page))
        .route("/api/page-html/{*slug}", get(handlers::page_html))
        .route("/api/ref/{label}", get(handlers::reference))
        .route("/api/search", get(handlers::search))
        .route("/api/lean/modules", get(handlers::lean_modules))
        .route("/api/lean/module/{module}", get(handlers::lean_module))
        .route(
            "/api/lean/module/{module}/tactics",
            get(handlers::lean_tactics),
        )
        .route("/api/lean/decl/{decl}", get(handlers::lean_decl))
        .route("/api/lean/label/{label}", get(handlers::lean_label))
        .route("/api/lean/region", get(handlers::lean_region))
        .route("/api/blueprint", get(handlers::blueprint))
        .route("/internal/reload", axum::routing::post(handlers::reload))
        .route("/typst.css", get(handlers::typst_css))
        .route("/favicon.svg", get_service(favicon))
        .nest("/assets", asset_router)
        .nest_service("/static", static_assets)
        .route("/downloads/{*path}", get(handlers::download))
        .route("/", get(spa_root))
        .route("/read/{*slug}", get(spa_read))
        .route("/lean", get(spa_plain))
        .route("/lean/{*rest}", get(spa_plain))
        .route("/blueprint", get(spa_plain))
        .route("/search", get(spa_plain))
        .fallback(not_found)
        .layer(TraceLayer::new_for_http())
        .layer(cors)
        .layer(CompressionLayer::new())
        .layer(middleware::from_fn_with_state(state.clone(), api_cache))
        .with_state(state)
}

async fn spa_root(State(state): State<SharedState>, headers: HeaderMap) -> Response {
    let site = state.load_full();
    spa::index_response(&site, None, &headers).await
}

async fn spa_read(
    State(state): State<SharedState>,
    Path(slug): Path<String>,
    headers: HeaderMap,
) -> Response {
    let site = state.load_full();
    let summary = normalize_slug(&slug)
        .ok()
        .and_then(|slug| site.page_summary(&slug));
    spa::index_response(&site, summary, &headers).await
}

async fn spa_plain(State(state): State<SharedState>, headers: HeaderMap) -> Response {
    let site = state.load_full();
    spa::index_response(&site, None, &headers).await
}

async fn not_found(request: axum::extract::Request) -> Response {
    if request.uri().path().starts_with("/api/") {
        return handlers::ApiError::not_found("unknown API endpoint").into_response();
    }
    (
        StatusCode::NOT_FOUND,
        [(header::CONTENT_TYPE, "text/plain; charset=utf-8")],
        "Not Found",
    )
        .into_response()
}

async fn api_cache(
    State(state): State<SharedState>,
    request: axum::extract::Request,
    next: Next,
) -> Response {
    let is_api = request.uri().path().starts_with("/api/");
    let is_read = request.method() == Method::GET || request.method() == Method::HEAD;
    if !is_api || !is_read {
        return next.run(request).await;
    }
    let build_id = state.load_full().build_id().to_string();
    let digest = blake3::hash(format!("{build_id}:{}", request.uri()).as_bytes())
        .to_hex()
        .to_string();
    let etag = format!("\"{}\"", &digest[..16]);
    if let Some(value) = request
        .headers()
        .get(header::IF_NONE_MATCH)
        .and_then(|value| value.to_str().ok())
        && value
            .split(',')
            .any(|candidate| candidate.trim() == etag || candidate.trim() == "*")
    {
        let mut response = StatusCode::NOT_MODIFIED.into_response();
        if let Ok(value) = HeaderValue::from_str(&etag) {
            response.headers_mut().insert(header::ETAG, value);
        }
        response
            .headers_mut()
            .insert(header::CACHE_CONTROL, HeaderValue::from_static(API_CACHE));
        return response;
    }
    let mut response = next.run(request).await;
    if response.status().is_success() {
        if let Ok(value) = HeaderValue::from_str(&etag) {
            response.headers_mut().insert(header::ETAG, value);
        }
        response
            .headers_mut()
            .insert(header::CACHE_CONTROL, HeaderValue::from_static(API_CACHE));
    }
    response
}

/// Bind and serve until the process is terminated.
pub async fn serve(state: SharedState, bind: SocketAddr) -> std::io::Result<()> {
    let app = router(state);
    let listener = tokio::net::TcpListener::bind(bind).await?;
    tracing::info!(%bind, "notes-server listening");
    axum::serve(
        listener,
        app.into_make_service_with_connect_info::<SocketAddr>(),
    )
    .with_graceful_shutdown(shutdown_signal())
    .await
}

async fn shutdown_signal() {
    let ctrl_c = async {
        if let Err(error) = tokio::signal::ctrl_c().await {
            tracing::error!(%error, "failed to install Ctrl+C handler");
            std::future::pending::<()>().await;
        }
    };
    #[cfg(unix)]
    let terminate = async {
        match tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate()) {
            Ok(mut signal) => {
                signal.recv().await;
            }
            Err(error) => {
                tracing::error!(%error, "failed to install SIGTERM handler");
                std::future::pending::<()>().await;
            }
        }
    };
    #[cfg(not(unix))]
    let terminate = std::future::pending::<()>();
    tokio::select! {
        () = ctrl_c => {},
        () = terminate => {},
    }
    tracing::info!("shutdown signal received");
}

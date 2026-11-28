use std::fs;
use std::net::SocketAddr;
use std::path::PathBuf;

use axum::Router;
use axum::body::{Body, Bytes};
use axum::extract::ConnectInfo;
use axum::http::{HeaderMap, Request, StatusCode, header};
use http_body_util::BodyExt;
use notes_builder::{BuildOptions, build};
use notes_core::api::{BlueprintResponse, BookManifest, PagePayload};
use notes_server::{Config, SharedState, create_state, router};
use serde_json::{Value, json};
use tempfile::TempDir;
use tower::ServiceExt;

struct TestSite {
    root: TempDir,
    config: Config,
    web_raw: PathBuf,
}

impl TestSite {
    fn new() -> Self {
        let root = TempDir::new().expect("temp dir");
        let web_raw = root.path().join("web-raw");
        fs::create_dir_all(web_raw.join("part01/core")).expect("web dir");
        fs::write(web_raw.join("book-structure.json"), structure("Math Notes")).expect("structure");
        fs::write(web_raw.join("preface.html"), page_preface()).expect("preface");
        fs::write(web_raw.join("part01/core/01-logic.html"), page_logic()).expect("logic");
        fs::write(web_raw.join("part01/core/02-sets.html"), page_sets()).expect("sets");
        let diagrams = root.path().join("diagrams");
        fs::create_dir_all(&diagrams).expect("diagrams");
        fs::write(
            diagrams.join("all.svg"),
            "<svg xmlns=\"http://www.w3.org/2000/svg\"><rect width=\"1\" height=\"1\"/></svg>",
        )
        .expect("svg");
        write_lean(root.path());
        let out = root.path().join("web-data");
        build_site(&web_raw, root.path(), &out);
        let web_dist = root.path().join("web-dist");
        fs::create_dir_all(web_dist.join("assets")).expect("web dist");
        fs::create_dir_all(web_dist.join("static")).expect("static dir");
        fs::write(
            web_dist.join("index.html"),
            "<!DOCTYPE html><html><head><title>Default</title></head><body><div id=\"root\"></div></body></html>",
        )
        .expect("index");
        fs::write(web_dist.join("assets/index-abc123.js"), "console.log(1);").expect("asset");
        fs::write(web_dist.join("static/index-def456.js"), "console.log(2);")
            .expect("static asset");
        fs::create_dir_all(root.path().join("downloads")).expect("downloads");
        fs::write(root.path().join("downloads/math-notes.pdf"), b"%PDF-1.4\n").expect("pdf");
        fs::write(root.path().join("downloads/secret.txt"), "secret").expect("secret");
        let config = Config {
            data_dir: out,
            web_dist,
            downloads_dir: root.path().join("downloads"),
        };
        Self {
            root,
            config,
            web_raw,
        }
    }

    fn state(&self) -> SharedState {
        create_state(&self.config).expect("state")
    }

    fn app(&self) -> Router {
        router(self.state())
    }
}

fn build_site(web_raw: &std::path::Path, root: &std::path::Path, out: &std::path::Path) {
    let options = BuildOptions {
        web_raw: web_raw.to_path_buf(),
        diagrams: root.join("diagrams"),
        lean_index: root.join("lean-index"),
        out: out.to_path_buf(),
        strict_refs: true,
    };
    build(&options).expect("build site");
}

fn structure(title: &str) -> String {
    serde_json::to_string_pretty(&json!({
        "title": title,
        "subtitle": "A synthetic book",
        "preface": {"slug": "preface", "title": "Preface"},
        "parts": [{
            "id": "part01",
            "number": "I",
            "title": "Logic",
            "pages": [
                {"slug": "part01/core/01-logic", "title": "Logic and Proof", "division": "core", "chapter_num": 1},
                {"slug": "part01/core/02-sets", "title": "Sets", "division": "core", "chapter_num": 2}
            ]
        }]
    }))
    .expect("json")
}

fn page_preface() -> String {
    "<!DOCTYPE html><html><head><style>mtable { display: block; }</style></head><body><h1>Preface</h1><p>Welcome.</p></body></html>"
        .to_string()
}

fn page_logic() -> String {
    concat!(
        "<!DOCTYPE html><html><head><style>mtable { display: block; }</style></head><body>",
        "<h2>1 Logic and Proof</h2>",
        "<h3 id=\"sec:proofs\">1.1 Proofs</h3>",
        "<h3>1.2 Connectives</h3>",
        "<section class=\"env env-theorem\" data-kind=\"theorem\" data-number=\"1.1\" ",
        "data-title=\"Pythagoras\" id=\"thm:pythagoras\">",
        "<p>Pythagoras theorem.</p>",
        "<a href=\"02-sets.html#def:subset\">subset</a>",
        "<a href=\"#sec:proofs\">proofs</a>",
        "<a href=\"https://example.com/x\">external</a></section>",
        "<figure id=\"fig:diagram\"><img src=\"/assets/diagrams/all.svg\" alt=\"Diagram\">",
        "<figcaption>Figure 1: A diagram</figcaption></figure>",
        "<div class=\"lean-snippet\" data-lean-path=\"/lean/Foundations/LogicAndProof.lean\" ",
        "data-lean-region=\"pythagoras\"><pre><code class=\"language-lean\">theorem</code></pre></div>",
        "</body></html>"
    )
    .to_string()
}

fn page_sets() -> String {
    concat!(
        "<!DOCTYPE html><html><head><style>mtable { display: block; }</style></head><body>",
        "<h2>2 Sets</h2>",
        "<section class=\"env env-definition\" data-kind=\"definition\" data-number=\"2.1\" ",
        "data-title=\"Subset\" id=\"def:subset\">",
        "<p>A subset.</p><a href=\"01-logic.html#thm:pythagoras\">see</a></section>",
        "</body></html>"
    )
    .to_string()
}

fn write_lean(root: &std::path::Path) {
    let lean = root.join("lean-index");
    fs::create_dir_all(lean.join("modules")).expect("lean dir");
    let decl = json!({
        "name": "Foundations.LogicAndProof.pythagoras",
        "short_name": "pythagoras",
        "kind": "theorem",
        "module": "Foundations.LogicAndProof",
        "file": "/lean/Foundations/LogicAndProof.lean",
        "start_line": 3,
        "end_line": 5,
        "status": "verified",
        "signature": "theorem pythagoras : True",
        "doc": "Pythagoras theorem.",
        "book_refs": ["thm:pythagoras"],
        "regions": ["pythagoras"],
        "source": "theorem pythagoras : True := trivial",
        "tokens": [],
        "tactic_states": [{
            "line": 4,
            "col": 2,
            "end_line": 4,
            "end_col": 9,
            "goals_before": [{"tag": null, "hypotheses": [], "target": "True"}],
            "goals_after": []
        }]
    });
    let index = json!({
        "generated_at": "2026-01-01T00:00:00Z",
        "lean_version": "4.20.0",
        "modules": [{
            "module": "Foundations.LogicAndProof",
            "file": "/lean/Foundations/LogicAndProof.lean",
            "decl_count": 1,
            "verified_count": 1,
            "stated_count": 0,
            "decls": [{
                "name": "Foundations.LogicAndProof.pythagoras",
                "short_name": "pythagoras",
                "kind": "theorem",
                "status": "verified",
                "start_line": 3,
                "end_line": 5,
                "signature": "theorem pythagoras : True",
                "book_refs": ["thm:pythagoras"]
            }]
        }],
        "book_refs": {"thm:pythagoras": [{
            "decl": "Foundations.LogicAndProof.pythagoras",
            "short_name": "pythagoras",
            "module": "Foundations.LogicAndProof",
            "file": "/lean/Foundations/LogicAndProof.lean",
            "kind": "theorem",
            "status": "verified",
            "start_line": 3,
            "end_line": 5
        }]},
        "regions": {"/lean/Foundations/LogicAndProof.lean#pythagoras": {
            "file": "/lean/Foundations/LogicAndProof.lean",
            "region": "pythagoras",
            "start_line": 3,
            "end_line": 5,
            "source": "theorem pythagoras : True := trivial",
            "decls": ["Foundations.LogicAndProof.pythagoras"]
        }},
        "decl_to_module": {"Foundations.LogicAndProof.pythagoras": "Foundations.LogicAndProof"}
    });
    fs::write(
        lean.join("index.json"),
        serde_json::to_string_pretty(&index).expect("index"),
    )
    .expect("index file");
    let module = json!({
        "module": "Foundations.LogicAndProof",
        "file": "/lean/Foundations/LogicAndProof.lean",
        "source": "theorem pythagoras : True := trivial",
        "decls": [decl],
        "regions": {"pythagoras": {"start_line": 3, "end_line": 5, "decls": ["Foundations.LogicAndProof.pythagoras"]}}
    });
    fs::write(
        lean.join("modules/Foundations.LogicAndProof.json"),
        serde_json::to_string_pretty(&module).expect("module"),
    )
    .expect("module file");
}

fn get(uri: &str) -> Request<Body> {
    Request::builder()
        .uri(uri)
        .header(header::ACCEPT, "application/json")
        .body(Body::empty())
        .expect("request")
}

fn get_html(uri: &str) -> Request<Body> {
    Request::builder()
        .uri(uri)
        .header(header::ACCEPT, "text/html,application/xhtml+xml")
        .body(Body::empty())
        .expect("request")
}

async fn send(app: &Router, request: Request<Body>) -> (StatusCode, HeaderMap, Bytes) {
    let response = app.clone().oneshot(request).await.expect("response");
    let status = response.status();
    let headers = response.headers().clone();
    let body = response
        .into_body()
        .collect()
        .await
        .expect("body")
        .to_bytes();
    (status, headers, body)
}

fn json_body<T: serde::de::DeserializeOwned>(body: &Bytes) -> T {
    serde_json::from_slice(body).expect("json body")
}

fn error_code(body: &Bytes) -> String {
    let value: Value = serde_json::from_slice(body).expect("error json");
    value
        .get("error")
        .and_then(Value::as_str)
        .expect("error code")
        .to_string()
}

#[tokio::test]
async fn health_and_manifest_are_cached_with_etags() {
    let site = TestSite::new();
    let app = site.app();
    let (status, headers, body) = send(&app, get("/api/health")).await;
    assert_eq!(status, StatusCode::OK);
    let health: Value = json_body(&body);
    assert_eq!(health["ok"], true);
    assert_eq!(health["pages"], 3);
    assert_eq!(health["labels"], 4);
    assert_eq!(health["lean_decls"], 1);
    assert!(!health["build_id"].as_str().expect("build id").is_empty());
    assert!(
        headers
            .get(header::CACHE_CONTROL)
            .and_then(|value| value.to_str().ok())
            .is_some_and(|value| value.contains("max-age=60"))
    );
    let etag = headers.get(header::ETAG).expect("etag").clone();

    let mut revalidate = get("/api/health");
    revalidate.headers_mut().insert(header::IF_NONE_MATCH, etag);
    let (status, _, body) = send(&app, revalidate).await;
    assert_eq!(status, StatusCode::NOT_MODIFIED);
    assert!(body.is_empty());

    let (status, _, body) = send(&app, get("/api/manifest")).await;
    assert_eq!(status, StatusCode::OK);
    let manifest: BookManifest = json_body(&body);
    assert_eq!(manifest.title, "Math Notes");
    assert_eq!(manifest.stats.parts, 1);
    assert_eq!(manifest.stats.pages, 3);
    assert_eq!(manifest.stats.labels, 4);
    assert_eq!(manifest.parts[0].total_labels, 4);
    assert_eq!(manifest.parts[0].verified_labels, 1);
}

#[tokio::test]
async fn page_payload_and_path_traversal() {
    let site = TestSite::new();
    let app = site.app();
    let (status, _, body) = send(&app, get("/api/page/part01/core/01-logic")).await;
    assert_eq!(status, StatusCode::OK);
    let page: PagePayload = json_body(&body);
    assert_eq!(page.title, "Logic and Proof");
    assert_eq!(page.part_number, "I");
    assert_eq!(page.headings.len(), 3);
    // The body is its own response: the metadata stays small and the browser parses HTML
    // natively instead of unescaping a string out of the JSON document.
    assert!(page.html.is_empty());
    let (status, headers, body) = send(&app, get("/api/page-html/part01/core/01-logic")).await;
    assert_eq!(status, StatusCode::OK);
    assert_eq!(
        headers
            .get(header::CONTENT_TYPE)
            .and_then(|value| value.to_str().ok()),
        Some("text/html; charset=utf-8")
    );
    let html = String::from_utf8(body.to_vec()).expect("utf8");
    assert!(html.contains("/read/part01/core/02-sets#def:subset"));
    assert!(html.contains("data-ref=\"def:subset\""));
    assert!(html.contains("data-label=\"thm:pythagoras\""));
    assert!(html.contains("data-lean-status=\"verified\""));
    assert_eq!(page.lean_labels.len(), 1);
    assert_eq!(
        page.next.as_ref().map(|next| next.slug.as_str()),
        Some("part01/core/02-sets")
    );

    let (status, _, body) = send(&app, get("/api/page-html/..%2F..%2Fetc%2Fpasswd")).await;
    assert_eq!(status, StatusCode::BAD_REQUEST);
    assert_eq!(error_code(&body), "invalid_slug");

    let (status, _, body) = send(&app, get("/api/page/..%2F..%2Fetc%2Fpasswd")).await;
    assert_eq!(status, StatusCode::BAD_REQUEST);
    assert_eq!(error_code(&body), "invalid_slug");

    let (status, _, body) = send(&app, get("/api/page/does-not-exist")).await;
    assert_eq!(status, StatusCode::NOT_FOUND);
    assert_eq!(error_code(&body), "not_found");
}

#[tokio::test]
async fn reference_preview_and_validation() {
    let site = TestSite::new();
    let app = site.app();
    let (status, _, body) = send(&app, get("/api/ref/thm:pythagoras")).await;
    assert_eq!(status, StatusCode::OK);
    let reference: notes_core::api::RefPreview = json_body(&body);
    assert_eq!(reference.slug, "part01/core/01-logic");
    assert_eq!(reference.href, "/read/part01/core/01-logic#thm:pythagoras");
    assert_eq!(reference.lean_refs.len(), 1);
    let (status, _, _) = send(&app, get("/api/ref/unknown:label")).await;
    assert_eq!(status, StatusCode::NOT_FOUND);
    let (status, _, body) = send(&app, get("/api/ref/..%2F..%2Fetc")).await;
    assert_eq!(status, StatusCode::BAD_REQUEST);
    assert_eq!(error_code(&body), "invalid_label");
}

#[tokio::test]
async fn search_supports_filters_and_rejects_bad_status() {
    let site = TestSite::new();
    let app = site.app();
    let (status, _, body) = send(&app, get("/api/search?q=Pythagoras")).await;
    assert_eq!(status, StatusCode::OK);
    let response: Value = json_body(&body);
    let hits = response["hits"].as_array().expect("hits");
    assert!(hits.iter().any(|hit| hit["hit_type"] == "env"));
    let lean_hit = hits
        .iter()
        .find(|hit| hit["hit_type"] == "lean")
        .expect("lean hit");
    assert!(
        lean_hit["href"]
            .as_str()
            .expect("lean href")
            .starts_with("/lean/Foundations.LogicAndProof?decl=")
    );
    assert!(response["total"].as_u64().expect("total") > 1);

    let (status, _, body) = send(
        &app,
        get("/api/search?q=Subset&kind=definition&part=part01"),
    )
    .await;
    assert_eq!(status, StatusCode::OK);
    let response: Value = json_body(&body);
    assert_eq!(response["total"], 1);
    assert_eq!(response["hits"][0]["kind"], "definition");

    let (status, _, body) = send(&app, get("/api/search?q=a&status=bogus")).await;
    assert_eq!(status, StatusCode::BAD_REQUEST);
    assert_eq!(error_code(&body), "invalid_status");

    let (status, _, body) = send(&app, get("/api/search?q=")).await;
    assert_eq!(status, StatusCode::OK);
    let response: Value = json_body(&body);
    assert_eq!(response["total"], 0);
}

#[tokio::test]
async fn lean_endpoints_expose_modules_decls_labels_and_regions() {
    let site = TestSite::new();
    let app = site.app();
    let (status, _, body) = send(&app, get("/api/lean/modules")).await;
    assert_eq!(status, StatusCode::OK);
    let modules: Value = json_body(&body);
    assert_eq!(modules["modules"].as_array().expect("modules").len(), 1);

    let (status, _, body) = send(&app, get("/api/lean/module/Foundations.LogicAndProof")).await;
    assert_eq!(status, StatusCode::OK);
    let module: Value = json_body(&body);
    assert_eq!(module["decls"].as_array().expect("decls").len(), 1);
    // The module view carries no tactic states; they have their own endpoint.
    assert_eq!(
        module["decls"][0]["tactic_states"]
            .as_array()
            .expect("states")
            .len(),
        0
    );

    let (status, _, body) = send(
        &app,
        get("/api/lean/module/Foundations.LogicAndProof/tactics"),
    )
    .await;
    assert_eq!(status, StatusCode::OK);
    let tactics: Value = json_body(&body);
    assert_eq!(tactics["module"], "Foundations.LogicAndProof");
    assert_eq!(tactics["states"].as_array().expect("states").len(), 1);
    assert_eq!(tactics["states"][0]["goals_before"][0]["target"], "True");

    let (status, _, body) = send(
        &app,
        get("/api/lean/decl/Foundations.LogicAndProof.pythagoras"),
    )
    .await;
    assert_eq!(status, StatusCode::OK);
    let decl: Value = json_body(&body);
    assert_eq!(decl["decl"]["status"], "verified");
    assert_eq!(decl["book_targets"].as_array().expect("targets").len(), 1);

    let (status, _, body) = send(&app, get("/api/lean/label/thm:pythagoras")).await;
    assert_eq!(status, StatusCode::OK);
    let label: Value = json_body(&body);
    assert_eq!(label["decls"].as_array().expect("decls").len(), 1);

    let (status, _, body) = send(
        &app,
        get("/api/lean/region?path=%2Flean%2FFoundations%2FLogicAndProof.lean&region=pythagoras"),
    )
    .await;
    assert_eq!(status, StatusCode::OK);
    let region: Value = json_body(&body);
    assert_eq!(region["file"], "/lean/Foundations/LogicAndProof.lean");
    assert_eq!(region["decls"].as_array().expect("decls").len(), 1);

    for uri in [
        "/api/lean/module/Missing.Module",
        "/api/lean/decl/Missing.decl",
        "/api/lean/label/missing:label",
        "/api/lean/region?path=/lean/Foundations/Missing.lean&region=x",
    ] {
        let (status, _, _) = send(&app, get(uri)).await;
        assert_eq!(status, StatusCode::NOT_FOUND, "{uri}");
    }
    let (status, _, _) = send(&app, get("/api/lean/module/..%2F..%2Fetc")).await;
    assert_eq!(status, StatusCode::BAD_REQUEST);
}

#[tokio::test]
async fn blueprint_is_scoped_to_one_part() {
    let site = TestSite::new();
    let app = site.app();

    let (status, _, body) = send(&app, get("/api/blueprint?part=part01")).await;
    assert_eq!(status, StatusCode::OK);
    let blueprint: BlueprintResponse = json_body(&body);
    assert_eq!(blueprint.nodes.len(), 2);
    assert_eq!(blueprint.edges.len(), 2);
    assert!(blueprint.nodes.iter().all(|node| node.part_id == "part01"));
    // The book-wide summary and the part index ride along with every part response.
    assert_eq!(blueprint.summary.total, 2);
    assert_eq!(blueprint.summary.verified, 1);
    assert_eq!(blueprint.by_part.len(), 1);

    let (status, _, body) = send(&app, get("/api/blueprint?part=I")).await;
    assert_eq!(status, StatusCode::OK);
    let by_number: BlueprintResponse = json_body(&body);
    assert_eq!(by_number.nodes.len(), 2);

    let (status, _, _) = send(&app, get("/api/blueprint")).await;
    assert_eq!(status, StatusCode::BAD_REQUEST);

    let (status, _, _) = send(&app, get("/api/blueprint?part=part99")).await;
    assert_eq!(status, StatusCode::NOT_FOUND);
}

#[tokio::test]
async fn static_assets_and_downloads_are_restricted() {
    let site = TestSite::new();
    let app = site.app();
    let (status, headers, body) = send(&app, get("/assets/diagrams/all.svg")).await;
    assert_eq!(status, StatusCode::OK);
    assert!(body.starts_with(b"<svg"));
    assert_eq!(
        headers
            .get(header::CONTENT_TYPE)
            .and_then(|value| value.to_str().ok()),
        Some("image/svg+xml")
    );
    assert!(
        headers
            .get(header::CACHE_CONTROL)
            .and_then(|value| value.to_str().ok())
            .is_some_and(|value| value.contains("max-age=86400"))
    );

    let (status, headers, _) = send(&app, get("/assets/index-abc123.js")).await;
    assert_eq!(status, StatusCode::OK);
    assert!(
        headers
            .get(header::CACHE_CONTROL)
            .and_then(|value| value.to_str().ok())
            .is_some_and(|value| value.contains("immutable"))
    );
    let (status, _, _) = send(&app, get("/assets/missing.js")).await;
    assert_eq!(status, StatusCode::NOT_FOUND);

    let (status, headers, _) = send(&app, get("/static/index-def456.js")).await;
    assert_eq!(status, StatusCode::OK);
    assert!(
        headers
            .get(header::CACHE_CONTROL)
            .and_then(|value| value.to_str().ok())
            .is_some_and(|value| value.contains("immutable"))
    );

    let (status, headers, _) = send(&app, get("/downloads/math-notes.pdf")).await;
    assert_eq!(status, StatusCode::OK);
    assert_eq!(
        headers
            .get(header::CONTENT_TYPE)
            .and_then(|value| value.to_str().ok()),
        Some("application/pdf")
    );
    let (status, _, _) = send(&app, get("/downloads/secret.txt")).await;
    assert_eq!(status, StatusCode::NOT_FOUND);
    let (status, _, body) = send(&app, get("/downloads/..%2Fsecret.txt")).await;
    assert_eq!(status, StatusCode::BAD_REQUEST);
    assert_eq!(error_code(&body), "invalid_path");
}

#[tokio::test]
async fn spa_fallback_injects_metadata_and_keeps_api_errors_json() {
    let site = TestSite::new();
    let app = site.app();
    let (status, headers, body) = send(&app, get_html("/")).await;
    assert_eq!(status, StatusCode::OK);
    assert!(
        headers
            .get(header::CONTENT_TYPE)
            .and_then(|value| value.to_str().ok())
            .is_some_and(|value| value.starts_with("text/html"))
    );
    let html = String::from_utf8(body.to_vec()).expect("utf8");
    assert!(html.contains("<title>Default</title>"));

    let (status, _, body) = send(&app, get_html("/read/part01/core/01-logic")).await;
    assert_eq!(status, StatusCode::OK);
    let html = String::from_utf8(body.to_vec()).expect("utf8");
    assert!(html.contains("<title>Logic and Proof · Math Notes</title>"));
    assert!(html.contains("rel=\"stylesheet\" href=\"/typst.css?v="));
    assert!(html.contains("name=\"page-title\""));

    let mut ajax = get_html("/read/part01/core/01-logic");
    ajax.headers_mut()
        .insert("x-requested-with", "fetch".parse().expect("header"));
    let (status, _, body) = send(&app, ajax).await;
    assert_eq!(status, StatusCode::OK);
    let html = String::from_utf8(body.to_vec()).expect("utf8");
    assert!(html.contains("<title>Default</title>"));
    assert!(!html.contains("page-title"));

    for uri in [
        "/lean",
        "/lean/Foundations.LogicAndProof",
        "/blueprint",
        "/search",
    ] {
        let (status, _, _) = send(&app, get_html(uri)).await;
        assert_eq!(status, StatusCode::OK, "{uri}");
    }
    let (status, _, body) = send(&app, get("/api/unknown")).await;
    assert_eq!(status, StatusCode::NOT_FOUND);
    assert_eq!(error_code(&body), "not_found");
    let (status, _, _) = send(&app, get("/unknown")).await;
    assert_eq!(status, StatusCode::NOT_FOUND);
}

#[tokio::test]
async fn typst_css_is_served() {
    let site = TestSite::new();
    let app = site.app();
    let (status, headers, body) = send(&app, get("/typst.css")).await;
    assert_eq!(status, StatusCode::OK);
    assert_eq!(
        headers
            .get(header::CONTENT_TYPE)
            .and_then(|value| value.to_str().ok()),
        Some("text/css; charset=utf-8")
    );
    assert_eq!(
        headers
            .get(header::CACHE_CONTROL)
            .and_then(|value| value.to_str().ok()),
        Some("no-store")
    );
    assert!(String::from_utf8_lossy(&body).contains("mtable"));

    let (_, _, manifest_body) = send(&app, get("/api/manifest")).await;
    let manifest: serde_json::Value =
        serde_json::from_slice(&manifest_body).expect("manifest json");
    let build_id = manifest["build_id"].as_str().expect("build_id");
    let (v_status, v_headers, _) = send(&app, get(&format!("/typst.css?v={build_id}"))).await;
    assert_eq!(v_status, StatusCode::OK);
    assert_eq!(
        v_headers
            .get(header::CACHE_CONTROL)
            .and_then(|value| value.to_str().ok()),
        Some("public, max-age=31536000, immutable")
    );
}

#[tokio::test]
async fn compression_is_applied_to_large_api_responses() {
    let site = TestSite::new();
    let app = site.app();
    let mut request = get("/api/page/part01/core/01-logic");
    request
        .headers_mut()
        .insert(header::ACCEPT_ENCODING, "gzip".parse().expect("header"));
    let (status, headers, body) = send(&app, request).await;
    assert_eq!(status, StatusCode::OK);
    assert_eq!(
        headers
            .get(header::CONTENT_ENCODING)
            .and_then(|value| value.to_str().ok()),
        Some("gzip")
    );
    assert!(!body.is_empty());
}

#[tokio::test]
async fn reload_requires_loopback_and_picks_up_new_builds() {
    let site = TestSite::new();
    let app = site.app();

    let mut remote = Request::post("/internal/reload")
        .body(Body::empty())
        .expect("request");
    remote
        .extensions_mut()
        .insert(ConnectInfo(SocketAddr::from(([192, 0, 2, 10], 5000))));
    let (status, _, body) = send(&app, remote).await;
    assert_eq!(status, StatusCode::FORBIDDEN);
    assert_eq!(error_code(&body), "forbidden");

    for (header_name, header_value) in [
        ("cf-connecting-ip", "203.0.113.5"),
        ("cf-ray", "8a1b2c3d4e5f6789-FRA"),
        ("x-forwarded-for", "203.0.113.5"),
        ("forwarded", "for=203.0.113.5;proto=https"),
        ("host", "math.example.com"),
    ] {
        let mut proxied = Request::post("/internal/reload")
            .header(header_name, header_value)
            .body(Body::empty())
            .expect("request");
        proxied
            .extensions_mut()
            .insert(ConnectInfo(SocketAddr::from(([127, 0, 0, 1], 5000))));
        let (status, _, body) = send(&app, proxied).await;
        assert_eq!(status, StatusCode::FORBIDDEN, "header {header_name}");
        assert_eq!(error_code(&body), "forbidden", "header {header_name}");
    }

    let health_before: Value = {
        let (_, _, body) = send(&app, get("/api/health")).await;
        json_body(&body)
    };
    fs::write(
        site.web_raw.join("book-structure.json"),
        structure("Math Notes v2"),
    )
    .expect("structure rewrite");
    build_site(&site.web_raw, site.root.path(), &site.config.data_dir);

    let mut local = Request::post("/internal/reload")
        .header(header::HOST, "127.0.0.1:4100")
        .body(Body::empty())
        .expect("request");
    local
        .extensions_mut()
        .insert(ConnectInfo(SocketAddr::from(([127, 0, 0, 1], 5000))));
    let (status, _, body) = send(&app, local).await;
    assert_eq!(status, StatusCode::OK);
    let reload: Value = json_body(&body);
    assert_eq!(reload["ok"], true);
    assert_ne!(reload["build_id"], health_before["build_id"]);

    let (_, _, body) = send(&app, get("/api/manifest")).await;
    let manifest: BookManifest = json_body(&body);
    assert_eq!(manifest.title, "Math Notes v2");
    assert_eq!(
        manifest.build_id,
        reload["build_id"].as_str().expect("build id")
    );
}
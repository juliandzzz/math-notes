use std::fs;
use std::path::{Path, PathBuf};

use notes_builder::{BlueprintBuildOptions, BuildError, BuildOptions, build, build_blueprint_only};
use notes_core::SearchEngine;
use notes_core::api::{BlueprintResponse, BookManifest, PagePayload, RefPreview};
use notes_core::lean::{LabelStatus, LeanStatus};
use notes_core::search::SearchParams;
use notes_core::{LeanDeclResponse, LeanModuleData, LeanRegionResponse, LeanTacticsResponse};
use serde_json::json;
use tempfile::TempDir;

struct Fixture {
    root: TempDir,
}

impl Fixture {
    fn new(with_lean: bool, missing_ref: bool) -> Self {
        let root = TempDir::new().expect("temp dir");
        let web = root.path().join("web-raw");
        fs::create_dir_all(&web).expect("web raw");
        fs::write(web.join("book-structure.json"), structure()).expect("structure");
        fs::write(web.join("preface.html"), page_preface()).expect("preface");
        fs::create_dir_all(web.join("part01/core")).expect("part01 dir");
        fs::write(web.join("part01/core/01-logic.html"), page_logic()).expect("logic");
        fs::write(web.join("part01/core/02-sets.html"), page_sets()).expect("sets");
        fs::create_dir_all(web.join("part02")).expect("part02 dir");
        fs::write(web.join("part02/overview.html"), page_overview()).expect("overview");
        let diagrams = root.path().join("diagrams");
        fs::create_dir_all(&diagrams).expect("diagrams");
        fs::write(
            diagrams.join("all.svg"),
            "<svg xmlns=\"http://www.w3.org/2000/svg\"></svg>",
        )
        .expect("svg");
        if with_lean {
            write_lean(root.path(), missing_ref);
        }
        Self { root }
    }

    fn options(&self) -> BuildOptions {
        BuildOptions {
            web_raw: self.root.path().join("web-raw"),
            diagrams: self.root.path().join("diagrams"),
            lean_index: self.root.path().join("lean-index"),
            out: self.root.path().join("web-data"),
            strict_refs: false,
        }
    }

    fn blueprint_options(&self, strict_refs: bool) -> BlueprintBuildOptions {
        BlueprintBuildOptions {
            web_raw: self.root.path().join("web-raw"),
            blueprint_refs: self.root.path().join("blueprint-refs.json"),
            blueprint_out: self.root.path().join("blueprint-only"),
            strict_refs,
        }
    }
}

fn structure() -> String {
    serde_json::to_string_pretty(&json!({
        "title": "Math Notes",
        "subtitle": "A synthetic book",
        "preface": {"slug": "preface", "title": "Preface"},
        "parts": [
            {
                "id": "part01",
                "number": "I",
                "title": "Logic",
                "pages": [
                    {"slug": "part01/core/01-logic", "title": "Logic and Proof", "division": "core", "chapter_num": 1},
                    {"slug": "part01/core/02-sets", "title": "Sets", "division": "core", "chapter_num": 2}
                ]
            },
            {
                "id": "part02",
                "number": "II",
                "title": "Algebra",
                "pages": [
                    {"slug": "part02/overview", "title": "Overview", "division": "core", "chapter_num": 3}
                ]
            }
        ]
    }))
    .expect("json")
}

fn page_preface() -> String {
    concat!(
        "<!DOCTYPE html><html><head><style>mtable { display: block; }</style></head><body>",
        "<h1>Preface</h1><p>Welcome to <a href=\"part01/core/01-logic.html\">logic</a>.</p>",
        "</body></html>"
    )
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

fn page_overview() -> String {
    concat!(
        "<!DOCTYPE html><html><head></head><body>",
        "<h2>3 Overview</h2>",
        "<section class=\"env env-lemma\" data-kind=\"lemma\" data-number=\"3.1\" ",
        "data-title=\"Trivial\" id=\"lem:trivial\"><p>Trivial.</p></section>",
        "</body></html>"
    )
    .to_string()
}

fn write_lean(root: &Path, missing_ref: bool) {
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
    let mut book_refs = serde_json::Map::new();
    book_refs.insert(
        "thm:pythagoras".to_string(),
        json!([{
            "decl": "Foundations.LogicAndProof.pythagoras",
            "short_name": "pythagoras",
            "module": "Foundations.LogicAndProof",
            "file": "/lean/Foundations/LogicAndProof.lean",
            "kind": "theorem",
            "status": "verified",
            "start_line": 3,
            "end_line": 5
        }]),
    );
    if missing_ref {
        book_refs.insert("missing:label".to_string(), json!([]));
    }
    fs::write(
        root.join("blueprint-refs.json"),
        serde_json::to_string_pretty(&json!({"book_refs": book_refs.clone()}))
            .expect("compact refs"),
    )
    .expect("compact refs file");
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
        "book_refs": book_refs,
        "regions": {
            "/lean/Foundations/LogicAndProof.lean#pythagoras": {
                "file": "/lean/Foundations/LogicAndProof.lean",
                "region": "pythagoras",
                "start_line": 3,
                "end_line": 5,
                "source": "theorem pythagoras : True := trivial",
                "decls": ["Foundations.LogicAndProof.pythagoras"]
            }
        },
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

fn read_json<T: serde::de::DeserializeOwned>(path: &Path) -> T {
    let bytes = fs::read(path).expect("read json");
    serde_json::from_slice(&bytes).expect("parse json")
}

fn read_text(path: &Path) -> String {
    fs::read_to_string(path).expect("read text")
}

#[test]
fn builds_complete_site_data() {
    let fixture = Fixture::new(true, false);
    let options = fixture.options();
    let report = build(&options).expect("build");
    assert_eq!(report.pages, 4);
    assert_eq!(report.labels, 5);
    assert_eq!(report.lean_modules, 1);
    assert_eq!(report.lean_decls, 1);
    assert!(!report.build_id.is_empty());

    let manifest: BookManifest = read_json(&options.out.join("manifest.json"));
    assert_eq!(manifest.title, "Math Notes");
    assert_eq!(manifest.stats.parts, 2);
    assert_eq!(manifest.stats.pages, 4);
    assert_eq!(manifest.stats.labels, 5);
    assert_eq!(manifest.stats.verified_labels, 1);
    assert_eq!(manifest.stats.stated_labels, 0);
    assert_eq!(manifest.preface.slug, "preface");
    assert_eq!(manifest.parts[0].id, "part01");
    assert_eq!(manifest.parts[0].total_labels, 4);
    assert_eq!(manifest.parts[0].verified_labels, 1);
    assert_eq!(manifest.parts[1].total_labels, 1);

    let page: PagePayload = read_json(&options.out.join("pages/part01/core/01-logic.json"));
    assert_eq!(page.part_number, "I");
    assert_eq!(
        page.prev.as_ref().map(|prev| prev.slug.as_str()),
        Some("preface")
    );
    assert_eq!(
        page.next.as_ref().map(|next| next.slug.as_str()),
        Some("part01/core/02-sets")
    );
    assert_eq!(page.headings.len(), 3);
    assert_eq!(page.headings[2].id, "1-2-connectives");
    // The body lives beside the metadata so the browser parses HTML instead of a JSON string.
    assert!(page.html.is_empty());
    let html = read_text(&options.out.join("pages/part01/core/01-logic.html"));
    assert!(html.contains("/read/part01/core/02-sets#def:subset"));
    assert!(html.contains("data-ref=\"def:subset\""));
    assert!(html.contains("data-ref=\"sec:proofs\""));
    assert!(html.contains("data-label=\"thm:pythagoras\""));
    assert!(html.contains("data-lean-status=\"verified\""));
    assert!(
        html.contains("data-lean-region-key=\"/lean/Foundations/LogicAndProof.lean#pythagoras\"")
    );
    assert!(html.contains("href=\"https://example.com/x\""));
    assert!(html.contains("id=\"1-2-connectives\""));
    assert!(!html.contains("<style"));
    assert_eq!(page.lean_labels.len(), 1);

    // One file per label and per part: the server streams these bytes unchanged.
    let theorem: RefPreview = read_json(&options.out.join("refs/thm:pythagoras.json"));
    assert_eq!(theorem.href, "/read/part01/core/01-logic#thm:pythagoras");
    assert_eq!(theorem.kind, "theorem");
    assert_eq!(theorem.number.as_deref(), Some("1.1"));
    assert_eq!(theorem.lean_refs.len(), 1);
    assert!(options.out.join("refs/sec:proofs.json").is_file());
    let figure: RefPreview = read_json(&options.out.join("refs/fig:diagram.json"));
    assert_eq!(figure.number.as_deref(), Some("1"));
    assert_eq!(figure.title.as_deref(), Some("A diagram"));

    let blueprint: BlueprintResponse = read_json(&options.out.join("blueprint/part01.json"));
    assert_eq!(blueprint.summary.total, 3);
    assert_eq!(blueprint.summary.verified, 1);
    assert_eq!(blueprint.summary.informal, 2);
    assert_eq!(blueprint.by_part.len(), 2);
    assert_eq!(blueprint.edges.len(), 2);
    assert!(
        blueprint
            .edges
            .iter()
            .any(|edge| edge.from == "thm:pythagoras" && edge.to == "def:subset")
    );
    assert!(
        blueprint
            .edges
            .iter()
            .any(|edge| edge.from == "def:subset" && edge.to == "thm:pythagoras")
    );

    assert!(options.out.join("typst.css").is_file());
    assert!(options.out.join("diagrams/all.svg").is_file());
    assert!(options.out.join("lean/index.json").is_file());
    // Module payloads are build input: the published tree only carries the responses.
    assert!(!options.out.join("lean/modules").exists());
    let decl: LeanDeclResponse = read_json(&options.out.join(format!(
        "lean/decls/{}.json",
        notes_core::lean::payload_key("Foundations.LogicAndProof.pythagoras")
    )));
    assert_eq!(decl.decl.name, "Foundations.LogicAndProof.pythagoras");
    assert_eq!(decl.decl.status, LeanStatus::Verified);
    assert_eq!(decl.book_targets.len(), 1);
    let region: LeanRegionResponse = read_json(&options.out.join(format!(
        "lean/regions/{}.json",
        notes_core::lean::payload_key("/lean/Foundations/LogicAndProof.lean#pythagoras")
    )));
    assert_eq!(region.region, "pythagoras");
    assert_eq!(region.decls.len(), 1);
    // Both reader views are pre-rendered: the module without states, the states flattened.
    let view: LeanModuleData = read_json(
        &options
            .out
            .join("lean/views/Foundations.LogicAndProof.json"),
    );
    assert_eq!(view.decls.len(), 1);
    assert!(view.decls[0].tactic_states.is_empty());
    let tactics: LeanTacticsResponse = read_json(
        &options
            .out
            .join("lean/tactics/Foundations.LogicAndProof.json"),
    );
    assert_eq!(tactics.module, "Foundations.LogicAndProof");
    assert_eq!(tactics.states.len(), 1);
    assert_eq!(tactics.states[0].line, 4);

    let engine = SearchEngine::open(&options.out.join("tantivy")).expect("search");
    let response = engine
        .search(&SearchParams {
            query: "Pythagoras",
            kind: None,
            part: None,
            status: None,
            limit: 10,
        })
        .expect("search");
    assert!(
        response
            .hits
            .iter()
            .any(|hit| hit.hit_type.as_str() == "env")
    );
    assert!(
        response
            .hits
            .iter()
            .any(|hit| hit.hit_type.as_str() == "lean")
    );
    let filtered = engine
        .search(&SearchParams {
            query: "Subset",
            kind: Some("definition"),
            part: Some("part01"),
            status: None,
            limit: 10,
        })
        .expect("filtered search");
    assert_eq!(filtered.total, 1);
    assert_eq!(filtered.hits[0].hit_type.as_str(), "env");
}

#[test]
fn builds_without_lean_index() {
    let fixture = Fixture::new(false, false);
    let options = fixture.options();
    let report = build(&options).expect("build");
    assert_eq!(report.lean_modules, 0);
    assert_eq!(report.lean_decls, 0);
    assert!(
        report
            .warnings
            .iter()
            .any(|warning| warning.contains("Lean"))
    );
    let manifest: BookManifest = read_json(&options.out.join("manifest.json"));
    assert_eq!(manifest.stats.lean_decls, 0);
    assert_eq!(manifest.stats.verified_labels, 0);
    let page: PagePayload = read_json(&options.out.join("pages/part01/core/01-logic.json"));
    assert!(page.html.is_empty());
    let html = read_text(&options.out.join("pages/part01/core/01-logic.html"));
    assert!(html.contains("data-lean-status=\"none\""));
    assert!(page.lean_labels.is_empty());
    assert!(options.out.join("lean").is_dir());
}

#[test]
fn strict_refs_rejects_missing_labels() {
    let fixture = Fixture::new(true, true);
    let mut options = fixture.options();
    options.strict_refs = true;
    let error = build(&options).expect_err("strict build must fail");
    assert!(matches!(
        error,
        BuildError::MissingBookRefs { count: 1, .. }
    ));
    options.strict_refs = false;
    let report = build(&options).expect("non-strict build");
    assert!(
        report
            .warnings
            .iter()
            .any(|warning| warning.contains("missing:label"))
    );
}

#[test]
fn blueprint_only_matches_full_build_without_rich_lean_inputs() {
    let fixture = Fixture::new(true, false);
    let full_options = fixture.options();
    build(&full_options).expect("full build baseline");
    fs::remove_dir_all(fixture.root.path().join("lean-index")).expect("remove rich index");
    fs::write(
        full_options.out.join("sentinel.txt"),
        "preserve full-site output",
    )
    .expect("full-site sentinel");

    let blueprint_options = fixture.blueprint_options(false);
    let report = build_blueprint_only(&blueprint_options).expect("Blueprint-only build");
    assert_eq!(report.pages, 4);
    assert_eq!(report.labels, 5);
    assert_eq!(report.nodes, 3);

    for part in ["part01", "part02"] {
        let expected: serde_json::Value =
            read_json(&full_options.out.join(format!("blueprint/{part}.json")));
        let actual: serde_json::Value =
            read_json(&blueprint_options.blueprint_out.join(format!("{part}.json")));
        assert_eq!(actual, expected, "Blueprint payload for {part}");
    }
    assert_eq!(
        read_text(&full_options.out.join("sentinel.txt")),
        "preserve full-site output"
    );
    assert!(!blueprint_options.blueprint_out.join("blueprint").exists());
}

#[test]
fn blueprint_only_strict_refs_validate_compact_book_refs() {
    let fixture = Fixture::new(true, true);
    fs::remove_dir_all(fixture.root.path().join("lean-index")).expect("remove rich index");
    let mut options = fixture.blueprint_options(true);
    let error = build_blueprint_only(&options).expect_err("strict standalone build");
    assert!(matches!(
        error,
        BuildError::MissingBookRefs { count: 1, .. }
    ));

    options.strict_refs = false;
    let report = build_blueprint_only(&options).expect("non-strict standalone build");
    assert!(
        report
            .warnings
            .iter()
            .any(|warning| warning.contains("missing:label"))
    );
}

#[test]
fn blueprint_only_normalizes_badges_before_status_and_decl_order() {
    let fixture = Fixture::new(false, false);
    let compact_refs = json!({
        "book_refs": {
            "thm:pythagoras": [
                {
                    "decl": "Z.duplicate",
                    "short_name": "duplicate",
                    "module": "Z.Module",
                    "file": "/lean/Z.lean",
                    "kind": "theorem",
                    "status": "verified",
                    "start_line": 10,
                    "end_line": 11
                },
                {
                    "decl": "A.first",
                    "short_name": "first",
                    "module": "A.Module",
                    "file": "/lean/A.lean",
                    "kind": "theorem",
                    "status": "stated",
                    "start_line": 2,
                    "end_line": 3
                },
                {
                    "decl": "Z.duplicate",
                    "short_name": "duplicate-again",
                    "module": "A.Alias",
                    "file": "/lean/A/Alias.lean",
                    "kind": "theorem",
                    "status": "stated",
                    "start_line": 1,
                    "end_line": 1
                }
            ]
        }
    });
    fs::write(
        fixture.root.path().join("blueprint-refs.json"),
        serde_json::to_string_pretty(&compact_refs).expect("compact refs"),
    )
    .expect("write compact refs");

    let options = fixture.blueprint_options(false);
    build_blueprint_only(&options).expect("standalone build");
    let blueprint: BlueprintResponse = read_json(&options.blueprint_out.join("part01.json"));
    let theorem = blueprint
        .nodes
        .iter()
        .find(|node| node.id == "thm:pythagoras")
        .expect("theorem node");
    assert_eq!(theorem.status, LabelStatus::Verified);
    assert_eq!(
        theorem.lean_decls,
        vec!["A.first".to_string(), "Z.duplicate".to_string()]
    );
}

#[test]
fn rebuild_replaces_previous_tree() {
    let fixture = Fixture::new(false, false);
    let options = fixture.options();
    build(&options).expect("first build");
    let parent = options.out.parent().expect("parent").to_path_buf();
    let before: Vec<PathBuf> = fs::read_dir(&parent)
        .expect("read parent")
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.starts_with(".web-data"))
        })
        .collect();
    assert!(before.is_empty(), "staging directories leaked: {before:?}");
    fs::write(
        options.web_raw.join("book-structure.json"),
        structure().replace("Math Notes", "Math Notes Revised"),
    )
    .expect("structure rewrite");
    build(&options).expect("second build");
    let manifest: BookManifest = read_json(&options.out.join("manifest.json"));
    assert_eq!(manifest.title, "Math Notes Revised");
}

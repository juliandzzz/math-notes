//! HTTP API response contracts served by `notes-server`.

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::book::Division;
use crate::lean::{LabelStatus, LeanDeclData, LeanModuleSummary, LeanRefBadge, LeanStatus};

/// Kind of a search hit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum HitType {
    Page,
    Env,
    Lean,
}

impl HitType {
    /// Stable wire representation.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Page => "page",
            Self::Env => "env",
            Self::Lean => "lean",
        }
    }

    /// Parse the wire representation.
    #[must_use]
    pub fn from_code(code: &str) -> Option<Self> {
        match code {
            "page" => Some(Self::Page),
            "env" => Some(Self::Env),
            "lean" => Some(Self::Lean),
            _ => None,
        }
    }
}

/// Lean status exposed on search hits: `verified`, `stated` or `none`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum SearchLeanStatus {
    Verified,
    Stated,
    None,
}

impl SearchLeanStatus {
    /// Stable wire representation.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Verified => "verified",
            Self::Stated => "stated",
            Self::None => "none",
        }
    }

    /// Parse the wire representation.
    #[must_use]
    pub fn from_code(code: &str) -> Option<Self> {
        match code {
            "verified" => Some(Self::Verified),
            "stated" => Some(Self::Stated),
            "none" => Some(Self::None),
            _ => None,
        }
    }

    /// Convert from the status of all Lean declarations attached to a label.
    #[must_use]
    pub const fn from_label_status(status: LabelStatus) -> Self {
        match status {
            LabelStatus::Verified => Self::Verified,
            LabelStatus::Stated => Self::Stated,
            LabelStatus::Informal => Self::None,
        }
    }

    /// Convert from a single Lean declaration status.
    #[must_use]
    pub const fn from_lean_status(status: LeanStatus) -> Self {
        match status {
            LeanStatus::Verified => Self::Verified,
            LeanStatus::Stated => Self::Stated,
        }
    }
}

/// Aggregate statistics for a built site.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ManifestStats {
    pub parts: usize,
    pub pages: usize,
    pub labels: usize,
    pub lean_modules: usize,
    pub lean_decls: usize,
    pub verified_labels: usize,
    pub stated_labels: usize,
}

/// Summary of a page in the navigation manifest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PageSummary {
    pub slug: String,
    pub title: String,
    pub division: Division,
    pub chapter_num: Option<u32>,
    pub label_count: usize,
    pub verified_count: usize,
}

/// Summary of a part in the navigation manifest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PartSummary {
    pub id: String,
    pub number: String,
    pub title: String,
    pub total_labels: usize,
    pub verified_labels: usize,
    pub stated_labels: usize,
    pub pages: Vec<PageSummary>,
}

/// `/api/manifest` response and the on-disk `manifest.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BookManifest {
    pub title: String,
    pub subtitle: String,
    pub build_id: String,
    pub stats: ManifestStats,
    pub preface: PageSummary,
    pub parts: Vec<PartSummary>,
}

/// A heading in the right-hand table of contents.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Heading {
    pub id: String,
    pub text: String,
    pub level: u8,
}

/// Previous or next page in reading order.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PageNav {
    pub slug: String,
    pub title: String,
    pub part_number: String,
}

/// `/api/page/{slug}` response and the on-disk `pages/<slug>.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PagePayload {
    pub slug: String,
    pub part_id: String,
    pub part_number: String,
    pub part_title: String,
    pub division: Division,
    pub chapter_num: Option<u32>,
    pub title: String,
    pub html: String,
    pub headings: Vec<Heading>,
    pub prev: Option<PageNav>,
    pub next: Option<PageNav>,
    pub lean_labels: BTreeMap<String, Vec<LeanRefBadge>>,
}

/// `/api/ref/{label}` response and a value in `refs.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct RefPreview {
    pub label: String,
    pub slug: String,
    pub href: String,
    pub kind: String,
    pub number: Option<String>,
    pub title: Option<String>,
    pub preview_html: String,
    pub lean_refs: Vec<LeanRefBadge>,
}

/// A single full-text search hit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SearchHit {
    pub id: String,
    pub hit_type: HitType,
    pub kind: String,
    pub title: String,
    pub subtitle: Option<String>,
    pub snippet: String,
    pub href: String,
    pub part_id: Option<String>,
    pub part_number: Option<String>,
    pub lean_status: SearchLeanStatus,
    pub lean_decl: Option<String>,
}

/// `/api/search` response.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SearchResponse {
    pub query: String,
    pub total: usize,
    pub hits: Vec<SearchHit>,
}

/// `/api/lean/modules` response.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanModulesResponse {
    pub modules: Vec<LeanModuleSummary>,
}

/// `/api/lean/decl/{decl}` response.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanDeclResponse {
    pub decl: LeanDeclData,
    pub book_targets: Vec<RefPreview>,
}

/// `/api/lean/label/{label}` response.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanLabelResponse {
    pub label: String,
    pub decls: Vec<LeanDeclData>,
}

/// `/api/lean/region?path=...&region=...` response.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanRegionResponse {
    pub file: String,
    pub region: String,
    pub start_line: u32,
    pub end_line: u32,
    pub source: String,
    pub decls: Vec<LeanDeclData>,
}

/// Aggregate blueprint counters.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlueprintSummary {
    pub total: usize,
    pub verified: usize,
    pub stated: usize,
    pub informal: usize,
}

/// Per-part blueprint counters.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlueprintPart {
    pub part_id: String,
    pub part_number: String,
    pub title: String,
    pub total: usize,
    pub verified: usize,
    pub stated: usize,
    pub informal: usize,
}

/// A node in the formalization dependency graph.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlueprintNode {
    pub id: String,
    pub label: String,
    pub slug: String,
    pub part_id: String,
    pub kind: String,
    pub number: Option<String>,
    pub title: String,
    pub status: LabelStatus,
    pub lean_decls: Vec<String>,
}

/// A directed dependency edge between two blueprint labels.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlueprintEdge {
    pub from: String,
    pub to: String,
}

/// `/api/blueprint` response and the on-disk `blueprint.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BlueprintResponse {
    pub summary: BlueprintSummary,
    pub by_part: Vec<BlueprintPart>,
    pub nodes: Vec<BlueprintNode>,
    pub edges: Vec<BlueprintEdge>,
}

/// `/api/health` response.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HealthResponse {
    pub ok: bool,
    pub pages: usize,
    pub labels: usize,
    pub lean_decls: usize,
    pub lean_modules: usize,
    pub build_id: String,
}

/// `/internal/reload` response.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReloadResponse {
    pub ok: bool,
    pub build_id: String,
}

/// Machine-readable error body returned for API failures.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ApiErrorBody {
    /// Stable, machine-readable error code such as `not_found`.
    pub error: String,
    /// Human-readable explanation.
    pub message: String,
}

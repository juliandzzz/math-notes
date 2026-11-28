//! Data contracts for the Lean extractor output under `build/lean-index/`.

use std::collections::BTreeMap;

use percent_encoding::{AsciiSet, NON_ALPHANUMERIC, utf8_percent_encode};
use serde::{Deserialize, Serialize};

/// Characters kept verbatim in a per-key payload file name.
const PAYLOAD_KEY_SET: &AsciiSet = &NON_ALPHANUMERIC.remove(b'.').remove(b'_').remove(b'-');

/// File stem of the pre-rendered payload for a declaration name or `path#region` key.
///
/// Lean names carry `«»`, `:`, `/` and dots, so the builder and the server agree on one
/// injective, readable encoding instead of sharing an index.
#[must_use]
pub fn payload_key(key: &str) -> String {
    utf8_percent_encode(key, PAYLOAD_KEY_SET).to_string()
}

/// Verification status of a single Lean declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum LeanStatus {
    Verified,
    Stated,
}

impl LeanStatus {
    /// Stable wire representation.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Verified => "verified",
            Self::Stated => "stated",
        }
    }
}

/// Status of a book label with respect to formalization.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum LabelStatus {
    Verified,
    Stated,
    Informal,
}

impl LabelStatus {
    /// Stable wire representation.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Verified => "verified",
            Self::Stated => "stated",
            Self::Informal => "informal",
        }
    }

    /// Derive the label status from all Lean declarations attached to it.
    ///
    /// A label is `verified` as soon as one attached declaration is verified,
    /// `stated` when it is only attached to stated declarations, and
    /// `informal` when nothing formal is attached.
    #[must_use]
    pub fn from_badges(badges: &[LeanRefBadge]) -> Self {
        if badges.iter().any(|b| b.status == LeanStatus::Verified) {
            Self::Verified
        } else if badges.is_empty() {
            Self::Informal
        } else {
            Self::Stated
        }
    }
}

/// Kind of a Lean token produced by the extractor.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum LeanTokenKind {
    Keyword,
    Ident,
    Const,
    Tactic,
    Type,
    Comment,
    String,
    Number,
    Operator,
}

/// A hypothesis in a Lean tactic goal.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanHypothesis {
    pub names: Vec<String>,
    #[serde(rename = "type")]
    pub ty: String,
    pub value: Option<String>,
}

/// A single Lean tactic goal.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanGoal {
    pub tag: Option<String>,
    pub hypotheses: Vec<LeanHypothesis>,
    pub target: String,
}

/// Tactic state before and after a tactic invocation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanTacticState {
    pub line: u32,
    pub col: u32,
    pub end_line: u32,
    pub end_col: u32,
    pub goals_before: Vec<LeanGoal>,
    pub goals_after: Vec<LeanGoal>,
}

/// A syntax-highlighted Lean token.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanToken {
    /// 1-based line number.
    pub line: u32,
    /// 0-based character offset within the line.
    pub col: u32,
    pub end_col: u32,
    pub text: String,
    pub kind: LeanTokenKind,
    pub target_decl: Option<String>,
    pub target_url: Option<String>,
    pub is_local_module: bool,
    pub type_info: Option<String>,
    pub doc: Option<String>,
}

/// Badge shown next to a book label that has formal content.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanRefBadge {
    pub decl: String,
    pub short_name: String,
    pub module: String,
    pub file: String,
    pub kind: String,
    pub status: LeanStatus,
    pub start_line: u32,
    pub end_line: u32,
}

/// Declaration summary stored in `lean-index/index.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanDeclSummary {
    pub name: String,
    pub short_name: String,
    pub kind: String,
    pub status: LeanStatus,
    pub start_line: u32,
    pub end_line: u32,
    pub signature: String,
    #[serde(default)]
    pub book_refs: Vec<String>,
}

/// Module summary stored in `lean-index/index.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanModuleSummary {
    pub module: String,
    pub file: String,
    pub decl_count: usize,
    pub verified_count: usize,
    pub stated_count: usize,
    #[serde(default)]
    pub decls: Vec<LeanDeclSummary>,
}

/// A source region referenced from a Lean file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanRegionEntry {
    pub file: String,
    pub region: String,
    pub start_line: u32,
    pub end_line: u32,
    pub source: String,
    #[serde(default)]
    pub decls: Vec<String>,
}

/// Region entry within a per-module file.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanModuleRegion {
    pub start_line: u32,
    pub end_line: u32,
    #[serde(default)]
    pub decls: Vec<String>,
}

/// Full declaration payload stored in `lean-index/modules/<module>.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanDeclData {
    pub name: String,
    pub short_name: String,
    pub kind: String,
    pub module: String,
    pub file: String,
    pub start_line: u32,
    pub end_line: u32,
    pub status: LeanStatus,
    pub signature: String,
    pub doc: Option<String>,
    #[serde(default)]
    pub book_refs: Vec<String>,
    #[serde(default)]
    pub regions: Vec<String>,
    pub source: String,
    #[serde(default)]
    pub tokens: Vec<LeanToken>,
    #[serde(default)]
    pub tactic_states: Vec<LeanTacticState>,
}

/// Per-module payload stored in `lean-index/modules/<module>.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanModuleData {
    pub module: String,
    pub file: String,
    pub source: String,
    #[serde(default)]
    pub decls: Vec<LeanDeclData>,
    #[serde(default)]
    pub regions: BTreeMap<String, LeanModuleRegion>,
}

/// Tactic states for a whole module. Served separately because goal snapshots repeat
/// every hypothesis on every step and dominate the per-module payload.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanTacticsResponse {
    pub module: String,
    #[serde(default)]
    pub states: Vec<LeanTacticState>,
}

/// Root object of `lean-index/index.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanIndexFile {
    pub generated_at: String,
    pub lean_version: String,
    #[serde(default)]
    pub modules: Vec<LeanModuleSummary>,
    #[serde(default)]
    pub book_refs: BTreeMap<String, Vec<LeanRefBadge>>,
    #[serde(default)]
    pub regions: BTreeMap<String, LeanRegionEntry>,
    #[serde(default)]
    pub decl_to_module: BTreeMap<String, String>,
}

impl LeanIndexFile {
    /// An index representing a project without extracted Lean data.
    #[must_use]
    pub fn empty() -> Self {
        Self {
            generated_at: String::new(),
            lean_version: String::new(),
            modules: Vec::new(),
            book_refs: BTreeMap::new(),
            regions: BTreeMap::new(),
            decl_to_module: BTreeMap::new(),
        }
    }

    /// Number of declarations across all modules.
    #[must_use]
    pub fn decl_count(&self) -> usize {
        self.modules.iter().map(|m| m.decl_count).sum()
    }
}

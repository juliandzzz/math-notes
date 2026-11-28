//! Loaded server state and its atomic reload unit.

use std::collections::{BTreeMap, HashSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use notes_core::LeanDeclResponse;
use notes_core::api::{BookManifest, PageSummary, RefPreview};
use notes_core::lean::{
    LeanDeclData, LeanIndexFile, LeanModuleSummary, LeanRegionEntry, payload_key,
};
use notes_core::search::{SearchEngine, SearchError};
use thiserror::Error;

/// Filesystem locations needed to load and reload a server.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Config {
    pub data_dir: PathBuf,
    pub web_dist: PathBuf,
    pub downloads_dir: PathBuf,
}

/// Failure while loading web data.
#[derive(Debug, Error)]
pub enum StateError {
    #[error("failed to read {path}: {source}")]
    Read {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },
    #[error("failed to parse {path}: {source}")]
    Json {
        path: PathBuf,
        #[source]
        source: serde_json::Error,
    },
    #[error("page `{0}` not found")]
    PageNotFound(String),
    #[error("reference `{0}` not found")]
    RefNotFound(String),
    #[error("blueprint for part `{0}` not found")]
    BlueprintNotFound(String),
    #[error("Lean module `{0}` not found")]
    ModuleNotFound(String),
    #[error("Lean declaration `{0}` not found")]
    DeclNotFound(String),
    #[error("Lean region `{0}` not found")]
    RegionNotFound(String),
    #[error("search index: {0}")]
    Search(#[from] SearchError),
}

/// What the server must keep resident to route requests.
///
/// Documents (pages, refs, blueprint parts, Lean module payloads) stay on disk: the builder
/// already wrote them in their wire format, so they are streamed, never parsed, except for
/// the per-module payload behind declaration, label and region responses, which is read and
/// parsed per request. Only these indexes are resident, and they are small: decl -> module,
/// label -> decls, region entries, module names and the module listing.
pub struct SiteState {
    pub manifest: BookManifest,
    pub label_decls: BTreeMap<String, Vec<String>>,
    pub decl_to_module: BTreeMap<String, String>,
    pub regions: BTreeMap<String, LeanRegionEntry>,
    pub lean_modules: Vec<LeanModuleSummary>,
    pub module_names: HashSet<String>,
    pub search: SearchEngine,
    pub data_dir: PathBuf,
    pub web_dist: PathBuf,
    pub downloads_dir: PathBuf,
    pub typst_css: Option<PathBuf>,
}

/// Handlers share one atomically swappable state.
pub type SharedState = Arc<arc_swap::ArcSwap<SiteState>>;

impl SiteState {
    /// Load every artifact from `config.data_dir`.
    pub fn load(config: &Config) -> Result<Self, StateError> {
        let manifest: BookManifest = read_json(&config.data_dir.join("manifest.json"))?;
        let lean_dir = config.data_dir.join("lean");
        let lean_index: LeanIndexFile = if lean_dir.join("index.json").is_file() {
            read_json(&lean_dir.join("index.json"))?
        } else {
            LeanIndexFile::empty()
        };
        // Module payloads stay on disk and are parsed per request: the corpus is 85 MB of
        // JSON, parsing one module takes ~1.5 ms, and only declaration, label and region
        // requests need it, so keeping parsed modules resident buys nothing.
        let mut label_decls: BTreeMap<String, Vec<String>> = BTreeMap::new();
        for (label, badges) in &lean_index.book_refs {
            let entry = label_decls.entry(label.clone()).or_default();
            for badge in badges {
                push_unique(entry, &badge.decl);
            }
        }
        for names in label_decls.values_mut() {
            names.sort();
        }
        let lean_modules: Vec<LeanModuleSummary> = lean_index
            .modules
            .iter()
            .map(|module| LeanModuleSummary {
                decls: Vec::new(),
                ..module.clone()
            })
            .collect();
        let module_names: HashSet<String> = lean_index
            .modules
            .iter()
            .map(|module| module.module.clone())
            .collect();
        let search = SearchEngine::open(&config.data_dir.join("tantivy"))?;
        let typst_css = config.data_dir.join("typst.css");
        Ok(Self {
            manifest,
            label_decls,
            decl_to_module: lean_index.decl_to_module,
            regions: lean_index.regions,
            lean_modules,
            module_names,
            search,
            data_dir: config.data_dir.clone(),
            web_dist: config.web_dist.clone(),
            downloads_dir: config.downloads_dir.clone(),
            typst_css: typst_css.is_file().then_some(typst_css),
        })
    }

    /// Build id of the currently loaded bundle.
    #[must_use]
    pub fn build_id(&self) -> &str {
        &self.manifest.build_id
    }

    /// Look up a page summary for navigation or title injection.
    #[must_use]
    pub fn page_summary(&self, slug: &str) -> Option<&PageSummary> {
        if self.manifest.preface.slug == slug {
            return Some(&self.manifest.preface);
        }
        self.manifest
            .parts
            .iter()
            .flat_map(|part| part.pages.iter())
            .find(|page| page.slug == slug)
    }

    /// Read a page payload as the exact bytes the builder wrote.
    ///
    /// The file already is the wire format, so the server never parses a page: it routes
    /// and streams. Parsing 110 KB per view and caching parsed copies only bought memory
    /// pressure, not speed.
    pub async fn page(&self, slug: &str) -> Result<Vec<u8>, StateError> {
        let path = self.data_dir.join("pages").join(format!("{slug}.json"));
        tokio::fs::read(&path)
            .await
            .map_err(|source| match source.kind() {
                std::io::ErrorKind::NotFound => StateError::PageNotFound(slug.to_string()),
                _ => StateError::Read { path, source },
            })
    }

    /// Read the article body of a page (pre-rendered HTML, served as `text/html`).
    pub async fn page_html(&self, slug: &str) -> Result<Vec<u8>, StateError> {
        let path = self.data_dir.join("pages").join(format!("{slug}.html"));
        tokio::fs::read(&path)
            .await
            .map_err(|source| match source.kind() {
                std::io::ErrorKind::NotFound => StateError::PageNotFound(slug.to_string()),
                _ => StateError::Read { path, source },
            })
    }

    /// Read a Lean module without tactic states (the reader's module view).
    pub async fn lean_module_bytes(&self, module: &str) -> Result<Vec<u8>, StateError> {
        self.lean_view_bytes("views", module).await
    }

    /// Read the flattened tactic states of a module.
    pub async fn lean_tactics_bytes(&self, module: &str) -> Result<Vec<u8>, StateError> {
        self.lean_view_bytes("tactics", module).await
    }

    async fn lean_view_bytes(&self, kind: &str, module: &str) -> Result<Vec<u8>, StateError> {
        if !self.module_names.contains(module) {
            return Err(StateError::ModuleNotFound(module.to_string()));
        }
        let path = self
            .data_dir
            .join("lean")
            .join(kind)
            .join(format!("{module}.json"));
        tokio::fs::read(&path)
            .await
            .map_err(|source| match source.kind() {
                std::io::ErrorKind::NotFound => StateError::ModuleNotFound(module.to_string()),
                _ => StateError::Read { path, source },
            })
    }

    /// Read a reference preview as the bytes the builder wrote.
    pub async fn ref_bytes(&self, label: &str) -> Result<Vec<u8>, StateError> {
        let path = self.data_dir.join("refs").join(format!("{label}.json"));
        tokio::fs::read(&path)
            .await
            .map_err(|source| match source.kind() {
                std::io::ErrorKind::NotFound => StateError::RefNotFound(label.to_string()),
                _ => StateError::Read { path, source },
            })
    }

    /// Parse a reference preview, for the few callers that embed one in a larger response.
    pub async fn reference(&self, label: &str) -> Result<RefPreview, StateError> {
        let path = self.data_dir.join("refs").join(format!("{label}.json"));
        let bytes = tokio::fs::read(&path)
            .await
            .map_err(|source| match source.kind() {
                std::io::ErrorKind::NotFound => StateError::RefNotFound(label.to_string()),
                _ => StateError::Read {
                    path: path.clone(),
                    source,
                },
            })?;
        serde_json::from_slice(&bytes).map_err(|source| StateError::Json { path, source })
    }

    /// Read one part's blueprint as the bytes the builder wrote.
    pub async fn blueprint_bytes(&self, part_id: &str) -> Result<Vec<u8>, StateError> {
        let path = self
            .data_dir
            .join("blueprint")
            .join(format!("{part_id}.json"));
        tokio::fs::read(&path)
            .await
            .map_err(|source| match source.kind() {
                std::io::ErrorKind::NotFound => StateError::BlueprintNotFound(part_id.to_string()),
                _ => StateError::Read { path, source },
            })
    }

    /// Read the pre-rendered declaration response for `name`.
    ///
    /// The index decides whether the name exists, so the caller's string never reaches the
    /// filesystem unvalidated.
    pub async fn lean_decl_bytes(&self, name: &str) -> Result<Vec<u8>, StateError> {
        if !self.decl_to_module.contains_key(name) {
            return Err(StateError::DeclNotFound(name.to_string()));
        }
        self.lean_key_bytes("decls", name).await
    }

    /// Read one declaration, for label responses that embed several of them.
    pub async fn lean_decl(&self, name: &str) -> Result<LeanDeclData, StateError> {
        let path = self
            .data_dir
            .join("lean")
            .join("decls")
            .join(format!("{}.json", payload_key(name)));
        if !self.decl_to_module.contains_key(name) {
            return Err(StateError::DeclNotFound(name.to_string()));
        }
        let bytes = tokio::fs::read(&path)
            .await
            .map_err(|source| StateError::Read {
                path: path.clone(),
                source,
            })?;
        let response: LeanDeclResponse =
            serde_json::from_slice(&bytes).map_err(|source| StateError::Json { path, source })?;
        Ok(response.decl)
    }

    /// Read the pre-rendered region response for a `path#region` key.
    pub async fn lean_region_bytes(&self, key: &str) -> Result<Vec<u8>, StateError> {
        if !self.regions.contains_key(key) {
            return Err(StateError::RegionNotFound(key.to_string()));
        }
        self.lean_key_bytes("regions", key).await
    }

    async fn lean_key_bytes(&self, kind: &str, key: &str) -> Result<Vec<u8>, StateError> {
        let path = self
            .data_dir
            .join("lean")
            .join(kind)
            .join(format!("{}.json", payload_key(key)));
        tokio::fs::read(&path)
            .await
            .map_err(|source| StateError::Read { path, source })
    }
}

fn read_json<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T, StateError> {
    let bytes = std::fs::read(path).map_err(|source| StateError::Read {
        path: path.to_path_buf(),
        source,
    })?;
    serde_json::from_slice(&bytes).map_err(|source| StateError::Json {
        path: path.to_path_buf(),
        source,
    })
}

fn push_unique(values: &mut Vec<String>, value: &str) {
    if !values.iter().any(|existing| existing == value) {
        values.push(value.to_string());
    }
}

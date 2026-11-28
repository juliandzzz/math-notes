//! Loading, validation and badge construction for the Lean extractor output.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::Path;

use notes_core::lean::{
    LabelStatus, LeanDeclData, LeanDeclSummary, LeanIndexFile, LeanModuleData, LeanModuleSummary,
    LeanRefBadge, LeanStatus,
};

use crate::error::BuildError;
use crate::fsutil::read_json;

#[derive(serde::Deserialize)]
struct BookRefsFile {
    book_refs: BTreeMap<String, Vec<LeanRefBadge>>,
}

/// Lean data used during a build.
#[derive(Debug)]
pub(crate) struct LeanData {
    pub(crate) index: LeanIndexFile,
    pub(crate) present: bool,
    pub(crate) module_count: usize,
    pub(crate) decl_count: usize,
    pub(crate) decls: Vec<LeanDeclData>,
    pub(crate) badges: BTreeMap<String, Vec<LeanRefBadge>>,
    pub(crate) label_status: BTreeMap<String, LabelStatus>,
    pub(crate) region_status: BTreeMap<String, LabelStatus>,
    pub(crate) referenced_labels: BTreeSet<String>,
    /// Digest of all Lean index and module payloads, folded into the build id.
    pub(crate) digest: String,
    pub(crate) warnings: Vec<String>,
}

/// Load `lean-index/` if it exists.
pub(crate) fn load(dir: &Path) -> Result<LeanData, BuildError> {
    let index_path = dir.join("index.json");
    if !index_path.is_file() {
        return Ok(LeanData::empty(format!(
            "Lean index not found at {}; building with 0 Lean declarations",
            index_path.display()
        )));
    }
    let index: LeanIndexFile = read_json(&index_path)?;
    let mut hasher = blake3::Hasher::new();
    let index_bytes = serde_json::to_vec(&index).map_err(|source| BuildError::Json {
        path: index_path.clone(),
        source,
    })?;
    hasher.update(&index_bytes);
    let mut warnings = Vec::new();
    let mut decls = Vec::new();
    let mut decl_status: BTreeMap<String, LeanStatus> = BTreeMap::new();
    for module in &index.modules {
        if !safe_module_name(&module.module) {
            return Err(BuildError::InvalidLeanModule(module.module.clone()));
        }
        let path = dir.join("modules").join(format!("{}.json", module.module));
        if !path.is_file() {
            return Err(BuildError::MissingLeanModule {
                module: module.module.clone(),
                path,
            });
        }
        let data: LeanModuleData = read_json(&path)?;
        let module_bytes = serde_json::to_vec(&data).map_err(|source| BuildError::Json {
            path: path.clone(),
            source,
        })?;
        hasher.update(&module_bytes);
        if data.module != module.module {
            warnings.push(format!(
                "module file {} declares module `{}` but index says `{}`",
                path.display(),
                data.module,
                module.module
            ));
        }
        if data.decls.len() != module.decl_count {
            warnings.push(format!(
                "module `{}` has {} declarations on disk but index records {}",
                module.module,
                data.decls.len(),
                module.decl_count
            ));
        }
        for decl in &module.decls {
            decl_status.insert(decl.name.clone(), decl.status);
        }
        for decl in &data.decls {
            decl_status.insert(decl.name.clone(), decl.status);
            decls.push(decl.clone());
        }
    }
    decls.sort_by(|left, right| left.name.cmp(&right.name));
    let mut badges = index.book_refs.clone();
    for module in &index.modules {
        for decl in &module.decls {
            for label in &decl.book_refs {
                push_badge(&mut badges, label, badge_from_summary(decl, module));
            }
        }
    }
    for decl in &decls {
        for label in &decl.book_refs {
            push_badge(&mut badges, label, badge_from_decl(decl));
        }
    }
    normalize_badges(&mut badges);
    let mut label_status = BTreeMap::new();
    for (label, badges_for_label) in &badges {
        label_status.insert(label.clone(), LabelStatus::from_badges(badges_for_label));
    }
    let mut region_status = BTreeMap::new();
    for (key, region) in &index.regions {
        let mut verified = false;
        let mut stated = false;
        for name in &region.decls {
            match decl_status.get(name) {
                Some(LeanStatus::Verified) => verified = true,
                Some(LeanStatus::Stated) => stated = true,
                None => {}
            }
        }
        let status = if verified {
            LabelStatus::Verified
        } else if stated {
            LabelStatus::Stated
        } else {
            LabelStatus::Informal
        };
        region_status.insert(key.clone(), status);
    }
    let mut referenced_labels = BTreeSet::new();
    referenced_labels.extend(index.book_refs.keys().cloned());
    for module in &index.modules {
        for decl in &module.decls {
            referenced_labels.extend(decl.book_refs.iter().cloned());
        }
    }
    for decl in &decls {
        referenced_labels.extend(decl.book_refs.iter().cloned());
    }
    let module_count = index.modules.len();
    let decl_count = index.decl_count();
    Ok(LeanData {
        index,
        present: true,
        module_count,
        decl_count,
        decls,
        badges,
        label_status,
        region_status,
        referenced_labels,
        digest: hasher.finalize().to_hex().to_string(),
        warnings,
    })
}

/// Read only the compact book-reference map, without opening the Lean index or modules.
pub(crate) fn load_book_refs(
    path: &Path,
) -> Result<BTreeMap<String, Vec<LeanRefBadge>>, BuildError> {
    let file: BookRefsFile = read_json(path)?;
    let mut badges = file.book_refs;
    normalize_badges(&mut badges);
    Ok(badges)
}

impl LeanData {
    fn empty(warning: String) -> Self {
        Self {
            index: LeanIndexFile::empty(),
            present: false,
            module_count: 0,
            decl_count: 0,
            decls: Vec::new(),
            badges: BTreeMap::new(),
            label_status: BTreeMap::new(),
            region_status: BTreeMap::new(),
            referenced_labels: BTreeSet::new(),
            digest: String::new(),
            warnings: vec![warning],
        }
    }
}

fn safe_module_name(module: &str) -> bool {
    !module.is_empty()
        && module
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '.' | '_' | '-' | '\''))
}

fn badge_from_summary(decl: &LeanDeclSummary, module: &LeanModuleSummary) -> LeanRefBadge {
    LeanRefBadge {
        decl: decl.name.clone(),
        short_name: decl.short_name.clone(),
        module: module.module.clone(),
        file: module.file.clone(),
        kind: decl.kind.clone(),
        status: decl.status,
        start_line: decl.start_line,
        end_line: decl.end_line,
    }
}

fn badge_from_decl(decl: &LeanDeclData) -> LeanRefBadge {
    LeanRefBadge {
        decl: decl.name.clone(),
        short_name: decl.short_name.clone(),
        module: decl.module.clone(),
        file: decl.file.clone(),
        kind: decl.kind.clone(),
        status: decl.status,
        start_line: decl.start_line,
        end_line: decl.end_line,
    }
}

fn push_badge(badges: &mut BTreeMap<String, Vec<LeanRefBadge>>, label: &str, badge: LeanRefBadge) {
    let entry = badges.entry(label.to_string()).or_default();
    if !entry.iter().any(|existing| existing.decl == badge.decl) {
        entry.push(badge);
    }
}

fn normalize_badges(badges: &mut BTreeMap<String, Vec<LeanRefBadge>>) {
    for badges_for_label in badges.values_mut() {
        let mut seen = HashSet::new();
        badges_for_label.retain(|badge| seen.insert(badge.decl.clone()));
        badges_for_label.sort_by(|left, right| {
            (left.module.as_str(), left.start_line, left.decl.as_str()).cmp(&(
                right.module.as_str(),
                right.start_line,
                right.decl.as_str(),
            ))
        });
    }
}

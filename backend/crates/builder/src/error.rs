//! Error type for a site build.

use std::path::PathBuf;

use notes_core::SearchError;
use thiserror::Error;

/// Failure while reading inputs, transforming pages or publishing the output.
#[derive(Debug, Error)]
pub enum BuildError {
    #[error("failed to read {path}: {source}")]
    Read {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },
    #[error("failed to write {path}: {source}")]
    Write {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },
    #[error("invalid JSON in {path}: {source}")]
    Json {
        path: PathBuf,
        #[source]
        source: serde_json::Error,
    },
    #[error("invalid book structure: {0}")]
    BookStructure(String),
    #[error("duplicate page slug `{0}` in book structure")]
    DuplicatePage(String),
    #[error("invalid page slug `{slug}`: {message}")]
    InvalidSlug { slug: String, message: String },
    #[error("missing HTML page for slug `{slug}` at {path}")]
    MissingPage { slug: String, path: PathBuf },
    #[error("HTML processing failed for `{slug}`: {message}")]
    Html { slug: String, message: String },
    #[error("Lean index references missing module file {path} for module `{module}`")]
    MissingLeanModule { module: String, path: PathBuf },
    #[error("invalid Lean module name `{0}`")]
    InvalidLeanModule(String),
    #[error("{count} Lean book reference(s) point to missing labels: {sample}")]
    MissingBookRefs { count: usize, sample: String },
    #[error("failed to copy {path}: {source}")]
    Copy {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },
    #[error("output path {0} has no usable parent directory")]
    NoParent(PathBuf),
    #[error("search index: {0}")]
    Search(#[from] SearchError),
}

//! Shared contracts and helpers for the math notes site.
//!
//! The crate deliberately contains only data shapes, validation and the
//! Tantivy search schema. Both `notes-builder` and `notes-server` depend on it so
//! producer and consumer cannot drift apart.

pub mod api;
pub mod book;
pub mod lean;
pub mod search;
pub mod slug;
pub mod text;

pub use api::*;
pub use book::*;
pub use lean::*;
pub use search::{
    DEFAULT_SEARCH_LIMIT, MAX_SEARCH_LIMIT, SearchDoc, SearchEngine, SearchError, SearchParams,
    build_index,
};
pub use slug::{
    MAX_LABEL_LEN, MAX_RELATIVE_PATH_LEN, MAX_SLUG_LEN, SlugError, canonical_href, encode_label,
    normalize_slug, validate_label, validate_relative_path,
};
pub use text::{collapse_whitespace, display_kind, escape_html, slugify_heading, truncate_chars};

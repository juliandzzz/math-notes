//! Build static web data or per-part Blueprint artifacts consumed by `notes-server`.
//!
//! Full-site builds read the Typst HTML bundle, rewrite semantic links and Lean
//! annotations, write per-page payloads plus a manifest and build a Tantivy
//! index. Full-site and Blueprint-only outputs are staged in sibling directories
//! and published with a rename so readers never observe a half-written tree.

mod build;
pub mod error;
mod fsutil;
pub mod html;
mod lean;

pub use build::{
    BlueprintBuildOptions, BlueprintBuildReport, BuildOptions, BuildReport, build,
    build_blueprint_only,
};
pub use error::BuildError;

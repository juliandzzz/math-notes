//! Slug, label and relative-path validation shared by the builder and the server.

use percent_encoding::{AsciiSet, NON_ALPHANUMERIC, utf8_percent_encode};
use thiserror::Error;

/// Maximum accepted length of a normalized slug.
pub const MAX_SLUG_LEN: usize = 512;
/// Maximum accepted length of a label.
pub const MAX_LABEL_LEN: usize = 256;
/// Maximum accepted length of a relative asset path.
pub const MAX_RELATIVE_PATH_LEN: usize = 1024;

/// Characters that stay literal inside a URL fragment.
const FRAGMENT_SET: &AsciiSet = &NON_ALPHANUMERIC
    .remove(b'-')
    .remove(b'.')
    .remove(b'_')
    .remove(b'~')
    .remove(b':')
    .remove(b'+')
    .remove(b'@');

/// Validation failure for slugs, labels and relative asset paths.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum SlugError {
    #[error("path is empty")]
    Empty,
    #[error("path is too long")]
    TooLong,
    #[error("path must be relative")]
    Absolute,
    #[error("path contains a backslash")]
    Backslash,
    #[error("path contains a control character")]
    Control,
    #[error("path contains an empty segment")]
    EmptySegment,
    #[error("path contains a parent-directory segment")]
    ParentSegment,
    #[error("path contains a disallowed character `{0}`")]
    InvalidChar(char),
    #[error("invalid label: {0}")]
    InvalidLabel(&'static str),
}

/// Normalize a page slug from untrusted input.
///
/// Leading, trailing and duplicate slashes are collapsed, `.` segments are
/// dropped, and any `..` segment is rejected. Only ASCII alphanumerics,
/// `-`, `_` and `.` are accepted inside a segment. The returned slug is safe
/// to use as a path below `pages/`.
pub fn normalize_slug(input: &str) -> Result<String, SlugError> {
    if input.is_empty() {
        return Err(SlugError::Empty);
    }
    if input.len() > MAX_SLUG_LEN {
        return Err(SlugError::TooLong);
    }
    if input.starts_with('/') {
        return Err(SlugError::Absolute);
    }
    if input.contains('\\') {
        return Err(SlugError::Backslash);
    }
    let mut out = String::with_capacity(input.len());
    let mut wrote_segment = false;
    for segment in input.split('/') {
        match segment {
            "" | "." => continue,
            ".." => return Err(SlugError::ParentSegment),
            _ => {}
        }
        if segment.chars().all(|c| c == '.') {
            return Err(SlugError::ParentSegment);
        }
        for c in segment.chars() {
            if c.is_control() {
                return Err(SlugError::Control);
            }
            if !(c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '.')) {
                return Err(SlugError::InvalidChar(c));
            }
        }
        if wrote_segment {
            out.push('/');
        }
        out.push_str(segment);
        wrote_segment = true;
    }
    if out.is_empty() {
        return Err(SlugError::Empty);
    }
    Ok(out)
}

/// Validate a book label used in URLs and HTML attributes.
///
/// Labels are Typst labels such as `thm:pythagoras` or `fig-1.2`. They may be
/// Unicode alphanumeric but must not contain whitespace, control characters or
/// path separators, which keeps them safe inside URL path segments.
pub fn validate_label(label: &str) -> Result<&str, SlugError> {
    if label.is_empty() {
        return Err(SlugError::InvalidLabel("label is empty"));
    }
    if label.len() > MAX_LABEL_LEN {
        return Err(SlugError::InvalidLabel("label is too long"));
    }
    for c in label.chars() {
        if c.is_control() || c.is_whitespace() {
            return Err(SlugError::InvalidLabel("label contains whitespace"));
        }
        if !(c.is_alphanumeric() || matches!(c, '-' | '_' | '.' | ':' | '+' | '@')) {
            return Err(SlugError::InvalidLabel(
                "label contains a disallowed character",
            ));
        }
    }
    Ok(label)
}

/// Percent-encode a label for use in a URL fragment.
#[must_use]
pub fn encode_label(label: &str) -> String {
    utf8_percent_encode(label, FRAGMENT_SET).to_string()
}

/// Canonical SPA link to a label on a page.
#[must_use]
pub fn canonical_href(slug: &str, label: &str) -> String {
    format!("/read/{slug}#{}", encode_label(label))
}

/// Validate a relative asset path below a trusted root directory.
///
/// The path must be relative, use `/` separators, contain no `.` or `..`
/// segments and no Windows drive or alternate-stream colon. It does not need
/// to exist on disk.
pub fn validate_relative_path(path: &str) -> Result<&str, SlugError> {
    if path.is_empty() {
        return Err(SlugError::Empty);
    }
    if path.len() > MAX_RELATIVE_PATH_LEN {
        return Err(SlugError::TooLong);
    }
    if path.starts_with('/') {
        return Err(SlugError::Absolute);
    }
    if path.contains('\\') {
        return Err(SlugError::Backslash);
    }
    for segment in path.split('/') {
        if segment.is_empty() {
            return Err(SlugError::EmptySegment);
        }
        if segment == "." || segment == ".." || segment.chars().all(|c| c == '.') {
            return Err(SlugError::ParentSegment);
        }
        for c in segment.chars() {
            if c.is_control() {
                return Err(SlugError::Control);
            }
            if matches!(c, ':' | '?' | '#') {
                return Err(SlugError::InvalidChar(c));
            }
        }
    }
    Ok(path)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn normalizes_redundant_slashes() {
        assert_eq!(
            normalize_slug("part01//core/./01.html2"),
            Ok("part01/core/01.html2".into())
        );
        assert!(normalize_slug("/part01").is_err());
        assert_eq!(normalize_slug("part01/").as_deref(), Ok("part01"));
    }

    #[test]
    fn rejects_traversal() {
        for bad in ["..", "../etc", "a/../../b", "a\\..\\b", ".%2e", "a/.."] {
            assert!(normalize_slug(bad).is_err(), "accepted {bad}");
        }
    }

    #[test]
    fn rejects_unsafe_characters() {
        for bad in ["a b", "a?b", "a#b", "a%b", "thm:foo", "ümlaut"] {
            assert!(normalize_slug(bad).is_err(), "accepted {bad}");
        }
    }

    #[test]
    fn accepts_normal_slugs() {
        assert_eq!(normalize_slug("preface").as_deref(), Ok("preface"));
        assert_eq!(
            normalize_slug("part01/core/01-logic-proof").as_deref(),
            Ok("part01/core/01-logic-proof")
        );
        assert_eq!(
            normalize_slug("part08/references").as_deref(),
            Ok("part08/references")
        );
    }

    #[test]
    fn validates_labels() {
        assert!(validate_label("thm:pythagoras").is_ok());
        assert!(validate_label("fig-1.2").is_ok());
        assert!(validate_label("thm:pyth/agoras").is_err());
        assert!(validate_label("thm pythagoras").is_err());
        assert!(validate_label("").is_err());
    }

    #[test]
    fn encodes_fragments() {
        assert_eq!(encode_label("thm:pythagoras"), "thm:pythagoras");
        assert_eq!(encode_label("thm:ünïcode"), "thm:%C3%BCn%C3%AFcode");
        assert_eq!(
            canonical_href("part01/core/x", "thm:a"),
            "/read/part01/core/x#thm:a"
        );
    }

    #[test]
    fn validates_relative_paths() {
        assert!(validate_relative_path("all.svg").is_ok());
        assert!(validate_relative_path("nested/all.svg").is_ok());
        assert!(validate_relative_path("../all.svg").is_err());
        assert!(validate_relative_path("/all.svg").is_err());
        assert!(validate_relative_path("C:/all.svg").is_err());
        assert!(validate_relative_path("a//b.svg").is_err());
    }
}

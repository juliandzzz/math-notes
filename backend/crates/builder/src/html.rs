//! Extraction and rewriting of the semantic HTML emitted by Typst.

use std::cell::RefCell;
use std::collections::{HashSet, VecDeque};

use lol_html::{RewriteStrSettings, element, rewrite_str};
use notes_core::api::Heading;
use notes_core::lean::LabelStatus;
use notes_core::slug::{canonical_href, normalize_slug, validate_label};
use notes_core::text::{collapse_whitespace, slugify_heading};
use scraper::{ElementRef, Html, Selector};

use crate::error::BuildError;

/// A labeled element extracted from a page.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtractedLabel {
    pub id: String,
    pub kind: String,
    pub number: Option<String>,
    pub title: Option<String>,
    pub preview_html: String,
    pub text: String,
    pub is_env: bool,
}

/// Everything the builder needs from one compiled Typst page.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExtractedPage {
    pub headings: Vec<Heading>,
    /// IDs of every heading element in document order, including empty headings
    /// that are omitted from the table of contents.
    pub heading_ids: Vec<String>,
    /// Label of every `.env` element in document order; empty when unlabeled.
    pub env_ids: Vec<String>,
    pub labels: Vec<ExtractedLabel>,
    /// `(from_label, to_label)` pairs inside labeled environments.
    pub edges: Vec<(String, String)>,
    pub body_html: String,
    pub styles: Vec<String>,
    pub text: String,
}

/// A resolved internal link.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ResolvedLink {
    pub href: String,
    /// Fragment label, even when it is not a known book label.
    pub label: Option<String>,
    /// Fragment label only when it resolves to a known book label.
    pub data_ref: Option<String>,
}

struct Selectors {
    body: Selector,
    head_style: Selector,
    headings: Selector,
    envs: Selector,
    labeled: Selector,
    figcaption: Selector,
    anchors: Selector,
}

impl Selectors {
    fn new() -> Result<Self, BuildError> {
        let parse = |selector: &str| {
            Selector::parse(selector).map_err(|error| BuildError::Html {
                slug: String::new(),
                message: format!("invalid selector {selector}: {error}"),
            })
        };
        Ok(Self {
            body: parse("body")?,
            head_style: parse("head style")?,
            headings: parse("h1, h2, h3")?,
            envs: parse(".env")?,
            labeled: parse(".env, figure, section, h1, h2, h3")?,
            figcaption: parse("figcaption")?,
            anchors: parse("a[href]")?,
        })
    }
}

/// Replace HTML `<code>...</code>` emitted by Typst inside `<math>...</math>` with
/// `<mtext mathvariant="monospace">...</mtext>` before HTML5 parsing, since `<code>`
/// is a MathML breakout tag under the HTML5 tree-builder specification.
fn rewrite_code_inside_math(raw: &str) -> std::borrow::Cow<'_, str> {
    if !raw.contains("<math") || !raw.contains("<code") {
        return std::borrow::Cow::Borrowed(raw);
    }
    let mut out = String::with_capacity(raw.len());
    let mut rest = raw;
    while let Some(start) = rest.find("<math") {
        out.push_str(&rest[..start]);
        let after_start = &rest[start..];
        let Some(close_rel) = after_start.find("</math>") else {
            out.push_str(after_start);
            return std::borrow::Cow::Owned(out);
        };
        let math_end = close_rel + "</math>".len();
        let mut math_seg = &after_start[..math_end];
        while let Some(code_start) = math_seg.find("<code") {
            out.push_str(&math_seg[..code_start]);
            let after_code = &math_seg[code_start..];
            let Some(open_end) = after_code.find('>') else {
                out.push_str(after_code);
                math_seg = "";
                break;
            };
            let after_open = &after_code[open_end + 1..];
            let Some(code_close) = after_open.find("</code>") else {
                out.push_str(after_code);
                math_seg = "";
                break;
            };
            out.push_str("<mtext mathvariant=\"monospace\">");
            out.push_str(&after_open[..code_close]);
            out.push_str("</mtext>");
            math_seg = &after_open[code_close + "</code>".len()..];
        }
        out.push_str(math_seg);
        rest = &after_start[math_end..];
    }
    out.push_str(rest);
    std::borrow::Cow::Owned(out)
}

/// Extract headings, labels, dependency edges, body HTML and text.
pub fn extract(
    slug: &str,
    raw: &str,
    pages: &HashSet<String>,
) -> Result<ExtractedPage, BuildError> {
    let selectors = Selectors::new()?;
    let sanitized = rewrite_code_inside_math(raw);
    let document = Html::parse_document(&sanitized);
    let body = document
        .select(&selectors.body)
        .next()
        .ok_or_else(|| BuildError::Html {
            slug: slug.to_string(),
            message: "document has no <body>".to_string(),
        })?;
    let styles: Vec<String> = document
        .select(&selectors.head_style)
        .map(|style| style.text().collect::<String>().trim().to_string())
        .filter(|style| !style.is_empty())
        .collect();
    let mut used_ids: HashSet<String> = HashSet::new();
    let mut headings = Vec::new();
    let mut heading_ids = Vec::new();
    for element in document.select(&selectors.headings) {
        let text = collapse_whitespace(&element.text().collect::<String>());
        let level = match element.value().name() {
            "h1" => 1,
            "h2" => 2,
            _ => 3,
        };
        let id = match element.value().attr("id").filter(|id| !id.is_empty()) {
            Some(id) => {
                used_ids.insert(id.to_string());
                id.to_string()
            }
            None => unique_id(&mut used_ids, &slugify_heading(&text)),
        };
        heading_ids.push(id.clone());
        if !text.is_empty() {
            headings.push(Heading { id, text, level });
        }
    }
    let mut label_ids: HashSet<String> = HashSet::new();
    let mut labels = Vec::new();
    let mut edges = Vec::new();
    let mut env_ids = Vec::new();
    let no_labels: HashSet<String> = HashSet::new();
    for element in document.select(&selectors.envs) {
        let id = element
            .value()
            .attr("id")
            .filter(|id| !id.is_empty())
            .map(str::to_string)
            .or_else(|| enclosing_label_id(&element));
        env_ids.push(id.clone().unwrap_or_default());
        let Some(id) = id else {
            continue;
        };
        if !label_ids.insert(id.clone()) {
            tracing::warn!(slug, label = %id, "duplicate label on page; keeping the first");
            continue;
        }
        let (label, label_edges) =
            describe_label(slug, &element, &id, true, &selectors, pages, &no_labels);
        edges.extend(label_edges);
        labels.push(label);
    }
    for element in document.select(&selectors.labeled) {
        let Some(id) = element.value().attr("id").filter(|id| !id.is_empty()) else {
            continue;
        };
        if !label_ids.insert(id.to_string()) {
            continue;
        }
        let (label, _) = describe_label(slug, &element, id, false, &selectors, pages, &no_labels);
        labels.push(label);
    }
    let text = collapse_whitespace(&body.text().collect::<String>());
    Ok(ExtractedPage {
        headings,
        heading_ids,
        env_ids,
        labels,
        edges,
        body_html: body.inner_html(),
        styles,
        text,
    })
}

fn describe_label(
    slug: &str,
    element: &ElementRef<'_>,
    id: &str,
    is_env: bool,
    selectors: &Selectors,
    pages: &HashSet<String>,
    no_labels: &HashSet<String>,
) -> (ExtractedLabel, Vec<(String, String)>) {
    let classes: Vec<&str> = element
        .value()
        .attr("class")
        .map(|classes| classes.split_whitespace().collect())
        .unwrap_or_default();
    let kind = element
        .value()
        .attr("data-kind")
        .map(str::to_string)
        .or_else(|| {
            classes
                .iter()
                .find_map(|class| class.strip_prefix("env-").map(str::to_string))
        })
        .unwrap_or_else(|| match element.value().name() {
            "h1" | "h2" | "h3" => "heading".to_string(),
            other => other.to_string(),
        });
    let caption = element
        .select(&selectors.figcaption)
        .next()
        .map(|caption| collapse_whitespace(&caption.text().collect::<String>()));
    let (caption_number, caption_title) = match caption {
        Some(text) => split_caption(&text),
        None => (None, None),
    };
    let is_heading = matches!(element.value().name(), "h1" | "h2" | "h3");
    let heading_text = is_heading.then(|| collapse_whitespace(&element.text().collect::<String>()));
    let number = element
        .value()
        .attr("data-number")
        .map(str::to_string)
        .or(caption_number);
    let title = element
        .value()
        .attr("data-title")
        .map(str::to_string)
        .or(caption_title)
        .or(heading_text);
    let mut edges = Vec::new();
    if is_env {
        for anchor in element.select(&selectors.anchors) {
            let Some(href) = anchor.value().attr("href") else {
                continue;
            };
            if let Some(link) = resolve_internal_link(slug, href, pages, no_labels)
                && let Some(target) = link.label
            {
                edges.push((id.to_string(), target));
            }
        }
    }
    (
        ExtractedLabel {
            id: id.to_string(),
            kind,
            number,
            title,
            preview_html: truncate_html(&element.inner_html(), 3000),
            text: collapse_whitespace(&element.text().collect::<String>()),
            is_env,
        },
        edges,
    )
}

/// Find a label placed on the direct enclosing figure, section or anchor.
fn enclosing_label_id(element: &ElementRef<'_>) -> Option<String> {
    let mut current = element.parent();
    for _ in 0..2 {
        let node = current?;
        if let Some(ancestor) = ElementRef::wrap(node)
            && matches!(ancestor.value().name(), "figure" | "section" | "a")
            && let Some(id) = ancestor.value().attr("id").filter(|id| !id.is_empty())
        {
            return Some(id.to_string());
        }
        current = node.parent();
    }
    None
}

/// Context needed to rewrite a page.
pub struct TransformContext<'a> {
    pub current_slug: &'a str,
    pub heading_ids: &'a [String],
    pub env_ids: &'a [String],
    pub pages: &'a HashSet<String>,
    pub labels: &'a HashSet<String>,
    pub label_status: &'a std::collections::BTreeMap<String, LabelStatus>,
    pub region_status: &'a std::collections::BTreeMap<String, LabelStatus>,
}

/// Rewrite internal links and annotate environments for the SPA.
pub fn transform(
    page: &ExtractedPage,
    context: &TransformContext<'_>,
) -> Result<String, BuildError> {
    let heading_ids = RefCell::new(
        context
            .heading_ids
            .iter()
            .cloned()
            .collect::<VecDeque<String>>(),
    );
    let env_ids = RefCell::new(
        context
            .env_ids
            .iter()
            .cloned()
            .collect::<VecDeque<String>>(),
    );
    let settings = RewriteStrSettings::new()
        .append_element_content_handler(element!("script, style", |element| {
            element.remove();
            Ok(())
        }))
        .append_element_content_handler(element!("h1, h2, h3", |element| {
            if let Some(id) = heading_ids.borrow_mut().pop_front() {
                element.set_attribute("id", &id)?;
            }
            Ok(())
        }))
        .append_element_content_handler(element!(".env", |element| {
            let label = env_ids.borrow_mut().pop_front().filter(|id| !id.is_empty());
            if let Some(label) = label {
                let status = context
                    .label_status
                    .get(&label)
                    .copied()
                    .unwrap_or(LabelStatus::Informal);
                element.set_attribute("data-label", &label)?;
                element.set_attribute("data-lean-status", data_lean_status(status))?;
            }
            Ok(())
        }))
        .append_element_content_handler(element!(".lean-snippet", |element| {
            let Some(path) = element.get_attribute("data-lean-path") else {
                return Ok(());
            };
            let Some(region) = element.get_attribute("data-lean-region") else {
                return Ok(());
            };
            if path.is_empty() || region.is_empty() {
                return Ok(());
            }
            let key = format!("{path}#{region}");
            let status = context
                .region_status
                .get(&key)
                .copied()
                .unwrap_or(LabelStatus::Informal);
            element.set_attribute("data-lean-region-key", &key)?;
            element.set_attribute("data-lean-status", data_lean_status(status))?;
            Ok(())
        }))
        .append_element_content_handler(element!("a[href]", |element| {
            if let Some(href) = element.get_attribute("href")
                && let Some(link) = resolve_internal_link(
                    context.current_slug,
                    &href,
                    context.pages,
                    context.labels,
                )
            {
                element.set_attribute("href", &link.href)?;
                if let Some(data_ref) = link.data_ref {
                    element.set_attribute("data-ref", &data_ref)?;
                }
            }
            Ok(())
        }));
    rewrite_str(&page.body_html, settings).map_err(|error| BuildError::Html {
        slug: context.current_slug.to_string(),
        message: error.to_string(),
    })
}

/// Rewrite an internal Typst cross-document link to a canonical SPA link.
///
/// Returns `None` for external URLs, assets and links to pages that are not part
/// of the bundle, in which case the original attribute is left untouched.
pub fn resolve_internal_link(
    current_slug: &str,
    href: &str,
    pages: &HashSet<String>,
    labels: &HashSet<String>,
) -> Option<ResolvedLink> {
    let href = href.trim();
    if href.is_empty() || href.starts_with("//") {
        return None;
    }
    if let Some(colon) = href.find(':') {
        let prefix = &href[..colon];
        if !prefix.is_empty()
            && !prefix.contains('/')
            && prefix
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, '+' | '-' | '.'))
        {
            return None;
        }
    }
    let (path, fragment) = match href.split_once('#') {
        Some((path, fragment)) => (path, Some(fragment)),
        None => (href, None),
    };
    let path = path.split('?').next().unwrap_or(path);
    let fragment = fragment
        .map(|fragment| {
            percent_encoding::percent_decode_str(fragment)
                .decode_utf8_lossy()
                .into_owned()
        })
        .filter(|fragment| !fragment.is_empty() && validate_label(fragment).is_ok());
    if path.is_empty() && fragment.is_none() {
        return None;
    }
    let target_slug = if path.is_empty() {
        current_slug.to_string()
    } else {
        let decoded = percent_encoding::percent_decode_str(path)
            .decode_utf8()
            .ok()?;
        let candidate = if let Some(rest) = decoded.strip_prefix("/read/") {
            rest.to_string()
        } else if decoded.starts_with('/') {
            decoded.trim_start_matches('/').to_string()
        } else {
            resolve_relative(current_slug, &decoded)?
        };
        let candidate = candidate.trim_end_matches('/');
        if candidate.is_empty() {
            return None;
        }
        let slug = if let Some(slug) = candidate.strip_suffix(".html") {
            slug.to_string()
        } else {
            let last = candidate.rsplit('/').next().unwrap_or(candidate);
            if last.contains('.') {
                return None;
            }
            candidate.to_string()
        };
        normalize_slug(&slug).ok()?
    };
    if !pages.contains(&target_slug) {
        return None;
    }
    let data_ref = fragment
        .as_ref()
        .filter(|fragment| labels.contains(*fragment))
        .cloned();
    let href = match &fragment {
        Some(fragment) => canonical_href(&target_slug, fragment),
        None => format!("/read/{target_slug}"),
    };
    Some(ResolvedLink {
        href,
        label: fragment,
        data_ref,
    })
}

fn resolve_relative(current_slug: &str, path: &str) -> Option<String> {
    let mut segments: Vec<&str> = current_slug.split('/').collect();
    segments.pop();
    for segment in path.split('/') {
        match segment {
            "" | "." => {}
            ".." => {
                segments.pop()?;
            }
            other => segments.push(other),
        }
    }
    if segments.is_empty() {
        return None;
    }
    Some(segments.join("/"))
}

fn data_lean_status(status: LabelStatus) -> &'static str {
    match status {
        LabelStatus::Verified => "verified",
        LabelStatus::Stated => "stated",
        LabelStatus::Informal => "none",
    }
}

fn unique_id(used: &mut HashSet<String>, base: &str) -> String {
    if used.insert(base.to_string()) {
        return base.to_string();
    }
    for suffix in 2..=999_u32 {
        let candidate = format!("{base}-{suffix}");
        if used.insert(candidate.clone()) {
            return candidate;
        }
    }
    let fallback = format!("{base}-{}", used.len());
    used.insert(fallback.clone());
    fallback
}

fn split_caption(text: &str) -> (Option<String>, Option<String>) {
    if let Some((prefix, rest)) = text.split_once(':') {
        let token = prefix.split_whitespace().last().unwrap_or_default();
        if !token.is_empty()
            && token.chars().all(|c| c.is_ascii_alphanumeric() || c == '.')
            && token.chars().any(|c| c.is_ascii_digit())
        {
            return (Some(token.to_string()), Some(rest.trim().to_string()));
        }
    }
    (None, Some(text.to_string()))
}

/// Truncate HTML at a tag boundary so previews stay small and well formed.
pub fn truncate_html(input: &str, max_chars: usize) -> String {
    if input.chars().count() <= max_chars {
        return input.to_string();
    }
    let mut out = String::new();
    for (count, c) in input.chars().enumerate() {
        if count >= max_chars {
            break;
        }
        out.push(c);
    }
    if let Some(open) = out.rfind('<')
        && !out[open..].contains('>')
    {
        out.truncate(open);
    }
    if let Some(ampersand) = out.rfind('&')
        && !out[ampersand..].contains(';')
    {
        out.truncate(ampersand);
    }
    // Never leave an unclosed <math>…</math> formula in a truncated preview.
    if let Some(math_open) = out.rfind("<math") {
        let after_open = &out[math_open + 5..];
        let is_math_tag = after_open.is_empty()
            || after_open.starts_with('>')
            || after_open.starts_with(char::is_whitespace);
        if is_math_tag && !out[math_open..].contains("</math>") {
            out.truncate(math_open);
        }
    }
    out.push('…');
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn page_set() -> HashSet<String> {
        ["preface", "part01/core/a", "part01/core/b"]
            .into_iter()
            .map(str::to_string)
            .collect()
    }

    fn label_set() -> HashSet<String> {
        ["thm:x", "sec:y"].into_iter().map(str::to_string).collect()
    }

    #[test]
    fn rewrites_cross_document_links() {
        let pages = page_set();
        let labels = label_set();
        let link = resolve_internal_link("part01/core/a", "b.html#thm:x", &pages, &labels)
            .expect("resolved");
        assert_eq!(link.href, "/read/part01/core/b#thm:x");
        assert_eq!(link.data_ref.as_deref(), Some("thm:x"));
        let same =
            resolve_internal_link("part01/core/a", "#sec:y", &pages, &labels).expect("same page");
        assert_eq!(same.href, "/read/part01/core/a#sec:y");
        let root = resolve_internal_link("part01/core/a", "/preface.html", &pages, &labels)
            .expect("root relative");
        assert_eq!(root.href, "/read/preface");
    }

    #[test]
    fn unknown_fragment_has_no_data_ref() {
        let link =
            resolve_internal_link("part01/core/a", "b.html#missing", &page_set(), &label_set())
                .expect("resolved");
        assert_eq!(link.href, "/read/part01/core/b#missing");
        assert!(link.data_ref.is_none());
    }

    #[test]
    fn leaves_external_assets_and_unknown_pages_alone() {
        let pages = page_set();
        let labels = label_set();
        for href in [
            "https://example.com/a.html",
            "mailto:a@example.com",
            "/assets/diagrams/all.svg",
            "/downloads/math-notes.pdf",
            "../../outside.html",
            "#",
        ] {
            assert!(
                resolve_internal_link("part01/core/a", href, &pages, &labels).is_none(),
                "rewrote {href}"
            );
        }
    }

    #[test]
    fn extracts_typst_semantics() {
        let raw = concat!(
            "<!DOCTYPE html><html><head><style>mtable{}</style></head><body>",
            "<h2>1 Preface</h2>",
            "<h3 id=\"sec:one\">1.1 Section</h3>",
            "<section class=\"env env-theorem\" data-kind=\"theorem\" ",
            "data-number=\"1.1\" data-title=\"Pythagoras\" id=\"thm:pythagoras\">",
            "<p>Pythagoras</p><a href=\"../core/b.html#def:foo\">see</a></section>",
            "<figure id=\"fig:one\"><img src=\"/assets/diagrams/all.svg\">",
            "<figcaption>Figure 2: Diagram</figcaption></figure>",
            "</body></html>"
        );
        let extracted = extract("part01/core/a", raw, &page_set()).expect("extract");
        assert_eq!(extracted.headings.len(), 2);
        assert_eq!(extracted.headings[0].id, "1-preface");
        assert_eq!(extracted.headings[1].id, "sec:one");
        assert_eq!(extracted.styles, vec!["mtable{}".to_string()]);
        let theorem = extracted
            .labels
            .iter()
            .find(|label| label.id == "thm:pythagoras")
            .expect("theorem label");
        assert!(theorem.is_env);
        assert_eq!(theorem.kind, "theorem");
        assert_eq!(theorem.number.as_deref(), Some("1.1"));
        let figure = extracted
            .labels
            .iter()
            .find(|label| label.id == "fig:one")
            .expect("figure label");
        assert_eq!(figure.kind, "figure");
        assert_eq!(figure.number.as_deref(), Some("2"));
        assert_eq!(figure.title.as_deref(), Some("Diagram"));
        assert_eq!(
            extracted.edges,
            vec![("thm:pythagoras".to_string(), "def:foo".to_string())]
        );
    }

    #[test]
    fn extracts_edges_to_known_pages() {
        let raw = concat!(
            "<body><section class=\"env env-theorem\" data-kind=\"theorem\" id=\"thm:a\">",
            "<a href=\"b.html#thm:x\">ref</a></section></body>"
        );
        let extracted = extract("part01/core/a", raw, &page_set()).expect("extract");
        assert_eq!(
            extracted.edges,
            vec![("thm:a".to_string(), "thm:x".to_string())]
        );
    }

    #[test]
    fn transforms_links_and_lean_status() {
        let raw = concat!(
            "<body><style>x{}</style>",
            "<h2>Title</h2>",
            "<section class=\"env env-theorem\" data-kind=\"theorem\" id=\"thm:a\">",
            "<a href=\"b.html#thm:x\">ref</a></section>",
            "<div class=\"lean-snippet\" data-lean-path=\"/lean/Foundations/LogicAndProof.lean\" ",
            "data-lean-region=\"r1\"><pre>code</pre></div></body>"
        );
        let extracted = extract("part01/core/a", raw, &page_set()).expect("extract");
        let mut label_status = std::collections::BTreeMap::new();
        label_status.insert("thm:a".to_string(), LabelStatus::Verified);
        let mut region_status = std::collections::BTreeMap::new();
        region_status.insert(
            "/lean/Foundations/LogicAndProof.lean#r1".to_string(),
            LabelStatus::Stated,
        );
        let heading_ids: Vec<String> = extracted.heading_ids.clone();
        let html = transform(
            &extracted,
            &TransformContext {
                current_slug: "part01/core/a",
                heading_ids: &heading_ids,
                env_ids: &extracted.env_ids,
                pages: &page_set(),
                labels: &label_set(),
                label_status: &label_status,
                region_status: &region_status,
            },
        )
        .expect("transform");
        assert!(html.contains("id=\"title\""));
        assert!(html.contains("href=\"/read/part01/core/b#thm:x\""));
        assert!(html.contains("data-ref=\"thm:x\""));
        assert!(html.contains("data-label=\"thm:a\""));
        assert!(html.contains("data-lean-status=\"verified\""));
        assert!(html.contains("data-lean-region-key=\"/lean/Foundations/LogicAndProof.lean#r1\""));
        assert!(html.contains("data-lean-status=\"stated\""));
        assert!(!html.contains("<style>"));
    }

    #[test]
    fn resolves_label_on_enclosing_figure() {
        let raw = concat!(
            "<body><figure id=\"thm:wrapped\">",
            "<section class=\"env env-theorem\" data-kind=\"theorem\" data-number=\"9.1\" ",
            "data-title=\"Wrapped\"><p>Pythagoras</p>",
            "<a href=\"b.html#thm:x\">ref</a></section></figure></body>"
        );
        let extracted = extract("part01/core/a", raw, &page_set()).expect("extract");
        assert_eq!(extracted.env_ids, vec!["thm:wrapped".to_string()]);
        let label = extracted
            .labels
            .iter()
            .find(|label| label.id == "thm:wrapped")
            .expect("wrapped label");
        assert!(label.is_env);
        assert_eq!(label.kind, "theorem");
        assert_eq!(
            extracted.edges,
            vec![("thm:wrapped".to_string(), "thm:x".to_string())]
        );
        let mut label_status = std::collections::BTreeMap::new();
        label_status.insert("thm:wrapped".to_string(), LabelStatus::Verified);
        let region_status = std::collections::BTreeMap::new();
        let heading_ids: Vec<String> = extracted.heading_ids.clone();
        let html = transform(
            &extracted,
            &TransformContext {
                current_slug: "part01/core/a",
                heading_ids: &heading_ids,
                env_ids: &extracted.env_ids,
                pages: &page_set(),
                labels: &label_set(),
                label_status: &label_status,
                region_status: &region_status,
            },
        )
        .expect("transform");
        assert!(html.contains("data-label=\"thm:wrapped\""));
        assert!(html.contains("data-lean-status=\"verified\""));
    }
    #[test]
    fn truncates_html_at_tag_boundary() {
        let html = truncate_html("<p>hello <b>world</b></p>", 12);
        assert!(html.ends_with('…'));
        assert!(!html.contains("<b>world"));
    }

    #[test]
    fn truncate_html_never_splits_math_element() {
        let input = "<p>Let <math><mi>x</mi><mo>=</mo><mn>1</mn></math> and <math display=\"block\"><mfrac><mi>a</mi><mi>b</mi></mfrac></math></p>";
        let html = truncate_html(input, 80);
        assert!(html.ends_with('…'));
        assert_eq!(
            html.matches("<math").count(),
            html.matches("</math>").count()
        );
        assert!(html.contains("<math><mi>x</mi><mo>=</mo><mn>1</mn></math>"));
        assert!(!html.contains("<mfrac>"));
    }

    #[test]
    fn rewrites_code_tags_inside_math_before_html5_parse() {
        let raw = "<!DOCTYPE html><html><body><p><code>keep</code> <math><msub><mrow><code data-lang=\"typc\">op</code></mrow><mi>i</mi></msub></math></p></body></html>";
        let extracted = extract("part01/core/a", raw, &page_set()).expect("extract");
        assert!(extracted.body_html.contains("<code>keep</code>"));
        assert!(
            extracted
                .body_html
                .contains("<mtext mathvariant=\"monospace\">op</mtext>")
        );
        assert!(!extracted.body_html.contains("<msub><mrow></mrow></msub>"));
    }
}

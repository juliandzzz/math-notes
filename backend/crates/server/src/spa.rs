//! SPA fallback responses and lightweight server-side metadata injection.

use axum::http::{HeaderMap, HeaderValue, StatusCode, header};
use axum::response::{Html, IntoResponse, Response};
use notes_core::api::PageSummary;
use notes_core::text::escape_html;

use crate::state::SiteState;

/// Serve `index.html`, optionally decorated with page metadata for crawlers.
pub async fn index_response(
    site: &SiteState,
    page: Option<&PageSummary>,
    request_headers: &HeaderMap,
) -> Response {
    let path = site.web_dist.join("index.html");
    let html = match tokio::fs::read_to_string(&path).await {
        Ok(html) => html,
        Err(error) => {
            tracing::error!(path = %path.display(), %error, "web dist index.html is unavailable");
            return (
                StatusCode::SERVICE_UNAVAILABLE,
                [(header::CONTENT_TYPE, "text/plain; charset=utf-8")],
                "web client is not built; run the Vite build",
            )
                .into_response();
        }
    };
    let html = if wants_html(request_headers) {
        decorate(
            &html,
            page.map(|page| page.title.as_str()),
            &site.manifest.title,
            site.typst_css.as_ref().map(|_| site.build_id()),
        )
    } else {
        html
    };
    let mut response = Html(html).into_response();
    response
        .headers_mut()
        .insert(header::CACHE_CONTROL, HeaderValue::from_static("no-cache"));
    response
        .headers_mut()
        .insert(header::VARY, HeaderValue::from_static("Accept"));
    response
}

/// Direct browser navigations get metadata injection; XHR/fetch clients do not.
#[must_use]
pub fn wants_html(headers: &HeaderMap) -> bool {
    let accepts_html = headers
        .get(header::ACCEPT)
        .and_then(|value| value.to_str().ok())
        .is_some_and(|value| value.contains("text/html"));
    let is_ajax = headers.contains_key("x-requested-with");
    accepts_html && !is_ajax
}

/// Inject title, Open Graph metadata and the build-versioned Typst stylesheet link.
#[must_use]
pub fn decorate(
    html: &str,
    page_title: Option<&str>,
    book_title: &str,
    typst_css_build_id: Option<&str>,
) -> String {
    let mut output = html.to_string();
    let mut head = String::new();
    if let Some(page_title) = page_title {
        let full_title = format!("{page_title} · {book_title}");
        let escaped = escape_html(&full_title);
        if output.contains("<title") {
            output = replace_title(&output, &escaped);
        } else {
            head.push_str(&format!("<title>{escaped}</title>"));
        }
        head.push_str(&format!("<meta name=\"page-title\" content=\"{escaped}\">"));
        head.push_str(&format!(
            "<meta property=\"og:title\" content=\"{escaped}\">"
        ));
    }
    if let Some(build_id) = typst_css_build_id {
        let versioned_href = format!("/typst.css?v={}", escape_html(build_id));
        if output.contains("href=\"/typst.css\"") {
            output = output.replace("href=\"/typst.css\"", &format!("href=\"{versioned_href}\""));
        } else if !output.contains("/typst.css") {
            head.push_str(&format!(
                "<link rel=\"stylesheet\" href=\"{versioned_href}\">"
            ));
        }
    }
    if head.is_empty() {
        return output;
    }
    if let Some(position) = output.find("</head>") {
        output.insert_str(position, &head);
    } else {
        output.insert_str(0, &head);
    }
    output
}

fn replace_title(html: &str, escaped_title: &str) -> String {
    let Some(start) = html.find("<title") else {
        return html.to_string();
    };
    let Some(open_offset) = html[start..].find('>') else {
        return html.to_string();
    };
    let content_start = start + open_offset + 1;
    let Some(close_offset) = html[content_start..].find("</title>") else {
        return html.to_string();
    };
    let content_end = content_start + close_offset;
    let mut output = String::with_capacity(html.len() + escaped_title.len());
    output.push_str(&html[..content_start]);
    output.push_str(escaped_title);
    output.push_str(&html[content_end..]);
    output
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replaces_existing_title_and_escapes() {
        let html = "<html><head><title>Old</title></head><body></body></html>";
        let decorated = decorate(html, Some("A & B"), "Book", Some("abc123"));
        assert!(decorated.contains("<title>A &amp; B · Book</title>"));
        assert!(decorated.contains("href=\"/typst.css?v=abc123\""));
        assert!(decorated.contains("og:title"));
    }

    #[test]
    fn versions_existing_typst_css_link() {
        let html = "<html><head><link rel=\"stylesheet\" href=\"/typst.css\" /></head></html>";
        let decorated = decorate(html, None, "Book", Some("deadbeef"));
        assert!(decorated.contains("href=\"/typst.css?v=deadbeef\""));
        assert!(!decorated.contains("href=\"/typst.css\""));
    }

    #[test]
    fn inserts_title_when_missing() {
        let html = "<html><head></head><body></body></html>";
        let decorated = decorate(html, Some("Page"), "Book", None);
        assert!(decorated.contains("</head>"));
        assert!(decorated.contains("<title>Page · Book</title>"));
        assert!(decorated.contains("<meta name=\"page-title\""));
        assert!(decorated.contains("<meta property=\"og:title\""));
    }

    #[test]
    fn leaves_title_untouched_without_page() {
        let html = "<html><head><title>Old</title></head></html>";
        assert_eq!(decorate(html, None, "Book", None), html);
    }
}

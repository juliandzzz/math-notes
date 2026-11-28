//! Full-text search schema, indexing and querying shared by both binaries.

use std::path::{Path, PathBuf};

use tantivy::collector::{Count, TopDocs};
use tantivy::query::{BooleanQuery, Occur, Query, QueryParser, TermQuery};
use tantivy::schema::{
    Field, IndexRecordOption, STORED, STRING, Schema, TEXT, TantivyDocument, Term, Value,
};
use tantivy::snippet::SnippetGenerator;
use tantivy::{Index, IndexReader, ReloadPolicy, doc};
use thiserror::Error;

use crate::api::{HitType, SearchHit, SearchLeanStatus, SearchResponse};
use crate::text::{escape_html, truncate_chars};

/// Memory budget for the single indexing thread.
const WRITER_MEMORY_BYTES: usize = 32_000_000;
/// Maximum number of hits a caller may request.
pub const MAX_SEARCH_LIMIT: usize = 100;
/// Default number of hits when the caller does not specify a limit.
pub const DEFAULT_SEARCH_LIMIT: usize = 30;
/// Maximum number of characters in a snippet fallback.
const SNIPPET_CHARS: usize = 240;

/// Failure while building, opening or querying the search index.
#[derive(Debug, Error)]
pub enum SearchError {
    #[error("search index I/O failed at {path}: {source}")]
    Io {
        path: PathBuf,
        #[source]
        source: std::io::Error,
    },
    #[error("tantivy: {0}")]
    Tantivy(#[from] tantivy::TantivyError),
    #[error("query parse failed: {0}")]
    Query(String),
    #[error("search index is missing field `{0}`")]
    MissingField(&'static str),
    #[error("corrupt search document: {0}")]
    Corrupt(&'static str),
}

/// A document stored in the Tantivy index.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SearchDoc {
    pub uid: String,
    pub hit_type: HitType,
    pub kind: String,
    pub title: String,
    pub subtitle: String,
    pub body: String,
    pub href: String,
    pub part_id: String,
    pub part_number: String,
    pub lean_status: SearchLeanStatus,
    pub lean_decl: String,
}

/// Parameters of a full-text query.
#[derive(Debug, Clone, Copy)]
pub struct SearchParams<'a> {
    pub query: &'a str,
    pub kind: Option<&'a str>,
    pub part: Option<&'a str>,
    pub status: Option<SearchLeanStatus>,
    pub limit: usize,
}

struct SearchFields {
    uid: Field,
    hit_type: Field,
    kind: Field,
    title: Field,
    subtitle: Field,
    body: Field,
    href: Field,
    part_id: Field,
    part_number: Field,
    lean_status: Field,
    lean_decl: Field,
}

impl SearchFields {
    fn schema() -> Schema {
        let mut builder = Schema::builder();
        builder.add_text_field("uid", STRING | STORED);
        builder.add_text_field("hit_type", STRING | STORED);
        builder.add_text_field("kind", STRING | STORED);
        builder.add_text_field("title", TEXT | STORED);
        builder.add_text_field("subtitle", TEXT | STORED);
        builder.add_text_field("body", TEXT | STORED);
        builder.add_text_field("href", STRING | STORED);
        builder.add_text_field("part_id", STRING | STORED);
        builder.add_text_field("part_number", STRING | STORED);
        builder.add_text_field("lean_status", STRING | STORED);
        builder.add_text_field("lean_decl", STRING | STORED);
        builder.build()
    }

    fn new(schema: &Schema) -> Result<Self, SearchError> {
        let field = |name: &'static str| {
            schema
                .get_field(name)
                .map_err(|_| SearchError::MissingField(name))
        };
        Ok(Self {
            uid: field("uid")?,
            hit_type: field("hit_type")?,
            kind: field("kind")?,
            title: field("title")?,
            subtitle: field("subtitle")?,
            body: field("body")?,
            href: field("href")?,
            part_id: field("part_id")?,
            part_number: field("part_number")?,
            lean_status: field("lean_status")?,
            lean_decl: field("lean_decl")?,
        })
    }
}

/// Create a fresh Tantivy index at `dir` containing `docs`.
///
/// The directory should not already contain an index; the builder creates a
/// fresh staging directory for every run.
pub fn build_index(dir: &Path, docs: &[SearchDoc]) -> Result<(), SearchError> {
    std::fs::create_dir_all(dir).map_err(|source| SearchError::Io {
        path: dir.to_path_buf(),
        source,
    })?;
    let schema = SearchFields::schema();
    let index = Index::create_in_dir(dir, schema.clone())?;
    let fields = SearchFields::new(&schema)?;
    let mut writer: tantivy::IndexWriter = index.writer_with_num_threads(1, WRITER_MEMORY_BYTES)?;
    for doc in docs {
        writer.add_document(doc!(
            fields.uid => doc.uid.as_str(),
            fields.hit_type => doc.hit_type.as_str(),
            fields.kind => doc.kind.as_str(),
            fields.title => doc.title.as_str(),
            fields.subtitle => doc.subtitle.as_str(),
            fields.body => doc.body.as_str(),
            fields.href => doc.href.as_str(),
            fields.part_id => doc.part_id.as_str(),
            fields.part_number => doc.part_number.as_str(),
            fields.lean_status => doc.lean_status.as_str(),
            fields.lean_decl => doc.lean_decl.as_str(),
        ))?;
    }
    writer.commit()?;
    writer.wait_merging_threads()?;
    Ok(())
}

/// An opened, read-only search index.
pub struct SearchEngine {
    index: Index,
    reader: IndexReader,
    fields: SearchFields,
}

impl SearchEngine {
    /// Open a previously built index.
    pub fn open(dir: &Path) -> Result<Self, SearchError> {
        let index = Index::open_in_dir(dir)?;
        let fields = SearchFields::new(&index.schema())?;
        let reader = index
            .reader_builder()
            .reload_policy(ReloadPolicy::Manual)
            .try_into()?;
        Ok(Self {
            index,
            reader,
            fields,
        })
    }

    /// Run a query with optional exact-match filters.
    pub fn search(&self, params: &SearchParams<'_>) -> Result<SearchResponse, SearchError> {
        let query_text = params.query.trim();
        if query_text.is_empty() {
            return Ok(SearchResponse {
                query: String::new(),
                total: 0,
                hits: Vec::new(),
            });
        }
        let mut parser = QueryParser::for_index(
            &self.index,
            vec![self.fields.title, self.fields.subtitle, self.fields.body],
        );
        parser.set_field_boost(self.fields.title, 3.0);
        parser.set_field_boost(self.fields.subtitle, 1.5);
        let text_query = parser
            .parse_query(query_text)
            .map_err(|error| SearchError::Query(error.to_string()))?;
        let mut clauses: Vec<(Occur, Box<dyn Query>)> = vec![(Occur::Must, text_query)];
        if let Some(kind) = params.kind.filter(|value| !value.is_empty()) {
            clauses.push((Occur::Must, term_query(self.fields.kind, kind)));
        }
        if let Some(part) = params.part.filter(|value| !value.is_empty()) {
            clauses.push((Occur::Must, term_query(self.fields.part_id, part)));
        }
        if let Some(status) = params.status {
            clauses.push((
                Occur::Must,
                term_query(self.fields.lean_status, status.as_str()),
            ));
        }
        let query = BooleanQuery::new(clauses);
        let searcher = self.reader.searcher();
        let total = searcher.search(&query, &Count)?;
        let limit = params.limit.clamp(1, MAX_SEARCH_LIMIT);
        let top_docs = searcher.search(&query, &TopDocs::with_limit(limit).order_by_score())?;
        let mut snippets = SnippetGenerator::create(&searcher, &query, self.fields.body)?;
        snippets.set_max_num_chars(SNIPPET_CHARS);
        let mut hits = Vec::with_capacity(top_docs.len());
        for (_score, address) in top_docs {
            let document: TantivyDocument = searcher.doc(address)?;
            let text = |field: Field| -> String {
                document
                    .get_first(field)
                    .and_then(|value| value.as_str())
                    .unwrap_or_default()
                    .to_string()
            };
            let hit_type = HitType::from_code(&text(self.fields.hit_type))
                .ok_or(SearchError::Corrupt("hit_type"))?;
            let lean_status = SearchLeanStatus::from_code(&text(self.fields.lean_status))
                .ok_or(SearchError::Corrupt("lean_status"))?;
            let body = text(self.fields.body);
            let snippet = snippets.snippet_from_doc(&document);
            let snippet_html = if snippet.is_empty() {
                escape_html(&truncate_chars(&body, SNIPPET_CHARS))
            } else {
                snippet.to_html()
            };
            let subtitle = text(self.fields.subtitle);
            let part_id = text(self.fields.part_id);
            let part_number = text(self.fields.part_number);
            let lean_decl = text(self.fields.lean_decl);
            hits.push(SearchHit {
                id: text(self.fields.uid),
                hit_type,
                kind: text(self.fields.kind),
                title: text(self.fields.title),
                subtitle: option_if_nonempty(subtitle),
                snippet: snippet_html,
                href: text(self.fields.href),
                part_id: option_if_nonempty(part_id),
                part_number: option_if_nonempty(part_number),
                lean_status,
                lean_decl: option_if_nonempty(lean_decl),
            });
        }
        Ok(SearchResponse {
            query: query_text.to_string(),
            total,
            hits,
        })
    }
}

fn term_query(field: Field, value: &str) -> Box<dyn Query> {
    Box::new(TermQuery::new(
        Term::from_field_text(field, value),
        IndexRecordOption::Basic,
    ))
}

fn option_if_nonempty(value: String) -> Option<String> {
    if value.is_empty() { None } else { Some(value) }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::api::SearchLeanStatus;

    fn doc(
        uid: &str,
        hit_type: HitType,
        kind: &str,
        title: &str,
        body: &str,
        part: &str,
        status: SearchLeanStatus,
    ) -> SearchDoc {
        SearchDoc {
            uid: uid.to_string(),
            hit_type,
            kind: kind.to_string(),
            title: title.to_string(),
            subtitle: String::new(),
            body: body.to_string(),
            href: format!("/read/{uid}"),
            part_id: part.to_string(),
            part_number: part.to_string(),
            lean_status: status,
            lean_decl: String::new(),
        }
    }

    #[test]
    fn ranks_title_match_before_body_match_and_filters() {
        let dir = tempfile::TempDir::new().expect("temp dir");
        let docs = vec![
            doc(
                "part01/logic",
                HitType::Page,
                "page",
                "Logic",
                "This page discusses the Pythagoras theorem in passing.",
                "part01",
                SearchLeanStatus::None,
            ),
            doc(
                "part01/logic#thm:pythagoras",
                HitType::Env,
                "theorem",
                "Pythagoras",
                "Pythagoras theorem with a proof.",
                "part01",
                SearchLeanStatus::Verified,
            ),
            doc(
                "part02/algebra",
                HitType::Env,
                "definition",
                "Pythagorean triple",
                "A Pythagoras triple of integers.",
                "part02",
                SearchLeanStatus::Stated,
            ),
        ];
        build_index(dir.path(), &docs).expect("index");
        let engine = SearchEngine::open(dir.path()).expect("open");
        let all = engine
            .search(&SearchParams {
                query: "Pythagoras",
                kind: None,
                part: None,
                status: None,
                limit: 10,
            })
            .expect("search");
        assert_eq!(all.total, 3);
        assert_eq!(all.hits[0].kind, "theorem");
        assert!(all.hits[0].snippet.contains("Pythagoras"));

        let filtered = engine
            .search(&SearchParams {
                query: "Pythagoras",
                kind: Some("definition"),
                part: Some("part02"),
                status: Some(SearchLeanStatus::Stated),
                limit: 10,
            })
            .expect("filtered search");
        assert_eq!(filtered.total, 1);
        assert_eq!(filtered.hits[0].kind, "definition");
    }

    #[test]
    fn empty_query_returns_no_hits() {
        let dir = tempfile::TempDir::new().expect("temp dir");
        build_index(dir.path(), &[]).expect("index");
        let engine = SearchEngine::open(dir.path()).expect("open");
        let response = engine
            .search(&SearchParams {
                query: "   ",
                kind: None,
                part: None,
                status: None,
                limit: 10,
            })
            .expect("search");
        assert_eq!(response.total, 0);
        assert!(response.hits.is_empty());
    }

    #[test]
    fn snippets_are_html_escaped() {
        let dir = tempfile::TempDir::new().expect("temp dir");
        let docs = vec![doc(
            "page",
            HitType::Page,
            "page",
            "Escaping",
            "script tags <script>alert(1)</script> must not be injected",
            "part01",
            SearchLeanStatus::None,
        )];
        build_index(dir.path(), &docs).expect("index");
        let engine = SearchEngine::open(dir.path()).expect("open");
        let response = engine
            .search(&SearchParams {
                query: "script",
                kind: None,
                part: None,
                status: None,
                limit: 10,
            })
            .expect("search");
        assert!(!response.hits[0].snippet.contains("<script>"));
        assert!(response.hits[0].snippet.contains("&lt;"));
        assert!(response.hits[0].snippet.contains("&gt;"));
    }
}

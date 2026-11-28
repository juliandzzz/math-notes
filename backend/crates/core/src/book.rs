//! Raw book bundle metadata emitted by the Typst bundle exporter.

use serde::{Deserialize, Serialize};

/// Division of a page within a part.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Division {
    Frontmatter,
    Core,
    Solutions,
    Extended,
    SolutionsExtended,
    References,
}

impl Division {
    /// Stable wire representation.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Frontmatter => "frontmatter",
            Self::Core => "core",
            Self::Solutions => "solutions",
            Self::Extended => "extended",
            Self::SolutionsExtended => "solutions-extended",
            Self::References => "references",
        }
    }
}

/// Top-level structure file `book-structure.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BookStructure {
    pub title: String,
    pub subtitle: String,
    pub preface: PageRef,
    pub parts: Vec<BookPart>,
}

/// Reference to a page by slug.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PageRef {
    pub slug: String,
    pub title: String,
}

/// A numbered part of the book.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BookPart {
    pub id: String,
    pub number: String,
    pub title: String,
    pub pages: Vec<BookPage>,
}

/// A page entry in the book structure.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BookPage {
    pub slug: String,
    pub title: String,
    pub division: Division,
    /// Chapter number, absent for front matter and reference pages.
    pub chapter_num: Option<u32>,
}

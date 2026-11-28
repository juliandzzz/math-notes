// Global book states and default appearance values.
//
// This is the small subset of @preview/bookly:5.2.0's state dictionary that the
// book actually reads. The package keeps eighteen states for features this
// project never enables (Tufte margins, marginalia, appendices, subfigures,
// lists of figures); carrying them means every page-scoped `context` that reads
// one drags the whole book into the layout fixed point.
//
// Modules:
//   states.typ        these states and the default colors/fonts
//   localization.typ  the English vocabulary the book prints
//   page.typ          page geometry and the footer page number
//   headings.typ      the chapter/section/division typography
//   figures.typ       figure numbering and caption style
//   outline.typ       contents entry style and the contents itself
//   theme.typ         installs all of the above in one scope
//   lib.typ           the `book` entry point every document calls

/// State the book reads. Each entry is read from a page- or document-scoped
/// `context`; nothing here is per-paragraph.
#let states = (
  // Front matter of the document, printed on the cover.
  author: state("book/author", none),
  title: state("book/title", none),
  // Cover accent color, shared with the outline rules and the Part page.
  colors: state("book/colors"),
  // The vocabulary the book prints ("Part", "Chapter", "Contents").
  localization: state("book/localization"),
  // Numbering pattern of a level-1 heading: "1" prints chapters as 1, 2, 3.
  num-heading: state("book/num-heading", "1"),
  paper-size: state("book/paper-size", "a4"),
  is-mobile: state(
    "book/is-mobile",
    sys.inputs.at("target", default: "") in ("mobile", "true", true) or sys.inputs.at("mobile", default: "") in ("mobile", "true", true),
  ),
  is-ipad: state(
    "book/is-ipad",
    sys.inputs.at("target", default: "") in ("ipad", "true", true) or sys.inputs.at("ipad", default: "") in ("ipad", "true", true),
  ),
  target: state(
    "book/target",
    if sys.inputs.at("target", default: "") != "" {
      sys.inputs.at("target")
    } else if sys.inputs.at("mobile", default: "") in ("mobile", "true", true) {
      "mobile"
    } else if sys.inputs.at("ipad", default: "") in ("ipad", "true", true) {
      "ipad"
    } else {
      "desktop"
    },
  ),
)

/// Default accent colors. The book overrides `primary` only.
#let default-colors = (
  primary: rgb("#c1002a"),
  secondary: rgb("#dddddd").darken(15%),
)

/// Fonts of the book text. Math, raw and the fallback families are set
/// separately by the template, because they are project choices, not book
/// engine ones.
#let default-fonts = (
  size: 11pt,
  body: "New Computer Modern",
  math: "New Computer Modern Math",
  raw: "DejaVu Sans Mono",
)

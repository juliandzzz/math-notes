// The book entry point.
//
// `book` is what a document calls: it sets the document metadata, the text and
// math fonts, the paragraph and reference defaults, and installs the theme. It
// replaces bookly's `bookly(...)` with the features this project uses, and none
// of the ones it does not.
//
// Modules:
//   states.typ        states and the default colors/fonts
//   localization.typ  the English vocabulary the book prints
//   page.typ          page geometry and the footer page number
//   headings.typ      the chapter/section/division typography
//   figures.typ       figure numbering and caption style
//   outline.typ       contents entry style and the contents itself
//   theme.typ         installs all of the above in one scope
//   lib.typ           this file: the `book` entry point and the matter wrappers

// Everything the engine exposes. A document that builds a book needs one import
// line; a document that only wants a piece imports the module directly.
#import "states.typ": states, default-colors, default-fonts
#import "localization.typ": en
#import "theme.typ": theme
#import "headings.typ": reset-counters
#import "outline.typ": tableofcontents

/// Flatten document metadata to a string. The title and author may be content
/// (a markup string with an emphasis or a line break), but `document` wants
/// plain text.
#let _to-string(content) = {
  if type(content) == str { content }
  else if type(content) == array { content.map(_to-string).join(", ") }
  else if content == none { "" }
  else if type(content) in (int, float, bool) { str(content) }
  else if content == [ ] { " " }
  else if content.has("text") { _to-string(content.text) }
  else if content.has("children") { content.children.map(_to-string).join("") }
  else if content.has("body") { _to-string(content.body) }
  else { "" }
}

/// Build a book.
///
/// - title, author: document metadata and the cover text.
/// - colors: merged over the default palette; the project overrides `primary`.
/// - fonts: merged over the default families; the project overrides `body`,
///   `math` and `raw`.
/// - paper: page size, `"a4"` by default.
/// - title-page: content to print before the body (the cover).
///
/// `lang` is fixed to English: the vocabulary is a dictionary, not a resource,
/// and the book has one language.
#let book(
  title: "Title",
  author: "Author Name",
  colors: (:),
  fonts: (:),
  paper: "a4",
  target: auto,
  mobile: auto,
  ipad: auto,
  title-page: none,
  body,
) = {
  let resolved-target = if target != auto {
    target
  } else if mobile in (true, "true", "mobile") {
    "mobile"
  } else if ipad in (true, "true", "ipad") {
    "ipad"
  } else if sys.inputs.at("target", default: "") != "" {
    sys.inputs.at("target")
  } else if sys.inputs.at("mobile", default: "") in (true, "true", "mobile") {
    "mobile"
  } else if sys.inputs.at("ipad", default: "") in (true, "true", "ipad") {
    "ipad"
  } else {
    "desktop"
  }

  let is-m = resolved-target in ("mobile", "true", true)
  let is-pad = resolved-target == "ipad"

  let effective-paper = if paper != "a4" and paper != auto {
    paper
  } else if is-m {
    "mobile"
  } else if is-pad {
    "ipad"
  } else {
    paper
  }

  set document(author: _to-string(author), title: _to-string(title))
  states.author.update(author)
  states.title.update(title)
  states.colors.update(default-colors + colors)
  states.paper-size.update(effective-paper)
  states.is-mobile.update(is-m)
  states.is-ipad.update(is-pad)
  states.target.update(if is-m { "mobile" } else if is-pad { "ipad" } else { "desktop" })
  states.localization.update(en)

  // The phone edition reuses the iPad page and its typography: that page
  // reads well on a phone, and only its height is wrong for the device. So
  // mobile and iPad share one type size and one set of par settings below.
  let base-fonts = if is-m or is-pad {
    (..default-fonts, size: 11.5pt)
  } else {
    default-fonts
  }
  let book-fonts = base-fonts + fonts

  set text(
    font: book-fonts.body,
    lang: "en",
    size: book-fonts.size,
    costs: (widow: 150%, orphan: 150%),
  )

  // Math font, with the stylistic set the book's notation was set in. Equations
  // are unnumbered: nothing in the book is referenced by equation number, and a
  // numbered display makes the engine measure a number slot it never prints.
  show math.equation: set text(font: book-fonts.math, stylistic-set: 1)
  set math.equation(numbering: none)
  show math.equation.where(block: true): set block(above: 0.75em, below: 0.85em)

  // Raw text is set one fifth smaller than the body text; the call site chooses
  // the actual family.
  show raw: set text(font: book-fonts.raw, size: 0.8 * book-fonts.size, ligatures: false)

  // A small first-line indent marks a new paragraph without breaking the rhythm
  // of a proof. Modest tracking variation avoids oversized spaces on math-heavy lines.
  set par(
    justify: true,
    leading: if is-m or is-pad { 0.62em } else { 0.65em },
    spacing: 0.7em,
    first-line-indent: 0.9em,
    justification-limits: (
      spacing: (min: 73%, max: 140%),
      tracking: (min: -0.01em, max: 0.01em),
    ),
  )
  // References carry their target's supplement; the project re-enables it, and
  // disabling it here is what keeps an unset reference from printing "Figure".
  set ref(supplement: none)

  // Contents entries are three levels deep unless the document says otherwise.
  set outline(depth: 3)

  // The cover is printed before the theme is installed, so the page rules the
  // theme sets (paper and foot line) do not reach it. The cover sets its own
  // page geometry and suppresses the footer itself.
  if title-page != none { title-page }

  theme(paper: effective-paper, is-mobile: is-m, is-ipad: is-pad, body)
}

/// The main matter: numbered chapters, sections as "1.1", and the page counter
/// restarted at 1 so that the printed footer counts the body pages.
#let main-matter(body) = context {
  set heading(numbering: "1.1.")
  // The book prints a bare page number; the pattern is not applied by the
  // footer, so this only documents the intent.
  set page(numbering: "1/1")
  counter(page).update(1)
  states.num-heading.update("1")

  body
}

/// Front matter: unnumbered headings, lower-case roman page numbers.
#let front-matter(body) = context {
  set heading(numbering: none)
  set page(numbering: "i")
  counter(page).update(1)

  body
}

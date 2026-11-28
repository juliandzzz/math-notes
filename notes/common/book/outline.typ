// Contents: entry style and the contents element itself.
//
// The style is bookly's classic outline: dot leaders, a bold top tier with room
// above it, and a 1 em / 2 em hanging indent for the second and third tiers. The
// title comes from the localization vocabulary, so a document can rename it
// ("Contents") with a state update.
//
// Modules:
//   states.typ        states and the default colors/fonts
//   localization.typ  the English vocabulary the book prints
//   page.typ          page geometry and the footer page number
//   headings.typ      the chapter/section/division typography
//   figures.typ       figure numbering and caption style
//   outline.typ       this file: contents entry style and the contents itself
//   theme.typ         installs all of the above in one scope
//   lib.typ           the `book` entry point every document calls

#import "states.typ": states

/// Entry style: dot leaders, and each tier indented one more step than the one
/// above. Figure entries are listed with their supplement.
///
/// Level-1 entries take their tier from the heading's role. Every Part heading
/// of the complete book is labelled `<book-part>` (the Part pages of the Core
/// half and the Part banners of the Extended half); those are the bold top
/// tier. A level-1 heading that follows a Part --- a chapter, a note, a Selected
/// Solutions chapter, a reference list --- is listed one step in, in the text
/// weight. Without a Part above it (the preface, or every chapter of a
/// standalone Part) a level-1 entry is the bold top tier.
#let outline-entry = it => {
  show linebreak: none

  if it.element.func() == heading {
    let number = it.prefix()
    if it.element.has("label") and it.element.label == <book-part> {
      block(above: 1.25em, below: 0em)
      v(0.5em)
      link(it.element.location(), strong(it.inner()))
    } else if it.level == 1 {
      context {
        let under-part = query(selector(<book-part>).before(it.element.location())).len() > 0
        if under-part {
          block(above: 0.9em, below: 0em)
          link(it.element.location(), [#h(1em) #number #it.inner()])
        } else {
          block(above: 1.25em, below: 0em)
          v(0.5em)
          link(it.element.location(), [*#number #it.inner()*])
        }
      }
    } else {
      let indent = if it.level == 2 { 1em } else { 2em }
      block(above: 1em, below: 0em)
      link(it.element.location(), [#h(indent) #number #it.inner()])
    }
  } else if it.element.func() == figure {
    block(above: 1.25em, below: 0em)
    v(0.25em)
    link(it.element.location(), [#it.prefix(). #h(0.2em) #it.inner()])
  } else {
    it
  }
}

/// Outline entry defaults: the leader fill and the entry style.
#let outline-rules(body) = {
  set outline.entry(fill: box(width: 1fr, repeat(gap: 0.25em)[.]))
  show outline.entry: outline-entry

  body
}

/// The contents. `depth` is the only project choice: the complete book lists
/// Parts and chapters (depth 1), a standalone Part build also lists its sections
/// (depth 2). The title is a state read, so it resolves to whatever
/// `states.localization` holds when the contents is laid out.
///
/// The title is a heading kept out of the contents themselves; it is still
/// bookmarked, so a PDF reader's sidebar can jump back to the contents.
#let tableofcontents = context {
  show outline: set heading(bookmarked: true)
  outline(title: states.localization.get().toc, indent: 1em)
}
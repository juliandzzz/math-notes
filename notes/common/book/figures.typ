// Figure numbering and caption style.
//
// Bookly numbers image and table figures from the enclosing chapter
// ("Figure 1.1"). Figures of any other kind --- a chapter figure with an explicit
// `kind: "diagram"` and `supplement: [Diagram]` --- keep the numbering their own
// call site gives them, so this rule deliberately targets `kind: image` and
// `kind: table` only.
//
// Modules:
//   states.typ        states and the default colors/fonts
//   localization.typ  the English vocabulary the book prints
//   page.typ          page geometry and the footer page number
//   headings.typ      the chapter/section/division typography
//   figures.typ       this file: figure numbering and caption style
//   outline.typ       contents entry style and the contents itself
//   theme.typ         installs all of the above in one scope
//   lib.typ           the `book` entry point every document calls

/// Caption supplement of a figure that does not set its own.
#let fig-supplement = [Figure]

/// Numbering pattern of a figure: chapter number, then the figure counter
/// within that chapter.
#let _numbering-fig = n => numbering("1.1", counter(heading).get().first(), n)

/// Figure rules, installed once over the document body.
#let figure-rules(body) = {
  show figure.where(kind: image): set figure(
    supplement: fig-supplement,
    numbering: _numbering-fig,
    gap: 1.5em,
  )

  show figure.where(kind: table): set figure(numbering: _numbering-fig)

  // Tables carry their caption above the table, like images do.
  show figure.where(kind: table): it => {
    set figure.caption(position: top)
    it
  }

  show figure: set figure.caption(separator: [ -- ])

  body
}
// Chapter, section and division typography.
//
// Unlike Bookly's classic theme, chapters flow continuously; only Parts
// and explicitly separated divisions open a new page.
//
// Modules:
//   states.typ        states and the default colors/fonts
//   localization.typ  the English vocabulary the book prints
//   page.typ          page geometry and the footer page number
//   headings.typ      this file: the heading typography
//   figures.typ       figure numbering and caption style
//   outline.typ       contents entry style and the contents itself
//   theme.typ         installs all of the above in one scope
//   lib.typ           the `book` entry point every document calls

#import "states.typ": states

/// Reset the counters that restart with a new division. Bookly restarts the
/// equation, figure, table and footnote counters at every level-1 heading; the
/// numbered environments of the book do not depend on it, but the figure and
/// table numbers do.
#let reset-counters = context {
  counter(math.equation).update(0)
  counter(figure.where(kind: image)).update(0)
  counter(figure.where(kind: table)).update(0)
  counter(footnote).update(0)
}

/// The heading typography of the book.
#let heading-rules(body) = {
  show heading.where(level: 1): head => context {
    set par(first-line-indent: 0em, justify: false)
    set align(left)
    reset-counters

    let title = text(size: 1.55em, weight: "bold", head.body)
    let opening = if head.numbering == none {
      title
    } else {
      let label = text(size: 0.85em, weight: "regular", tracking: 0.035em, fill: states.colors.get().primary)[
        Chapter #counter(heading).display(states.num-heading.get())
      ]
      stack(spacing: 0.4em, label, title)
    }
    block(above: 1.65em, below: 1em, breakable: false, sticky: true, opening)
  }

  show heading.where(level: 2): it => context {
    set par(first-line-indent: 0em, justify: false)
    block(above: 1.65em, below: 0.9em, sticky: true)[
      #it
    ]
  }

  show heading.where(level: 3): it => context {
    set par(first-line-indent: 0em, justify: false)
    block(above: 1.25em, below: 0.8em, sticky: true)[
      #it
    ]
  }

  body
}

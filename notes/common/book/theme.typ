// The theme: one call that installs every presentation rule of the book.
//
// Bookly's model is a dictionary of theme functions (`classic = (theme: ...,
// part: ...)`) merged with a user theme. The book overrides exactly one thing ---
// the page-break behavior of level-1 headings --- and that behavior now lives in
// `headings.typ`, so no merging machinery is needed: the theme is a plain
// sequence of installs, and a caller that wants a different rule simply installs
// its own show rule inside the body.
//
// Modules:
//   states.typ        states and the default colors/fonts
//   localization.typ  the English vocabulary the book prints
//   page.typ          page geometry and the footer page number
//   headings.typ      the chapter/section/division typography
//   figures.typ       figure numbering and caption style
//   outline.typ       contents entry style and the contents itself
//   theme.typ         this file: installs all of the above in one scope
//   lib.typ           the `book` entry point every document calls

#import "states.typ": states
#import "page.typ": page-rules
#import "headings.typ": heading-rules
#import "figures.typ": figure-rules
#import "outline.typ": outline-rules

/// Install the page, heading, figure and contents rules over `body`.
///
/// The installs are nested rather than sequential only because each module
/// returns `{ ...; body }`; their selectors do not overlap, so the nesting does not
/// change which rule wins.
///
/// `paper` is passed in rather than read from `states.paper-size`: a state read
/// needs a `context`, and every state read is a point the layout fixed point has
/// to settle. The caller already knows the paper size.
#let theme(paper: "a4", is-mobile: false, is-ipad: false, body) = {
  page-rules(
    paper: paper,
    is-mobile: is-mobile,
    is-ipad: is-ipad,
    heading-rules(
      figure-rules(
        outline-rules(body),
      ),
    ),
  )
}
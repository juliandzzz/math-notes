// Page geometry and the footer page number.
//
// Bookly's classic theme sets the page in a theme function that is installed as
// a show rule over the whole body, so these `set` rules reach every page. The
// running head is not part of this engine: it resolved a `hydra` query and a live
// heading-counter display on every page, and the book prints no running head, so
// the expensive machinery is left out rather than switched off inside a page
// header function.
//
// Modules:
//   states.typ        states and the default colors/fonts
//   localization.typ  the English vocabulary the book prints
//   page.typ          this file: page geometry and the footer page number
//   headings.typ      the chapter/section/division typography
//   figures.typ       figure numbering and caption style
//   outline.typ       contents entry style and the contents itself
//   theme.typ         installs all of the above in one scope
//   lib.typ           the `book` entry point every document calls

#import "states.typ": states

/// The page number, centered at the foot of the page.
///
/// Printing the live counter is deliberate: the book's own page counter starts
/// at 1 on the first main-matter page, and the footer shows that value on its
/// own (the page numbering pattern is not applied).
#let page-footer = context {
  set align(center)
  set text(size: 0.87em, fill: luma(65), number-type: "lining", number-width: "tabular")
  counter(page).display()
}

/// Page setup shared by every page: A4, mobile, or iPad (overridable), a foot line, and the
/// footnote separator rule.
#let page-rules(paper: "a4", is-mobile: false, is-ipad: false, body) = {
  set footnote.entry(separator: line(length: 30% + 0pt, stroke: 0.05em))
  if is-mobile or paper == "mobile" {
    // Phone reading format: the iPad page with the phone's *safe* area shape.
    // The width and typography are the iPad edition's, because that page reads
    // well on a phone; only the height is re-derived.
    //
    // The height cannot simply be 852 - 59 - 34. A reader scales the page to the
    // screen width and then centres it vertically, so whatever is left over from
    // 852 is split between top and bottom, and the page only clears the Dynamic
    // Island if *half* the leftover is at least the 59pt island inset. That needs
    // a page of 852 - 2*59 = 734pt or less. 730pt is used: it clears the island
    // by 2pt, which absorbs rounding and antialiasing, and still leaves 61pt at
    // the foot, well clear of the 34pt home indicator.
    // Margins are tighter than the iPad's: the phone screen is the whole medium,
    // so 4mm/6mm buys about 3% more characters per line at no cost in display
    // breaks, while still leaving roughly 10pt of clear screen at each side once
    // the page is scaled to fill the device.
    set page(
      width: 158mm,
      height: 158mm * 730 / 393,
      margin: (x: 4mm, top: 6mm, bottom: 6mm),
      footer: page-footer,
    )
    body
  } else if is-ipad or paper in ("ipad", "a5") {
    if paper == "a5" {
      set page(
        paper: "a5",
        margin: (x: 5mm, top: 7mm, bottom: 7mm),
        footer: page-footer,
      )
      body
    } else {
      // 10.9" iPad screen-matched format: 158mm x 227mm, whose 0.696 ratio
      // matches the device's 1640 x 2360 instead of the nominal 4:3, so a
      // page filled on the iPad leaves no letterbox. Compact 6mm x-margin,
      // 8mm y-margin.
      set page(
        width: 158mm,
        height: 227mm,
        margin: (x: 6mm, top: 8mm, bottom: 8mm),
        footer: page-footer,
      )
      body
    }
  } else if type(paper) == dictionary {
    set page(..paper, footer: page-footer)
    body
  } else {
    set page(paper: paper, footer: page-footer)
    body
  }
}

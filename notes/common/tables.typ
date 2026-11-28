// Reference tables shared across the numbered Parts.
//
// Two layers make the book's single table style:
//
// 1. `notes/common/template.typ` installs the rules for every table: booktyps
//    (`@preview/booktyps:0.1.0`) reads each table's own structure and draws a
//    heavy rule above and below and a light rule under `table.header`; no
//    vertical rules and no shaded header band.
// 2. This module owns the rest of the look --- columns, padding, type size,
//    alignment and bold header cells --- so a table in a chapter is one call,
//    not a repeated block of layout options.
//
// `guide-table` is the reading-guide layout, `comparison-table` the four-column
// side-by-side comparison, and `data-table` any ordinary header-plus-rows
// table: truth tables, operation tables, identity tables, notation summaries.

// The one implementation the helpers below go through.
//
// `rows` is an array of rows, each an array of cells, as `table` takes them.
// A nonempty `header` becomes a real `table.header`, which is what draws the
// light rule beneath it; its cells are wrapped bold here because a show rule on
// `table.header` cannot reach the header's cells.
#let _book-table(
  rows,
  columns: auto,
  header: (),
  align: left,
  size: auto,
  inset: auto,
  ragged: false,
  breakable: auto,
) = context {
  let table-size = if size != auto { size } else { 9.5pt }
  let table-inset = if inset != auto { inset } else { 5pt }
  // A short table is one unbreakable block, so a page break cannot leave the
  // header and a single row stranded at the foot of a page. A longer table may
  // break; its header repeats on the following page.
  let table-breakable = if breakable != auto { breakable } else { rows.len() > 8 }
  let header-cells = header.map(cell => {
    if cell.func() == table.cell { cell } else { text(weight: "bold", cell) }
  })

  block(
    width: 100%,
    above: 0.8em,
    below: 1.1em,
    breakable: table-breakable,
  )[
    #set text(size: table-size)
    #set par(justify: not ragged)
    #table(
      columns: columns,
      inset: table-inset,
      align: align,
      ..if header-cells.len() > 0 { (table.header(..header-cells),) } else { () },
      ..rows.flatten(),
    )
  ]
}

// An ordinary table: a bold header row plus data rows, in the book's one table
// style. `rows` holds the body rows, `header` the header cells, and `columns`
// the track widths (an integer or a track list). Use `align: center` for tables
// of numbers; every other table is left aligned.
#let data-table(
  rows,
  columns: auto,
  header: (),
  align: left,
  size: auto,
  inset: auto,
  breakable: auto,
) = _book-table(
  rows,
  columns: columns,
  header: header,
  align: align,
  size: size,
  inset: inset,
  breakable: breakable,
)

// The shared reading-guide layout.
//
// `rows` is an array of rows; it is flattened into cells as `table` expects.
// `columns` and `header` are the per-Part choices. `ragged` is kept for the
// Parts that set their reading guides ragged by hand.
#let guide-table(
  rows,
  columns: (2.1fr, 1.25fr, 1.25fr, 1.1fr),
  header: (),
  size: auto,
  inset: auto,
  ragged: auto,
) = context {
  let table-ragged = if ragged != auto { ragged } else { false }
  _book-table(
    rows,
    columns: columns,
    header: header,
    align: (left,),
    size: size,
    inset: inset,
    ragged: table-ragged,
    // Reading guides may run long and already break across pages.
    breakable: true,
  )
}

// A four-column comparison table, used when several constructions are placed
// side by side. `rows` is an array of 4-cell rows:
// (construction, invariant produced, functoriality, standing assumptions).
#let comparison-table(rows) = context {
  // Ragged, not justified: thin columns and long words otherwise spread apart.
  // The stacked single-column fallback that the 65mm phone page needed is gone;
  // the phone page is now the iPad page, so the four-column table fits it.
  _book-table(
    rows,
    columns: (1.05fr, 1.35fr, 1.35fr, 1.45fr),
    header: ([Construction], [Structured invariant], [Functorial in], [Standing assumptions]),
    size: 9pt,
    inset: 4.5pt,
    ragged: true,
    // PDF keeps short comparisons together; HTML has no page boundaries.
    breakable: if target() == "html" { true } else { auto },
  )
}
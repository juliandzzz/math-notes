// Part I-specific reading-guide layout.
//
// The shared `guide-table` implementation lives in `notes/common/tables.typ`.
// Chapters import reusable diagram and template helpers directly from `common/`.

#import "/notes/common/tables.typ": guide-table

// A reading-guide table for Part I: four reference columns
// (MLC / LAMR / TPIL). `rows` is an array of 4-cell rows:
// (topic, MLC sections, LAMR sections, TPIL sections).
#let reading-guide(rows) = guide-table(
  rows,
  columns: (2.1fr, 1.25fr, 1.25fr, 1.1fr),
  header: ([*Topic*], [*MLC*], [*LAMR*], [*TPIL*]),
)

#import "/notes/common/tables.typ": guide-table

// A three-column reading guide for Part IX: topic, sources, and the chapter or
// section that develops the material.
#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.1fr, 2.15fr, 0.95fr),
  header: ([*Topic*], [*Source and sections*], [*Developed in*]),
  ragged: true,
)

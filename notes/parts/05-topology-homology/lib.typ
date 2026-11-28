// Part V-specific reading-guide layout.
//
// Shared templates, diagrams, and table primitives live in `notes/common/` and
// are imported directly by the chapters that use them.

#import "/notes/common/tables.typ": guide-table

// A reading-guide table for Part V.
//
// Part V draws on five sources, so the middle column names the source and the
// sections together rather than fixing one book per column. `rows` is an array
// of 3-cell rows: (topic, source and sections, where developed).
#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.05fr, 2.25fr, 0.95fr),
  header: ([*Topic*], [*Source and sections*], [*Developed in*]),
  ragged: true,
)

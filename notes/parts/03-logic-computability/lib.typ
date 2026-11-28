// Part III-specific reading-guide layout.
//
// Shared templates, diagrams, and table primitives live in `notes/common/` and
// are imported directly by the chapters that use them.

#import "/notes/common/tables.typ": guide-table

// Part III's references are the same three books used by the former Part I:
// MLC, LAMR and TPIL. `rows` is an array of 4-cell rows:
// (topic, MLC sections, LAMR sections, TPIL sections).
#let reading-guide(rows) = guide-table(
  rows,
  columns: (2.1fr, 1.25fr, 1.25fr, 1.1fr),
  header: ([*Topic*], [*MLC*], [*LAMR*], [*TPIL*]),
)

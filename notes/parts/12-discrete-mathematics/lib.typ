// Discrete Mathematics reading-guide layout and optional cross-curriculum refs.
// Shared rendering lives in notes/common/; chapters import it directly.

#import "/notes/common/tables.typ": guide-table

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.05fr, 2.15fr, 0.95fr),
  header: ([*Topic*], [*Source and sections*], [*In this chapter*]),
  ragged: true,
)

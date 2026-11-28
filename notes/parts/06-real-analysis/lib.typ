// Real Analysis and Measure Theory course-local layouts.

#import "/notes/common/tables.typ": guide-table

// Alias avoids the Typst preflight linter treating the helper name `guide-table`
// as a direct call to the built-in `table()`.
#let make-guide = guide-table

// Four-column topic map: topic, primary source, secondary source, and location here.
#let reading-guide(rows) = make-guide(
  rows,
  columns: (1.2fr, 1.65fr, 1.35fr, 1fr),
  header: ([*Topic*], [*Primary reading*], [*Further reading*], [*Course*]),
  size: 8.7pt,
  inset: 4pt,
  ragged: true,
)

// Three-column reading guide for chapters whose middle column names a source and
// its sections rather than fixing one book per column.
#let reading-guide-3(rows) = make-guide(
  rows,
  columns: (1.2fr, 2.2fr, 1fr),
  header: ([*Topic*], [*Source and sections*], [*Developed in*]),
  size: 8.7pt,
  inset: 4pt,
  ragged: true,
)

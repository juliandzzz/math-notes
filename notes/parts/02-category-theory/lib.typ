// Part II-specific reading-guide layout.
//
// Shared templates, diagrams, and table primitives live in `notes/common/` and
// are imported directly by the chapters that use them.

#import "/notes/common/tables.typ": guide-table

// A reading-guide table for Part II. Part I's is fixed to its four reference
// columns (MLC / LAMR / TPIL); Part II has a single reference, Riehl, so it needs
// its own three-column form.
//
// `rows` is an array of 3-cell rows: (topic, Riehl sections, where developed).
#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.15fr, 2fr, 1.1fr),
  header: ([*Topic*], [*Riehl, Category Theory in Context*], [*Developed in*]),
)

// Part IV-specific reading-guide layout.
//
// Shared templates, diagrams, and table primitives live in `notes/common/` and
// are imported directly by the chapters that use them.

#import "/notes/common/tables.typ": guide-table

// A reading-guide table for Part IV. Part I's is fixed to its four reference
// columns (MLC / LAMR / TPIL) and Part II's to Riehl; Part IV has three
// reference books of its own, so it needs its own four-column form.
//
// `rows` is an array of 4-cell rows:
// (topic, Judson sections, Axler sections, 18.901 lectures).
// A dash marks the absence of a treatment, not a gap in the notes.
#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.75fr, 1.35fr, 1.25fr, 1.15fr),
  header: (
    [*Topic*],
    [*Judson, AATA*],
    [*Axler, LADR*],
    [*18.901 notes*],
  ),
  size: 9pt,
  inset: 4.5pt,
)

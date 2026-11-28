// Part III --- Computability and Type Theory: authoritative content.
//
// This Part builds on the foundations of Part I. Part I now carries formal
// languages, Tarski semantics, and the proof systems with their soundness,
// completeness, and compactness theorems. Part III starts from those results and
// studies computability, arithmetization and incompleteness, undecidability, the
// lambda calculus, type theory, and formalization in Lean.
//
// Six Core chapters carry the main line; three Extended Notes deepen it. Both entry
// points build from this file:
//
//   parts/03-logic-computability/main.typ   the standalone Part III PDF
//   notes/main.typ          the complete book
//
// so there is exactly one copy of every chapter and note.

#import "/notes/common/template.typ": division, part-banner, solutions-chapter

#let part-info = (number: "III", title: "Computability and Type Theory")

#let frontmatter() = {
  include "/notes/parts/03-logic-computability/frontmatter/motivation.typ"
  include "/notes/parts/03-logic-computability/frontmatter/reading-map.typ"
  include "/notes/parts/03-logic-computability/frontmatter/notation.typ"
}

#let core() = {
  counter(heading).update(0)
  counter(heading.where(level:1)).update(0)

  // -- Core Notes ------------------------------------------------------------
  // The six chapters form one route: arithmetic and effective syntax,
  // computability, arithmetization and incompleteness, undecidability of
  // validity and Presburger arithmetic, lambda calculus and type theory, then
  // formalization in Lean.
  {
    include "/notes/parts/03-logic-computability/core/ch01-arithmetic.typ"

    include "/notes/parts/03-logic-computability/core/ch02-computability.typ"

    include "/notes/parts/03-logic-computability/core/ch03-incompleteness.typ"

    include "/notes/parts/03-logic-computability/core/ch04-undecidability.typ"

    include "/notes/parts/03-logic-computability/core/ch05-lambda-types.typ"

    include "/notes/parts/03-logic-computability/core/ch06-lean.typ"
  }
}

#let extended(part: none) = {
  if part == none { division([Extended Notes]) } else { part-banner(part) }

  include "/notes/parts/03-logic-computability/extended/motivation.typ"
  include "/notes/parts/03-logic-computability/extended/reading-map.typ"
  include "/notes/parts/03-logic-computability/extended/notation.typ"

  {
    counter(heading).update(0)
    counter(heading.where(level:1)).update(0)

    include "/notes/parts/03-logic-computability/extended/ch01-type-theory.typ"

    include "/notes/parts/03-logic-computability/extended/ch02-lean-advanced.typ"

    include "/notes/parts/03-logic-computability/extended/ch03-lawvere-curry-howard-lambek.typ"

    include "/notes/parts/03-logic-computability/extended/ch04-pl-semantics-verification.typ"
  }
}

#let solutions() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/03-logic-computability/core/solution/ch03-incompleteness.typ"
  include "/notes/parts/03-logic-computability/core/solution/ch04-undecidability.typ"
  include "/notes/parts/03-logic-computability/core/solution/ch05-lambda-types.typ"
  include "/notes/parts/03-logic-computability/core/solution/ch06-lean.typ"
}

#let solutions-extended() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/03-logic-computability/extended/solution/ch01-type-theory.typ"
  include "/notes/parts/03-logic-computability/extended/solution/ch02-lean-advanced.typ"
}

#let references() = {
  show heading: set heading(numbering: none)
  include "/notes/parts/03-logic-computability/references.typ"
}

#let body() = {
  core()
  solutions()
  extended()
  solutions-extended()
  references()
}

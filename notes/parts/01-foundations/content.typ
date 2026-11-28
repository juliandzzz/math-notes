// Part I --- Foundations of Mathematical Structures: authoritative content.
//
// This file holds the Part's ordered material and its Part-local presentation
// rules, and nothing else: no cover, no table of contents, no page setup. Both
// entry points build from it:
//
//   parts/01-foundations/main.typ   the standalone Part I PDF
//   notes/main.typ         the complete book
//
// so there is exactly one copy of every chapter and note.
//
// The eight Core chapters follow the construction of mathematical foundations
// itself: logic and formal language (syntax, truth, and proof methods), sets,
// relations, functions, induction and types, operations and algebraic
// structures, then the mathematical study of Chapter 1's syntax with its Tarski
// semantics, and finally proof systems with soundness, completeness, and
// compactness. Part II then abstracts the resulting objects and their
// structure-preserving maps.
//
// Each composition function scopes this Part's heading counter and presentation
// rules locally, so they cannot leak into another Part of the complete book.

#import "/notes/common/template.typ": division, part-banner, solutions-chapter

// This Part's identity. The complete book passes it to `extended()` (and
// `references()`), whose blocks sit inside a book-level division and therefore
// open with the Part's name; a standalone Part's cover already names the Part.
#let part-info = (number: "I", title: "Foundations of Mathematics")

// The Part's opening sections: the Reading Map then the Notation summary. They
// are unnumbered and outside the chapter counter, and they run straight on from
// the Part banner (no page of their own, no division page before the first
// chapter).
#let frontmatter() = {
  include "/notes/parts/01-foundations/frontmatter/motivation.typ"
  include "/notes/parts/01-foundations/frontmatter/reading-map.typ"

  include "/notes/parts/01-foundations/frontmatter/notation.typ"
}

// The Core block: eight chapters, followed by their Selected Solutions. The four
// Extended Notes, with their own Selected Solutions, follow that.
#let core() = {
  // Each Part numbers its own chapters from 1. In the complete book Part I is
  // composed first, so the reset is a no-op there; in a standalone build it is
  // the first material in the document. Either way the update is harmless.
  counter(heading).update(0)
  counter(heading.where(level:1)).update(0)

  // -- Core Notes ------------------------------------------------------------
  // Chapters 1--8: the construction route from informal logic to formal semantics
  // and metatheory.
  {
    include "/notes/parts/01-foundations/core/01-logic-proof.typ"

    include "/notes/parts/01-foundations/core/02-sets-constructions.typ"

    include "/notes/parts/01-foundations/core/03-relations-orders.typ"

    include "/notes/parts/01-foundations/core/04-functions-mappings.typ"

    include "/notes/parts/01-foundations/core/05-induction-recursion-types.typ"

    include "/notes/parts/01-foundations/core/06-operations-structures.typ"

    include "/notes/parts/01-foundations/core/07-formal-languages.typ"

    include "/notes/parts/01-foundations/core/08-proof-systems.typ"
  }

}

#let extended(part: none) = {
  // -- Extended Notes --------------------------------------------------------
  // Four notes deepen the constructions of the Core chapters: inductive types and
  // quotient constructions, cardinality and choice, model theory, and proof
  // theory. They are numbered from 1 in a sequence of their own.
  if part == none { division([Extended Notes]) } else { part-banner(part) }

  include "/notes/parts/01-foundations/extended/motivation.typ"
  include "/notes/parts/01-foundations/extended/reading-map.typ"
  include "/notes/parts/01-foundations/extended/notation.typ"

  {
    counter(heading).update(0)
    counter(heading.where(level:1)).update(0)

    include "/notes/parts/01-foundations/extended/ch01-inductive-types.typ"

    include "/notes/parts/01-foundations/extended/ch02-cardinal-ordinal.typ"

    include "/notes/parts/01-foundations/extended/ch03-model-theory.typ"

    include "/notes/parts/01-foundations/extended/ch04-proof-theory.typ"
  }

}

// Selected Solutions to this Part's exercises, in two unnumbered chapters: the
// answers to the Core chapters' exercises follow the Core chapters, and the
// answers to the Extended Notes' exercises follow the Extended Notes.
#let solutions() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/01-foundations/core/solution/01-logic-proof.typ"
  include "/notes/parts/01-foundations/core/solution/02-sets-constructions.typ"
  include "/notes/parts/01-foundations/core/solution/03-relations-orders.typ"
  include "/notes/parts/01-foundations/core/solution/04-functions-mappings.typ"
  include "/notes/parts/01-foundations/core/solution/05-induction-recursion-types.typ"
  include "/notes/parts/01-foundations/core/solution/06-operations-structures.typ"
  include "/notes/parts/01-foundations/core/solution/07-formal-languages.typ"

  include "/notes/parts/01-foundations/core/solution/08-proof-systems.typ"
}

#let solutions-extended() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/01-foundations/extended/solution/ch01-inductive-types.typ"
  include "/notes/parts/01-foundations/extended/solution/ch02-cardinal-ordinal.typ"

  include "/notes/parts/01-foundations/extended/solution/ch03-model-theory.typ"

  include "/notes/parts/01-foundations/extended/solution/ch04-proof-theory.typ"
}

// The whole Part in its original order: registered by the standalone Part build,
// which keeps Core and Extended Notes together and closes each block with its own
// answers. The complete book composes the same blocks: all Parts' Core Notes
// first, each followed by its Core answers, then each Part's Extended Notes, each
// followed by its Extended answers.
#let references() = {
  show heading: set heading(numbering: none)
  include "/notes/parts/01-foundations/references.typ"
}

#let body() = {
  core()
  solutions()
  extended()
  solutions-extended()
  references()
}

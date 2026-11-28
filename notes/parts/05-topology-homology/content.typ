// Part V --- Structural Mathematics: authoritative content.
//
// This file holds the Part's ordered material and its Part-local presentation
// rules, and nothing else: no cover, no table of contents, no page setup. Both
// entry points build from it:
//
//   parts/05-topology-homology/main.typ   the standalone Part V PDF
//   notes/main.typ         the complete four-Part book
//
// so there is exactly one copy of every chapter.
//
// The material is exposed in ordered blocks so the unified book can compose
// Parts I--V's Core Notes and Extended Notes separately. A standalone Part build
// uses `body()` after its `frontmatter()`.
//
// Each composition function scopes this Part's numbering, statement break policy
// and heading hyphenation rule locally, so they cannot leak into another Part.

#import "/notes/common/template.typ": division, part-banner, solutions-chapter

// This Part's identity. The complete book passes it to `extended()` (and
// `references()`), whose blocks sit inside a book-level division and therefore
// open with the Part's name; a standalone Part's cover already names the Part.
#let part-info = (number: "V", title: "Topology and Homological Algebra")

// The Part's opening sections: the Reading Map then the Notation summary. They
// are unnumbered and outside the chapter counter, and they run straight on from the
// Part banner (no page of their own, no division page before the first chapter).
#let frontmatter() = {
  include "/notes/parts/05-topology-homology/frontmatter/motivation.typ"
  include "/notes/parts/05-topology-homology/frontmatter/reading-map.typ"

  include "/notes/parts/05-topology-homology/frontmatter/notation.typ"
}

// Numbered material: five core chapters, five extended notes, then the selected
// solutions.
#let core() = {
  // Each Part numbers its own chapters from 1, so a Part composed after another one
  // in the complete book must reset the heading counter. In a standalone build
  // this is the first material in the document and the update is a no-op.
  counter(heading).update(0)
  counter(heading.where(level:1)).update(0)

  // Keep a numbered environment's box on one page: a statement split after its
  // title line leaves an untitled tinted fragment at the top of the next page.
  show figure.where(kind: "theorem"): set block(breakable: false)
  show figure.where(kind: "definition"): set block(breakable: false)
  show figure.where(kind: "example"): set block(breakable: false)
  show figure.where(kind: "exercise"): set block(breakable: false)

  // Display headings are set ragged instead of hyphenated: "Spectral Se-quences"
  // in a unit or note title reads as a typo, and a heading has room to wrap.
  show heading: it => {
    set text(hyphenate: false)
    it
  }

  // -- Core Notes ------------------------------------------------------------
  // Chapters 1--5: metric and topological spaces, the structural synthesis of the
  // algebraic categories, the fundamental group, homology and cohomology, and
  // homological algebra.
  // QA markers: `sh notes/parts/05-topology-homology/verify.sh` queries these three labels to
  // measure the Core page span and the total length of the book, so the page
  // budget is checked against the ticket's "35--55 pages of Core Notes" rather
  // than against a single total that depends on the Extended Notes.
  context [ #metadata(here().page()) <co4-qa-core-start> ]

  {
    include "/notes/parts/05-topology-homology/core/ch01-metric-topological.typ"

    include "/notes/parts/05-topology-homology/core/ch02-synthesis.typ"

    include "/notes/parts/05-topology-homology/core/ch03-topology.typ"

    include "/notes/parts/05-topology-homology/core/ch04-homology.typ"

    include "/notes/parts/05-topology-homology/core/ch05-homological-algebra.typ"
  }

}

#let extended(part: none) = {
  // -- Extended Notes --------------------------------------------------------
  // Optional advanced material, numbered from 1 in its own sequence.
  // The heading counter is reset to zero for this division.
  if part == none { division([Extended Notes]) } else { part-banner(part) }

  context [ #metadata(here().page()) <co4-qa-extended-start> ]

  include "/notes/parts/05-topology-homology/extended/motivation.typ"
  include "/notes/parts/05-topology-homology/extended/reading-map.typ"
  include "/notes/parts/05-topology-homology/extended/notation.typ"

  {
    counter(heading).update(0)
    counter(heading.where(level:1)).update(0)

    include "/notes/parts/05-topology-homology/extended/ch01-higher-homotopy.typ"

    include "/notes/parts/05-topology-homology/extended/ch02-lean.typ"

    include "/notes/parts/05-topology-homology/extended/ch03-derived-functors.typ"

    include "/notes/parts/05-topology-homology/extended/ch04-categorical-interpretations.typ"

    include "/notes/parts/05-topology-homology/extended/ch05-condensed-mathematics.typ"

    include "/notes/parts/05-topology-homology/extended/ch06-k-theory-cobordism-diff-cohomology.typ"
  }

}

// Selected Solutions to this Part's Core exercises, placed directly after the
// Core chapters. The Extended Notes carry exercises but no selected answers, so
// there is no second solutions chapter; the composer places this one after
// `core()`.
#let solutions() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/05-topology-homology/core/solution/ch01-metric-topological.typ"
  include "/notes/parts/05-topology-homology/core/solution/ch02-synthesis.typ"
  include "/notes/parts/05-topology-homology/core/solution/ch03-topology.typ"
  include "/notes/parts/05-topology-homology/core/solution/ch04-homology.typ"
  include "/notes/parts/05-topology-homology/core/solution/ch05-homological-algebra.typ"
}

// The whole Part in its original order: registered by the standalone Part build,
// which keeps Core and Extended Notes together. The complete book composes the
// four Parts' `core()` blocks first and their `extended()` blocks after that.
#let references() = {
  show heading: set heading(numbering: none)
  include "/notes/parts/05-topology-homology/references.typ"
}

#let body() = {
  core()
  solutions()
  extended()
  references()
}

// Part II --- Category Theory and Universal Constructions: authoritative content.
//
// This file holds the Part's ordered material and its Part-local presentation
// rules, and nothing else: no cover, no table of contents, no page setup. Both
// entry points build from it:
//
//   parts/02-category-theory/main.typ   the standalone Part II PDF
//   notes/main.typ         the complete four-Part book
//
// so there is exactly one copy of every chapter.
//
// The material is exposed in ordered blocks so the unified book can compose
// the four Parts' Core Notes and Extended Notes in separate passes. A standalone
// Part build uses `body()` after its `frontmatter()`.
//
// Each composition function scopes this Part's heading-counter resets locally,
// so they cannot leak into another Part.

#import "/notes/common/template.typ": division, part-banner, solutions-chapter

// This Part's identity. The complete book passes it to `extended()` (and
// `references()`), whose blocks sit inside a book-level division and therefore
// open with the Part's name; a standalone Part's cover already names the Part.
#let part-info = (number: "II", title: "Category Theory and Universal Constructions")

// The Part's opening sections: the Reading Map then the Notation summary. They
// are unnumbered and outside the chapter counter, and they run straight on from the
// Part banner (no page of their own, no division page before the first chapter).
#let frontmatter() = {
  include "/notes/parts/02-category-theory/frontmatter/motivation.typ"
  include "/notes/parts/02-category-theory/frontmatter/reading-map.typ"

  include "/notes/parts/02-category-theory/frontmatter/notation.typ"
}

// The Core block: six core chapters, followed by their Selected Solutions. The six
// Extended Notes, with the answers to Note F, follow that.
#let core() = {
  // Each Part numbers its own chapters from 1, so a Part composed after another one
  // in the complete book must reset the heading counter. In a standalone build
  // this is the first material in the document and the update is a no-op.
  counter(heading).update(0)
  counter(heading.where(level:1)).update(0)

  // -- Core Notes ------------------------------------------------------------
  // Chapters 1--6: the categorical language needed for algebra, topology, linear
  // algebra and theoretical computer science.
  {
    include "/notes/parts/02-category-theory/core/ch01-categories.typ"

    include "/notes/parts/02-category-theory/core/ch02-functors.typ"

    include "/notes/parts/02-category-theory/core/ch03-yoneda.typ"

    include "/notes/parts/02-category-theory/core/ch04-limits.typ"

    include "/notes/parts/02-category-theory/core/ch05-adjunctions.typ"

    include "/notes/parts/02-category-theory/core/ch06-lean.typ"
  }

}

#let extended(part: none) = {
  // -- Extended Notes --------------------------------------------------------
  // Optional advanced material, numbered from 1 in its own sequence.
  // The heading counter is reset to zero for this division.
  if part == none { division([Extended Notes]) } else { part-banner(part) }

  include "/notes/parts/02-category-theory/extended/motivation.typ"
  include "/notes/parts/02-category-theory/extended/reading-map.typ"
  include "/notes/parts/02-category-theory/extended/notation.typ"

  {
    counter(heading).update(0)
    counter(heading.where(level:1)).update(0)

    include "/notes/parts/02-category-theory/extended/ch01-foundations.typ"

    include "/notes/parts/02-category-theory/extended/ch02-limits.typ"

    include "/notes/parts/02-category-theory/extended/ch03-adjunctions.typ"

    include "/notes/parts/02-category-theory/extended/ch04-monads.typ"

    include "/notes/parts/02-category-theory/extended/ch05-kan.typ"

    include "/notes/parts/02-category-theory/extended/ch06-order-theory.typ"

    include "/notes/parts/02-category-theory/extended/ch07-monoidal-fusion-tqft.typ"

    include "/notes/parts/02-category-theory/extended/ch08-derived-model-infinity-hott.typ"
  }

}

// Selected Solutions. The Core answers follow the Core chapters, and the
// Extended answers (to Note F's exercises) follow the Extended Notes; each is an
// unnumbered chapter placed directly after the material it answers.
#let solutions() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/02-category-theory/core/solution/ch01-categories.typ"
  include "/notes/parts/02-category-theory/core/solution/ch02-functors.typ"
  include "/notes/parts/02-category-theory/core/solution/ch03-yoneda.typ"
  include "/notes/parts/02-category-theory/core/solution/ch04-limits.typ"
  include "/notes/parts/02-category-theory/core/solution/ch05-adjunctions.typ"
  include "/notes/parts/02-category-theory/core/solution/ch06-lean.typ"
}

#let solutions-extended() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/02-category-theory/extended/solution/ch06-order-theory.typ"
}

// The whole Part in its original order: registered by the standalone Part build,
// which keeps Core and Extended Notes together and closes each block with its own
// answers. The complete book composes the same blocks in its two passes.
#let references() = {
  show heading: set heading(numbering: none)
  include "/notes/parts/02-category-theory/references.typ"
}

#let body() = {
  core()
  solutions()
  extended()
  solutions-extended()
  references()
}

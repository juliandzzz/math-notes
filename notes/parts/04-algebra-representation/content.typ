// Part IV --- Fundamental Mathematical Structures: authoritative content.
//
// This file holds the Part's ordered material and its Part-local presentation
// rules, and nothing else: no cover, no table of contents, no page setup. Both
// entry points build from it:
//
//   parts/04-algebra-representation/main.typ   the standalone Part IV PDF
//   notes/main.typ         the complete four-Part book
//
// so there is exactly one copy of every chapter.
//
// The material is exposed in ordered blocks so the unified book can compose
// the four Parts' Core Notes and Extended Notes in separate passes. A standalone
// Part build uses `body()` after its `frontmatter()`.
//
// Each composition function scopes this Part's numbering and table-cell policy
// locally, so they cannot change how another Part of the complete book paginates.

#import "/notes/common/template.typ": division, part-banner, solutions-chapter

// This Part's identity. The complete book passes it to `extended()` (and
// `references()`), whose blocks sit inside a book-level division and therefore
// open with the Part's name; a standalone Part's cover already names the Part.
#let part-info = (number: "IV", title: "Algebra and Representation Theory")

// The Part's opening sections: the Reading Map then the Notation summary. They
// are unnumbered and outside the chapter counter, and they run straight on from the
// Part banner (no page of their own, no division page before the first chapter).
#let frontmatter() = {
  include "/notes/parts/04-algebra-representation/frontmatter/motivation.typ"
  include "/notes/parts/04-algebra-representation/frontmatter/reading-map.typ"

  include "/notes/parts/04-algebra-representation/frontmatter/notation.typ"
}

// The Core block: six core chapters, followed by their Selected Solutions. The seven
// Extended Notes, with the answers to the last Extended Note, follow that.
#let core() = {
  // Each Part numbers its own chapters from 1, so a Part composed after another one
  // in the complete book must reset the heading counter. In a standalone build
  // this is the first material in the document and the update is a no-op.
  counter(heading).update(0)
  counter(heading.where(level:1)).update(0)

  // Typst 0.15 breaks a *row* of a table across a page boundary when the row is
  // taller than the remaining space, which splits a cell's text and leaves a
  // headerless fragment on the next page (the wide category table in Part II's
  // Chapter 6 did exactly this at pp. 74--75). Part IV's tables are small and
  // comparison-oriented, so keep every cell whole and let a row move to the next
  // page instead. A plain `set` rule is required: a `show table.cell` wrapper
  // does not reach the grid layouter.
  set table.cell(breakable: false)

  // -- Core Notes ------------------------------------------------------------
  // Chapters 1--6: rings and fields, modules and vector spaces, field extensions
  // and Galois theory, linear operators, and representation theory.
  {
    include "/notes/parts/04-algebra-representation/core/ch01-algebraic-structures.typ"

    include "/notes/parts/04-algebra-representation/core/ch02-rings-fields.typ"

    include "/notes/parts/04-algebra-representation/core/ch03-modules-vector-spaces.typ"

    include "/notes/parts/04-algebra-representation/core/ch04-field-extensions-galois.typ"

    include "/notes/parts/04-algebra-representation/core/ch05-linear-operators.typ"

    include "/notes/parts/04-algebra-representation/core/ch06-representation.typ"
  }

}

#let extended(part: none) = {
  // -- Extended Notes --------------------------------------------------------
  // Optional advanced material, numbered from 1 in its own sequence.
  // The heading counter is reset to zero for this division.
  if part == none { division([Extended Notes]) } else { part-banner(part) }

  include "/notes/parts/04-algebra-representation/extended/motivation.typ"
  include "/notes/parts/04-algebra-representation/extended/reading-map.typ"
  include "/notes/parts/04-algebra-representation/extended/notation.typ"

  {
    counter(heading).update(0)
    counter(heading.where(level:1)).update(0)

    include "/notes/parts/04-algebra-representation/extended/ch01-groups.typ"

    include "/notes/parts/04-algebra-representation/extended/ch02-modules.typ"

    include "/notes/parts/04-algebra-representation/extended/ch03-infinite-dimensional.typ"

    include "/notes/parts/04-algebra-representation/extended/ch04-universal-algebra.typ"

    include "/notes/parts/04-algebra-representation/extended/ch05-infinite-lie-voa-quantum-groups.typ"

    include "/notes/parts/04-algebra-representation/extended/ch06-noncompact-lie-superalgebras-conformal.typ"
  }

}

// Selected Solutions. The Core answers follow the Core chapters, and the
// Extended answers (to the last note's exercises) follow the Extended Notes;
// each is an unnumbered chapter placed directly after the material it answers.
#let solutions() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/04-algebra-representation/core/solution/ch01-algebraic-structures.typ"
  include "/notes/parts/04-algebra-representation/core/solution/ch02-rings-fields.typ"
  include "/notes/parts/04-algebra-representation/core/solution/ch03-modules-vector-spaces.typ"
  include "/notes/parts/04-algebra-representation/core/solution/ch04-field-extensions-galois.typ"
  include "/notes/parts/04-algebra-representation/core/solution/ch05-linear-operators.typ"
  include "/notes/parts/04-algebra-representation/core/solution/ch06-representation.typ"
}

#let solutions-extended() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/04-algebra-representation/extended/solution/ch04-universal-algebra.typ"
}

// The whole Part in its original order: registered by the standalone Part build,
// which keeps Core and Extended Notes together and closes each block with its own
// answers. The complete book composes the same blocks in its two passes.
#let references() = {
  show heading: set heading(numbering: none)
  include "/notes/parts/04-algebra-representation/references.typ"
}

#let body() = {
  core()
  solutions()
  extended()
  solutions-extended()
  references()
}

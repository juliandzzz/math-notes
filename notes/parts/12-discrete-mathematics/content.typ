// Discrete Mathematics content for Part XII and the standalone entry point.
// It retains the two original chapters and adds ten sequenced chapters; the
// unified and standalone documents reuse the same course and solution blocks.

#import "/notes/common/template.typ": division, part-banner, solutions-chapter

#let part-info = (number: "XII", title: "Discrete Mathematics")

#let frontmatter() = {
  include "/notes/parts/12-discrete-mathematics/frontmatter/motivation.typ"
  include "/notes/parts/12-discrete-mathematics/frontmatter/reading-map.typ"
  include "/notes/parts/12-discrete-mathematics/frontmatter/notation.typ"
}

#let chapters() = {
  // Chapter numbering is local to this module. Numbered environments remain
  // governed by the shared template, as they do in existing Core Notes modules.
  counter(heading).update(0)
  counter(heading.where(level:1)).update(0)

  show figure.where(kind: "theorem"): set block(breakable: false)
  show figure.where(kind: "definition"): set block(breakable: false)
  show figure.where(kind: "example"): set block(breakable: false)
  show figure.where(kind: "exercise"): set block(breakable: false)

  show heading: it => {
    set text(hyphenate: false)
    it
  }

  {
    include "/notes/parts/12-discrete-mathematics/core/ch01-combinatorics.typ"

    include "/notes/parts/12-discrete-mathematics/core/ch02-graph.typ"

    include "/notes/parts/12-discrete-mathematics/core/ch03-asymptotic-enumeration.typ"

    include "/notes/parts/12-discrete-mathematics/core/ch04-extremal.typ"

    include "/notes/parts/12-discrete-mathematics/core/ch05-probabilistic-combinatorics.typ"

    include "/notes/parts/12-discrete-mathematics/core/ch06-random-graphs.typ"

    include "/notes/parts/12-discrete-mathematics/core/ch07-coloring-planarity-connectivity.typ"

    include "/notes/parts/12-discrete-mathematics/core/ch08-spectral-graph-theory.typ"

    include "/notes/parts/12-discrete-mathematics/core/ch09-advanced-treewidth.typ"

    include "/notes/parts/12-discrete-mathematics/core/ch10-distributed-models.typ"

    include "/notes/parts/12-discrete-mathematics/core/ch11-symmetry-breaking.typ"

    include "/notes/parts/12-discrete-mathematics/core/ch12-locality-lower-bounds.typ"
  }
}

#let core() = chapters()

// The worked answers follow the chapters they answer, under an unnumbered
// heading. No numbering is attached to the sections either, so the exercise
// numbers stay their own.
#let solutions() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/12-discrete-mathematics/core/solution/ch01-combinatorics.typ"
  include "/notes/parts/12-discrete-mathematics/core/solution/ch02-graph.typ"
  include "/notes/parts/12-discrete-mathematics/core/solution/ch03-asymptotic-enumeration.typ"
  include "/notes/parts/12-discrete-mathematics/core/solution/ch04-extremal.typ"
  include "/notes/parts/12-discrete-mathematics/core/solution/ch05-probabilistic-combinatorics.typ"
  include "/notes/parts/12-discrete-mathematics/core/solution/ch06-random-graphs.typ"
  include "/notes/parts/12-discrete-mathematics/core/solution/ch07-coloring-planarity-connectivity.typ"
  include "/notes/parts/12-discrete-mathematics/core/solution/ch08-spectral-graph-theory.typ"
  include "/notes/parts/12-discrete-mathematics/core/solution/ch09-advanced-treewidth.typ"
  include "/notes/parts/12-discrete-mathematics/core/solution/ch10-distributed-models.typ"
  include "/notes/parts/12-discrete-mathematics/core/solution/ch11-symmetry-breaking.typ"
  include "/notes/parts/12-discrete-mathematics/core/solution/ch12-locality-lower-bounds.typ"
}

#let extended(part: none) = {
  if part == none { division([Extended Notes]) } else { part-banner(part) }
  include "/notes/parts/12-discrete-mathematics/extended/motivation.typ"
  include "/notes/parts/12-discrete-mathematics/extended/reading-map.typ"
  counter(heading).update(0)
  counter(heading.where(level: 1)).update(0)
  include "/notes/parts/12-discrete-mathematics/extended/ch01-species-and-matroids.typ"
  include "/notes/parts/12-discrete-mathematics/extended/ch02-additive-combinatorics.typ"
  include "/notes/parts/12-discrete-mathematics/extended/ch03-graph-limits-regularity.typ"
  include "/notes/parts/12-discrete-mathematics/extended/ch04-async-distributed-bft-topology.typ"
}

#let references() = {
  show heading: set heading(numbering: none)
  include "/notes/parts/12-discrete-mathematics/references.typ"
}

#let body() = {
  chapters()
  solutions()
  extended()
  references()
}

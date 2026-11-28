// Optimization and Optimal Control composition for Part XIV and its standalone
// course entry point.

#import "/notes/common/template.typ": division, part-banner, solutions-chapter

#let part-info = (number: "XIV", title: "Optimization and Optimal Control")

#let frontmatter() = {
  // This Part's overview is authored with `=`/`==` sections, unlike the other
  // Parts, whose reading maps call `part-opening`. Unnumbered and out of the
  // outline, so it reads as front matter: numbered, it would continue the
  // previous Part's sequence (it printed "Chapter 11" ahead of Chapter 1).
  show heading: set heading(numbering: none, outlined: false)
  include "/notes/parts/14-optimization-control/frontmatter/motivation.typ"
  include "/notes/parts/14-optimization-control/frontmatter/reading-map.typ"
  include "/notes/parts/14-optimization-control/frontmatter/notation.typ"
}

#let core() = {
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

  include "/notes/parts/14-optimization-control/core/ch01-convex-geometry.typ"
  include "/notes/parts/14-optimization-control/core/ch02-optimality.typ"
  include "/notes/parts/14-optimization-control/core/ch03-duality-kkt.typ"
  include "/notes/parts/14-optimization-control/core/ch04-algorithms.typ"
  include "/notes/parts/14-optimization-control/core/ch05-linear-programming.typ"
  include "/notes/parts/14-optimization-control/core/ch06-integer-networks.typ"
  include "/notes/parts/14-optimization-control/core/ch07-dynamic-programming.typ"
  include "/notes/parts/14-optimization-control/core/ch08-pontryagin-hjb.typ"
}

#let chapters() = core()

#let solutions() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/14-optimization-control/core/solution/ch01-convex-geometry.typ"
  include "/notes/parts/14-optimization-control/core/solution/ch02-optimality.typ"
  include "/notes/parts/14-optimization-control/core/solution/ch03-duality-kkt.typ"
  include "/notes/parts/14-optimization-control/core/solution/ch04-algorithms.typ"
  include "/notes/parts/14-optimization-control/core/solution/ch05-linear-programming.typ"
  include "/notes/parts/14-optimization-control/core/solution/ch06-integer-networks.typ"
  include "/notes/parts/14-optimization-control/core/solution/ch07-dynamic-programming.typ"
  include "/notes/parts/14-optimization-control/core/solution/ch08-pontryagin-hjb.typ"
}

#let extended(part: none) = {
  if part == none { division([Extended Notes]) } else { part-banner(part) }
  include "/notes/parts/14-optimization-control/extended/motivation.typ"
  include "/notes/parts/14-optimization-control/extended/reading-map.typ"
  counter(heading).update(0)
  counter(heading.where(level: 1)).update(0)
  include "/notes/parts/14-optimization-control/extended/ch01-categorical-geometric-optimization.typ"
  include "/notes/parts/14-optimization-control/extended/ch02-optimal-transport-wasserstein.typ"
  include "/notes/parts/14-optimization-control/extended/ch03-conic-sdp-minimax.typ"
}

// The Part's reference list, unnumbered. Its own level-1 title opens it, in the
// standalone Part and in the complete book alike, where it closes the Part's
// Extended block.
#let references() = {
  show heading: set heading(numbering: none)
  include "/notes/parts/14-optimization-control/references.typ"
}

#let body() = {
  core()
  solutions()
  extended()
  references()
}

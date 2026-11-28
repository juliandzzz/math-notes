// Ordered content for Part XI and the standalone probability-statistics module.
// The unified and standalone documents reuse these Core and solution blocks.

#import "/notes/common/template.typ": division, part-banner, solutions-chapter

#let part-info = (number: "XI", title: "Probability and Statistics")

#let frontmatter() = {
  include "/notes/parts/11-probability-statistics/frontmatter/motivation.typ"
  include "/notes/parts/11-probability-statistics/frontmatter/reading-map.typ"
  include "/notes/parts/11-probability-statistics/frontmatter/notation.typ"
}

#let course-units() = {
  counter(heading).update(0)
  counter(heading.where(level:1)).update(0)

  // Keep numbered mathematical statements intact across page breaks.
  show figure.where(kind: "theorem"): set block(breakable: false)
  show figure.where(kind: "definition"): set block(breakable: false)
  show figure.where(kind: "example"): set block(breakable: false)
  show figure.where(kind: "exercise"): set block(breakable: false)

  // Avoid hyphenated unit and section titles.
  show heading: it => {
    set text(hyphenate: false)
    it
  }

  {
    include "/notes/parts/11-probability-statistics/core/ch01-probability.typ"

    include "/notes/parts/11-probability-statistics/core/ch02-stochastic-processes.typ"

    include "/notes/parts/11-probability-statistics/core/ch03-mathematical-statistics.typ"
  }
}

#let core() = course-units()

#let extended(part: none) = {
  if part == none { division([Extended Notes]) } else { part-banner(part) }
  include "/notes/parts/11-probability-statistics/extended/motivation.typ"
  include "/notes/parts/11-probability-statistics/extended/reading-map.typ"
  include "/notes/parts/11-probability-statistics/extended/notation.typ"
  counter(heading).update(0)
  counter(heading.where(level:1)).update(0)
  include "/notes/parts/11-probability-statistics/extended/ch01-ergodic-large-deviations-fields.typ"
  include "/notes/parts/11-probability-statistics/extended/ch02-categorical-probability.typ"
  include "/notes/parts/11-probability-statistics/extended/ch03-information-theory-geometry.typ"
  include "/notes/parts/11-probability-statistics/extended/ch04-high-dim-prob-random-matrices.typ"
  include "/notes/parts/11-probability-statistics/extended/ch05-euclidean-qft-rg-supergeometry.typ"
  include "/notes/parts/11-probability-statistics/extended/ch06-free-prob-weingarten-tensors.typ"
  include "/notes/parts/11-probability-statistics/extended/ch07-sle-singular-spde.typ"
  include "/notes/parts/11-probability-statistics/extended/ch08-stochastic-calculus-malliavin.typ"
  include "/notes/parts/11-probability-statistics/extended/ch09-rigorous-stat-mech-cft.typ"
}

#let solutions-extended() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/11-probability-statistics/extended/solution/ch01-ergodic-large-deviations-fields.typ"
}

#let solutions() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/11-probability-statistics/core/solution/ch01-probability.typ"
  include "/notes/parts/11-probability-statistics/core/solution/ch02-stochastic-processes.typ"
  include "/notes/parts/11-probability-statistics/core/solution/ch03-mathematical-statistics.typ"
}

#let references() = {
  show heading: set heading(numbering: none)
  include "/notes/parts/11-probability-statistics/references.typ"
}

#let body() = {
  core()
  solutions()
  extended()
  solutions-extended()
  references()
}

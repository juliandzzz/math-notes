// Real Analysis and Measure Theory: authoritative Part VI content.
// The standalone and unified documents compose the same Core, Extended, and
// solution blocks through this module.

#import "/notes/common/template.typ": division, part-banner, solutions-chapter

#let part-info = (number: "VI", title: "Real Analysis, Measure Theory, and Functional Analysis")

#let frontmatter() = {
  include "/notes/parts/06-real-analysis/frontmatter/motivation.typ"
  include "/notes/parts/06-real-analysis/frontmatter/reading-map.typ"
  include "/notes/parts/06-real-analysis/frontmatter/notation.typ"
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

  include "/notes/parts/06-real-analysis/core/ch01-real-foundations.typ"
  include "/notes/parts/06-real-analysis/core/ch02-limits-continuity.typ"
  include "/notes/parts/06-real-analysis/core/ch03-differentiation.typ"
  include "/notes/parts/06-real-analysis/core/ch04-riemann-integration.typ"
  include "/notes/parts/06-real-analysis/core/ch05-measure-spaces.typ"
  include "/notes/parts/06-real-analysis/core/ch06-measure-constructions.typ"
  include "/notes/parts/06-real-analysis/core/ch07-lebesgue-integration.typ"
  include "/notes/parts/06-real-analysis/core/ch08-functional-analysis.typ"
  include "/notes/parts/06-real-analysis/core/ch09-lp-radon-nikodym.typ"
}

#let extended(part: none) = {
  if part == none { division([Extended Notes]) } else { part-banner(part) }
  include "/notes/parts/06-real-analysis/extended/motivation.typ"
  include "/notes/parts/06-real-analysis/extended/reading-map.typ"
  counter(heading).update(0)
  counter(heading.where(level:1)).update(0)
  show figure.where(kind: "theorem"): set block(breakable: false)
  show figure.where(kind: "definition"): set block(breakable: false)
  show figure.where(kind: "example"): set block(breakable: false)
  show figure.where(kind: "exercise"): set block(breakable: false)

  include "/notes/parts/06-real-analysis/extended/ch01-convergence.typ"
  include "/notes/parts/06-real-analysis/extended/ch03-differentiation-measures.typ"
  include "/notes/parts/06-real-analysis/extended/ch04-operator-theory.typ"
  include "/notes/parts/06-real-analysis/extended/ch05-lp-spaces.typ"
  include "/notes/parts/06-real-analysis/extended/ch06-operator-methods.typ"
  include "/notes/parts/06-real-analysis/extended/ch07-separation-metrization.typ"
  include "/notes/parts/06-real-analysis/extended/ch08-gelfand-duality.typ"
  include "/notes/parts/06-real-analysis/extended/ch09-modular-theory-quantum-info.typ"
  include "/notes/parts/06-real-analysis/extended/ch10-noncommutative-geometry.typ"
  include "/notes/parts/06-real-analysis/extended/ch11-rigorous-qm-scattering.typ"
}

#let solutions() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/06-real-analysis/core/solution/ch01-real-foundations.typ"
  include "/notes/parts/06-real-analysis/core/solution/ch02-limits-continuity.typ"
  include "/notes/parts/06-real-analysis/core/solution/ch03-differentiation.typ"
  include "/notes/parts/06-real-analysis/core/solution/ch04-riemann-integration.typ"
  include "/notes/parts/06-real-analysis/core/solution/ch05-measure-spaces.typ"
  include "/notes/parts/06-real-analysis/core/solution/ch06-measure-constructions.typ"
  include "/notes/parts/06-real-analysis/core/solution/ch07-lebesgue-integration.typ"
  include "/notes/parts/06-real-analysis/core/solution/ch08-functional-analysis.typ"
  include "/notes/parts/06-real-analysis/core/solution/ch09-lp-radon-nikodym.typ"
}

#let solutions-extended() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/06-real-analysis/extended/solution/ch01-convergence.typ"
  include "/notes/parts/06-real-analysis/extended/solution/ch03-differentiation-measures.typ"
}

#let references() = {
  show heading: set heading(numbering: none)
  include "/notes/parts/06-real-analysis/references.typ"
}

#let body() = {
  core()
  solutions()
  extended()
  solutions-extended()
  references()
}

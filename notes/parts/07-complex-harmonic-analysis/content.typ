// Shared Complex and Harmonic Analysis content for Part VII and its standalone
// `main.typ` entry point. Core, Extended, and solution blocks are composed here.

#import "/notes/common/template.typ": division, part-banner, solutions-chapter

#let part-info = (number: "VII", title: "Complex and Harmonic Analysis")

#let frontmatter() = {
  include "/notes/parts/07-complex-harmonic-analysis/frontmatter/motivation.typ"
  include "/notes/parts/07-complex-harmonic-analysis/frontmatter/reading-map.typ"
  include "/notes/parts/07-complex-harmonic-analysis/frontmatter/notation.typ"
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

  {
    include "/notes/parts/07-complex-harmonic-analysis/core/ch01-holomorphic-functions.typ"
    include "/notes/parts/07-complex-harmonic-analysis/core/ch02-cauchy-and-residues.typ"
    include "/notes/parts/07-complex-harmonic-analysis/core/ch03-conformal-and-harmonic.typ"
    include "/notes/parts/07-complex-harmonic-analysis/core/ch04-fourier-series.typ"
    include "/notes/parts/07-complex-harmonic-analysis/core/ch05-fourier-transform.typ"
    include "/notes/parts/07-complex-harmonic-analysis/core/ch06-distributions-and-sobolev.typ"
  }
}

#let extended(part: none) = {
  if part == none { division([Extended Notes]) } else { part-banner(part) }
  include "/notes/parts/07-complex-harmonic-analysis/extended/motivation.typ"
  include "/notes/parts/07-complex-harmonic-analysis/extended/reading-map.typ"
  counter(heading).update(0)
  counter(heading.where(level:1)).update(0)

  include "/notes/parts/07-complex-harmonic-analysis/extended/ch01-spectral-pde.typ"
  include "/notes/parts/07-complex-harmonic-analysis/extended/ch02-singular-integrals.typ"
  include "/notes/parts/07-complex-harmonic-analysis/extended/ch03-microlocal-calculus.typ"
  include "/notes/parts/07-complex-harmonic-analysis/extended/ch04-abstract-harmonic-analysis.typ"
  include "/notes/parts/07-complex-harmonic-analysis/extended/ch05-riemann-surfaces-uniformization.typ"
  include "/notes/parts/07-complex-harmonic-analysis/extended/ch06-scv-kahler-geometry.typ"
}

#let solutions() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/07-complex-harmonic-analysis/core/solution/ch01-holomorphic-functions.typ"
  include "/notes/parts/07-complex-harmonic-analysis/core/solution/ch02-cauchy-and-residues.typ"
  include "/notes/parts/07-complex-harmonic-analysis/core/solution/ch03-conformal-and-harmonic.typ"
  include "/notes/parts/07-complex-harmonic-analysis/core/solution/ch04-fourier-series.typ"
  include "/notes/parts/07-complex-harmonic-analysis/core/solution/ch05-fourier-transform.typ"
  include "/notes/parts/07-complex-harmonic-analysis/core/solution/ch06-distributions-and-sobolev.typ"
}

#let solutions-extended() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/07-complex-harmonic-analysis/extended/solution/ch01-spectral-pde.typ"
  include "/notes/parts/07-complex-harmonic-analysis/extended/solution/ch02-singular-integrals.typ"
  include "/notes/parts/07-complex-harmonic-analysis/extended/solution/ch03-microlocal-calculus.typ"
}

#let references() = {
  show heading: set heading(numbering: none)
  include "/notes/parts/07-complex-harmonic-analysis/references.typ"
}

#let body() = {
  core()
  solutions()
  extended()
  solutions-extended()
  references()
}

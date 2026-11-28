// Numerical Analysis: the single source for Part XIII and the standalone course.
#import "/notes/common/template.typ": division, part-banner, solutions-chapter

#let part-info = (number: "XIII", title: "Numerical Analysis and Scientific Computing")
#let course-info = (title: "Numerical Analysis")

#let frontmatter() = {
  // The overview's `==` sections are front matter: numbered, they would continue
  // the previous Part's chapter sequence ("12.6 A route through the course").
  show heading: set heading(numbering: none, outlined: false)
  include "/notes/parts/13-numerical-analysis/frontmatter/motivation.typ"
  include "/notes/parts/13-numerical-analysis/frontmatter/reading-map.typ"
  include "/notes/parts/13-numerical-analysis/frontmatter/notation.typ"
}

#let core() = {
  counter(heading).update(0)
  counter(heading.where(level:1)).update(0)
  show heading: it => {
    set text(hyphenate: false)
    it
  }
  show figure.where(kind: "theorem"): set block(breakable: false)
  show figure.where(kind: "definition"): set block(breakable: false)
  show figure.where(kind: "example"): set block(breakable: false)
  show figure.where(kind: "exercise"): set block(breakable: false)

  include "/notes/parts/13-numerical-analysis/core/ch01-floating-point.typ"
  include "/notes/parts/13-numerical-analysis/core/ch02-conditioning-stability.typ"
  include "/notes/parts/13-numerical-analysis/core/ch03-roots.typ"
  include "/notes/parts/13-numerical-analysis/core/ch04-approximation.typ"
  include "/notes/parts/13-numerical-analysis/core/ch05-quadrature.typ"
  include "/notes/parts/13-numerical-analysis/core/ch06-linear-algebra.typ"
  include "/notes/parts/13-numerical-analysis/core/ch07-spectral-krylov.typ"
  include "/notes/parts/13-numerical-analysis/core/ch08-odes.typ"
  include "/notes/parts/13-numerical-analysis/core/ch09-pdes.typ"
}

#let extended(part: none) = {
  if part == none { division([Extended Notes]) } else { part-banner(part) }
  include "/notes/parts/13-numerical-analysis/extended/motivation.typ"
  include "/notes/parts/13-numerical-analysis/extended/reading-map.typ"
  include "/notes/parts/13-numerical-analysis/extended/notation.typ"
  counter(heading).update(0)
  counter(heading.where(level: 1)).update(0)
  include "/notes/parts/13-numerical-analysis/extended/ch01-computational-physics.typ"
  include "/notes/parts/13-numerical-analysis/extended/ch02-finite-element-exterior-calculus.typ"
  include "/notes/parts/13-numerical-analysis/extended/ch03-randomized-nla-inverse-problems.typ"
}

// The Part's reference list, unnumbered. Its own level-1 title opens it, in the
// standalone Part and in the complete book alike, where it closes the Part's
// Extended block.
#let references() = {
  show heading: set heading(numbering: none)
  include "/notes/parts/13-numerical-analysis/references.typ"
}

#let solutions() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/13-numerical-analysis/core/solution/ch01-floating-point.typ"
  include "/notes/parts/13-numerical-analysis/core/solution/ch02-conditioning-stability.typ"
  include "/notes/parts/13-numerical-analysis/core/solution/ch03-roots.typ"
  include "/notes/parts/13-numerical-analysis/core/solution/ch04-approximation.typ"
  include "/notes/parts/13-numerical-analysis/core/solution/ch05-quadrature.typ"
  include "/notes/parts/13-numerical-analysis/core/solution/ch06-linear-algebra.typ"
  include "/notes/parts/13-numerical-analysis/core/solution/ch07-spectral-krylov.typ"
  include "/notes/parts/13-numerical-analysis/core/solution/ch08-odes.typ"
  include "/notes/parts/13-numerical-analysis/core/solution/ch09-pdes.typ"
}

#let solutions-extended() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/13-numerical-analysis/extended/solution/ch01-computational-physics.typ"
}

#let body() = {
  frontmatter()
  core()
  solutions()
  extended()
  solutions-extended()
  references()
}

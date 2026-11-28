// Part VIII --- Differential Equations and Dynamics: authoritative content.
//
// This Part is the single differential-equations sequence: the ODE toolkit,
// flows and variational methods in Core Chapters 1--3, then the classical PDE
// chapter as Core Chapter 4. The Extended Notes develop operator, energy and
// nonlinear PDE methods.
//
//   parts/08-differential-equations/main.typ   the standalone Part VIII PDF
//   notes/main.typ                             the complete book

#import "/notes/common/template.typ": division, part-banner, solutions-chapter

#let part-info = (number: "VIII", title: "Differential Equations and Dynamics")

#let frontmatter() = {
  include "/notes/parts/08-differential-equations/frontmatter/motivation.typ"
  include "/notes/parts/08-differential-equations/frontmatter/reading-map.typ"
  include "/notes/parts/08-differential-equations/frontmatter/notation.typ"
}

#let core() = {
  counter(heading).update(0)
  counter(heading.where(level:1)).update(0)
  show figure.where(kind: "theorem"): set block(breakable: false)
  show figure.where(kind: "definition"): set block(breakable: false)
  show figure.where(kind: "example"): set block(breakable: false)
  show figure.where(kind: "exercise"): set block(breakable: false)

  include "/notes/parts/08-differential-equations/core/ch01-ode.typ"
  include "/notes/parts/08-differential-equations/core/ch02-dynamics.typ"
  include "/notes/parts/08-differential-equations/core/ch03-variational.typ"
  include "/notes/parts/08-differential-equations/core/ch04-pde.typ"
}

#let solutions() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/08-differential-equations/core/solution/ch01-ode.typ"
  include "/notes/parts/08-differential-equations/core/solution/ch02-dynamics.typ"
  include "/notes/parts/08-differential-equations/core/solution/ch03-variational.typ"
  include "/notes/parts/08-differential-equations/core/solution/ch04-pde.typ"
}

#let extended(part: none) = {
  if part == none { division([Extended Notes]) } else { part-banner(part) }
  include "/notes/parts/08-differential-equations/extended/motivation.typ"
  include "/notes/parts/08-differential-equations/extended/reading-map.typ"
  counter(heading).update(0)
  counter(heading.where(level: 1)).update(0)
  show figure.where(kind: "theorem"): set block(breakable: false)
  show figure.where(kind: "definition"): set block(breakable: false)
  show figure.where(kind: "example"): set block(breakable: false)
  show figure.where(kind: "exercise"): set block(breakable: false)

  include "/notes/parts/08-differential-equations/extended/ch01-fundamental-solutions-green-functions.typ"
  include "/notes/parts/08-differential-equations/extended/ch02-resolvents-semigroups-propagators.typ"
  include "/notes/parts/08-differential-equations/extended/ch03-energy-weak-formulations.typ"
  include "/notes/parts/08-differential-equations/extended/ch04-nonlinear-dispersive-hyperbolic.typ"
  include "/notes/parts/08-differential-equations/extended/ch05-hyperbolic-dynamics-kam.typ"
  include "/notes/parts/08-differential-equations/extended/ch06-modern-calculus-of-variations.typ"
  include "/notes/parts/08-differential-equations/extended/ch07-integrable-systems-solitons.typ"
  include "/notes/parts/08-differential-equations/extended/ch08-lorentzian-qft-aqft-anomalies.typ"
  include "/notes/parts/08-differential-equations/extended/ch09-mathematical-fluid-dynamics.typ"
}

#let solutions-extended() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/08-differential-equations/extended/solution/ch01-fundamental-solutions-green-functions.typ"
  include "/notes/parts/08-differential-equations/extended/solution/ch02-resolvents-semigroups-propagators.typ"
  include "/notes/parts/08-differential-equations/extended/solution/ch03-energy-weak-formulations.typ"
  include "/notes/parts/08-differential-equations/extended/solution/ch04-nonlinear-dispersive-hyperbolic.typ"
}

// The Part's reference list, unnumbered. Its own level-1 title opens it, in the
// standalone Part and in the complete book alike, where it closes the Part's
// Extended block.
#let references() = {
  show heading: set heading(numbering: none)
  include "/notes/parts/08-differential-equations/references.typ"
}

#let body() = {
  core()
  solutions()
  extended()
  solutions-extended()
  references()
}

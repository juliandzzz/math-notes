// Asymptotic Methods and Perturbation Theory: shared Part XV composition.
#import "/notes/common/template.typ": division, part-banner, solutions-chapter

#let part-info = (number: "XV", title: "Asymptotic Methods and Perturbation Theory")

#let frontmatter() = {
  show heading: set heading(numbering: none, outlined: false)
  include "/notes/parts/15-asymptotic-methods/frontmatter/motivation.typ"
  include "/notes/parts/15-asymptotic-methods/frontmatter/reading-map.typ"
  include "/notes/parts/15-asymptotic-methods/frontmatter/notation.typ"
}

#let core() = {
  counter(heading).update(0)
  counter(heading.where(level: 1)).update(0)

  show figure.where(kind: "theorem"): set block(breakable: false)
  show figure.where(kind: "definition"): set block(breakable: false)
  show figure.where(kind: "example"): set block(breakable: false)
  show figure.where(kind: "exercise"): set block(breakable: false)
  show heading: it => {
    set text(hyphenate: false)
    it
  }

  include "/notes/parts/15-asymptotic-methods/core/ch01-scales-and-uniformity.typ"
  include "/notes/parts/15-asymptotic-methods/core/ch02-asymptotic-integrals.typ"
  include "/notes/parts/15-asymptotic-methods/core/ch03-regular-singular-perturbations.typ"
  include "/notes/parts/15-asymptotic-methods/core/ch04-boundary-layers-matching.typ"
  include "/notes/parts/15-asymptotic-methods/core/ch05-multiple-scales-averaging.typ"
  include "/notes/parts/15-asymptotic-methods/core/ch06-wkb-turning-points.typ"
}

#let solutions() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/15-asymptotic-methods/core/solution/ch01-scales-and-uniformity.typ"
  include "/notes/parts/15-asymptotic-methods/core/solution/ch02-asymptotic-integrals.typ"
  include "/notes/parts/15-asymptotic-methods/core/solution/ch03-regular-singular-perturbations.typ"
  include "/notes/parts/15-asymptotic-methods/core/solution/ch04-boundary-layers-matching.typ"
  include "/notes/parts/15-asymptotic-methods/core/solution/ch05-multiple-scales-averaging.typ"
  include "/notes/parts/15-asymptotic-methods/core/solution/ch06-wkb-turning-points.typ"
}

#let extended(part: none) = {
  if part == none { division([Extended Notes]) } else { part-banner(part) }
  include "/notes/parts/15-asymptotic-methods/extended/motivation.typ"
  include "/notes/parts/15-asymptotic-methods/extended/reading-map.typ"
  counter(heading).update(0)
  counter(heading.where(level: 1)).update(0)
  include "/notes/parts/15-asymptotic-methods/extended/ch01-borel-resurgence.typ"
  include "/notes/parts/15-asymptotic-methods/extended/ch02-geometric-singular-perturbation-homogenization.typ"
}

// The Part's reference list, unnumbered. Its own level-1 title opens it, in the
// standalone Part and in the complete book alike, where it closes the Part's
// Extended block.
#let references() = {
  show heading: set heading(numbering: none)
  include "/notes/parts/15-asymptotic-methods/references.typ"
}

#let body() = {
  core()
  solutions()
  extended()
  references()
}

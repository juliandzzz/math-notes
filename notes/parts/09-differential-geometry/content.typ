// Differential Geometry composition for Part IX and its standalone entry point;
// chapter and theorem numbering remains local to this course.
#import "/notes/common/template.typ": division, part-banner, solutions-chapter

#let part-info = (number: "IX", title: "Geometry and Lie Theory")

#let frontmatter() = {
  include "/notes/parts/09-differential-geometry/frontmatter/motivation.typ"
  include "/notes/parts/09-differential-geometry/frontmatter/reading-map.typ"
  include "/notes/parts/09-differential-geometry/frontmatter/notation.typ"
}

#let core() = {
  counter(heading).update(0)
  counter(heading.where(level:1)).update(0)
  show figure.where(kind: "theorem"): set block(breakable: false)
  show figure.where(kind: "definition"): set block(breakable: false)
  show figure.where(kind: "example"): set block(breakable: false)
  show figure.where(kind: "exercise"): set block(breakable: false)
  show heading: it => { set text(hyphenate: false); it }
  include "/notes/parts/09-differential-geometry/core/ch01-smooth-structures.typ"
  include "/notes/parts/09-differential-geometry/core/ch08-lie-groups.typ"
  include "/notes/parts/09-differential-geometry/core/ch02-forms-integration.typ"
  include "/notes/parts/09-differential-geometry/core/ch03-bundles-connections.typ"
  include "/notes/parts/09-differential-geometry/core/ch04-riemannian-geometry.typ"
  include "/notes/parts/09-differential-geometry/core/ch05-curvature.typ"
  include "/notes/parts/09-differential-geometry/core/ch06-flows-symmetries.typ"
  include "/notes/parts/09-differential-geometry/core/ch07-de-rham.typ"
  include "/notes/parts/09-differential-geometry/core/ch09-connections-synthesis.typ"
}

#let extended(part: none) = {
  if part == none { division([Extended Notes]) } else { part-banner(part) }
  include "/notes/parts/09-differential-geometry/extended/motivation.typ"
  include "/notes/parts/09-differential-geometry/extended/reading-map.typ"
  include "/notes/parts/09-differential-geometry/extended/notation.typ"
  counter(heading).update(0)
  counter(heading.where(level:1)).update(0)
  include "/notes/parts/09-differential-geometry/extended/ch06-lie-representations.typ"
  include "/notes/parts/09-differential-geometry/extended/ch01-geodesic-completeness.typ"
  include "/notes/parts/09-differential-geometry/extended/ch02-curvature-theorems.typ"
  include "/notes/parts/09-differential-geometry/extended/ch03-further-structures.typ"
  include "/notes/parts/09-differential-geometry/extended/ch04-relativistic-spin-geometry.typ"
  include "/notes/parts/09-differential-geometry/extended/ch05-geometric-mechanics-gauge.typ"
  include "/notes/parts/09-differential-geometry/extended/ch07-index-theory-hodge-yang-mills.typ"
  include "/notes/parts/09-differential-geometry/extended/ch08-bv-l-infinity-quantization.typ"
  include "/notes/parts/09-differential-geometry/extended/ch09-morse-floer-moduli-geometric-flows.typ"
  include "/notes/parts/09-differential-geometry/extended/ch10-mathematical-gr-holography.typ"
}

#let solutions() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/09-differential-geometry/core/solution/ch01-smooth-structures.typ"
  include "/notes/parts/09-differential-geometry/core/solution/ch02-forms-integration.typ"
  include "/notes/parts/09-differential-geometry/core/solution/ch03-bundles-connections.typ"
  include "/notes/parts/09-differential-geometry/core/solution/ch04-riemannian-geometry.typ"
  include "/notes/parts/09-differential-geometry/core/solution/ch05-curvature.typ"
  include "/notes/parts/09-differential-geometry/core/solution/ch06-flows-symmetries.typ"
  include "/notes/parts/09-differential-geometry/core/solution/ch07-de-rham.typ"
  include "/notes/parts/09-differential-geometry/core/solution/ch09-connections-synthesis.typ"
}

#let solutions-extended() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/09-differential-geometry/extended/solution/ch01-geodesic-completeness.typ"
  include "/notes/parts/09-differential-geometry/extended/solution/ch02-curvature-theorems.typ"
  include "/notes/parts/09-differential-geometry/extended/solution/ch03-further-structures.typ"
  include "/notes/parts/09-differential-geometry/extended/solution/ch04-relativistic-spin-geometry.typ"
  include "/notes/parts/09-differential-geometry/extended/solution/ch05-geometric-mechanics-gauge.typ"
}

#let references() = {
  show heading: set heading(numbering: none)
  include "/notes/parts/09-differential-geometry/references.typ"
}

#let body() = {
  core()
  solutions()
  extended()
  solutions-extended()
  references()
}

// Authoritative composition for Part X and the standalone Algebraic Geometry course.
#import "/notes/common/template.typ": division, part-banner, solutions-chapter

#let part-info = (number: "X", title: "Number Theory and Arithmetic Geometry")

#let frontmatter() = {
  include "/notes/parts/10-algebraic-geometry/frontmatter/motivation.typ"
  include "/notes/parts/10-algebraic-geometry/frontmatter/reading-map.typ"
  include "/notes/parts/10-algebraic-geometry/frontmatter/notation.typ"
  include "/notes/parts/10-algebraic-geometry/frontmatter/ant-reading-map.typ"
  include "/notes/parts/10-algebraic-geometry/frontmatter/ant-notation.typ"
}

#let core() = {
  counter(heading).update(0)
  counter(heading.where(level:1)).update(0)
  set table.cell(breakable: false)
  {
    include "/notes/parts/10-algebraic-geometry/core/ch01-ideals-spectrum.typ"
    include "/notes/parts/10-algebraic-geometry/core/ch02-localization.typ"
    include "/notes/parts/10-algebraic-geometry/core/ch03-noetherian-nakayama.typ"
    include "/notes/parts/10-algebraic-geometry/core/ch04-tensor-exactness.typ"
    include "/notes/parts/10-algebraic-geometry/core/ch05-integral-dimension-primary.typ"
    include "/notes/parts/10-algebraic-geometry/core/ch06-affine-varieties.typ"
    include "/notes/parts/10-algebraic-geometry/core/ch07-sheaves-schemes.typ"
    include "/notes/parts/10-algebraic-geometry/core/ch08-projective.typ"
    include "/notes/parts/10-algebraic-geometry/core/ant-ch01-number-fields.typ"
    include "/notes/parts/10-algebraic-geometry/core/ant-ch02-trace-discriminant.typ"
    include "/notes/parts/10-algebraic-geometry/core/ant-ch03-dedekind-ideals.typ"
    include "/notes/parts/10-algebraic-geometry/core/ant-ch06-valuations-local-fields.typ"
    include "/notes/parts/10-algebraic-geometry/core/ant-ch04-prime-splitting.typ"
    include "/notes/parts/10-algebraic-geometry/core/ant-ch05-class-groups-units.typ"
  }
}

#let extended(part: none) = {
  if part == none { division([Extended Notes]) } else { part-banner(part) }
  include "/notes/parts/10-algebraic-geometry/extended/motivation.typ"
  include "/notes/parts/10-algebraic-geometry/extended/reading-map.typ"
  counter(heading).update(0)
  counter(heading.where(level:1)).update(0)
  {
    include "/notes/parts/10-algebraic-geometry/extended/ch01-scheme-constructions.typ"
    include "/notes/parts/10-algebraic-geometry/extended/ch02-grothendieck-galois.typ"
    include "/notes/parts/10-algebraic-geometry/extended/ch03-analytic-number-theory-l-functions.typ"
    include "/notes/parts/10-algebraic-geometry/extended/ch04-elliptic-curves-arithmetic.typ"

    include "/notes/parts/10-algebraic-geometry/extended/ch05-twistors-positive-geometry-amplitudes.typ"

    include "/notes/parts/10-algebraic-geometry/extended/ch06-sheaf-cohomology-riemann-roch-etale.typ"

    include "/notes/parts/10-algebraic-geometry/extended/ch07-class-field-theory-langlands.typ"
  }
}

#let solutions() = {
  solutions-chapter()
  show heading.where(level: 2): set heading(numbering: none)
  include "/notes/parts/10-algebraic-geometry/core/solution/ch01-ideals-spectrum.typ"
  include "/notes/parts/10-algebraic-geometry/core/solution/ch02-localization.typ"
  include "/notes/parts/10-algebraic-geometry/core/solution/ch03-noetherian-nakayama.typ"
  include "/notes/parts/10-algebraic-geometry/core/solution/ch04-tensor-exactness.typ"
  include "/notes/parts/10-algebraic-geometry/core/solution/ch05-integral-dimension-primary.typ"
  include "/notes/parts/10-algebraic-geometry/core/solution/ch06-affine-varieties.typ"
  include "/notes/parts/10-algebraic-geometry/core/solution/ch07-sheaves-schemes.typ"
  include "/notes/parts/10-algebraic-geometry/core/solution/ch08-projective.typ"
  include "/notes/parts/10-algebraic-geometry/core/solution/ant-ch01-number-fields.typ"
  include "/notes/parts/10-algebraic-geometry/core/solution/ant-ch02-trace-discriminant.typ"
  include "/notes/parts/10-algebraic-geometry/core/solution/ant-ch03-dedekind-ideals.typ"
  include "/notes/parts/10-algebraic-geometry/core/solution/ant-ch06-valuations-local-fields.typ"
  include "/notes/parts/10-algebraic-geometry/core/solution/ant-ch04-prime-splitting.typ"
  include "/notes/parts/10-algebraic-geometry/core/solution/ant-ch05-class-groups-units.typ"
}

#let references() = {
  show heading: set heading(numbering: none)
  include "/notes/parts/10-algebraic-geometry/references.typ"
}

#let body() = {
  core()
  solutions()
  extended()
  references()
}

#import "/notes/common/template.typ": part-opening
#import "/notes/parts/02-category-theory/lib.typ": reading-guide

#part-opening([Reading Map]) <p2-sec-reading-map>

Each Core chapter corresponds to the listed sections of Riehl's *Category Theory in Context*, numbered exactly as in Riehl's table of contents. Unlike Part I, this part does not use MLC / LAMR / TPIL labels, and the single reference column cites only Riehl. Part II assumes Part I's constructions of sets, relations, functions, preorders, monoids, groups, and structure-preserving maps (Chapters 2--7) without rebuilding them.

#reading-guide((
  ([Categories and morphisms],
    [#("\u{00A7}")1.1 Abstract and concrete categories; #("\u{00A7}")1.2 Duality],
    [@co2-unit-categories]),
  ([Functors and natural transformations],
    [#("\u{00A7}")1.3 Functoriality; #("\u{00A7}")1.4 Naturality; #("\u{00A7}")1.5 Equivalence of categories],
    [@co2-unit-functors]),
  ([Universal properties and Yoneda],
    [#("\u{00A7}")2.1 Representable functors; #("\u{00A7}")2.2 The Yoneda lemma; #("\u{00A7}")2.3 Universal properties and universal elements],
    [@co2-unit-yoneda]),
  ([Limits and colimits],
    [#("\u{00A7}")3.1 Limits and colimits as universal cones; #("\u{00A7}")3.2 Limits in the category of sets],
    [@co2-unit-limits]),
  ([Adjunctions],
    [#("\u{00A7}")4.1 Adjoint functors; #("\u{00A7}")4.2 The unit and counit as universal arrows],
    [@co2-unit-adjunctions]),
  ([Category theory in Lean],
    [No counterpart in Riehl; see the mathlib sources named in the chapter],
    [@co2-unit-lean]),
))

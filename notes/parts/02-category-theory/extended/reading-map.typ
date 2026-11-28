#import "/notes/common/template.typ": part-opening
#import "/notes/parts/02-category-theory/lib.typ": reading-guide

#part-opening([Reading Map])

The first five Extended Notes follow Riehl's remaining general-theory sections through Kan extensions and are optional relative to the Core chapters. The sixth, @extF-order-theory, draws instead on Davey--Priestley and Burris--Sankappanavar to connect order-theoretic constructions to the thin categories of @co2-ex-poset and the adjunctions of @co2-unit-adjunctions. Beyond those six, @p2-note-monoidal-tqft develops tensor products and duality for topological field theory, while @p2-note-derived-infinity-hott takes a separate route through homological localization, model categories, and higher categorical or type-theoretic methods.

#reading-guide((
  ([1. Further categorical foundations],
    [#("\u{00A7}")1.6 The art of the diagram chase; #("\u{00A7}")1.7 The 2-category of categories; #("\u{00A7}")2.4 The category of elements],
    [@extA-further-foundations]),
  ([2. Advanced limits and colimits],
    [#("\u{00A7}")3.3 Functoriality of limits and colimits; #("\u{00A7}")3.4 Preservation, reflection, and creation; #("\u{00A7}")3.5 The representable nature of limits and colimits; #("\u{00A7}")3.6 Complete and cocomplete categories; #("\u{00A7}")3.7 Matters of size; #("\u{00A7}")3.8 Interactions between limits and colimits],
    [@extB-limits]),
  ([3. Advanced adjunctions],
    [#("\u{00A7}")4.3 The calculus of adjunctions; #("\u{00A7}")4.4 Contravariant and multivariable adjoint functors; #("\u{00A7}")4.5 Adjunctions, limits, and colimits; #("\u{00A7}")4.6 Locally cartesian closed categories; #("\u{00A7}")4.7 Existence of adjoint functors],
    [@extC-adjunctions]),
  ([4. Monads and their algebras],
    [Chapter 5: #("\u{00A7}")5.1 Monads from adjunctions; #("\u{00A7}")5.2 Adjunctions from monads; #("\u{00A7}")5.3 Monadic functors; #("\u{00A7}")5.4 Canonical presentations via free algebras; #("\u{00A7}")5.5 Recognizing categories of algebras; #("\u{00A7}")5.6 Limits and colimits in categories of algebras],
    [@extD-monads]),
  ([5. Kan extensions],
    [Chapter 6: #("\u{00A7}")6.1 Kan extensions; #("\u{00A7}")6.2 A formula for Kan extensions; #("\u{00A7}")6.3 Pointwise Kan extensions; #("\u{00A7}")6.4 Derived functors as Kan extensions; #("\u{00A7}")6.5 All concepts],
    [@extE-kan]),
  ([6. Order theory and thin categories],
    [Davey--Priestley, Chapters 1--2, 4, 7--8, 10; Burris--Sankappanavar, Chapter I #("\u{00A7}")#("\u{00A7}")1, 3, 4, 5, and Preliminaries on Zorn's lemma],
    [@extF-order-theory]),
  ([7. Monoidal and fusion categories, anyons, and TQFT],
    [Etingof et al.; Bakalov--Kirillov; Turaev; Fusion rules, braiding, anyons, and topological field theory],
    [@p2-note-monoidal-tqft]),
  ([8. Derived Categories, Model Categories, Infinity-Categories, and Homotopy Type Theory],
    [Verdier; Quillen; Lurie; the HoTT Book; Derived localization, model structures, quasicategories, and univalence],
    [@p2-note-derived-infinity-hott]),
))

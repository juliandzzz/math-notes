#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": part-opening, remark
#import "/notes/parts/06-real-analysis/lib.typ": reading-guide

#part-opening([Reading Map]) <ra-sec-reading-map>

Part VI builds real analysis, measure theory, and functional analysis from
completeness of the real line without assuming calculus. The Core chapters are
sequential: completeness, compactness, differentiation, and Riemann integration
in Chapters 1--4 provide the analytic prerequisites for measure spaces, Lebesgue
integration, Banach and Hilbert spaces, and $L^p$ and Radon--Nikodym theory in
Chapters 5--9. Because Sheldon Axler's text assumes undergraduate real analysis,
John A. Rock's open text serves as the reference for Chapters 1--4, while Axler
covers Chapters 5--7 and 9.

Proof status is explicit throughout: `Proof` gives a complete argument, `Proof sketch`
names the omitted step and a source, and `Reference` marks a result used
without proof.

#heading(level: 2, numbering: none, outlined: false)[Core reading route]

#reading-guide((
  ([Completeness, limits, sequences and series], [Rock, #("\u{00A7}")#("\u{00A7}")1.2--1.4, Ch. 2 and Ch. 8], [Axler assumes undergraduate real analysis], [@ra-u01]),
  ([Limits, continuity, compactness and metric spaces], [Rock, Ch. 3--4], [Part V, Chapter 1 for topology], [@ra-u02]),
  ([Differentiation and Taylor's theorem], [Rock, Ch. 5], [---], [@ra-u03]),
  ([Riemann integration and convergence], [Rock, Ch. 6; Axler, Ch. 1], [Rock, Ch. 7 for uniform convergence and Riemann integrals], [@ra-u04]),
  ([Sigma-algebras and measurable functions], [Axler, Ch. 2], [Tao, #("\u{00A7}")#("\u{00A7}")1.2--1.4 (linked only)], [@ra-u05]),
  ([Outer measure, completion and product measures], [Axler, Ch. 2 (outer measure and Carath#("\u{00E9}")odory), Ch. 3 (product measures)], [Tao, #("\u{00A7}")1.7 (linked only)], [@ra-extB-constructions]),
  ([Lebesgue integration and convergence theorems], [Axler, Ch. 3 and Ch. 5], [Tao, #("\u{00A7}")#("\u{00A7}")1.3, 1.5, 1.7 (linked only)], [@ra-u06]),
  ([Functional analysis], [18.102 #("\u{00A7}")1.4--1.5, #("\u{00A7}")2.1--2.3, #("\u{00A7}")5.1--5.2, #("\u{00A7}")6.1--6.3], [---], [#part-ref(<co4-unit-functional>, [Part VI's functional-analysis chapter])]),
  ([$L^p$, signed measures and Radon--Nikodym], [Axler, Ch. 7 and Ch. 9], [---], [@ra-u07]),
))

#remark("Scope and prerequisites")[
  The course assumes only elementary set theory, functions, countability, and
  induction, with no prior measure theory or point-set topology beyond basic
  definitions. Its metric-space chapter overlaps with Part V only where
  sequential completeness, compactness, and uniform continuity are needed for
  analysis; its functional-analysis chapter states the Banach and Hilbert space
  results in the order real analysis uses them, leaving the broader topological
  and categorical picture to Part V and the Extended Notes.
]

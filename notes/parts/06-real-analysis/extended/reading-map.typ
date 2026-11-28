#import "/notes/common/template.typ": part-opening
#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/parts/06-real-analysis/lib.typ": reading-guide

#part-opening([Reading Map])

The Extended Notes presuppose the Core measure, integration, metric-space,
functional-analysis, and $L^p$ foundations (especially Chapters 2 and 8) rather
than re-deriving them; outer measure, completion, and product measures already
appear in Core Chapter 6. The note on modular theory builds on the earlier note
on operator algebras, while the spectral-theory and operator-algebra notes lead
to @p6-note-noncommutative-geom and also support @p6-note-qm-scattering as a
separate route through unbounded operators, heat kernels, and scattering.

#reading-guide((
  ([Almost-everywhere, in-measure and uniform convergence], [Rock, Ch. 7; Axler, Ch. 3], [Tao, #("\u{00A7}")1.5 (linked only)], [@ra-extA-convergence]),
  ([Differentiation of measures and the Lebesgue differentiation theorem], [Axler, Ch. 4 and Ch. 9], [Tao, #("\u{00A7}")1.6 (linked only)], [@ra-extC-differentiation]),
  ([General operator and spectral theory], [18.102 #("\u{00A7}")6.1--#("\u{00A7}")6.4, extended beyond the compact self-adjoint case], [---], [@p5-note-operators]),
  ([$L^p$ duality and weak-topology supplements], [18.102 #("\u{00A7}")4.1--4.3], [Core Chapters 8--9], [#note-ref(<p5-note-lp>, [Part VI's Extended Note on Lp duality and weak topologies])]),
  ([$C^*$-algebras and Fock-space operators], [Murphy, $C^*$-algebras and operator theory; Reed--Simon, Vol. I, Ch. II], [---], [@p5-note-operator-methods]),
  ([Separation, compactness and metrization], [18.901 L7--L8 and L10--L11; supplementary sources in `SOURCES.md`], [---], [#note-ref(<ext3E>, [the Extended Note on separation and metrization in Part VI])]),
  ([Gelfand--Naimark duality and space--algebra dualities], [Murphy, Ch. 2 & 3; Rudin, *Functional Analysis*, Ch. 11], [Core Ch. 8; Part V & Part X], [#note-ref(<p6-note-gelfand>, [Part VI's Extended Note on Gelfand--Naimark duality])]),
  ([Modular theory and quantum information], [Takesaki, *Theory of Operator Algebras II*, Ch. VI], [Nielsen--Chuang, Chs. 8 and 11; prerequisite: @p5-note-operator-methods], [#note-ref(<p6-note-modular-qinfo>, [Part VI's Extended Note on modular theory and quantum information])]),
  ([$C^*$-algebra $K$-theory and noncommutative geometry], [Blackadar; Connes; Loday], [Spectral triples, cyclic cohomology, and index pairings], [@p6-note-noncommutative-geom]),
  ([Rigorous Quantum Mechanics, Schrodinger Operators, and Scattering Theory], [Reed--Simon; Kato; Yafaev], [Self-adjoint Schr#("\u{00F6}")dinger operators, Weyl relations, Feynman--Kac, and scattering], [@p6-note-qm-scattering]),
))

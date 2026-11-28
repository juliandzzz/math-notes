#import "/notes/common/template.typ": part-opening

#part-opening([Motivation])

Point-set topology, the fundamental group, singular homology, and basic homological algebra distinguish many spaces, yet stronger geometric and analytic problems quickly outgrow them. Spaces with identical homology can differ in cup-product ring structure or higher homotopy groups; computing invariants of fibrations and double complexes requires derived functors and spectral sequences; combining topology with functional analysis breaks abelianness unless topological spaces are replaced by condensed sheaves; and classifying vector bundles, cobordisms, and invertible topological phases requires generalized and differential cohomology theories.

These six Extended Notes develop that higher topological and homological machinery. Note 1 introduces higher homotopy groups, cohomology rings, and computational tools; Note 2 maps the topological hierarchy into Lean and mathlib; Note 3 builds derived functors, Ext, Tor, and spectral sequences; Note 4 reframes algebraic and topological constructions categorically; Note 5 presents Clausen--Scholze condensed mathematics as a functor-of-points unification; and Note 6 develops topological $K$-theory, cobordism, and differential cohomology.

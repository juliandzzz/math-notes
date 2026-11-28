#import "/notes/common/template.typ": part-opening
#part-opening([Notation]) <p5-sec-notation>

The table collects the symbols used across Part V. The conventions are all
restated here in one place, because most errors in these subjects come from a
misplaced hypothesis --- a completeness assumption, a characteristic, or a
finiteness condition --- rather than from a difficult idea.

#let ntable(rows) = block(width: 100%, above: 0.8em, below: 1.1em)[
  #set text(size: 9.5pt)
  // Ragged, not justified: the wide column holds short glosses, and justifying
  // them stretches the word spaces.
  #set par(justify: false)
  #table(
    columns: (1.25fr, 2.45fr),
    inset: 5pt,
    align: (left, left),
    table.header([*Symbol*], [*Meaning*]),
    ..rows.flatten(),
  )
]

#ntable((
  ([$I$, $S^1$, $D^n$], [the unit interval $[0,1]$, the unit circle, the closed unit disk in $RR^n$]),
  ([$X inter Y$, $X times Y$], [the subspace and product topologies]),
  ([$f_0 tilde.eq f_1$], [homotopic maps, through a homotopy $F : X times I -> Y$]),
  ([$X tilde.eq Y$], [homotopy equivalence; $X tilde.equiv Y$ is a homeomorphism]),
  ([$pi_1 (X, x_0)$], [the fundamental group of the based space $(X, x_0)$]),
  ([$pi_1 (f)$], [the induced homomorphism of a based map $f$]),
  ([$tilde X -> X$], [a covering space, with fiber the discrete set over a point]),
  ([$C_n (X)$, $partial_n$], [the singular chain group in degree $n$ and its boundary operator]),
  ([$Z_n$, $B_n$, $H_n$], [cycles, boundaries, and $H_n = Z_n \/ B_n$]),
  ([$H_n (f)$], [the induced map of a continuous map $f$]),
  ([$A -> B -> C$], [a sequence of morphisms, exact at $B$ when $op("im") = op("ker")$]),
  ([$0 -> A -> B -> C -> 0$], [a short exact sequence]),
  ([$op("Hom")_R (M, N)$], [the abelian group of $R$-linear maps]),
  ([$M times.o N$, $op("Tor")_n^R (M,N)$], [the tensor product over $R$, and its left derived functors]),
  ([$op("Ext")^n_R (M,N)$], [the right derived functors of $op("Hom")_R (M, -)$]),
  ([$C_c (X)$, $C_0 (X)$], [continuous functions with compact support, and vanishing at infinity]),
))

*Coefficients and hypotheses.* Homology is with integer coefficients unless a
coefficient group $G$ is written $H_n (X; G)$. Field characteristic is always
stated where it matters. Chain complexes have a degree-$(-1)$ differential
$partial_n : C_n -> C_(n-1)$ with $partial^2 = 0$; cochain complexes have a
degree-$(+1)$ differential. The cup product is graded-commutative on cohomology.
Functional analysis, representation theory and Lie theory now live in Parts VI,
IV and IX respectively; their symbols are not reused here.

*Lean conventions.* In mathlib a normed space is a type with `Norm` and
`NormedAddCommGroup`/`NormedSpace` instances; a chain complex is a
`HomologicalComplex`, with exactness at a degree expressed by `HomologicalComplex.ExactAt`
and exactness in every degree by `HomologicalComplex.Acyclic`. The category-theoretic constructions of Part II are
the ones used in the synthesis chapter.

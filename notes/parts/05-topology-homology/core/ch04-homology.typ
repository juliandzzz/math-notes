#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, key-idea, prerequisites, proof, proof-sketch, recall, reference-note, lean-source
#import "/notes/parts/05-topology-homology/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Homology and Cohomology <co4-unit-homology>

In @co4-unit-topology, the fundamental group $pi_1$ detected one-dimensional loops and distinguished the punctured plane $RR^2 without {0}$ from $RR^2$, yet @co4-u1-prop-spheres showed that $pi_1 (S^n) = 1$ for every $n >= 2$. As a result, $pi_1$ cannot separate $S^2$ from $S^3$, nor distinguish $S^1 times S^2$ from $S^1$; in addition, $pi_1$ depends on choosing a basepoint and produces non-abelian free products under gluing.

How can we build an algebraic invariant across *all* dimensions $n >= 0$ that is basepoint-free, abelian in every degree, and computable by integer matrix algebra when a space is built from triangles and higher-dimensional tetrahedra? And when two genuinely different spaces (such as the torus and a wedge of two circles with a $2$-sphere) still happen to have isomorphic groups in every degree, how does dualizing to linear functionals unlock a multiplication that separates them?

#prerequisites[
  - *Formal Part II Core:* Categories, functors, and natural transformations (#part-ref(<co2-unit-categories>, [Part II Chapter 1]), #part-ref(<co2-unit-functors>, [Chapter 2])).
  - *Formal Part IV Core:* Abelian groups, quotient groups, free modules, kernels, images, and tensor products (#part-ref(<co3-unit-groups>, [Part IV Chapter 1]), #part-ref(<co3-unit-modules>, [Chapter 3]), #part-ref(<co3-sec-tensor>, [tensor products])).
  - *Formal Part V Core (Chapters 1--3):* Quotient topology, subspaces, products, path-connectedness, and compactness (@co3-unit-topology); homotopy, homotopy equivalence, and the fundamental group (@co4-unit-topology).
  - *Informal intuition (for motivation only):* Oriented boundaries of triangles and polygons in multivariable calculus (where adjacent interior edges cancel with opposite orientations, as in Green's and Stokes's theorems) and row-reduction over $ZZ$ motivate the boundary formula and kernel-modulo-image quotients without serving as proofs.
]

#reading-guide((
  ([Delta-complexes and face maps], [Hatcher #("\u{00A7}")2.1, Complexes], [@co4-u2-sec-simplicial]),
  ([Simplicial chains and $partial^2 = 0$], [Hatcher #("\u{00A7}")2.1, Simplicial Homology], [@co4-u2-sec-simplicial]),
  ([Singular chains and $partial^2 = 0$], [Hatcher #("\u{00A7}")2.1, Singular Homology], [@co4-u2-sec-singular]),
  ([Chain maps, functoriality and $H_0$], [Hatcher #("\u{00A7}")2.1, Singular Homology], [@co4-u2-sec-homology]),
  ([Homotopy invariance and the prism operator], [Hatcher #("\u{00A7}")2.1, Homotopy Invariance], [@co4-u2-sec-homotopy]),
  ([Pairs, reduced homology and Mayer--Vietoris], [Hatcher #("\u{00A7}")2.1, Exact Sequences and Excision; #("\u{00A7}")2.2, Mayer--Vietoris Sequences], [@co4-u2-sec-exact]),
  ([Cochains, cohomology, and cup product], [Hatcher #("\u{00A7}")3.1 Cohomology Groups; #("\u{00A7}")3.2 Cup Product], [@co4-u2-sec-cochains, @co4-xa-sec-cup]),
  ([The circle and the torus from boundary matrices], [Hatcher #("\u{00A7}")2.1--#("\u{00A7}")2.2, #("\u{00A7}")3.B], [@co4-u2-sec-computations]),
  ([Axioms, functors and what homology forgets], [Hatcher #("\u{00A7}")2.3; #("\u{00A7}")2.A, Homology and Fundamental Group], [@co4-u2-sec-formal]),
))

== Simplicial chains on a Delta-complex <co4-u2-sec-simplicial>

Decomposing a space into finitely many simplices glued along affine face maps turns simplicial chain groups
into finitely generated free abelian groups and boundary operators into integer matrices, reducing homology computations to linear algebra over $ZZ$.

#definition("Standard simplices and Delta-complexes")[
  For $n >= 0$ the _standard $n$-simplex_ is
  $ Delta^n = {(t_0, dots, t_n) in RR^(n+1) : t_i >= 0, sum_(i=0)^n t_i = 1} , $
  with vertices $v_0, dots, v_n$, where $v_i$ has $i$-th coordinate $1$. For
  $n >= 1$ and $0 <= i <= n$ the _$i$-th face map_ is the affine map
  $F_(i,n) : Delta^(n-1) -> Delta^n$ sending $v_k$ to $v_k$ for $k < i$ and to
  $v_(k+1)$ for $k >= i$; its image is the face opposite $v_i$.

  A _$Delta$-complex structure_ on a space $X$ is a family of maps $sigma_alpha : Delta^n -> X$, indexed by sets $S_n$ ($n >= 0$), satisfying:
  - *(i) Partition by open simplices:* for every $x in X$ there is exactly one triple $(n, alpha, t)$ with
    $n >= 0$, $alpha in S_n$, $t in op("int")(Delta^n)$ and $sigma_alpha (t) = x$. Here the
    interior is relative to the affine span, so $op("int")(Delta^0) = Delta^0$.
  - *(ii) Face compatibility:* for all $n >= 1$, $alpha in S_n$, and $0 <= i <= n$,
    $
      forall n >= 1, forall alpha in S_n, forall i in {0, dots, n}, \
      quad exists beta in S_(n-1), sigma_alpha compose F_(i,n) = sigma_beta.
    $
  - *(iii) Coherent topology:* $U subset.eq X$ is open exactly when every simplex pulls it back to an open set:
    $
      U "open in" X quad <=> quad &forall n >= 0, forall alpha in S_n, \
      &quad sigma_alpha^(-1) (U) "open in" Delta^n.
    $
  Unlike a simplicial complex, a $Delta$-complex may identify different faces of one simplex and need not determine a simplex by its vertices.
] <co4-u2-def-delta-complex>

The indexing convention of $F_(i,n)$ is worth checking on small dimensions: omitting $v_i$ assigns each face an induced vertex ordering, so gluing simplices only requires matching those vertex orderings along faces.

#example([Standard simplices and $Delta$-complex models for $n <= 2$])[
  + *Standard simplices:* $Delta^0 = {v_0}$ is a point; $Delta^1 = {(t_0, t_1) : t_0, t_1 >= 0, t_0 + t_1 = 1}$ is the oriented segment from $v_0 = (1, 0)$ to $v_1 = (0, 1)$, with faces $F_(0,1) (v_0) = v_1$ (omitting $v_0$) and $F_(1,1) (v_0) = v_0$ (omitting $v_1$); $Delta^2$ is the triangle with vertices $v_0, v_1, v_2$ and faces $F_(0,2) = [v_1, v_2]$, $F_(1,2) = [v_0, v_2]$, and $F_(2,2) = [v_0, v_1]$.
  + *Minimal $Delta$-complexes:* A point $"pt"$ uses $S_0 = {v}$ ($S_n = emptyset$ for $n >= 1$). The interval $I = [0, 1]$ uses $S_0 = {v_0, v_1}$ and $S_1 = {e}$ with $e (t_0, t_1) = t_1$. The circle $S^1$ admits a $1$-vertex $Delta$-complex with $S_0 = {v}$ and $S_1 = {e}$ where $e (t_0, t_1) = (cos 2 pi t_1, sin 2 pi t_1)$, gluing both faces $e compose F_(0,1) = e compose F_(1,1) = v$ to the same vertex (so $e$ is not determined by its vertex set, unlike a strict simplicial complex).
] <co4-u2-ex-delta-models>

Taking formal integer combinations of the $n$-simplices gives an abelian group in each dimension, linked by an alternating signed sum of the $(n - 1)$-dimensional faces.

#definition("Simplicial chains and the boundary operator")[
  The _$n$-th simplicial chain group_ $C_n^Delta (X)$ is the free abelian group on
  $S_n$. For $n >= 1$ the _boundary operator_ is the homomorphism
  $partial_n : C_n^Delta (X) -> C_(n-1)^Delta (X)$ with
  $ partial_n (sigma_alpha) = sum_(i=0)^n (-1)^i sigma_alpha compose F_(i,n) , $
  a signed sum of $(n-1)$-simplices by (ii). For $n = 0$, $C_(-1)^Delta (X) = 0$ and
  $partial_0 = 0$.
] <co4-u2-def-simplicial-chains>

Before proving the general algebraic cancellation law, we compute the chain groups, boundary maps, cycles $ker partial_n$, and boundaries $op("im") partial_(n+1)$ explicitly on four concrete spaces.

#example("Step-by-step chain and boundary computations on a point, interval, filled triangle, and circle")[
  + *Point $"pt"$:* $C_0^Delta = ZZ v$ and $C_n^Delta = 0$ ($n >= 1$), so every $partial_n = 0$. Hence $ker partial_0 \/ op("im") partial_1 = ZZ v \/ 0 tilde.equiv ZZ$, while $ker partial_n \/ op("im") partial_(n+1) = 0$ for $n >= 1$.
  + *Interval $I = Delta^1$:* $C_0^Delta = ZZ v_0 plus.o ZZ v_1$, $C_1^Delta = ZZ e$, and $C_n^Delta = 0$ ($n >= 2$). Because $e compose F_(0,1) = v_1$ and $e compose F_(1,1) = v_0$, we have $partial_1 (k e) = k (v_1 - v_0)$. Thus $ker partial_1 = 0$, while $op("im") partial_1 = ZZ (v_1 - v_0) subset.eq ZZ v_0 plus.o ZZ v_1$. The map $a v_0 + b v_1 |-> a + b$ maps $C_0^Delta$ onto $ZZ$ with kernel $ZZ (v_1 - v_0)$, so $ker partial_0 \/ op("im") partial_1 tilde.equiv ZZ$ and degree $1$ vanishes.
  + *Filled $2$-simplex $Delta^2$:* With $S_0 = {v_0, v_1, v_2}$, edges $e_(12), e_(02), e_(01)$ opposite $v_0, v_1, v_2$, and one $2$-simplex $sigma$, the definitions give
    $ partial_2 (sigma) = e_(12) - e_(02) + e_(01), quad partial_1 (partial_2 sigma) = (v_2 - v_1) - (v_2 - v_0) + (v_1 - v_0) = 0. $
    A $1$-chain $a e_(12) + b e_(02) + c e_(01)$ satisfies $partial_1 = (a + b) v_2 + (c - a) v_1 - (b + c) v_0 = 0$ iff $a = c = -b$, so $ker partial_1 = ZZ (e_(12) - e_(02) + e_(01)) = op("im") partial_2$: filling the triangle makes every $1$-cycle a boundary, giving $ker partial_1 \/ op("im") partial_2 = 0$.
  + *One-vertex circle $S^1$:* With $S_0 = {v}$ and $S_1 = {e}$ ($S_n = emptyset$ for $n >= 2$), both endpoints of $e$ map to $v$, so $partial_1 (e) = v - v = 0$. Here $ker partial_1 = ZZ e$ and $op("im") partial_2 = 0$, giving $ker partial_1 \/ op("im") partial_2 tilde.equiv ZZ$ and $ker partial_0 \/ op("im") partial_1 tilde.equiv ZZ$---detecting the $1$-dimensional hole. (@co4-u2-thm-circle will check that a two-vertex model with a nonzero boundary matrix gives the exact same quotients.)
] <co4-u2-ex-simplicial-chains>

*Proof strategy.* Deleting two vertices from an $n$-simplex in either order yields the same $(n - 2)$-face, and comparing the two index orderings ($i <= j$ versus $i > j$) flips the parity of the sign exponent $(-1)^(i+j)$, pairing every term in $partial_(n-1) partial_n sigma$ with its negative.

#lemma("The boundary squares to zero on a Delta-complex")[
  For every $Delta$-complex $X$ and $n >= 1$,
  $ partial_(n-1) compose partial_n = 0. $
] <co4-u2-lem-simplicial-d-squared>

#proof[
  For $n = 1$ the composition is zero because $partial_0 = 0$. For $n >= 2$ it
  suffices to evaluate on a basis element $sigma in S_n$. Expanding,
  $ partial_(n-1) partial_n sigma = sum_(i=0)^n sum_(j=0)^(n-1) (-1)^(i+j) sigma compose F_(i,n) compose F_(j,n-1) . $
  A composite of two face maps deletes two vertices, and the pair deleted does not
  depend on the order, since an affine map of simplices is determined by its values on
  vertices: for $i <= j$ it deletes $v_i$ and $v_(j+1)$, for $i > j$ it deletes $v_j$
  and $v_i$. Fix $p < q$. The terms deleting exactly $v_p$ and $v_q$ are
  $(i,j) = (p, q-1)$, of sign $(-1)^(p+q-1)$, and $(i,j) = (q,p)$, of sign
  $(-1)^(p+q)$; the signs are opposite, so the terms cancel, and every term of the
  double sum lies in exactly one such pair.
]

== Singular chains and the boundary operator <co4-u2-sec-singular>

A general topological space carries no $Delta$-complex decomposition, and an arbitrary
continuous map need not preserve simplices. Taking all continuous maps $Delta^n -> X$
as generators removes that dependence and makes the chain groups functorial for every
continuous map.

#definition("Singular chains and their boundary")[
  A _singular $n$-simplex_ in $X$ is a continuous map $sigma : Delta^n -> X$. The
  _$n$-th singular chain group_ $C_n (X)$ is the free abelian group on the set of all
  singular $n$-simplices, so an $n$-chain is a finite sum $sum_alpha n_alpha sigma_alpha$
  with $n_alpha in ZZ$. For $n >= 1$ the _$i$-th face_ of $sigma$ is
  $sigma compose F_(i,n)$, and its _boundary_ is
  $ partial_n (sigma) = sum_(i=0)^n (-1)^i sigma compose F_(i,n) in C_(n-1) (X) , $
  extended by linearity, with $partial_0 = 0$.
] <co4-u2-def-singular>

Nothing is assumed about injectivity: a singular simplex may collapse an edge or even an entire $n$-simplex to a single point, so there are usually uncountably many generators. Because the face formula uses only composition with $F_(i,n)$, every nonempty space---even a one-point space---carries infinitely many singular simplices, one in every degree.

#example("Singular chains on a point and on paths")[
  + On a one-point space $"pt"$, there is a unique continuous map $sigma_n : Delta^n -> "pt"$ for every $n >= 0$, so $C_n ("pt") = ZZ sigma_n$ is infinite cyclic in every degree (unlike the finite $Delta$-complex model!). Since every face $sigma_n compose F_(i,n)$ must equal $sigma_(n-1)$, the low-degree boundaries are
    $
      partial_1 (sigma_1) &= sigma_0 - sigma_0 = 0, \
      partial_2 (sigma_2) &= sigma_1 - sigma_1 + sigma_1 = sigma_1, \
      partial_3 (sigma_3) &= (1 - 1 + 1 - 1) sigma_2 = 0.
    $
  + In any space $X$, identifying $Delta^1$ with $I = [0, 1]$ via $t |-> (1 - t, t)$ turns any path $gamma : I -> X$ into a singular $1$-simplex with $partial_1 gamma = gamma (v_1) - gamma (v_0)$ (a formal difference of $0$-simplices at its endpoints). Thus $partial_1 gamma = 0$ if and only if $gamma$ is a loop.
] <co4-u2-ex-singular-point>

The finitary models of @co4-u2-sec-simplicial are what one computes with, while singular chains supply the topological invariance and functoriality.

*Proof strategy.* Because the combinatorial identity $F_(i,n) compose F_(j,n-1)$ depends only on the standard simplices $Delta^n$ and not on the target space $X$, postcomposing the double sum from @co4-u2-lem-simplicial-d-squared with any continuous map $sigma : Delta^n -> X$ produces the exact same pairwise cancellation.

#lemma("The boundary squares to zero for singular chains")[
  For every space $X$ and every $n >= 1$, $partial_(n-1) compose partial_n = 0$.
] <co4-u2-lem-singular-d-squared>

#proof[
  For $n = 1$ the composition is zero because $partial_0 = 0$. For $n >= 2$, since
  $C_n (X)$ is free on the singular $n$-simplices, it suffices to evaluate on one
  $sigma : Delta^n -> X$. Put $sigma_i = sigma compose F_(i,n)$, so that:
  $
    partial_n sigma &= sum_i (-1)^i sigma_i
  $
  and
  $ partial_(n-1) sigma_i = sum_(j=0)^(n-1) (-1)^j sigma_i compose F_(j,n-1) . $
  Therefore
  $ partial_(n-1) partial_n sigma = sum_(i=0)^n sum_(j=0)^(n-1) (-1)^(i+j) sigma compose F_(i,n) compose F_(j,n-1) . $
  By the combinatorial identity of @co4-u2-lem-simplicial-d-squared, the composite
  deletes $v_i, v_(j+1)$ when $i <= j$ and $v_j, v_i$ when $i > j$; that identity
  concerns only face maps, not the space.

  Fix $p < q$. The terms deleting exactly $v_p$ and $v_q$ are $(i,j) = (p,q-1)$, with
  sign $(-1)^(p+q-1)$, and $(i,j) = (q,p)$, with sign $(-1)^(p+q)$: two occurrences of
  the same singular $(n-2)$-simplex with opposite signs, hence cancelling. All terms
  are paired this way, so the double sum vanishes, and as $sigma$ was an arbitrary
  generator the identity holds on $C_n (X)$. Applied to the simplices with image in a
  subspace $A subset.eq X$ it shows that they span a subcomplex
  $C_* (A) subset.eq C_* (X)$, which is what relative chains need below.
]

By the two lemmas above, $(C_n^Delta (X))$ and $(C_n (X))$ are _chain complexes of
abelian groups_: families of abelian groups with differentials $partial_n$ lowering
the degree and satisfying $partial_(n-1) compose partial_n = 0$. The Lean file records
the singular one as a functor into chain complexes; there, $partial^2 = 0$ belongs to
the structure of a chain complex.

#lean-source("/lean/TopologyAndHomology/SingularHomology.lean", "co4-chain")
#lean-snippet("/lean/TopologyAndHomology/SingularHomology.lean", "co4-chain")

The region defines `singularChains`, the functor from topological spaces to chain
complexes of $ZZ$-modules in nonnegative degrees obtained from mathlib's singular chain
complex functor at the coefficient module $ZZ$, together with the chain map
`singularChainMap` induced by a continuous map. The two theorems record the functor laws
for these chain maps: the identity map induces the identity chain map, and a composite
$f gt.double g$ induces the composite of the induced chain maps, where $f gt.double g$ means first $f$
then $g$ --- the same convention as $g compose f$ here.

== Cycles, boundaries and homology <co4-u2-sec-homology>

Whenever $partial_n compose partial_(n+1) = 0$, every boundary lies inside the kernel of the next boundary map, so measuring how many closed cycles fail to bound higher chains turns any chain complex into a graded sequence of abelian groups.

#definition("Cycles, boundaries and homology")[
  Let $(C_n, partial_n)$ be a chain complex. The _cycles_ and _boundaries_ in degree $n$ are
  $
    Z_n &= ker partial_n = {z in C_n : partial_n (z) = 0}, \
    B_n &= op("im") partial_(n+1) = {partial_(n+1) (c) : c in C_(n+1)},
  $
  and $B_n subset.eq Z_n$ because $partial_n compose partial_(n+1) = 0$. The _$n$-th homology group_ is $H_n = Z_n \/ B_n$; two cycles $z, z' in Z_n$ are _homologous_ when their difference is a boundary:
  $
    [z] = [z'] &<=> z - z' in B_n \
    &<=> exists c in C_(n+1), quad z - z' = partial_(n+1) (c).
  $
  For a space $X$ one writes $H_n (X)$, and for a $Delta$-complex $H_n^Delta (X)$.
] <co4-u2-def-homology>

For a $Delta$-complex $X$, sending each simplex to its characteristic map includes
$C_*^Delta (X)$ as a subcomplex of $C_* (X)$. The simplicial--singular comparison theorem
says that this inclusion induces isomorphisms $H_n^Delta (X) tilde.equiv H_n (X)$
in every degree (Hatcher Theorem 2.27). In particular, finite $Delta$-complexes
give finite boundary matrices for computing singular homology.

#dgm-img("part4-core-unit02-homology-166")

$ partial_n compose partial_(n+1) = 0 quad
B_n = op("im") partial_(n+1) subset.eq Z_n = op("ker") partial_n subset.eq C_n quad
H_n = Z_n \/ B_n $

#example("Cycles, boundaries, and torsion in an algebraic complex")[
  Consider the short chain complex $0 -> ZZ ->^(partial_2) ZZ^2 ->^(partial_1) ZZ -> 0$ with $partial_2 (k) = (2 k, 0)$ and $partial_1 (x, y) = 0$. Clearly $partial_1 compose partial_2 = 0$. In degree $1$, every chain is a cycle ($Z_1 = ZZ^2$), while $B_1 = op("im") partial_2 = 2 ZZ plus.o 0$, so $H_1 = Z_1 / B_1 tilde.equiv (ZZ \/ 2 ZZ) plus.o ZZ$. In degrees $0$ and $2$, $H_0 = ZZ$ and $H_2 = 0$. Notice how $B_1 subset.eq Z_1$ can have finite-index subgroup directions producing torsion ($ZZ \/ 2 ZZ$) alongside free summands ($ZZ$).
] <co4-u2-ex-algebraic-homology>

To transfer continuous maps between spaces into homomorphisms between homology groups, we require maps of chain complexes that commute with the boundary operators.

#definition("Chain map")[
  A _chain map_ $f : C -> D$ is a family of homomorphisms $f_n : C_n -> D_n$ commuting with the differentials:
  $ forall n, quad partial_n^D compose f_n = f_(n-1) compose partial_n^C. $
  Chain maps are the morphisms of chain complexes.
] <co4-u2-def-chain-map>

Commuting with $partial$ ensures that cycles map to cycles and boundaries map to boundaries, making homology well defined on equivalence classes.

#lemma("Chain maps induce maps on homology")[
  Let $f : C -> D$ and $g : D -> E$ be chain maps. Then $f_n$ carries $Z_n (C)$ into
  $Z_n (D)$ and $B_n (C)$ into $B_n (D)$, hence induces
  $H_n (f) : H_n (C) -> H_n (D)$, $[z] |-> [f_n (z)]$; and
  $H_n (g compose f) = H_n (g) compose H_n (f)$, $H_n ("id"_C) = "id"$.
] <co4-u2-lem-chain-map>

#proof[
  If $z in Z_n (C)$ then $partial_n^D f_n (z) = f_(n-1) partial_n^C (z) = 0$, and if
  $z' = z + partial_(n+1)^C (c)$ then $f_n (z') = f_n (z) + partial_(n+1)^D f_(n+1) (c)$,
  so the images differ by a boundary and $[f_n (z)]$ depends only on $[z]$; since
  $f_n$ is additive, so is $H_n (f)$. For a class $[z]$,
  $ H_n (g compose f)([z]) = [(g compose f)_n (z)] = [g_n (f_n (z))] = (H_n (g) compose H_n (f)) ([z]) , $
  and $H_n ("id"_C)([z]) = [z]$.
]

#theorem("Singular homology is a functor")[
  For every $n >= 0$ the assignment $X |-> H_n (X)$, $f |-> H_n (f)$ is a functor
  $upright("Top") -> upright("Ab")$: for continuous $f : X -> Y$ and $g : Y -> Z$,
  $ H_n (g compose f) = H_n (g) compose H_n (f) , quad H_n ("id"_X) = "id"_(H_n (X)) . $
] <co4-u2-thm-functoriality>

#proof[
  Define $C_n (f) : C_n (X) -> C_n (Y)$ on a singular simplex by
  $C_n (f)(sigma) = f compose sigma$ and extend linearly. In positive degrees it commutes with the boundary because
  $ partial_n (f compose sigma) = sum_i (-1)^i f compose sigma compose F_(i,n) = C_(n-1) (f) (partial_n sigma) $
  on generators, hence on all chains. In degree zero both boundary composites vanish.
  At the chain level the functor laws are
  immediate: $C_* ("id"_X) = "id"_(C_* (X))$, and $C_* (g compose f) = C_* (g) compose C_* (f)$
  because $(g compose f) compose sigma = g compose (f compose sigma)$. Applying
  @co4-u2-lem-chain-map gives the identities.
]

*Proof strategy.* To identify $H_0 (X)$ with the free abelian group on path components, map each $0$-simplex $x$ to the basis generator of its path component $[x]$. Any $1$-simplex $gamma$ has boundary $gamma(v_1) - gamma(v_0)$ inside a single component, killing the augmentation; conversely, choosing paths from a basepoint in each component expresses any zero-sum $0$-chain as a $1$-boundary.

#theorem("The zeroth group and path components")[
  Let $pi_0 (X)$ be the set of path components of $X$. The augmentation
  $ epsilon : C_0 (X) -> plus.o_(P in pi_0 (X)) ZZ , quad epsilon (sum_alpha n_alpha sigma_alpha) = sum_alpha n_alpha [sigma_alpha (v_0)] , $
  where $[x]$ is the component of $x$, induces an isomorphism
  $H_0 (X) tilde.equiv plus.o_(P in pi_0 (X)) ZZ$. In particular $H_0 (X) = 0$ exactly when $X$ is
  empty, and $H_0 (X) tilde.equiv ZZ$ when $X$ is nonempty and path-connected.
] <co4-u2-thm-h0>

#proof[
  $epsilon$ is surjective: the singular $0$-simplex at a point of $P$ maps to the basis
  element indexed by $P$. Also $epsilon compose partial_1 = 0$, because for a path
  $gamma$ the endpoints of $partial_1 gamma = gamma (v_1) - gamma (v_0)$ lie in one
  component. Hence $epsilon$ descends to a surjection $H_0 (X) -> plus.o_(P) ZZ$.

  For the kernel, let:
  $
    c = sum_i n_i x_i
  $
  with $epsilon (c) = 0$, so the coefficients in
  each component sum to zero. Fix $P$ and $p in P$, and for each $x in P$ choose a path
  $gamma_x$ from $p$ to $x$, viewed as a singular $1$-simplex with
  $partial_1 gamma_x = x - p$. Then
  $ partial_1 (sum_(x_i in P) n_i gamma_(x_i)) = sum_(x_i in P) n_i x_i - (sum_(x_i in P) n_i) p = sum_(x_i in P) n_i x_i , $
  the second term vanishing by hypothesis. Summing over the finitely many components in
  $c$ writes $c$ as a boundary, so $ker epsilon subset.eq B_0$, hence $ker epsilon = B_0$,
  and $epsilon$ induces an isomorphism on $Z_0 \/ B_0 = H_0 (X)$. The two consequences
  are the cases of an empty and of a one-element index set.
]

#example([Path components detected by $H_0$])[
  For $S^0 = {-1, 1}$, the path components are ${-1}$ and ${1}$, so $H_0 (S^0) tilde.equiv ZZ plus.o ZZ$. For $I = [0, 1]$, which is path-connected, $H_0 (I) tilde.equiv ZZ$, while $H_0 (emptyset) = 0$.
] <co4-u2-ex-h0-examples>

== Homotopy invariance <co4-u2-sec-homotopy>

#recall("Homotopy and homotopy equivalence")[
  By @co4-u1-def-homotopy and @co4-u1-def-heq, two maps $f, g : X -> Y$ are *homotopic* ($f tilde.eq g$) if there is a continuous $F : X times I -> Y$ with $F (-, 0) = f$ and $F (-, 1) = g$, and $f : X -> Y$ is a *homotopy equivalence* if $g compose f tilde.eq 1_X$ and $f compose g tilde.eq 1_Y$ for some $g : Y -> X$.
]

Homotopy invariance makes $H_n$ depend only on homotopy type rather than homeomorphism
type. Proving it links two distinct notions: the prism operator converts a
_topological homotopy_ $F : X times I -> Y$ into a _chain homotopy_, a family of
homomorphisms of degree $+1$ between chain complexes.

#definition("Chain homotopy")[
  A _chain homotopy_ from $f : C -> D$ to $g : C -> D$ is a family of homomorphisms $P_n : C_n -> D_(n+1)$ satisfying
  $
    forall n, quad partial_(n+1)^D compose P_n + P_(n-1) compose partial_n^C \
    quad = g_n - f_n;
  $
  then $f$ and $g$ are _chain homotopic_.
] <co4-u2-def-chain-homotopy>

Before proving the general theorem, inspecting the prism formula on a $1$-simplex shows geometrically how splitting the square $Delta^1 times I$ into two triangles makes the interior diagonal cancel.

#example([The prism operator in degrees $n = 0$ and $n = 1$])[
  Let $F : X times I -> Y$ be a homotopy from $f$ to $g$. For a $0$-simplex $sigma_0 : Delta^0 -> X$ at $x = sigma_0 (v_0)$, $P_0 (sigma_0)$ is the path $t |-> F (x, t)$, whose boundary is $partial_1 P_0 (sigma_0) = g (x) - f (x)$. For a $1$-simplex $sigma : Delta^1 -> X$, the prism $Delta^1 times I$ is a square with bottom edge $[v_0, v_1]$ and top edge $[w_0, w_1]$. Splitting along the diagonal $[v_0, w_1]$ produces two $2$-simplices: $iota_0 = [v_0, w_0, w_1]$ and $iota_1 = [v_0, v_1, w_1]$. Evaluating $P_1 (sigma) = F compose (sigma times "id"_I) compose (iota_0 - iota_1)$ gives
  $ partial_2 P_1 (sigma) = (F compose (sigma times "id"_I))|_([w_0, w_1] - [v_0, w_1] + [v_0, w_0] - ([v_1, w_1] - [v_0, w_1] + [v_0, v_1])). $
  The diagonal $[v_0, w_1]$ cancels, the vertical sides $[v_0, w_0]$ and $[v_1, w_1]$ together contribute $-P_0 (partial_1 sigma)$ and cancel when $+P_0 (partial_1 sigma)$ is added, and only the top face $g compose sigma$ minus the bottom face $f compose sigma$ survives.
] <co4-u2-ex-prism-low-dim>

#lemma("Chain-homotopic maps induce equal maps on homology")[
  If $f, g : C -> D$ are chain homotopic then $H_n (f) = H_n (g)$ for all $n$.
] <co4-u2-lem-chain-homotopy>

#proof[
  For $z in Z_n (C)$,
  $ g_n (z) - f_n (z) = partial_(n+1)^D P_n (z) + P_(n-1) partial_n^C (z) = partial_(n+1)^D (P_n (z)) , $
  a boundary, so $g_n (z)$ and $f_n (z)$ define the same class in $H_n (D)$.
]

*Proof strategy.* Triangulate the prism $Delta^n times I$ into $(n + 1)$-simplices $iota_i$ ($0 <= i <= n$) stepping from the bottom copy $Delta^n times {0}$ to the top copy $Delta^n times {1}$, compose with the homotopy $F : X times I -> Y$, and verify the alternating-sign prism boundary identity to apply @co4-u2-lem-chain-homotopy.

#theorem("Homotopy invariance")[
  Let $f, g : X -> Y$ be homotopic. Then $H_n (f) = H_n (g)$ for every $n >= 0$.
  Consequently homotopy equivalences induce isomorphisms on homology in every degree,
  and homotopy equivalent spaces have isomorphic homology.
] <co4-u2-thm-homotopy-invariance>

#proof-sketch[
  Let $F : X times I -> Y$ satisfy $F (-, 0) = f$ and $F (-, 1) = g$. For $0 <= i <= n$
  let $iota_i : Delta^(n+1) -> Delta^n times I$ be the affine map whose first $i+1$
  vertices are the bottom copy $v_0, dots, v_i$ and whose remaining vertices are the top
  copy $v_i, dots, v_n$, and set
  $ P_n (sigma) = sum_(i=0)^n (-1)^i F compose (sigma times "id"_I) compose iota_i . $
  For $n = 0$ this is the path $t |-> F (sigma (v_0), t)$, with
  $partial_1 P_0 (sigma) = g (sigma (v_0)) - f (sigma (v_0))$. The displayed composites
  are singular simplices, since their factors are continuous. The boundary identity
  $partial_(n+1) P_n + P_(n-1) partial_n = C_n (g) - C_n (f)$ follows by pairing
  the interior faces in $partial_(n+1) P_n$ and cancelling the signed vertical faces
  against $P_(n-1) partial_n$, leaving the top face minus the bottom face. Hatcher
  #("\u{00A7}")2.1 (Homotopy Invariance) verifies that cancellation in detail. Thus $P$ is
  a chain homotopy from $C_* (f)$ to
  $C_* (g)$, and @co4-u2-lem-chain-homotopy gives the result. Finally, if $h$ is a
  homotopy inverse of $f$, then $H_n (h) compose H_n (f) = "id"$ and
  $H_n (f) compose H_n (h) = "id"$ by the theorem and @co4-u2-thm-functoriality.
]

Even though a point has infinitely many singular simplices $sigma_n : Delta^n -> "pt"$, the alternating boundary coefficients force all positive-degree singular homology to vanish, matching the simplicial calculation of @co4-u2-ex-simplicial-chains.

#theorem("The homology of a point")[
  For a one-point space $"pt"$, $H_0 ("pt") tilde.equiv ZZ$ and $H_n ("pt") = 0$ for $n > 0$.
] <co4-u2-thm-point>

#proof[
  There is exactly one map $Delta^n -> "pt"$, so $C_n ("pt") tilde.equiv ZZ$ is generated by a
  single $sigma_n$, and $partial_0 = 0$. For $n >= 1$,
  $ partial_n sigma_n = (sum_(i=0)^n (-1)^i) sigma_(n-1) = cases(0 & n " odd", sigma_(n-1) & n " even") . $
  For odd $n$, $Z_n = C_n$ and $B_n = C_n$; for even $n >= 2$, $Z_n = 0$. Either way
  $H_n = 0$. Finally $B_0 = im partial_1 = 0$, so $H_0 = C_0 tilde.equiv ZZ$.
]

#corollary("Contractible spaces")[
  If $X$ is contractible then $H_0 (X) tilde.equiv ZZ$ and $H_n (X) = 0$ for all $n > 0$.
] <co4-u2-cor-contractible>

#proof[
  A contractible space is path-connected, so $H_0 (X) tilde.equiv ZZ$ by @co4-u2-thm-h0. Let
  $c : X -> "pt"$ be constant and $j : "pt" -> X$ the inclusion of a point. Since
  $"id"_X tilde.eq j compose c$, @co4-u2-thm-homotopy-invariance gives
  $"id"_(H_n (X)) = H_n (j) compose H_n (c)$ for $n > 0$; but $H_n ("pt") = 0$, so
  $"id"_(H_n (X)) = 0$. A group whose identity endomorphism is zero is trivial.
]

== Exact sequences of pairs and covers <co4-u2-sec-exact>

Homotopy invariance alone determines homology only for contractible spaces; computing
$H_n (X)$ for non-contractible spaces requires relating $X$ to a subspace $A subset.eq X$ or to an open cover $X = A union B$ via exact sequences. A sequence
$dots -> A_(n+1) -> A_n -> A_(n-1) -> dots$ is
_exact at $A_n$_ if the image of the incoming map equals the kernel of the outgoing
one, and _exact_ if exact everywhere; a _short exact sequence_
$0 -> A ->^(i) B ->^(p) C -> 0$ is exact at all three terms---that is, $i$ is
injective, $op("im") i = ker p$, and $p$ is surjective---in which case $p$ induces
an isomorphism $B \/ op("im") i tilde.equiv C$. (An abstract isomorphism
$C tilde.equiv B \/ i(A)$ without specifying $op("im") i = ker p$ is not enough:
for $i : ZZ -> ZZ^2$, $i(t) = (t, 0)$, and $p : ZZ^2 -> ZZ$, $p(x, y) = x$, one has
$ZZ^2 \/ i(ZZ) tilde.equiv ZZ$, yet $p compose i = "id"_ZZ != 0$ so exactness at
$ZZ^2$ fails.)

#definition("Relative chains")[
  Since $partial_n$ maps $C_n (A)$ into $C_(n-1) (A)$, it induces
  $partial_n : C_n (X, A) -> C_(n-1) (X, A)$ on $C_n (X, A) = C_n (X) \/ C_n (A)$, and
  $partial^2 = 0$ holds on representatives. With $i : A -> X$ the inclusion and $j$ the
  quotient map, this is a short exact sequence of chain complexes
  $ 0 -> C_* (A) ->^(i) C_* (X) ->^(j) C_* (X, A) -> 0. $
] <co4-u2-def-relative>

#example([Relative cycles for the pair $(I, partial I)$])[
  In $I = [0, 1]$ with $A = partial I = {0, 1}$, the identity path $gamma : Delta^1 -> I$, $gamma (t_0, t_1) = t_1$, has boundary $partial_1 gamma = [1] - [0] in C_0 (A)$. In absolute chains $C_0 (I)$, $partial_1 gamma != 0$, so $gamma$ is not a cycle; in relative chains $C_* (I, partial I) = C_* (I) \/ C_* (partial I)$, however, $[1] - [0]$ vanishes modulo $C_0 (partial I)$, so $gamma$ represents a nonzero relative $1$-cycle in $H_1 (I, partial I)$.
] <co4-u2-ex-relative-interval>

*Proof strategy.* A relative $n$-cycle $[c] in H_n (X, A)$ is represented by a chain $c in C_n (X)$ whose boundary $partial c$ lies entirely inside $C_(n-1) (A)$; sending $[c]$ to $[partial c] in H_(n-1) (A)$ defines the connecting map $partial$, and direct diagram chases on chain representatives establish exactness at all three positions $H_n (X)$, $H_n (X, A)$, and $H_(n-1) (A)$.

#theorem("The long exact sequence of a pair")[
  Let $A subset.eq X$. There are homomorphisms $partial : H_n (X, A) -> H_(n-1) (A)$,
  natural for maps of pairs, such that
  $ dots -> H_n (A) ->^(H_n (i)) H_n (X) ->^(H_n (j)) H_n (X, A) ->^(partial) H_(n-1) (A) -> dots $
  is exact.
] <co4-u2-thm-les-pair>

#proof[
  *Construction.* If $c in C_n (X)$ has $partial c in C_(n-1) (A)$, set
  $partial ([c]) = [partial c]$ in $H_(n-1) (A)$ (note $partial (partial c) = 0$). If $c' = c + partial b + a$ with $b in C_(n+1) (X)$
  and $a in C_n (A)$, then $partial c' = partial c + partial a$ differs from
  $partial c$ by a boundary in $C_(n-1) (A)$, so $partial$ is well defined. Naturality follows because maps of pairs commute with $i$, $j$, and $partial$.

  *Exactness at $H_n (X)$.* Since $C_n (A) subset.eq ker j_n$, the composite $j compose i$ is zero on chains, so $im H_n (i) subset.eq ker H_n (j)$. Conversely let $z in Z_n (X)$ with $H_n (j)([z]) = 0$. Then $z - partial c_0 in C_n (A)$ for some $c_0 in C_(n+1) (X)$; that chain is a cycle in $A$ because $partial z = 0$, and $H_n (i)([z - partial c_0]) = [z]$. Hence $ker H_n (j) = im H_n (i)$.

  *Exactness at $H_n (X, A)$.* If $z in Z_n (X)$ then $partial H_n (j)([z]) = [partial z] = 0$, so $im H_n (j) subset.eq ker partial$. Conversely if $c in C_n (X)$ has $partial c = partial a$ for some $a in C_n (A)$, then $c - a in Z_n (X)$ and $H_n (j)([c - a]) = [c]$.

  *Exactness at $H_(n-1) (A)$.* For $[c] in H_n (X, A)$, $partial c$ is a boundary in $X$, so $H_(n-1) (i) (partial [c]) = 0$. Conversely if $a in Z_(n-1) (A)$ satisfies $a = partial c$ in $X$ for some $c in C_n (X)$, then $c$ is a relative cycle with $partial [c] = [a]$.
]

#part-ref(<co4-unit-homalg>, [Chapter 5]) (Homological Algebra and Exactness) later isolates this exact diagram-chase mechanism in an arbitrary abelian category as the snake lemma (@co4-u3-thm-snake). To turn relative homology $H_n (X, A)$ into a geometric cutting-and-pasting tool, we next verify that deleting an open-interior subset $U$ of $A$ leaves relative homology unchanged.

#theorem("Excision")[
  Let $U subset.eq A subset.eq X$ and suppose the closure of $U$ in $X$ lies in the interior of $A$ in $X$:
  $
    overline(U) subset.eq op("int")(A) quad ==> quad &forall n >= 0, \
    &quad H_n (X - U, A - U; ZZ) tilde.equiv H_n (X, A; ZZ),
  $
  induced by the inclusion of pairs $(X - U, A - U) -> (X, A)$.
] <co4-u2-thm-excision>

#proof-sketch[
  Cover $X$ by the open sets $op("int") (A)$ and $X without overline(U)$. Pull this
  cover back to the domain of each singular simplex. On each standard simplex the
  pullback cover has a Lebesgue number, so sufficiently fine barycentric subdivision
  cuts each simplex in a finite chain into pieces that map into one of the two open sets.
  Subdivision is chain-homotopic to the identity through a homotopy carried by the original
  simplices. Thus chains generated by simplices mapping into a single member of the cover
  compute the same homology, also after restricting to subspaces and passing to relative chains.
  With the restricted covers, the resulting small relative chain complexes for $(X, A)$
  and $(X - U, A - U)$ both identify with
  $C_* (X without overline(U)) \/ C_* (A without overline(U))$: simplices in the first
  open set vanish in the relative quotients. Hatcher #("\u{00A7}")2.1 (Exact Sequences and
  Excision) gives the subdivision and chain-homotopy details.
]

For computations on contractible pieces and pairs, shifting $H_0$ so that a point has zero reduced homology in every degree simplifies the bottom of the long exact sequence.

#definition("Reduced homology")[
  The _augmentation_ $epsilon : C_0 (X) -> ZZ$ sends every singular $0$-simplex to $1$
  and satisfies $epsilon compose partial_1 = 0$, so $tilde(C)_0 (X) = ker epsilon$ and
  $tilde(C)_n (X) = C_n (X)$ for $n > 0$ form a subcomplex. Its homology is the
  _reduced homology_: $tilde(H)_n (X) = H_n (X)$ for $n > 0$ and
  $ tilde(H)_0 (X) = ker epsilon \/ im partial_1. $
] <co4-u2-def-reduced>

By @co4-u2-thm-h0, for nonempty $X$ this is the kernel of the surjection
$H_0 (X) -> ZZ$ summing coefficients over components, so $H_0 (X) tilde.equiv tilde(H)_0 (X) plus.o ZZ$ and $tilde(H)_0 (X) = 0$ exactly when $X$ is path-connected. For a pair $(X, A)$ with $A != emptyset$, the exact same proof as @co4-u2-thm-les-pair yields the reduced long exact sequence ending in $dots -> tilde(H)_0 (A) -> tilde(H)_0 (X) -> H_0 (X, A) -> 0$.

#example([Reduced long exact sequence of $(I, partial I)$])[
  Since $I$ is contractible, $tilde(H)_n (I) = 0$ for all $n >= 0$ (@co4-u2-cor-contractible). Since $partial I = {0, 1} tilde.equiv S^0$ is two discrete points, $tilde(H)_0 (partial I) tilde.equiv ZZ$ (generated by $[1] - [0]$) and $tilde(H)_n (partial I) = 0$ for $n >= 1$. From the reduced long exact sequence $0 = tilde(H)_1 (I) -> H_1 (I, partial I) ->^(partial) tilde(H)_0 (partial I) -> tilde(H)_0 (I) = 0$, the connecting map is an isomorphism $H_1 (I, partial I) tilde.equiv ZZ$ (generated by the relative cycle of @co4-u2-ex-relative-interval), while $H_k (I, partial I) = 0$ for all $k != 1$.
] <co4-u2-ex-reduced-interval>

Combining the long exact sequence of a pair with excision produces the homology analogue of van Kampen's theorem for two-set open covers.

#theorem("Mayer\u{2013}Vietoris")[
  Let $A, B subset.eq X$ be open with $A union B = X$. Then
  $ dots -> H_n (A inter B) ->^(Phi) H_n (A) plus.o H_n (B) ->^(Psi) H_n (X) ->^(partial) H_(n-1) (A inter B) -> dots $
  is exact, where $Phi (x) = (H_n (i)(x), -H_n (j)(x))$ for the inclusions
  $i : A inter B -> A$, $j : A inter B -> B$, where $Psi (x, y) = H_n (k)(x) + H_n (l)(y)$ for
  $k : A -> X$, $l : B -> X$. For $partial$, first map $H_n (X)$ to $H_n (X, B)$,
  then use the inverse of excision $H_n (A, A inter B) -> H_n (X, B)$, and finally
  apply the connecting map of $(A, A inter B)$ to land in $H_(n-1) (A inter B)$.
] <co4-u2-thm-mayer-vietoris>

#proof-sketch[
  That $Psi compose Phi = 0$ is a chain-level identity: a chain supported on $A inter B$
  enters $H_n (X)$ twice with opposite signs. Exactness at $H_n (A) plus.o H_n (B)$ and at
  $H_n (X)$ is a chase in the long exact sequences of $(X, B)$ and $(X, A)$, once their
  relative groups are identified with those of $(A, A inter B)$ and $(B, A inter B)$. That
  identification is excision, proved in @co4-u2-thm-excision by barycentric subdivision. Hatcher #("\u{00A7}")2.1 (Exact Sequences and
  Excision) gives the full chain-level details, and #("\u{00A7}")2.2 derives Mayer--Vietoris from it.
]

Mayer--Vietoris is the main computational tool of the theory: for $S^n$ with $A, B$ the
complements of the two poles, both are open and contractible and $A inter B tilde.eq S^(n-1)$, so
induction from $S^0$ gives the groups of the spheres (@co4-u2-exer-spheres). In particular, $H_2 (S^2) tilde.equiv ZZ$ while $H_2 (S^3) = 0$, separating $S^2$ from $S^3$ where $pi_1$ vanished.

#reference-note[
  `lean/TopologyAndHomology/SingularHomology.lean` checks the singular chain complex functor with
  its induced chain maps, that homotopic maps induce equal maps on $H_n$, and the
  degree-zero isomorphism $H_0 (X; ZZ) tilde.equiv plus.o_(P in pi_0 (X)) ZZ$; nothing else of this
  chapter is formalized. In particular excision, the long exact sequence of a pair,
  Mayer--Vietoris and the computation of $H_n (S^n; ZZ)$ are missing from that library,
  so @co4-u2-thm-mayer-vietoris is proved here only up to excision, which is cited from
  Hatcher #("\u{00A7}")2.1.
]

== Cochains and Cohomology <co4-u2-sec-cochains>

Defining a product on topological invariants requires evaluating two linear functionals on the front and back faces
of a simplex and multiplying their values in a ring $R$, so singular chains must first
be dualized to singular cochains.

#definition("Singular cochains and the coboundary")[
  Let $G$ be an abelian group. The group of singular $n$-cochains is
  $C^n (X; G) = op("Hom")(C_n (X), G)$, the group of homomorphisms from singular
  $n$-chains to $G$. The coboundary $delta : C^n (X;G) -> C^(n+1)(X;G)$ is the dual of
  the boundary: $(delta phi)(sigma) = phi(partial sigma)$ for a singular
  $(n+1)$-simplex $sigma$. Since $partial compose partial = 0$, also
  $delta compose delta = 0$.
] <co4-u2-def-cochains>

Because $delta$ raises degree by $1$, cycles and boundaries reverse roles into cocycles and coboundaries.

#definition("Cohomology groups")[
  The _$n$-cocycles_, _$n$-coboundaries_, and _$n$-th singular cohomology group_ of $X$ with coefficients in $G$ are
  $
    Z^n (X; G) &= ker delta = {phi in C^n (X; G) : delta phi = 0}, \
    B^n (X; G) &= op("im") delta = {delta psi : psi in C^(n-1) (X; G)}, \
    H^n (X; G) &= Z^n (X; G) \/ B^n (X; G),
  $
  where $B^n (X; G) subset.eq Z^n (X; G)$ because $delta compose delta = 0$. Two cocycles $phi, phi' in Z^n (X; G)$ are _cohomologous_ when $exists psi in C^(n-1) (X; G), phi - phi' = delta psi$.
] <co4-u2-def-cohomology>

#example([Zeroth cohomology $H^0 (X; G)$ records functions constant on path components])[
  A $0$-cochain $phi in C^0 (X; G) = op("Hom") (C_0 (X), G)$ is simply a function $phi : X -> G$ evaluated on $0$-simplices. It is a $0$-cocycle ($delta phi = 0$) precisely when $0 = (delta phi) (gamma) = phi (gamma (v_1)) - phi (gamma (v_0))$ for every singular $1$-simplex (path) $gamma : I -> X$, meaning $phi$ is constant on every path component of $X$. Since $C^(-1) = 0$, there are no nonzero $0$-coboundaries, so $H^0 (X; G) tilde.equiv op("Map") (pi_0 (X), G)$.
] <co4-u2-ex-h0-cohomology>

*Proof strategy.* Precomposing cochains $phi in C^n (Y; G)$ with the induced chain map $f_hash : C_n (X) -> C_n (Y)$ flips arrow direction, commutes with $delta$ because $f_hash$ commutes with $partial$, and turns any chain homotopy $P_n$ between $f_hash$ and $g_hash$ into a cochain homotopy $P^*_n$.

#proposition("Cohomology is contravariantly functorial")[
  A continuous map $f : X -> Y$ induces a chain map $f_hash : C_* (X) -> C_* (Y)$ and
  hence, by precomposition, a cochain map $f^* : C^* (Y;G) -> C^* (X;G)$ with
  $f^* (phi)(sigma) = phi (f_hash sigma)$. It commutes with $delta$, so it induces
  $f^* : H^n (Y;G) -> H^n (X;G)$, with $(g compose f)^* = f^* compose g^*$ and
  $"id"^* = "id"$. Homotopic maps induce the same map on cohomology.
] <co4-u2-prop-cohomology-functorial>

#proof[
  Since $f_hash$ is the chain map of @co4-u2-thm-functoriality ($partial f_hash = f_hash partial$), for every $phi in C^n (Y; G)$ and singular $(n + 1)$-simplex $sigma$ we have $(delta f^* phi)(sigma) = phi (f_hash partial sigma) = phi (partial f_hash sigma) = (f^* delta phi)(sigma)$, so $f^*$ commutes with $delta$ and descends to cohomology. On cochains, $((g compose f)^* phi)(sigma) = phi (g_hash f_hash sigma) = (f^* g^* phi)(sigma)$ and $"id"^* = "id"$, giving contravariant functoriality. If $f tilde.eq g$, @co4-u2-thm-homotopy-invariance supplies a chain homotopy $P_n : C_n (X) -> C_(n+1) (Y)$ with $partial P_n + P_(n-1) partial = g_hash - f_hash$; setting $(P^*_n phi)(sigma) = phi (P_n sigma)$ for $phi in C^(n+1) (Y; G)$ yields $(delta P^*_(n-1) + P^*_n delta)(phi) = g^* (phi) - f^* (phi)$, so $f^* = g^*$ on $H^n$.
]

The homological coefficient-change sequence expresses $H_n (X; G)$ in terms of integral homology $H_* (X; ZZ)$ and $G$, paralleling #note-ref(<co4-xa-thm-uct>, [the cohomology universal coefficient theorem in Extended Note 1]).

#theorem("Universal coefficient theorem for homology")[
  Let $X$ be a space and $G$ an abelian group. For every $n >= 0$, with $H_(-1) = 0$ by convention, there is a natural short exact sequence
  $ 0 -> H_n (X; ZZ) times.o G -> H_n (X; G) -> op("Tor")_1^ZZ (H_(n-1) (X; ZZ), G) -> 0. $
  It splits as abelian groups, but not naturally.
] <co4-u2-thm-homology-uct>

#proof-sketch[
  The singular chain groups $C_n (X)$ are free abelian on the singular simplices, and every subgroup of a free abelian group (in particular $Z_n$ and $B_n$) is free. Splitting the short exact sequence $0 -> Z_n -> C_n ->^(partial) B_(n-1) -> 0$, tensoring with $G$, and applying the long exact homology sequence to the resulting short exact sequence of chain complexes yields the tensor term and the $op("Tor")_1^ZZ$ obstruction from $H_(n-1) (X; ZZ)$ (defined formally in @co4-u3-def-ext). The omitted steps---the algebraic K#("\u{00FC}")nneth/UCT splitting and verification of naturality---are carried out in Hatcher #("\u{00A7}")3.A (Universal Coefficients for Homology); the cohomology counterpart is #note-ref(<co4-xa-thm-uct>, [the cohomology UCT in Extended Note 1]).
]

== Cup Product and the Cohomology Ring <co4-xa-sec-cup>

Whereas a $2$-simplex cannot be decomposed into a tensor product of two lower-dimensional chains without choosing extra diagonals, a cochain can directly evaluate one factor on the front $k$-face and another on the back $l$-face, giving cohomology a bilinear product.

#definition("Cup product")[
  For a commutative ring $R$, $phi in C^k (X; R)$, $psi in C^l (X; R)$, and a singular $(k+l)$-simplex $sigma$ with vertices $v_0, dots, v_(k+l)$, the _cup product_ $phi smile psi in C^(k+l) (X; R)$ evaluates $phi$ on the front $k$-face and $psi$ on the back $l$-face:
  $
    (phi smile psi) (sigma) = phi (sigma | [v_0, dots, v_k]) dot psi (sigma | [v_k, dots, v_(k+l)]).
  $
] <co4-xa-def-cup>

Because the coboundary satisfies a graded Leibniz rule, the product of two cocycles is a cocycle and multiplying a cocycle by a coboundary produces a coboundary.

#proposition("Leibniz rule")[
  $delta (phi smile psi) = delta phi smile psi + (-1)^k phi smile delta psi$ for $phi in C^k$, $psi in C^l$; hence $smile$ descends to
  $ H^k (X; R) times H^l (X; R) -> H^(k+l) (X; R). $
] <co4-xa-prop-leibniz>

#proof[
  When $k = l = 1$ on $sigma = [v_0, v_1, v_2, v_3]$, the two sides of the Leibniz rule split the four vertices at $v_2$ and at $v_1$ respectively:
  #dgm-img("part5-core-ch04-leibniz-cut")
  Writing $phi [v_a, v_b] = phi (sigma | [v_a, v_b])$, the terms with $v_2$ dropped from $[v_0, v_1, v_2]$ and $v_1$ dropped from $[v_1, v_2, v_3]$ yield $+phi [v_0, v_1] psi [v_2, v_3]$ and $-phi [v_0, v_1] psi [v_2, v_3]$, which cancel, leaving the four boundary faces of $[v_0, v_1, v_2, v_3]$ that make up $delta (phi smile psi)(sigma)$.

  In general, let $sigma : Delta^(k+l+1) -> X$ have vertices $v_0, dots, v_(k+l+1)$. Expanding both $(delta phi smile psi)(sigma)$ and $(-1)^k (phi smile delta psi)(sigma)$ gives
  $
    (delta phi smile psi)(sigma) &= sum_(i=0)^(k+1) (-1)^i phi (sigma | [v_0, dots, hat(v)_i, dots, v_(k+1)]) \
    &quad dot psi (sigma | [v_(k+1), dots, v_(k+l+1)]), \
    (-1)^k (phi smile delta psi)(sigma) &= (-1)^k sum_(j=k)^(k+l+1) (-1)^(j-k) phi (sigma | [v_0, dots, v_k]) \
    &quad dot psi (sigma | [v_k, dots, hat(v)_j, dots, v_(k+l+1)]) \
    &= sum_(j=k)^(k+l+1) (-1)^j phi (sigma | [v_0, dots, v_k]) \
    &quad dot psi (sigma | [v_k, dots, hat(v)_j, dots, v_(k+l+1)]).
  $
  The last term ($i = k+1$) of the first sum and the first term ($j = k$) of the second sum evaluate $phi$ on the same front face $[v_0, dots, v_k]$ and $psi$ on the same back face $[v_(k+1), dots, v_(k+l+1)]$, with opposite signs $(-1)^(k+1)$ and $(-1)^k$, so they cancel. The remaining terms ($0 <= i <= k$ from the first sum and $k+1 <= j <= k+l+1$ from the second) are precisely
  $
    sum_(i=0)^(k+l+1) (-1)^i (phi smile psi) (sigma | [v_0, dots, hat(v)_i, dots, v_(k+l+1)]) = (delta (phi smile psi))(sigma),
  $
  proving the Leibniz formula.

  If $delta phi = 0$ and $delta psi = 0$, then $delta (phi smile psi) = 0 smile psi + (-1)^k phi smile 0 = 0$, so products of cocycles are cocycles. Moreover, when $phi in Z^k$ and $psi in Z^l$ are cocycles (so $delta phi = 0$ and $delta psi = 0$), applying the Leibniz rule to $eta smile psi$ ($eta in C^(k-1)$) and $phi smile zeta$ ($zeta in C^(l-1)$) gives
  $
    delta (eta smile psi) &= delta eta smile psi + (-1)^(k-1) eta smile delta psi = delta eta smile psi, \
    delta (phi smile zeta) &= delta phi smile zeta + (-1)^k phi smile delta zeta = (-1)^k (phi smile delta zeta);
  $
  hence
  $
    (phi + delta eta) smile psi &= phi smile psi + delta (eta smile psi), \
    phi smile (psi + delta zeta) &= phi smile psi + (-1)^k delta (phi smile zeta),
  $
  so the cohomology class $[phi] smile [psi] = [phi smile psi]$ is well defined.
]

#theorem("Cohomology ring")[
  For a commutative ring $R$ with identity, $H^* (X; R) = plus.o_n H^n (X; R)$ with $smile$ is an associative graded ring with
  identity in $H^0$, graded commutative: $alpha smile beta = (-1)^(k l) beta smile alpha$ for $alpha in H^k$, $beta in H^l$
  (Hatcher Theorem 3.11, relative case included), and $f^*$ is a ring homomorphism. The ring is finer than the groups:
  $H^* (S^1 times S^1) tilde.equiv Lambda_ZZ [alpha, beta]$, whereas $S^1 or S^1 or S^2$ has the same groups and every product of two positive-degree classes is zero.
] <co4-xa-thm-cohomology-ring>

#proof-sketch[
  Associativity and the unit ($1 in H^0$ sending every $0$-simplex to $1_R$) are immediate from the cochain formula, as is $f^* (alpha smile beta) = f^* (alpha) smile f^* (beta)$. Graded commutativity is not immediate on the cochain level: the signed vertex reversal $sigma |-> (-1)^(n(n+1)/2) sigma^"rev"$ in degree $n$ is chain-homotopic to the identity. Here $sigma^"rev"$ is $sigma$ with the vertices reversed. Reversal exchanges the front and back faces, and the ratio of the signs in degrees $k+l$, $k$, and $l$ gives $(-1)^(k l)$. Hatcher #("\u{00A7}")3.2 (The Cohomology Ring) establishes graded commutativity and derives the K#("\u{00FC}")nneth formula for products.
]

Singular cochains restrict to cochains on the $Delta$-complex, compatibly with the cup
formula because its front and back face maps preserve the simplicial subcomplex. For any
coefficient group, restriction induces an isomorphism on cohomology: the quotient of
singular chains by simplicial chains is degreewise free and acyclic by the comparison
theorem. It is therefore contractible, by splitting the short exact sequences with free
cycle groups. Dualizing the degreewise split sequence then gives the cohomology
comparison isomorphism.

#example([Cup product separates the torus $T^2$ from $S^1 or S^1 or S^2$])[
  Endow $T^2$ with the two-triangle $Delta$-complex of @co4-u2-ex-torus on the unit square.
  Orient horizontal edges $a$ to the right and vertical edges $b$ upward, and let $c$ run
  from $(0,0)$ to $(1,1)$. The vertex orders $T_1 = [(0,0), (1,0), (1,1)]$ and
  $T_2 = [(0,0), (0,1), (1,1)]$ agree with these edge parametrizations. Both simplices
  have boundary $a + b - c$, giving the $2$-cycle $T_1 - T_2$. Define $1$-cochains
  $alpha, beta$ on edges by
  $
    alpha (a) = 1, quad alpha (b) = 0, quad alpha (c) = 1; quad
    beta (a) = 0, quad beta (b) = 1, quad beta (c) = 1.
  $
  Both vanish on $a + b - c$, so $delta alpha = delta beta = 0$. Evaluating the front
  and back edges on $T_1$ (edges $a$, then $b$) and $T_2$ (edges $b$, then $a$) gives
  $
    (alpha smile beta)(T_1 - T_2) &= alpha (a) beta (b) - alpha (b) beta (a) = 1, \
    (beta smile alpha)(T_1 - T_2) &= beta (a) alpha (b) - beta (b) alpha (a) = -1.
  $
  Thus $alpha smile beta = -(beta smile alpha) != 0$ in $H^2 (T^2; ZZ)$. On $Y = S^1 or S^1 or S^2$, every $1$-class pulls back from $S^1 or S^1$ (which has $H^2 = 0$), so all cup products of $1$-classes vanish despite $H^* (Y; ZZ) tilde.equiv (ZZ, ZZ^2, ZZ, 0, dots) tilde.equiv H^* (T^2; ZZ)$.
] <co4-u2-ex-cup-torus>

== Computing the circle and the torus <co4-u2-sec-computations>

For a finite $Delta$-complex the definitions become an algorithm: write the boundary
operators as integer matrices in the bases of simplices and compute kernels and
images over $ZZ$.

*Proof strategy.* Represent the two-vertex circle explicitly in degrees $0$ and $1$, write $partial_1 (a e + b f) = (a + b)(v_1 - v_0)$ as a $2 times 2$ integer matrix, and identify $ker partial_1$ and $op("im") partial_1$ directly.

#theorem("The homology of the circle")[
  Model $S^1$ as the $Delta$-complex with vertices $v_0, v_1$ and edges $e, f$, both
  from $v_0$ to $v_1$. Then $H_0 (S^1) tilde.equiv ZZ$, $H_1 (S^1) tilde.equiv ZZ$ and $H_n (S^1) = 0$
  for $n >= 2$.
] <co4-u2-thm-circle>

#proof[
  Compute in the simplicial chain complex and use the simplicial--singular comparison.
  Here $C_0 = ZZ v_0 plus.o ZZ v_1$, $C_1 = ZZ e plus.o ZZ f$ and $C_n = 0$ for $n >= 2$, so
  $partial_0 = 0$ and $partial_n = 0$ for $n >= 2$. The only nonzero boundary is
  $ partial_1 (a e + b f) = (a + b)(v_1 - v_0) . $
  Hence $Z_1 = ker partial_1 = ZZ (e - f) tilde.equiv ZZ$ and $B_1 = im partial_2 = 0$, so
  $H_1 tilde.equiv ZZ$. For degree zero, $Z_0 = C_0$ and $B_0 = ZZ (v_1 - v_0)$, and
  $C_0 -> ZZ$, $a v_0 + b v_1 |-> a + b$, is surjective with kernel $ZZ (v_1 - v_0)$, so
  $H_0 tilde.equiv ZZ$. Since $C_n = 0$ for $n >= 2$, $H_n = 0$ there. With the one-vertex model
  of @co4-u2-ex-simplicial-chains instead, $partial_1 e = v - v = 0$ and $H_1 = C_1 tilde.equiv ZZ$; the two-vertex model is used
  because it exhibits a nonzero boundary matrix.
]

#example("The homology of the torus")[
  Model $T^2$ as a square with opposite edges identified, all four corners becoming
  one vertex $v$. Cutting along a diagonal leaves two triangles and three edges, so
  $T^2$ has one vertex $v$ and three edges: $a$ points right, $b$ points up, and $c$
  points along the diagonal from $(0,0)$ to $(1,1)$. Give the triangles the vertex orders
  $T_1 = [(0,0), (1,0), (1,1)]$ and $T_2 = [(0,0), (0,1), (1,1)]$, so their
  face maps agree with the edge parametrizations under the quotient. Then
  $ partial_2 T_1 = partial_2 T_2 = a + b - c , quad partial_1 a = partial_1 b = partial_1 c = 0 , $
  the last because every edge is a loop at $v$; thus the simplicial chain groups are
  $C_2^Delta = ZZ^2$, $C_1^Delta = ZZ^3$, $C_0^Delta = ZZ$, and $C_n^Delta = 0$ for $n >= 3$.
  In the bases $(T_1, T_2)$ and $(a, b, c)$,
  $ partial_2 = mat(1, 1; 1, 1; -1, -1) , $
  whose columns coincide, so $Z_2 = ZZ (T_1 - T_2) tilde.equiv ZZ$ and $B_2 = 0$; hence,
  by the simplicial--singular comparison,
  $H_2 (T^2) tilde.equiv ZZ$. The image is $B_1 = ZZ (a + b - c) tilde.equiv ZZ$, while $Z_1 = C_1 tilde.equiv ZZ^3$
  because $partial_1 = 0$. The map $ZZ^3 -> ZZ^2$, $(x,y,z) |-> (x + z, y + z)$, is surjective
  with kernel exactly $ZZ (1,1,-1)$, so $H_1 (T^2) tilde.equiv ZZ^3 \/ ZZ (a + b - c) tilde.equiv ZZ^2$.
  Finally $H_0 = C_0 \/ B_0 = ZZ$ and $H_n = 0$ for $n >= 3$, so
  $ H_* (T^2) = (ZZ, ZZ^2, ZZ, 0, dots) , $
  with homology ranks $1, 2, 1$, whose alternating sum $1 - 2 + 1 = 0$ equals
  the alternating sum $1 - 3 + 2$ of the simplicial chain ranks, the Euler characteristic.
] <co4-u2-ex-torus>

The homology of a product space $X times Y$ splits systematically from the homologies of its two factors, up to a torsion correction term.

#theorem("Kunneth formula for a product")[
  For spaces $X$ and $Y$, there is a natural short exact sequence
  $0 -> plus.o_(p+q=n) (H_p (X; ZZ) times.o H_q (Y; ZZ)) -> H_n (X times Y; ZZ) -> plus.o_(p+q=n-1) op("Tor")_1^ZZ (H_p (X; ZZ), H_q (Y; ZZ)) -> 0.$
  It splits as abelian groups, but not naturally.
] <co4-u2-thm-kunneth>

#proof-sketch[
  The Eilenberg--Zilber equivalence identifies the singular chains of $X times Y$, up to chain homotopy, with the total complex of the double complex $C_p (X; ZZ) times.o C_q (Y; ZZ)$ (see Hatcher #("\u{00A7}")3.B, The General K#("\u{00FC}")nneth Formula, and #note-ref(<co4-xb-sec-bicomplex>, [Extended Note 3's double-complex framework])). The algebraic K#("\u{00FC}")nneth argument for this tensor product of free chain complexes gives the tensor term and the preceding-degree $op("Tor")_1$ term; its splitting is noncanonical.
]

#example([Applying the K#("\u{00FC}")nneth formula to $T^2 = S^1 times S^1$ and torsion products])[
  Because $H_p (S^1; ZZ)$ is free abelian for every $p$ ($ZZ$ in degrees $0, 1$ and $0$ otherwise), all $op("Tor")_1^ZZ$ terms vanish, so @co4-u2-thm-kunneth gives $H_n (S^1 times S^1; ZZ) tilde.equiv plus.o_(p+q=n) H_p (S^1) times.o H_q (S^1)$, reproducing $H_0 tilde.equiv ZZ$, $H_1 tilde.equiv ZZ plus.o ZZ tilde.equiv ZZ^2$, and $H_2 tilde.equiv ZZ times.o ZZ tilde.equiv ZZ$ from @co4-u2-ex-torus. By contrast, for $op("RP")^2$ ($H_* = (ZZ, ZZ \/ 2 ZZ, 0, dots)$), the product $op("RP")^2 times op("RP")^2$ has $op("Tor")_1^ZZ (ZZ \/ 2 ZZ, ZZ \/ 2 ZZ) tilde.equiv ZZ \/ 2 ZZ$ (@co4-u3-ex-tor) appearing in $H_3 (op("RP")^2 times op("RP")^2; ZZ)$ even though both $H_3 (op("RP")^2)$ and $(H_* times.o H_*)_3$ vanish.
] <co4-u2-ex-kunneth-torus>

Both answers agree with @co4-unit-topology, since $pi_1 (T^2) tilde.equiv ZZ^2$ and
$pi_1 (S^1) tilde.equiv ZZ$ are abelian (@co4-u2-sec-connections). Torsion would appear as an
elementary divisor $d > 1$ in the Smith normal form of a boundary matrix, contributing
$ZZ \/ d ZZ$; neither $S^1$ nor $T^2$ has one, which is why both homologies are free.

== What homology remembers <co4-u2-sec-formal>

The construction is a composite of functors. On objects $C_*$ assigns the singular
chain complex, on morphisms the chain map $C_* (f)$ of
@co4-u2-thm-functoriality, so $C_* : upright("Top") -> upright("Ch")_(>= 0) (upright("Ab"))$
is a functor; $H_n$ is its composite with "homology in degree $n$", and the functor
laws for $H_n$ were proved in @co4-u2-thm-functoriality. The connecting maps of
@co4-u2-thm-les-pair are natural in maps of pairs, so every map $(X, A) -> (Y, B)$
induces a commuting morphism of long exact sequences.

+ _Torsion is invisible to ranks._ Betti numbers lose the summand $ZZ \/ 2 ZZ$ that
  separates the projective plane from a point in degree $1$: Hatcher #("\u{00A7}")2.2 computes
  $H_* (RR P^2) = (ZZ, ZZ \/ 2 ZZ, 0)$, and @co4-u2-exer-torsion produces such a summand.
+ _Splittings are not functorial._ The sequence of @co4-u2-def-relative splits in each
  degree, since the relative chain groups are free, but the splitting maps need not be
  chain maps, and the homology sequence need not split: for $(D^2, S^1)$ the connecting map
  $H_2 (D^2, S^1) -> H_1 (S^1)$ is an isomorphism, so $H_* (D^2)$ is far from
  $H_* (S^1) plus.o H_* (D^2, S^1)$.
+ _Homology is not a complete invariant._ The torus and $S^1 or S^1 or S^2$ have
  isomorphic homology, by @co4-u2-ex-torus and Mayer--Vietoris for the wedge, but their
  fundamental groups $ZZ^2$ and the free group of rank two are not isomorphic
  (@co4-unit-topology), so the spaces are not homotopy equivalent; @co4-u2-ex-cup-torus separates them cohomologically as well. By contrast, the homological Whitehead theorem
  says that a map between simply connected CW complexes inducing isomorphisms on all
  homology groups is a homotopy equivalence (Hatcher #("\u{00A7}")4.2). It requires an actual
  map inducing the isomorphisms, not just an abstract isomorphism of the graded groups.
+ _Basepoints and non-abelian information disappear_: $H_n$ needs no basepoint and $H_1$
  is abelian, so $pi_1$ is seen only through its abelianization.

== Connections <co4-u2-sec-connections>

_Chapter 3._ For a path-connected based space $(X, x_0)$ a loop is a singular $1$-simplex
with equal endpoints, hence a cycle, so there is a map $h : pi_1 (X, x_0) -> H_1 (X)$.
The Hurewicz theorem in degree one states that $h$ is surjective with kernel the
commutator subgroup, hence $H_1 (X) tilde.equiv pi_1 (X, x_0)^"ab"$; the proof (Hatcher #("\u{00A7}")2.A) uses
@co4-u2-thm-h0 and homotopy invariance. This explains both the agreement of
@co4-u2-sec-computations with @co4-unit-topology and the failure in
@co4-u2-sec-formal to separate the torus from the wedge: $H_1$ abelianizes. For
$n >= 2$ connectivity is needed, and $(n-1)$-connected $X$ has
$pi_n (X) tilde.equiv H_n (X)$ (Hatcher #("\u{00A7}")4.2).

_Chapter 5._ Everything after the chain-complex definition is algebra, developed in
#part-ref(<co4-unit-homalg>, [Part V's homological-algebra chapter]) in abelian categories; its snake lemma constructs the connecting map
of @co4-u2-thm-les-pair and proves exactness at all spots at once.

_Part IX._ #part-ref(<co4-unit-connections>, [Part IX Chapter 9, "Connecting the Structures: Comparison and Formalization"]) places homology beside homotopy groups, cohomology and
differential forms (the de Rham comparison). The axiomatic reading of this chapter --- functors on pairs with the
long exact sequence, excision, homotopy invariance and the dimension axiom ---
characterizes the theory on finite CW pairs and is stated in Hatcher #("\u{00A7}")2.3.

Returning to our opening problem, singular homology resolves the blind spots of $pi_1$: it is basepoint-free, computes $H_2 (S^2) tilde.equiv ZZ != 0 = H_2 (S^3)$ via Mayer--Vietoris, reduces $Delta$-complex spaces to explicit integer boundary matrices, and---once dualized to singular cochains---supplies the graded-commutative cup product ring separating $T^2$ from $S^1 or S^1 or S^2$.

#key-idea[
  *Singular homology* turns any space $X$ into a chain complex $C_* (X)$ with $partial^2 = 0$ and abelian invariants $H_n (X) = Z_n \/ B_n$ satisfying five core properties: functoriality, homotopy invariance via the prism chain homotopy, normalization on a point ($H_0 tilde.equiv ZZ$, $H_(>0) = 0$), integer-matrix computation on finite $Delta$-complexes, and long exact sequences for pairs and Mayer--Vietoris open covers. Dualizing yields singular *cohomology* $H^n (X; R)$ with the graded-commutative cup product $smile$, while Chapter 5 extracts the purely algebraic machinery behind exact sequences and $op("Tor")_1$.
]

== Exercises <co4-u2-sec-exercises>

#exercise("Chains of the boundary of a triangle")[
  *(foundational)* Let $K$ be the $Delta$-complex whose simplices are the proper faces
  of a $2$-simplex: vertices $v_0, v_1, v_2$ and edges $e_(01), e_(02), e_(12)$, with no
  $2$-simplices. (a) Write down $C_0 (K)$, $C_1 (K)$ and the matrix of $partial_1$ in the
  bases $(e_(01), e_(02), e_(12))$ and $(v_0, v_1, v_2)$. (b) Show that
  $a e_(01) + b e_(02) + c e_(12)$ is a cycle exactly when $a = c = -b$. (c) Compute
  $H_0 (K)$ and $H_1 (K)$, and compare with @co4-u2-thm-circle, noting that $K$ is
  homeomorphic to $S^1$.
] <co4-u2-exer-boundary-triangle>

#exercise("Retracts, homotopy equivalences and the disk")[
  Let $i : A -> X$ be an inclusion with a retraction $r : X -> A$, so
  $r compose i = "id"_A$. (a) Show that $H_n (i)$ is injective and that
  $H_n (X) tilde.equiv H_n (A) plus.o ker H_n (r)$. (b) Show that a homotopy equivalence induces
  isomorphisms $H_n (f)$, and identify the inverse. (c) Deduce $H_0 (D^k) tilde.equiv ZZ$,
  $H_n (D^k) = 0$ for $n > 0$, and the same for $RR^k$. (d) Show that $S^1$ is not a
  retract of $D^2$.
] <co4-u2-exer-retract>

#exercise("A chain complex with torsion")[
  Let $C$ have $C_2 = ZZ$ generated by $sigma$, $C_1 = ZZ$ generated by $a$, $C_0 = ZZ$
  generated by $v$, all other groups zero, with $partial_2 sigma = 2 a$,
  $partial_1 a = 0$ and $partial_0 v = 0$. (a) Verify $partial^2 = 0$. (b) Compute
  $Z_n$, $B_n$ and $H_n$ for all $n$. (c) Explain why the free rank of $H_1$ is zero
  although $C_1$ has rank one, and what a reader recording only free ranks would miss.
  (d) Replace $2$ by $3$ and compute again; which elementary divisor of the matrix of
  $partial_2$ produces the torsion summand?
] <co4-u2-exer-torsion>

#exercise("Spheres by Mayer\u{2013}Vietoris")[
  Let $n >= 1$ and let $A, B subset.eq S^n$ be the complements of the two poles.
  (a) Show that $A$ and $B$ are open and contractible and that $A inter B tilde.eq S^(n-1)$.
  (b) Using @co4-u2-thm-mayer-vietoris and the case $S^0$, prove by induction that
  $H_0 (S^n) tilde.equiv ZZ$, $H_n (S^n) tilde.equiv ZZ$ and $H_k (S^n) = 0$ for $0 < k < n$. (c) Check
  that $n = 1$ reproduces @co4-u2-thm-circle, and compute the reduced groups.
] <co4-u2-exer-spheres>

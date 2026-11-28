#import "/notes/common/template.typ": (
  definition,
  example,
  exercise,
  key-idea,
  lemma,
  prerequisites,
  proof,
  proposition,
  recall,
  reference-note,
  remark,
  theorem,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/10-algebraic-geometry/lib.typ": reading-guide

= Tensor Products, Exactness, and Flatness <ag-unit-tensor>

Given an algebraic object defined over $RR$, such as $RR[x] slash (x^2 + 1)$, we often want to change scalars to
$CC$ and obtain $CC[x] slash (x^2 + 1) tilde.equiv CC times CC$. Similarly, given an abelian group or $R$-module
$M$, we want to reduce its relations modulo $2$ or invert a prime $p$ via $S^(-1)R$. Direct sums preserve every
linear equation without mixing coefficients, so they cannot perform scalar extension or base change; we need an
operation $M times.o_R N$ that turns bilinear multiplication $(r, m) |-> r m$ into a universal module construction.

Yet tensoring can behave violently when modules have torsion: reducing $ZZ slash 3 ZZ$ modulo $2$ collapses it to
$0$, and the injective doubling map $ZZ arrow.hook ZZ$ ($x |-> 2 x$) becomes the zero map once we tensor with
$ZZ slash 2 ZZ$. What exactness property always holds for $- times.o_R N$, what characterizes the modules $F$ for
which tensoring preserves injections as well as surjections, and why does every localization $S^(-1)R$ pass this
test unconditionally? Throughout this chapter, rings are commutative and unital and modules are unital $R$-modules,
so no left/right distinction is required in tensor products.

#prerequisites[
  - *Formal Part IV Core:* Modules, submodules, quotients, linear maps, and the balanced bilinear construction of
    tensor products $M times.o_R N$, from #part-ref(<co3-unit-modules>, [Part IV, Chapter 3]) and
    #part-ref(<co3-def-tensor-product>, [the tensor-product universal property]).
  - *Formal Part V Core:* Exact sequences and right-exactness of tensor products, from
    #part-ref(<co4-u3-prop-tensor-right-exact>, [Part V, Chapter 5]).
  - *Formal Part X Core:* Localization $S^(-1)R$ and its universal property (@ag-c2-def-localization,
    @ag-c2-thm-localization-universal).
  - *Informal intuition (for motivation only):* Bilinear forms and extending scalars from $RR$ to $CC$ in linear
    algebra.
]

#reading-guide((
  (
    [Tensor products and right-exactness],
    [Stacks Project, Ch. 10, #("\u{00A7}")12; #("\u{00A7}")14 on base change is further reading (chapter tag 00AO; version ed88ff78, 2026-07-14)],
    [#("\u{00A7}")#("\u{00A7}")1--2],
  ),
  (
    [Flatness and localization],
    [Stacks Project, Ch. 10, #("\u{00A7}")39 (chapter tag 00AO; version ed88ff78, 2026-07-14)],
    [#("\u{00A7}")3],
  ),
))

== Balanced Bilinear Maps and Tensor Products <ag-c4-sec-tensor>

A map $b : M times N -> P$ is $R$-bilinear if it is additive in each variable and satisfies
$b(r m, n) = r b(m, n) = b(m, r n)$ for all $r in R$, $m in M$, and $n in N$. Rather than building generators and
relations from scratch each time, we recall the universal object classifying all $R$-bilinear maps out of
$M times N$.

#recall("Tensor products and their universal property")[
  By #part-ref(<co3-def-tensor-product>, [Part IV, Chapter 3]), the tensor product $M times.o_R N$ comes equipped
  with a canonical $R$-bilinear map $(m, n) |-> m times.o n$ such that every $R$-bilinear map $b : M times N -> P$
  factors uniquely as $b(m, n) = tilde(b)(m times.o n)$ for an $R$-linear map $tilde(b) : M times.o_R N -> P$.
]

#remark("Tensor products and base change")[
  Pure tensors $m times.o n$ generate $M times.o_R N$ as an $R$-module, and satisfy the balancing rules
  $
    (m_1 + m_2) times.o n &= m_1 times.o n + m_2 times.o n, \
    m times.o (n_1 + n_2) &= m times.o n_1 + m times.o n_2, \
    (r m) times.o n &= r (m times.o n) = m times.o (r n).
  $
  Using the universal property to match
  $R$-bilinear maps shows $R times.o_R M tilde.equiv M$ via $r times.o m |-> r m$, and when $R -> S$ is a ring
  map, $S times.o_R M$ carries an $S$-module structure extending scalars from $R$ to $S$.
] <ag-c4-def-tensor>

Two concrete computations reveal both how base change works and why torsion kills tensor products.

#example("Scalar extension and a tensor product that vanishes")[
  + *Extending scalars from $RR$ to $CC$:* For the $RR$-algebra $A = RR[x] slash (x^2 + 1)$, the $RR$-bilinear
    map $CC times A -> CC[x] slash (x^2 + 1)$ sending $(z, overline(f)) |-> z overline(f)$ induces an
    isomorphism $CC times.o_(RR) A tilde.equiv CC[x] slash (x^2 + 1) tilde.equiv CC times CC$, splitting the
    single point of $upright("Spec")(A)$ into two points $x = plus.minus i$ over $CC$.
  + *Torsion collapse:* Consider $(ZZ slash 2 ZZ) times.o_(ZZ) (ZZ slash 3 ZZ)$. In this tensor product, any pure
    tensor satisfies
    $ a times.o b = (3 - 2)(a times.o b) = (3 a) times.o b - a times.o (2 b) = (a times.o 3 b) - (2 a times.o b) = 0, $
    because $3 b = 0$ in $ZZ slash 3 ZZ$ and $2 a = 0$ in $ZZ slash 2 ZZ$. Hence
    $(ZZ slash 2 ZZ) times.o_(ZZ) (ZZ slash 3 ZZ) = 0$. More generally, tensoring
    $ZZ ->^n ZZ -> ZZ slash n ZZ -> 0$ with any $M$ gives $(ZZ slash n ZZ) times.o_(ZZ) M tilde.equiv M slash n M$.
] <ag-c4-ex-vanishing>

== Right-Exactness of Tensor Product <ag-c4-sec-right-exact>

To understand $(R slash I) times.o_R M tilde.equiv M slash I M$ systematically, we examine how $- times.o_R N$
acts on a *short exact sequence* $0 -> U ->^f V ->^g W -> 0$ (meaning $f$ is injective, $op("im")(f) = ker(g)$,
and $g$ is surjective). Right-exactness guarantees that surjections and cokernels always survive.

#recall("Right-exactness of tensor products")[
  From #part-ref(<co4-u3-prop-tensor-right-exact>, [Part V, Chapter 5]), if $U ->^f V ->^g W -> 0$ is an exact
  sequence of $R$-modules and $N$ is any $R$-module, then the induced sequence
  $ U times.o_R N ->^(f times.o 1_N) V times.o_R N ->^(g times.o 1_N) W times.o_R N -> 0 $
  is exact.
]

#remark("Why right-exactness is formal")[
  Because $g times.o 1_N$ is clearly surjective on pure tensors and $(g compose f) times.o 1_N = 0$, the
  essence of #part-ref(<co4-u3-prop-tensor-right-exact>, [right-exactness]) is that the induced map from
  $(V times.o_R N) slash op("im")(f times.o 1_N)$ to $W times.o_R N$ has an inverse built directly from the
  universal property of $W times.o_R N$---requiring no hypotheses on $N$. Applied to $I -> R -> R slash I -> 0$,
  this immediately yields $(R slash I) times.o_R M tilde.equiv M slash I M$.
] <ag-c4-thm-right-exact>

However, right-exactness stops abruptly at the left end: tensoring an injection $0 -> U ->^f V$ need not
remain injective.

#remark("What right-exactness does not say")[
  Tensoring need not preserve injections. For example, take the short exact sequence whose first map is
  multiplication by $2$,
  $ 0 -> ZZ ->^(times 2) ZZ -> ZZ slash 2 ZZ -> 0, $
  and tensor with $N = ZZ slash 2 ZZ$. Using $(ZZ slash 2 ZZ) times.o_(ZZ) ZZ tilde.equiv ZZ slash 2 ZZ$ and
  $(ZZ slash 2 ZZ) times.o_(ZZ) (ZZ slash 2 ZZ) tilde.equiv ZZ slash 2 ZZ$, we obtain
  $ 0 -> ZZ slash 2 ZZ ->^(times 2 = 0) ZZ slash 2 ZZ ->^(op("id")) ZZ slash 2 ZZ -> 0. $
  The map $dot 2$ on $ZZ slash 2 ZZ$ is identically zero, so its kernel is all of $ZZ slash 2 ZZ != 0$: exactness
  breaks at the left-hand term. This disproves left-exactness for arbitrary tensor factors without contradicting
  right-exactness.
] <ag-c4-rem-not-left-exact>

== Flatness and Localization <ag-c4-sec-flatness>

Because right-exactness is automatic, preserving all short exact sequences reduces to preserving every
injection. Flatness isolates the modules for which tensoring behaves like an exact functor.

#definition("Flat module")[
  An $R$-module $F$ is *flat* if for every injective $R$-linear map $u : U arrow.hook V$, the induced map
  $u times.o 1_F : U times.o_R F -> V times.o_R F$ is injective:
  $
    forall R"-modules" U, V, forall u : U -> V, \
    quad (u "injective" ==> u times.o 1_F : U times.o_R F -> V times.o_R F "is injective").
  $
  Equivalently, $- times.o_R F$ preserves all short exact sequences: right-exactness is automatic by
  #part-ref(<co4-u3-prop-tensor-right-exact>, [Part V, Chapter 5]), and flatness supplies injectivity at the
  left end.
] <ag-c4-def-flat>

Notice the quantifier in @ag-c4-def-flat: flatness asks for $u times.o 1_F$ to remain injective for *every*
injection $U arrow.hook V$. Thus checking flatness on a single map can refute flatness (as $ZZ ->^(times 2) ZZ$ did
for $ZZ slash 2 ZZ$), whereas proving flatness requires a general structural mechanism.

#example("Free modules are flat; torsion modules typically fail")[
  + Every free module $F tilde.equiv plus.o_(i in I) R$ is flat: tensoring commutes with arbitrary
    direct sums (by the universal property), so $u times.o 1_F$ is simply the direct sum of copies of $u$
    itself, which is injective whenever $u$ is.
  + As shown in the preceding @ag-c4-rem-not-left-exact, $ZZ slash 2 ZZ$ is *not* flat over $ZZ$. In general, if $r in R$ is a
    non-zero-divisor on $R$ (so $R ->^(times r) R$ is injective) yet kills some nonzero element $m in M$, then
    $M$ cannot be flat over $R$ because $r m = 0$ puts $1 times.o m != 0$ in the kernel of multiplication by $r$ tensored with $1_M$.
] <ag-c4-ex-flatness>

The fundamental source of flat modules in algebraic geometry is localization: inverting a multiplicative set
$S$ commutes with tensor products ($S^(-1)R times.o_R M tilde.equiv S^(-1)M$), and exactness of localization
can be checked directly on fractions without any Noetherian hypothesis.

#lemma("Tensoring with a localization")[
  For any multiplicative set $S subset.eq R$ ($1 in S$, $0 in.not S$) and any $R$-module $M$, where
  $S^(-1)M = (M times S) slash ~_S$ is the module of fractions $m slash s$ with $(m, s) ~_S (m', s')$ iff
  $u(s' m - s m') = 0$ for some $u in S$, the map
  $ Phi : S^(-1)R times.o_R M -> S^(-1)M, quad (r slash s) times.o m |-> (r m) slash s $
  is a natural $S^(-1)R$-module isomorphism.
] <ag-c4-lem-tensor-loc>

#proof[
  The assignment $(r slash s, m) |-> (r m) slash s$ is well-defined: if $u(s' r - s r') = 0$ for $u in S$, then
  $u(s' r m - s r' m) = 0$, so $(r m) slash s = (r' m) slash s'$ in $S^(-1)M$. It is clearly $R$-bilinear,
  inducing $Phi$. Conversely, define $Psi : S^(-1)M -> S^(-1)R times.o_R M$ by $Psi(m slash s) = (1 slash s) times.o m$.
  If $u(s' m - s m') = 0$, then in $S^(-1)R times.o_R M$ we have
  $
    (1 slash s) times.o m &= (u s' slash u s s') times.o m = (1 slash u s s') times.o (u s' m) \
    &= (1 slash u s s') times.o (u s m') = (1 slash s') times.o m',
  $
  so $Psi$ is well-defined. Checking $Phi(Psi(m slash s)) = m slash s$ and
  $Psi(Phi((r slash s) times.o m)) = (1 slash s) times.o (r m) = (r slash s) times.o m$ shows $Phi$ and $Psi$
  are inverse $S^(-1)R$-linear isomorphisms.
]

#proposition("Localizations are flat")[
  Let $S subset.eq R$ be a multiplicatively closed set with $1 in S$ and $0 in.not S$. Then $S^(-1)R$ is a flat
  $R$-module, and the functor $S^(-1)R times.o_R -$ is exact.
] <ag-c4-prop-localization-flat>

*Proof strategy.* By @ag-c4-lem-tensor-loc, tensoring a sequence $0 -> U ->^f V ->^g W -> 0$ with $S^(-1)R$
is naturally isomorphic to localizing each module at $S$. Exactness of $S^(-1)(-)$ then follows by chasing
annihilator witnesses $t in S$ on fractions.

#proof[
  Let $0 -> U ->^f V ->^g W -> 0$ be an exact sequence of $R$-modules. Under the natural isomorphism of
  @ag-c4-lem-tensor-loc, it suffices to show that $0 -> S^(-1)U ->^(S^(-1)f) S^(-1)V ->^(S^(-1)g) S^(-1)W -> 0$
  is exact.

  - *Injectivity at $S^(-1)U$:* If $f(u) slash s = 0$ in $S^(-1)V$, then $t f(u) = f(t u) = 0$ for some
    $t in S$. Injectivity of $f$ forces $t u = 0$, so $u slash s = 0$ in $S^(-1)U$.
  - *Exactness at $S^(-1)V$:* Since $g compose f = 0$, $(S^(-1)g) compose (S^(-1)f) = 0$. Conversely, if
    $g(v) slash s = 0$ in $S^(-1)W$, then $t g(v) = g(t v) = 0$ for some $t in S$. Exactness at $V$ gives
    $u in U$ with $f(u) = t v$, whence $v slash s = f(u) slash (t s) = (S^(-1)f)(u slash (t s))$.
  - *Surjectivity at $S^(-1)W$:* Every $w slash s in S^(-1)W$ lifts to $v slash s$ because $g$ is surjective.

  Thus $S^(-1)(-)$ preserves all short exact sequences, making $S^(-1)R$ flat over $R$.
]

#example("Geometric flatness of local rings vs. closed subschemes")[
  For any commutative ring $R$ and prime $p in upright("Spec")(R)$, the local ring $R_p$ is flat over $R$ by
  @ag-c4-prop-localization-flat$;$ in particular, the localization functor $M |-> M_p tilde.equiv R_p times.o_R M$
  on $R$-modules (which computes the stalk at $p$ of the module sheaf associated to $M$ on the affine scheme
  $upright("Spec")(R)$ in Chapter 7 and Extended Note 1) preserves exactness automatically. (For arbitrary
  sheaves of abelian groups on a general topological space, exactness of taking stalks instead rests on the
  exactness of filtered colimits.) By contrast, for $R = k[x, y]$, the quotient $R slash (x) tilde.equiv k[y]$ is
  *not* flat over $R$: multiplication by $x$ is injective on $R$, yet becomes $0$ upon tensoring with
  $R slash (x)$.
] <ag-c4-ex-geom-flat>

#key-idea[
  Tensoring $- times.o_R N$ implements base change and scalar extension, preserving surjections and cokernels
  unconditionally via right-exactness while potentially breaking injections when $N$ has torsion. Flat modules
  preserve injections as well; crucially, every localization $S^(-1)R$ (including every local ring $R_p$ and
  principal localization $R_f$) is flat over $R$, because $S^(-1)R times.o_R M tilde.equiv S^(-1)M$ reduces
  exactness to clearing denominators with witness factors $t in S$.
]

In @ag-unit-dimension, we apply module finiteness and tensor/localization techniques to integral ring
extensions, Krull dimension, and primary decomposition.

#reference-note[
  Tensor products, right-exactness, and flatness of localization follow Stacks Project, *Commutative Algebra*,
  Ch. 10, #("\u{00A7}")#("\u{00A7}")12, 14, 39 (tag `00AO`, version `ed88ff78`).
]

== Exercises <ag-c4-sec-exercises>

#exercise("\u{25C6} Tensor products from the universal property (foundational)")[
  Let $R$ be commutative and unital, and let $M,N,P$ be unital $R$-modules. Starting with a balanced bilinear
  map $b:M times N -> P$, construct the unique linear map $M times.o_R N -> P$ that it induces. Prove uniqueness
  by observing that pure tensors generate. Then show that the map $M times.o_R R -> M$ given by
  $m times.o r mapsto r m$ is an isomorphism.
] <ag-c4-ex-foundational>

#exercise("\u{25C6} Compute with a cyclic module")[
  Use the presentation of $ZZ slash 4 ZZ$ and right-exactness to compute
  $ZZ slash 4 ZZ times.o_(ZZ) ZZ slash 6 ZZ$. Identify the kernel and cokernel of the induced
  multiplication-by-$4$ map on $ZZ slash 6 ZZ$, and explain why only the cokernel is relevant to the tensor
  product.
] <ag-c4-ex-cyclic>

#exercise("The tensor product need not be left-exact")[
  Tensor the sequence whose first map is multiplication by $3$, $0 -> ZZ -> ZZ -> ZZ slash 3 ZZ -> 0$, with
  $ZZ slash 3 ZZ$. Write each induced map explicitly and identify the precise place exactness fails. Compare with
  the counterexample from the preceding remark.
] <ag-c4-ex-left-exact>

#exercise("Localization and exactness")[
  Let $S$ be a multiplicatively closed subset of a commutative ring $R$ with $1 in S$ and $0 in.not S$.
  For an exact sequence $U -> V -> W -> 0$, verify directly from fractions that
  $S^(-1)U -> S^(-1)V -> S^(-1)W -> 0$ is exact. In
  the injective case, state exactly where injectivity of $U -> V$ is used.
] <ag-c4-ex-localization>

#exercise("A flatness test")[
  Suppose $F$ is flat and $0 -> U -> V -> W -> 0$ is short exact. Prove that
  $0 -> U times.o_R F -> V times.o_R F -> W times.o_R F -> 0$ is exact. Give an example showing that
  right-exactness alone cannot replace flatness at the left end.
] <ag-c4-ex-flat-test>

#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note, solution, lean-source
#import "/notes/parts/06-real-analysis/lib.typ": reading-guide-3
#import "/notes/common/tables.typ": comparison-table
#import "/notes/common/lean.typ": lean-snippet

= Functional Analysis <co4-unit-functional>

In finite-dimensional linear algebra over $RR$ or $CC$, geometry and algebra move in
lockstep: every linear map between finite-dimensional vector spaces is automatically
continuous, closed bounded sets are compact (@co3-thm-heine-borel), every operator over
$CC$ has eigenvalues, and every subspace admits an orthogonal complement. The moment we
enter infinite-dimensional function spaces from Chapters 2 and 7---such as $C[0, 1]$ or
$L^2[0, 1]$---every one of those four assurances breaks down. Differentiation $f |-> f'$ sends
the bounded sequence $sin(n t)$ to functions of arbitrarily large norm; the closed unit ball
of $C[0, 1]$ fails compactness (@co3-ex-bounded-not-compact); the identity map from
$(C[0, 1], norm(dot)_infinity)$ to $(C[0, 1], norm(dot)_1)$ is a continuous bijection with
discontinuous inverse; and an injective bounded operator need not have eigenvalues.

How can we recover continuity, projections, dual functionals, and spectral decompositions
when finite dimension and unit-ball compactness are gone? This chapter identifies the exact
analytic replacements---completeness (via Baire category), inner-product geometry, and
compactness of operators rather than spaces---and proves the spectral radius formula
governing powers of matrices and bounded operators.

#prerequisites[
  - *Formal Part VI Core:* Real completeness and series (@ra-u01-def-complete,
    @ra-u01-thm-absolute, @ra-u01-ex-geometric); metric spaces, compactness, Heine--Borel,
    failure of unit-ball compactness in $C[0, 1]$, and completeness of $C(K)$
    (@ra-u02-def-metric, @co3-thm-heine-borel, @co3-ex-bounded-not-compact,
    @ra-u02-prop-ck-complete); and Lebesgue integration on intervals (@ra-u06-def-integral,
    @ra-u06-prop-signed-integral).
  - *Formal linear algebra:* Vector spaces, bases, dimension, dual spaces, eigenvalues, and
    upper-triangular form over $CC$ from Part IV (#part-ref(<co3-unit-modules>, [Part IV,
    Chapter 3]) and #part-ref(<co3-cor-triangular-algclosed>, [Part IV, Chapter 5])).
  - *Informal intuition (for motivation only):* Euclidean vectors, dot products, and
    differentiation/integration operators from calculus motivate definitions and are never
    relied upon inside Core proofs.
]

== Reading Guide

#reading-guide-3((
  ([Metric spaces, completeness, completion], [18.102 #("\u{00A7}")1.4], [@co4-u4-sec-normed]),
  ([Baire category theorem], [18.102 #("\u{00A7}")1.5], [@co4-u4-sec-baire]),
  ([Bounded linear operators and the operator norm], [18.102 #("\u{00A7}")2.1], [@co4-u4-sec-operators]),
  ([Hahn--Banach, real and complex forms], [18.102 #("\u{00A7}")2.2], [@co4-u4-sec-dual]),
  ([Uniform boundedness, open mapping, closed graph], [18.102 #("\u{00A7}")2.3], [@co4-u4-sec-baire]),
  ([Orthogonality and orthogonal projection], [18.102 #("\u{00A7}")5.1], [@co4-u4-sec-hilbert]),
  ([Riesz representation for Hilbert spaces], [18.102 #("\u{00A7}")5.2], [@co4-u4-sec-hilbert]),
  ([Bessel, Parseval, orthonormal bases], [18.102 #("\u{00A7}")5.3], [@co4-u4-sec-hilbert]),
  ([Spectrum, spectral radius, and compact operators], [18.102 #("\u{00A7}")6.1--6.3], [@co4-u4-sec-spectral]),
))

The Baire category theorem, the Hahn--Banach extension, the Hilbert projection and Riesz
theorems, the three Baire cornerstones, and the finite-dimensional spectral radius formula
are proved in full. The spectral theorem is proved through the existence of an eigenvector
and orthogonal extraction, with the final spanning selection attributed to 18.102 #("\u{00A7}")6.3,
and infinite-dimensional resolvent analyticity in @co4-u4-thm-spectral-radius is referenced
to 18.102 #("\u{00A7}")6.1 and @p5-note-operators.

== Normed Spaces, Banach Spaces, and the Finite-Dimensional Case <co4-u4-sec-normed>

Throughout, $K$ is $RR$ or $CC$ and vector spaces are over $K$.

#recall("Vector Spaces and Linear Maps")[
  From #part-ref(<co3-def-vector-space>, [Part IV, Chapter 3]), a $K$-vector space $X$
  supports vector addition and scalar multiplication, and a basis spans $X$ via unique
  finite linear combinations (#part-ref(<co3-def-basis>, [Part IV, Chapter 3])).
]

#definition("Normed space")[
  A _norm_ on a $K$-vector space $X$ is a map $norm(dot) : X -> [0, infinity)$ satisfying
  positive definiteness (N1), homogeneity (N2), and the triangle inequality (N3) for all
  $x, y in X$ and $lambda in K$:
  $
    "(N1)" quad &norm(x) = 0 <=> x = 0, \
    "(N2)" quad &norm(lambda x) = abs(lambda) norm(x), \
    "(N3)" quad &norm(x + y) <= norm(x) + norm(y).
  $
  The norm induces the translation-invariant metric $d(x, y) = norm(x - y)$. A _Banach
  space_ is a normed space complete in this metric (@ra-u01-def-cauchy):
  $
    forall (x_n)_(n in NN) subset.eq X, quad ((x_n) text("is Cauchy") ==> exists x in X, norm(x_n - x) -> 0).
  $
  The _closed unit ball_ is $B_X = {x in X | norm(x) <= 1}$.
] <co4-u4-def-norm>

All three norm axioms matter. Dropping (N1) leaves a _seminorm_ (for example,
$(integral_0^1 |f| dif x)$ on Lebesgue integrable functions *before* quotienting out
a.e.-zero functions, Chapter 9); replacing the exponent by $p = 1/2$ in $(|x_1|^(1/2) +
|x_2|^(1/2))^2$ on $RR^2$ preserves (N1) and (N2) yet violates the triangle inequality (N3)
on $e_1 = (1, 0)$ and $e_2 = (0, 1)$, where $norm(e_1 + e_2) = 4 > 1 + 1 = 2$. Two norms
$norm(dot)_1$ and $norm(dot)_2$ on $X$ are _equivalent_ when
$c norm(x)_1 <= norm(x)_2 <= C norm(x)_1$ for some constants $0 < c <= C$ and all $x in X$;
equivalent norms induce the exact same Cauchy sequences, convergent sequences, and open sets.

#example("Standard Banach and sequence spaces")[
  (a) $C[0, 1]$ with $norm(f)_infinity = sup_(t in [0, 1]) abs(f(t))$ is a Banach space by
  @ra-u02-prop-ck-complete: uniform convergence is convergence in $norm(dot)_infinity$.
  (b) For $1 <= p < infinity$,
  $
    ell^p = {x in K^NN | sum_(n=0)^infinity abs(x_n)^p < infinity},
    quad
    norm(x)_p = (sum_(n=0)^infinity abs(x_n)^p)^(1/p)
  $
  defines a Banach space (completeness is the counting-measure case of Riesz--Fischer,
  @ra-u07-thm-riesz-fischer); $ell^infinity$ with $norm(x)_infinity = sup_n abs(x_n)$ is
  Banach by uniform coordinatewise limits. (c) $c_0 = {x in ell^infinity | x_n -> 0}$ is a
  closed subspace of $ell^infinity$, hence Banach. (d) $C_c (RR)$, the continuous functions
  of compact support with the sup norm, is not complete; its completion is $C_0(RR)$, the
  continuous functions vanishing at infinity.
] <co4-u4-ex-standard-banach>

Why did finite-dimensional linear algebra never mention completeness or norm equivalence?
Because on finite-dimensional vector spaces, all norms agree up to constants and every
normed space is automatically complete.

#proposition("Finite-dimensional normed spaces")[
  Let $V$ be finite-dimensional over $K$. (a) Any two norms on $V$ are equivalent.
  (b) Every norm on $V$ is complete. (c) A finite-dimensional subspace of a normed space
  $X$ is closed in $X$.
] <co4-u4-prop-finite-dim>

#proof[
  Fix a basis $e_1, dots, e_n$ of $V$ (the case $n = 0$ is trivial), and write
  $x = sum_(i=1)^n a_i e_i$ with auxiliary Euclidean norm
  $norm(x)_2 = (sum_(i=1)^n abs(a_i)^2)^(1/2)$.

  (a) By transitivity of equivalence, it suffices to show any norm $norm(dot)$ on $V$ is
  equivalent to $norm(dot)_2$. With $C = (sum_(i=1)^n norm(e_i)^2)^(1/2)$, Cauchy--Schwarz
  gives
  $
    norm(x) <= sum_(i=1)^n abs(a_i) norm(e_i) <= C norm(x)_2.
  $
  Hence $|norm(x) - norm(y)| <= norm(x - y) <= C norm(x - y)_2$, so $a |-> norm(sum_i a_i e_i)$
  is continuous on $K^n$ (identifying $CC^n$ with $RR^(2n)$). Because the unit sphere
  $S = {a in K^n : norm(a)_2 = 1}$ is closed and bounded in $RR^n$ (or $RR^(2n)$), it is
  compact by @co3-thm-heine-borel, so $a |-> norm(sum_i a_i e_i)$ attains a minimum $m$ on
  $S$ (@co3-thm-extreme-value). Since $0 in.not S$, $m > 0$ by (N1). By homogeneity (N2),
  $norm(x) >= m norm(x)_2$ for all $x in V$.

  (b) A $norm(dot)$-Cauchy sequence is $norm(dot)_2$-Cauchy by (a), hence each coordinate
  sequence $(a_i^((k)))$ converges in $K$ by @ra-u01-thm-cauchy-criterion; the coordinate
  limit is the $norm(dot)$-limit by (a) again. (c) $V$ is complete for the restricted norm
  by (b), and any complete subset of a metric space is closed (limits of convergent
  sequences in $V$ remain in $V$).
]

Thus in finite dimensions the choice of norm is immaterial and completeness is automatic;
neither survives in infinite dimensions (@co4-u4-sec-counterexamples).

== Bounded Operators <co4-u4-sec-operators>

For linear maps between normed spaces, global boundedness on the unit ball replaces
pointwise $epsilon$-$delta$ checking.

#definition("Bounded operator and operator norm")[
  Let $X, Y$ be normed spaces. A linear map $T : X -> Y$ is _bounded_ when
  $
    exists C >= 0, forall x in X, quad norm(T x) <= C norm(x).
  $
  Its _operator norm_ is
  $
    norm(T) &= sup_(x != 0) norm(T x) / norm(x) \
            &= sup_(norm(x) <= 1) norm(T x) \
            &= inf{C >= 0 | norm(T x) <= C norm(x) "for all" x in X}.
  $
  The first supremum is taken to be $0$ when $X = {0}$.
  $B(X, Y)$ denotes the normed vector space of bounded linear maps $X -> Y$, and
  $B(X) = B(X, X)$.
] <co4-u4-def-bounded>

Checking the operator axioms for $norm(T)$ is direct, and for composition $S in B(Y, Z)$,
$T in B(X, Y)$, we have $norm(S T x) <= norm(S) norm(T x) <= norm(S) norm(T) norm(x)$, giving
the submultiplicative inequality $norm(S T) <= norm(S) norm(T)$---in particular
$norm(T^k) <= norm(T)^k$ for all $k >= 1$.

#example("Operator norm of a matrix and a shift")[
  + On $RR^2$ with the Euclidean norm, a diagonal operator $D(x_1, x_2) = (2 x_1, -5 x_2)$
    satisfies $norm(D x)_2 = sqrt(4 x_1^2 + 25 x_2^2) <= 5 norm(x)_2$ with equality on
    $e_2 = (0, 1)$, so $norm(D) = 5$.
  + On $ell^2$, the right shift $S(x_0, x_1, dots) = (0, x_0, x_1, dots)$ satisfies
    $norm(S x)_2 = norm(x)_2$ for every $x in ell^2$, so $norm(S) = 1$.
] <co4-u4-ex-op-norm-toy>

#theorem("Boundedness is continuity")[
  For a linear map $T : X -> Y$ between normed spaces, the following are equivalent:
  (i) $T$ is bounded; (ii) $T$ is continuous; (iii) $T$ is continuous at $0$.
] <co4-u4-thm-bounded-cont>

#proof[
  (i) $=>$ (ii): if $x_k -> x$, then $norm(T x_k - T x) = norm(T(x_k - x)) <=
  norm(T) norm(x_k - x) -> 0$, so $T$ is in fact uniformly continuous. (ii) $=>$ (iii) is
  immediate. (iii) $=>$ (i): by continuity at $0$, choose $delta > 0$ with
  $norm(T u) <= 1$ whenever $norm(u) <= delta$. For any nonzero $x in X$, put
  $u = delta x / norm(x)$; then $norm(u) = delta$, so $norm(T x) = (norm(x)/delta)
  norm(T u) <= (1/delta) norm(x)$.
]

Completeness of the target space transfers directly to the operator space $B(X, Y)$.

#proposition([$B(X, Y)$ is a Banach space])[
  If $X$ is a normed space and $Y$ is a Banach space, then $B(X, Y)$ equipped with the
  operator norm is a Banach space.
] <co4-u4-thm-BXY>

#proof[
  Let $(T_k)$ be Cauchy in $B(X, Y)$ and fix $x in X$. Since
  $norm(T_k x - T_m x) <= norm(T_k - T_m) norm(x)$, $(T_k x)$ is Cauchy in the Banach
  space $Y$ and converges to a point we call $T x in Y$. Passing to the limit in
  $T_k (alpha x + beta y) = alpha T_k x + beta T_k y$ shows $T$ is linear. Because Cauchy
  sequences are bounded, $M := sup_k norm(T_k) < infinity$, giving $norm(T x) = lim_k
  norm(T_k x) <= M norm(x)$, so $T in B(X, Y)$. Finally, given $epsilon > 0$, choose $N$
  with $norm(T_k - T_m) <= epsilon$ for $k, m >= N$. For any $x in X$ with $norm(x) <= 1$
  and any $k >= N$, letting $m -> infinity$ in $norm(T_k x - T_m x) <= epsilon$ gives
  $norm(T_k x - T x) <= epsilon$, whence $norm(T_k - T) <= epsilon$.
]

#example("Integration and differentiation")[
  On $C[0, 1]$ with $norm(dot)_infinity$, the integration operator
  $
    (T f)(x) = integral_0^x f(t) dif t
  $
  is bounded with $norm(T) = 1$, since $abs((T f)(x)) <= norm(f)_infinity$ and $f = 1$
  attains the bound. By contrast, differentiation $D f = f'$ on the subspace
  $C^1[0, 1] subset.eq C[0, 1]$ is unbounded: $f_n (t) = sin(n t)$ has
  $norm(f_n)_infinity <= 1$ while $norm(D f_n)_infinity = n$. The subspace $C^1[0, 1]$ is
  not complete under $norm(dot)_infinity$, and $D$ cannot extend continuously to $C[0, 1]$.
] <co4-u4-ex-integration>

#lean-source("/lean/RealAnalysis/FunctionalAnalysis.lean", "co4-normed")
#lean-snippet("/lean/RealAnalysis/FunctionalAnalysis.lean", "co4-normed")

The Lean region `co4-normed` formalizes the operator-norm characterization behind
@co4-u4-def-bounded and @co4-u4-thm-bounded-cont (`ContinuousLinearMap.opNorm_le_bound`,
`le_opNorm`, and submultiplicativity `opNorm_comp_le`); in mathlib, continuity is baked
into `ContinuousLinearMap`, so the bounded-iff-continuous equivalence sits upstream of
this snippet.

== Hilbert Spaces: Projection and Representation <co4-u4-sec-hilbert>

In a general Banach space, closest-point projections onto closed subspaces need not exist
or be unique. Adding an inner product restores angles, orthogonality, and the
parallelogram law---converting distance minimization into a complete geometric toolkit.

#definition("Inner product and Hilbert space")[
  An _inner product_ on a complex vector space $H$ is a map
  $lr(chevron.l dot.c, dot.c chevron.r) : H times H -> CC$ that is linear in the first
  variable, conjugate-symmetric, and positive definite for all $x, y, z in H$ and
  $alpha, beta in CC$:
  $
    lr(chevron.l alpha x + beta y, z chevron.r) &= alpha lr(chevron.l x, z chevron.r) + beta lr(chevron.l y, z chevron.r), \
    lr(chevron.l x, y chevron.r) &= overline(lr(chevron.l y, x chevron.r)), \
    lr(chevron.l x, x chevron.r) >= 0 &quad text("with") quad (lr(chevron.l x, x chevron.r) = 0 <=> x = 0).
  $
  It induces the norm $norm(x) = sqrt(lr(chevron.l x, x chevron.r))$; a _Hilbert space_ is an
  inner product space complete for this norm. The real case replaces $CC$ by $RR$ and drops
  complex conjugation. Vectors are _orthogonal_ ($x perp y$) when $lr(chevron.l x, y chevron.r) = 0$,
  and
  $
    M^perp = {x in H | forall m in M, lr(chevron.l x, m chevron.r) = 0}.
  $
] <co4-u4-def-inner>

#example("Finite-dimensional and infinite-dimensional Hilbert spaces")[
  + $CC^n$ with $lr(chevron.l x, y chevron.r) = sum_(j=1)^n x_j overline(y_j)$ is a Hilbert
    space.
  + $ell^2(CC)$ with $lr(chevron.l x, y chevron.r) = sum_(n=0)^infinity x_n overline(y_n)$
    and $L^2([0, 1])$ (with $lr(chevron.l f, g chevron.r) = integral_0^1 f(t) overline(g(t))
    dif t$, analyzed in Chapter 9) are infinite-dimensional Hilbert spaces.
] <co4-u4-ex-hilbert-toy>

#lemma("Cauchy\u{2013}Schwarz and the parallelogram law")[
  In an inner product space, $abs(lr(chevron.l x, y chevron.r)) <= norm(x) norm(y)$ with
  equality iff $x$ and $y$ are linearly dependent, and the parallelogram law states
  $
    norm(x + y)^2 + norm(x - y)^2 = 2 norm(x)^2 + 2 norm(y)^2.
  $
] <co4-u4-lem-cs>

#proof[
  If $y = 0$, both sides vanish and $x, y$ are dependent. For $y != 0$ put
  $c = lr(chevron.l x, y chevron.r) / norm(y)^2$. Expanding the norm squared of $x - c y$
  gives
  $
    0 <= norm(x - c y)^2 = norm(x)^2 - abs(lr(chevron.l x, y chevron.r))^2 / norm(y)^2,
  $
  which yields Cauchy--Schwarz, with equality iff $x = c y$. Expanding
  $norm(x plus.minus y)^2 = norm(x)^2 plus.minus 2 Re lr(chevron.l x, y chevron.r) +
  norm(y)^2$ and adding proves the parallelogram law (which also guarantees the triangle
  inequality for $norm(dot)$ via Cauchy--Schwarz).
]

*Proof strategy.* To find the closest point $y in C$ to $x$, take a minimizing sequence
$(y_k)$ in $C$ with $norm(x - y_k) -> d = op("dist")(x, C)$. Because $(y_k + y_l)/2 in C$
lies at distance at least $d$ from $x$, the parallelogram law applied to $x - y_k$ and
$x - y_l$ forces $norm(y_k - y_l)^2 -> 0$. Completeness and closedness yield the unique
minimizer $y in C$, and varying $y$ toward any $z in C$ along $(1 - t) y + t z$ converts
minimality into the inner-product inequality.

#theorem("Orthogonal projection onto a closed convex set")[
  Let $H$ be a Hilbert space, $C subset.eq H$ nonempty, closed, and convex, and $x in H$.
  There is a unique $y in C$ with
  $
    norm(x - y) = op("dist")(x, C) = inf_(z in C) norm(x - z),
  $
  and it is characterized by $Re lr(chevron.l x - y, z - y chevron.r) <= 0$ for all
  $z in C$. For a closed subspace $C = M$, $y$ is the unique element of $M$ with
  $x - y in M^perp$; setting $P x = y$ defines $P in B(H)$ with $P^2 = P$, $norm(P) = 1$
  if $M != {0}$, and $norm(x)^2 = norm(P x)^2 + norm(x - P x)^2$.
] <co4-u4-thm-projection>

#proof[
  Let $d = op("dist")(x, C)$ and choose $y_k in C$ with $norm(x - y_k) -> d$. Applying the
  parallelogram law to $u = x - y_k$ and $v = x - y_l$ and noting $(y_k + y_l)/2 in C$ by
  convexity gives $norm(u + v) = 2 norm(x - (y_k + y_l)/2) >= 2 d$, hence
  $
    norm(y_k - y_l)^2 = norm(u - v)^2
    &= 2 norm(u)^2 + 2 norm(v)^2 - norm(u + v)^2 \
    &<= 2 norm(u)^2 + 2 norm(v)^2 - 4 d^2 -> 0.
  $
  Thus $(y_k)$ is Cauchy and converges in the Hilbert space $H$ to a point $y in C$ (since
  $C$ is closed), with $norm(x - y) = d$. If $y' in C$ is any minimizer, the same bound
  with $y_k = y, y_l = y'$ gives $norm(y - y')^2 <= 0$, so $y = y'$.

  For the variational characterization, if $y$ minimizes distance and $z in C$, then
  $y_t = (1 - t) y + t z in C$ for $t in [0, 1]$, so
  $
    norm(x - y)^2 <= norm(x - y_t)^2 = norm(x - y)^2 - 2 t Re lr(chevron.l x - y, z - y chevron.r) + t^2 norm(z - y)^2.
  $
  Dividing by $t > 0$ and letting $t -> 0^+$ gives $Re lr(chevron.l x - y, z - y chevron.r) <= 0$.
  Conversely, if this inequality holds, then
  $
    norm(x - z)^2 &= norm(x - y + y - z)^2 \
                  &= norm(x - y)^2 - 2 Re lr(chevron.l x - y, z - y chevron.r) + norm(y - z)^2 \
                  &>= norm(x - y)^2.
  $

  When $C = M$ is a closed subspace, testing $z = y plus.minus w$ ($w in M$) gives
  $Re lr(chevron.l x - y, w chevron.r) = 0$; replacing $w$ by $i w$ in the complex case
  forces $lr(chevron.l x - y, w chevron.r) = 0$, so $x - y in M^perp$. Conversely,
  $x - y in M^perp$ gives $Re lr(chevron.l x - y, z - y chevron.r) = 0 <= 0$ for all
  $z in M$. Uniqueness holds because $y - y' = (x - y') - (x - y) in M inter M^perp = {0}$.
  Linearity of $P$ follows from uniqueness since $alpha P x_1 + beta P x_2 in M$ and
  $(alpha x_1 + beta x_2) - (alpha P x_1 + beta P x_2) in M^perp$; clearly $P^2 = P$, and
  $norm(x)^2 = norm(P x)^2 + norm(x - P x)^2$ gives $norm(P) <= 1$ with equality on any
  nonzero $x in M$.
]

Orthonormal sets behave like infinite-dimensional coordinate axes, with Bessel's inequality
controlling coefficient energy and Parseval's identity characterizing complete orthonormal
bases.

#theorem("Bessel and Parseval")[
  Let $(e_i)_(i in I)$ be an orthonormal family in a Hilbert space $H$ ($lr(chevron.l e_i,
  e_j chevron.r) = delta_(i j)$). (a) For every $x in H$, at most countably many
  coefficients $lr(chevron.l x, e_i chevron.r)$ are nonzero, and Bessel's inequality holds:
  $
    sum_(i in I) abs(lr(chevron.l x, e_i chevron.r))^2 <= norm(x)^2.
  $
  (b) The following are equivalent: $(e_i)$ is an orthonormal basis (maximal orthonormal
  family); its closed linear span is $H$; for every $x in H$, $x = sum_(i in I)
  lr(chevron.l x, e_i chevron.r) e_i$; and for every $x in H$,
  $
    norm(x)^2 = sum_(i in I) abs(lr(chevron.l x, e_i chevron.r))^2
  $
  (Parseval's identity).
] <co4-u4-thm-bessel>

#proof[
  (a) For any finite subset $F subset.eq I$, put
  $x_F = sum_(i in F) lr(chevron.l x, e_i chevron.r) e_i$. Then $x - x_F perp x_F$, so
  $
    norm(x)^2 = norm(x_F)^2 + norm(x - x_F)^2 >= norm(x_F)^2 = sum_(i in F) abs(lr(chevron.l x, e_i chevron.r))^2.
  $
  Taking the supremum over finite $F subset.eq I$ yields Bessel's inequality; countability
  follows because for each integer $m >= 1$ at most $m norm(x)^2$ indices can satisfy
$abs(lr(chevron.l x, e_i chevron.r))^2 >= 1/m$.

  (b) If $(e_i)$ is maximal, Bessel's inequality implies the countable sum
  $s = sum_(i in I) lr(chevron.l x, e_i chevron.r) e_i$ converges in $H$ (its partial sums
  are Cauchy by tail summability of $abs(lr(chevron.l x, e_i chevron.r))^2$). Putting
  $y = x - s$, we have $lr(chevron.l y, e_j chevron.r) = 0$ for every $j in I$; if $y != 0$,
  $y / norm(y)$ could be adjoined to $(e_i)$, contradicting maximality, so $x = s$ (which
  also places $x$ in the closed span). If the closed span is $H$, then $(e_i)^perp = {0}$
  and taking $norm(x_F)^2 -> norm(x)^2$ over increasing finite subsets gives Parseval. If
  Parseval holds, then $norm(x - s)^2 = norm(x)^2 - sum_i abs(lr(chevron.l x, e_i chevron.r))^2 = 0$
  forces $x = s$, and no unit vector can be orthogonal to every $e_i$.
]

*Proof strategy.* To identify every continuous linear functional $phi in H^*$ with an inner
product $lr(chevron.l dot, y chevron.r)$, observe that $M = op("ker") phi$ is a closed
hyperplane when $phi != 0$. By @co4-u4-thm-projection, $M^perp$ is nontrivial, and any unit
vector $z in M^perp$ spans a one-dimensional complement on which $phi(z)$ determines $y$.

#theorem("Riesz representation")[
  Let $H$ be a Hilbert space and $phi in H^* := B(H, K)$. There is a unique $y in H$ with
  $phi(x) = lr(chevron.l x, y chevron.r)$ for all $x in H$, and $norm(phi) = norm(y)$. The
  map $phi |-> y$ is a conjugate-linear (linear over $RR$) isometric bijection $H^* -> H$.
] <co4-u4-thm-riesz>

#proof[
  If $phi = 0$, take $y = 0$. Otherwise $M = op("ker") phi$ is a closed proper subspace of
  $H$, so $M^perp != {0}$ (if $M^perp = {0}$, taking $x in.not M$ and projecting via
  @co4-u4-thm-projection gives $x - P x in M^perp = {0}$, forcing $x in M$). Choose
  $z in M^perp$ with $norm(z) = 1$; then $phi(z) != 0$. For every $x in H$,
  $phi(x - (phi(x)/phi(z)) z) = 0$ places $x - (phi(x)/phi(z)) z in M perp z$, so
  $lr(chevron.l x, z chevron.r) = phi(x)/phi(z)$ and hence
  $
    phi(x) = lr(chevron.l x, z chevron.r) phi(z) = lr(chevron.l x, overline(phi(z)) z chevron.r).
  $
  Set $y = overline(phi(z)) z$. Cauchy--Schwarz gives $abs(phi(x)) <= norm(y) norm(x)$ (so
  $norm(phi) <= norm(y)$), while $phi(y) = norm(y)^2$ gives $norm(phi) >= norm(y)$. If also
  $phi(x) = lr(chevron.l x, y' chevron.r)$ for all $x$, testing $x = y - y'$ forces
  $norm(y - y')^2 = 0$ and $y = y'$. Conjugate-linearity, isometry, and surjectivity
  (every $y in H$ defines $x |-> lr(chevron.l x, y chevron.r) in H^*$) follow directly.
]

#definition("Hilbert-space adjoint")[
  For $T in B(H)$, applying @co4-u4-thm-riesz to $x |-> lr(chevron.l T x, y chevron.r)$ for
  each $y in H$ yields a unique bounded operator $T^* in B(H)$ with
  $
    lr(chevron.l T x, y chevron.r) = lr(chevron.l x, T^* y chevron.r) quad text("for all") x, y in H.
  $
  We say $T$ is _self-adjoint_ when $T^* = T$.
] <co4-u4-def-adjoint>

Uniqueness gives $(T + S)^* = T^* + S^*$, $(lambda T)^* = overline(lambda) T^*$,
$(T S)^* = S^* T^*$, $T^(**) = T$, and $norm(T^*) = norm(T)$ (indeed $norm(T^* y)^2 =
lr(chevron.l T T^* y, y chevron.r) <= norm(T) norm(T^* y) norm(y)$, and symmetrically).
For self-adjoint $T$, $lr(chevron.l T x, x chevron.r) = overline(lr(chevron.l T x, x
chevron.r))$ is real for every $x in H$.

== The Continuous Dual and the Hahn--Banach Theorem <co4-u4-sec-dual>

On a general normed space without an inner product, how do we know *any* nonzero
continuous linear functionals exist at all? Hahn--Banach builds them by extending functionals
one dimension at a time using sublinear bounds and Zorn's lemma.

#definition("Continuous and algebraic duals")[
  The _continuous dual_ of a normed space $X$ over $K$ is $X^* = B(X, K)$ with the operator
  norm; it is a Banach space by @co4-u4-thm-BXY. The _algebraic dual_ $X^("alg")$ consists
  of all linear functionals $X -> K$, continuous or not. Always $X^* subset.eq X^("alg")$,
  and the inclusion is strict for every infinite-dimensional normed space
  (@co4-u4-sec-counterexamples).
] <co4-u4-def-dual>

#example("Finite-dimensional duals versus infinite-dimensional duals")[
  On $X = RR^n$ with $norm(x)_1 = sum_(i=1)^n |x_i|$, every linear functional has the form
  $f(x) = sum_(i=1)^n c_i x_i$ and is automatically bounded with $norm(f) = max_i |c_i|$. By
  contrast, on an infinite-dimensional normed space $X$, discontinuous functionals always
  exist (@co4-u4-ex-hamel).
] <co4-u4-ex-dual-toy>

*Proof strategy.* To extend $f : M -> RR$ dominated by a sublinear $p : X -> RR$ across
one new direction $v in.not M$, an extension $g'(m + t v) = g(m) + t c$ preserves $g' <= p$
iff $c$ lies between $sup_(n in N) (g(n) - p(n - v))$ and $inf_(m in N) (p(m + v) - g(m))$.
Subadditivity of $p$ on $(n - v) + (m + v) = n + m$ ensures the supremum never exceeds
the infimum, and Zorn's lemma finishes the extension.

#theorem("Hahn\u{2013}Banach, analytic form")[
  Let $X$ be a real vector space, $p : X -> RR$ sublinear ($p(x + y) <= p(x) + p(y)$ and
  $p(t x) = t p(x)$ for $t >= 0$), $M subset.eq X$ a subspace, and $f : M -> RR$ linear with
  $f(m) <= p(m)$ on $M$. Then there is a linear $F : X -> RR$ with $F|_M = f$ and
  $F(x) <= p(x)$ for all $x in X$.
] <co4-u4-thm-hb>

#proof[
  Consider pairs $(N, g)$ where $M subset.eq N subset.eq X$ is a subspace, $g : N -> RR$ is
  linear, $g|_M = f$, and $g <= p$ on $N$, ordered by $(N_1, g_1) <= (N_2, g_2)$ iff
  $N_1 subset.eq N_2$ and $g_2|_(N_1) = g_1$. This poset contains $(M, f)$, and every
  nonempty chain has an upper bound given by the union of its domains and graphs. By Zorn's
  lemma there is a maximal element $(N, g)$.

  Suppose for contradiction $N != X$, pick $v in X without N$, and set $N' = N + RR v$.
  To extend $g$ to $g'(n + t v) = g(n) + t c <= p(n + t v)$ for all $n in N$ and $t in RR$,
  the case $t = 0$ already holds, positive scaling reduces $t > 0$ (dividing by $t$) to
  $c <= p(n + v) - g(n)$, and $t = -s < 0$ (dividing by $s$) reduces to
  $g(n) - p(n - v) <= c$. It therefore suffices to check
  $
    sup_(n in N) (g(n) - p(n - v)) <= inf_(m in N) (p(m + v) - g(m)).
  $
  Indeed, for all $n, m in N$,
  $
    g(n) + g(m) = g(n + m)
    &<= p(n + m) = p((n - v) + (m + v)) \
    &<= p(n - v) + p(m + v),
  $
  so $g(n) - p(n - v) <= p(m + v) - g(m)$. Choosing $c$ between the supremum and infimum
  yields a valid extension $(N', g')$ strictly above $(N, g)$, contradicting maximality.
  Hence $N = X$.
]

#corollary("Norm-preserving extensions and norming functionals")[
  Let $X$ be a normed space over $K$, $M subset.eq X$ a subspace, and $f in M^*$.
  (a) There is $F in X^*$ with $F|_M = f$ and $norm(F) = norm(f)$. (b) For every nonzero
  $x in X$ there is $F in X^*$ with $norm(F) = 1$ and $F(x) = norm(x)$.
] <co4-u4-cor-norming>

#proof[
  (a) For $K = RR$, take $p(x) = norm(f) norm(x)$ in @co4-u4-thm-hb; then $F(x) <= p(x)$
  and $-F(x) = F(-x) <= p(-x) = p(x)$ give $norm(F) <= norm(f)$, while $F|_M = f$ forces
  $norm(F) = norm(f)$. For $K = CC$, apply the real case to the real-linear functional
  $u = Re f$ on $M$ (noting $norm(u) <= norm(f)$) to get a real-linear extension
  $G : X -> RR$ with $G(x) <= norm(f) norm(x)$, and set $F(x) = G(x) - i G(i x)$. One
  verifies $F(i x) = i F(x)$ ($CC$-linearity) and $F|_M = f$; for any $x in X$, choosing
  $theta in RR$ with $e^(i theta) F(x) = abs(F(x)) >= 0$ gives
  $abs(F(x)) = F(e^(i theta) x) = G(e^(i theta) x) <= norm(f) norm(x)$.

  (b) On $M = K x$ set $f(t x) = t norm(x)$; then $norm(f) = 1$ and (a) extends $f$ to
  $F in X^*$ with $norm(F) = 1$ and $F(x) = norm(x)$.
]

#corollary("Separation from a closed subspace")[
  Let $M$ be a closed subspace of $X$, $x in X without M$, and $d = op("dist")(x, M) > 0$.
  There is $F in X^*$ with $F|_M = 0$, $F(x) = d$, and $norm(F) = 1$.
] <co4-u4-cor-separation>

#proof[
  On $N = M + K x$ set $g(m + t x) = t d$ for $t in K$; this is well defined because
  $x in.not M$, and $K$-linear. For $t != 0$, $norm(m + t x) = abs(t) norm(x + m/t) >=
  abs(t) d$, so $abs(g) <= norm(dot)$ on $N$ and $norm(g) <= 1$. Choosing $m_k in M$ with
  $norm(x - m_k) -> d$ gives $norm(g) >= d / norm(x - m_k) -> 1$, so $norm(g) = 1$, and
  @co4-u4-cor-norming(a) extends $g$ to $F in X^*$ with the same norm.
]

== Baire Category and the Three Cornerstones <co4-u4-sec-baire>

In a complete metric space, no nonempty open set can be exhausted by countably many thin
("nowhere dense") pieces. That topological principle forces pointwise bounds on Banach
spaces to upgrade automatically to uniform bounds.

#definition("Nowhere dense and meager sets")[
  In a topological space $X$, a subset $A subset.eq X$ is _nowhere dense_ when its closure
  $op("cl")(A)$ has empty interior, and _meager_ (or of first category) when it is a
  countable union of nowhere dense sets:
  $
    A text("nowhere dense") &<=> op("int")(op("cl")(A)) = emptyset, \
    A text("meager") &<=> exists (A_n)_(n >= 1), (A = union.big_(n=1)^infinity A_n and forall n >= 1, op("int")(op("cl")(A_n)) = emptyset).
  $
] <co4-u4-def-meager>

#example("Nowhere dense and meager sets on the real line")[
  On $RR$, any singleton ${x}$, the integers $ZZ$, and the middle-thirds Cantor set $C$ (a
  closed set containing no open intervals) are nowhere dense. The rationals $QQ = union.big_(q in QQ)
  {q}$ are dense in $RR$, yet meager because they are a countable union of nowhere dense
  singletons. By @co4-u4-thm-baire below, $RR$ itself is not meager, so $RR without QQ$ must
  be uncountable and dense.
] <co4-u4-ex-meager-toy>

#theorem("Baire category theorem")[
  In a complete metric space $X$, a countable union of nowhere dense sets has dense
  complement; equivalently, a countable intersection of open dense sets is dense:
  $
    (forall n >= 1, U_n text("open and dense")) quad ==> quad op("cl")(inter.big_(n=1)^infinity U_n) = X.
  $
  In particular, a nonempty complete metric space $X$ is not meager in itself.
] <co4-u4-thm-baire>

#proof[
  Let $(A_n)_(n >= 1)$ be nowhere dense and let $U subset.eq X$ be nonempty open. Because
  $op("cl")(A_1)$ has empty interior, $U$ is not contained in $op("cl")(A_1)$, so there
  exists $x_1 in U without op("cl")(A_1)$ and $0 < r_1 < 1/2$ with
  $op("cl") B(x_1, r_1) subset.eq U without op("cl")(A_1)$. Having chosen $x_n, r_n$, the
  ball $B(x_n, r_n)$ is not contained in $op("cl")(A_(n+1))$; choose
  $x_(n+1) in B(x_n, r_n) without op("cl")(A_(n+1))$ and $0 < r_(n+1) < 2^(-(n+1))$ with
  $
    op("cl") B(x_(n+1), r_(n+1)) subset.eq B(x_n, r_n) without op("cl")(A_(n+1)).
  $
  Since $d(x_m, x_n) < r_n < 2^(-n)$ for $m > n$, $(x_n)$ is Cauchy in the complete space
  $X$ and converges to some $x in X$. Because $x_m in op("cl") B(x_n, r_n)$ for $m >= n$,
  $x in op("cl") B(x_n, r_n)$ for all $n$. In particular $x in op("cl") B(x_1, r_1) subset.eq
  U$ and $x in.not op("cl")(A_n) supset.eq A_n$ for every $n$. Thus $U$ meets
  $X without union.big_n A_n$, showing that complement is dense.
]

*Proof strategy.* To deduce the Uniform Boundedness Principle from @co4-u4-thm-baire,
slice the Banach space $X$ into the closed sets $A_n = {x in X : sup_i norm(T_i x) <= n}$.
Pointwise boundedness makes $union.big_n A_n = X$, so Baire forces one $A_N$ to contain an
open ball $B(x_0, r)$; translating back to $0$ turns that local bound into a uniform
operator-norm bound.

#theorem("Uniform boundedness, Banach\u{2013}Steinhaus")[
  Let $X$ be a Banach space, $Y$ a normed space, and $(T_i)_(i in I) subset.eq B(X, Y)$ a
  pointwise bounded family; then the operator norms are uniformly bounded:
  $
    (forall x in X, sup_(i in I) norm(T_i x) < infinity) quad ==> quad sup_(i in I) norm(T_i) < infinity.
  $
] <co4-u4-thm-ubp>

#proof[
  For each $n >= 1$, let $A_n = {x in X | sup_(i in I) norm(T_i x) <= n}$. Each $A_n$ is
  an intersection of closed sets ${x : norm(T_i x) <= n}$ (by continuity of each $T_i$)
  and is therefore closed. By pointwise boundedness, $X = union.big_(n=1)^infinity A_n$.
  If $X = {0}$ the claim is trivial; otherwise @co4-u4-thm-baire ensures that some $A_N$ is
  not nowhere dense, so $A_N$ contains a ball $B(x_0, r)$ with $r > 0$. For any $z in X$
  with $norm(z) <= r/2$, both $x_0 + z$ and $x_0$ belong to $B(x_0, r) subset.eq A_N$, so
  $
    norm(T_i z) <= norm(T_i (x_0 + z)) + norm(T_i x_0) <= 2 N quad (forall i in I).
  $
  Applying this to $z = (r/2) x / norm(x)$ for any nonzero $x in X$ gives
  $norm(T_i x) <= (4 N / r) norm(x)$, hence $sup_(i in I) norm(T_i) <= 4 N / r < infinity$.
]

Completeness of $X$ is indispensable in @co4-u4-thm-ubp: on the incomplete normed space
$c_(00)$ of finitely supported sequences with the sup norm, the functionals $f_n (x) = n x_n$
are pointwise bounded ($f_n (x) = 0$ once $n$ exceeds the support of $x$) yet
$norm(f_n) = n -> infinity$.

*Proof strategy.* For the Open Mapping Theorem, surjectivity covers $Y$ by the closures
$op("cl") T(B_n) = n op("cl") T(B_1)$, so Baire places a ball around $0$ inside
$op("cl") T(B_1)$. Successive dyadic approximations lift a point in $op("cl") T(B_1)$ to an
exact image $T x$ via an absolutely convergent series in the Banach space $X$.

#theorem("Open mapping")[
  Let $X$ and $Y$ be Banach spaces and $T in B(X, Y)$ surjective. Then $T$ is an open map:
  the image $T(U)$ of every open set $U subset.eq X$ is open in $Y$.
] <co4-u4-thm-omt>

#proof[
  Write $B_r = B(0, r)$.

  _Step 1._ Since $T$ is surjective,
  $
    Y = union.big_(n=1)^infinity T(B_n) = union.big_(n=1)^infinity op("cl") T(B_n) = union.big_(n=1)^infinity n op("cl") T(B_1),
  $
  so @co4-u4-thm-baire (using completeness of $Y$) gives $y_0 in Y$ and $delta > 0$ with
  $B(y_0, delta) subset.eq op("cl") T(B_1)$. Symmetry of $T(B_1)$ gives
  $T(B_1) - T(B_1) subset.eq T(B_2)$, and differences of limits are limits of differences,
  hence
  $
    B(0, 2 delta) = B(y_0, delta) - B(y_0, delta) subset.eq op("cl") T(B_1) - op("cl") T(B_1) subset.eq op("cl") T(B_2);
  $
  dividing by $2$ yields $B(0, delta) subset.eq op("cl") T(B_1)$.

  _Step 2._ We claim $B(0, delta/2) subset.eq T(B_1)$. Fix $y in Y$ with $norm(y) < delta/2$.
  Scaling Step 1 gives $B(0, delta/2^n) subset.eq op("cl") T(B_(2^(-n)))$ for each $n >= 1$.
  Choose $x_1 in B_(1/2)$ with $norm(y - T x_1) < delta/4$, and recursively choose
  $x_n in B_(2^(-n))$ with $norm(y - T(x_1 + dots + x_n)) < delta/2^(n+1)$. Since
  $sum_(n=1)^infinity norm(x_n) < sum_(n=1)^infinity 2^(-n) = 1$, completeness of $X$ implies
  that the partial sums $s_N = sum_(n=1)^N x_n$ (which are Cauchy) converge to a point
  $x = sum_(n=1)^infinity x_n in X$ with $norm(x) <= sum_(n=1)^infinity norm(x_n) < 1$ (so
  $x in B_1$). By continuity of $T$, $T x = lim_N T s_N = y$.

  _Step 3._ For open $U subset.eq X$ and $x in U$, choose $r > 0$ with $B(x, r) subset.eq U$.
  Then $T(U) supset.eq T(B(x, r)) = T x + r T(B_1) supset.eq B(T x, r delta/2)$, proving
  $T(U)$ is open.
]

#corollary("Inverse mapping and closed graph")[
  (a) A bijective $T in B(X, Y)$ between Banach spaces has a bounded inverse
  $T^(-1) in B(Y, X)$. (b) A linear map $T : X -> Y$ between Banach spaces whose graph
  $Gamma(T) = {(x, T x) : x in X}$ is closed in $X times Y$ is bounded.
] <co4-u4-cor-inverse-closed>

#proof[
  (a) By @co4-u4-thm-omt, $T$ is open, so $(T^(-1))^(-1)(U) = T(U)$ is open for every
  open $U subset.eq X$; hence $T^(-1)$ is continuous and therefore bounded by
  @co4-u4-thm-bounded-cont. (b) Equip $X times Y$ with $norm((x, y)) = norm(x) + norm(y)$,
  which makes $X times Y$ a Banach space, so the closed subspace $Gamma(T)$ is Banach. The
  first-coordinate projection $pi : Gamma(T) -> X$, $pi(x, T x) = x$, is linear, bijective,
  and bounded ($norm(pi(x, T x)) = norm(x) <= norm(x) + norm(T x)$). By (a),
  $pi^(-1)(x) = (x, T x)$ is bounded: $norm(x) + norm(T x) <= C norm(x)$, forcing
  $norm(T x) <= C norm(x)$.
]

== Spectrum, Spectral Radius, and Compact Operators <co4-u4-sec-spectral>

Throughout this section, $X$ is a complex Banach space (or complex normed space where
stated) and $H$ is a complex Hilbert space.

#definition("Spectrum and resolvent")[
  For $T in B(X)$, the _resolvent set_ is $rho(T) = {lambda in CC | lambda I - T "is bijective"}$,
  with _resolvent_ $R(lambda) = (lambda I - T)^(-1)$, and the _spectrum_ is
  $sigma(T) = CC without rho(T)$. The _spectral radius_ of $T$ is
  $
    r(T) = sup_(lambda in sigma(T)) abs(lambda)
  $
  (with $sup emptyset = 0$). A scalar $lambda in CC$ is an _eigenvalue_ when
  $op("ker")(lambda I - T) != {0}$; every eigenvalue lies in $sigma(T)$, and
  $op("ker")(lambda I - T)$ is the corresponding _eigenspace_. (In finite-dimensional matrix
  analysis and Part XIII, when the resolvent set symbol is not used, the spectral radius of
  a matrix $B$ is commonly denoted $rho(B)$.)
] <co4-u4-def-spectrum>

By @co4-u4-cor-inverse-closed(a), whenever $lambda in rho(T)$ (with $X$ Banach),
$R(lambda) = (lambda I - T)^(-1)$ is automatically bounded. Notice that in finite
dimensions ($dim X < infinity$), rank--nullity forces $lambda I - T$ to be bijective iff it
is injective, so $sigma(T)$ consists strictly of eigenvalues; in infinite dimensions, an
injective operator can fail to be surjective and still have $0 in sigma(T)$
(@co4-u4-ex-diagonal).

#example("Spectrum of a matrix versus a shift")[
  + For $A = mat(2, 1; 0, 2) in M_2(CC)$, $lambda I - A$ fails injectivity iff $lambda = 2$,
    so $sigma(A) = {2}$ and $r(A) = 2$.
  + For the right shift $S$ on $ell^2(CC)$ (@co4-u4-ex-op-norm-toy), $S$ has no eigenvalues
    ($S x = lambda x$ forces $x = 0$), yet $S$ is not surjective ($e_0 in.not op("im") S$),
    so $0 in sigma(S)$ even though $0$ is not an eigenvalue.
] <co4-u4-ex-spectrum-toy>

A central quantity in operator theory and numerical iterative methods (where error
propagation obeys $e_k = T^k e_0$) is the asymptotic growth rate $lim_(k -> infinity)
norm(T^k)^(1/k)$ of powers of $T$. Gelfand's spectral radius formula equates this
asymptotic norm limit with $r(T)$.

#recall("Upper-Triangular Form Over C")[
  By #part-ref(<co3-cor-triangular-algclosed>, [Part IV, Chapter 5's upper-triangularization
  corollary]), every linear operator $A : CC^n -> CC^n$ ($n >= 1$) admits a basis in which
  its matrix is upper triangular, with the eigenvalues of $A$ along the diagonal.
]

*Proof strategy.* Existence of $r_0(T) = lim_(k -> infinity) norm(T^k)^(1/k) = inf_(k >= 1)
norm(T^k)^(1/k)$ follows purely from submultiplicativity $norm(T^(m+n)) <= norm(T^m)
norm(T^n)$ via Euclidean division $k = q m + j$ (Fekete's lemma). When $X$ is a complex
Banach space and $|lambda| > r_0(T)$, the Neumann series $sum_(k=0)^infinity
lambda^(-(k+1)) T^k$ converges in $B(X)$ and inverts $lambda I - T$, proving $r(T) <= r_0(T)$.
In finite dimensions, conjugating an upper-triangular matrix by $D_delta = op("diag")(delta,
delta^2, dots, delta^n)$ shrinks all strictly upper-triangular entries to $< epsilon$,
producing an induced $ell^infinity$-type norm with $norm(A)_* < r(A) + epsilon$ and forcing
$r_0(A) = r(A)$ in every norm.

#theorem("Spectral radius formula (Gelfand)")[
  Let $X != {0}$ be a complex normed space and $T in B(X)$.
  (a) (*Limit existence*) The limit
  $
    r_0(T) := lim_(k -> infinity) norm(T^k)^(1/k) = inf_(k >= 1) norm(T^k)^(1/k)
  $
  exists in $[0, norm(T)]$.
  (b) (*Neumann upper bound*) If $X$ is a complex Banach space, then every $lambda in CC$
  with $|lambda| > r_0(T)$ lies in $rho(T)$ (with $(lambda I - T)^(-1) = sum_(k=0)^infinity
  lambda^(-(k+1)) T^k$), so $sigma(T) subset.eq {|lambda| <= r_0(T)}$ and $r(T) <= r_0(T)$.
  (c) (*Finite-dimensional operators and matrices*) If $X = CC^n$ ($n >= 1$) with any norm,
  or if $A in M_n (RR)$ acts on $RR^n$ with any induced operator norm (taking
  $r(A) := max{|lambda| : lambda in sigma_CC (A)}$ over the complex eigenvalues of $A$),
  then $sigma_CC (A)$ is nonempty and
  $
    r(A) = lim_(k -> infinity) norm(A^k)^(1/k) = inf_(k >= 1) norm(A^k)^(1/k).
  $
  (d) (*General complex Banach spaces*) For any $T in B(X)$ on a complex Banach space
  $X != {0}$, $sigma(T)$ is nonempty and compact and $r(T) = lim_(k -> infinity)
  norm(T^k)^(1/k)$.
] <co4-u4-thm-spectral-radius>

#proof[
  *(a)* Let $a_k = norm(T^k) >= 0$, so $a_(m+n) <= a_m a_n$ for all $m, n >= 0$ (putting
  $T^0 = I$, $norm(I) = 1$). Set $r_0 = inf_(k >= 1) a_k^(1/k) >= 0$; clearly
  $liminf_(k -> infinity) a_k^(1/k) >= r_0$ and $r_0 <= a_1 = norm(T)$. Fix any $epsilon > 0$
  and choose $m >= 1$ such that $a_m^(1/m) < r_0 + epsilon$, so $a_m < (r_0 + epsilon)^m$.
  Put $M = max_(0 <= j < m) a_j >= 1$. For any $k >= 1$, write $k = q m + j$ with integers
  $q >= 0$ and $0 <= j < m$. Submultiplicativity gives
  $
    a_k <= a_m^q a_j <= M (r_0 + epsilon)^(q m) = M (r_0 + epsilon)^(-j) (r_0 + epsilon)^k.
  $
  Since $r_0 + epsilon > 0$ (even if $r_0 = 0$), setting $C = M max_(0 <= j < m)
  (r_0 + epsilon)^(-j) > 0$ yields $a_k^(1/k) <= C^(1/k) (r_0 + epsilon)$. Because
  $C^(1/k) -> 1$ as $k -> infinity$, we obtain $limsup_(k -> infinity) a_k^(1/k) <= r_0 +
  epsilon$. Letting $epsilon -> 0^+$ proves $lim_(k -> infinity) norm(T^k)^(1/k) = r_0$.

  *(b)* Assume $X$ is a complex Banach space and $|lambda| > r_0(T)$. Choose $s$ with
  $r_0(T) < s < |lambda|$. By (a), there exists $K$ such that $norm(T^k) <= s^k$ for all
  $k >= K$, so $norm(lambda^(-(k+1)) T^k) <= |lambda|^(-1) (s / abs(lambda))^k$ for $k >= K$.
  Since $s / abs(lambda) < 1$, @ra-u01-ex-geometric and completeness of $B(X)$
  (@co4-u4-thm-BXY) show that the partial sums $S_N = sum_(k=0)^N lambda^(-(k+1)) T^k$
  converge in $B(X)$ to an operator $S in B(X)$ (the Cauchy estimate
  $norm(S_M - S_N) <= sum_(k=N+1)^M norm(lambda^(-(k+1)) T^k)$ holds directly). Telescoping
  gives
  $
    (lambda I - T) S_N = S_N (lambda I - T) = I - lambda^(-(N+1)) T^(N+1) -> I quad (N -> infinity),
  $
  since $norm(lambda^(-(N+1)) T^(N+1)) <= (s / abs(lambda))^(N+1) -> 0$. Continuity of
  operator composition yields $(lambda I - T) S = S (lambda I - T) = I$, so $lambda in rho(T)$.
  Contrapositively, every $lambda in sigma(T)$ has $|lambda| <= r_0(T)$, so $r(T) <= r_0(T)$.

  *(c)* First consider $A in M_n (CC)$ ($n >= 1$). By
  #part-ref(<co3-cor-triangular-algclosed>, [Part IV, Chapter 5's upper-triangularization
  theorem]), choose an invertible matrix $P in M_n (CC)$ such that $U = P^(-1) A P$ is upper
  triangular with diagonal entries $lambda_1, dots, lambda_n$ equal to the eigenvalues of
  $A$; thus $sigma(A) = {lambda_1, dots, lambda_n} != emptyset$ and $r(A) = max_i |lambda_i|$.
  By @co4-u4-prop-finite-dim(a), any two norms $norm(dot)_1$ and $norm(dot)_2$ on $CC^n$ are
  equivalent ($c norm(v)_1 <= norm(v)_2 <= C norm(v)_1$), forcing the induced operator norms
  to satisfy $(c/C) norm(B)_1 <= norm(B)_2 <= (C/c) norm(B)_1$ for every $B in M_n (CC)$.
  Taking $k$-th roots of $B = A^k$ and letting $k -> infinity$ shows $r_0(A)$ is independent
  of the choice of norm on $CC^n$.

  Given any $epsilon > 0$, choose $delta in (0, 1]$ small enough that for every row
  $1 <= i <= n$, $sum_(j=i+1)^n delta^(j - i) |u_(i j)| < epsilon$, and set
  $D_delta = op("diag")(delta, delta^2, dots, delta^n)$. The conjugated matrix
  $U_delta = D_delta^(-1) U D_delta$ has $(i, j)$-entry $delta^(j - i) u_(i j)$ (hence still
  upper triangular with diagonal $lambda_1, dots, lambda_n$). Equip $CC^n$ with the norm
  $norm(v)_* := norm(D_delta^(-1) P^(-1) v)_infinity$ (where $norm(w)_infinity = max_i |w_i|$).
  Its induced operator norm is $norm(M)_* = norm(D_delta^(-1) P^(-1) M P D_delta)_infinity$,
  which for any matrix $W = (w_(i j))$ equals the maximum absolute row sum
  $max_i sum_j |w_(i j)|$. For a maximizing row $i_0$, choose
  $z_j = overline(w_(i_0 j)) / |w_(i_0 j)|$ for nonzero entries and $z_j = 1$ for zero entries;
  then the $i_0$th coordinate of $W z$ attains that sum.
  Therefore
  $
    norm(A)_* = norm(U_delta)_infinity = max_(1 <= i <= n) (|lambda_i| + sum_(j=i+1)^n delta^(j - i) |u_(i j)|) < r(A) + epsilon.
  $
  By norm-independence of $r_0(A)$ and part (a), $r_0(A) = inf_(k >= 1) norm(A^k)_*^(1/k) <=
  norm(A)_* < r(A) + epsilon$. Since $epsilon > 0$ was arbitrary, $r_0(A) <= r(A)$, and
  combining with (b) gives $r(A) = r_0(A)$.

  Finally, if $A in M_n (RR)$ acts on $RR^n$ with an arbitrary norm $norm(dot)_RR$,
  @co4-u4-prop-finite-dim(a) makes $norm(dot)_RR$ equivalent to $norm(dot)_infinity$ on $RR^n$,
  so $lim_(k -> infinity) norm(A^k)_RR^(1/k) = lim_(k -> infinity) norm(A^k)_(RR^n, infinity)^(1/k)$.
  For any real matrix $B in M_n (RR)$, the maximum absolute row sum is attained by a real
  vector $x in {plus.minus 1}^n$, so $norm(B)_(RR^n, infinity) = max_i sum_j |b_(i j)| =
  norm(B)_(CC^n, infinity)$. Applying the complex case to $A in M_n (CC)$ yields
  $lim_(k -> infinity) norm(A^k)_RR^(1/k) = r(A)$.

  *(d)* Complete proof for general complex Banach spaces uses complex analyticity of
  $lambda |-> R(lambda)$ and Cauchy's estimates on $|lambda| > r(T)$; see the scope note
  below.
]

#remark("Scope of Gelfand's formula in infinite dimensions")[
  Parts (a), (b), and the full finite-dimensional matrix case (c) of
  @co4-u4-thm-spectral-radius are proved above completely inside real and linear-algebraic
  Core tools. For general infinite-dimensional complex Banach spaces (part (d)), proving that
  $sigma(T) != emptyset$ and $r_0(T) <= r(T)$ invokes Liouville's theorem and Cauchy's
  integral estimates for the Banach-valued analytic resolvent $lambda |-> (lambda I - T)^(-1)$
  (developed in 18.102 #("\u{00A7}")6.1, Theorem 6.8, and recorded in #note-ref(<p5-note-operators>,
  [Part VI's Extended Note on operator theory]) at @co4-xc-thm-spectral-radius after Part VII
  complex analysis).
] <co4-u4-rem-spectral-scope>

#example("Transient growth despite spectral radius below one")[
  Consider the nonnormal $2 times 2$ matrix
  $
    B = mat(1/2, 10; 0, 1/2),
    quad text("so") quad
    B^k = mat(2^(-k), 10 k dot 2^(-(k-1)); 0, 2^(-k)).
  $
  In the Euclidean or max-row-sum norm, $norm(B) > 10 > 1$, so the first iterate amplifies
  some unit vector by a factor greater than $10$. Yet $sigma(B) = {1/2}$ gives $r(B) = 1/2 < 1$, and indeed
  $norm(B^k)_infinity = 2^(-k) + 20 k dot 2^(-k)$ gives
  $norm(B^k)_infinity^(1/k) = (1/2) (1 + 20 k)^(1/k) -> 1/2 = r(B)$. Thus $B^k -> 0$
  asymptotically as $k -> infinity$. More generally, the finite-dimensional iteration
  $x_(k+1) = B x_k + c$ converges for every start to the same fixed point iff $r(B) < 1$.
  If $r(B) < 1$, then $I - B$ is invertible and the error from $(I - B)^(-1) c$ is
  multiplied by $B^k -> 0$. Conversely, convergence to a common limit forces the
  difference $B^k (x_0 - y_0)$ of any two runs to tend to zero. Testing on a basis
  gives $B^k -> 0$ in operator norm, hence $norm(B^k) < 1$ for some $k$ and $r(B) < 1$.
] <co4-u4-ex-nilpotent-spectral-radius>

General bounded operators on infinite-dimensional spaces need not possess any eigenvalues
at all (@co4-u4-ex-spectrum-toy). The spectral theorem below guarantees an orthonormal
eigenbasis under two sufficient hypotheses: self-adjointness and compactness. Compact
operators send the unit ball to a set with compact closure.

#definition("Compact operator")[
  An operator $T in B(X, Y)$ is _compact_ when $op("cl") T(B_X)$ is compact in $Y$,
  equivalently (@ra-u02-prop-compact-equivalence) when every bounded sequence $(x_n)$ in
  $X$ has a subsequence whose image under $T$ converges in $Y$:
  $
    T text("compact") quad <=> quad &forall (x_n)_(n in NN) subset.eq X, ((exists M >= 0, forall n in NN, norm(x_n) <= M) \
      &==> exists (n_k)_(k in NN) text("strictly increasing"), exists y in Y, T x_(n_k) -> y).
  $
] <co4-u4-def-compact>

Every finite-rank bounded operator is compact (by @co3-thm-heine-borel in the finite-
dimensional range). If $Y$ is Banach, a norm limit of compact operators in $B(X, Y)$
is compact: from a bounded sequence, extract a diagonal subsequence whose images
converge under each approximating operator. Norm approximation then makes the images
under the limit operator Cauchy, and completeness of $Y$ gives convergence. In particular,
any norm limit of finite-rank operators into a Banach space is compact.

The identity $I in B(X)$ is compact iff $dim X < infinity$. In infinite dimension,
given a finite span $M$ of previously chosen unit vectors, choose $y in X without M$.
As $M$ is closed, $d := op("dist")(y, M) > 0$. Pick $m in M$ with $norm(y - m) < 2 d$;
normalizing $y - m$ gives a new unit vector at distance greater than $1/2$ from $M$.
The resulting unit sequence has no convergent subsequence. If $dim H = infinity$ and
$K in B(H)$ is compact, then $0 in sigma(K)$ and every nonzero point of $sigma(K)$
is an eigenvalue with finite-dimensional eigenspace (18.102 #("\u{00A7}")6.2).

#lemma("An eigenvector for a compact self-adjoint operator")[
  Let $H != {0}$ be a complex Hilbert space, and let $T in B(H)$ be compact, self-adjoint,
  and nonzero. Then either $norm(T)$ or $-norm(T)$ is an eigenvalue of $T$.
] <co4-u4-lem-eigenvector>

#proof[
  First we verify the variational norm formula
  $
    norm(T) = sup_(norm(x) = 1) abs(lr(chevron.l T x, x chevron.r)).
  $
  Let $s$ denote the right-hand supremum. Cauchy--Schwarz gives $s <= norm(T)$. For unit
  vectors $x, y in H$, self-adjointness and the polarization/parallelogram identity give
  $
    4 Re lr(chevron.l T x, y chevron.r)
    &= lr(chevron.l T(x + y), x + y chevron.r) - lr(chevron.l T(x - y), x - y chevron.r) \
    &<= s (norm(x + y)^2 + norm(x - y)^2) = 4 s.
  $
  For any unit $x$ with $T x != 0$, putting $y = T x / norm(T x)$ yields $norm(T x) <= s$, so
  $norm(T) <= s$.

  Choose unit vectors $x_k$ with $abs(lr(chevron.l T x_k, x_k chevron.r)) -> norm(T)$ and pass
  to a subsequence with $lambda_k := lr(chevron.l T x_k, x_k chevron.r) -> lambda$. Since $T$
  is self-adjoint, $lambda_k in RR$, so $lambda in RR$ and $abs(lambda) = norm(T) > 0$.
  Expanding gives
  $
    norm(T x_k - lambda x_k)^2 = norm(T x_k)^2 - 2 lambda lambda_k + lambda^2 <= norm(T)^2 - 2 lambda lambda_k + lambda^2 -> 0.
  $
  Compactness of $T$ provides a subsequence with $T x_(k_j) -> y$ in $H$. From
  $lambda x_(k_j) = T x_(k_j) - (T x_(k_j) - lambda x_(k_j))$, the residual tends to $0$, so
  $x_(k_j) -> x := y / lambda$ with $norm(x) = 1$, and continuity gives $T x = lambda x$.
]

#theorem("Spectral theorem for compact self-adjoint operators")[
  Let $H$ be a Hilbert space and $T in B(H)$ compact and self-adjoint. Then: (a) every
  eigenvalue is real, and eigenvectors for distinct eigenvalues are orthogonal; (b) every
  nonzero spectral point is an eigenvalue, the nonzero eigenvalues form a finite or
  countably infinite set with $0$ as its only possible accumulation point, and each nonzero
  eigenspace is finite-dimensional; (c) there is an orthonormal family $(e_n)$ of
  eigenvectors with eigenvalues $lambda_n in RR without {0}$ such that for every $x in H$,
  $
    x = P_0 x + sum_n lr(chevron.l x, e_n chevron.r) e_n,
    quad
    norm(x)^2 = norm(P_0 x)^2 + sum_n abs(lr(chevron.l x, e_n chevron.r))^2,
  $
  where $P_0$ is the orthogonal projection onto $op("ker") T$.
] <co4-u4-thm-spectral>

#proof-sketch[
  (a) If $T x = lambda x$ with $x != 0$, then by linearity in the first slot and
  self-adjointness,
  $
    lambda norm(x)^2 = lr(chevron.l T x, x chevron.r) = lr(chevron.l x, T x chevron.r) = overline(lambda) norm(x)^2,
  $
  forcing $lambda in RR$. If $T x = lambda x$, $T y = mu y$, and $lambda != mu$, then
  $lambda lr(chevron.l x, y chevron.r) = lr(chevron.l T x, y chevron.r) = lr(chevron.l x, T y chevron.r) = mu lr(chevron.l x, y chevron.r)$,
  forcing $x perp y$.

  (b) Nonzero spectral points of a compact operator are eigenvalues (18.102 #("\u{00A7}")6.2). Within
  any single eigenspace $op("ker")(T - lambda I)$ ($lambda != 0$), any orthonormal sequence
  $(e_n)$ satisfies $norm(T e_n - T e_m)^2 = 2 lambda^2 > 0$ for $n != m$ and hence must be
  finite by compactness of $T$; thus every nonzero eigenspace is finite-dimensional.
  Likewise, if infinitely many distinct eigenvalues satisfied $abs(lambda_n) >= epsilon > 0$,
  unit eigenvectors $e_n$ for distinct eigenvalues would be orthonormal by (a) and satisfy
  $norm(T e_n - T e_m)^2 = lambda_n^2 + lambda_m^2 >= 2 epsilon^2$, contradicting
  compactness of $T$. Hence the nonzero eigenvalues form an at most countable set that can
  accumulate only at $0$.

  (c) If $T = 0$ take $P_0 = I$ and the empty orthonormal family. Otherwise set $H_0 = H$
  and iterate inductively: at stage $k >= 1$, if $T_(k-1) := T|_(H_(k-1)) = 0$, stop (putting
  $H_m = H_(k-1)$); otherwise $s_k := norm(T_(k-1)) > 0$, and @co4-u4-lem-eigenvector
  (whose proof works verbatim over $RR$ as well as $CC$ since $lr(chevron.l T x, x chevron.r) in RR$)
  gives an eigenvalue of $T_(k-1)$ equal to $s_k$ or $-s_k$. Set
  $
    E_k := op("ker")(T_(k-1) - s_k I) + op("ker")(T_(k-1) + s_k I) subset.eq H_(k-1).
  $
  By (a) and (b), $E_k$ is an orthogonal sum of two finite-dimensional eigenspaces; choose
  an orthonormal basis for each nonzero summand and append those finitely many eigenvectors
  to $(e_n)$. Let $H_k = H_(k-1) inter E_k^perp$. Because $T_(k-1)$ is self-adjoint on
  $H_(k-1)$ and leaves $E_k$ invariant, it leaves $H_k$ invariant, so $T_k := T|_(H_k)$ is
  compact and self-adjoint with $norm(T_k) <= s_k$; if $norm(T_k) = s_k$,
  @co4-u4-lem-eigenvector would yield an eigenvector in $H_k$ of eigenvalue $plus.minus s_k$,
  contradicting $H_k perp E_k$. Thus the distinct spectral moduli $s_1 > s_2 > dots > 0$
  removed across successive rounds strictly decrease (while eigenvectors drawn from the
  same $E_k$ share modulus $s_k$, as for $T = I$ on $CC^2$). If the recursion stops at
  $T_m = 0$, then $H_m = op("ker") T$; if it runs indefinitely, then $s_k -> 0$ by (b),
  every $y in inter.big_(k=0)^infinity H_k$ satisfies $norm(T y) <= s_(k+1) norm(y) -> 0$,
  and every $z in op("ker") T$ is orthogonal to all nonzero eigenvectors by (a), so
  $inter.big_(k=0)^infinity H_k = op("ker") T$. Because only countably many rounds occur,
  $(e_n)$ is countable even when $H$ is nonseparable (with no transfinite selection needed)
  and is maximal orthonormal in $(op("ker") T)^perp$ (any $y in (op("ker") T)^perp$
  orthogonal to all $e_n$ lies in $inter.big_k H_k = op("ker") T$, so $y = 0$). Splitting
  $x = P_0 x + (x - P_0 x)$ via @co4-u4-thm-projection and applying @co4-u4-thm-bessel(b)
  on $(op("ker") T)^perp$ yields both formulas.

  *Omitted step:* Verifying in (b) that every nonzero spectral point of a compact operator
  is an eigenvalue; see 18.102 #("\u{00A7}")#("\u{00A7}")6.2--6.3.
]

== Four Failures of Finite-Dimensional Intuition <co4-u4-sec-counterexamples>

Every infinite-dimensional normed space separates algebraic linear algebra from functional
analysis. The examples below pinpoint which finite-dimensional theorems break and which
hypotheses rescue them.

#example("A discontinuous functional from a Hamel basis")[
  A _Hamel basis_ is a maximal linearly independent subset $cal(B) subset.eq X$; every
  vector is a unique finite linear combination of elements of $cal(B)$, and Zorn's lemma
  produces one. Let $X$ be an infinite-dimensional normed space and choose distinct unit
  vectors $b_1, b_2, dots in cal(B)$ ($norm(b_n) = 1$, rescaling basis vectors if needed).
  Define $f(b_n) = n$, set $f(b) = 0$ on all other elements of $cal(B)$, and extend by
  linearity through the unique finite expansions. Then $f in X^("alg")$ satisfies
  $f(b_n) = n$ with $norm(b_n) = 1$, so $f$ is unbounded and discontinuous. Thus
  $X^* != X^("alg")$ for every infinite-dimensional normed space.
] <co4-u4-ex-hamel>

#lemma("Closed kernel forces continuity")[
  A nonzero linear functional $f : X -> K$ on a normed space is continuous iff $op("ker") f$
  is closed in $X$.
] <co4-u4-lem-kernel>

#proof[
  If $f$ is continuous, $op("ker") f = f^(-1)({0})$ is closed. Conversely, suppose
  $op("ker") f$ is closed and $f$ is discontinuous. Then $f$ is unbounded on the unit ball:
  choose $x_n$ with $norm(x_n) <= 1$ and $abs(f(x_n)) >= n$, and put $z_n = x_n / f(x_n)$.
  Then $f(z_n) = 1$ and $norm(z_n) <= 1/n -> 0$. Since $f(z_n - z_1) = 0$, the points
  $z_n - z_1$ lie in $op("ker") f$ and converge to $-z_1$; closedness forces $-z_1 in
  op("ker") f$, contradicting $f(z_1) = 1$.
]

Thus the kernel of the discontinuous functional in @co4-u4-ex-hamel is a dense hyperplane:
its closure is a subspace strictly larger than $op("ker") f$, hence all of $X$.

#example("A continuous bijection with discontinuous inverse")[
  Let $X = (C[0, 1], norm(dot)_infinity)$ and $Y = (C[0, 1], norm(dot)_1)$, where
  $
    norm(f)_1 = integral_0^1 abs(f(t)) dif t.
  $
  The identity map $op("id") : X -> Y$ is linear, bijective, and bounded since
  $norm(f)_1 <= norm(f)_infinity$. Its inverse is unbounded: $f_n (t) = t^n$ satisfies
  $norm(f_n)_infinity = 1$ while $norm(f_n)_1 = 1/(n + 1) -> 0$. Hence $op("id")$ is a
  continuous bijection with discontinuous inverse and is not an open map.

  The completeness hypothesis of @co4-u4-thm-omt fails in $Y$: the continuous piecewise
  linear functions $h_n$ equal to $1$ on $[0, 1/2]$, linear from $1$ to $0$ on
  $[1/2, 1/2 + 1/n]$, and $0$ afterwards form a $norm(dot)_1$-Cauchy sequence whose limit
  in $L^1[0, 1]$ (Chapter 9) is the discontinuous step function $bold(1)_([0, 1/2])$, outside
  $C[0, 1]$.
] <co4-u4-ex-inverse-map>

Together with @co3-ex-bounded-not-compact (non-compactness of the closed unit ball of
$C[0, 1]$) and @co4-u4-ex-spectrum-toy (spectral points need not be eigenvalues), these
counterexamples account for all four failures of finite-dimensional intuition announced at
the start of the chapter.

== Worked Example: The Diagonal Operator on $ell^2$ <co4-u4-sec-diagonal>

#example([The diagonal operator $T e_n = e_n / n$])[
  Let $H = ell^2(CC)$ with orthonormal basis $(e_n)_(n >= 1)$; define $T$ by
  $
    T x = sum_(n=1)^infinity (x_n / n) e_n
    quad text("for") quad
    x = sum_(n=1)^infinity x_n e_n in ell^2(CC).
  $
  _Bounded and norm._ Since $sum_(n=1)^infinity abs(x_n)^2 / n^2 <= sum_(n=1)^infinity
  abs(x_n)^2$, $T$ is well defined with $norm(T x) <= norm(x)$, so $norm(T) <= 1$; and
  $T e_1 = e_1$ gives $norm(T) = 1$, attained.

  _Adjoint._ For $x, y in H$,
  $lr(chevron.l T x, y chevron.r) = sum_n (x_n / n) overline(y_n) = sum_n x_n overline(y_n / n)
  = lr(chevron.l x, T y chevron.r)$, so $T^* = T$ and $T$ is self-adjoint.

  _Compactness._ Let $P_N$ project onto $op("span"){e_1, dots, e_N}$. Then $P_N T$ has
  finite rank and $norm(T - P_N T) = sup_(n > N) 1/n = 1/(N + 1) -> 0$, so $T$ is a norm
  limit of finite-rank operators, hence compact.

  _Eigenvalues._ $T e_n = (1/n) e_n$, so each $1/n$ is an eigenvalue. If $T x = lambda x$,
  then $(1/n - lambda) x_n = 0$ for all $n$; if $lambda in.not {1/n : n >= 1}$ then $x = 0$.
  Hence the eigenvalues are precisely ${1/n : n >= 1}$.

  _Spectrum._ $T$ is injective since $T x = 0$ forces every $x_n = 0$. Yet it is not
  surjective: $y$ with $y_n = 1/n$ lies in $ell^2$, while $T x = y$ would require
  $x_n = n y_n = 1$ for all $n$, not in $ell^2$. Hence $0 in sigma(T)$ although $0$ is not an
  eigenvalue, and $op("im") T$ is dense (containing all finite sequences) yet not closed.
  If $lambda in.not {0} union {1/n | n >= 1}$, then $delta = inf_n abs(lambda - 1/n) > 0$
  and the diagonal operator with entries $1/(lambda - 1/n)$ is bounded of norm $1/delta$
  and inverse to $lambda I - T$. Therefore
  $
    sigma(T) = {0} union {1/n | n >= 1},
  $
  which is compact with unique accumulation point $0$.

  _Spectral radius._ $T^k e_n = n^(-k) e_n$, so $norm(T^k) = 1$ for every $k >= 1$ and
  $r(T) = lim_(k -> infinity) norm(T^k)^(1/k) = 1 = norm(T)$, matching
  @co4-u4-thm-spectral-radius and @co4-u4-thm-spectral(b).
] <co4-u4-ex-diagonal>

== Connections <co4-u4-sec-connections>

Part IV develops linear algebra over a field: bases, dual spaces, the finite-dimensional
spectral theorem, and automatic boundedness of linear maps. @co4-u4-prop-finite-dim explains
why that theory is purely algebraic, and each example in @co4-u4-sec-counterexamples
isolates a step that silently used finite dimension. Within Part V,
#part-ref(<co4-unit-homalg>, [Part V's homological-algebra chapter]) observes that Banach
spaces with bounded maps form an additive category that is not abelian. The cokernel of
$T : X -> Y$ is the Banach quotient $Y slash overline(op("im") T)$: a bounded map out of
$Y$ vanishing on $op("im") T$ also vanishes on its closure. The diagonal operator in
@co4-u4-ex-diagonal is injective with dense proper range, hence both a monomorphism and
an epimorphism, yet it is not an isomorphism.

The general theory of operators on Banach spaces---unbounded operators and their domains,
the resolvent as an analytic function, the general proof of @co4-u4-thm-spectral-radius(d),
the spectral theorem for bounded self-adjoint and normal operators, the continuous
functional calculus, and Fredholm operators---is developed in @p5-note-operators. The spaces
$L^p (mu)$, their duality, weak topologies, and the Banach--Alaoglu theorem are treated in
#note-ref(<p5-note-lp>, [Part VI's Extended Note on Lp spaces and weak topologies])\; here
only the Hilbert-space case appears, where @co4-u4-thm-riesz makes the dual concrete and
prepares for Chapter 9's construction of $L^p$ and proof of Radon--Nikodym.

#key-idea[
  Without finite dimension, unit balls fail compactness and linear maps can be unbounded.
  Completeness restores uniform bounds and open mappings via Baire category; inner-product
  geometry yields orthogonal projections and identifies $H^*$ with $H$; Hahn--Banach supplies
  separating functionals without completeness; and Gelfand's spectral radius formula
  $r(T) = lim_(k -> infinity) norm(T^k)^(1/k)$ governs asymptotic operator growth.
]

#reference-note[
  18.102 #("\u{00A7}")#("\u{00A7}")1.4--1.5, #("\u{00A7}")#("\u{00A7}")2.1--2.3, #("\u{00A7}")#("\u{00A7}")5.1--5.3, and #("\u{00A7}")#("\u{00A7}")6.1--6.3 are the primary references for this
  chapter (recorded in `frontmatter/reading-map.typ`). The omitted Fredholm-alternative step in
  @co4-u4-thm-spectral(b) is proved in 18.102 #("\u{00A7}")#("\u{00A7}")6.2--6.3, and the infinite-dimensional complex
  resolvent estimates in @co4-u4-thm-spectral-radius(d) appear in 18.102 #("\u{00A7}")6.1 (Theorem 6.8)
  and @co4-xc-thm-spectral-radius. For the structural unification of commutative $C^*$-algebras with compact Hausdorff spaces---placing the continuous functional calculus beside Stone duality and affine schemes---see #note-ref(<p6-note-gelfand>, [Part VI's Extended Note on Gelfand--Naimark duality]).
]

== Exercises

#exercise("Equivalent and inequivalent norms (foundational)")[
  On $C[0,1]$ let $norm(f)_infinity = sup_t abs(f(t))$ and define $norm(f)_1$ by
  $
    norm(f)_1 = integral_0^1 abs(f(t)) dif t.
  $
  (a) Prove $norm(f)_1 <= norm(f)_infinity$.
  (b) Show no constant $C$ satisfies $norm(f)_infinity <= C norm(f)_1$ for all $f$, using $f_n (t) = t^n$. (c) Deduce that the norms are inequivalent, that
  $
    op("id") : (C[0,1], norm(dot)_infinity) -> (C[0,1], norm(dot)_1)
  $
   is a continuous bijection with discontinuous inverse, and decide which space is complete.
] <co4-u4-exer-norms>

#exercise("The unilateral shift")[
  On $ell^2$ define $(U x)_1 = 0$ and $(U x)_(n+1) = x_n$. (a) Show $norm(U) = 1$ and $norm(U x) = norm(x)$. (b) Compute $U^*$ and verify
  $U^* U = I$ while $U U^*$ is the orthogonal projection onto ${e_1}^perp$. (c) Show $U$ has no eigenvectors and is not unitary, although it is an isometry.
] <co4-u4-exer-shift>

#exercise([An orthogonal projection in $L^2 [0,1]$])[
  Let $M = op("span"){1, x} subset.eq L^2 [0,1]$ with inner product defined by
  $
    lr(chevron.l  f, g  chevron.r) = integral_0^1 f(t) overline(g(t)) dif t.
  $
  Compute
  the orthogonal projection $P$ onto $M$ in the form $(P f)(x) = a + b x$, with $a, b$ in terms of $integral_0^1 f$ and $integral_0^1 t f(t) dif t$. Verify $P^2 = P$, $P^* = P$ and $norm(P) = 1$.
] <co4-u4-exer-projection>

#exercise("A Hahn\u{2013}Banach distance functional")[
  Let $M$ be a closed linear subspace of a normed space $X$ over $K in {RR, CC}$,
  $x in X without M$, and $d = op("dist")(x, M) > 0$. Prove that there is $F in X^*$ with
  $F|_M = 0$, $F(x) = d$, and $norm(F) = 1$. (Construct $F$ first on $M + K x$ and use
  @co4-u4-cor-norming.)
] <co4-u4-exer-hb-distance>

#exercise("Pointwise limits of bounded operators")[
  Let $X$ be Banach, $Y$ normed, and $T_n in B(X,Y)$ such that $T_n x$ converges for every $x$. Prove $sup_n norm(T_n) < infinity$, that
  $T x = lim_n T_n x$ defines $T in B(X,Y)$, and that
  $
    norm(T) <= liminf_n norm(T_n).
  $
  Where is completeness of $X$ used?
] <co4-u4-exer-ubp-limit>

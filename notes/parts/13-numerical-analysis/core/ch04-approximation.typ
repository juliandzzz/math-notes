#import "/notes/common/template.typ": (
  corollary, definition, example, exercise, key-idea, lemma, prerequisites,
  proof, proof-sketch, proposition, recall, reference-note, remark, theorem,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/common/tables.typ": guide-table
#import "@preview/lilaq:0.6.0" as lq

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.1fr, 1.85fr, 1.15fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

#let na-runge-f(x) = 1 / (1 + 25 * x * x)
#let na-runge-x = range(241).map(i => -1 + 2 * i / 240)
#let na-runge-nodes(method, n) = range(n + 1).map(j => {
  if method == "equispaced" { -1 + 2 * j / n }
  else { calc.cos(j * calc.pi / n) }
})
#let na-runge-weights(method, n) = range(n + 1).map(j => {
  let alternating = if calc.even(j) { 1 } else { -1 }
  if method == "equispaced" { alternating * calc.binom(n, j) }
  else { alternating * (if j == 0 or j == n { 0.5 } else { 1 }) }
})
#let na-runge-evaluate(x, nodes, weights) = {
  let hit = nodes.enumerate().find(((j, node)) => calc.abs(x - node) < 1e-10)
  if hit != none { return na-runge-f(hit.at(1)) }
  let terms = nodes.zip(weights)
  let numerator = terms.fold(0.0, (sum, pair) => {
    let node = pair.at(0)
    let weight = pair.at(1)
    sum + weight * na-runge-f(node) / (x - node)
  })
  let denominator = terms.fold(0.0, (sum, pair) => {
    let node = pair.at(0)
    let weight = pair.at(1)
    sum + weight / (x - node)
  })
  numerator / denominator
}
#let na-runge-interpolant(method, n) = {
  let nodes = na-runge-nodes(method, n)
  let weights = na-runge-weights(method, n)
  na-runge-x.map(x => na-runge-evaluate(x, nodes, weights))
}
#let na-runge-equi-8 = na-runge-interpolant("equispaced", 8)
#let na-runge-equi-16 = na-runge-interpolant("equispaced", 16)
#let na-runge-cheb-8 = na-runge-interpolant("chebyshev", 8)
#let na-runge-cheb-16 = na-runge-interpolant("chebyshev", 16)
#let na-runge-reference-color = rgb("#333333")
#let na-runge-equi8-color = rgb("#d48a37")
#let na-runge-equi16-color = rgb("#bd4b43")
#let na-runge-cheb8-color = rgb("#3676a3")
#let na-runge-cheb16-color = rgb("#2c8064")

= Polynomial Interpolation and Approximation <na-unit-approximation>

Given $n + 1$ measurements $(x_i, f(x_i))$ at distinct points, there is a unique
polynomial $p_n$ of degree at most $n$ passing through every data point. It is natural
to expect that sampling more equally spaced points locks $p_n$ ever closer onto a smooth
curve $f$. Yet for the completely smooth function $f(x) = 1/(1 + 25 x^2)$ on $[-1, 1]$,
interpolating at equally spaced nodes produces wild oscillations near $plus.minus 1$ that
diverge to infinity as $n -> infinity$---even though polynomials can approximate $f$
uniformly to arbitrary accuracy.

Why can exact interpolation fail between nodes even as the degree grows? Because
interpolation accuracy depends separately on the *node geometry* (governed by the
Lebesgue constant and nodal polynomial), the *evaluation algorithm* (monomial vs.
barycentric), and whether matching noisy samples pointwise should be replaced by discrete
least squares or orthogonal spectral projection.

#prerequisites[
  - *Formal Part XIII Core:* Conditioning and backward stability (@na-def-condition,
    @na-ex-normal-equations).
  - *Formal Part IV and Part VI Core:* Uniform norm and $C[a, b]$ (#part-ref(<ra-u02-def-uniform-conv>,
    [Part VI, Chapter 2])); Rolle's theorem (#part-ref(<ra-u03-thm-rolle>, [Part VI,
    Chapter 3])); and from Part IV, Chapter 5 (#part-ref(<co3-def-inner-product>, [inner
    products]), #part-ref(<co3-thm-gram-schmidt>, [Gram--Schmidt orthogonalization])).
  - *Informal intuition (for motivation only):* Polynomial curve fitting and Fourier
    series.
]

#reading-guide((
  (
    [Lagrange, Newton, and barycentric interpolation],
    [Trefethen [T], polynomial interpolants and barycentric evaluation],
    [@na-def-lagrange, @na-thm-interpolation, @na-form-barycentric],
  ),
  (
    [Lebesgue constant, Chebyshev nodes, and Runge phenomenon],
    [Trefethen [T], Lebesgue constants and Chebyshev convergence],
    [@na-def-lebesgue, @na-prop-chebyshev-minimax, @na-ex-runge],
  ),
  (
    [Least squares and spectral approximation],
    [Trefethen [T], orthogonal series; Trefethen and Bau [TB], QR least squares],
    [@na-def-least-squares, @na-def-spectral-expansion],
  ),
))

== Interpolation representations and the Cauchy remainder

A polynomial interpolant is unique as an abstract element of
$cal(P)_n = op("span"){1, x, dots.c, x^n}$, yet *how* we represent and evaluate $p_n$
dramatically alters operation count and numerical conditioning.

#definition("Polynomial interpolant and Lagrange basis")[
  Given $n + 1$ distinct nodes $x_0, dots.c, x_n in [a, b]$, the *Lagrange basis
  polynomials* are
  $
    ell_i (x) = product_(j=0, j != i)^n (x - x_j) / (x_i - x_j), quad i = 0, dots.c, n,
  $
  each of degree $n$ and satisfying $ell_i (x_k) = delta_(i k)$. The *Lagrange form* of the
  degree-$<= n$ interpolant to data $(x_i, f(x_i))$ is
  $
    p_n (x) = sum_(i=0)^n f(x_i) ell_i (x).
  $
] <na-def-lagrange>

#example("Quadratic Lagrange interpolant by hand")[
  Find the quadratic polynomial passing through $(-1, 2)$, $(0, 1)$, and $(1, 4)$. The
  Lagrange basis polynomials on $x_0 = -1, x_1 = 0, x_2 = 1$ are
  $
    ell_0(x) = ((x - 0)(x - 1)) / ((-1 - 0)(-1 - 1)) = 1/2 x(x - 1),
  $
  $
    ell_1(x) = ((x + 1)(x - 1)) / ((0 + 1)(0 - 1)) = 1 - x^2, quad ell_2(x) = ((x + 1)(x - 0)) / ((1 + 1)(1 - 0)) = 1/2 x(x + 1).
  $
  Taking the linear combination $p_2(x) = 2 ell_0(x) + 1 ell_1(x) + 4 ell_2(x)$ yields
  $
    p_2(x) = x(x - 1) + (1 - x^2) + 2 x(x + 1) = 2 x^2 + x + 1,
  $
  which satisfies $p_2(-1) = 2$, $p_2(0) = 1$, and $p_2(1) = 4$.
] <na-ex-lagrange-hand>

Recomputing all $ell_i$ whenever a new node $x_(n+1)$ arrives wastes work. Expressing the
same polynomial in the nested *Newton basis* lets us append one node at a time in $O(n)$
operations.

#definition("Divided differences and Newton form")[
  For distinct nodes $x_0, dots.c, x_n$ and values $f(x_i)$, the *zeroth divided
  difference* is $f[x_i] = f(x_i)$, and for $k >= 1$ the *$k$-th divided difference* is
  defined recursively by
  $
    f[x_i, dots.c, x_(i+k)] = (f[x_(i+1), dots.c, x_(i+k)] - f[x_i, dots.c, x_(i+k-1)]) / (x_(i+k) - x_i).
  $
  The *Newton form* of the interpolant is
  $
    p_n (x) = f[x_0] + sum_(k=1)^n f[x_0, dots.c, x_k] product_(j=0)^(k-1) (x - x_j),
  $
  which updates incrementally as
  $
    p_(n+1)(x) = p_n (x) + f[x_0, dots.c, x_(n+1)] product_(j=0)^n (x - x_j).
  $
] <na-def-newton-interp>

#example("Incremental Newton divided-difference table")[
  On the data $(-1, 2), (0, 1), (1, 4)$ from @na-ex-lagrange-hand, the divided
  differences are $f[-1, 0] = (1 - 2)/(0 - (-1)) = -1$,
  $f[0, 1] = (4 - 1)/(1 - 0) = 3$, and
  $f[-1, 0, 1] = (3 - (-1))/(1 - (-1)) = 2$. Hence
  $
    p_2(x) = 2 - (x + 1) + 2(x + 1) x = 2 x^2 + x + 1.
  $
  If a fourth point $(2, 11)$ arrives, only one new upward diagonal is computed:
  $f[1, 2] = (11 - 4)/(2 - 1) = 7$, $f[0, 1, 2] = (7 - 3)/(2 - 0) = 2$, and
  $f[-1, 0, 1, 2] = (2 - 2)/(2 - (-1)) = 0$, showing immediately that $p_2(2) = 11$
  already holds.
] <na-ex-newton-table>

#theorem("Polynomial interpolation at distinct nodes")[
  Given distinct nodes $x_0, dots.c, x_n$ and values $f(x_i)$, there is a unique
  polynomial $p_n in cal(P)_n$ interpolating the data:
  $
    exists! p_n in cal(P)_n, forall i in {0, dots.c, n}, quad p_n (x_i) = f(x_i).
  $
  If $f in C^(n+1)[a, b]$ and the nodes lie in $[a, b]$, then for every $x in [a, b]$
  there exists $xi_x in [a, b]$ such that
  $
    forall x in [a, b], exists xi_x in [a, b], quad f(x) - p_n (x) = (f^((n+1))(xi_x)) / (n + 1)! product_(i=0)^n (x - x_i).
  $
] <na-thm-interpolation>

*Proof strategy.* Existence comes from the Lagrange formula (@na-def-lagrange), and
uniqueness follows because the difference of two interpolants has degree at most $n$ and
$n + 1$ distinct roots. For the remainder at $x$ outside the nodes, force an auxiliary
function $phi(t) = f(t) - p_n (t) - c product_i (t - x_i)$ to vanish at $n + 2$ points
and apply Rolle's theorem $n + 1$ times.

#proof[
  The Lagrange polynomial $p_n (x) = sum_(i=0)^n f(x_i) ell_i (x)$ has degree at most $n$ and
  satisfies $p_n (x_k) = f(x_k)$ because $ell_i (x_k) = delta_(i k)$. If $q_n$ is another
  polynomial of degree at most $n$ interpolating the same data, then $p_n - q_n$ has
  degree at most $n$ and vanishes at the $n + 1$ distinct points $x_0, dots.c, x_n$, so
  $p_n - q_n equiv 0$.

  For the remainder, if $x = x_k$ for some node then both sides vanish for any
  $xi_x in [a, b]$. Otherwise fix $x in [a, b] without {x_0, dots.c, x_n}$, write
  $omega_(n+1)(t) = product_(i=0)^n (t - x_i)$, and set
  $c = (f(x) - p_n (x)) / (omega_(n+1)(x))$. Define
  $
    phi(t) = f(t) - p_n (t) - c omega_(n+1)(t), quad t in [a, b].
  $
  Then $phi in C^(n+1)[a, b]$ vanishes at the $n + 2$ distinct points
  $x_0, dots.c, x_n, x$. Applying Rolle's theorem (#part-ref(<ra-u03-thm-rolle>,
  [Part VI, Chapter 3])) repeatedly shows $phi'$ has at least $n + 1$ distinct zeros in
  $(a, b)$, $phi''$ has at least $n$, and inductively $phi^((n+1))$ has at least one zero
  $xi_x in (a, b)$. Because $deg(p_n) <= n$, $p_n^((n+1)) equiv 0$, while
  $omega_(n+1)^((n+1)) equiv (n + 1)!$. Therefore
  $0 = phi^((n+1))(xi_x) = f^((n+1))(xi_x) - c (n + 1)!$, yielding
  $c = (f^((n+1))(xi_x)) / (n + 1)!$ and the stated remainder.
]

Once weights are precomputed, evaluating $p_n (x)$ directly from @na-def-lagrange costs
$O(n^2)$ flops per point. Factoring out $omega_(n+1)(x)$ and dividing by the interpolant
of the constant function $1 = sum_(i=0)^n ell_i (x)$ produces the *barycentric*
evaluation form in $O(n)$ flops per point.

#definition("Barycentric interpolation forms")[
  Define the *barycentric weights* $w_i = 1 / product_(j=0, j != i)^n (x_i - x_j)$ for
  $i = 0, dots.c, n$. Then for $x != x_i$, the *first barycentric formula* is
  $
    p_n (x) = omega_(n+1)(x) sum_(i=0)^n (w_i f(x_i)) / (x - x_i),
  $
  and dividing by the constant-interpolant identity
  $
    1 = omega_(n+1)(x) sum_(i=0)^n w_i / (x - x_i)
  $
  yields the *second barycentric formula*
  $
    p_n (x) = (sum_(i=0)^n (w_i f(x_i)) / (x - x_i)) / (sum_(i=0)^n w_i / (x - x_i)),
  $
  with $p_n (x_i) = f(x_i)$ at each node.
] <na-def-barycentric>

#remark("Second barycentric formula")[
  The plotting code above applies this formula and returns the data value directly at a
  node. Moreover, common nonzero factors in $w_i$ cancel between numerator and
  denominator, avoiding overflow/underflow in $omega_(n+1)(x)$ and giving backward-stable
  $O(n)$ evaluation whenever the node set itself is well-conditioned.
] <na-form-barycentric>

== Conditioning, Chebyshev nodes, and the Runge phenomenon

The remainder in @na-thm-interpolation isolates node geometry inside the nodal product
$omega_(n+1)(x)$ assuming exact data. When data $f(x_i)$ carry perturbations or when we
compare $p_n$ against the best uniform polynomial approximation, sensitivity is governed
by the *Lebesgue constant*.

#definition("Interpolation operator and Lebesgue constant")[
  Fix distinct nodes $x_0, dots.c, x_n in [a, b]$. The *interpolation operator*
  $cal(I)_n : C[a, b] -> cal(P)_n$ maps $f |-> sum_(i=0)^n f(x_i) ell_i$. Its *Lebesgue
  function* and *Lebesgue constant* are
  $
    lambda_n (x) = sum_(i=0)^n abs(ell_i (x)), quad Lambda_n = max_(x in [a, b]) lambda_n (x).
  $
] <na-def-lebesgue>

#proposition("Lebesgue near-optimality bound")[
  Equipped with the uniform norm $norm(f)_infinity = max_(x in [a, b]) abs(f(x))$, the
  interpolation operator satisfies $norm(cal(I)_n)_infinity = Lambda_n$. Consequently, for
  every $f in C[a, b]$,
  $
    norm(f - cal(I)_n f)_infinity <= (1 + Lambda_n) E_n (f), quad E_n (f) := inf_(q in cal(P)_n) norm(f - q)_infinity.
  $
] <na-prop-lebesgue>

*Proof strategy.* Show $norm(cal(I)_n f)_infinity <= Lambda_n norm(f)_infinity$ by the
triangle inequality, then saturate the bound by evaluating at a maximizer $x_*$ of
$lambda_n$ on a continuous piecewise-linear function matching $op("sign")(ell_i (x_*))$. For
the Lebesgue inequality, use the projection property $cal(I)_n q = q$ for every
$q in cal(P)_n$.

#proof[
  For any $f in C[a, b]$ and $x in [a, b]$,
  $
    abs((cal(I)_n f)(x)) <= sum_(i=0)^n abs(f(x_i)) abs(ell_i (x)) <= norm(f)_infinity lambda_n (x) <= Lambda_n norm(f)_infinity,
  $
  so $norm(cal(I)_n)_infinity <= Lambda_n$. Conversely, pick $x_* in [a, b]$ attaining
  $Lambda_n = lambda_n (x_*)$, and let $g in C[a, b]$ be the continuous piecewise-linear
  function taking values $g(x_i) = op("sign")(ell_i (x_*))$ at the nodes (choose either sign
  where $ell_i (x_*) = 0$), linear between adjacent nodes and constant outside $[min x_i, max x_i]$.
  $norm(g)_infinity = 1$ and
  $
    (cal(I)_n g)(x_*) = sum_(i=0)^n abs(ell_i (x_*)) = Lambda_n,
  $
  proving $norm(cal(I)_n)_infinity = Lambda_n$.
  Finally, for every $q in cal(P)_n$, uniqueness in @na-thm-interpolation gives
$cal(I)_n q = q$, so
  $
    norm(f - cal(I)_n f)_infinity &= norm(f - q - cal(I)_n (f - q))_infinity \
                                  &<= norm(f - q)_infinity + norm(cal(I)_n)_infinity norm(f - q)_infinity = (1 + Lambda_n) norm(f - q)_infinity.
  $
  Taking the infimum over $q in cal(P)_n$ establishes the bound.
]

How should we choose nodes on $[-1, 1]$ to keep both the nodal product
$abs(omega_(n+1)(x))$ and the Lebesgue constant $Lambda_n$ small? Clustering nodes near
the endpoints $plus.minus 1$ via projections of equally spaced angles on the unit circle
yields the Chebyshev family.

#definition("Chebyshev polynomials and Chebyshev nodes")[
  For $n >= 0$ and $x in [-1, 1]$, the *Chebyshev polynomial of degree $n$* is
  $T_n (x) = cos(n arccos x)$, equivalently generated by $T_0(x) = 1$, $T_1(x) = x$, and
  $T_(n+1)(x) = 2 x T_n (x) - T_(n-1)(x)$ for $n >= 1$. For $n >= 1$, its $n$ roots
  $cos((2 j + 1) pi / (2 n))$ ($j = 0, dots.c, n - 1$) are the *Chebyshev nodes*, and its
  $n + 1$ extrema $cos(j pi / n)$ ($j = 0, dots.c, n$) are the *Chebyshev--Lobatto nodes*.
] <na-def-chebyshev>

Notice from $T_(n+1)(x) = 2 x T_n (x) - T_(n-1)(x)$ that the leading coefficient of $T_n$
is $2^(n-1)$ for $n >= 1$, so $tilde(T)_n (x) = 2^(1-n) T_n (x)$ is monic. Remarkably, its
roots minimize the maximum norm of the nodal polynomial $omega_n$ in @na-thm-interpolation.

#proposition("Minimax property of Chebyshev nodal polynomial")[
  Among all monic polynomials $q$ of degree $n >= 1$, the scaled Chebyshev polynomial
  $tilde(T)_n (x) = 2^(1-n) T_n (x)$ uniquely minimizes $norm(q)_infinity$ on $[-1, 1]$,
  attaining $norm(tilde(T)_n)_infinity = 2^(1-n)$:
  $
    forall q "monic of degree" n, quad (q != tilde(T)_n ==> norm(q)_infinity > norm(tilde(T)_n)_infinity = 2^(1-n)).
  $
] <na-prop-chebyshev-minimax>

*Proof strategy.* At the $n + 1$ Chebyshev--Lobatto points $t_j = cos(j pi / n)$ where
$tilde(T)_n (t_j) = (-1)^j 2^(1-n)$, any monic competitor $q$ of degree $n$ with
$norm(q)_infinity <= 2^(1-n)$ forces $(-1)^j d(t_j) >= 0$ for $d = tilde(T)_n - q$ of
degree at most $n - 1$. Expanding $d$ by Lagrange interpolation at the descending nodes
$t_0 > dots.c > t_n$ makes its vanishing $x^n$ coefficient $sum_(j=0)^n w_j d(t_j) = 0$ a
sum of nonnegative terms, forcing $d$ to vanish at all $n + 1$ points and hence
identically.

#proof[
  Order the Chebyshev--Lobatto points $t_j = cos(j pi / n)$ ($j = 0, dots.c, n$) as
  $1 = t_0 > t_1 > dots.c > t_n = -1$. Because $T_n (t_j) = cos(j pi) = (-1)^j$ and
  $abs(T_n (x)) <= 1$ on $[-1, 1]$, we have $tilde(T)_n (t_j) = (-1)^j 2^(1-n)$ and
  $norm(tilde(T)_n)_infinity = 2^(1-n)$. Suppose a monic polynomial $q$
  of degree $n$ satisfies $norm(q)_infinity <= 2^(1-n)$. Then
  $d(x) := tilde(T)_n (x) - q(x)$ has degree at most $n - 1$ (since the $x^n$ terms
  cancel) and satisfies
  $
    (-1)^j d(t_j) = 2^(1-n) - (-1)^j q(t_j) >= 0, quad j = 0, dots.c, n.
  $
  Because $deg(d) <= n - 1 < n$, uniqueness of the degree-$<= n$ interpolant
  (@na-thm-interpolation) expresses $d$ as its Lagrange interpolant
  (@na-def-lagrange) at the $n + 1$ distinct nodes $t_0, dots.c, t_n$. Extracting the
  coefficient of $x^n$ (which must be zero since $deg(d) < n$) yields
  $
    sum_(j=0)^n w_j d(t_j) = 0, quad w_j := 1 / product_(i=0, i != j)^n (t_j - t_i),
  $
  where $w_j$ are the barycentric weights (@na-def-barycentric). Because
  $t_0 > t_1 > dots.c > t_n$, the product in $w_j$ has $j$ negative factors ($i < j$)
  and $n - j$ positive factors ($i > j$), so $w_j = (-1)^j abs(w_j)$ with
  $abs(w_j) > 0$. Hence every summand $w_j d(t_j) = abs(w_j)(-1)^j d(t_j)$ is
  nonnegative, so every term vanishes and $d(t_j) = 0$ for all $j = 0, dots.c, n$.
  Since a polynomial of degree at most $n - 1$ with $n + 1$ distinct zeros is
  identically zero, $d equiv 0$, i.e., $q = tilde(T)_n$. Therefore any monic
  competitor $q != tilde(T)_n$ of degree $n$ satisfies
  $norm(q)_infinity > 2^(1-n) = norm(tilde(T)_n)_infinity$.
]

On $[-1, 1]$, equispaced nodes suffer exponential Lebesgue growth
$Lambda_n ~ 2^(n+1) / (e n log n)$ as $n -> infinity$, whereas Chebyshev and
Chebyshev--Lobatto nodes keep $Lambda_n <= (2/pi) log(n + 1) + 1$. This geometric
contrast explains the celebrated Runge phenomenon.

#example("Runge phenomenon")[
  For the analytic function $f(x) = 1/(1 + 25 x^2)$ on $[-1, 1]$, polynomial
  interpolation at equally spaced nodes fails to converge in $norm(dot)_infinity$ as
  $n -> infinity$. Equispaced nodes have an exponentially growing Lebesgue constant;
  for this particular function the complex poles at $plus.minus i/5$ lead to growing
  endpoint oscillations. By contrast, Chebyshev-type nodes cluster near $plus.minus 1$,
  keeping $Lambda_n = O(log n)$ and giving uniform geometric convergence for this
  analytic function. These asymptotic behaviors are independent of finite-degree plots.
] <na-ex-runge>

#figure(
  grid(
    columns: 2,
    gutter: 0.35cm,
    lq.diagram(
      width: 5.8cm,
      height: 4.25cm,
      title: [Equispaced nodes],
      xlim: (-1, 1),
      ylim: (-15, 1.5),
      xlabel: [$x$],
      ylabel: [Interpolant],
      legend: (position: bottom + left),
      lq.plot(
        na-runge-x,
        na-runge-x.map(x => na-runge-f(x)),
        mark: none,
        stroke: (paint: na-runge-reference-color, thickness: 0.9pt, dash: "dotted"),
        label: [Exact $f$],
      ),
      lq.plot(
        na-runge-x,
        na-runge-equi-8,
        mark: none,
        stroke: (paint: na-runge-equi8-color, thickness: 1pt, dash: "dashed"),
        label: [$n=8$],
      ),
      lq.plot(
        na-runge-x,
        na-runge-equi-16,
        mark: none,
        stroke: (paint: na-runge-equi16-color, thickness: 1.15pt),
        label: [$n=16$],
      ),
    ),
    lq.diagram(
      width: 5.8cm,
      height: 4.25cm,
      title: [Chebyshev--Lobatto nodes],
      xlim: (-1, 1),
      ylim: (0, 1.08),
      xlabel: [$x$],
      ylabel: [Interpolant],
      legend: (position: bottom + left),
      lq.plot(
        na-runge-x,
        na-runge-x.map(x => na-runge-f(x)),
        mark: none,
        stroke: (paint: na-runge-reference-color, thickness: 0.9pt, dash: "dotted"),
        label: [Exact $f$],
      ),
      lq.plot(
        na-runge-x,
        na-runge-cheb-8,
        mark: none,
        stroke: (paint: na-runge-cheb8-color, thickness: 1pt, dash: "dashed"),
        label: [$n=8$],
      ),
      lq.plot(
        na-runge-x,
        na-runge-cheb-16,
        mark: none,
        stroke: (paint: na-runge-cheb16-color, thickness: 1.15pt),
        label: [$n=16$],
      ),
    ),
  ),
  caption: [Stable barycentric interpolants of $f(x)=1/(1+25x^2)$ on $[-1,1]$ for $n=8,16$. The panels use different vertical scales: the equispaced panel exposes the large endpoint oscillations at $n=16$, while the tighter Chebyshev--Lobatto scale keeps both interpolants and the exact curve distinguishable. Two finite degrees visualize the node effect without proving asymptotic divergence as $n -> infinity$.],
  kind: "plot",
  supplement: [Plot],
  placement: none,
)

Runge's example does not contradict the Weierstrass approximation theorem: polynomials are
dense in $C[a, b]$ in $norm(dot)_infinity$, guaranteeing $E_n (f) -> 0$ as $n -> infinity$
for every continuous $f$. The Lebesgue inequality gives the *sufficient* condition
$(1 + Lambda_n) E_n(f) -> 0$ for interpolation convergence. With Chebyshev nodes,
$Lambda_n = O(log n)$ and Jackson's approximation estimates give convergence for Lipschitz
functions and the general bound $O(n^(-k) log n)$ for $C^k$ functions ($k >= 1$).
Analyticity on an open ellipse containing $[-1, 1]$ gives geometric decay $O(rho^(-n))$
for any Bernstein ellipse parameter $rho > 1$ strictly inside that region.

== Least squares and spectral approximation

#recall("Inner products, Gram\u{2013}Schmidt, and normal equations")[
  In an inner-product space, Gram--Schmidt (#part-ref(<co3-thm-gram-schmidt>, [Part IV,
  Chapter 5])) replaces a linearly independent basis with an orthogonal one. Avoiding the
  normal equations $A^T A x = A^T b$ prevents squaring the design-matrix condition number
  (@na-ex-normal-equations).
]

When data carry measurement noise or outnumber the model degrees of freedom ($m > n + 1$),
forcing an exact interpolant fits noise between nodes. Instead, discrete least squares
projects data onto a lower-dimensional space.

#definition("Discrete least-squares polynomial approximation")[
  Given $m > n + 1$ data points $(x_i, y_i)$ and a polynomial basis
  ${phi_0, dots.c, phi_n}$ of $cal(P)_n$, the *discrete least-squares fit*
  $p(x) = sum_(j=0)^n c_j phi_j (x)$ solves $min_(c in RR^(n+1)) norm(Phi c - y)_2$, where
  $Phi_(i j) = phi_j (x_i)$. In the monomial basis $phi_j (x) = x^j$, $Phi$ is the
  *Vandermonde design matrix*.
] <na-def-least-squares>

High-degree monomials on $[0, 1]$ or $[-1, 1]$ can yield ill-conditioned designs.
A basis orthonormal for the *discrete* inner product at the sample nodes has a design
matrix with orthonormal columns when the samples determine the polynomial coefficients
uniquely. Orthogonality for a continuous inner product alone does not ensure this
property for arbitrary samples. Householder QR solves the discrete problem without
squaring $kappa_2(Phi)$ through the normal equations (@na-ex-normal-equations).

#example("Monomial collinearity versus Legendre orthogonality")[
  On $[-1, 1]$ with $L^2$ inner product
  $
    lr(chevron.l f, g chevron.r) = integral_(-1)^1 f(x) g(x) dif x,
  $
  the even monomials $1, x^2, x^4$ point in increasingly similar directions: the normalized
  angle between $1$ and $x^2$ satisfies
  $
    lr(chevron.l 1, x^2 chevron.r) / (norm(1)_(L^2) norm(x^2)_(L^2)) = (2/3) / (sqrt(2) dot sqrt(2/5)) = sqrt(5)/3 approx 0.745,
  $
  and for $x^10, x^12$ exceeds $0.996$. Applying Gram--Schmidt replaces $x^2$ by
  $P_2(x) = 1/2 (3 x^2 - 1)$, giving $lr(chevron.l P_0, P_2 chevron.r) = 0$ and decoupling
  the coordinates completely.
] <na-ex-monomial-vs-legendre>

Extending orthogonal bases to truncated series gives *spectral approximation* for smooth
functions and differential operators.

#definition("Truncated orthogonal and spectral expansion")[
  Given an orthonormal basis $(phi_k)_(k>=0)$ in a weighted $L^2$ space (such as Fourier
  modes on $[0, 2 pi)$ or normalized Chebyshev polynomials on $[-1, 1]$ with weight
  $(1 - x^2)^(-1/2)$), the *degree-$N$ spectral projection* of $f$ is
  $
    f_N = sum_(k=0)^N lr(chevron.l f, phi_k chevron.r) phi_k.
  $
] <na-def-spectral-expansion>

For analytic periodic functions (Fourier) or analytic functions on $[-1, 1]$
(Chebyshev), spectral coefficients decay geometrically as $N -> infinity$, yielding
faster-than-algebraic convergence in $norm(dot)_infinity$ and $L^2$ until aliasing,
discontinuities, or $O(u)$ roundoff creates an error floor. When these bases discretize
differential operators (Chapter 7), achieving spectral convergence requires matching
regularity and boundary conditions, not merely increasing $N$.

Returning to the opening question, Runge divergence occurs because equispaced
interpolation amplifies errors through an exponentially growing Lebesgue constant
$Lambda_n$, whereas Chebyshev nodes control $Lambda_n = O(log n)$ and barycentric
evaluation keeps $O(n)$ computation stable.

#key-idea[
  Three error mechanisms remain distinct: best-approximation error $E_n (f)$ in the chosen
  function space, conditioning of the nodes or basis ($Lambda_n$ for interpolation,
@na-prop-lebesgue; $kappa_2(Phi)$ for least squares), and backward stability and cost of
  the evaluation or factorization algorithm (@na-form-barycentric).
]

#reference-note[
  Lagrange and Newton interpolation, barycentric formulas, Lebesgue constants, Chebyshev
  minimax properties, Runge divergence, and spectral convergence follow Trefethen [T],
  supplemented by Trefethen and Bau [TB] for least-squares conditioning; see
  `textbook/part13/SOURCES.md`. All proofs in this chapter are complete and
  self-contained.
]

== Exercises

#exercise("4.1 * \u{2014} Two-node interpolation")[
  Derive the linear interpolant through $(x_0,f_0)$ and $(x_1,f_1)$ using the Lagrange basis. Verify the interpolation property and state why $x_0 != x_1$ is necessary.
] <na-ex-4-1>

#exercise("4.2 \u{2014} Remainder estimate")[
  Use the interpolation remainder to bound the error for linear interpolation of $f(x)=e^x$ on $[0,1]$ at the endpoints. Give a uniform bound using $|f''(x)|<=e$.
] <na-ex-4-2>

#exercise("4.3 \u{2014} Fit versus interpolate")[
  Given 30 noisy observations of a smooth trend, explain why a degree-29 interpolant is not automatically an appropriate model, and name two independent sources of error or instability.
] <na-ex-4-3>

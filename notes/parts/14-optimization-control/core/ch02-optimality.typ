#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note, lean-source, prerequisites, recall
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/common/references.typ": part-ref
#import "/notes/common/tables.typ": guide-table

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.25fr, 1.9fr, 1.05fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= First- and Second-Order Optimality <oc-unit-optimality>

Suppose you want to minimize a smooth function $f$ on a set $C subset.eq RR^n$. Setting $nabla f(x^*) = 0$ handles
only unconstrained, smooth interior points---and even there it leaves three traps wide open. First, for a nonconvex
objective such as $f(x) = x^3 - 3x$, the derivative vanishes at a local maximum, a local minimum, or a saddle
without certifying any global lower bound ($f -> -infinity$ as $x -> -infinity$). Second, when $C$ has a boundary
wall such as $x >= 0$, the minimum of $f(x) = x$ sits right against the wall where $f'(0) = 1 != 0$. Third, an
objective such as $f(x) = e^x$ on $RR$ has finite infimum $0$ yet attains no minimum anywhere.

Resolving these failures requires separating four logically distinct questions: when is a point locally optimal
versus globally optimal, what replaces $nabla f(x^*) = 0$ at boundary points of a constraint set, when does a
minimum exist at all, and when is it unique? Unless stated otherwise, objectives in differential optimality tests
are once or twice continuously differentiable on an open neighborhood of the feasible point.

#prerequisites[
  - *Part XIV Core:* Convex sets, convex functions, supporting inequalities, and strong convexity
    (@oc-u1-thm-first-order, @oc-u1-def-strong-convexity, @oc-u1-prop-strong-convexity).
  - *Linear algebra (Part IV):* Symmetric matrices, eigenvalues, and orthonormal diagonalization
    (#part-ref(<co3-thm-spectral-real>, [Part IV, Chapter 5's real spectral theorem])).
  - *Topology and real analysis (Parts V--VI):* Compactness in $RR^n$ via #part-ref(<ra-u02-thm-heine-borel>,
    [Part VI's Heine--Borel theorem]) and the #part-ref(<ra-u02-thm-extreme>, [extreme-value theorem]), together
    with #part-ref(<ra-u03-thm-taylor>, [Part VI, Chapter 3's Taylor expansion]) and
    #part-ref(<ra-u03-sec-multivariable>, [multivariable differentiation]).
  - *Informal intuition (for motivation only):* Contour lines and downhill arrows on a terrain surface guide
    intuition for cones and curvature; formal proofs use Taylor remainders and compactness.
]

#reading-guide((
  ([Local, global, and unconstrained tests], [Boyd--Vandenberghe #link(<oc-ref-1>)[[1, #("\u{00A7}")#("\u{00A7}")4.1--4.2]]], [@oc-u2-thm-second-order]),
  ([Tangent and normal cones on convex sets], [Boyd--Vandenberghe #link(<oc-ref-1>)[[1, #("\u{00A7}")4.2.3]]], [@oc-u2-thm-normal-cone]),
  ([Existence, coercivity, and uniqueness], [Boyd--Vandenberghe #link(<oc-ref-1>)[[1, #("\u{00A7}")#("\u{00A7}")4.1--4.2, 9.1]]], [@oc-u2-thm-existence]),
))

== Local and Global Minima <oc-u2-sec-local-global>

Calculus tests inspect an arbitrarily small neighborhood of a candidate point $x^*$, whereas optimization asks for
the smallest value across the entire feasible set $C$. Distinguishing those two scopes prevents mistaking a local
trough for a global optimum.

#definition("Local minimizer, strict local minimizer, and stationary point")[
  Let $f : C -> RR$ on $C subset.eq RR^n$.
  + A point $x^* in C$ is a _local minimizer_ of $f$ on $C$ if $f(x^*) <= f(x)$ on some neighborhood of $x^*$ in $C$, and a _strict local minimizer_ if strict inequality holds away from $x^*$:
    $
      x^* "is a local minimizer" &<=> exists epsilon > 0, forall x in C, \
        &wide (norm(x - x^*) < epsilon ==> f(x^*) <= f(x)), \
      x^* "is a strict local minimizer" &<=> exists epsilon > 0, forall x in C, \
        &wide (0 < norm(x - x^*) < epsilon ==> f(x^*) < f(x)).
    $
  + It is a _global minimizer_ on $C$ if it minimizes $f$ over the whole set $C$:
    $
      x^* "is a global minimizer" quad <=> quad forall x in C, quad f(x^*) <= f(x).
    $
  + When $x^*$ is an interior point of $C$ and $f$ is differentiable at $x^*$, $x^*$ is _stationary_ if $nabla f(x^*) = 0$.
] <oc-u2-def-minimizer>

#example("Local, global, and stationary points separated")[
  On $C = RR$, $f(x) = x^3 - 3x$ has $f'(x) = 3(x^2 - 1) = 0$ at $x = plus.minus 1$. Since $f''(x) = 6x$,
  $x = 1$ is a strict local minimizer ($f(1) = -2$) and $x = -1$ is a strict local maximizer ($f(-1) = 2$), while
  neither is a global extremum because $f(x) -> -infinity$ as $x -> -infinity$. By contrast, on the closed
  interval $C = [-3/2, 3/2]$, $f(-3/2) = 9/8 > -2$ while $f(x) >= -2$ throughout $[-3/2, 3/2]$ (since
  $x^3 - 3x + 2 = (x - 1)^2 (x + 2) >= 0$ for $x >= -2$), so $x = 1$ becomes the global minimizer only because
  the left endpoint stops the descent before $x = -2$.
] <oc-u2-ex-local-global>

#theorem("First-order necessary condition")[
  If $x^*$ is a local minimizer of $f$ on $C$ lying in the interior of $C$, and $f$ is differentiable at $x^*$, then
  $
    nabla f(x^*) = 0.
  $
] <oc-u2-thm-first-order-necessary>

#proof[
  Because $x^* in op("int") C$, there exists $r > 0$ such that $B(x^*, r) subset.eq C$. Fix any nonzero direction
  $d in RR^n without {0}$ and consider $phi(t) = f(x^* + t d)$ for $abs(t) < r / norm(d)$. Local minimality of
  $x^*$ makes $t = 0$ a two-sided local minimum of $phi$, so $phi'(0) = nabla f(x^*)^T d = 0$ by the chain rule
  (#part-ref(<ra-u03-sec-multivariable>, [Part VI, Chapter 3])). Taking $d = e_1, dots, e_n$ yields every
  coordinate of $nabla f(x^*) = 0$.
]

The interior hypothesis cannot be dropped: $f(x) = x$ minimized on $C = [0, infinity)$ has global minimizer
$x^* = 0$, yet $f'(0) = 1 != 0$ because $x^* - t$ leaves $C$ for every $t > 0$.

To upgrade first-order stationarity to curvature tests, we formally define positive definiteness and recall how
eigenvalues govern symmetric quadratic forms.

#definition("Positive semidefinite and positive definite matrices")[
  A symmetric matrix $H in RR^(n times n)$ is _positive semidefinite_ (written $H >= 0$) if its quadratic form is everywhere nonnegative, _positive definite_ ($H > 0$) if it is positive away from $0$, and _indefinite_ if it takes both signs:
  $
    H >= 0 &<=> forall d in RR^n, quad d^T H d >= 0, \
    H > 0 &<=> forall d in RR^n without {0}, quad d^T H d > 0, \
    H "is indefinite" &<=> exists d_1, d_2 in RR^n, quad (d_1^T H d_1 > 0 and d_2^T H d_2 < 0).
  $
] <oc-u2-def-psd>

#recall("Real spectral theorem and quadratic forms")[
  By #part-ref(<co3-thm-spectral-real>, [Part IV, Chapter 5's real spectral theorem]), every real symmetric
  $n times n$ matrix $H$ admits an orthonormal basis of eigenvectors $q_1, dots, q_n$ with real eigenvalues
  $lambda_1 <= dots <= lambda_n$. Expanding $h = sum_(i=1)^n c_i q_i$ gives
  $h^T H h = sum_(i=1)^n lambda_i c_i^2$, so $lambda_1 norm(h)^2 <= h^T H h <= lambda_n norm(h)^2$. In particular,
  $H >= 0$ iff $lambda_1 >= 0$, and $H > 0$ iff $lambda_1 > 0$.
]

#theorem("Second-order necessary and sufficient tests")[
  Let $f$ be twice continuously differentiable on an open set $U subset.eq RR^n$ and let $x^* in U$.
  + *(Necessary)* If $x^*$ is a local minimizer on $U$, then $nabla f(x^*) = 0$ and $nabla^2 f(x^*) >= 0$:
    $
      x^* "is a local minimizer on" U quad ==> quad (nabla f(x^*) = 0 and nabla^2 f(x^*) >= 0).
    $
  + *(Sufficient)* If $nabla f(x^*) = 0$ and $nabla^2 f(x^*) > 0$, then $x^*$ is a strict local minimizer:
    $
      (nabla f(x^*) = 0 and nabla^2 f(x^*) > 0) quad ==> quad x^* "is a strict local minimizer on" U.
    $
] <oc-u2-thm-second-order>

*Proof strategy.* Expand $f(x^* + h)$ to second order using Taylor's theorem along the segment $[x^*, x^* + h]$.
Continuity of $nabla^2 f$ isolates $(1/2) h^T H h$ up to an $o(norm(h)^2)$ remainder, which rules out negative
curvature directions in (1) and forces strict local growth via $m = lambda_1 > 0$ in (2).

#proof[
  Let $H = nabla^2 f(x^*)$. For $h$ small enough that $[x^*, x^* + h] subset.eq U$, applying Taylor's theorem
  (#part-ref(<ra-u03-thm-taylor>, [Part VI, Chapter 3])) to $phi(t) = f(x^* + t h)$ on $[0, 1]$ gives
  $theta_h in (0, 1)$ with
  $
    f(x^* + h) - f(x^*) = nabla f(x^*)^T h + (1/2) h^T nabla^2 f(x^* + theta_h h) h.
  $
  Rewriting the second term around $H$ produces $f(x^* + h) - f(x^*) = nabla f(x^*)^T h + (1/2) h^T H h + r(h)$,
  where the continuity of $nabla^2 f$ at $x^*$ (and Cauchy--Schwarz on matrix entries) ensures
  $abs(r(h)) / norm(h)^2 -> 0$ as $h -> 0$.

  *(1)* If $x^*$ is a local minimizer, @oc-u2-thm-first-order-necessary gives $nabla f(x^*) = 0$. Suppose for
  contradiction that $d^T H d < 0$ for some $d != 0$. Taking $h = t d$ with $t -> 0$ gives
  $
    (f(x^* + t d) - f(x^*)) / t^2 = (1/2) d^T H d + r(t d) / t^2 -> (1/2) d^T H d < 0,
  $
  so $f(x^* + t d) < f(x^*)$ for sufficiently small $t > 0$, contradicting local minimality.

  *(2)* Assume $nabla f(x^*) = 0$ and $H > 0$. By the real spectral theorem (#part-ref(<co3-thm-spectral-real>,
  [Part IV, Chapter 5])), the smallest eigenvalue $m = lambda_1$ of $H$ satisfies $m > 0$ and
  $h^T H h >= m norm(h)^2$ for all $h in RR^n$. Since $r(h) = o(norm(h)^2)$, choose $epsilon > 0$ so that
  $B(x^*, epsilon) subset.eq U$ and $abs(r(h)) <= (m/4) norm(h)^2$ whenever $0 < norm(h) < epsilon$. Then for every
  such $h != 0$,
  $
    f(x^* + h) - f(x^*) >= (m/2) norm(h)^2 - (m/4) norm(h)^2 = (m/4) norm(h)^2 > 0,
  $
  so $x^*$ is a strict local minimizer.
]

#example("Indefinite and singular Hessians in two variables")[
  - *Indefinite saddle:* For $f(x, y) = x^2 - y^2$, $nabla f(0, 0) = (0, 0)$ and
    $nabla^2 f(0, 0) = op("diag")(2, -2)$, which has eigenvalues $2$ and $-2$. Along $(t, 0)$, $f(t, 0) = t^2 > 0$;
    along $(0, t)$, $f(0, t) = -t^2 < 0$, so $(0, 0)$ is a saddle point rather than a local extremum.
  - *Inconclusive semidefinite Hessian:* Both $f_+(x, y) = x^2 + y^4$ and $f_-(x, y) = x^2 - y^4$ satisfy
    $nabla f_(plus.minus)(0, 0) = 0$ and $nabla^2 f_(plus.minus)(0, 0) = op("diag")(2, 0) >= 0$. Yet $(0, 0)$ is a
    strict global minimizer of $f_+$ and is not a local minimizer of $f_-$ (because $f_-(0, t) = -t^4 < 0$). As in
    @oc-u1-rem-hessian, a singular positive-semidefinite Hessian leaves local optimality undecided.
] <oc-u2-ex-saddles>

When $f$ is convex on an open convex domain, @oc-u1-thm-first-order upgrades any stationary point to a global
minimizer without testing second derivatives. For a single quadratic polynomial, completing the square gives an
elementary algebraic certificate.

#example("A quadratic minimization with a verified certificate")[
  Let $f(x) = 3 + (x - 2)^2$. Then $f'(x) = 2(x - 2)$ and $f''(x) = 2 > 0$, so the only stationary point is
  $x^* = 2$, and @oc-u2-thm-second-order gives a strict local minimum. Directly, $f(x) - f(2) = (x - 2)^2 >= 0$
  for every real $x$, so $x^* = 2$ is also the unique global minimizer and $min f = 3$.
] <oc-u2-ex-quadratic>

The Lean region below formalizes this exact scalar lower bound and equality characterization for $3 + (x - 2)^2$
using `nlinarith`; it verifies the polynomial identity for this example rather than the general calculus tests
above.

#lean-source("/lean/Optimization/Optimality.lean", "quadratic_global_min")
#lean-snippet("/lean/Optimization/Optimality.lean", "quadratic_global_min")

== Feasible Directions and Convex Constraints <oc-u2-sec-feasible-directions>

When a minimizer $x^*$ sits on the boundary of a feasible set $C subset.eq RR^n$, $nabla f(x^*)$ can be nonzero:
moving in $-nabla f(x^*)$ may leave $C$. Which directions stay feasible from $x^*$? For a polygonal set, straight
chords suffice; for a curved boundary such as the unit circle, no straight line segment stays in $C$, so we take
limits of secant directions along feasible sequences.

#definition("Tangent cone and normal cone")[
  Let $C subset.eq RR^n$ be nonempty and $x^* in C$.
  + A vector $d in RR^n$ belongs to the _tangent cone_ $T_(C)(x^*)$ if it is a limit of feasible secant directions $(x_k - x^*) / t_k$ with $x_k in C$ and $t_k > 0$ shrinking to $0$:
    $
      d in T_(C)(x^*) &<=> exists (x_k), (t_k), quad (forall k >= 1, thin x_k in C and t_k > 0) and \
        &wide t_k arrow.b 0 and lim_(k -> infinity) (x_k - x^*) / t_k = d.
    $
  + When $C$ is convex, the _normal cone_ to $C$ at $x^*$ consists of all vectors making a nonpositive inner product with every feasible displacement:
    $
      N_(C)(x^*) = { v in RR^n : forall y in C, quad v^T (y - x^*) <= 0 }.
    $
] <oc-u2-def-cones>

Both $T_(C)(x^*)$ and $N_(C)(x^*)$ are closed cones containing $0$. Notice that $T_(C)(x^*)$ restricts $t_k > 0$ to be
positive: unlike unconstrained directions, moving opposite to a feasible direction $-d$ can immediately exit $C$.

#example("Tangent and normal cones of a quadrant and a disk")[
  - *Nonnegative quadrant:* Let $C = [0, infinity)^2$. At the corner $x^* = (0, 0)$, any feasible sequence has
    $(x_k - 0)/t_k in [0, infinity)^2$, so $T_(C)(0, 0) = [0, infinity)^2$. A vector $v = (v_1, v_2)$ satisfies
    $v^T (y - 0) <= 0$ for all $y >= 0$ iff $v_1 <= 0$ and $v_2 <= 0$, so $N_(C)(0, 0) = (-infinity, 0]^2$. At the
    edge point $(1, 0)$, $x_1$ can move freely while $x_2 >= 0$, giving $T_(C)(1, 0) = RR times [0, infinity)$ and
    $N_(C)(1, 0) = {0} times (-infinity, 0]$. At an interior point $(1, 1)$, $T_(C)(1, 1) = RR^2$ and
    $N_(C)(1, 1) = {(0, 0)}$.
  - *Unit disk:* For $C = {(x_1, x_2) : x_1^2 + x_2^2 <= 1}$ at $x^* = (1, 0)$, every feasible point satisfies
    $(x_1 - 1)(x_1 + 1) + x_2^2 <= 0$. Setting $x_k = x^* + t_k d_k$ with $d_k -> (d_1, d_2)$ and dividing by
    $t_k > 0$ yields $2 d_1 <= 0$ as $t_k arrow.b 0$, so $T_(C)(1, 0) = {(d_1, d_2) : d_1 <= 0}$ (including vertical
    tangent vectors $(0, d_2)$ that curve outside $C$ only at second order), while $N_(C)(1, 0) = {(c, 0) : c >= 0}$
    is the outward normal ray.
] <oc-u2-ex-cones>

#theorem("First-order necessary condition over an arbitrary set")[
  Let $C subset.eq RR^n$ be nonempty and let $f$ be differentiable on an open set containing $x^* in C$. If $x^*$ is
  a local minimizer of $f$ on $C$, then every tangent direction has nonnegative directional derivative:
  $
    x^* "is a local minimizer on" C quad ==> quad forall d in T_(C)(x^*), quad nabla f(x^*)^T d >= 0.
  $
] <oc-u2-thm-tangent-necessary>

#proof[
  Let $d in T_(C)(x^*)$ and pick $x_k in C$, $t_k arrow.b 0$ with $(x_k - x^*)/t_k -> d$. Since $x_k -> x^*$, local
  minimality gives $f(x_k) >= f(x^*)$ for all sufficiently large $k$. By Fr#("\u{00E9}")chet differentiability of $f$ at $x^*$
  (#part-ref(<ra-u03-def-frechet>, [Part VI, Chapter 3])),
  $f(x_k) - f(x^*) = nabla f(x^*)^T (x_k - x^*) + r(x_k - x^*)$ with $r(h) / norm(h) -> 0$ as $h -> 0$. Dividing by
  $t_k > 0$ yields
  $
    0 <= (f(x_k) - f(x^*)) / t_k = nabla f(x^*)^T ((x_k - x^*) / t_k) + r(x_k - x^*) / t_k.
  $
  Because $norm(x_k - x^*) / t_k -> norm(d)$, the remainder $r(x_k - x^*) / t_k$ tends to $0$, leaving
  $nabla f(x^*)^T d >= 0$.
]

When $C$ is convex, every straight chord $x^* + t(y - x^*)$ ($0 <= t <= 1$) remains feasible, putting $y - x^*$
inside $T_(C)(x^*)$ for every $y in C$. Pairing this observation with @oc-u1-thm-first-order yields the geometric
normal-cone characterization of convex optima.

#theorem("Variational inequality for convex constraints")[
  Let $C subset.eq RR^n$ be nonempty and convex, and let $f$ be differentiable on an open convex set containing $C$.
  + If $x^* in C$ is a local minimizer of $f$ on $C$ (even for nonconvex $f$), then $-nabla f(x^*) in N_(C)(x^*)$:
    $
      x^* "is a local minimizer on" C &==> -nabla f(x^*) in N_(C)(x^*) \
        &<=> forall y in C, quad nabla f(x^*)^T (y - x^*) >= 0.
    $
  + If $f$ is convex on $C$, then $-nabla f(x^*) in N_(C)(x^*)$ is necessary and sufficient for global optimality:
    $
      f "is convex on" C quad ==> quad (x^* in op("argmin")_C f <=> -nabla f(x^*) in N_(C)(x^*)).
    $
] <oc-u2-thm-normal-cone>

*Proof strategy.* Convexity of $C$ puts $y - x^* in T_(C)(x^*)$ for every $y in C$, turning @oc-u2-thm-tangent-necessary
directly into the normal-cone inclusion. When $f$ is convex, @oc-u1-thm-first-order bounds $f(y) - f(x^*)$ below
by $nabla f(x^*)^T (y - x^*)$, upgrading the normal-cone inequality to global optimality.

#proof[
  *(1)* Fix any $y in C$ and put $t_k = 1/k$. By convexity of $C$, $x_k = x^* + (1/k)(y - x^*) in C$, so
  $(x_k - x^*)/t_k = y - x^* in T_(C)(x^*)$. By @oc-u2-thm-tangent-necessary, $nabla f(x^*)^T (y - x^*) >= 0$, i.e.,
  $(-nabla f(x^*))^T (y - x^*) <= 0$ for all $y in C$, which is $-nabla f(x^*) in N_(C)(x^*)$.

  *(2)* Necessity is (1). Conversely, if $f$ is convex on $C$ and $-nabla f(x^*) in N_(C)(x^*)$, fix $y in C$.
  For $0 < t <= 1$, convexity on the segment gives $(f(x^* + t (y - x^*)) - f(x^*)) / t <= f(y) - f(x^*)$.
  Taking the derivative from the right at $t = 0$ gives
  $
    f(y) >= f(x^*) + nabla f(x^*)^T (y - x^*) >= f(x^*).
  $
  Hence $x^*$ is a global minimizer of $f$ on $C$.
]

#example("A boundary optimum has a nonzero gradient")[
  Minimize $f(x) = x$ on $C = [0, infinity)$. The minimum is at $0$, where $f'(0) = 1 != 0$ because the descent
  direction $d = -1$ leaves $C$. Here $T_(C)(0) = [0, infinity)$ and $N_(C)(0) = (-infinity, 0]$, so $f'(0) d >= 0$
  for all $d in T_(C)(0)$ and $-f'(0) = -1 in N_(C)(0)$ certifies global optimality of $0$ for the convex objective $f$.
] <oc-u2-ex-boundary>

#example("Normal-cone geometry on the unit disk and nonconvex failure")[
  - *Convex projection on the disk:* Minimize $f(x_1, x_2) = (x_1 - 3)^2 + (x_2 - 4)^2$ over the closed unit disk
    $D = {x in RR^2 : norm(x) <= 1}$. At $x^* = (3/5, 4/5)$, $nabla f(x^*) = 2(x^* - (3, 4)) = (-24/5, -32/5)$, so
    $-nabla f(x^*) = (24/5, 32/5) = 8 x^*$ points directly outward along the radius $x^*$. Since
    $(x^*)^T (y - x^*) <= norm(y) - 1 <= 0$ for all $y in D$, we have $-nabla f(x^*) in N_(D)(x^*)$, certifying global
    optimality of $x^*$ by @oc-u2-thm-normal-cone(2).
  - *Constraint curvature breaks unconstrained Hessian tests:* Minimize $f(x, y) = y - (1/2) x^2$ over the convex
    epigraph $C = {(x, y) : y >= x^2}$. Every feasible point satisfies $f(x, y) >= x^2 - (1/2) x^2 = (1/2) x^2 >= 0$,
    so $(0, 0)$ is the strict global minimizer ($-nabla f(0, 0) = (0, -1) in N_(C)(0, 0)$). Yet the Hessian
    $nabla^2 f(0, 0) = op("diag")(-1, 0)$ has quadratic form $d^T nabla^2 f(0, 0) d = -d_1^2 <= 0$, so it is
    negative semidefinite rather than positive semidefinite---even strictly negative along the horizontal tangent
    direction $(1, 0)$. Moving along the feasible boundary $(t, t^2)$ keeps $f(t, t^2) = t^2 / 2 > 0$ for
    $t != 0$, showing directly how the upward curvature of the convex constraint $y >= x^2$ compensates for the
    negative curvature of $f$ along $x$.
] <oc-u2-ex-disk-curvature>

Conversely, if $f$ itself is nonconvex, satisfying $-nabla f(x^*) in N_(C)(x^*)$ does not guarantee even a local
minimum: $f(x) = -x^2$ on $C = [0, 1]$ has $f'(0) = 0 in -N_(C)(0)$, yet $0$ is the global *maximum* on $[0, 1]$.
Representing $-nabla f(x^*) in N_(C)(x^*)$ algebraically via constraint gradients is the main task of Chapter 3.

== Existence and Uniqueness <oc-u2-sec-existence>

Necessary and sufficient conditions describe optimal points *assuming* a minimizer exists. Knowing when an infimum
is actually attained prevents applying stationarity tests to empty solution sets.

#definition("Coercivity")[
  A function $f : C -> RR$ on an unbounded set $C subset.eq RR^n$ is _coercive_ on $C$ if $f(x) -> +infinity$
  whenever $x in C$ and $norm(x) -> infinity$:
  $
    f "is coercive on" C &<=> forall M in RR, exists R > 0, forall x in C, \
      &wide (norm(x) > R ==> f(x) > M).
  $
] <oc-u2-def-coercive>

#recall("Heine\u{2013}Borel and extreme-value theorem")[
  By #part-ref(<ra-u02-thm-heine-borel>, [Part VI, Heine--Borel]), a subset of $RR^n$ is compact iff it is closed
  and bounded. By #part-ref(<ra-u02-thm-extreme>, [Part VI, Extreme-Value Theorem]), every continuous real-valued
  function on a nonempty compact set attains its minimum and maximum.
]

#theorem("Existence under compactness or coercivity")[
  Let $C subset.eq RR^n$ be nonempty and let $f : C -> RR$ be continuous.
  + If $C$ is compact, $f$ attains its global minimum on $C$.
  + If $C$ is closed and $f$ is coercive on $C$, $f$ attains its global minimum on $C$.
] <oc-u2-thm-existence>

*Proof strategy.* Part (1) is the extreme-value theorem. For part (2), pick any $x_0 in C$ and restrict $f$ to the
sublevel set $S_0 = {x in C : f(x) <= f(x_0)}$: closedness of $C$ and continuity of $f$ make $S_0$ closed, while
coercivity bounds $S_0$, allowing Heine--Borel to extract a minimizer.

#proof[
  Part (1) follows from #part-ref(<ra-u02-thm-extreme>, [Part VI's extreme-value theorem]). For (2), if $C$ is
  bounded then it is compact and (1) applies. Otherwise fix any $x_0 in C$ and put $S_0 = {x in C : f(x) <= f(x_0)}$.
  Since $x_0 in S_0$, $S_0$ is nonempty; since $f$ is continuous on the closed set $C$, $S_0$ is closed in $RR^n$.
  By coercivity at level $M = f(x_0)$, there exists $R > 0$ such that $f(x) > f(x_0)$ for all $x in C$ with
  $norm(x) > R$. Hence $S_0 subset.eq {x in RR^n : norm(x) <= R}$ is bounded, therefore compact by
  #part-ref(<ra-u02-thm-heine-borel>, [Part VI, Heine--Borel]). By (1), $f$ attains its minimum on $S_0$ at some
  $x^* in S_0$; since $f(x) > f(x_0) >= f(x^*)$ for all $x in C without S_0$, $x^*$ minimizes $f$ on all of $C$.
]

Even when $f$ is strictly convex, uniqueness does not guarantee attainment without compactness or coercivity.
Strong convexity supplies coercivity automatically.

#proposition("Attainment and uniqueness under strong convexity")[
  Let $f : RR^n -> RR$ be differentiable and $mu$-strongly convex ($mu > 0$), and let $C subset.eq RR^n$ be
  nonempty, closed, and convex. Then $f$ is coercive on $RR^n$ and attains a unique global minimizer on $C$.
] <oc-u2-prop-strong-existence>

#proof[
  Applying @oc-u1-prop-strong-convexity(1) at $x = 0$ together with Cauchy--Schwarz
  (#part-ref(<co3-thm-cauchy-schwarz>, [Part IV])) gives
  $
    f(y) >= f(0) + nabla f(0)^T y + (mu/2) norm(y)^2 >= f(0) - norm(nabla f(0)) norm(y) + (mu/2) norm(y)^2.
  $
  As $norm(y) -> infinity$, the positive quadratic term $(mu/2) norm(y)^2$ dominates $-norm(nabla f(0)) norm(y)$,
  so $f(y) -> +infinity$. Since differentiable $f$ is continuous and $C$ is closed, @oc-u2-thm-existence(2)
  guarantees attainment on $C$, and @oc-u1-prop-strong-convexity(2) guarantees uniqueness.
]

#example("Strict convexity without attainment versus strong convexity")[
  - On $C = RR$, $f(x) = e^x$ is strictly convex ($f''(x) = e^x > 0$ everywhere), so it has at most one
    minimizer; yet $inf_(x in RR) e^x = 0$ is never attained because $e^x -> 0$ as $x -> -infinity$.
  - On $C = (0, 1]$, $f(x) = x$ fails attainment because the domain is not closed.
  - By contrast, $f(x) = e^x + (1/2) x^2$ is $1$-strongly convex on $RR$, hence coercive, attaining a unique
    global minimum on any nonempty closed convex subset of $RR$.
] <oc-u2-ex-attainment-gap>

With interior tests, constrained normal-cone conditions, and existence criteria established, Chapter 3 develops
Lagrangian duality and constraint qualifications to translate $-nabla f(x^*) in N_(C)(x^*)$ into concrete
multiplier equations.

#key-idea[
  At an interior minimum of a $C^2$ function, $nabla f(x^*) = 0$ and $nabla^2 f(x^*) >= 0$. A differentiable
  constrained minimum obeys $nabla f(x^*)^T d >= 0$ on $T_(C)(x^*)$---equivalently
  $-nabla f(x^*) in N_(C)(x^*)$ on convex sets. Convexity upgrades local stationarity to global optimality.
  Continuous functions attain their minima on nonempty compact sets, or on nonempty closed sets if coercive.
  A differentiable strongly convex function on $RR^n$ attains a unique minimum on every nonempty closed convex set.
]

#reference-note[
  First- and second-order optimality conditions, normal cones, and existence under compactness or coercivity
  follow Boyd and Vandenberghe, *Convex Optimization* #link(<oc-ref-1>)[[1, #("\u{00A7}")#("\u{00A7}")4.1--4.2, #("\u{00A7}")9.1]]. All theorems and propositions in this
  chapter are proved in full from Part IV and Part VI Core prerequisites; the Lean region in @oc-u2-ex-quadratic
  verifies only that scalar polynomial example.
]

== Exercises

#exercise("Stationary points of a quartic (foundational)")[
  Classify the stationary points of $f(x) = x^4 - 2x^2$. Verify the Hessian test at each point, then use a
  factorization to determine the global minima.
] <oc-u2-exer-quartic>

#exercise("A saddle in two variables")[
  Find the stationary point of $f(x, y) = x^2 - y^2$. Show that its Hessian is indefinite and it is not a local
  extremum.
] <oc-u2-exer-saddle>

#exercise("Feasible-direction condition")[
  Minimize $f(x, y) = x + y$ over the quadrant $x >= 0, y >= 0$. At $(0, 0)$ calculate the tangent cone and verify
  the directional necessary condition.
] <oc-u2-exer-tangent>

#exercise("Attainment and coercivity")[
  Give a continuous function on a closed noncompact set with finite infimum not attained. Then prove that a
  continuous coercive function on a nonempty closed subset of $RR^n$ attains its infimum.
] <oc-u2-exer-attainment>

#exercise("Strong convexity lower bound")[
  If $f$ is differentiable and $mu$-strongly convex, prove that any stationary point $x^*$ satisfies
  $ f(x) >= f(x^*) + (mu/2) norm(x - x^*)^2 $
  for all $x$.
] <oc-u2-exer-strong-convexity>

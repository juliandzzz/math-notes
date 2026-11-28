#import "/notes/common/template.typ": definition, theorem, lemma, proposition, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/09-differential-geometry/lib.typ": reading-guide

= Riemannian metrics, Levi-Civita and geodesics <dg-ch04>

In Chapter 4, smooth vector bundles admitted connections, generally with no canonical choice: any two differed by an endomorphism-valued $1$-form. Yet on the tangent bundle $T M$, equipping $M$ with a smoothly varying inner product $g$---so we can measure curve lengths and angles between tangent vectors---imposes rigid compatibility conditions.

Does a Riemannian metric single out a unique connection on $T M$ that preserves inner products under parallel transport and has no directional twist, and do the straightest curves of that connection locally minimize distance between points?

#prerequisites[
  - *Formal Part IX Chapters 1, 3, & 4:* Smooth manifolds, partitions of unity, patching smooth sections, and existence of global positive-definite symmetric $2$-tensors (@dg-ch01-thm-partition-unity, @dg-ch01-prop-patching, @dg-ch01-prop-global-metric); the inverse function theorem (@dg-thm-inverse-function) and Lie bracket (@dg-def-lie-bracket); vector-bundle connections and parallel transport (@dg-def-connection, @dg-def-parallel-transport, @dg-prop-transport-linear).
  - *Formal linear algebra and ODEs (Parts IV & VIII):* Inner products, symmetry, and nondegeneracy from Part IV (#part-ref(<co3-unit-operators>, [Linear Operators and Structure])); local ODE existence, uniqueness, and smooth dependence from Part VIII (#part-ref(<de-ode-picard-lindelof>, [Picard--Lindel#("\u{00F6}")f]), #part-ref(<de-ode-thm-smooth-dependence>, [smooth dependence])).
  - *Informal intuition (for motivation only):* Arc length of curves in $RR^3$ and great circles on a sphere motivate Riemannian distance and geodesics without entering Core proofs.
]

#reading-guide((
  (
    [Riemannian metrics, arc length, and model spaces],
    [Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Ch. 2, pp. 9--54],
    [@dg-ch04-sec-metric],
  ),
  (
    [Affine connections, Koszul formula, and the Levi-Civita theorem],
    [Lee, *Introduction to Riemannian Manifolds*, Ch. 4--5, pp. 85--130],
    [@dg-thm-levi-civita],
  ),
  (
    [Parallel transport, geodesics, Gauss lemma, and normal coordinates],
    [Lee, *Introduction to Riemannian Manifolds*, Ch. 5--6, pp. 131--165],
    [@dg-ch04-sec-geodesics],
  ),
))

== Metric and connection <dg-ch04-sec-metric>

A Riemannian metric equips every tangent space $T_p M$ with an inner product varying smoothly across $M$, turning $M$ into a metric space whose distance function integrates infinitesimal speeds along curves.

#definition("Riemannian metric and length")[
  A *Riemannian metric* on a smooth $n$-manifold $M$ is a smooth covariant $2$-tensor
  $g in Gamma(op("Sym")^2 T^* M)$ that is symmetric and positive definite at every point:
  $
    forall p in M, forall u, v in T_p M, &quad g_p (u, v) = g_p (v, u), \
    forall p in M, forall v in T_p M, &quad (v != 0 ==> g_p (v, v) > 0).
  $
  It gives each tangent vector the norm $|v| = sqrt(g_p (v, v))$ and assigns to each piecewise $C^1$ curve $gamma : [a, b] -> M$ its *length* $L(gamma) = integral_a^b |dot(gamma)(t)| dif t$. On each connected component of $M$, the *Riemannian distance* $d(p, q)$ is the infimum of curve lengths:
  $
    d(p, q) = inf { L(gamma) : gamma : [a, b] -> M "piecewise" C^1 "with" \
      gamma(a) = p "and" gamma(b) = q }.
  $
] <dg-def-riemannian-metric>

By @dg-ch01-prop-global-metric, every Hausdorff, second-countable smooth manifold admits a Riemannian metric by patching local Euclidean metrics via a smooth partition of unity; because this construction depends on charts and weights, a smooth manifold carries no canonical metric.

#example("Three model Riemannian metrics")[
  + *Euclidean space:* On $RR^n$, the standard metric $g_"Eucl" = sum_(i=1)^n (dif x^i)^2$ has components $g_(i j) = delta_(i j)$ and recovers straight-line distance.
  + *Round unit sphere:* Pulling $g_"Eucl"$ back from $RR^3$ to $S^2$ in spherical coordinates $(theta, phi.alt) |-> (sin theta cos phi.alt, sin theta sin phi.alt, cos theta)$ ($0 < theta < pi$) gives
    $
      g_(S^2) = dif theta^2 + sin^2 theta dif phi.alt^2.
    $
  + *Poincar#("\u{00E9}") upper half-plane:* On $HH^2 = {(x, y) in RR^2 : y > 0}$, the metric $g_(HH^2) = (dif x^2 + dif y^2) / y^2$ rescales Euclidean lengths by $1 / y$. The vertical segment $gamma(t) = (0, t)$ from $a$ to $b$ ($0 < a < b$) has length $integral_a^b (dif t) / t = ln(b / a)$. Along any piecewise $C^1$ path the speed satisfies $sqrt(dot(x)^2 + dot(y)^2) / y >= |(dif / (dif t)) ln y|$, so approaching $y = 0$ forces infinite length.
] <dg-ex-metrics-examples>

To differentiate vector fields on $(M, g)$ in a way that respects both the smooth structure and the inner product $g$, we specialize bundle connections from Chapter 4 (@dg-def-connection) to the tangent bundle $E = T M$ and impose two geometric requirements.

#definition("Affine connection and Levi-Civita connection")[
  An *affine connection* on $T M$ is a connection $nabla : frak(X)(M) times frak(X)(M) -> frak(X)(M)$ (@dg-def-connection). Its *torsion* is the vector-valued $2$-tensor
  $
    T(X, Y) = nabla_X Y - nabla_Y X - [X, Y].
  $
  A *Levi-Civita connection* is an affine connection that is both *torsion-free* ($T = 0$) and *metric-compatible*:
  $
    nabla "torsion-free" &<=> forall X, Y in frak(X)(M), quad nabla_X Y - nabla_Y X = [X, Y], \
    nabla "metric-compatible" &<=> forall X, Y, Z in frak(X)(M), \
      &quad X(g(Y, Z)) = g(nabla_X Y, Z) + g(Y, nabla_X Z).
  $
] <dg-def-levi-civita>

Both conditions in @dg-def-levi-civita are essential to pin down a unique connection.

#example("Why both Levi-Civita axioms are needed")[
  + *Metric-compatible with nonzero torsion:* On $(RR^2, dif x^2 + dif y^2)$, define an affine connection by $nabla_(partial_1) partial_1 = partial_2$, $nabla_(partial_1) partial_2 = -partial_1$, and $nabla_(partial_2) partial_1 = nabla_(partial_2) partial_2 = 0$. Because the coefficient matrix $A(partial_1) = mat(0, -1; 1, 0)$ is skew-symmetric for the Euclidean metric, $X(g(Y, Z)) = g(nabla_X Y, Z) + g(Y, nabla_X Z)$ holds identically, yet $T(partial_1, partial_2) = nabla_(partial_1) partial_2 - nabla_(partial_2) partial_1 - [partial_1, partial_2] = -partial_1 != 0$.
  + *Torsion-free without metric compatibility:* On $(HH^2, (dif x^2 + dif y^2) / y^2)$, the flat coordinate connection $nabla^"Eucl"_(partial_i) partial_j = 0$ is torsion-free, yet $partial_y (g(partial_x, partial_x)) = partial_y (1 / y^2) = -2 / y^3 != 0 = 2 g(nabla^"Eucl"_(partial_y) partial_x, partial_x)$.
] <dg-ex-non-levi-civita>

Remarkably, combining torsion-freeness and metric compatibility forces a single explicit formula---the *Koszul formula*---that proves existence and uniqueness simultaneously.

#theorem("Fundamental theorem of Riemannian geometry")[
  Every smooth Riemannian manifold $(M, g)$ has a unique Levi-Civita connection.
] <dg-thm-levi-civita>

*Proof strategy.* Cyclically permute $X, Y, Z$ in metric compatibility, take the alternating sum $+ + -$, and substitute $nabla_X Y - nabla_Y X = [X, Y]$ to isolate $2 g(nabla_X Y, Z)$ purely in terms of $g$ and Lie brackets. Nondegeneracy of $g$ gives uniqueness, and checking $C^oo$-linearity, Leibniz, torsion-freeness, and metric compatibility directly on the right-hand side proves existence.

#proof[
  Suppose $nabla$ is torsion-free and metric-compatible. Expanding metric compatibility on the three cyclic permutations of $(X, Y, Z)$ gives
  $
    X g(Y, Z) &= g(nabla_X Y, Z) + g(Y, nabla_X Z), \
    Y g(Z, X) &= g(nabla_Y Z, X) + g(Z, nabla_Y X), \
    -Z g(X, Y) &= -g(nabla_Z X, Y) - g(X, nabla_Z Y).
  $
  Adding these three equations and replacing $nabla_Y X = nabla_X Y - [X, Y]$, $nabla_Z X = nabla_X Z - [X, Z]$, and $nabla_Z Y = nabla_Y Z - [Y, Z]$ cancels $g(Y, nabla_X Z)$ and $g(X, nabla_Y Z)$ and yields the *Koszul formula*:
  $
    2 g(nabla_X Y, Z) &= X g(Y, Z) + Y g(Z, X) - Z g(X, Y) \
      &quad - g(X, [Y, Z]) + g(Y, [Z, X]) + g(Z, [X, Y]).
  $
  Because $g_p$ is nondegenerate at every $p in M$, this identity determines $nabla_X Y$ uniquely.

  For existence, let $K(X, Y, Z)$ denote the right-hand side of the Koszul formula. Using $g(f W, Z) = f g(W, Z)$ together with $[f X, Y] = f[X, Y] - Y(f) X$ and $[X, f Y] = f[X, Y] + X(f) Y$ (@dg-def-lie-bracket), direct expansion shows that $K(X, Y, Z)$ is $C^oo (M)$-linear in $Z$ and satisfies
  $
    K(f X, Y, Z) = f K(X, Y, Z) quad "and" quad K(X, f Y, Z) = f K(X, Y, Z) + 2 X(f) g(Y, Z).
  $
  Hence nondegeneracy of $g$ defines a unique smooth vector field $nabla_X Y$ satisfying $2 g(nabla_X Y, Z) = K(X, Y, Z)$, which is $C^oo (M)$-linear in $X$ and obeys the Leibniz rule in $Y$. Finally, direct cancellation in $K$ gives
  $
    K(X, Y, Z) - K(Y, X, Z) &= 2 g([X, Y], Z), \
    K(X, Y, Z) + K(X, Z, Y) &= 2 X g(Y, Z),
  $
  proving $nabla_X Y - nabla_Y X = [X, Y]$ (torsion-free) and $X g(Y, Z) = g(nabla_X Y, Z) + g(Y, nabla_X Z)$ (metric-compatible).
]

In local coordinates $(x^1, ..., x^n)$, write $g_(i j) = g(partial_i, partial_j)$ and let $(g^(i j))$ be the inverse matrix of $(g_(i j))$. Since $[partial_i, partial_j] = 0$, the Koszul formula applied to $(partial_i, partial_j, partial_ell)$ gives the *Christoffel symbols* $nabla_(partial_i) partial_j = sum_k Gamma^k_(i j) partial_k$:
$ Gamma^k_(i j) = 1 / 2 sum_ell g^(k ell) (partial_i g_(j ell) + partial_j g_(i ell) - partial_ell g_(i j)). $
Symmetry $Gamma^k_(i j) = Gamma^k_(j i)$ encodes torsion-freeness. For a $C^r$ metric ($r >= 1$), the Christoffel symbols are $C^(r-1)$; throughout this course all metrics are smooth.

#example("Christoffel symbols on the sphere and upper half-plane")[
  + On $(S^2, dif theta^2 + sin^2 theta dif phi.alt^2)$, the metric matrix is diagonal with $g_(theta theta) = 1$ and $g_(phi.alt phi.alt) = sin^2 theta$. The only nonvanishing derivative is $partial_theta g_(phi.alt phi.alt) = 2 sin theta cos theta$, so the nonzero Christoffel symbols are
    $
      Gamma^theta_(phi.alt phi.alt) = -sin theta cos theta quad "and" quad Gamma^phi.alt_(theta phi.alt) = Gamma^phi.alt_(phi.alt theta) = cot theta.
    $
  + On $(HH^2, (dif x^2 + dif y^2) / y^2)$, $g_(1 1) = g_(2 2) = y^(-2)$ and $partial_y (y^(-2)) = -2 y^(-3)$. Applying the Christoffel formula gives nonzero symbols
    $
      Gamma^x_(x y) = Gamma^x_(y x) = -1 / y, quad Gamma^y_(x x) = 1 / y, quad Gamma^y_(y y) = -1 / y.
    $
] <dg-ex-christoffel-computations>

== Parallel transport and geodesics <dg-ch04-sec-geodesics>

#recall("Parallel transport and ODE smooth dependence")[
  By @dg-def-parallel-transport and @dg-prop-transport-linear, a vector field $V$ along a $C^1$ path $gamma$ is parallel when $D_t V = nabla_(dot(gamma)) V = 0$, which in local coordinates reads
  $
    dot(V)^k + sum_(i, j) Gamma^k_(i j)(gamma(t)) dot(gamma)^i V^j = 0
  $
  and defines linear parallel-transport isomorphisms between fibers. By #part-ref(<de-ode-thm-smooth-dependence>, [Part VIII's smooth-dependence theorem]), solutions of smooth ODEs depend smoothly on initial data.
]

Metric compatibility means precisely that parallel transport preserves lengths and angles of tangent vectors.

#lemma("Metric parallel transport is an isometry")[
  If $nabla$ is the Levi-Civita connection of $(M, g)$ and $V, W$ are parallel vector fields along a piecewise $C^1$ curve $gamma$, then $g_(gamma(t))(V(t), W(t))$ is constant along $gamma$:
  $
    forall t_1, t_2, quad g_(gamma(t_1))(V(t_1), W(t_1)) = g_(gamma(t_2))(V(t_2), W(t_2)).
  $
] <dg-lem-transport-isometry>

#proof[
  Differentiating along each $C^1$ piece of $gamma$ and using metric compatibility gives
  $
    (dif / (dif t)) g_(gamma(t))(V(t), W(t)) = g(D_t V, W) + g(V, D_t W) = 0,
  $
  so $g(V, W)$ is constant on each piece. The fields are continuous at the joins, so these constants agree.
]

#example("Holonomy along a latitude circle of S^2")[
  Parametrize the circle of colatitude $theta_0 in (0, pi)$ by $gamma(t) = (theta_0, t)$, $0 <= t <= 2 pi$, so $dot(gamma) = partial_phi.alt$. Using @dg-ex-christoffel-computations, a vector field $V(t) = a(t) partial_theta + b(t) partial_phi.alt$ is parallel along $gamma$ iff
  $
    dot(a) - (sin theta_0 cos theta_0) b = 0 quad "and" quad dot(b) + (cot theta_0) a = 0.
  $
  In the orthonormal frame $(partial_theta, (sin theta_0)^(-1) partial_phi.alt)$, set $c(t) = (sin theta_0) b(t)$; then $dot(a) = (cos theta_0) c$ and $dot(c) = -(cos theta_0) a$. Starting from $(a(0), c(0)) = (1, 0)$ yields $V(t) = cos(t cos theta_0) partial_theta - sin(t cos theta_0) (sin theta_0)^(-1) partial_phi.alt$. At $t = 2 pi$, the vector returns rotated by angle $2 pi (1 - cos theta_0)$ relative to the coordinate frame, or $+2 pi (1 - cos theta_0) mod 2 pi$ (matching the spherical-cap area once we account for one full turn of the polar frame around the north pole)! Only along the equator $theta_0 = pi / 2$ ($cos theta_0 = 0$) does the tangent vector return unrotated.
] <dg-ex-sphere-holonomy>

The straightest curves on a Riemannian manifold are those whose own velocity vector $dot(gamma)$ is parallel along the curve.

#definition("Geodesic and exponential map")[
  A *geodesic* is a $C^2$ curve $gamma : I -> M$ with zero covariant acceleration: $D_t dot(gamma) = 0$. In local coordinates this is the second-order nonlinear ODE system
  $
    dot.double(x)^k + sum_(i, j) Gamma^k_(i j)(x(t)) dot(x)^i dot(x)^j = 0.
  $
  For each $p in M$ and sufficiently small $v in T_p M$, let $gamma_v$ be the unique geodesic with $gamma_v (0) = p$ and $dot(gamma)_v (0) = v$; the *exponential map* is defined on the open neighborhood of $0 in T_p M$ where $gamma_v$ exists up to $t = 1$ by $exp_p (v) = gamma_v (1)$.
] <dg-def-geodesic>

Because $D_t dot(gamma) = 0$ implies $(dif / (dif t)) |dot(gamma)|^2 = 2 g(D_t dot(gamma), dot(gamma)) = 0$, every geodesic automatically has constant speed $|dot(gamma)(t)| = |v|$, and rescaling $t |-> gamma_v (c t)$ solves the geodesic ODE with initial velocity $c v$, so $exp_p (t v) = gamma_v (t)$ whenever defined. Moreover, in any two-parameter smooth map $F(s, t)$ (a variation of curves), torsion-freeness implies the *Symmetry Lemma*
$ D_t (partial_s F) = D_s (partial_t F), $
because in local coordinates, Clairaut--Schwarz symmetry and $Gamma^k_(i j) = Gamma^k_(j i)$ cancel every term of the difference:
$
  (D_t partial_s F - D_s partial_t F)^k &= partial_t partial_s F^k - partial_s partial_t F^k \
    &quad + sum_(i, j) Gamma^k_(i j) (partial_t F^i partial_s F^j - partial_s F^i partial_t F^j) = 0.
$

Radial rays $t |-> t v$ in $T_p M$ map under $exp_p$ to geodesics out of $p$. Gauss's lemma asserts that $exp_p$ acts as a *radial isometry*: spheres around $0 in T_p M$ remain orthogonal to radial geodesics in $M$.

#lemma("Gauss lemma")[
  Let $exp_p$ be defined on a star-shaped open neighborhood $cal(E)_p subset.eq T_p M$ of $0$. For every $v in cal(E)_p$ and every $w in T_p M tilde.equiv T_v (T_p M)$,
  $
    g_(exp_p (v)) ((dif exp_p)_v (v), (dif exp_p)_v (w)) = g_p (v, w).
  $
] <dg-lem-gauss>

*Proof strategy.* Embed $v$ and $w$ in the radial family of geodesics $F(s, t) = exp_p (t (v + s w))$. Apply the Symmetry Lemma $D_t (partial_s F) = D_s (partial_t F)$ and geodesic constant speed $|partial_t F| = |v + s w|$ to integrate $partial_t g(partial_t F, partial_s F)$ from $t = 0$ to $t = 1$.

#proof[
  Since $cal(E)_p$ is open and star-shaped about $0$, for $s$ sufficiently small the map $F(s, t) = exp_p (t (v + s w))$ is smooth on $(-epsilon, epsilon) times [0, 1]$. Put $T = partial_t F$ and $J = partial_s F$. Each $t$-curve $t |-> F(s, t)$ is a geodesic with $T(s, 0) = v + s w$, so $D_t T = 0$ and $g(T, T) = |v + s w|^2$ is independent of $t$. Using metric compatibility and the Symmetry Lemma $D_t J = D_s T$ gives
  $
    partial_t g(T, J) #pdf-math-align = g(D_t T, J) + g(T, D_t J) = g(T, D_s T) #pdf-math-break
    #pdf-math-align = 1 / 2 partial_s g(T, T) = 1 / 2 partial_s |v + s w|^2 = g_p (v + s w, w).
  $
  At $t = 0$, $F(s, 0) = p$ is constant in $s$, so $J(s, 0) = 0$. Integrating from $t = 0$ to $t = 1$ and evaluating at $s = 0$ yields $g_(exp_p (v))(T(0, 1), J(0, 1)) = g_p (v, w)$. Since $T(0, 1) = (dif / (dif t))|_(t=1) exp_p (t v) = (dif exp_p)_v (v)$ and $J(0, 1) = (dif / (dif s))|_(s=0) exp_p (v + s w) = (dif exp_p)_v (w)$, the identity follows.
]

#example("Gauss's lemma on the plane and round sphere")[
  In $RR^2$, $exp_p (v) = p + v$, so @dg-lem-gauss states the tautology $g(v, w) = g(v, w)$. On the unit sphere $S^2$ centered at the north pole $N$, radial geodesics are longitudes $phi.alt = "const"$ parametrized by colatitude $theta$, and metric circles about $N$ are latitudes $theta = r$. Because $g = dif theta^2 + sin^2 theta dif phi.alt^2$ has zero cross term, radial longitudes meet latitude circles orthogonally everywhere---though for $theta >= pi / 2$ the spherical circumference $2 pi sin theta$ shrinks relative to Euclidean $2 pi theta$, demonstrating that $exp_N$ is a radial isometry without preserving tangential lengths.
] <dg-ex-gauss-lemma>

#lemma("Radial geodesics minimize in a normal ball")[
  Choose $rho > 0$ so that $exp_p$ is a diffeomorphism from the open ball $B_rho (0) subset.eq T_p M$ onto a neighborhood $U$ of $p$ (a *normal ball*). If $q = exp_p (v)$ with $|v| < rho$, the radial geodesic $t |-> exp_p (t v)$, $0 <= t <= 1$, has length $|v|$ and realizes the Riemannian distance $d(p, q)$; for any piecewise $C^1$ curve $gamma$ from $p$ to $q$,
  $
    &L(gamma) >= |v| = d(p, q), \
    &L(gamma) = d(p, q) <=> \
    &quad gamma "is a monotone reparametrization of" (t |-> exp_p (t v)).
  $
  Here a monotone reparametrization uses a continuous, nondecreasing, piecewise $C^1$ parameter from $0$ to $1$, so it can include pauses.
] <dg-lem-radial-minimizing>

*Proof strategy.* Pull any curve $gamma$ inside $U without {p}$ back to $B_rho (0) without {0}$ in polar coordinates $(r, u)$, where Gauss's lemma splits $|dot(gamma)|^2$ into the radial speed $dot(r)^2$ plus an orthogonal spherical term. Integrating $dot(r)$ bounds $L(gamma)$ below by $|v|$, and curves leaving $U$ cross every sphere of radius $s < rho$.

#proof[
  Suppose $gamma : [a, b] -> M$ is any piecewise $C^1$ curve with $gamma(a) = p$ and $gamma(b) = q$. If $v = 0$ ($q = p$), the constant path has length $0$, and only constant paths have zero length. Assume $r_0 = |v| > 0$. Let $t_0 in [a, b)$ be the last time $gamma(t_0) = p$, and let $t_1 in (t_0, b]$ be the first time $t > t_0$ where $gamma$ leaves $U$ (or $t_1 = b$ if $gamma([t_0, b]) subset.eq U$). On $(t_0, t_1)$, write $gamma(t) = exp_p (r(t) u(t))$ with $r(t) = |exp_p^(-1)(gamma(t))| > 0$ and $|u(t)| = 1$. Since $g_p (u, dot(u)) = 0$, the chain rule and @dg-lem-gauss show that $(dif exp_p)_(r u)(u)$ has unit norm and is orthogonal to $(dif exp_p)_(r u)(r dot(u))$:
  $
    |dot(gamma)(t)|^2 = |(dif exp_p)_(r u)(dot(r) u + r dot(u))|^2 = dot(r)(t)^2 + |(dif exp_p)_(r u)(r dot(u))|^2 >= dot(r)(t)^2.
  $
  If the curve does not leave $U$ after $t_0$, integrate $|dot(gamma)| >= |dot(r)| >= dot(r)$ on $[t_0 + epsilon, b]$ and let $epsilon -> 0^+$ to see that the length after $t_0$ is at least $r(b) = |v|$. Equality of the total length with $|v|$ requires the prefix through $t_0$ to have zero length and, on the differentiable pieces after $t_0$, requires $dot(u) = 0$ and $dot(r) >= 0$. These conditions make the prefix constant at $p$, the direction $u$ constant after $t_0$, and the radius nondecreasing: precisely a monotone reparametrization. Conversely any such reparametrization has length $|v|$.
  If the curve exits $U$ after $t_0$, it reaches radius $s$ before exiting for each $s in (|v|, rho)$: otherwise its exit point lies in the compact set $exp_p (op("cl")(B_s (0))) subset.eq U$. The initial portion up to radius $s$ has length at least $s > |v|$. Since the radial geodesic has constant speed $|v|$ and length $|v|$, it realizes $d(p, q) = |v|$.
]

#remark("Normal balls versus the cut locus")[
  The normal-ball radius $rho$ in @dg-lem-radial-minimizing gives a *guaranteed* uniform neighborhood $U = exp_p (B_rho (0))$ inside which every radial geodesic minimizes uniquely; exiting that chosen normal ball does not by itself destroy global minimality (in $RR^2$, radial rays remain globally minimizing forever after leaving the unit normal ball $B_1 (0)$). Instead, the true threshold along each individual unit-speed geodesic $gamma(t) = exp_p (t u)$ is its *cut time* $t_"cut" (u) = sup {t > 0 : d(p, gamma(t)) = t}$: on $S^2$, every meridian has $t_"cut" (u) = pi$ at the antipodal point $-p$, where the meridian is still globally distance-minimizing ($d(p, -p) = pi$) though no longer the unique minimizer, and loses global minimality strictly beyond $t = pi$ (while remaining locally minimizing on short subarcs).
] <dg-rem-normal-ball-limit>

Even better, because $dif(exp_p)_0 = "id"_(T_p M)$ and radial lines are geodesics, $exp_p^(-1)$ constructs local coordinates centered at $p$ in which both the metric looks Euclidean at $p$ and every Christoffel symbol vanishes at $p$!

#theorem("Normal coordinates")[
  For every $p$ in a smooth Riemannian manifold, choose an orthonormal basis
  $e_1, ..., e_n$ of $(T_p M, g_p)$. Then $exp_p$ is a diffeomorphism from an open ball
  $B_rho (0) subset.eq T_p M$ onto an open neighborhood of $p$. In the resulting *normal coordinates* $(x^1, ..., x^n)$ defined by $exp_p^(-1)(q) = sum_i x^i (q) e_i$, one has
  $
    g_(i j)(p) = delta_(i j), quad Gamma^k_(i j)(p) = 0, quad "and" quad partial_ell g_(i j)(p) = 0.
  $
] <dg-thm-normal-coordinates>

*Proof strategy.* Reformulate the second-order geodesic ODE on $M$ as a smooth first-order vector field (the *geodesic spray*) on $T M$. Part VIII smooth dependence makes $exp_p$ smooth with derivative $"id"$ at $0$, so the inverse function theorem supplies a normal neighborhood, and evaluating the geodesic ODE on radial lines $t |-> t x$ forces $Gamma^k_(i j)(p) = 0$.

#proof-sketch[
  In local coordinates $(x^i, v^i)$ on $T M$, the geodesic system $dot(x)^k = v^k$, $dot(v)^k = -sum_(i, j) Gamma^k_(i j)(x) v^i v^j$ is a smooth autonomous vector field (the *geodesic spray*) on $T M$. By #part-ref(<de-ode-thm-smooth-dependence>, [Part VIII's smooth-dependence theorem]), its flow exists up to $t = 1$ on an open neighborhood of the zero section $M times {0}$ and depends smoothly on $(p, v)$. Rescaling homogeneity $gamma_(c v)(t) = gamma_v (c t)$ implies $dif(exp_p)_0 (v) = (dif / (dif t))|_(t=0) exp_p (t v) = v$, so $dif(exp_p)_0 = "id"_(T_p M)$. By the inverse function theorem (@dg-thm-inverse-function), $exp_p$ restricts to a diffeomorphism on some ball $B_rho (0)$. Because $(e_i)$ is $g_p$-orthonormal and $dif(exp_p)_0 (e_i) = e_i$, we have $g_(i j)(p) = delta_(i j)$. Finally, every ray $t |-> t a$ ($a in RR^n$) is a geodesic in normal coordinates, so $sum_(i, j) Gamma^k_(i j)(0) a^i a^j = 0$ for all $a in RR^n$; symmetry $Gamma^k_(i j) = Gamma^k_(j i)$ forces $Gamma^k_(i j)(p) = 0$, and metric compatibility gives $partial_ell g_(i j)(p) = g(nabla_(partial_ell) partial_i, partial_j)(p) + g(partial_i, nabla_(partial_ell) partial_j)(p) = 0$. The detailed verification of the global geodesic-spray domain on $T M$ appears in Lee, *Introduction to Riemannian Manifolds*, Ch. 5.
]

#example("Great circles on the round sphere")[
  On the unit sphere $S^2 subset RR^3$, the equator $gamma(t) = (cos t, sin t, 0)$ has ambient acceleration $dot.double(gamma)(t) = -gamma(t)$, which is purely normal to $S^2$; its tangential covariant acceleration $D_t dot(gamma)$ therefore vanishes, making every unit-speed great circle a geodesic. For endpoints $p, q$ with central angle $theta = arccos lr(chevron.l p, q chevron.r) in [0, pi]$, $exp_p$ is a diffeomorphism for $|v| < pi$, so for $theta < pi$ the shorter great-circle arc of length $theta$ is the unique minimizer by @dg-lem-radial-minimizing; for antipodal points ($theta = pi$), every great semicircle minimizes with length $pi$, while extending beyond $t = pi$ loses minimality.
] <dg-ex-great-circle>

#example("Geodesics in the Poincar\u{00E9} upper half-plane")[
  Using the Christoffel symbols of $HH^2$ from @dg-ex-christoffel-computations, the geodesic ODE reads
  $
    dot.double(x) - 2 / y dot(x) dot(y) = 0 quad "and" quad dot.double(y) + 1 / y (dot(x)^2 - dot(y)^2) = 0.
  $
  Check directly that vertical rays $x(t) = x_0$, $y(t) = e^(a t)$ satisfy $dot.double(y) - (dot(y)^2) / y = a^2 e^(a t) - a^2 e^(a t) = 0$ and have constant speed $|dot(gamma)| = |a|$, which is unit speed when $|a| = 1$. Likewise, Euclidean semicircles $x(t) = x_0 + R tanh t$, $y(t) = R sech t$ centered on the boundary line $y = 0$ solve both equations (with $(x - x_0)^2 + y^2 = R^2$ and unit speed $1$).
] <dg-ex-hyperbolic-geodesics>

#remark("Completeness is global")[
  The exponential map is initially local: on the punctured plane $RR^2 without {0}$ with the flat metric, the radial geodesic $(1 - t, 0)$ escapes the manifold at $t = 1$, and on $HH^2$ a vertical ray reaches $y -> oo$ in infinite proper time (length $ln(e^t) = t$). A geodesic is *complete* if it extends for all $t in RR$; metric completeness and geodesic completeness are equivalent by the Hopf--Rinow theorem for connected finite-dimensional Riemannian manifolds without boundary, developed in Extended Note A.
]

Normal coordinates reveal an essential geometric lesson: at any single point $p$, we can always make $g_(i j)(p) = delta_(i j)$ and all first derivatives $partial_ell g_(i j)(p) = 0$, so first-order derivatives of the metric hold *zero* local invariants! Measuring whether a Riemannian manifold genuinely curves away from Euclidean space requires second derivatives---the Riemann curvature tensor of Chapter 6.

#key-idea[
  Every Riemannian metric $(M, g)$ determines a unique *Levi-Civita connection* $nabla$ (torsion-free and metric-compatible) via the Koszul formula. Its parallel transport preserves inner products, its *geodesics* locally minimize arc length inside normal balls via Gauss's lemma, and *normal coordinates* flatten $g_(i j)(p) = delta_(i j)$ and $Gamma^k_(i j)(p) = 0$ at any single point---pushing all true geometric invariants to second order (curvature, Chapter 6).
]

== Exercises <dg-ch04-sec-exercises>

#exercise("Christoffel symbols of a conformal plane")[
  On $RR^2$, let $g = e^(2 u(x, y)) (dif x^2 + dif y^2)$, where $u$ is smooth. Use the Koszul
  formula to show
  $
    Gamma^k_(i j) = delta^k_j partial_i u + delta^k_i partial_j u - delta_(i j) partial^k u.
  $
  Here $partial^k u = sum_ell delta^(k ell) partial_ell u$ uses the Euclidean inverse metric, not $g^(-1)$. Compute the geodesic equation when $u(x, y) = x$.
] <dg-exer-conformal>

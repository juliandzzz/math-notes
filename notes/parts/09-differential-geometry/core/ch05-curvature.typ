#import "/notes/common/template.typ": definition, theorem, lemma, proposition, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/09-differential-geometry/lib.typ": reading-guide
#import "@preview/cetz:0.5.3" as cetz

= Curvature and geodesic variation <dg-ch05>

In Chapter 5, Riemannian normal coordinates allowed us to flatten any metric at a chosen point $p$ so that $g_(i j)(p) = delta_(i j)$ and all first derivatives $partial_ell g_(i j)(p)$ (equivalently, all Christoffel symbols $Gamma^k_(i j)(p)$) vanish. Up to first order, every Riemannian manifold looks locally indistinguishable from Euclidean space---just as a tiny patch on a sphere and a flat sheet of paper have identical first-order metric coefficients at a point.

If first derivatives of a metric carry no point invariant, what second-order geometric tensor measures whether a space genuinely bends away from Euclidean space, and how does it determine whether neighboring geodesics converge toward conjugate points or spread apart?

#prerequisites[
  - *Formal Part IX Chapters 1, 4, & 5:* Tensor fields and Lie brackets (@dg-def-tensor-field, @dg-def-lie-bracket); bundle curvature and tensoriality (@dg-def-curvature-connection, @dg-thm-curvature-tensorial); Riemannian metrics, Levi-Civita connection, Christoffel symbols, geodesics, and normal coordinates (@dg-def-riemannian-metric, @dg-thm-levi-civita, @dg-def-geodesic, @dg-thm-normal-coordinates).
  - *Formal linear algebra and calculus (Parts IV & VI):* Inner products, orthonormal bases, traces, and bilinear symmetries from Part IV (#part-ref(<co3-unit-operators>, [Linear Operators and Structure])); integration by parts and second derivatives from Part VI (#part-ref(<ra-u03-sec-multivariable>, [Chapter 3 (multivariable differentiation)])).
  - *Informal intuition (for motivation only):* Gaussian curvature of surfaces in $RR^3$ and converging longitude lines on a sphere motivate sectional curvature and Jacobi fields without entering Core proofs.
]

#reading-guide((
  (
    [Riemann curvature tensor, symmetries, and traces],
    [Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Ch. 7, pp. 193--215],
    [@dg-ch05-sec-riemann],
  ),
  (
    [Sectional curvature and model spaces],
    [Lee, *Introduction to Riemannian Manifolds*, Ch. 7--8, pp. 215--224; Ghomi, Vol. II, L12--16],
    [@dg-def-sectional-curvature],
  ),
  (
    [Jacobi fields, geodesic variation, and the index form],
    [Lee, *Introduction to Riemannian Manifolds*, Ch. 10, pp. 285--312; Ghomi, Vol. II, L12--16],
    [@dg-ch05-sec-jacobi],
  ),
))

== Riemann curvature <dg-ch05-sec-riemann>

#recall("Bundle curvature and Levi-Civita connection")[
  By @dg-thm-curvature-tensorial, the curvature $R^nabla (X, Y) s = nabla_X nabla_Y s - nabla_Y nabla_X s - nabla_([X, Y]) s$ of any bundle connection is $C^oo (M)$-multilinear in $X, Y, s$. For a Riemannian manifold $(M, g)$, @dg-thm-levi-civita supplies the unique torsion-free, metric-compatible Levi-Civita connection on $T M$.
]

As fixed in the notation section, we adopt the Riemann curvature sign convention below; for an orthonormal pair $u, v in T_p M$, sectional curvature is $K(u and v) = g(R(u, v) v, u)$, assigning $+1$ to the unit round sphere (reversing the sign of $R$ negates the fourth-slot contraction in $K$, the Ricci trace, and the curvature term of the Jacobi equation).

#definition("Curvature tensor")[
  The *Riemann curvature endomorphism* of a connection $nabla$ on $T M$ is the $(1, 3)$-tensor field
  $
    R(X, Y) Z = nabla_X nabla_Y Z - nabla_Y nabla_X Z - nabla_([X, Y]) Z.
  $
  By @dg-thm-curvature-tensorial, $R$ is $C^oo (M)$-multilinear in $X, Y, Z$ and skew in $(X, Y)$. For the Levi-Civita connection of $(M, g)$, lowering the fourth slot defines the covariant $(0, 4)$-curvature tensor
  $
    R(X, Y, Z, W) = g(R(X, Y) Z, W).
  $
] <dg-def-riemann-curvature>

In local coordinates, expanding
$
  R(partial_i, partial_j) partial_k = sum_ell R^ell_(k i j) partial_ell
$
gives
$ R^ell_(k i j) = partial_i Gamma^ell_(j k) - partial_j Gamma^ell_(i k) + sum_m (Gamma^ell_(i m) Gamma^m_(j k) - Gamma^ell_(j m) Gamma^m_(i k)). $
In normal coordinates at $p$ (@dg-thm-normal-coordinates), $Gamma(p) = 0$ kills the quadratic terms, reducing curvature at $p$ purely to first derivatives of Christoffel symbols---that is, second derivatives of $g_(i j)$! Yet because $R$ is a true tensor, $R = 0$ in one coordinate system forces $R = 0$ in *every* coordinate system, even when Christoffel symbols are nonzero.

#example("Nonzero Christoffel symbols with zero curvature in polar coordinates")[
  On the punctured Euclidean plane $(RR^2 without {0}, g = dif r^2 + r^2 dif theta^2)$, the metric components give nonzero Christoffel symbols $Gamma^r_(theta theta) = -r$ and $Gamma^theta_(r theta) = Gamma^theta_(theta r) = 1 / r$. Computing $R^r_(theta r theta)$ yields
  $
    R^r_(theta r theta) = partial_r Gamma^r_(theta theta) - partial_theta Gamma^r_(r theta) + Gamma^r_(r m) Gamma^m_(theta theta) - Gamma^r_(theta m) Gamma^m_(r theta) = -1 - 0 + 0 - (-r)(1 / r) = 0.
  $
  The quadratic $Gamma Gamma$ terms cancel the derivative $partial_r (-r) = -1$ identically: polar coordinates introduce nonzero Christoffel symbols, not genuine curvature.
] <dg-ex-polar-flat>

Combining metric compatibility with zero torsion endows the $(0, 4)$-curvature tensor $R(X, Y, Z, W) = g(R(X, Y) Z, W)$ with four rigid algebraic symmetries.

#proposition("Curvature symmetries")[
  For the Levi-Civita connection of $(M, g)$ and all vector fields $X, Y, Z, W in frak(X)(M)$,
  + *(First-pair skewness)* $R(X, Y) = -R(Y, X)$;
  + *(Second-pair skewness)* $g(R(X, Y) Z, W) = -g(R(X, Y) W, Z)$;
  + *(First Bianchi identity)* $R(X, Y) Z + R(Y, Z) X + R(Z, X) Y = 0$;
  + *(Pair interchange)* $g(R(X, Y) Z, W) = g(R(Z, W) X, Y)$.
] <dg-prop-curvature-symmetries>

*Proof strategy.* Skew-symmetry in $(X, Y)$ is immediate from $[Y, X] = -[X, Y]$. Skew-symmetry in $(Z, W)$ follows by polarizing $g(R(X, Y) Z, Z) = 0$ via twice differentiating $g(Z, Z)$ along $X, Y, [X, Y]$. The first Bianchi identity cancels via torsion-freeness and the Jacobi identity, and four cyclic Bianchi equations algebraically force pair interchange.

#proof[
  First-pair skewness $R(X, Y) = -R(Y, X)$ is immediate from $[Y, X] = -[X, Y]$. For second-pair skewness, apply metric compatibility twice to $X(Y g(Z, Z)) - Y(X g(Z, Z)) - [X, Y] g(Z, Z) = 0$:
  $
    0 &= X(2 g(nabla_Y Z, Z)) - Y(2 g(nabla_X Z, Z)) - 2 g(nabla_([X, Y]) Z, Z) \
      &= 2 g(nabla_X nabla_Y Z - nabla_Y nabla_X Z - nabla_([X, Y]) Z, Z) \
      &quad + 2 g(nabla_Y Z, nabla_X Z) - 2 g(nabla_X Z, nabla_Y Z) \
      &= 2 g(R(X, Y) Z, Z).
  $
  Replacing $Z$ by $Z + W$ yields $g(R(X, Y) Z, W) + g(R(X, Y) W, Z) = 0$.

  For the first Bianchi identity, sum $R(X, Y) Z$ over cyclic permutations of $(X, Y, Z)$, regroup the second-derivative terms by their outer derivative into $nabla_X (nabla_Y Z - nabla_Z Y)$, and apply torsion-freeness twice:
  $
    sum_"cyc" R(X, Y) Z &= sum_"cyc" (nabla_X ([Y, Z]) - nabla_([Y, Z]) X) \
      &= sum_"cyc" [X, [Y, Z]] = 0
  $
  by torsion-freeness and the Jacobi identity (@dg-prop-lie-bracket). Finally, write $R_(a b c d) = g(R(a, b) c, d)$. Applying the first Bianchi identity to the four triples $(c, d, a)$, $(a, c, b)$, $(a, d, b)$, and $(b, c, d)$ contracted against $b, d, c, a$ respectively---and using the two skew symmetries---gives
  $
    R_(c d a b) &= -R_(d a c b) - R_(a c d b) = R_(a c b d) - R_(a d b c), \
    R_(a c b d) &= R_(a b c d) + R_(b c a d), \
    R_(a d b c) &= R_(b d a c) - R_(a b c d),
  $
  together with $R_(b c a d) - R_(b d a c) = R_(b c a d) + R_(d b a c) = -R_(c d a b)$ by Bianchi on $(b, c, d)$. Substituting into the first equation yields $R_(c d a b) = 2 R_(a b c d) - R_(c d a b)$, hence $R_(a b c d) = R_(c d a b)$.
]

To distill directional and averaged curvatures from the four-index tensor $R$, we take traces and evaluate on two-dimensional planes in $T_p M$. Choosing any $g_p$-orthonormal basis $e_1, ..., e_n$ of $T_p M$, the *Ricci curvature* is the symmetric bilinear trace
$ op("Ric")(Y, Z) = sum_(i=1)^n g(R(e_i, Y) Z, e_i), $
whose symmetry $op("Ric")(Y, Z) = op("Ric")(Z, Y)$ follows directly from pair interchange, and the *scalar curvature* is its metric trace $op("Scal") = sum_(i=1)^n op("Ric")(e_i, e_i)$. On each $2$-plane inside $T_p M$, the quadratic invariant is sectional curvature.

#definition("Sectional curvature")[
  For linearly independent $u, v in T_p M$, the *sectional curvature* of the $2$-plane $Pi = op("span")(u, v)$ is
  $
    K(u, v) = (g(R(u, v) v, u)) / (g(u, u) g(v, v) - g(u, v)^2).
  $
  By the two skew symmetries of $R$, changing basis within $Pi$ scales numerator and denominator by the same squared determinant, so $K(u, v)$ depends only on the $2$-plane $Pi$. In dimension $2$, there is a single $2$-plane at each point, and $K$ is the *Gaussian curvature*.
] <dg-def-sectional-curvature>

#example("The round sphere")[
  For the unit sphere $S^n subset RR^(n+1)$, let $D$ be the flat Euclidean directional derivative and let $x$ be the outward unit normal at $x in S^n$. Differentiating $g(Y, x) = 0$ gives $g(D_X Y, x) = -g(X, Y)$, so the Levi-Civita connection (tangential projection) satisfies $D_X Y = nabla_X Y - g(X, Y) x$. Expanding $0 = D_X D_Y Z - D_Y D_X Z - D_([X, Y]) Z$ and taking the tangential part yields
  $
    R(X, Y) Z = g(Y, Z) X - g(X, Z) Y.
  $
  For every orthonormal pair $u, v$, $K(u, v) = g(g(v, v) u - g(u, v) v, u) = 1$; tracing gives $op("Ric") = (n - 1) g$ and $op("Scal") = n(n - 1)$. Euclidean space $RR^n$ has $R = 0$.
] <dg-ex-sphere-curvature>

#example("A surface of revolution metric")[
  For a warped metric $g = dif r^2 + f(r)^2 dif theta^2$ with $f(r) > 0$, the Koszul formula gives nonzero Christoffel symbols $Gamma^r_(theta theta) = -f f'$ and $Gamma^theta_(r theta) = Gamma^theta_(theta r) = f' / f$. Substitution into the coordinate curvature formula yields
  $
    R^r_(theta r theta) = partial_r (-f f') - (-f f')(f' / f) = -f f'', quad "so" quad K = (g(R(partial_r, partial_theta) partial_theta, partial_r)) / (f^2) = -(f'') / f.
  $
  Taking $f(r) = r$ recovers flat polar coordinates ($K = 0$), $f(r) = sin r$ gives the unit sphere away from its poles ($K = 1$), and $f(r) = sinh r$ gives constant negative curvature ($K = -1$). For these models the apparent singularity at $r = 0$ is a polar-coordinate singularity, not curvature blow-up.
] <dg-ex-surface-metric>

#example("Hyperbolic plane and anisotropic product curvature")[
  On the upper half-plane $(HH^2, (dif x^2 + dif y^2) / y^2)$, substituting $u = -ln y$ into the conformal curvature formula $K = -e^(-2 u)(u_(x x) + u_(y y))$ (@dg-exer-conformal-curvature) gives $u_(y y) = 1 / y^2$ and $e^(-2 u) = y^2$, hence constant sectional curvature $K = -1$. By contrast, on the product $3$-manifold $S^2 times RR$ with metric $g_(S^2) + dif t^2$, $2$-planes tangent to $S^2$ have $K = 1$, while mixed $2$-planes spanned by $v in T_p S^2$ and $partial_t$ have $R(v, partial_t) partial_t = 0$ and hence $K = 0$. Thus sectional curvature genuinely distinguishes plane directions.
] <dg-ex-hyperbolic-product>

== Jacobi fields and geodesic variation <dg-ch05-sec-jacobi>

What does curvature *do* to nearby geodesics? Consider a family of geodesics $gamma_s (t)$ spreading out from a point or moving parallel to a reference geodesic $gamma_0 (t)$. Measuring the first-order separation vector $J(t) = partial_s gamma|_(s=0)$ along $gamma_0$ produces a linear second-order ODE governed directly by the Riemann curvature along $gamma_0$.

#definition("Jacobi field")[
  Let $gamma : I -> M$ be a geodesic with velocity $T = dot(gamma)$. A smooth vector field $J$ along $gamma$ is a *Jacobi field* if it satisfies the *Jacobi equation*
  $
    D_t^2 J + R(J, T) T = 0.
  $
] <dg-def-jacobi>

#proposition("Variation fields of geodesic families are Jacobi fields")[
  If $F(s, t) = gamma_s (t)$ is a smooth variation through geodesics ($D_t partial_t F = 0$ for every $s$), then $J(t) = partial_s F(0, t)$ is a Jacobi field along $gamma_0$. Conversely, every solution to $D_t^2 J + R(J, T) T = 0$ along a compact geodesic segment arises from a smooth geodesic variation.
] <dg-prop-jacobi-variation>

#proof[
  Set $T = partial_t F$ and $J = partial_s F$, both sections of the pullback bundle $F^* T M$. Torsion-freeness gives $D_s T = D_t J$, and each curve is geodesic, so $D_t T = 0$. The coordinate fields $partial_s$ and $partial_t$ commute on the parameter domain. By the pullback connection curvature identity (@dg-def-curvature-connection),
  $
    R(J, T) T = D_s D_t T - D_t D_s T = -D_t^2 J,
  $
  so $D_t^2 J + R(J, T) T = 0$. Conversely, specifying $J(0)$ and $D_t J(0)$ gives a unique ODE solution along $gamma_0$, which is realized by varying the initial point and initial velocity of $gamma_0$ in $T M$.
]

If a nonzero Jacobi field along a geodesic segment $[0, t_1]$ satisfies $J(0) = 0$ and $J(t_1) = 0$, the endpoints $gamma(0)$ and $gamma(t_1)$ are *conjugate points* along $gamma$: infinitesimally distinct geodesics leaving $gamma(0)$ refocus at $gamma(t_1)$.

#example("Constant-curvature Jacobi fields: sin, linear, and sinh")[
  Let $gamma$ be a unit-speed geodesic in constant sectional curvature $K in {+1, 0, -1}$, and let $W(t)$ be a parallel unit vector field orthogonal to $T = dot(gamma)$. Because $R(W, T) T = K W$ when $g(W, T) = 0$ and $|W| = |T| = 1$, a field $J(t) = j(t) W(t)$ satisfies the Jacobi equation iff $j''(t) + K j(t) = 0$. Solving with $j(0) = 0$ and $j'(0) = 1$ gives:
  - $K = +1$ (unit sphere): $j(t) = sin t$, which vanishes again at $t = pi$ (antipodal conjugate points);
  - $K = 0$ (Euclidean space): $j(t) = t$, growing linearly with no conjugate points;
  - $K = -1$ (hyperbolic plane): $j(t) = sinh t$, diverging exponentially with no conjugate points.
] <dg-ex-jacobi-constant-k>

To link conjugate points directly to length and energy minimization, we differentiate the energy functional $E(gamma) = 1 / 2 integral_a^b |dot(gamma)|^2 dif t$ up to second order across fixed-endpoint curve variations.

#theorem("First and second variation of energy")[
  Let $E(gamma) = 1 / 2 integral_a^b |T|^2 dif t$, where $T = dot(gamma)$, and let
  $V(t) = partial_s gamma_s (t)|_(s=0)$ be the variation field of a smooth fixed-endpoint variation ($V(a) = V(b) = 0$). The first variation is
  $
    dif E_gamma (V) = -integral_a^b g(V, D_t T) dif t.
  $
  If $gamma$ is an affinely parametrized geodesic ($D_t T = 0$), its *index form* on smooth fields along $gamma$ with $V(a) = V(b) = 0$ is
  $
    I(V, V) = (dif^2 / (dif s^2))|_(s=0) E(gamma_s) = integral_a^b (|D_t V|^2 - g(R(V, T) T, V)) dif t.
  $
  Every energy-minimizing (and hence every constant-speed length-minimizing) geodesic satisfies
  $
    gamma "is energy-minimizing" ==> forall V "smooth along" gamma, \
    quad (V(a) = V(b) = 0 ==> I(V, V) >= 0).
  $
] <dg-thm-index-form>

*Proof strategy.* Use $D_s T = D_t V$ and metric compatibility to integrate $dif E / dif s$ by parts once, revealing $D_t T = 0$ as the Euler--Lagrange equation. Differentiating again at a geodesic moves $D_s$ past $D_t$ via the curvature commutator $D_s D_t T = D_t D_s T + R(V, T) T$, and a second integration by parts yields the index form.

#proof[
  Write $F(s, t) = gamma_s (t)$, $T = partial_t F$, and $V = partial_s F$ on the whole parameter rectangle; the variation field of $gamma$ is the restriction of $V$ to $s = 0$. Torsion-freeness gives $D_s T = D_t V$, and metric compatibility gives
  $
    (dif / (dif s)) E(gamma_s) &= integral_a^b g(D_s T, T) dif t = integral_a^b g(D_t V, T) dif t \
      &= [g(V, T)]_a^b - integral_a^b g(V, D_t T) dif t.
  $
  Because the endpoints are fixed, $V(a) = V(b) = 0$, proving the first variation formula at $s = 0$.

  Differentiating a second time at $s = 0$ where $D_t T = 0$, the term $g(D_s V, D_t T)$ vanishes and the curvature definition gives
  $
    D_s D_t T = D_t D_s T + R(V, T) T = D_t^2 V + R(V, T) T.
  $
  Integrating by parts with $V(a) = V(b) = 0$ produces
  $
    (dif^2 / (dif s^2))|_(s=0) E(gamma_s) #pdf-math-align = -integral_a^b g(V, D_t^2 V + R(V, T) T) dif t #pdf-math-break
    #pdf-math-align = integral_a^b (|D_t V|^2 - g(R(V, T) T, V)) dif t.
  $
  Polarizing this quadratic form on smooth vector fields along $gamma$ vanishing at $a$ and $b$ gives the symmetric bilinear form
  $
    I(V, W) #pdf-math-align = integral_a^b (g(D_t V, D_t W) - g(R(V, T) T, W)) dif t #pdf-math-break
    #pdf-math-align = -integral_a^b g(D_t^2 V + R(V, T) T, W) dif t.
  $
  Thus an endpoint-vanishing field $V$ lies in the *kernel* of the bilinear form $I$---meaning $I(V, W) = 0$ for *every* smooth field $W$ along $gamma$ with $W(a) = W(b) = 0$---if and only if $D_t^2 V + R(V, T) T = 0$, i.e., $V$ is a Jacobi field vanishing at $a$ and $b$ (for the converse, test against $W = rho(t)(D_t^2 V + R(V, T) T)$ for a smooth nonnegative bump function $rho$ supported in $(a, b)$; when $I$ is indefinite, the weaker quadratic condition $I(V, V) = 0$ alone does not force $V$ to be a Jacobi field). By the second-derivative test, a local minimum of $E$ ensures that $I$ is positive semidefinite ($I(V, V) >= 0$ for all endpoint-vanishing $V$), in which case $I(V, V) = 0$ forces $V in ker I$ by Cauchy--Schwarz ($|I(V, W)|^2 <= I(V, V) I(W, W)$). Since Cauchy--Schwarz also gives $L(gamma)^2 <= 2(b - a) E(gamma)$ with equality at constant speed, a constant-speed length minimizer minimizes $E$ as well. (These index-form estimates underlie Bonnet--Myers and Cartan--Hadamard in Extended Note B.)
]

#example("Index form on the round sphere")[
  Along a unit-speed great circle on the unit sphere, let $N$ be a parallel unit
  normal field and set $V(t) = sin(t) N(t)$ on $[0, pi]$. Since the sectional
  curvature is $1$, this is a Jacobi field vanishing at both endpoints, and
  $
    I(V, V) = integral_0^pi (cos(t)^2 - sin(t)^2) dif t = 0.
  $
  The endpoints are conjugate, and this nontrivial Jacobi field in $ker I$ shows that a minimizing geodesic can have a degenerate (yet positive semidefinite) index form.

  More generally, let $gamma : [0, L] -> M$ be a unit-speed geodesic and $N$ a parallel unit normal field along it for which the plane spanned by $N$ and $dot(gamma)$ has constant sectional curvature $K > 0$. Now take $V(t) = sin(pi t / L) N(t)$. Integrating the squared sine and cosine terms gives
  $
    I(V, V) = L / 2 (pi^2 / L^2 - K).
  $
  Thus $L > pi / sqrt(K)$ gives $I(V, V) < 0$, so this geodesic does not minimize length.
] <dg-ex-index-form-sphere>

#example("Euclidean geodesic index form")[
  In $RR^n$, curvature vanishes ($R = 0$) and a geodesic is a straight segment. For every
  endpoint-vanishing field $V$ along $[a, b]$,
  $
    I(V, V) = integral_a^b |dot(V)|^2 dif t >= 0.
  $
  Equality forces $dot(V) = 0$, so $V$ is constant and hence zero by $V(a) = 0$. This contrasts sharply with the sphere example, where positive curvature creates conjugate points and negative-index variations past length $pi$.
] <dg-ex-index-form-euclidean>

#figure(
  cetz.canvas(length: 0.9cm, padding: 0.25, {
    import cetz.draw: *
    let ink = rgb("#243B53")
    let muted = rgb("#91A1AE")
    let accent = rgb("#276678")
    let center = (-2.4, 0.25)

    // Project several great semicircles with common antipodal endpoints.
    circle(center, radius: 1.05, stroke: muted + 0.9pt, fill: rgb("#F7F9FB"))
    arc(center, start: 90deg, stop: 270deg, radius: (0.88, 1.05), stroke: muted + 0.8pt)
    arc(center, start: 90deg, stop: -90deg, radius: (0.88, 1.05), stroke: muted + 0.8pt)
    arc(center, start: 90deg, stop: 270deg, radius: (0.62, 1.05), stroke: muted + 1pt)
    arc(center, start: 90deg, stop: -90deg, radius: (0.62, 1.05), stroke: accent + 1.6pt)
    circle((-2.4, 1.3), radius: 0.055, stroke: none, fill: ink)
    circle((-2.4, -0.8), radius: 0.055, stroke: none, fill: ink)
    content((-2.4, 1.68), [$p$])
    content((-2.4, -1.14), [$-p$])
    content((-1.44, 0.34), [$gamma$])

    // Short normal arrows have lengths proportional to sin(t).
    line((-1.96, 0.99), (-2.22, 0.99), stroke: accent + 1pt, mark: (end: ">"))
    line((-1.78, 0.25), (-2.24, 0.25), stroke: accent + 1pt, mark: (end: ">"))
    line((-1.96, -0.49), (-2.22, -0.49), stroke: accent + 1pt, mark: (end: ">"))
    content((-2.2, 0.48), [$J(t)$])
    content((-3.2, -1.55), [$S^2, K=1$])

    // The scalar coefficient sin(t) is positive between its endpoint zeros.
    content((1.72, 1.72), [$J(t) = sin(t) W(t)$])
    line((0.15, -0.55), (3.5, -0.55), stroke: muted + 0.8pt, mark: (end: ">"))
    line((0.15, -0.55), (0.15, 0.72), stroke: muted + 0.8pt)
    line(
      (0.15, -0.55),
      (0.52, -0.18),
      (0.89, 0.13),
      (1.26, 0.35),
      (1.7, 0.45),
      (2.08, 0.35),
      (2.45, 0.13),
      (2.82, -0.18),
      (3.2, -0.55),
      stroke: accent + 1.7pt,
    )
    circle((0.15, -0.55), radius: 0.05, stroke: none, fill: ink)
    circle((3.2, -0.55), radius: 0.05, stroke: none, fill: ink)
    content((0.32, -0.78), [$J(0) = 0$])
    content((3.04, -0.78), [$J(pi) = 0$])
    content((0.15, -1.08), [$0$])
    content((1.7, -1.08), [$pi/2$])
    content((3.2, -1.08), [$pi$])
    content((3.53, -0.55), [$t$])
  }),
  caption: [Several great semicircles of the unit sphere join $p$ to $-p$; the blue one is unit speed. For $0 <= t <= pi$, its normal Jacobi field is $J(t) = sin(t) W(t)$, where $W$ is a parallel unit normal field along the reference geodesic and $K = 1$. The plotted field vanishes only at $t = 0$ and $t = pi$, with no earlier conjugate point.],
)

The Riemann tensor resolves the second-order flatness puzzle left by normal coordinates: it vanishes identically iff the manifold is locally isometric to Euclidean space, its sectional curvatures determine all components via the curvature symmetries including the first Bianchi identity, and its contraction inside the Jacobi equation and second variation of energy governs focusing and conjugate points along geodesics.

#key-idea[
  The *Riemann curvature tensor* $R(X, Y) Z = nabla_X nabla_Y Z - nabla_Y nabla_X Z - nabla_([X, Y]) Z$ captures the second-order metric geometry invisible in normal coordinates at a single point. Its skew, Bianchi, and pair-interchange symmetries reduce curvature at a point to *sectional curvatures* $K(u, v)$, while the *Jacobi equation* $D_t^2 J + R(J, T) T = 0$ and the *index form* $I(V, V)$ turn curvature bounds directly into conjugate-point and minimizing-geodesic bounds. Next, Chapter 7 develops metric-independent flows, Lie derivatives, and symmetries.
]

== Exercises <dg-ch05-sec-exercises>

#exercise("Curvature from a conformal factor")[
  For $g = e^(2 u) (dif x^2 + dif y^2)$ on an open subset of $RR^2$, show
  $
    K = -e^(-2 u) (u_(x x) + u_(y y)).
  $
  Use it to compute curvature for $u = -log y$ on the upper half-plane $y > 0$.
] <dg-exer-conformal-curvature>

#exercise("Jacobi fields on the sphere")[
  Along a unit-speed great circle on $S^2$, solve the Jacobi equation for a
  perpendicular field with $J(0) = 0$ and $D_t J(0) = w$. At what positive times
  does this field vanish again, and what does that say about conjugate points?
] <dg-exer-jacobi-sphere>

#import "/notes/common/template.typ": (
  corollary, definition, example, exercise, key-idea, lean-source, lemma,
  prerequisites, proof, proof-sketch, proposition, recall, reference-note,
  remark, theorem, pdf-math-align, pdf-math-break,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/common/tables.typ": guide-table

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.05fr, 2.05fr, 1.2fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Variational Calculus and Optimal Control <de-var-chapter>

  In finite-dimensional calculus, a smooth unconstrained minimizer satisfies $gradient f(x)=0$.
  The Hessian supplies a second-order test when it is nondegenerate. When the unknown is no longer a finite
vector in $RR^n$ but an entire *curve* $y : [a, b] -> RR^n$---such as the shortest path between two points,
the equilibrium shape of a hanging cable, or a minimum-energy trajectory steered by a control $u(t)$---two
new obstructions block ordinary calculus. First, the domain of candidate curves is infinite-dimensional,
so closed bounded sets need not be compact and minimizing sequences of smooth $C^1$ curves can sharpen
into corners outside $C^1$. Second, perturbing an entire trajectory means testing infinitely many
admissible variations $eta$ at once while honoring boundary, integral, or differential-equation
constraints.

How do we differentiate a functional over paths, convert infinitely many directional derivative tests into
an ODE, and distinguish genuine minimizers from saddle paths?

#prerequisites[
  - *Formal Part VIII Core:* Classical ODE solutions, local existence, and Hamiltonian phase-space systems
    from Chapters 1--2 (@de-ode-picard-lindelof, @de-dynamics-def-hamiltonian, @de-dynamics-prop-energy).
  - *Formal earlier Core:* Multivariable differentiation, Fr#("\u{00E9}")chet derivatives, and Taylor's formula
    (#part-ref(<ra-u03-sec-multivariable>, [Part VI, Chapter 3]),
    #part-ref(<ra-u03-def-frechet>, [Fr#("\u{00E9}")chet derivative]));
    Fundamental Theorem of Calculus and integration by parts (#part-ref(<ra-u04-thm-ftc1>, [Part VI,
    Chapter 4]), #part-ref(<ra-u04-thm-integration-by-parts>, [integration by parts]));
    $L^p$ spaces and Riesz--Fischer completeness (#part-ref(<ra-u07-def-lp>, [Part VI, Chapter 9]),
    #part-ref(<ra-u07-thm-riesz-fischer>, [Riesz--Fischer]));
    and normed spaces and Cauchy--Schwarz (#part-ref(<co4-u4-def-norm>, [Part VI, Chapter 8]),
    #part-ref(<co4-u4-lem-cs>, [Cauchy--Schwarz])).
  - *Informal intuition (for motivation only):* Mechanical kinetic and potential energy, shortest paths, and
    optimal trajectories motivate examples and are never invoked inside Core proofs.
]

#reading-guide((
  (
    [Functionals, admissible spaces, and first variation],
    [Gelfand--Fomin [8]; Liberzon [9]],
    [@de-var-admissible, @de-var-first-variation],
  ),
  (
    [Natural boundary conditions and constraints],
    [Gelfand--Fomin [8]; Liberzon [9]],
    [@de-var-boundary, @de-var-constraints],
  ),
  (
    [Dirichlet energy, geodesics, and Lagrangian mechanics],
    [Gelfand--Fomin [8]; Arnold [5]],
    [@de-var-example, @de-var-mechanics],
  ),
  (
    [Elementary Pontryagin principle, second variation, and direct method],
    [Liberzon [9]; Pontryagin et al. [18]; Gelfand--Fomin [8]],
    [@de-var-pmp, @de-var-limitations],
  ),
))

== Functionals and admissible paths <de-var-admissible>

Before taking a derivative of an integral functional, we must specify both the integrand (the *Lagrangian*)
and the space of competing curves (*admissible class*), because changing the class changes which endpoint
perturbations are permitted and whether minimizers can even exist.

#definition("Integral functional and admissible path classes")[
  Let $a < b$ and let $L : [a, b] times RR^n times RR^n -> RR$ be a continuous *Lagrangian* written
  $L(t, y, v)$. Its associated *integral functional* is
  $
    J[y] = integral_a^b L(t, y(t), y'(t)) dif t.
  $
  + For prescribed endpoints $A, B in RR^n$, the classical *fixed-endpoint admissible class* is
    $
      op("Adm")_(A, B) = {y in C^1([a, b]; RR^n) : y(a) = A, quad y(b) = B},
    $
    whose *admissible variations* are
    $
      op("Var")_0 = {eta in C^1([a, b]; RR^n) : eta(a) = eta(b) = 0}.
    $
  + When one or both endpoints are *free*, the corresponding endpoint constraint on $y$ and $eta$ is
    omitted.
  + For quadratic energies controlling only $integral_a^b norm(y'(t))^2 dif t$, the natural finite-energy
    space on $[a, b]$ is $H^1(a, b; RR^n)$, consisting of paths $y : [a, b] -> RR^n$ satisfying
    $
      y in H^1(a, b; RR^n) quad <==> quad &exists v in L^2(a, b; RR^n), forall t in [a, b], \
      &quad y(t) = y(a) + integral_a^t v(s) dif s,
    $
    with weak derivative $y' = v$.
] <de-var-def-admissible>

Why is $H^1(a, b)$ safe to use with pointwise endpoint values $y(a)$ and $y(b)$, unlike $L^2(a, b)$ whose
elements are only equivalence classes defined almost everywhere? Because integrating an $L^2$ derivative
restores uniform continuity in one dimension.

#lemma([Continuity and endpoint traces of one-dimensional $H^1$ paths])[
  Every $y in H^1(a, b; RR^n)$ is continuous on $[a, b]$ and satisfies
  $
    norm(y(t) - y(s)) <= abs(t - s)^(1/2) (integral_a^b norm(y'(tau))^2 dif tau)^(1/2) quad "for all" s, t in [a, b].
  $
  In particular, pointwise evaluations $y(a)$ and $y(b)$ are well defined and continuous in the $H^1$ norm.
] <de-var-lem-h1-cont>

#proof[
  By @de-var-def-admissible, for $a <= s <= t <= b$, $y(t) - y(s) = integral_s^t y'(tau) dif tau$.
  Applying Cauchy--Schwarz (#part-ref(<co4-u4-lem-cs>, [Part VI, Chapter 8])) componentwise yields
  $
    norm(y(t) - y(s)) #pdf-math-align <= integral_s^t norm(y'(tau)) dif tau
    <= (integral_s^t 1 dif tau)^(1/2) (integral_s^t norm(y'(tau))^2 dif tau)^(1/2) #pdf-math-break
    #pdf-math-align <= sqrt(t - s) norm(y')_(L^2(a, b)).
  $
  In addition, averaging the increment estimate in $s$ and using Cauchy--Schwarz bounds each $norm(y(t))$ by $(b-a)^(-1/2) norm(y)_(L^2) + (b-a)^(1/2) norm(y')_(L^2)$, proving continuity of endpoint evaluation.
]

The next example shows concretely why minimizing even the simplest quadratic energy can fail inside
$C^1$ and succeed inside $H^1$.

#example([A smooth admissible class failing attainment while $H^1$ attains])[
  Consider minimizing $J[y] = integral_(-1)^1 y'(t)^2 dif t$ subject to $y(-1) = y(1) = 0$ and the
  midpoint condition $y(0) = 1$. By Cauchy--Schwarz on $[-1, 0]$ and $[0, 1]$, any admissible $y$ satisfies
  $
    integral_(-1)^0 y'(t)^2 dif t >= (integral_(-1)^0 y'(t) dif t)^2 = (y(0) - y(-1))^2 = 1,
  $
  and similarly $integral_0^1 y'(t)^2 dif t >= 1$, giving $J[y] >= 2$. On $[-1, 1]$, smoothing the corner of
  $1 - abs(t)$ near $0$ by defining $y_(epsilon)(t) = (1 - epsilon / 2)^(-1) (1 - abs(t))$ for
  $abs(t) >= epsilon$ and $(1 - epsilon / 2)^(-1) (1 - epsilon / 2 - t^2 / (2 epsilon))$ for
  $abs(t) < epsilon$ ($0 < epsilon < 1$) produces $C^1$ competitors with $y_(epsilon)(plus.minus 1) = 0$,
  $y_(epsilon)(0) = 1$, and $J[y_epsilon] = (1 - epsilon / 2)^(-2) (2 - 4 epsilon / 3) -> 2$ as
  $epsilon -> 0^+$. Yet equality in Cauchy--Schwarz holds if and only if $y'(t) eq.triple 1$ on $[-1, 0)$
  and $y'(t) eq.triple -1$ on $(0, 1]$, which has a corner at $0$ and cannot lie in $C^1([-1, 1])$. Thus
  the infimum $2$ is never attained in $C^1$, whereas the piecewise-linear tent $y_*(t) = 1 - abs(t)$ belongs
  to $H^1(-1, 1)$ and attains $J[y_*] = 2$.
]

To look for extremizers inside a chosen admissible class, we perturb a candidate path $y$ along one
admissible direction $eta$ at a time.

#recall("Fr\u{00E9}chet versus directional derivatives")[
  From #part-ref(<ra-u03-def-frechet>, [Part VI, Chapter 3]), a Fr#("\u{00E9}")chet derivative approximates a map
  uniformly over a whole ball in a chosen norm. Differentiating $epsilon |-> J[y + epsilon eta]$ at
  $epsilon = 0$ for a fixed direction $eta$ defines only a directional (G#("\u{00E2}")teaux) derivative; it does not by
  itself assert Fr#("\u{00E9}")chet differentiability on $C^1([a, b])$ or $H^1(a, b)$.
]

#definition("First variation and stationary path")[
  Let $y$ lie in an admissible class. A variation $eta$ is *admissible* at $y$ when
  $exists epsilon_0 > 0, forall epsilon in (-epsilon_0, epsilon_0)$, $y + epsilon eta$ remains admissible. The
  *first variation* (G#("\u{00E2}")teaux derivative) of $J$ at $y$ in direction $eta$ is
  $
    delta J[y](eta) = lr(frac(dif, dif epsilon) J[y + epsilon eta]|)_(epsilon = 0),
  $
  whenever this derivative exists. The path $y$ is *stationary* for $J$ relative to the admissible class if
  $
    forall eta "admissible at" y, quad delta J[y](eta) = 0.
  $
  Stationarity is a first-order necessary condition at any interior local extremizer; it does not
  distinguish a minimum from a maximum or a saddle point.
] <de-var-def-stationary>

== First variation and the Euler--Lagrange equation <de-var-first-variation>

Computing $delta J[y](eta)$ for an integral functional turns an infinite-dimensional directional derivative
into an integral pairing against $eta$ and $eta'$.

#proposition("First-variation formula under integral differentiation")[
  Let $L$ be continuous, with jointly continuous state and velocity derivatives $L_y$ and $L_v$ on
  $[a,b] times RR^n times RR^n$, and let $y, eta in C^1([a,b]; RR^n)$. Then
  $
    delta J[y](eta) = integral_a^b (L_(y)(t, y(t), y'(t)) dot eta(t) + L_(v)(t, y(t), y'(t)) dot eta'(t)) dif t.
  $
  If additionally $L$ is $C^2$ and $y in C^2([a, b]; RR^n)$, then $t |-> L_(v)(t, y(t), y'(t))$ is $C^1$ and
  integration by parts yields
  $
    delta J[y](eta) = integral_a^b (L_y - frac(dif, dif t) L_v) dot eta dif t + lr([L_v dot eta]|)_a^b.
  $
] <de-var-prop-first-var>

#proof[
  Fix $y, eta in C^1([a, b]; RR^n)$. As $(t, epsilon)$ ranges over $[a, b] times [-1, 1]$, the arguments
  $(t, y(t) + epsilon eta(t), y'(t) + epsilon eta'(t))$ remain inside a compact subset $K$ of
  $[a, b] times RR^n times RR^n$. Since $L_y$ and $L_v$ are continuous on $K$, they are uniformly continuous
  and bounded there. By the multivariable Mean-Value Theorem (#part-ref(<ra-u03-sec-multivariable>, [Part VI,
  Chapter 3])), the difference quotient
  $
    frac(L(t, y + epsilon eta, y' + epsilon eta') - L(t, y, y'), epsilon)
  $
  converges uniformly for $t in [a, b]$ as $epsilon -> 0$ to $L_(y)(t, y, y') dot eta + L_(v)(t, y, y') dot eta'$.
  Uniform convergence passes through the integral (#part-ref(<ra-u04-thm-uniform-integral>, [Part VI,
  Chapter 4])), giving the first formula. When $L in C^2$ and $y in C^2$, the multivariable chain rule
  makes $t |-> L_(v)(t, y(t), y'(t))$ continuously differentiable, and integrating $L_v dot eta'$ by parts
  (#part-ref(<ra-u04-thm-integration-by-parts>, [Part VI, Chapter 4])) produces the second formula.
]

Notice the exact role of $C^2$ regularity: it ensures $t |-> L_(v)(t, y(t), y'(t))$ is $C^1$ so integration
by parts is valid pointwise. Once the variation $eta$ has been isolated outside all derivatives, a single
locality lemma eliminates the integral completely.

#lemma("Fundamental lemma of the calculus of variations")[
  Let $g in C([a, b]; RR^n)$. If $integral_a^b g(t) dot eta(t) dif t = 0$ for every
  $eta in C^1([a, b]; RR^n)$ with $eta(a) = eta(b) = 0$ (and even for all $eta in C_c^1((a, b); RR^n)$),
  then $g(t) = 0$ for all $t in [a, b]$.
] <de-var-lem-fund>

*Proof strategy.* Test each coordinate $g_i$ independently. If $g_(i)(t_0) > 0$ at an interior point $t_0$,
continuity keeps $g_i > 0$ on a small subinterval $[t_0 - delta, t_0 + delta] subset (a, b)$, and an
explicit nonnegative polynomial $C^1$ bump supported on $[t_0 - delta, t_0 + delta]$ gives a strictly
positive integral.

#proof[
  Suppose for contradiction that $g_(i)(t_0) != 0$ for some coordinate $i$ and some $t_0 in (a, b)$ (by
  continuity, if $g_i$ vanished on $(a, b)$ it would vanish on $[a, b]$). Replacing $g$ by $-g$ if
  necessary, assume $g_(i)(t_0) > 0$. By continuity of $g_i$, pick $delta > 0$ so that
  $[t_0 - delta, t_0 + delta] subset (a, b)$ and $g_(i)(t) >= (g_(i)(t_0)) / 2 > 0$ on $[t_0 - delta, t_0 + delta]$.
  Define the scalar $C^1$ bump
  $
    phi(t) = cases((t - (t_0 - delta))^2 (t_0 + delta - t)^2 & "if" abs(t - t_0) <= delta, 0 & "otherwise")
  $
  and take $eta(t) = phi(t) e_i$ (where $e_i$ is the $i$th standard basis vector). Both $phi$ and $phi'$
  vanish at $t_0 plus.minus delta$, so $eta in C_c^1((a, b); RR^n)$ is admissible, while $phi(t) > 0$ on
  $(t_0 - delta, t_0 + delta)$ gives
  $
    integral_a^b g(t) dot eta(t) dif t = integral_(t_0 - delta)^(t_0 + delta) g_(i)(t) phi(t) dif t >= frac(g_(i)(t_0), 2) integral_(t_0 - delta)^(t_0 + delta) phi(t) dif t > 0,
  $
  contradicting the hypothesis.
]

#theorem("Euler\u{2013}Lagrange necessary condition")[
  Suppose $L$ is $C^2$ and $y in C^2([a, b]; RR^n)$ is stationary for the functional
  $
    J[y] = integral_a^b L(t, y, y') dif t
  $
  among paths with fixed endpoints $y(a) = A$, $y(b) = B$. Then, for every $t in [a, b]$,
  $
    L_(y)(t, y(t), y'(t)) - frac(dif, dif t) L_(v)(t, y(t), y'(t)) = 0.
  $
] <de-var-thm-el>

#proof[
  For any fixed-endpoint variation $eta in C^1([a, b]; RR^n)$ with $eta(a) = eta(b) = 0$, the
  integration-by-parts identity of @de-var-prop-first-var eliminates the boundary term
  $[L_v dot eta]_a^b = 0$ and yields
  $
    0 = delta J[y](eta) = integral_a^b (L_(y)(t, y(t), y'(t)) - frac(dif, dif t) L_(v)(t, y(t), y'(t))) dot eta(t) dif t.
  $
  Because $g(t) = L_(y)(t, y(t), y'(t)) - frac(dif, dif t) L_(v)(t, y(t), y'(t))$ is continuous on $[a, b]$,
  @de-var-lem-fund forces $g(t) = 0$ for all $t in [a, b]$.
]

If $y$ belongs only to $H^1(a, b; RR^n)$, assume that $L_y$ and $L_v$ along $y$ are locally integrable and that differentiation under the integral gives the first variation. Then $t |-> L_(v)(t, y(t), y'(t))$ need not be classically
differentiable, so integration by parts cannot be performed pointwise. Instead,
$delta J[y](eta) = 0$ for all $eta in C_c^(infinity)((a, b); RR^n)$ expresses the *weak Euler--Lagrange
equation*: $L_y$ is the weak derivative of $L_v$ (in the sense of Chapter 4,
@de-pde-sobolev-definition); upgrading a weak $H^1$ stationary curve to $C^2$ requires a separate regularity
theorem.

#example("Shortest plane graph between two points")[
  The arc-length functional for a graph $y : [a, b] -> RR$ with $y(a) = A$, $y(b) = B$ is
  $
    ell[y] = integral_a^b sqrt(1 + y'(t)^2) dif t,
  $
  with smooth Lagrangian $L(v) = sqrt(1 + v^2)$. Since $L_y = 0$ and $L_v = v / sqrt(1 + v^2)$, any $C^2$
  stationary path solves
  $
    frac(dif, dif t) (frac(y'(t), sqrt(1 + y'(t)^2))) = 0.
  $
  Hence $(y'(t)) / sqrt(1 + y'(t)^2)$ is constant, which forces $y'(t)$ to be constant because
  $v |-> v / sqrt(1 + v^2)$ is strictly increasing on $RR$. Imposing the endpoints gives the unique
  stationary path $y_*(t) = A + (B - A)(t - a) / (b - a)$.
]

== Free endpoints and natural boundary conditions <de-var-boundary>

When one or both endpoint values $y(a), y(b)$ are left free (possibly penalized by an endpoint cost
$Psi(y(a), y(b))$), admissible variations need no longer vanish at the free endpoint. Testing interior
variations first and endpoint variations second turns the boundary terms of
@de-var-prop-first-var into natural boundary conditions.

#proposition("Natural boundary conditions for free endpoints")[
  Let $L$ be $C^2$ on $[a, b] times RR^n times RR^n$, let $Psi in C^1(RR^n times RR^n)$, and suppose
  $y in C^2([a, b]; RR^n)$ is stationary for
  $
    J[y] = integral_a^b L(t, y, y') dif t + Psi(y(a), y(b))
  $
  with both endpoints free. Then $y$ satisfies the Euler--Lagrange equation on $[a, b]$ together with the
  *natural boundary conditions*
  $
    L_(v)(a, y(a), y'(a)) = gradient_1 Psi(y(a), y(b)), quad L_(v)(b, y(b), y'(b)) = -gradient_2 Psi(y(a), y(b)).
  $
  If only one endpoint is free, only its corresponding natural condition holds; when $Psi eq.triple 0$,
  free endpoints satisfy $L_v = 0$.
] <de-var-prop-natural-bc>

*Proof strategy.* First restrict $eta$ to $C_c^1((a, b); RR^n)$ so endpoint terms vanish and
@de-var-lem-fund forces the interior Euler--Lagrange equation. Substituting that back kills the integral
term for *all* $eta in C^1([a, b]; RR^n)$, leaving linear combinations of $eta(a)$ and $eta(b)$ whose
coefficients must vanish.

#proof[
  Differentiating $epsilon |-> J[y + epsilon eta]$ at $epsilon = 0$ and applying
  @de-var-prop-first-var gives
  $
    delta J[y](eta) = integral_a^b (L_y - frac(dif, dif t) L_v) dot eta dif t + (gradient_1 Psi - L_(v)(a)) dot eta(a) + (gradient_2 Psi + L_(v)(b)) dot eta(b).
  $
  First test with $eta in C_c^1((a, b); RR^n)$, where $eta(a) = eta(b) = 0$. @de-var-lem-fund gives
  $L_y - frac(dif, dif t) L_v = 0$ on $[a, b]$. Substituting this back into $delta J[y](eta) = 0$ leaves
  $
    (gradient_1 Psi - L_(v)(a)) dot eta(a) + (gradient_2 Psi + L_(v)(b)) dot eta(b) = 0
  $
  for every $eta in C^1([a, b]; RR^n)$. Choosing linear variations with $eta(a) = e_i, eta(b) = 0$ and
  $eta(a) = 0, eta(b) = e_i$ forces $L_(v)(a) = gradient_1 Psi$ and $L_(v)(b) = -gradient_2 Psi$.
]

If an endpoint is constrained to a smooth submanifold rather than fully fixed or free, the boundary
coefficient need only annihilate tangent variations; equivalently it lies in the conormal space of that
endpoint constraint. Moving endpoint *times* add further transversality terms and are treated in Liberzon [9].

#example("Penalty-to-fixed limit at a free right endpoint")[
  Minimize $J_(k)[y] = integral_0^1 (y'(t))^2 / 2 dif t + k (y(1) - 1)^2 / 2$ over $C^1([0, 1])$ with
  $y(0) = 0$ fixed and $y(1)$ free ($k >= 0$). The Euler--Lagrange equation is $y'' = 0$, so $y(t) = c t$.
  Since $Psi(y(1)) = k(y(1) - 1)^2 / 2$ and $L_v = y'$, @de-var-prop-natural-bc gives
  $y'(1) = -k(y(1) - 1)$, i.e., $c = -k(c - 1)$, so
  $
    y_(k)(t) = frac(k, 1 + k) t.
  $
  At $k = 0$ (no terminal penalty), the natural condition is $y'(1) = 0$, yielding $y_0 eq.triple 0$. As
  $k -> +infinity$ (increasing penalty), $y_(k)(t) -> t$, recovering the fixed-endpoint path $y(1) = 1$.
]

== Integral and pointwise constraints <de-var-constraints>

Many variational problems restrict admissible paths by an auxiliary integral budget (*isoperimetric
constraint*) or a pointwise geometric equation (*holonomic constraint*).

#definition("Isoperimetric and holonomic constraints")[
  Let $a < b$ and $y : [a, b] -> RR^n$.
  + An *isoperimetric constraint* fixes one or more integral functionals of the form
    $
      K[y] = integral_a^b G(t, y(t), y'(t)) dif t = C,
    $
    where $G$ is $C^2$ and $C in RR$ is given. The constraint satisfies the *regular constraint qualification*
    at $y$ when $delta K[y]$ is a nonzero linear functional on the variation space:
    $
      exists eta in op("Var")_0, quad delta K[y](eta) != 0.
    $
  + A *holonomic constraint* imposes a pointwise equation and full-rank regularity along $y$, where
    $Phi : [a, b] times RR^n -> RR^m$ ($m < n$) is smooth:
    $
      forall t in [a, b], quad (Phi(t, y(t)) = 0 and op("rank") D_y Phi(t, y(t)) = m).
    $
] <de-var-def-constraints>

Under the regular constraint qualification, an isoperimetric extremal behaves like an unconstrained
stationary path of an augmented Lagrangian.

#theorem("Isoperimetric Lagrange multiplier rule (cited)")[
  Suppose $y in C^2([a, b]; RR^n)$ extremizes $J$ subject to fixed endpoints and $K[y] = C$.
  + In general, there exist multipliers $(lambda_0, lambda) != (0, 0)$ in $RR^2$ such that $y$ satisfies
    the Euler--Lagrange equation for the augmented Lagrangian $lambda_0 L + lambda G$.
  + If the regular constraint qualification holds ($delta K[y] != 0$ on fixed-endpoint variations), one may
    normalize $lambda_0 = 1$, so there is a unique $lambda in RR$ for which $y$ satisfies the
    Euler--Lagrange equation for $L + lambda G$.
] <de-var-thm-isoperimetric>

#reference-note[
  The infinite-dimensional Lagrange multiplier theorem (@de-var-thm-isoperimetric) is cited without proof;
  see Gelfand--Fomin [8]. For several integral constraints $K_1, dots, K_m$, the regular qualification is
  linear independence of the functionals $delta K_1[y], dots, delta K_(m)[y]$ (surjectivity into $RR^m$).
  When qualification fails, an extremal can be *abnormal* with $lambda_0 = 0$.
]

#example("Regular isoperimetric path versus an abnormal failure of qualification")[
  + *Regular constraint:* Minimize $J[y] = integral_0^1 (y'(t))^2 / 2 dif t$ subject to $y(0) = y(1) = 0$ and
    $K[y] = integral_0^1 y(t) dif t = 1$. At any admissible $y$, $delta K[y](eta) = integral_0^1 eta(t) dif t$,
    which is nonzero (for instance, at $eta(t) = t(1 - t)$, $delta K[y](eta) = 1 / 6 != 0$). Thus
    @de-var-thm-isoperimetric gives $L + lambda G = (y')^2 / 2 + lambda y$, whose Euler--Lagrange equation
    $y'' = lambda$ with $y(0) = y(1) = 0$ and $K[y] = 1$ yields $lambda = -12$ and $y_*(t) = 6 t(1 - t)$.
  + *Failure of qualification (abnormal extremal):* Impose $K[y] = integral_0^1 y'(t)^2 dif t = 0$ with
    $y(0) = y(1) = 0$, and minimize $J[y] = integral_0^1 t y'(t) dif t$. The unique feasible path is
    $y eq.triple 0$. At $y = 0$, $delta K[0](eta) = 0$ for every fixed-endpoint direction $eta$, but, for example, at $eta(t)=t(1-t)$,
    $
      delta J[0](eta) = integral_0^1 t eta'(t) dif t = -integral_0^1 eta(t) dif t != 0.
    $
    Hence no $lambda in RR$ can solve $delta J[0] + lambda delta K[0] = 0$; only the abnormal multiplier
    $(lambda_0, lambda) = (0, 1)$ works.
]

For a *holonomic* constraint $Phi(t, y(t)) = 0$ with full-rank $D_y Phi$, allowed infinitesimal variations
along $y$ must remain tangent to the constraint manifold: $D_y Phi(t, y(t)) eta(t) = 0$ for all $t$.
  Locally, for a smooth constrained stationary path and fixed endpoints, the Euler--Lagrange equation takes
  the multiplier-function form
$ frac(dif,dif t) L_v - L_y = (D_y Phi)^T lambda(t). $
  The left side annihilates tangent fields and hence lies in the range of $(D_y Phi)^T$ at each point.
  The multiplier represents the constraint reaction force. This argument applies to configuration
  constraints $Phi(t,y)=0$, not without modification to nonholonomic velocity constraints.

#example("Motion constrained to the unit circle")[
  Consider a unit-mass particle $(x(t), y(t)) in RR^2$ minimizing the free kinetic action
  $J = integral_0^T (dot(x)^2 + dot(y)^2) / 2 dif t$ subject to $Phi(x, y) = x^2 + y^2 - 1 = 0$. Since
  $D Phi = (2 x, 2 y)$ has rank $1$ everywhere on the circle, the multiplier equation gives
  $
    (dot.double(x), dot.double(y)) = 2 lambda(t) (x, y).
  $
  Differentiating $x^2 + y^2 = 1$ twice shows $x dot.double(x) + y dot.double(y) + dot(x)^2 + dot(y)^2 = 0$,
  so $2 lambda(t) = -(dot(x)^2 + dot(y)^2)$: the multiplier supplies exactly the inward centripetal force
  normal to the circle.
]

== Example: Euclidean Dirichlet energy and geodesics <de-var-example>

To see the full interplay between necessary Euler--Lagrange stationarity and *sufficient* global
minimality via convexity, we examine the Euclidean Dirichlet energy.

#example("The straight path minimizes energy")[
  Let $T > 0$, let $q_0, q_1 in RR^n$, and consider paths $gamma in H^1(0, T; RR^n)$ with fixed endpoint
  traces $gamma(0) = q_0$, $gamma(T) = q_1$ (justified by @de-var-lem-h1-cont). Minimize the
  *Dirichlet energy*
  $
    E[gamma] = frac(1, 2) integral_0^T norm(gamma'(t))^2 dif t.
  $
  The Lagrangian is $L(q, v) = norm(v)^2 / 2$. Its Euler--Lagrange equation is $gamma'' = 0$, whose unique
  endpoint-matching solution is the constant-speed segment
  $
    gamma_*(t) = q_0 + frac(t, T) (q_1 - q_0).
  $
  Stationarity alone does not establish minimality, so we compare $E[gamma]$ directly against $E[gamma_*]$
  across the whole $H^1$ admissible class. Write any competitor as $gamma = gamma_* + eta$, where
  $eta in H^1(0, T; RR^n)$ has zero endpoint traces $eta(0) = eta(T) = 0$. Because $gamma_*' = (q_1 - q_0) / T$
  is constant,
  $
    E[gamma] = E[gamma_*] + integral_0^T gamma_*' dot eta'(t) dif t + frac(1, 2) integral_0^T norm(eta'(t))^2 dif t = E[gamma_*] + frac(1, 2) integral_0^T norm(eta'(t))^2 dif t.
  $
  Here the cross term equals $gamma_*' dot (eta(T) - eta(0)) = 0$. Thus
  $E[gamma] >= E[gamma_*] = norm(q_1 - q_0)^2 / (2 T)$, with equality if and only if $eta' = 0$ almost
  everywhere; by @de-var-lem-h1-cont, zero endpoint traces then force $eta eq.triple 0$. This is a
  direct global convex comparison, not a sufficiency claim inferred from the Euler--Lagrange equation.
]

Geometrically, the energy measures squared speed over a fixed time interval. For any path in $H^1$, its
arc length is $ell(gamma) = integral_0^T norm(gamma'(t)) dif t$, which obeys $ell(gamma)^2 <= 2 T E[gamma]$
by Cauchy--Schwarz, while Euclidean length is at least $norm(q_1 - q_0)$. Constant-speed segments attain
both bounds; arbitrary smooth reparameterizations preserve $ell$ without minimizing $E$. On a curved
Riemannian manifold (such as the sphere $S^2$), stationary paths of $E$ are affinely parameterized
*geodesics*, yet a geodesic need not minimize globally past a conjugate point (for example, travelling more
than halfway around a great circle on $S^2$ is stationary but longer than the opposite arc). See
Gelfand--Fomin [8].

== Lagrangian mechanics and conserved energy <de-var-mechanics>

Classical mechanics derives Newton's equations from the *action functional* of a Lagrangian $L(t, q, dot(q))$,
where time-translation invariance yields energy conservation.

#definition("Mechanical action, conjugate momentum, and mechanical energy")[
  For a configuration $q : [t_0, t_1] -> RR^n$ and $C^2$ Lagrangian $L(t, q, v)$, the *action* is
  $S[q] = integral_(t_0)^(t_1) L(t, q(t), q'(t)) dif t$. The *conjugate momentum* is
  $p = gradient_v L(t, q, v)$, and the *mechanical energy* (generalized energy function) is
  $
    H_("mech")(t, q, q') = q' dot gradient_v L(t, q, q') - L(t, q, q').
  $
  When $L$ has no explicit dependence on $t$, $L$ is *autonomous* and $H_"mech"$ depends only on $(q, q')$.
] <de-var-def-energy>

Along any classical Euler--Lagrange trajectory, the rate of change of $H_"mech"$ isolates explicit
time dependence in $L$.

#proposition("Energy balance and autonomous conservation")[
  Let $L(t, q, v)$ be $C^2$ on $[t_0, t_1] times RR^n times RR^n$, and let $q in C^2([t_0, t_1]; RR^n)$
  satisfy the Euler--Lagrange equation $frac(dif, dif t)(gradient_v L) = gradient_q L$. Then along $q(t)$,
  $
    frac(dif, dif t) H_("mech")(t, q(t), q'(t)) = -frac(partial L, partial t)(t, q(t), q'(t)).
  $
  In particular, whenever $L$ is autonomous ($partial_t L eq.triple 0$), $H_("mech")(q(t), q'(t))$ is constant
  along solutions.
] <de-var-prop-energy>

#proof[
  Differentiating $H_("mech")(t, q(t), q'(t)) = q'(t) dot gradient_v L - L$ via the product and chain rules
  (#part-ref(<ra-u03-sec-multivariable>, [Part VI, Chapter 3])) gives
  $
    frac(dif, dif t) H_"mech"
    &= q'' dot gradient_v L + q' dot frac(dif, dif t) (gradient_v L) - (frac(partial L, partial t) + gradient_q L dot q' + gradient_v L dot q'') \
    &= q' dot (frac(dif, dif t) gradient_v L - gradient_q L) - frac(partial L, partial t) = -frac(partial L, partial t).
  $
  When $partial_t L eq.triple 0$, the derivative vanishes identically so $H_"mech"$ is constant.
]

#example("Autonomous mechanical oscillator versus time-dependent forcing")[
  For $L(q, q') = m norm(q')^2 / 2 - V(q)$ with $m > 0$ and $V in C^2(RR^n)$, the Euler--Lagrange
  equations become Newton's second law $m q'' = -gradient V(q)$, and $H_"mech" = m norm(q')^2 / 2 + V(q)$
  (kinetic plus potential energy) is conserved. Note that substituting $p = m q'$ converts this into the
  Hamiltonian system of Chapter 2 (@de-dynamics-def-hamiltonian) with $H(q, p) = norm(p)^2 / (2 m) + V(q)$.
  By contrast, adding explicit time-dependent forcing $L_1(t, q, q') = L(q, q') + f(t) dot q$ yields
  $frac(dif, dif t) H_"mech" = -f'(t) dot q$, breaking conservation. This autonomous invariance is the
  elementary energy case of Noether's theorem; see Gelfand--Fomin [8].
]

== An elementary Pontryagin maximum principle <de-var-pmp>

In optimal control, we no longer choose the entire curve $x(t)$ freely; instead, $x(t)$ must follow an ODE
driven by a control input $u(t)$ restricted to a control set $U$ (such as bounded motor thrust $[-1, 1]$).

#definition("Fixed-horizon optimal control problem and control Hamiltonian")[
  Fix a horizon $T > 0$, a nonempty control set $U subset RR^m$, and an initial state $x_0 in RR^n$. An
  *admissible control* is a measurable map $u : [0, T] -> U$ for which the state equation
  $
    x'(t) = f(t, x(t), u(t)), quad x(0) = x_0
  $
  has a unique absolutely continuous solution $x : [0, T] -> RR^n$ satisfying any prescribed terminal
  condition (either *free* terminal state or *fixed* $x(T) = x_1$) with finite objective
  $
    J[u] = phi(x(T)) + integral_0^T ell(t, x(t), u(t)) dif t.
  $
  Under the *minimization convention*, the *(control) Hamiltonian* with abnormal scalar $lambda_0 >= 0$ and
  costate $p in RR^n$ is
  $
    H(t, x, u, p, lambda_0) = p dot f(t, x, u) + lambda_0 ell(t, x, u).
  $
] <de-var-def-control>

  Assume an optimal pair $(x_*,u_*)$ exists. A sufficient setting for the fixed-horizon PMP is a compact
  $U$ with $f,ell,D_x f,D_x ell$ measurable in $t$, continuous in $(x,u)$ for almost every $t$, and
  bounded by an integrable function of $t$ uniformly for $u in U$ and $x$ in a fixed neighborhood of
  $x_*(t)$. The terminal cost is $C^1$ near a free endpoint. Bounds only along $(x_*,u_*)$ do not
  control the nearby trajectories used in the principle.

#theorem("Pontryagin principle, minimization convention")[
  Under the standing hypotheses above, there exist a scalar $lambda_0 >= 0$ and an absolutely continuous
  costate $p : [0, T] -> RR^n$, not both zero (that is, it is not the case that $lambda_0 = 0$ and
  $p eq.triple 0$), such that, for almost every $t in [0, T]$,
  $
    p'(t) = -gradient_x H(t, x_*(t), u_*(t), p(t), lambda_0),
  $
  and an optimal control $u_*$ satisfies the pointwise minimization condition
  $
    u_*(t) in arg min_(u in U) H(t, x_*(t), u, p(t), lambda_0).
  $
  For a free terminal state with differentiable terminal cost $phi$, the transversality condition in this
  convention is $p(T) = lambda_0 gradient phi(x_*(T))$. For a prescribed terminal state $x(T) = x_1$, the
  endpoint costate $p(T)$ is unrestricted. If $lambda_0 > 0$, the conditions may be normalized to
  $lambda_0 = 1$ (*normal extremal*); $lambda_0 = 0$ gives an *abnormal extremal*.
] <de-var-thm-pmp>

#reference-note[
  The Pontryagin maximum principle (@de-var-thm-pmp) states necessary conditions for optimality and is
  cited without proof; see Pontryagin et al. [18] and Liberzon [9] for proofs of these necessary
  conditions. Under the alternative maximization convention $p dot f - lambda_0 ell$ (obtained by
  negating $p$), both the pointwise optimization sense and the sign of $p(T)$ reverse.
]

#example("Minimum energy to reach a fixed endpoint")[
  Minimize $J[u] = frac(1, 2) integral_0^T u(t)^2 dif t$ subject to $x' = u$, $x(0) = x_0$, and
  $x(T) = x_1$, with measurable $u in L^2([0, T])$ and $U = RR$. Keep the two logical steps distinct:
  + *Finding the candidate control:* In this unbounded-control example the same necessary conditions follow from the first variation on $L^2$ with the linear endpoint constraint. Form $H(x, u, p, lambda_0) = p u + lambda_0 u^2 / 2$. In the
    abnormal case $lambda_0 = 0$, minimizing $p u$ over $u in RR$ is impossible unless $p eq.triple 0$,
    violating nontriviality; hence $lambda_0 = 1$. Minimizing $p u + u^2 / 2$ over $u in RR$ gives
    $u_* = -p$, and the costate equation $p' = -partial_x H = 0$ makes $u_*$ constant. The endpoint
    condition $x(T) = x_1$ selects the candidate
    $
      u_*(t) = frac(x_1 - x_0, T), quad x_*(t) = x_0 + frac(t, T) (x_1 - x_0),
    $
    with $p eq.triple -(x_1 - x_0) / T$ and $lambda_0 = 1$.
  + *Verifying the minimum:* Because @de-var-thm-pmp gives only necessary conditions, we separately
    verify global optimality and uniqueness. Every admissible control satisfies
    $integral_0^T u(t) dif t = x_1 - x_0$, so Cauchy--Schwarz gives
    $J[u] >= (x_1 - x_0)^2 / (2 T) = J[u_*]$, with equality if and only if $u$ is constant almost
    everywhere (that is, $u = u_*$ a.e.). This direct convex comparison supplies what the PMP alone does not.
]

#example("Bounded control (bang-bang) and an abnormal reachable endpoint")[
  + *Bang-bang steering with terminal target:* Let $x' = u$ with bounded control $u(t) in U = [-1, 1]$,
    $x(0) = 0$, free terminal state $x(T)$, and terminal cost $phi(x(T)) = (x(T) - 2 T)^2 / 2$ (with
    $ell = 0$). In the normal case $lambda_0 = 1$, $H = p u$, $p' = 0$, and $p(T) = x_*(T) - 2 T$. Since
    $abs(x(T)) = abs(integral_0^T u(t) dif t) <= T$, we have $x_*(T) - 2 T < 0$, so $p eq.triple p(T) < 0$.
    Minimizing $p u$ over $[-1, 1]$ forces the bang-bang control $u_*(t) eq.triple +1$ and $x_*(T) = T$.
  + *Abnormal extremal at the boundary of reachability:* Now fix the terminal target $x(T) = T$ with
    $u(t) in [-1, 1]$, $x(0) = 0$, and arbitrary running cost $ell(t, x, u)$. Only $u_*(t) eq.triple 1$
    almost everywhere can reach $x(T) = T$. Choosing $lambda_0 = 0$ and $p(t) eq.triple -1$ gives
  $H = -u$, which is minimized on $[-1, 1]$ exclusively at $u = 1$ regardless of $ell$. The endpoint $T$
  lies at the boundary of the reachable interval; the abnormal multiplier satisfies the necessary conditions without using the cost.
]

A finite-dimensional analogue of the convex minimum-energy comparison above is the quadratic cost
$(x - a)^2$: it is nonnegative, and its unique zero is at $x = a$. The declarations below check this
analogue in Lean.

#lean-source("/lean/DifferentialEquations/OrdinaryDifferentialEquations.lean", "de-lean-variation")
#lean-snippet("/lean/DifferentialEquations/OrdinaryDifferentialEquations.lean", "de-lean-variation")

They verify nonnegativity and the unique zero of the scalar quadratic $(x - a)^2$, not the infinite-dimensional
Euler--Lagrange theorem or any correspondence with a variational admissible class.

== Stationarity, geometry, and limitations <de-var-limitations>

All three first-order conditions above---the Euler--Lagrange equation (interior variations), natural boundary
conditions (tangent directions at a free endpoint), and Lagrange multipliers (annihilation of variations
tangent to a constraint set)---express the single statement that $delta J[y]$ vanishes on the tangent space
of admissible variations. Just as $f'(x) = 0$ in one-variable calculus cannot distinguish a minimum from a
maximum or inflection point, checking whether a stationary curve is a minimum requires second-order or
global convex information.

#definition("Second variation")[
  Let $L$ be $C^2$ and let $y, eta in C^1([a, b]; RR)$ with $y + epsilon eta$ admissible for small
  $epsilon$. Differentiating $epsilon |-> J[y + epsilon eta]$ twice at $epsilon = 0$ defines the *second
  variation*
  $
    delta^2 J[y](eta, eta) = integral_a^b (L_(y y)(t, y, y') eta^2 + 2 L_(y v)(t, y, y') eta eta' + L_(v v)(t, y, y') (eta')^2) dif t,
  $
  and analogously with Hessian matrices $D^2 L$ for vector-valued curves $y : [a, b] -> RR^n$.
] <de-var-def-second-var>

At a classical local minimum, this quadratic form cannot take negative values along admissible directions.

#proposition([Second-order necessary condition for a $C^1$ local minimum])[
  Let $L$ be $C^2$ on $[a, b] times RR times RR$. If $y in C^1([a, b]; RR)$ is a $C^1$-local minimizer of
  $J$ within the admissible class, meaning
  $
    exists r > 0, forall z "admissible", quad (norm(z - y)_(C^1) < r ==> J[y] <= J[z]),
  $
  then $delta J[y](eta) = 0$ and $delta^2 J[y](eta, eta) >= 0$ for every admissible variation $eta$:
  $
    forall eta "admissible", quad (delta J[y](eta) = 0 and delta^2 J[y](eta, eta) >= 0).
  $
] <de-var-prop-second-var>

#proof[
  Fix an admissible variation $eta$. For $epsilon$ near $0$, $g(epsilon) = J[y + epsilon eta]$ is $C^2$ by
  differentiation under the integral sign (just as in @de-var-prop-first-var) and attains a
  local minimum at $epsilon = 0$ since $norm((y + epsilon eta) - y)_(C^1) = abs(epsilon) norm(eta)_(C^1)$ is
  small. Hence $g'(0) = delta J[y](eta) = 0$ and $g''(0) = delta^2 J[y](eta, eta) >= 0$.
]

#example("A stationary path that is not a minimum")[
  On paths $y in C^1([0, 1])$ with $y(0) = y(1) = 0$, set
  $
    J[y] = integral_0^1 (frac(1, 2) (y')^2 - 2 pi^2 y^2) dif t.
  $
  The zero path $y eq.triple 0$ satisfies the Euler--Lagrange equation $y'' + 4 pi^2 y = 0$ and is
  stationary. Testing with $eta_1(t) = sin(pi t)$ gives
  $
    J[epsilon eta_1] - J[0] = frac(epsilon^2, 2) delta^2 J[0](eta_1, eta_1) = epsilon^2 (frac(pi^2, 4) - pi^2) = -frac(3 pi^2, 4) epsilon^2 < 0
  $
  for every nonzero $epsilon$. Hence the stationary path is not a local minimum. In the higher-frequency
  direction $eta_3(t) = sin(3 pi t)$, $J[epsilon eta_3] = epsilon^2 (9 pi^2 / 4 - pi^2) > 0$, so $y eq.triple 0$
  is a saddle.
]

Even strict positivity $delta^2 J[y](eta, eta) > 0$ for all nonzero variations does not by itself prove
local minimality in infinite dimensions: if $delta^2 J[y]$ fails to be coercive in the chosen norm, or if
higher-order terms dominate along high-frequency perturbations, a second-order stationary point need not
minimize. Global convexity (as in the Dirichlet-energy example) gives global sufficiency; for local
second-order sufficiency and conjugate points (Jacobi theory), see Gelfand--Fomin [8].

When does a minimizer *exist* in the first place, before we apply Euler--Lagrange to find it? The *direct
method of the calculus of variations* guarantees attainment abstractly on a reflexive Banach space.

#theorem("Direct-method existence theorem")[
  Let $X$ be a reflexive Banach space and let $A subset X$ be nonempty and weakly closed. Suppose
  $J : A -> RR union {+infinity}$ satisfies:
  + *properness:* $exists x_0 in A, J(x_0) < +infinity$;
  + *coercivity on $A$:* $forall M in RR, exists R > 0, forall x in A, (norm(x)_X >= R ==> J(x) >= M)$;
  + *weak lower semicontinuity:* $forall (x_n) subset A, forall x in A, (x_n harpoon.rt x ==> J(x) <= liminf_(n -> infinity) J(x_n))$.
  Then $J$ attains its infimum on $A$:
  $
    exists x_* in A, forall x in A, quad J(x_*) <= J(x).
  $
] <de-var-thm-direct-method>

#proof-sketch[
  Properness supplies a point of finite objective value, so $m = inf_(z in A) J(z) < +infinity$. Choose a
  minimizing sequence $(x_n)$ in $A$ with $J(x_n) -> m$. Coercivity forces $(x_n)$ to be bounded in $X$;
  reflexivity yields a weakly convergent subsequence $x_(n_k) harpoon.rt x$ in $X$ (the
  Eberlein--#("\u{0160}")mulian / Banach--Alaoglu compactness step). Weak closedness keeps $x in A$, while weak lower
  semicontinuity gives $J(x) <= liminf_(k -> infinity) J(x_(n_k)) = m$. Thus $m > -infinity$ and $x$
  attains the infimum. Each hypothesis has a separate role: coercivity prevents minimizing sequences from
  escaping to infinity, reflexivity supplies a weak limit, weak closedness preserves admissibility, and
  lower semicontinuity passes the objective to the limit.
]

#reference-note[
  The weak sequential compactness step in reflexive Banach spaces used in @de-var-thm-direct-method is
  cited without proof; see Gelfand--Fomin [8] and Evans [6] (and compare the finite-dimensional coercive
  attainment argument in Part XIV, #part-ref(<oc-u2-exer-attainment>, [Chapter 2])). In Chapter 4,
  Poincar#("\u{00E9}")'s inequality (@de-pde-thm-poincare) supplies coercivity for Dirichlet energies on bounded domains
  in $H_0^1(Omega)$.
]

Returning to our opening problem, the calculus of variations resolves infinite-dimensional curve
optimization on two complementary levels: first-order variations (interior Euler--Lagrange, natural
boundary conditions, Lagrange multipliers, and Pontryagin's costate) characterize candidate extremals as
ODE boundary-value problems, while convexity, second variations, and the direct method in $H^1$ govern
when minimizers actually exist and attain their infimum.

#key-idea[
  Passing from finite-dimensional calculus to curve functionals requires matching the norm and admissible
  class (such as $H^1(a, b)$) to the energy, converting directional stationarity $delta J[y](eta) = 0$ via
  integration by parts into Euler--Lagrange ODEs and boundary/multiplier conditions, and certifying actual
  minimality through direct convex comparison or coercive direct-method attainment.
]

== Exercises <de-var-exercises>

#exercise("Derive an equation of motion")[For fixed endpoints, derive the Euler--Lagrange equation for the functional

$
  J[y]=integral_a^b ( (y')^2/2 + V(y))d t
$

State the smoothness you use. What changes if the integrand is $(y')^2/2 - V(y)$?] <de-var-ex-01>

#exercise("Endpoint costs")[Let the functional be

$
  J[y]=integral_a^b (y')^2/2 d t + alpha y(a)^2/2 + beta(y(b)-c)^2/2
$

with both endpoint values free. Derive the differential equation and the two natural boundary conditions. Interpret the limits $alpha=0$ and $beta=0$.] <de-var-ex-02>

#exercise("One isoperimetric constraint")[Find the stationary path for the problem of minimizing $integral_0^1 (y')^2/2 d t$ subject to $y(0)=y(1)=0$ and the integral constraint

$
  integral_0^1 y(t)d t=M.
$

Use a constant Lagrange multiplier, solve for the path, and check the regularity qualification for the constraint.] <de-var-ex-03>

#exercise("A holonomic constraint")[For paths $(x(t),y(t))$ constrained by $x(t)^2+y(t)^2=1$, the energy is

$
  integral_0^T (x'^2+y'^2)/2 d t.
$

Write the multiplier-form Euler--Lagrange equations. Explain the geometric direction of the multiplier force.] <de-var-ex-04>

#exercise("Energy conservation")[Starting from the autonomous Lagrangian $L(q,q')=m|q'|^2/2 - V(q)$, derive both the Euler--Lagrange equation and the conserved energy. Then calculate $(d H_"mech")/(d t)$ if a term $W(t,q)$ is added to $L$.] <de-var-ex-05>

#exercise("Bounded minimum-energy control")[Solve the minimum-energy problem $x'=u$, $x(0)=x_0$, $x(T)=x_1$ under the additional bound $|u(t)|<=U$, assuming the endpoint is reachable. State when it is reachable and compare the PMP condition with a direct global argument.] <de-var-ex-06>

#exercise("Test stationarity against variations")[For the functional

$
  J[y]=integral_0^1 ((y')^2/2 - c y^2/2)d t
$

with zero endpoints, solve the Euler--Lagrange boundary-value problem and compute the second variation in the directions $sin(k pi t)$. Classify the stationary paths and their minimizing/saddle behavior. Explain why second variation alone is only a necessary test for a general nonquadratic functional.] <de-var-ex-07>

#reference-note[
  Classical variational calculus, Euler--Lagrange equations, constraints, and mechanics follow
  Gelfand--Fomin [8]. Optimal control and the Pontryagin maximum principle follow Pontryagin et al. [18] and
  Liberzon [9]. Full publication details appear in the course references.
]

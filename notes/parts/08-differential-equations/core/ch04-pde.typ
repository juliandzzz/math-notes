#import "/notes/common/template.typ": (
  corollary, definition, example, exercise, key-idea, lean-source, lemma,
  prerequisites, proof, proof-sketch, proposition, recall, reference-note,
  remark, theorem, pdf-math-align, pdf-math-break,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/common/tables.typ": guide-table
#import "@preview/lilaq:0.6.0" as lq

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.05fr, 2.05fr, 1.2fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

#let de-burgers-time = range(41).map(i => i / 40)
#let de-burgers-xi = (-2.0, -1.5, -1.0, -0.5, 0.5, 1.0, 1.5, 2.0)
#let de-burgers-curve-color = rgb("#6d9fb8")
#let de-burgers-center-color = rgb("#245b79")
#let de-burgers-singular-color = rgb("#c04b43")

= Partial Differential Equations <de-pde-title>

In Chapters 1--3, every unknown curve depended on a single variable $t$, so Picard--Lindel#("\u{00F6}")f settled
local existence and uniqueness uniformly across locally Lipschitz equations. Once an unknown function
$u(x, t)$ depends on several independent variables---such as space $x$ and time $t$---partial derivatives in
different directions compete, and no single existence theorem governs all PDEs. Three sharp obstructions
show why classical ODE intuition breaks down: smooth initial data in nonlinear transport ($u_t + u u_x = 0$)
can steepen into an infinite slope in finite time; reversing time in heat conduction ($u_t = kappa u_(x x)$)
amplifies high-frequency perturbations exponentially, while giving Cauchy initial data to Laplace's
equation ($u_(x x) + u_(y y) = 0$) explodes arbitrarily small ripples; and variational energies such as
$integral_Omega norm(gradient u)^2 dif x$ control only $L^2$ averages of first derivatives, never
pointwise $C^2$ derivatives.

Why do transport, heat, wave, and elliptic equations require completely different initial/boundary data
and function-space norms, and how do characteristics, Fourier eigenbases, energy identities, and Sobolev
spaces replace classical pointwise differentiation when smooth solutions fail?

#prerequisites[
  - *Formal Part VIII Core:* Local ODE existence, smooth dependence, and flows from Chapters 1--2
    (@de-ode-picard-lindelof, @de-ode-thm-smooth-dependence, @de-ode-cor-smooth-flow,
    @de-dynamics-prop-flow); first variations and Euclidean Dirichlet energy from Chapter 3
    (@de-var-first-variation, @de-var-example).
  - *Formal earlier Core:* Multivariable differentiation, chain rule, and Inverse Function Theorem
    (#part-ref(<ra-u03-sec-multivariable>, [Part VI, Chapter 3]),
    #part-ref(<ra-u03-thm-ift>, [Inverse Function Theorem]));
    $L^p$ completeness and Riesz--Fischer (#part-ref(<ra-u07-thm-riesz-fischer>, [Part VI, Chapter 9]));
    Hilbert spaces, Riesz representation, and compact self-adjoint spectral theorem
    (#part-ref(<co4-unit-functional>, [Part VI, Chapter 8]),
    #part-ref(<co4-u4-thm-riesz>, [Riesz representation]),
    #part-ref(<co4-u4-thm-spectral>, [spectral theorem]));
    Fourier series and Parseval (#part-ref(<cha-c04>, [Part VII, Chapter 4])), distributions and
    Fourier transform (#part-ref(<cha-c05>, [Part VII, Chapter 5]),
    #part-ref(<cha-c06>, [Part VII, Chapter 6])), and the harmonic maximum principle
    (#part-ref(<cha-c03-thm-harmonic-mean-value>, [Part VII, Chapter 3])).
  - *Informal intuition (for motivation only):* Fluid advection, heat diffusion, vibrating strings, and
    multivariable integration by parts on smooth bounded domains motivate models and examples.
]

#reading-guide((
  (
    [First-order PDEs, characteristics, and shock breakdown],
    [Evans [6, #("\u{00A7}")#("\u{00A7}")2.1--2.2, Ch. 9]; Strauss [7, Ch. 1]],
    [@de-pde-characteristics],
  ),
  (
    [Hadamard well-posedness and ill-posed data],
    [Evans [6]; Strauss [7, Chs. 1--4]],
    [@de-pde-data],
  ),
  (
    [Heat, wave, and Laplace models],
    [Evans [6, #("\u{00A7}")#("\u{00A7}")2.2, 7.1]; Strauss [7, Chs. 2--4]; Fourier [12]],
    [@de-pde-models],
  ),
  (
    [Distributions, Sobolev spaces, Poincar#("\u{00E9}"), Lax--Milgram, and weak PDEs],
    [Evans [6, #("\u{00A7}")#("\u{00A7}")5.3--5.8, 6.2--6.4, 7.1]; Sobolev [13]],
    [@de-pde-weak],
  ),
))

== First-order equations and characteristics <de-pde-characteristics>

We begin with the strongest notion of PDE solution, where every derivative appearing in the equation
exists pointwise as a continuous function.

#definition("Classical solution")[
  A *classical solution* of a PDE on an open domain $U$ has enough continuous derivatives in $U$
  for the equation to hold pointwise. Prescribed initial or boundary data hold pointwise in the
  appropriate traces; continuity of PDE derivatives up to those surfaces is an additional regularity
  condition. For example, a classical solution of $u_t + b dot gradient u = 0$ is typically $C^1$ in
  time and space, while the classical heat and Laplace regularities in the interior are $C^(2,1)$ and $C^2$.
] <de-pde-classical-definition>

The characteristic method reduces a first-order PDE to ordinary differential equations along curves in
space-time, bringing the local flow theory of Chapters 1--2 directly to bear.

#definition("Characteristic curves and noncharacteristic initial data")[
  + For the linear transport equation
    $
      u_t + b(x, t) dot gradient u = f(x, t), quad u(x, 0) = g(x)
    $
    on $RR^d times [0, T]$, the *characteristic curve* starting at $xi in RR^d$ is the ODE trajectory
    $X(s; xi)$ solving
    $
      frac(dif X, dif s)(s; xi) = b(X(s; xi), s), quad X(0; xi) = xi.
    $
  + For a general first-order equation $F(x, z, p) = 0$ with $p = gradient z$, the *characteristic ODE
    system* is $dot(x) = F_p$, $dot(z) = p dot F_p$, and $dot(p) = -F_x - F_z p$. An initial hypersurface
    ${sigma(x) = 0}$ is *noncharacteristic* at a point if $F_p dot gradient sigma != 0$ there, meaning the
    characteristic velocity $F_p$ crosses the surface transversely.
] <de-pde-def-characteristics>

When the velocity field $b$ and data $f, g$ are $C^1$ and the characteristic map $xi |-> X(t; xi)$
remains a diffeomorphism, integration along characteristics yields a unique classical solution.

#theorem("Method of characteristics for linear transport")[
  Let $b : RR^d times (-T_0, T_0) -> RR^d$, $f : RR^d times (-T_0, T_0) -> RR$, and $g : RR^d -> RR$ be
  $C^1$. Assume that characteristics from every space-time point $(x,t)$ exist throughout $(-T_0,T_0)$,
  so they can be followed both from and back to time $0$. This holds, for example, if $b$ grows at most
  linearly in $x$, with growth bounds uniform on compact time intervals.
  Then for every $(x, t) in RR^d times (-T_0, T_0)$ there is a unique $xi = xi(x, t) in RR^d$ with
  $X(t; xi) = x$, and the Cauchy problem $u_t + b dot gradient u = f$, $u(x, 0) = g(x)$ has a unique
  $C^1$ classical solution on $RR^d times (-T_0, T_0)$, given explicitly by
  $
    u(x, t) = g(xi(x, t)) + integral_0^t f(X(s; xi(x, t)), s) dif s.
  $
] <de-pde-thm-transport>

*Proof strategy.* Differentiate $u(X(s; xi), s)$ with respect to $s$ using the multivariable chain rule
to show that any $C^1$ solution satisfies $frac(dif, dif s) u(X(s; xi), s) = f(X(s; xi), s)$ along
characteristics (forcing uniqueness), and apply the flow inverse and Chapter 1 smooth dependence to
verify that the resulting formula defines a $C^1$ solution.

#proof[
  Let $u in C^1(RR^d times (-T_0, T_0))$ be any classical solution. Fix $xi in RR^d$ and differentiate
  $s |-> u(X(s; xi), s)$ via the multivariable chain rule (#part-ref(<ra-u03-sec-multivariable>, [Part VI,
  Chapter 3])):
  $
    frac(dif, dif s) u(X(s; xi), s)
    &= u_(t)(X(s; xi), s) + gradient u(X(s; xi), s) dot b(X(s; xi), s) \
    &= f(X(s; xi), s).
  $
  Integrating from $0$ to $t$ and using $u(X(0; xi), 0) = u(xi, 0) = g(xi)$ gives
  $
    u(X(t; xi), t) = g(xi) + integral_0^t f(X(s; xi), s) dif s.
  $
  By @de-ode-thm-smooth-dependence and backward uniqueness for the nonautonomous ODE, for each
  fixed $t in (-T_0, T_0)$ the map $Phi_(t)(xi) = X(t; xi)$ is a $C^1$ bijection of $RR^d$ onto itself whose
  inverse $xi(x, t)$ solves the ODE backward from $t$ to $0$, hence $(x, t) |-> xi(x, t)$ is $C^1$ by smooth
  dependence (@de-ode-thm-smooth-dependence). Setting $x = X(t; xi)$ therefore proves uniqueness
  and shows that the candidate formula defines a $C^1$ function $u(x, t)$ with $u(x, 0) = g(x)$. Finally,
  differentiating $s |-> u(X(s; xi), s) = g(xi) + integral_0^s f(X(tau; xi), tau) dif tau$ at $s = t$ gives
  $u_(t)(x, t) + b(x, t) dot gradient u(x, t) = f(x, t)$.
]

The characteristic construction for general first-order equations $F(x, z, p) = 0$ and the
noncharacteristic Cauchy condition are treated in Evans [6, #("\u{00A7}")#("\u{00A7}")2.1--2.2] and Strauss [7, Ch. 1].

#example("Constant-speed transport")[
  Consider $u_t + c u_x = 0$ on the line, with initial data $u(x, 0) = e^(-x^2)$ and constant speed $c$.
  Characteristics are straight lines $x = xi + c t$, so $xi(x, t) = x - c t$ and the solution is
  $
    u(x, t) = e^(-(x - c t)^2).
  $
  The value is carried unchanged along each line. Since the initial profile is smooth, this formula is a
  smooth classical solution for every finite $t$. For merely continuous initial data $g in C(RR)$ it still
  gives a continuous function $g(x - c t)$, yet differentiability cannot be inferred when $g$ has corners.
] <de-pde-transport-example>

Along the characteristic $x = xi + c t$, the combination $x - c t$ is invariant. The Lean declaration
below verifies this algebraic invariance.

#lean-source("/lean/DifferentialEquations/OrdinaryDifferentialEquations.lean", "de-lean-transport")
#lean-snippet("/lean/DifferentialEquations/OrdinaryDifferentialEquations.lean", "de-lean-transport")

This verifies only the algebraic invariance of $x - c t$ along $x = xi + c t$; showing that
$u(x, t) = phi(x - c t)$ is a classical solution of $u_t + c u_x = 0$ still requires $phi in C^1(RR)$ and
the chain rule.

In linear transport, characteristics depend only on $(x, t)$ and never cross while $b$ is locally
Lipschitz. Once the wave speed depends on the unknown value $u$ itself, faster states overtake slower
ones and characteristics collide in finite time.

#example("Finite-time gradient blow-up in Burgers' equation")[
  Consider the inviscid Burgers equation with smooth bounded initial data
  $
    u_t + u u_x = 0, quad u(x, 0) = -tanh(x) = -frac(sinh(x), cosh(x)).
  $
  Along any $C^1$ solution, $frac(dif, dif t) u(X(t), t) = u_t + u u_x = 0$ along curves $X'(t) = u(X(t), t)$,
  so $u$ is constant on each characteristic line $x = xi - t tanh(xi)$ and
  $u(x, t) = -tanh(xi)$ as long as $xi |-> x(t; xi)$ stays invertible. Its Jacobian derivative in $xi$ is
  $
    frac(partial x, partial xi) = 1 - frac(t, cosh(xi)^2),
  $
  which is strictly positive on $0 <= t < 1$ and first vanishes at $t = 1$, $xi = 0$. For $0 <= t < 1$,
  the Inverse Function Theorem (#part-ref(<ra-u03-thm-ift>, [Part VI, Chapter 3])) gives
  $
    u_(x)(x, t) = frac(-1 / cosh(xi)^2, 1 - t / cosh(xi)^2).
  $
  As $t -> 1^-$ at $x = 0$ ($xi = 0$), the slope blows up to $-infinity$ even though $norm(u)_infinity <= 1$.
  Thus classical $C^1$ existence holds only on $[0, 1)$. Past $t = 1$, characteristics cross
  (@de-pde-burgers-characteristics), requiring weak solutions and an entropy selection rule to restore
  uniqueness; see Evans [6, Chs. 2, 9] and Strauss [7, Ch. 1].
] <de-pde-ex-burgers>

#figure(
  lq.diagram(
    width: 8.8cm,
    height: 4.8cm,
    title: [Burgers characteristics: $x(t; xi)=xi-t tanh(xi)$],
    xlim: (-2.05, 2.05),
    ylim: (0, 1.04),
    xlabel: [Position $x$],
    ylabel: [Time $t$],
    legend: (position: bottom + right),
    ..de-burgers-xi.map(xi => lq.plot(
      de-burgers-time.map(t => xi - t * calc.tanh(xi)),
      de-burgers-time,
      mark: none,
      stroke: (paint: de-burgers-curve-color, thickness: 0.8pt),
    )),
    lq.plot(
      de-burgers-time.map(_ => 0.0),
      de-burgers-time,
      mark: none,
      stroke: (paint: de-burgers-center-color, thickness: 1.15pt),
      label: [Characteristic $xi=0$],
    ),
    lq.scatter(
      (0,),
      (1,),
      size: (24,),
      color: de-burgers-singular-color,
      label: [First gradient singularity],
    ),
  ),
  caption: [Only $0<=t<=1$ is shown: no post-crossing characteristics are presented as a classical solution. Since $(partial x)/(partial xi)=1-t/cosh(xi)^2>=0$ on this interval, equality first occurs at $(x,t)=(0,1)$.],
  kind: "plot",
  supplement: [Plot],
  placement: none,
) <de-pde-burgers-characteristics>

== Data and well-posedness <de-pde-data>

Even when a formula solves a PDE mode by mode, small measurement errors in the data can destroy the
solution unless the operator, boundary/initial geometry, and norms match.

#definition("Well-posedness")[
  A PDE problem is *well-posed* in a specified solution space $(cal(Y), norm(dot.op)_cal(Y))$ (with
  specified data space $(cal(X), norm(dot.op)_cal(X))$) if:
  + *Existence:* a solution $u in cal(Y)$ exists for every admissible datum $d in cal(X)$;
  + *Uniqueness:* at most one solution exists in $cal(Y)$ for each $d in cal(X)$; and
  + *Continuous dependence:* the resulting data-to-solution map $d |-> u(d)$ is continuous in the stated
    norms.
  Equivalently:
  $
    &forall d in cal(X), exists! u(d) in cal(Y) "solving the problem", \
    &forall d_0 in cal(X), forall epsilon > 0, exists delta > 0, forall d in cal(X), \
    &quad (norm(d - d_0)_cal(X) < delta ==> norm(u(d) - u(d_0))_cal(Y) < epsilon).
  $
  Each clause is relative to the problem and chosen topology; a formal series or algebraic formula alone
  does not establish well-posedness.
] <de-pde-wellposed-definition>

Which boundary or initial data make a problem well-posed depends on how the operator propagates
information:
- *First-order transport:* data are prescribed on a noncharacteristic surface crossed once by each
  characteristic (on a spatial boundary, values are prescribed only on *inflow* arcs where characteristics
  enter the domain, not on outflow arcs).
- *Heat flow (parabolic):* forward in time, one prescribes an initial profile plus Dirichlet or Neumann
  spatial boundary data.
- *Waves (hyperbolic):* second-order in time, one prescribes both initial displacement and initial
  velocity plus spatial boundary data, well-posed both forward and backward in time.
- *Laplace/Poisson (elliptic):* with no time direction, boundary conditions are prescribed on the *entire*
  boundary $partial Omega$.

Mismatching the direction of time or the boundary geometry destroys continuous dependence immediately.

#example("Ill-posedness of the backward heat equation")[
  Consider the heat equation $u_t = kappa u_(x x)$ ($kappa > 0$) on $(0, pi) times [0, T]$ with
  $u(0, t) = u(pi, t) = 0$, prescribed *terminal* temperature $u(x, T) = g_(n)(x)$, and unknown initial
  temperature $u(x, 0)$. For the sequence of terminal data $g_(n)(x) = e^(-kappa n^2 T) sin(n x)$, separation
  gives the exact classical solution $u_(n)(x, t) = e^(kappa n^2 (T - t)) e^(-kappa n^2 T) sin(n x) = e^(-kappa n^2 t) sin(n x)$,
  whose initial profile is $u_(n)(x, 0) = sin(n x)$. As $n -> infinity$,
  $
    norm(g_n)_(L^2(0, pi)) = sqrt(frac(pi, 2)) e^(-kappa n^2 T) -> 0, quad "yet" quad norm(u_(n)(dot.c, 0))_(L^2(0, pi)) = sqrt(frac(pi, 2)).
  $
  Thus arbitrarily small $L^2$ terminal perturbations produce $O(1)$ initial changes: the backward
  terminal-to-initial map is discontinuous from $L^2$ to $L^2$, and generic $L^2$ terminal data do not even
  lie in the range of the forward heat operator.
]

#example("Hadamard's ill-posed Cauchy problem for Laplace's equation")[
  Prescribing *both* $u$ and $u_y$ on the single line $y = 0$ for Laplace's equation $u_(x x) + u_(y y) = 0$
  on $RR times (0, infinity)$ is also ill-posed. For each integer $n >= 1$,
  $
    u_(n)(x, y) = frac(1, n^2) sin(n x) sinh(n y)
  $
  is $C^infinity$ and harmonic everywhere, with $u_(n)(x, 0) = 0$ and
  $partial_y u_(n)(x, 0) = frac(1, n) sin(n x) -> 0$ uniformly on $RR$ (together with derivatives up to any
  fixed order by choosing a larger power $n^(-k)$). Yet at any positive height $y > 0$,
  $u_(n)(pi / (2 n), y) = n^(-2) sinh(n y) -> +infinity$ exponentially as $n -> infinity$. Elliptic
  equations require boundary values around a closed boundary, not one-sided Cauchy data.
]

== Heat, waves, and harmonic functions <de-pde-models>

On a rectangular or interval domain, separation of variables expresses linear PDEs as superpositions of
spatial eigenmodes, extending finite-dimensional linear diagonalization from Chapter 1 to function spaces.

#recall("Fourier bases and Parseval's identity")[
  From #part-ref(<cha-c04>, [Part VII, Chapter 4]), the Dirichlet sine modes $sin(n pi x / L)$ ($n >= 1$)
  form a complete orthogonal family in $L^2(0, L)$ with $norm(sin(n pi x / L))_(L^2)^2 = L / 2$, so every
  $f in L^2(0, L)$ expands in $L^2$ as $f = sum_(n=1)^infinity b_n sin(n pi x / L)$ with
  $b_n = (2 / L) integral_0^L f(x) sin(n pi x / L) dif x$ and Parseval's identity
  $norm(f)_(L^2(0, L))^2 = (L / 2) sum_(n=1)^infinity abs(b_n)^2$. Homogeneous Neumann boundary conditions
  correspondingly select the orthogonal cosine basis $cos(n pi x / L)$ ($n >= 0$).
]

=== Heat equation <de-pde-heat>
For $u_t = kappa u_(x x)$ with thermal diffusivity $kappa > 0$ on $(0, L)$ and homogeneous Dirichlet
boundary data $u(0, t) = u(L, t) = 0$, seeking separated modes $T_(n)(t) sin(lambda_n x)$ with
$lambda_n = n pi / L$ gives $T'_n = -kappa lambda_n^2 T_n$, leading to an explicit Fourier series with
dramatic forward smoothing.

#proposition("Fourier series solution and instantaneous smoothing for heat")[
  Let $f in L^2(0, L)$ have Dirichlet sine coefficients $b_n = (2 / L) integral_0^L f(x) sin(lambda_n x) dif x$
  with $lambda_n = n pi / L$. Then
  $
    u(x, t) = sum_(n=1)^infinity b_n e^(-kappa lambda_n^2 t) sin(lambda_n x)
  $
  belongs to $C([0, infinity); L^2(0, L))$ with $u(dot.c, 0) = f$, satisfies the $L^2$ contraction bound
  $norm(u(dot.c, t))_(L^2(0, L)) <= norm(f)_(L^2(0, L))$ for all $t >= 0$, and is $C^infinity$ on
  $[0, L] times (0, infinity)$, solving $u_t = kappa u_(x x)$ and $u(0, t) = u(L, t) = 0$ classically for
  every $t > 0$.
] <de-pde-prop-heat-fourier>

*Proof strategy.* Use Parseval's identity and $e^(-kappa lambda_n^2 t) <= 1$ for $L^2$ continuity at
$t = 0$ and contraction. For $t >= t_0 > 0$, show that every space-time derivative multiplies the $n$th
term by a power of $lambda_n$, which is crushed by $e^(-kappa lambda_n^2 t_0)$ so the Weierstrass $M$-test
justifies term-by-term differentiation of all orders.

#proof[
  By Parseval's identity, $(L / 2) sum_(n=1)^infinity b_n^2 = norm(f)_(L^2)^2 < infinity$. For each
  $t >= 0$, using $e^(-kappa lambda_n^2 t) <= 1$ gives
  $
    norm(u(dot.c, t))_(L^2)^2 = frac(L, 2) sum_(n=1)^infinity b_n^2 e^(-2 kappa lambda_n^2 t) <= norm(f)_(L^2)^2,
  $
  and
  $
    norm(u(dot.c, t) - f)_(L^2)^2 = frac(L, 2) sum_(n=1)^infinity b_n^2 (1 - e^(-kappa lambda_n^2 t))^2 -> 0
  $
  as $t -> 0^+$ by dominated convergence (or splitting into a finite partial sum plus a small tail).
  Fix any $t_0 > 0$ and integers $j, k >= 0$. Differentiating the $n$th summand $j$ times in $t$ and $k$
  times in $x$ multiplies its amplitude by at most $abs(b_n) kappa^j lambda_n^(2 j + k) e^(-kappa lambda_n^2 t_0)$
  uniformly on $[0, L] times [t_0, infinity)$. Since $abs(b_n) <= sqrt(2 / L) norm(f)_(L^2)$ and
  $lambda_n^(2 j + k) e^(-kappa lambda_n^2 t_0)$ decays faster than any negative power of $n$, the Weierstrass
  $M$-test proves uniform convergence of all partial-derivative series on $[0, L] times [t_0, infinity)$.
  Hence $u in C^(infinity)([0, L] times (0, infinity))$, and differentiating termwise verifies $u_t = kappa u_(x x)$
  and $u(0, t) = u(L, t) = 0$.
]

Smoothness up to $t = 0$ or at the corners $(0, 0)$ and $(L, 0)$ is not automatic for merely $L^2$ data:
classical $C^(2, 1)$ continuity up to $t = 0$ requires higher regularity of $f$ and corner compatibility
($f(0) = f(L) = 0$, and $f''(0) = f''(L) = 0$ for $C^(2, 1)$). See Evans [6, #("\u{00A7}")7.1] and Strauss [7, Ch. 3].

#example("A single heat mode")[
  Take $f(x) = sin(2 pi x / L)$. It is already a Dirichlet eigenfunction with eigenvalue $(2 pi / L)^2$, so
  $
    u(x, t) = e^(-4 kappa pi^2 t / L^2) sin(2 pi x / L).
  $
  Direct differentiation verifies the equation and both boundary conditions. This is a classical solution
  for all $t >= 0$; its amplitude decays exponentially.
] <de-pde-heat-example>

Does the Fourier series give the *only* classical solution? Two independent arguments prove uniqueness:
a pointwise maximum principle in the supremum norm and an $L^2$ energy identity that later extends to
weak solutions.

#theorem("Parabolic weak maximum principle and classical uniqueness")[
  Let $u in C([0, L] times [0, T]) inter C^(2, 1)((0, L) times (0, T])$ satisfy $u_t - kappa u_(x x) <= 0$
  on $(0, L) times (0, T]$ with $kappa > 0$. Let $Gamma_T = ([0, L] times {0}) union ({0, L} times [0, T])$
  be the parabolic (initial and lateral) boundary. Then
  $
    max_([0, L] times [0, T]) u = max_(Gamma_T) u,
  $
  and symmetrically if $u_t - kappa u_(x x) >= 0$ then $min_([0, L] times [0, T]) u = min_(Gamma_T) u$.
  Consequently, the classical Dirichlet initial-boundary value problem for $u_t - kappa u_(x x) = F$ has
  at most one solution in $C([0, L] times [0, T]) inter C^(2, 1)((0, L) times (0, T])$, and solutions
  depend continuously on the initial-boundary data in the supremum norm.
] <de-pde-thm-heat-max>

*Proof strategy.* Perturb $u$ by adding $epsilon x^2$ ($epsilon > 0$) so the perturbed operator becomes
strictly negative: $u^epsilon_t - kappa u^epsilon_(x x) <= -2 kappa epsilon < 0$. At any maximum point
$(x_0, t_0)$ outside $Gamma_T$, calculus forces $u^epsilon_t >= 0$ and $u^epsilon_(x x) <= 0$, giving an
immediate sign contradiction; letting $epsilon arrow.b 0$ restores the bound for $u$.

#proof[
  Fix $epsilon > 0$ and define $u^(epsilon)(x, t) = u(x, t) + epsilon x^2$ on the compact rectangle
  $Q_T = [0, L] times [0, T]$. By extreme-value attainment, $u^epsilon$ achieves its maximum on $Q_T$ at
  some point $(x_0, t_0)$. Suppose for contradiction that $(x_0, t_0) in.not Gamma_T$, so $x_0 in (0, L)$
  and $t_0 in (0, T]$. Because $x_0$ is an interior spatial maximum, $u^epsilon_(x x)(x_0, t_0) <= 0$. Because
  $t_0 in (0, T]$, either $t_0 < T$ (interior maximum in $t$, so $u^epsilon_t = 0$) or $t_0 = T$ (maximum
  from the left in $t$, so $u^epsilon_t >= 0$). In either case $u^epsilon_(t)(x_0, t_0) >= 0$, which yields
  $
    (u^epsilon_t - kappa u^epsilon_(x x))(x_0, t_0) >= 0.
  $
  Yet $u^epsilon_t - kappa u^epsilon_(x x) = u_t - kappa u_(x x) - 2 kappa epsilon <= -2 kappa epsilon < 0$,
  a contradiction. Therefore $(x_0, t_0) in Gamma_T$, so for every $(x, t) in Q_T$,
  $u(x, t) <= u^(epsilon)(x, t) <= max_(Gamma_T) u^epsilon <= max_(Gamma_T) u + epsilon L^2$. Letting
  $epsilon arrow.b 0$ proves $max_(Q_T) u = max_(Gamma_T) u$. Applying this to $-u$ gives the minimum
  principle, and applying both to the difference $w = u_1 - u_2$ of two solutions yields
  $norm(u_1 - u_2)_(C(Q_T)) <= norm(u_1 - u_2)_(C(Gamma_T))$.
]

#proposition([Classical $L^2$ energy decay for heat])[
  Let $u in C^1([0, T]; C^2([0, L]))$ solve $u_t = kappa u_(x x)$ with $u(0, t) = u(L, t) = 0$. Then
  $
    frac(1, 2) frac(dif, dif t) integral_0^L u(x, t)^2 dif x + kappa integral_0^L u_(x)(x, t)^2 dif x = 0,
  $
  and integrating over $[0, t]$ yields
  $
    norm(u(dot.c, t))_(L^2)^2 + 2 kappa integral_0^t norm(u_(x)(dot.c, s))_(L^2)^2 dif s = norm(u(dot.c, 0))_(L^2)^2.
  $
] <de-pde-prop-heat-energy>

#proof[
  Multiplying $u_t = kappa u_(x x)$ by $u$ and integrating by parts in $x$ using $u(0, t) = u(L, t) = 0$
  gives
  $
    frac(1, 2) frac(dif, dif t) integral_0^L u^2 dif x = integral_0^L u u_t dif x = kappa [u u_x]_0^L - kappa integral_0^L u_x^2 dif x = -kappa integral_0^L u_x^2 dif x.
  $
]

=== Wave equation <de-pde-wave>

Unlike heat diffusion, the wave equation $u_(t t) = c^2 u_(x x)$ ($c > 0$) has two time derivatives, is
reversible in time, preserves energy rather than dissipating it, and propagates singularities at exact
speed $c$ without smoothing.

#definition("Wave energy")[
  For a classical solution $u in C^1([0, L] times RR)$ of the one-dimensional wave equation
  $u_(t t) = c^2 u_(x x)$ ($c > 0$) on $(0, L)$, the *mechanical wave energy* at time $t$ is
  $
    E(t) = frac(1, 2) integral_0^L (u_(t)(x, t)^2 + c^2 u_(x)(x, t)^2) dif x,
  $
  combining kinetic energy (from velocity $u_t$) and elastic potential energy (from slope $u_x$).
] <de-pde-def-wave-energy>

On the whole real line $RR$, factoring $partial_t^2 - c^2 partial_x^2 = (partial_t - c partial_x)(partial_t + c partial_x)$
solves the Cauchy problem explicitly and reveals the exact *domain of dependence* $[x - c t, x + c t]$.

#theorem("d'Alembert formula and finite speed of propagation")[
  Let $f in C^2(RR)$ and $g in C^1(RR)$, and $c > 0$. The Cauchy problem $u_(t t) = c^2 u_(x x)$ on
  $RR times RR$ with $u(x, 0) = f(x)$ and $u_(t)(x, 0) = g(x)$ has a unique classical solution in
  $C^2(RR times RR)$, given by *d'Alembert's formula*
  $
    u(x, t) = frac(1, 2) (f(x + c t) + f(x - c t)) + frac(1, 2 c) integral_(x - c t)^(x + c t) g(s) dif s.
  $
  In particular, $u(x, t)$ depends only on $(f, g)$ inside $[x - c abs(t), x + c abs(t)]$ (*finite propagation
  speed* $c$).
] <de-pde-thm-dalembert>

*Proof strategy.* Change to characteristic coordinates $xi = x + c t$, $eta = x - c t$ so the PDE becomes
$u_(xi eta) = 0$. Integrate twice to write any $C^2$ solution as $F(x + c t) + G(x - c t)$, and determine
$F'$ and $G'$ from the initial data.

#proof[
  Define $xi = x + c t$ and $eta = x - c t$, and set $w(xi, eta) = u(x, t)$ so
  $x = (xi + eta) / 2$, $t = (xi - eta) / (2 c)$. By the chain rule,
  $u_t = c(w_xi - w_eta)$, $u_(t t) = c^2(w_(xi xi) - 2 w_(xi eta) + w_(eta eta))$, and
  $u_(x x) = w_(xi xi) + 2 w_(xi eta) + w_(eta eta)$. Hence $u_(t t) - c^2 u_(x x) = -4 c^2 w_(xi eta) = 0$.
  Because $w_(xi eta) = 0$, $w_xi$ depends only on $xi$, so integrating in $xi$ and $eta$ shows that every
  $C^2$ solution has the form $u(x, t) = F(x + c t) + G(x - c t)$ for $C^2$ functions $F, G$.

  Imposing $u(x, 0) = F(x) + G(x) = f(x)$ and $u_(t)(x, 0) = c(F'(x) - G'(x)) = g(x)$ gives
  $F'(x) + G'(x) = f'(x)$ and $F'(x) - G'(x) = g(x) / c$. Solving for $F'$ and $G'$ and integrating
  from $0$ to $x + c t$ and $x - c t$ cancels the arbitrary constant and produces d'Alembert's formula.
  Conversely, differentiating d'Alembert's formula directly verifies $u in C^2(RR times RR)$ and both
  the wave equation and initial conditions.
]

On a bounded interval $(0, L)$ with homogeneous Dirichlet conditions $u(0, t) = u(L, t) = 0$, separation
of variables with $lambda_n = n pi / L$ and $omega_n = c lambda_n$ yields the series
$ u(x, t) = sum_(n=1)^infinity (a_n cos(omega_n t) + frac(d_n, omega_n) sin(omega_n t)) sin(lambda_n x), $
where $a_n, d_n$ are the sine coefficients of $f in H_0^1(0, L)$ and $g in L^2(0, L)$. Energy
conservation proves uniqueness and bidirectional well-posedness.

#theorem("Energy conservation and uniqueness for the Dirichlet wave equation")[
  Let $u in C^2([0, L] times RR)$ solve $u_(t t) = c^2 u_(x x)$ with $u(0, t) = u(L, t) = 0$. Then the
  wave energy $E(t)$ is constant for all $t in RR$, so the Dirichlet wave problem has at most one
  classical solution for given initial displacement and velocity.
] <de-pde-thm-wave-energy>

#proof[
  Differentiating $E(t)$ under the integral sign and integrating the $u_x u_(x t)$ term by parts gives
  $
    frac(dif E, dif t) = integral_0^L (u_t u_(t t) + c^2 u_x u_(x t)) dif x = lr([c^2 u_t u_x]|)_0^L + integral_0^L u_t (u_(t t) - c^2 u_(x x)) dif x = 0,
  $
  since $u(0, t) = u(L, t) = 0$ forces $u_(t)(0, t) = u_(t)(L, t) = 0$. If $u_1, u_2$ share initial and
  boundary data, their difference $w = u_1 - u_2$ has $E_(w)(0) = 0$, hence $E_(w)(t) = 0$ for all $t in RR$.
  Thus $w_t = w_x eq.triple 0$, and $w(0, t) = 0$ forces $w eq.triple 0$.
]

By approximation, this energy conservation extends to finite-energy weak solutions in
$C(RR; H_0^1(0, L)) inter C^1(RR; L^2(0, L))$. See Evans [6, Ch. 7] and Strauss [7, Ch. 2].

#example("Standing wave mode versus non-smoothing initial kink")[
  + *Smooth standing mode:* On $(0, L)$ with $f(x) = sin(pi x / L)$ and $g(x) = 0$, separation gives
    $u(x, t) = cos(c pi t / L) sin(pi x / L)$, which oscillates indefinitely without decay.
  + *Propagation of a corner (no smoothing):* On $RR$, let $f(x) = max(0, 1 - abs(x))$ (continuous with
    corners at $x = 0, plus.minus 1$) and $g(x) = 0$. D'Alembert's formula gives
    $u(x, t) = (f(x + c t) + f(x - c t)) / 2$: the initial triangle splits into two half-height pulses
    travelling left and right at speed $c$, preserving the corners forever in contrast to the heat
    equation's instantaneous $C^infinity$ smoothing.
]

=== Laplace equation <de-pde-laplace>

Elliptic equations model steady equilibrium states with no time variable and require boundary data around
the whole boundary of a domain $Omega subset RR^d$.

#definition("Harmonic function and elliptic boundary-value problems")[
  Let $Omega subset RR^d$ be open. A $C^2$ function $u : Omega -> RR$ is *harmonic* if it satisfies
  Laplace's equation $Delta u = sum_(i=1)^d partial_(x_i x_i) u = 0$ in $Omega$. On a bounded open set
  $Omega$, the *Dirichlet problem* prescribes $u = g$ on $partial Omega$, whereas the *Neumann problem*
  prescribes the outward normal derivative $partial_n u = gradient u dot n = h$ on $partial Omega$ (classically where the boundary has an outward unit normal).
] <de-pde-def-harmonic>

#example("Harmonic extension on a rectangle")[
  On the rectangle $(0, L) times (0, H)$, prescribe $u(x, 0) = f(x)$ on the bottom edge and zero on the
  other three sides. Expanding $f$ in a sine series with coefficients $b_n$ and $lambda_n = n pi / L$,
  separation yields
  $
    u(x, y) = sum_(n=1)^infinity b_n frac(sinh(lambda_n (H - y)), sinh(lambda_n H)) sin(lambda_n x).
  $
  For the single boundary mode $f(x) = sin(pi x / L)$, this reduces to
  $u(x, y) = frac(sinh(pi (H - y) / L), sinh(pi H / L)) sin(pi x / L)$, which is harmonic and satisfies all
  four edge conditions. For general $f in L^2(0, L)$ and $y > 0$, the ratio
  $sinh(lambda_n (H - y)) / sinh(lambda_n H)$ decays exponentially like $e^(-lambda_n y)$, so the series
  is $C^infinity$ harmonic in the interior; pointwise continuity up to the corners requires compatibility
  between adjacent edges and can still be limited by right-angle corner geometry.
]

Uniqueness for harmonic functions on bounded domains holds both classically via the maximum principle and
energetically via integration by parts (requiring zero flux or zero boundary value).

#theorem("Classical uniqueness for the bounded Dirichlet Laplace problem")[
  Let $Omega subset RR^d$ be bounded, open, and connected. If $u_1, u_2 in C(overline(Omega)) inter C^2(Omega)$
  satisfy $Delta u_1 = Delta u_2$ in $Omega$ and $u_1 = u_2$ on $partial Omega$, then $u_1 = u_2$ on
  $overline(Omega)$ (in particular, in dimension $d = 2$, this follows directly from the planar harmonic
  maximum principle in #part-ref(<cha-c03-thm-harmonic-mean-value>, [Part VII, Chapter 3])). Moreover, if
  $w = u_1 - u_2 in C^1(overline(Omega)) inter C^2(Omega)$, testing $Delta w = 0$ against $w$ immediately
  gives $integral_Omega norm(gradient w)^2 dif x = 0$.
] <de-pde-thm-harmonic-unique>

#proof[
  Let $w = u_1 - u_2$, so $Delta w = 0$ in $Omega$ and $w = 0$ on $partial Omega$. For
  $w in C^1(overline(Omega)) inter C^2(Omega)$ with smooth boundary, the divergence theorem gives
  $
    0 = -integral_Omega w Delta w dif x = integral_Omega norm(gradient w)^2 dif x,
  $
  forcing $gradient w eq.triple 0$ on the connected set $Omega$ and hence $w eq.triple 0$ from
  $w|_(partial Omega) = 0$.
  A subharmonic perturbation $w^(epsilon)(x) = w(x) + epsilon norm(x)^2$ has $Delta w^epsilon = 2 d epsilon > 0$
  in $Omega$, which forbids an interior maximum (where $Delta w^epsilon <= 0$). Letting $epsilon arrow.b 0$
  yields $max_(overline(Omega)) w <= max_(partial Omega) w = 0$, and applying this to $-w$ gives $w eq.triple 0$.
]

Notice how the subharmonic $epsilon norm(x)^2$ argument avoids both $C^1$ boundary smoothness and $2$D-only
complex analysis---and notice why boundedness and Dirichlet conditions are indispensable: on the unbounded
half-plane $y > 0$, $u(x, y) = y$ is harmonic and vanishes on $y = 0$ without vanishing identically; and on
a bounded domain with pure Neumann boundary conditions $partial_n u = 0$, every constant is a solution, so
existence requires a zero-integral compatibility condition on forcing and uniqueness holds only modulo
constants. See Evans [6, #("\u{00A7}")#("\u{00A7}")6.2--6.4] and Strauss [7, Ch. 4].

== Distributions and weak solutions <de-pde-weak>

Shocks in Burgers' equation, plucked corners in waves, and quadratic variational energies all force us to
differentiate functions that lack classical derivatives. Integration by parts against smooth compactly
supported test functions transfers derivatives onto the test function.

#recall("Distributions and Hilbert-space Riesz representation")[
  From #part-ref(<cha-c06>, [Part VII, Chapter 6]), differentiating by duality against smooth test
  functions assigns derivatives to locally integrable functions and point masses. From
  #part-ref(<co4-u4-thm-riesz>, [Part VI, Chapter 8]), every continuous linear functional $F$ on a real
  Hilbert space $V$ is uniquely represented by an element $y in V$ via $F(v) = (y, v)_V$.
]

#definition("Distribution")[
  For an open set $Omega subset.eq RR^d$, a *test function* is a smooth compactly supported function
  $phi in C_c^(infinity)(Omega)$. A *distribution* is a continuous linear functional on the space of test
  functions (continuous with respect to uniform convergence of all derivatives on fixed compact subsets of
  $Omega$). A locally integrable function $u in L^1_("loc")(Omega)$ defines a distribution by
  $lr(chevron.l u, phi chevron.r) = integral_Omega u phi dif x$, and its *distributional derivative* is
  defined by
  $
    lr(chevron.l partial_i u, phi chevron.r) = -lr(chevron.l u, partial_i phi chevron.r) quad "for all" phi in C_c^(infinity)(Omega).
  $
  This definition moves derivatives onto $phi$ and remains meaningful when no classical derivative exists.
] <de-pde-distribution-definition>

A *distributional solution* satisfies the PDE after derivatives are interpreted in this test-function
sense, whereas a *weak solution* additionally belongs to a specified Banach or Hilbert function space
(such as a Sobolev space) and satisfies a variational identity encoding both the PDE and boundary
conditions. A weak-solution claim is complete only once the test class, function space, boundary
interpretation, and data norm are named.

#definition("Weak derivatives and Sobolev spaces")[
  Let $Omega subset.eq RR^d$ be open. For $u, g_i in L^1_("loc")(Omega)$, $g_i$ is the *$i$th weak
  derivative* of $u$, written $partial_i u = g_i$, if
  $
    integral_Omega u partial_i phi dif x = -integral_Omega g_i phi dif x quad forall phi in C_c^(infinity)(Omega).
  $
  The Sobolev space $H^1(Omega)$ collects equivalence classes $u in L^2(Omega)$ whose first weak
  derivatives all belong to $L^2(Omega)$:
  $
    u in H^1(Omega) quad <==> quad &u in L^2(Omega) and forall i in {1, dots, d}, \
    &exists g_i in L^2(Omega), partial_i u = g_i "weakly",
  $
  equipped with the inner product $integral_Omega (u v + gradient u dot gradient v) dif x$ and norm
  $norm(u)_(H^1) = (norm(u)_(L^2)^2 + norm(gradient u)_(L^2)^2)^(1/2)$. By Riesz--Fischer
  (#part-ref(<ra-u07-thm-riesz-fischer>, [Part VI, Chapter 9's $L^2$ completeness theorem])), a Cauchy
  sequence in $H^1(Omega)$ has $L^2$ limits for both $u_k$ and $partial_i u_k$; passing to the limit in
  $integral_Omega u_k partial_i phi dif x = -integral_Omega (partial_i u_k) phi dif x$ identifies the
  gradient limit, so $H^1(Omega)$ is a Hilbert space. Set $H_0^1(Omega) = overline(C_c^(infinity)(Omega))^(H^1)$
  (the closure of $C_c^(infinity)(Omega)$ in the $H^1$ norm).
] <de-pde-sobolev-definition>

Sobolev's 1938 paper [13] is a historical source for the generalized-derivative framework; the
contemporary space and trace results used here follow Evans [6]. The next example illustrates the sharp
boundary between distributions in $L^2 without H^1$ and continuous piecewise-smooth functions inside $H_0^1$.

#example([Distributional jump versus weak $H^1$ derivative of a tent])[
  On $Omega = (-1, 1)$:
  + *Jump discontinuity (distribution, not in $H^1$):* Let $H(x) = 1$ for $x in (0, 1)$ and $0$ for
    $x in (-1, 0)$. For any $phi in C_c^(infinity)((-1, 1))$,
    $
      lr(chevron.l H', phi chevron.r) = -integral_(-1)^1 H(x) phi'(x) dif x = -integral_0^1 phi'(x) dif x = phi(0) = lr(chevron.l delta_0, phi chevron.r).
    $
    Since the Dirac mass $delta_0$ is not represented by any $L^1_"loc"$ function, $H in L^2(-1, 1)$ does
    not belong to $H^1(-1, 1)$.
  + *Piecewise-linear tent (in $H_0^1$, not $C^1$):* Let $Lambda(x) = 1 - abs(x)$ on $(-1, 1)$. Integrating by
    parts separately on $(-1, 0)$ and $(0, 1)$ cancels the boundary values at $0$ by continuity of $Lambda$:
    $
      integral_(-1)^1 Lambda(x) phi'(x) dif x
      #pdf-math-align = [Lambda phi]_(-1)^0 + [Lambda phi]_0^1 - integral_(-1)^0 phi(x) dif x + integral_0^1 phi(x) dif x #pdf-math-break
      #pdf-math-align = -integral_(-1)^1 (-op("sgn")(x)) phi(x) dif x.
    $
    Hence $Lambda$ has weak derivative $-op("sgn")(x) in L^2(-1, 1)$, so $Lambda in H^1(-1, 1)$ (and in
    $H_0^1(-1, 1)$ since $Lambda(plus.minus 1) = 0$) even though $Lambda$ has a corner at $x = 0$.
]

To interpret boundary conditions for $H^1(Omega)$ functions---which are only $L^2$ equivalence classes
defined almost everywhere---we rely on smooth approximation and the Sobolev trace operator on bounded
Lipschitz domains.

#theorem([Density of smooth functions in $H^1$ (cited)])[
  If $Omega$ is bounded and Lipschitz, restrictions to $Omega$ of functions in $C_c^(infinity)(RR^d)$ are
  dense in $H^1(Omega)$. In contrast, $C_c^(infinity)(Omega)$ is dense in $H_0^1(Omega)$ on every open set by
  definition.
] <de-pde-thm-sobolev-density>

#reference-note[
  The $H^1$ density assertion (@de-pde-thm-sobolev-density) is cited without proof: it follows from the
  bounded extension theorem for Lipschitz domains and mollification; see Evans [6, #("\u{00A7}")#("\u{00A7}")5.3--5.4].
]

Smooth density up to the boundary allows boundary values to be assigned continuously to $H^1$ functions
as elements of the fractional boundary space $H^(1/2)(partial Omega)$.

#theorem("Trace theorem and Dirichlet data (cited)")[
  For a bounded Lipschitz domain $Omega$, there is a continuous, surjective trace map
  $gamma : H^1(Omega) -> H^(1/2)(partial Omega)$ with a bounded right inverse, and
  $op("ker")(gamma) = H_0^1(Omega)$. Thus homogeneous Dirichlet data mean $gamma u = 0$, not pointwise
  boundary values of an equivalence class. A boundary datum $g in H^(1/2)(partial Omega)$ has an
  $H^1(Omega)$ extension $G$ with $gamma G = g$.
] <de-pde-thm-trace>

#reference-note[
  The trace and extension theorem (@de-pde-thm-trace) is cited without proof. Evans [6, #("\u{00A7}")5.5] gives the
  classical bounded-$C^1$-boundary version; the bounded-Lipschitz statement used here is its standard
  Lipschitz-domain form. For rougher boundaries or other trace spaces, the hypotheses and target space
  must be changed.
]

On $H_0^1(Omega)$ over a bounded open set, the zero boundary condition prevents nonzero constant functions,
so the gradient norm alone controls the $L^2$ norm.

#theorem("Poincar\u{00E9} inequality")[
  If $Omega subset RR^d$ is bounded and open, there is a constant $C_(P)(Omega)$ such that
  $
    norm(u)_(L^2(Omega)) <= C_(P)(Omega) norm(gradient u)_(L^2(Omega)) quad forall u in H_0^1(Omega).
  $
  In particular this holds on every bounded Lipschitz domain. If $Omega$ is contained in a rectangular box
  whose first side has length $L$, one may take $C_P = L$.
] <de-pde-thm-poincare>

*Proof strategy.* Prove the bound first for $u in C_c^(infinity)(Q)$ on a box $Q$ by integrating
$partial_1 u$ from the left face $a_1$, squaring via Cauchy--Schwarz, and integrating over $Q$. Extend any
$u in C_c^(infinity)(Omega)$ by zero to an enclosing box $Q$, then pass to the $H^1$-closure $H_0^1(Omega)$.

#proof[
  First let $Q = (a_1, b_1) times dots.c times (a_d, b_d)$ be a box and $u in C_c^(infinity)(Q)$. Writing
  $x = (x_1, x')$ and using $u(a_1, x') = 0$, the Fundamental Theorem of Calculus and Cauchy--Schwarz give
  $
    abs(u(x_1, x'))^2 = abs(integral_(a_1)^(x_1) partial_1 u(s, x') dif s)^2 <= L integral_(a_1)^(b_1) abs(partial_1 u(s, x'))^2 dif s, quad L = b_1 - a_1.
  $
  Integrating in $x_1 in (a_1, b_1)$ and then in $x'$ yields
  $
    norm(u)_(L^2(Q))^2 <= L^2 norm(partial_1 u)_(L^2(Q))^2 <= L^2 norm(gradient u)_(L^2(Q))^2.
  $
  This proves the interval case when $d = 1$ and the box case in every dimension. For bounded open
  $Omega$, choose a box $Q$ with $overline(Omega) subset Q$ and extend $u in C_c^(infinity)(Omega)$ by zero
  to $Q$; the same estimate applies. Passing to the $H^1$-closure proves the assertion for all
  $u in H_0^1(Omega)$.
]

#reference-note[
  The inequality just used is the zero-trace $L^2$ form and has been proved here for every bounded open
  $Omega$. For comparison, Evans [6, #("\u{00A7}")5.8] proves the Poincar#("\u{00E9}")--Wirtinger estimate
  $norm(v - v_Omega)_(L^(p)(Omega)) <= C norm(gradient v)_(L^(p)(Omega))$ for $1 <= p < infinity$ on bounded,
  connected $C^1$ domains, where $v_Omega$ is the average of $v$; that cited theorem is used only in the
  weak Neumann problem below.
]

On $V = H_0^1(Omega)$ with the full $H^1$ norm, @de-pde-thm-poincare gives
$ norm(v)_(H^1)^2 = norm(v)_(L^2)^2 + norm(gradient v)_(L^2)^2 <= (1 + C_P^2) norm(gradient v)_(L^2)^2. $
This is exactly where Poincar#("\u{00E9}") supplies coercivity for the Dirichlet bilinear form: $a(v, v) = integral_Omega norm(gradient v)^2 dif x$
is bounded below by $(1 + C_P^2)^(-1) norm(v)_(H^1)^2$, making the gradient norm an equivalent complete
norm on $H_0^1(Omega)$. To solve weak variational equations $a(u, v) = F(v)$ without assuming $a$ is
symmetric (accommodating transport-diffusion drifts $b dot gradient u$), we prove the Lax--Milgram theorem.

#theorem("Lax\u{2013}Milgram theorem (real Hilbert-space form)")[
  Let $V$ be a real Hilbert space, $a : V times V -> RR$ a bilinear form, and $F in V^*$. Suppose that
  for constants $M < infinity$ and $alpha > 0$,
  $
    abs(a(u, v)) <= M norm(u)_V norm(v)_V quad "and" quad a(v, v) >= alpha norm(v)_V^2 quad forall u, v in V.
  $
  Then there is a unique $u in V$ such that $a(u, v) = F(v)$ for every $v in V$, and
  $norm(u)_V <= alpha^(-1) norm(F)_(V^*)$. No symmetry of $a$ is required.
] <de-pde-thm-lax-milgram>

*Proof strategy.* Use the Riesz representation theorem (#part-ref(<co4-u4-thm-riesz>, [Part VI, Chapter 8]))
to represent $a(u, v) = (A u, v)_V$ and $F(v) = (y, v)_V$ in the Hilbert space $V$, reducing the problem
to $A u = y$. Coercivity gives the lower bound $norm(A u)_V >= alpha norm(u)_V$, forcing $A$ to be
injective with closed range; testing $A^* z = 0$ with $z$ shows the orthogonal complement of the range is
trivial, so $A$ is surjective.

#proof[
  By the Riesz representation theorem for real Hilbert spaces (#part-ref(<co4-unit-functional>, [Part VI,
  Chapter 8, "Functional Analysis"]), #part-ref(<co4-u4-thm-riesz>, [Riesz representation])), for each
  $u in V$ there is a unique $A u in V$ with $a(u, v) = (A u, v)_V$ for all $v in V$. This defines a
  bounded linear operator $A$, since $norm(A u)_V = sup_(norm(v)_V <= 1) abs(a(u, v)) <= M norm(u)_V$. Riesz
  also gives $y in V$ such that $F(v) = (y, v)_V$ for every $v in V$. It remains to solve $A u = y$.

  Coercivity and Cauchy--Schwarz imply $alpha norm(u)_V^2 <= a(u, u) = (A u, u)_V <= norm(A u)_V norm(u)_V$,
  so $norm(A u)_V >= alpha norm(u)_V$. Thus $A$ is injective and its range is closed: if $A u_n$ converges,
  this lower bound makes $(u_n)$ Cauchy, and its limit maps to the range limit by continuity of $A$. Let
  $A^*$ be the Hilbert-space adjoint, which exists by Riesz. If $z$ is orthogonal to the range of $A$,
  then $A^* z = 0$, and
  $
    alpha norm(z)_V^2 <= a(z, z) = (A z, z)_V = (z, A^* z)_V = 0.
  $
  Hence the orthogonal complement of the range is zero, so the range is dense. Being both closed and
  dense, it is all of $V$. Therefore $A u = y$ has a solution, unique by injectivity. Finally,
  $alpha norm(u)_V^2 <= a(u, u) = F(u) <= norm(F)_(V^*) norm(u)_V$ gives $norm(u)_V <= alpha^(-1) norm(F)_(V^*)$.
]

=== Weak Poisson problem <de-pde-poisson>

Multiplying $-Delta u = f$ by a smooth test function $phi in C_c^(infinity)(Omega)$ and integrating by parts
eliminates second derivatives on $u$, extending naturally by density to all $phi in H_0^1(Omega)$.

#definition("Weak solution of the Dirichlet Poisson problem")[
  Let $Omega subset RR^d$ be bounded and open, and let $f in H^(-1)(Omega) = (H_0^1(Omega))^*$ (if
  $f in L^2(Omega)$, $lr(chevron.l f, phi chevron.r) = integral_Omega f phi dif x$). A function
  $u in H_0^1(Omega)$ is a *weak solution* of $-Delta u = f$ with homogeneous Dirichlet boundary data if
  $
    integral_Omega gradient u dot gradient phi dif x = lr(chevron.l f, phi chevron.r) quad forall phi in H_0^1(Omega).
  $
] <de-pde-def-weak-poisson>

Homogeneous existence in $H_0^1(Omega)$ uses only boundedness of $Omega$ (for Poincar#("\u{00E9}")'s inequality); the
Lipschitz boundary hypothesis enters below to identify $H_0^1(Omega) = op("ker")(gamma)$ and lift nonzero
boundary data via @de-pde-thm-trace.

#theorem("Weak homogeneous Dirichlet Poisson problem")[
  For bounded open $Omega$ and each $f in H^(-1)(Omega)$, there is a unique $u in H_0^1(Omega)$
  satisfying
  $
    integral_Omega gradient u dot gradient phi dif x = lr(chevron.l f, phi chevron.r) quad forall phi in H_0^1(Omega),
  $
  together with the stability estimate $norm(u)_(H^1) <= (1 + C_P^2) norm(f)_(H^(-1))$.
] <de-pde-thm-weak-poisson>
#proof[
  Set $V = H_0^1(Omega)$ with its full $H^1$ norm, $a(u, v) = integral_Omega gradient u dot gradient v dif x$,
  and $F(v) = lr(chevron.l f, v chevron.r)$. Cauchy--Schwarz gives $abs(a(u, v)) <= norm(u)_(H^1) norm(v)_(H^1)$,
  and $F in V^*$ by the definition of $H^(-1)(Omega)$. By @de-pde-thm-poincare,
  $
    a(v, v) = norm(gradient v)_(L^2)^2 >= (1 + C_P^2)^(-1) norm(v)_(H^1)^2 quad forall v in V.
  $
  Thus $a$ is bounded and coercive on the Hilbert space $V$. The proved Lax--Milgram theorem
  (@de-pde-thm-lax-milgram) gives existence and uniqueness, together with
  $norm(u)_(H^1) <= (1 + C_P^2) norm(f)_(H^(-1))$. This proves weak well-posedness, not classical
  differentiability.
]

For nonzero Dirichlet data, let $g in H^(1/2)(partial Omega)$ and take its $H^1$ extension $G$ from
@de-pde-thm-trace. Seeking $u = G + w$ with $w in H_0^1(Omega)$ produces the lifted equation
$ integral_Omega gradient w dot gradient phi dif x = lr(chevron.l f, phi chevron.r) - integral_Omega gradient G dot gradient phi dif x quad forall phi in H_0^1(Omega). $
The right-hand side is a bounded linear functional on $H_0^1(Omega)$, so Lax--Milgram gives a unique
$w in H_0^1(Omega)$ and hence a unique $u = G + w in H^1(Omega)$ with trace $g$, bounded linearly in
$H^1(Omega)$ by $norm(f)_(H^(-1)(Omega)) + norm(g)_(H^(1/2)(partial Omega))$.

#example("Weak Poisson solution for discontinuous step forcing")[
  On $Omega = (0, 1)$, let $f(x) = 1$ for $0 < x < 1 / 2$ and $f(x) = -1$ for $1 / 2 < x < 1$. Because $f$
  jumps at $x = 1 / 2$, no $C^2$ classical solution of $-u'' = f$ exists across $1 / 2$. Solving
  $-u'' = f$ on each half-interval and matching $u(0) = u(1) = 0$ together with continuity of $u$ and
  $u'$ at $x = 1 / 2$ yields
  $
    u(x) = cases(-frac(1, 2) x^2 + frac(1, 4) x & "if" 0 <= x <= 1 / 2, frac(1, 2) x^2 - frac(3, 4) x + frac(1, 4) & "if" 1 / 2 <= x <= 1.)
  $
  Here $u in H_0^1(0, 1)$ (in fact $u in C^1([0, 1]) inter H^2(0, 1)$ with $u'' = -f$ in $L^2$) solves
  $integral_0^1 u' phi' dif x = integral_0^1 f phi dif x$ for all $phi in H_0^1(0, 1)$, illustrating
  exactly how weak solutions gain $H^2$ regularity from $L^2$ forcing without becoming $C^2$.
]

#theorem([Boundary $H^2$ regularity for Poisson (cited)])[
  If $Omega$ is bounded with $C^2$ boundary and $f in L^2(Omega)$, the homogeneous weak solution belongs
  to $H^2(Omega) inter H_0^1(Omega)$ and satisfies $norm(u)_(H^2) <= C norm(f)_(L^2)$, where $C$ depends on
  $Omega$.
] <de-pde-thm-elliptic-regularity>

#reference-note[
  This boundary regularity theorem (@de-pde-thm-elliptic-regularity) is cited without proof; see Evans
  [6, #("\u{00A7}")6.3] for the bounded-$C^2$-domain result used here. It is an upgrade of the weak solution, not an
  assumption in the Lax--Milgram existence proof. Interior regularity can hold under weaker boundary
  hypotheses because it is local.
]

Unlike Dirichlet boundary data, pure Neumann boundary data impose no condition on the boundary trace,
leaving constant functions in the kernel and requiring zero average forcing.

#theorem("Weak Neumann Poisson problem")[
  Consider $-Delta u = f$ with homogeneous Neumann data $partial_n u = 0$ on a bounded, connected,
  Lipschitz domain $Omega$. Let $f in L^2(Omega)$ satisfy $integral_Omega f dif x = 0$. There is
  $u in H^1(Omega)$ such that
  $
    forall phi in H^1(Omega), quad integral_Omega gradient u dot gradient phi dif x = integral_Omega f phi dif x.
  $
  The solution is unique up to an additive constant; imposing $integral_Omega u dif x = 0$ selects
  exactly one solution.
] <de-pde-thm-weak-neumann>

#proof-sketch[
  Testing with $phi = 1$ shows that the compatibility condition $integral_Omega f dif x = 0$ is necessary.
  On the mean-zero subspace of $H^1(Omega)$, the Poincar#("\u{00E9}")--Wirtinger inequality (see Evans [6, #("\u{00A7}")5.8]) makes
  the gradient norm coercive, so Lax--Milgram gives existence and uniqueness there. Adding constants
  preserves the weak identity, and connectedness makes constants the full kernel. For example, constant
  forcing $f = c != 0$ fails the compatibility condition, while for $f = 0$ every constant is a solution;
  these two facts explain both parts of the theorem.
]

=== Weak heat equation <de-pde-weak-heat>

For rough initial data $u_0 in L^2(Omega)$ and distributional forcing $F in L^2(0, T; H^(-1)(Omega))$ on
a bounded Lipschitz domain $Omega$, we formulate the parabolic energy weak problem using finite-dimensional
Galerkin approximations.

#definition("Energy weak solution of the Dirichlet heat equation")[
  Let $Omega subset RR^d$ be bounded and Lipschitz, $kappa > 0$, $T > 0$, $u_0 in L^2(Omega)$, and
  $F in L^2(0, T; H^(-1)(Omega))$. An *energy weak solution* of $u_t - kappa Delta u = F$ with
  homogeneous Dirichlet data is a function
  $
    u in L^2(0, T; H_0^1(Omega)) inter C([0, T]; L^2(Omega)), quad u_t in L^2(0, T; H^(-1)(Omega)),
  $
  with $u(0) = u_0$ in $L^2(Omega)$, satisfying for almost every $t in (0, T)$ and all $phi in H_0^1(Omega)$
  $
    lr(chevron.l u_(t)(t), phi chevron.r) + kappa integral_Omega gradient u(t) dot gradient phi dif x = lr(chevron.l F(t), phi chevron.r).
  $
] <de-pde-def-weak-heat>

Because $H_0^1(Omega)$ carries a Hilbert-space Dirichlet eigenbasis, finite-dimensional ODE projections
produce uniform energy bounds and a unique weak solution.

#theorem("Weak homogeneous Dirichlet heat equation")[
  Let $Omega subset RR^d$ be bounded and Lipschitz, and let $kappa > 0$, $T > 0$, $u_0 in L^2(Omega)$,
  and $F in L^2(0, T; H^(-1)(Omega))$. Then there exists a unique energy weak solution $u$
  (@de-pde-def-weak-heat), with $u in L^2(0, T; H_0^1(Omega)) inter C([0, T]; L^2(Omega))$,
  $u_t in L^2(0, T; H^(-1)(Omega))$, and $u(0) = u_0$, satisfying the displayed variational identity
  for almost every $t in (0, T)$ and every $phi in H_0^1(Omega)$.
] <de-pde-thm-weak-heat>

*Proof strategy.* Project the PDE onto finite-dimensional Dirichlet eigenspaces (Galerkin approximations)
generated by Rellich compactness and the compact self-adjoint spectral theorem, and establish three uniform
bounds corresponding to the spaces in @de-pde-def-weak-heat: $(u_m)$ in $L^(infinity)(0, T; L^2(Omega))$
controls the solution size at each time; $(u_m)$ in $L^2(0, T; H_0^1(Omega))$ controls the spatial
gradient; and $(u'_m)$ in $L^2(0, T; H^(-1)(Omega))$ ensures that the weak limit retains a distributional
time derivative. Pass to weak and weak-star limits to solve the variational identity, invoke the
Hilbert-triple evolution theorem (stated in the reference note below) to obtain time continuity and
interpret $u(0) = u_0$, and deduce continuous dependence and uniqueness from the limiting energy identity.

#proof[
  Write $H = L^2(Omega)$ and $V = H_0^1(Omega)$ with norm $norm(v)_V = norm(gradient v)_(L^2)$. Poincar#("\u{00E9}")'s
  inequality (@de-pde-thm-poincare) makes this a complete norm equivalent to the $H^1$ norm, so its dual
  $V^*$ is norm-equivalent to $H^(-1)(Omega)$. The Rellich compactness theorem gives a compact embedding
  $V arrow.r.hook H$; combined with the compact self-adjoint spectral theorem (#part-ref(<co4-u4-thm-spectral>,
  [Part VI, Chapter 8])) applied to the inverse Dirichlet Laplacian, it yields an $H$-orthonormal
  eigenbasis $(e_j)_(j >= 1) subset V$ and positive eigenvalues $lambda_j$ satisfying
  $integral_Omega gradient e_j dot gradient v dif x = lambda_j (e_j, v)_H$ for all $v in V$. Let $V_m$
  be the span of $e_1, dots, e_m$, and let $P_m$ be the $H$-orthogonal projection onto $V_m$. Because
  $(e_j)$ is orthogonal in both $H$ and $V$, $P_m$ is simultaneously the $V$-orthogonal projection onto
  $V_m$, so $norm(P_m v)_V <= norm(v)_V$ for $v in V$.

  Seek $u_(m)(t) = sum_(j=1)^m c_(m, j)(t) e_j$ by solving the finite-dimensional linear ODE system
  $
    (u'_(m)(t), e_j)_H + kappa integral_Omega gradient u_(m)(t) dot gradient e_j dif x = lr(chevron.l F(t), e_j chevron.r), quad j = 1, dots, m, quad u_(m)(0) = P_m u_0.
  $
  The mass matrix is the identity, so this ODE system has a unique absolutely continuous solution on
  $[0, T]$. Testing its equations with the coefficients of $u_m$ and integrating in time gives the energy
  identity
  $
    frac(1, 2) norm(u_(m)(t))_H^2 + kappa integral_0^t norm(u_(m)(s))_V^2 dif s = frac(1, 2) norm(P_m u_0)_H^2 + integral_0^t lr(chevron.l F(s), u_(m)(s) chevron.r) dif s.
  $
  By Young's inequality ($a b <= (kappa / 2) a^2 + (2 kappa)^(-1) b^2$),
  $abs(lr(chevron.l F, u_m chevron.r)) <= (kappa / 2) norm(u_m)_V^2 + (2 kappa)^(-1) norm(F)_(V^*)^2$.
  Consequently,
  $
    sup_(0 <= t <= T) norm(u_(m)(t))_H^2 + kappa integral_0^T norm(u_(m)(s))_V^2 dif s <= 2 norm(u_0)_H^2 + 2 kappa^(-1) norm(F)_(L^2(0, T; V^*))^2.
  $
  There is also a uniform derivative estimate. For $v in V$, testing the Galerkin equation with $P_m v$
  and using the contraction $norm(P_m v)_V <= norm(v)_V$ gives
  $
    abs((u'_m, v)_H) = abs((u'_m, P_m v)_H) <= (kappa norm(u_m)_V + norm(F)_(V^*)) norm(v)_V,
  $
  so $(u'_m)$ is bounded in $L^2(0, T; V^*)$. These uniform bounds give, after passing to a subsequence,
  $u_m harpoon.rt u$ in $L^2(0, T; V)$, $u'_m harpoon.rt g$ in $L^2(0, T; V^*)$, and weak-star
  convergence of $(u_m)$ to $u$ in $L^(infinity)(0, T; H)$. Distributional integration by parts identifies
  $g = u_t$. Integrating the $j$th Galerkin equation against smooth scalar tests $eta in C_c^(infinity)(0, T)$
  and passing to the limit gives the weak heat identity for $phi = e_j$. By linearity it holds
  for every $phi in V_m = op("span"){e_1, dots, e_m}$ outside a single null set, taking the union of
  the exceptional null sets of the countably many $e_j$. Since $union.big_(m >= 1) V_m$ is dense in $V$,
  continuity extends the identity to all $phi in V$ at such times.

  Because $u in L^2(0, T; V)$ with $u_t in L^2(0, T; V^*)$, the Hilbert-triple evolution theorem (stated in
  the reference note below) gives the continuous representative $u in C([0, T]; H)$ and the chain rule
  $frac(1, 2) frac(dif, dif t) norm(u)_H^2 = lr(chevron.l u_t, u chevron.r)$ in the integrated weak sense.
  In particular, this continuous representative makes pointwise evaluation $u(0) in H$ well defined. For
  each fixed $e_j$ and smooth scalar test $eta in C^1([0, T])$ with $eta(T) = 0$ and $eta(0) = 1$,
  integrating the $j$th Galerkin equation by parts in time (with initial term $(P_m u_0, e_j)_H = (u_0, e_j)_H$
  for $m >= j$) and passing to the limit matches the integrated weak identity of the continuous
  representative, giving $(u(0), e_j)_H = (u_0, e_j)_H$ for every $j >= 1$ and hence $u(0) = u_0$ in $H$.
  Testing the limiting equation with $u$ therefore gives
  $
    frac(1, 2) norm(u(t))_H^2 + kappa integral_0^t norm(u(s))_V^2 dif s = frac(1, 2) norm(u_0)_H^2 + integral_0^t lr(chevron.l F(s), u(s) chevron.r) dif s.
  $
  Applying Young's inequality controls
  $
    sup_(0 <= t <= T) norm(u(t))_H^2 + kappa integral_0^T norm(u(s))_V^2 dif s
  $
  by $norm(u_0)_H^2$ and $norm(F)_(L^2(0, T; V^*))^2$, giving continuous dependence on $(u_0, F)$ on every
  finite horizon $[0, T]$ (hence globally on $[0, infinity)$ when
  $F in L^2_("loc")([0, infinity); H^(-1)(Omega))$). For uniqueness, subtract two solutions. Their
  difference $z$ has zero forcing and $z(0) = 0$, so the same identity gives
  $
    frac(1, 2) norm(z(t))_H^2 + kappa integral_0^t norm(z(s))_V^2 dif s = 0
  $
  for every $t$, whence $z = 0$.
]

#reference-note[
  The finite-dimensional Galerkin construction, energy estimates, weak subsequence, and passage to the limit
  are given above. We cite, rather than prove, Rellich--Kondrachov compactness
  $H_0^1(Omega) arrow.r.hook L^2(Omega)$ for bounded $Omega$ (Evans [6, #("\u{00A7}")5.7]) and the Hilbert-triple
  evolution theorem: for dense continuous Hilbert embeddings $V arrow.r.hook H arrow.r.hook V^*$, any
  $v in L^2(0, T; V)$ with distributional derivative $v_t in L^2(0, T; V^*)$ has a representative in
  $C([0, T]; H)$ and satisfies $frac(1, 2) frac(dif, dif t) norm(v)_H^2 = lr(chevron.l v_t, v chevron.r)$
  in distributions; see Evans [6, #("\u{00A7}")7.1].
]

When forcing vanishes ($F = 0$), the weak energy identity reduces to
$ frac(1, 2) frac(dif, dif t) norm(u(t))_(L^2)^2 + kappa norm(gradient u(t))_(L^2)^2 = 0. $
Standard interior parabolic regularity gives $C^infinity$ smoothness for $t > 0$ where forcing is smooth,
while boundary and initial-time regularity still depend on data smoothness and compatibility.

#theorem("Proof status of the introductory existence and regularity results")[
  - For linear transport with $C^1$ coefficients and invertible characteristic flow, the method of
    characteristics is proved above; for general first-order nonlinear systems and shock selection past
    characteristic crossing, see Evans [6, #("\u{00A7}")#("\u{00A7}")2.1--2.2, Ch. 9] and Strauss [7, Ch. 1].
  - On a bounded open set, existence and uniqueness for weak Dirichlet Poisson data in $H^(-1)$
    are proved above from Poincar#("\u{00E9}") and Lax--Milgram; the $H^2$ boundary regularity upgrade is cited under
    $C^2$-boundary and $L^2$-forcing hypotheses [Evans, #("\u{00A7}")#("\u{00A7}")6.2--6.3].
  - The Galerkin energy estimate, weak limit, and uniqueness for the homogeneous Dirichlet heat equation are
    proved above for $u_0 in L^2$ and $F in L^2(0, T; H^(-1))$; Rellich compactness and the Hilbert-triple
    evolution theorem are the cited inputs [Evans, #("\u{00A7}")#("\u{00A7}")5.7, 7.1; Strauss, Ch. 3].
]

Returning to the obstructions that opened this chapter, characteristics reduce first-order transport to
ODE flows until trajectories cross; Fourier separation, d'Alembert's formula, maximum principles, and
energy identities separate parabolic smoothing from conservative wave propagation and elliptic boundary
control; and distributions paired with Sobolev spaces $H_0^1$ and $H^(-1)$ turn formal integration by
parts into coercive weak well-posedness.

#key-idea[
  A PDE becomes well-posed only after matching operator type, boundary/initial geometry, and function-space
  norms: characteristics handle smooth local transport, Fourier and energy identities govern classical heat,
  wave, and harmonic flows, and Sobolev spaces with Poincar#("\u{00E9}") and Lax--Milgram replace classical derivatives
  when weak solutions are required.
]

== Exercises <de-pde-exercises>

#exercise("Transport with a source")[
  Solve $u_t+2u_x=x$ on $RR times[0,infinity)$ with $u(x,0)=g(x)$, where $g in C^1(RR)$. Derive the characteristic formula and state the regularity it guarantees. What changes if $g$ is only continuous?
] <de-pde-ex01>

#exercise("Burgers gradient blow-up")[
  For $u_t+u u_x=0$ with smooth initial profile $u_0$, derive the characteristic map $x=xi+t u_0(xi)$ and a formula for $u_x$. Give a condition on $u'_0$ for finite-time gradient blow-up, and explain why the characteristic formula alone does not define a classical solution after crossing.
] <de-pde-ex02>

#exercise("Fourier solution of heat flow")[
  On $(0,L)$, solve the homogeneous Dirichlet heat problem for initial data $f(x)=x(L-x)$ by computing its sine coefficients. State in which sense the series converges at $t=0$ and for positive $t$, and identify any classical compatibility issue at the corners $(0,0)$ and $(L,0)$.
] <de-pde-ex03>

#exercise("Wave energy and modes")[
  For the wave equation on $(0,L)$ with fixed endpoints, verify conservation of energy for smooth solutions. Then solve the problem with initial displacement $sin(3 pi x/L)$ and initial velocity $2 sin(2 pi x/L)$, and state a finite-energy regularity class in which uniqueness continues to hold.
] <de-pde-ex04>

#exercise("Harmonic extension")[
  In the rectangle $(0,L)times (0,H)$, find the harmonic function with bottom data $sin(2 pi x/L)$ and zero data on the other three sides. Verify the formula directly, and explain what the maximum principle says about uniqueness.
] <de-pde-ex05>

#exercise("Weak Poisson formulation")[
  Starting from $-Delta u=f$, derive the weak formulation for homogeneous Dirichlet data. State hypotheses on $Omega$ and $f$ that allow Lax--Milgram to give a unique weak solution. Which additional assumptions permit an $H^2$ regularity conclusion?
] <de-pde-ex06>

#exercise("Backward heat instability")[
  Use sine eigenmodes on $(0,L)$ to show why solving the heat equation backward from arbitrary $L^2$ terminal data is not continuously dependent on those data. Distinguish this obstruction from nonexistence for every individual terminal datum.
] <de-pde-ex07>

#reference-note[
  First-order characteristics, weak elliptic existence/regularity, and parabolic energy methods follow
  Evans [6]; introductory transport, wave, heat, and potential theory follow Strauss [7]. Historical
  provenance includes Fourier [12] and Sobolev [13]. Full details appear in the course references.
]

#import "/notes/common/template.typ": (
  corollary, definition, example, exercise, key-idea, lemma, prerequisites,
  proof, proof-sketch, proposition, recall, reference-note, remark, theorem,
)
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/tables.typ": guide-table, data-table
#import "@preview/lilaq:0.6.0" as lq

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.1fr, 1.85fr, 1.15fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

#let na-ftcs-theta = range(101).map(i => calc.pi * i / 100)
#let na-ftcs-response(mu) = na-ftcs-theta.map(theta => {
  let s = calc.sin(theta / 2)
  1 - 4 * mu * s * s
})
#let na-ftcs-g-quarter = na-ftcs-response(1 / 4)
#let na-ftcs-g-half = na-ftcs-response(1 / 2)
#let na-ftcs-g-three-quarter = na-ftcs-response(3 / 4)
#let na-ftcs-quarter-color = rgb("#2878a5")
#let na-ftcs-half-color = rgb("#2b8064")
#let na-ftcs-three-quarter-color = rgb("#b8453f")
#let na-ftcs-reference-color = rgb("#767676")

= Discretization of PDEs: Finite Differences and Finite Elements <na-unit-pdes>

Suppose we discretize the heat equation $u_t = kappa u_(x x)$ with spatial step $h$ and
time step $k$ using forward differences in time and centered differences in space. To make
both truncation errors vanish as the grid is refined, it seems reasonable to fix the
parabolic mesh ratio $mu = kappa k / h^2 = 3/4$ and send $h -> 0$. Yet if we actually run
this scheme at $mu = 3/4$, grid-scale sawtooth perturbations $(-1)^j$ double in
amplitude at every single time step---blowing up faster and faster as the mesh gets finer!
Meanwhile, steady elliptic boundary-value problems such as $-Delta u = f$ have no time
direction at all, and are naturally posed in weak Sobolev spaces rather than pointwise
finite differences.

Why can a consistent finite-difference scheme diverge violently under mesh refinement,
and how do finite elements convert elliptic PDEs into symmetric positive definite
sparse linear systems with built-in energy-norm guarantees? Answering both questions
separates temporal discretization stability (Fourier amplification, CFL, and Lax
equivalence) from variational spatial approximation (Galerkin projection and C#("\u{00E9}")a's
lemma) inside a unified error budget.

#prerequisites[
  - *Formal Part XIII Core:* Conditioning and residual bounds (@na-prop-residual),
    finite-difference truncation (@na-def-finite-diff), sparse SPD Cholesky and CG
    solvers (@na-def-cholesky, @na-thm-cg-convergence), and ODE consistency and
    stability (@na-def-one-step, @na-thm-euler).
  - *Formal Part VIII Core:* Sobolev spaces $H_0^1(Omega)$, Poincar#("\u{00E9}") inequality,
    Lax--Milgram theorem, and weak Poisson well-posedness from Part VIII, Chapter 4
    (#part-ref(<de-pde-sobolev-definition>, [Sobolev spaces]),
    #part-ref(<de-pde-thm-poincare>, [Poincar#("\u{00E9}") estimate]),
    #part-ref(<de-pde-thm-lax-milgram>, [Lax--Milgram theorem]),
    #part-ref(<de-pde-thm-weak-poisson>, [weak Poisson well-posedness])).
  - *Informal intuition (for motivation only):* Partial derivatives, heat diffusion,
    wave characteristics, and piecewise-linear tent functions.
]

#reading-guide((
  (
    [Finite differences, von Neumann stability, and CFL condition],
    [LeVeque [L], heat equation, Fourier analysis, and CFL],
    [@na-def-fd-scheme, @na-def-von-neumann-cfl, @na-prop-ftcs],
  ),
  (
    [Lax equivalence principle],
    [LeVeque [L], consistency, stability, and convergence],
    [@na-thm-lax],
  ),
  (
    [Conforming finite elements and C#("\u{00E9}")a's lemma],
    [Ern and Guermond [EG], Galerkin FEM and C#("\u{00E9}")a's lemma],
    [@na-def-galerkin-fem, @na-thm-cea],
  ),
  (
    [Error budgets and numerical verification],
    [Higham [H] and LeVeque [L], solver vs. discretization errors],
    [@na-def-error-budget],
  ),
))

== Finite differences, von Neumann stability, and Lax equivalence

On a uniform spatial grid $x_j = j h$ ($0 <= j <= M + 1$) and time levels $t_n = n k$,
a time-marching finite-difference scheme approximates grid values $u_j^n approx u(x_j, t_n)$.

#definition("Finite-difference scheme, truncation error, and discrete stability")[
  A linear explicit *two-level finite-difference scheme* updates grid vectors $u^n$ via
  $u^(n+1) = G_h u^n + g_h^n$, where $g_h^n$ contains any prescribed boundary and forcing
  contributions and is zero in the homogeneous case. Let $U^n$ denote the exact solution
  sampled on the grid. The *local truncation error* is $tau_n = (U^(n+1) - G_h U^n - g_h^n)/k$
  (corresponding to one-step defect $k tau_n$). Under a given admissible mesh relation on
  $(h, k)$, the scheme is *consistent* of order $(p, q)$ if $norm(tau_n) = O(k^p + h^q)$
  uniformly for $(n + 1) k <= T$ as $h, k -> 0$, and
  *uniformly stable* in a discrete norm $norm(dot)$ on $[0, T]$ if there exist constants
  $C_T, h_0, k_0 > 0$ independent of $h, k, n$ such that $norm(G_h^n) <= C_T$ for every
  sufficiently fine admissible mesh ($h <= h_0$, $k <= k_0$) and every $n >= 0$ with $n k <= T$:
  $
    "consistent of order" (p, q) &<==> exists C, h_0, k_0 > 0, forall (h, k) "admissible", forall n >= 0, \
                                 &quad (h <= h_0 and k <= k_0 and (n + 1) k <= T ==> norm(tau_n) <= C(k^p + h^q)),
    "uniformly stable on" [0, T] &<==> exists C_T, h_0, k_0 > 0, forall (h, k) "admissible", forall n >= 0, \
                                 &quad (h <= h_0 and k <= k_0 and n k <= T ==> norm(G_h^n) <= C_T).
  $
] <na-def-fd-scheme>

To check discrete stability before stepping through time, we decompose grid functions into
Fourier modes (or discrete sine eigenmodes) and track their per-step growth factor, while
checking geometric compatibility of physical and numerical characteristics.

#definition("Von Neumann amplification factor and CFL condition")[
  Substituting a discrete plane wave $u_j^n = e^(i j theta)$ ($theta in [-pi, pi]$) into a
  constant-coefficient linear scheme $u^(n+1) = G_h u^n$ on a periodic or infinite grid
  produces $u_j^(n+1) = g(theta) e^(i j theta)$, where $g(theta)$ is the *amplification
  factor*. The *von Neumann stability condition* requires a constant $C >= 0$ independent
  of $theta$ and $k$ (for sufficiently small $k$) such that
  $
    exists C >= 0, exists k_0 > 0, forall k in (0, k_0], forall theta in [-pi, pi], quad abs(g(theta)) <= 1 + C k
  $
  (and $abs(g(theta)) <= 1$ for non-growing dissipative schemes).

  For hyperbolic equations such as $u_t + c u_x = 0$, the *Courant--Friedrichs--Lewy (CFL)
  condition* states a necessary requirement for convergence: as $h, k -> 0$, the
  numerical *domain of dependence* of $(x_j, t_n)$ (determined by the stencil width)
  must contain the physical domain of dependence (the characteristic foot $x_j - c t_n$);
  for a nearest-neighbor explicit stencil, this requires the Courant number $abs(c k / h) <= 1$.
] <na-def-von-neumann-cfl>

Now consider the 1D heat equation $u_t = kappa u_(x x)$ on $0 < x < L$, with $kappa > 0$
and homogeneous Dirichlet boundary values $u(0, t) = u(L, t) = 0$. Centered differences
in space and forward Euler in time yield the *FTCS scheme*
$
  u_j^(n+1) = u_j^n + mu (u_(j-1)^n - 2 u_j^n + u_(j+1)^n), quad mu = (kappa k) / h^2.
$

#proposition("FTCS consistency and stability")[
  On the homogeneous Dirichlet grid $x_j = j h$ ($j = 1, dots.c, M$, $h = L/(M + 1)$),
  equip interior grid vectors $v in RR^M$ with the scaled discrete $L^2$ norm
  $norm(v)_(2,h) := (h sum_(j=1)^M abs(v_j)^2)^(1/2) = sqrt(h) norm(v)_2$. For exact
  solutions $u in C^(2,4)([0, L] times [0, T])$, the FTCS heat scheme has local truncation
  error $norm(tau_n)_(2,h) <= C (k + h^2)$ uniformly for $(n + 1) k <= T$ as $h, k -> 0$ (with
  $C$ independent of $h, k$). Its Fourier amplification factor is
  $g(theta) = 1 - 4 mu sin^2(theta/2)$, so $abs(g(theta)) <= 1$ for all $theta$ holds if
  and only if $0 <= mu <= 1/2$, and on the Dirichlet grid the exact same bound
  $0 <= mu <= 1/2$ guarantees $norm(G_h)_(2,h) = norm(G_h)_2 <= 1$.
] <na-prop-ftcs>

*Proof strategy.* Expand $u(x_j, t_n + k)$ and $u(x_j plus.minus h, t_n)$ via Taylor's
theorem to cancel $u_t - kappa u_(x x)$ and identify the $O(k + h^2)$ remainder. For
stability, evaluate the second difference on $e^(i j theta)$ and use the discrete sine
eigenbasis $s_j^((m)) = sin(m pi x_j / L)$ of the symmetric Dirichlet matrix $G_h$.

#proof[
  At each interior node $(x_j, t_n)$ with $(n + 1) k <= T$ (so $[t_n, t_n + k] subset.eq [0, T]$), Taylor's theorem gives
  $u(x_j, t_n + k) = u(x_j, t_n) + k u_t (x_j, t_n) + (k^2/2) u_(t t)(x_j, tilde(t)_n)$
  and
  $
    u(x_j - h, t_n) - 2 u(x_j, t_n) + u(x_j + h, t_n) #pdf-math-align = h^2 u_(x x)(x_j, t_n) #pdf-math-break
    #pdf-math-align + h^4 / 24 (u_(x x x x)(xi_j^-, t_n) + u_(x x x x)(xi_j^+, t_n)),
  $
  for intermediate points $tilde(t)_n in [t_n, t_n + k]$ and
  $xi_j^(plus.minus) in [x_j - h, x_j + h]$. Since $u_t = kappa u_(x x)$ and the
  homogeneous boundary data $u(0, t) = u(L, t) = 0$ match the discrete boundary values,
  the $j$-th component of $tau_n = (U^(n+1) - G_h U^n)/k$ satisfies
  $
    abs((tau_n)_j) <= k/2 norm(u_(t t))_infinity + (kappa h^2)/12 norm(u_(x x x x))_infinity <= C_0 (k + h^2)
  $
  uniformly for $1 <= j <= M$ and $(n + 1) k <= T$. Using $M h < (M + 1) h = L$, the scaled
  grid norm gives the mesh-independent bound
  $
    norm(tau_n)_(2,h) = (h sum_(j=1)^M abs((tau_n)_j)^2)^(1/2) <= sqrt(M h) C_0 (k + h^2) <= sqrt(L) C_0 (k + h^2).
  $

  Substituting $u_j^n = e^(i j theta)$ gives
  $
    e^(i(j-1)theta) - 2 e^(i j theta) + e^(i(j+1)theta) = (e^(-i theta) - 2 + e^(i theta)) e^(i j theta) = -4 sin^2(theta/2) e^(i j theta),
  $
  so $g(theta) = 1 - 4 mu sin^2(theta/2)$. Since $mu >= 0$ and $0 <= sin^2(theta/2) <= 1$
  (attaining $1$ at $theta = pi$), we have $-1 <= g(theta) <= 1$ for all $theta$ if and
  only if $1 - 4 mu >= -1$, i.e., $0 <= mu <= 1/2$. On the Dirichlet grid, the $M$
  orthogonal sine vectors $v^((m))_j = sin(m j pi / (M + 1))$ ($m = 1, dots.c, M$)
  vanish at $j = 0, M + 1$ and satisfy
  $
    G_h v^((m)) = (1 - 4 mu sin^2((m pi) / (2(M + 1)))) v^((m)).
  $
  Because $norm(v)_(2,h) = sqrt(h) norm(v)_2$ scales every grid vector by the same factor
  $sqrt(h)$ at fixed $h$, the induced operator norm equals the Euclidean induced norm;
  since $G_h$ is symmetric,
  $
    norm(G_h)_(2,h) = norm(G_h)_2 = rho(G_h) = max_m abs(1 - 4 mu sin^2((m pi) / (2(M + 1)))) <= 1
  $
  whenever $0 <= mu <= 1/2$.
]

For a step chosen at a fixed positive fraction of the limit $k = h^2 / (2 kappa)$,
the scheme takes $Theta(h^(-2))$ time steps on a fixed interval and $Theta(h^(-3))$
work in 1D (halving $h$ multiplies the leading work by $8$). Smaller time steps cost more.
Implicit time stepping such as Backward Euler or Crank--Nicolson removes the $mu <= 1/2$ restriction at the
cost of solving a tridiagonal linear system per time step.

#figure(
  lq.diagram(
    width: 9.5cm,
    height: 5cm,
    title: [FTCS signed Fourier amplification],
    xlim: (0, calc.pi),
    ylim: (-2.25, 1.2),
    xscale: "linear",
    yscale: "linear",
    xlabel: [Wave number $theta$],
    ylabel: [Signed amplification $g(theta)$],
    legend: (position: left + horizon, dx: 100%),
    lq.line(
      (0, 1),
      (calc.pi, 1),
      stroke: (paint: na-ftcs-reference-color, thickness: 0.8pt, dash: "dotted"),
      label: [$g=1$ reference],
    ),
    lq.line(
      (0, -1),
      (calc.pi, -1),
      stroke: (paint: na-ftcs-reference-color, thickness: 0.8pt, dash: "dotted"),
      label: [$g=-1$ reference],
    ),
    lq.plot(
      na-ftcs-theta,
      na-ftcs-g-quarter,
      mark: none,
      stroke: (paint: na-ftcs-quarter-color, thickness: 1.2pt),
      label: [$mu=1/4$],
    ),
    lq.plot(
      na-ftcs-theta,
      na-ftcs-g-half,
      mark: none,
      stroke: (paint: na-ftcs-half-color, thickness: 1.2pt),
      label: [$mu=1/2$],
    ),
    lq.plot(
      na-ftcs-theta,
      na-ftcs-g-three-quarter,
      mark: none,
      stroke: (paint: na-ftcs-three-quarter-color, thickness: 1.2pt),
      label: [$mu=3/4$],
    ),
    lq.scatter(
      (calc.pi,),
      (-2,),
      size: (16,),
      color: na-ftcs-three-quarter-color,
      label: [$mu=3/4$: $g(pi)=-2$],
    ),
  ),
  caption: [Signed amplification $g(theta)=1-4 mu sin^2(theta/2)$ for $0<=theta<=pi$ in the periodic/infinite-grid Fourier model. Horizontal guides mark $g=plus.minus 1$. At $mu=3/4$, the endpoint is $g(pi)=-2$, outside the stability band and marked explicitly. Both axes are linear.],
  kind: "plot",
  supplement: [Plot],
  placement: none,
) <na-ftcs-amplification-curve>

#example("The unstable high-frequency mode")[
  On an infinite grid or an even periodic grid, the alternating mode $u_j = (-1)^j$
  has $theta = pi$ and $sin^2(theta/2) = 1$, giving amplification factor $1 - 4 mu$. At
  $mu = 3/4$ the factor is $-2$, so this mode changes sign and doubles in amplitude every
  step. Refining $h, k -> 0$ with fixed $mu = 3/4$ keeps $k$ proportional to $h^2$---so
  the scheme stays consistent---yet such high-frequency errors grow as $2^n$. On a
  finite homogeneous Dirichlet grid, the highest admissible sine mode instead has
  $theta = M pi / (M + 1)$ and its factor tends to $-2$ under refinement.
] <na-ex-ftcs-unstable>

#example("One exactly checkable heat step")[
  With three interior cells, zero boundary values, initial vector $(1, 0, 0)$, and
  $mu = 1/4$ (inside the stability band $mu <= 1/2$), one FTCS step yields
  $(1/2, 1/4, 0)$. This rational update is verified by the companion script; checking a
  single step confirms the discrete stencil, not uniform stability across mesh sizes.
] <na-ex-ftcs>

#theorem("Lax equivalence principle, scoped form")[
  For a consistent finite-difference approximation to a well-posed linear initial-value
  problem, under the standard uniform-grid, norm, and boundary compatibility hypotheses,
  uniform stability for sufficiently fine admissible meshes (@na-def-fd-scheme) is
  equivalent to convergence on $[0, T]$ for every family of initial grid data that
  approximates the exact initial data as the mesh is refined:
  $
    &(exists C_T, h_0, k_0 > 0, forall (h, k) "admissible", forall n >= 0, \
    &quad (h <= h_0 and k <= k_0 and n k <= T ==> norm(G_h^n) <= C_T)) \
    &quad <==> (norm(U^0 - u^0) -> 0 ==> max_(n k <= T) norm(U^n - u^n) -> 0 "as" h, k -> 0).
  $
] <na-thm-lax>

#proof-sketch[
  Write the heat scheme as $u^(n+1) = G_h u^n$, let $U^n$ be the exact solution sampled on
  the grid, and set $e^n = U^n - u^n$ and $tau_n = (U^(n+1) - G_h U^n)/k$. Then
  $
    e^(n+1) = G_h e^n + k tau_n, quad e^n = G_h^n e^0 + sum_(j=0)^(n-1) G_h^(n-1-j) (k tau_j).
  $
  Measuring grid vectors in the scaled discrete $L^2$ norm $norm(dot)_(2,h)$ of
  @na-prop-ftcs, for $0 <= mu <= 1/2$ we have $norm(G_h^j)_(2,h) <= norm(G_h)_(2,h)^j <= 1$
  and the mesh-independent consistency bound $norm(tau_j)_(2,h) <= C (k + h^2)$ for
  $(j + 1) k <= T$ (covering every index $0 <= j <= n - 1$ whenever $n k <= T$). With exact initial data ($e^0 = 0$), for every $n$ satisfying $n k <= T$,
  $
    norm(e^n)_(2,h) <= sum_(j=0)^(n-1) k norm(tau_j)_(2,h) <= (n k) C (k + h^2) <= T C (k + h^2),
  $
  whence $max_(n k <= T) norm(e^n)_(2,h) <= T C (k + h^2) = O(k + h^2)$.
  This proves the stability-plus-consistency implication cleanly in $norm(dot)_(2,h)$ for
  any uniformly stable
  scheme. The converse necessity direction (showing divergence if uniform stability fails,
  via the uniform boundedness principle) is omitted and developed in LeVeque [L].
]

Every hypothesis in @na-thm-lax is load-bearing: consistency and uniform stability as
$h, k -> 0$ must hold in the same discrete norm, boundary discretizations must be
compatible, and the continuous problem must be well-posed. Because @na-thm-lax governs
linear time-dependent initial-value schemes, steady elliptic boundary-value problems use
a variational error theory instead.

== Finite elements and weak error estimates

Steady elliptic PDEs such as Poisson's equation $-Delta u = f$ are reformulated weakly in
a Hilbert space $V$ rather than pointwise on a grid.

#recall("Weak Poisson problem and Lax\u{2013}Milgram")[
  For homogeneous Dirichlet Poisson on a bounded Lipschitz domain $Omega subset RR^d$ and
  $f in L^2(Omega)$, Part VIII, Chapter 4
  (#part-ref(<de-pde-sobolev-definition>, [Sobolev-space definition]),
  #part-ref(<de-pde-thm-poincare>, [Poincar#("\u{00E9}") estimate]),
  #part-ref(<de-pde-thm-lax-milgram>, [Lax--Milgram theorem]), and
#part-ref(<de-pde-thm-weak-poisson>, [weak Poisson well-posedness])) sets
$V = H_0^1(Omega)$ with
$
  a(u, v) = integral_Omega nabla u dot nabla v dif x, quad l(v) = integral_Omega f v dif x,
$
yielding a unique weak solution $u in V$ satisfying $a(u, v) = l(v)$ for all $v in V$.
]

#definition("Conforming Galerkin discretization and P1 finite elements")[
  Given a Hilbert space $V$, a continuous coercive bilinear form $a : V times V -> RR$ and
  a bounded functional $l in V^*$, where $a$ satisfies
  $
    exists M > 0, forall w, v in V, &quad abs(a(w, v)) <= M norm(w)_V norm(v)_V, \
    exists alpha > 0, forall v in V, &quad a(v, v) >= alpha norm(v)_V^2,
  $
  a *conforming Galerkin method* selects a finite-dimensional subspace $V_h subset.eq V$
  and seeks $u_h in V_h$ solving
  $
    u_h in V_h quad and quad forall v_h in V_h, quad a(u_h, v_h) = l(v_h).
  $
  A *P1 finite-element space* constructs $V_h$ from continuous piecewise-linear
  functions vanishing on $partial Omega$ over a simplicial mesh; expanding
  $u_h = sum_(j=1)^N c_j phi_j$ in a local hat basis reduces the variational equation to
  the linear system $K c = F$ with stiffness matrix $K_(i j) = a(phi_j, phi_i)$ and
  load vector $F_i = l(phi_i)$.
] <na-def-galerkin-fem>

Because $V_h subset.eq V$ inherits the exact same constants $M$ and $alpha$,
#part-ref(<de-pde-thm-lax-milgram>, [Part VIII, Chapter 4's Lax--Milgram theorem])
applies verbatim on $V_h$ to guarantee unique solvability of $u_h$. Moreover, local
support of the hat basis keeps $K$ sparse ($O(1)$ nonzeros per row on shape-regular
meshes), and when $a$ is symmetric and coercive, $K$ is SPD---admitting Cholesky or CG
(Chapters 6--7).

#example("1D P1 finite-element stiffness matrix by hand")[
  Partition $[0, L]$ uniformly with $h = L / (N + 1)$ and interior nodes $x_j = j h$
  ($j = 1, dots.c, N$). The piecewise-linear hat function $phi_j$ equals $1$ at $x_j$,
  $0$ outside $(x_(j-1), x_(j+1))$, and varies linearly with slope $plus.minus 1/h$ on
  each adjacent cell. Computing $K_(i j) = integral_0^L phi'_i (x) phi'_j (x) dif x$ gives
  $
    K_(j j) = integral_(x_(j-1))^(x_(j+1)) 1/h^2 dif x = 2/h, quad K_(j, j+1) = integral_(x_j)^(x_(j+1)) (-1/h^2) dif x = -1/h,
  $
  and $K_(i j) = 0$ for $abs(i - j) >= 2$. Thus $K = 1/h op("tridiag")(-1, 2, -1)$ is
  SPD with $O(N)$ nonzeros and matches the centered second-difference stencil up to the
  cell scaling factor $h$.
] <na-ex-fem-1d>

#theorem("C\u{00E9}a's quasi-optimality estimate")[
  If $a$ is bounded with constant $M$ and coercive with constant $alpha > 0$ on $V$, and
  $u_h in V_h$ is the conforming Galerkin solution (@na-def-galerkin-fem), then
  $
    norm(u - u_h)_V <= (M / alpha) inf_(v_h in V_h) norm(u - v_h)_V.
  $
] <na-thm-cea>

*Proof strategy.* Subtract the discrete weak form from the continuous one to obtain
Galerkin orthogonality $a(u - u_h, v_h) = 0$ for all $v_h in V_h$. Because conformity
places $u_h - v_h in V_h$, replace $a(u - u_h, u - u_h)$ with $a(u - u_h, u - v_h)$
inside the coercivity lower bound and apply boundedness of $a$.

#proof[
  Since $V_h subset.eq V$, testing $a(u, v_h) = l(v_h)$ and $a(u_h, v_h) = l(v_h)$ for
  any $v_h in V_h$ and subtracting yields *Galerkin orthogonality*:
  $
    a(u - u_h, v_h) = 0 quad "for all" v_h in V_h.
  $
  If $u = u_h$ the bound holds trivially. Otherwise, for any $v_h in V_h$, conformity
  gives $u_h - v_h in V_h$, so $a(u - u_h, u_h - v_h) = 0$. Applying coercivity and
  boundedness gives
  $
    alpha norm(u - u_h)_V^2 &<= a(u - u_h, u - u_h) \
                            &= a(u - u_h, u - v_h) + a(u - u_h, v_h - u_h) \
                            &= a(u - u_h, u - v_h) <= M norm(u - u_h)_V norm(u - v_h)_V.
  $
  Dividing both sides by $alpha norm(u - u_h)_V > 0$ and taking the infimum over
  $v_h in V_h$ yields the quasi-optimality bound.
]

@na-thm-cea reduces finite-element discretization error to *best approximation* in
$V_h$ (when $a$ is symmetric and we equip $V$ with the energy norm, $M = alpha = 1$ and
$u_h$ *is* the orthogonal projection!). On shape-regular meshes as diameter $h -> 0$, P1
elements yield $O(h)$ error in $H^1$ whenever $u in H^2(Omega)$; achieving $O(h^2)$ in
$L^2$ requires additional elliptic regularity (Ern and Guermond [EG]), and nonconvex
corners or rough coefficients reduce both rates.

== Error accounting and reproducibility

In any PDE computation, the total discrepancy between physical truth and computed output
combines several distinct mechanisms that cannot compensate for one another.

#definition("Compatible error decomposition")[
  Suppose $u_"model"$ is the exact PDE solution for modeled data, $u_"disc"$ is the
  exact solution of the space-time discrete problem, and $hat(u)_"alg"$ is the computed
  finite-precision iterate. Measured in a common norm $norm(dot)$, the triangle
  inequality yields the *error budget*
  $
    norm(u_"true" - hat(u)_"alg") <= &norm(u_"true" - u_"model") + norm(u_"model" - u_"disc") \
                                   &+ norm(u_"disc" - hat(u)_"alg"),
  $
  separating modeling/data uncertainty, spatial--temporal discretization error, and
  algebraic-solve plus rounding error.
] <na-def-error-budget>

This decomposition becomes a rigorous bound only when every term is estimated in
compatible norms and linked by proved theorems: for example, in finite elements, an
approximate linear solve $hat(u)_h$ requires stopping tolerance well below the $O(h)$
discretization error (@na-prop-residual plus @na-thm-cea), while reproducing a run
requires recording mesh, time step, boundary rules, solver tolerance, and precision.

#remark("Do not over-read convergence plots")[
  A log-log error slope near $p$ over a few meshes is consistent with order $p$ on that
  instance, not a proof of an asymptotic $h -> 0$ theorem: pre-asymptotic mesh sizes,
  boundary layers, cancellation, an algebraic-solver tolerance floor, or $O(u)$ roundoff
  can distort or flatten the slope. Confirming a convergence rate requires checking both
  the theoretical regularity and stability hypotheses and the numerical refinement.
]

Returning to our opening question, @na-prop-ftcs and @na-thm-lax explain why mesh
  refinement can fail without uniform stability (the standard sufficient heat FTCS bound is $mu <= 1/2$), while
@na-thm-cea and @na-def-error-budget show how variational conformity converts PDE
approximation into best-approximation bounds plus controlled algebraic solves.

#key-idea[
  A PDE error guarantee requires consistency, uniform stability in the same discrete
  norm (@na-thm-lax), variational best-approximation control (@na-thm-cea), and an
  algebraic stopping criterion matched to the discretization tolerance (@na-def-error-budget).
]

#reference-note[
  Finite-difference consistency, von Neumann amplification, CFL, and Lax equivalence
  follow LeVeque [L]; finite-element spaces, C#("\u{00E9}")a's lemma, and regularity-dependent $L^2$
  estimates follow Ern and Guermond [EG]; see `textbook/part13/SOURCES.md`.
  Proofs of @na-prop-ftcs and @na-thm-cea are complete here; @na-thm-lax gives the
  complete sufficiency proof for uniformly stable linear schemes and cites [L] for the
  abstract necessity direction. For mixed and vector PDEs (Maxwell, Darcy, Stokes), see
  #note-ref(<p13-note-feec>, [Part XIII Extended Note 2 on Finite Element Exterior Calculus])
  for the role of compatible discrete complexes and bounded cochain projections.
]

== Exercises

#exercise("9.1 * \u{2014} FTCS stability")[
  Derive the Fourier amplification factor for the heat scheme and show that $0<=mu<=1/2$ keeps its magnitude at most one for every wave number. What happens at $mu=3/4$ to the alternating mode?
] <na-ex-9-1>

#exercise("9.2 \u{2014} C\u{00E9}a's estimate")[
  Identify where coercivity and boundedness enter the proof of C#("\u{00E9}")a's estimate. If $M=alpha$, what does the estimate say about the finite-element solution compared with the best approximation in $V_h$?
] <na-ex-9-2>

#exercise("9.3 \u{2014} Error budget")[
  A PDE run has spatial error estimate $2e-3$, temporal estimate $4e-4$, algebraic residual indicator $1e-8$, and measurement uncertainty $3e-3$. Which term dominates the stated error budget? What extra information is needed before asserting a rigorous total bound?
] <na-ex-9-3>

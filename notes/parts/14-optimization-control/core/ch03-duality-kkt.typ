#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note, prerequisites, recall
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "@preview/cetz:0.5.3"
#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/tables.typ": guide-table

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.25fr, 1.9fr, 1.05fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Lagrangian Duality and KKT Conditions <oc-unit-duality-kkt>

Chapter 2 characterized constrained convex minima by the normal-cone inclusion $-nabla f(x^*) in N_(C)(x^*)$, which
requires testing $nabla f(x^*)^T (y - x^*) >= 0$ against every feasible point $y in C$. When $C$ is carved out by
inequalities $g_(i)(x) <= 0$ and equalities $h_(j)(x) = 0$, we expect $N_(C)(x^*)$ to be generated algebraically by the
gradients of active constraints---reducing infinitely many feasible comparisons to a finite system of equations.

Yet two concrete failures show why naive multiplier rules misfire. First, minimize $f(x) = x$ subject to
$g(x) = x^2 <= 0$: the sole feasible point $x^* = 0$ is trivially optimal, yet $f'(0) = 1$ and $g'(0) = 0$, so
*no* multiplier $lambda$ solves $1 + lambda g'(0) = 0$. Second, on nonconvex problems such as minimizing $x$
subject to $x^3 - x = 0$, a Lagrangian lower bound can collapse to $-infinity$ far below the true optimum $p^* = -1$.
Separating algebraic lower bounds (duality) from geometric normal-cone representation (constraint qualifications)
explains exactly when multipliers exist, when they are zero-gap certificates, and when they express boundary
sensitivity.

#prerequisites[
  - *Part XIV Chs. 1--2:* Carath#("\u{00E9}")odory's theorem (@oc-u1-thm-caratheodory), strict hyperplane separation and
    supporting hyperplanes (@oc-u1-thm-separation, @oc-u1-thm-supporting-hyperplane), first-order convex
    characterization (@oc-u1-thm-first-order), and tangent/normal-cone optimality (@oc-u2-thm-tangent-necessary,
    @oc-u2-thm-normal-cone).
  - *Linear algebra (Part IV):* Linear independence, subspaces, and matrix rank (#part-ref(<co3-thm-rank-nullity>,
    [Part IV, Chapter 3])).
  - *Multivariable calculus (Part VI):* Fr#("\u{00E9}")chet differentiation, Jacobians, and the implicit function theorem
    (#part-ref(<ra-u03-sec-multivariable>, [Part VI, Chapter 3 multivariable calculus]) and #part-ref(<ra-u03-thm-ift>, [the
    implicit function theorem])).
  - *Informal intuition (for motivation only):* Balancing normal forces against a smooth constraint wall or pricing
    scarce resources motivates multipliers; formal proofs rely on convex separation and the implicit function theorem.
]

#reading-guide((
  ([Lagrangian, dual function, and weak duality], [Boyd--Vandenberghe #link(<oc-ref-1>)[[1, #("\u{00A7}")5.1]]], [@oc-u3-thm-weak-duality]),
  ([KKT conditions and convex sufficiency], [Boyd--Vandenberghe #link(<oc-ref-1>)[[1, #("\u{00A7}")5.5]]], [@oc-u3-thm-kkt-sufficiency]),
  ([Slater's condition and strong duality], [Boyd--Vandenberghe #link(<oc-ref-1>)[[1, #("\u{00A7}")#("\u{00A7}")5.2--5.3]]], [@oc-u3-thm-slater]),
  ([LICQ, MFCQ, and sensitivity], [Boyd--Vandenberghe #link(<oc-ref-1>)[[1, #("\u{00A7}")#("\u{00A7}")5.5--5.6]]], [@oc-u3-thm-kkt-necessity-cq]),
))

== The Lagrangian and Weak Duality <oc-u3-sec-weak-duality>

Instead of enforcing hard constraints $g_(i)(x) <= 0$ and $h_(j)(x) = 0$ rigidly, we penalize violations linearly by
weights $lambda_i >= 0$ and $nu_j in RR$ and minimize the resulting unconstrained penalty over the domain.

#definition("Primal, Lagrangian, and dual function")[
  Consider the primal problem on a domain $cal(D) subset.eq RR^n$:
  $
    p^* = inf_(x in cal(D)) f(x) quad "subject to" quad g_(i)(x) <= 0 (i = 1, dots, m), quad h_(j)(x) = 0 (j = 1, dots, r).
  $
  Its _Lagrangian_ is $L : cal(D) times RR_+^m times RR^r -> RR$,
  $
    L(x, lambda, nu) = f(x) + sum_(i=1)^m lambda_i g_(i)(x) + sum_(j=1)^r nu_j h_(j)(x),
  $
  with $lambda >= 0$ and $nu$ unrestricted. The _Lagrange dual function_ is $q(lambda, nu) = inf_(x in cal(D)) L(x, lambda, nu)$
  (taking values in $[-infinity, +infinity)$), and the _Lagrange dual problem_ is
  $
    d^* = sup_(lambda >= 0, nu in RR^r) q(lambda, nu).
  $
] <oc-u3-def-dual>

Look closely at each clause of @oc-u3-def-dual. Restricting $lambda >= 0$ ensures $lambda_i g_(i)(x) <= 0$ whenever $x$
is primal-feasible ($g_(i)(x) <= 0$), whereas $h_(j)(x) = 0$ vanishes regardless of the sign of $nu_j$, so $nu$ stays
unrestricted. Because the infimum defining $q(lambda, nu)$ runs over *all* $x in cal(D)$ without enforcing the
constraints, $q(lambda, nu)$ can equal $-infinity$ when $L(dot, lambda, nu)$ is unbounded below. Whenever $q$ is
finite, however, it provides a guaranteed lower bound on $p^*$.

#example("Dual functions: finite attainment versus a nonzero duality gap")[
  - *Bounded dual and exact match:* Minimize $f(x) = x^2$ on $cal(D) = RR$ subject to $g(x) = 1 - x <= 0$. Here
    $p^* = 1$ at $x^* = 1$. For $lambda >= 0$, $L(x, lambda) = x^2 + lambda(1 - x)$ minimizes at $x = lambda/2$,
    giving $q(lambda) = lambda - lambda^2/4$. Maximizing over $lambda >= 0$ yields $d^* = q(2) = 1 = p^*$.
  - *Nonzero duality gap for a nonconvex polynomial:* Minimize $f(x) = x^4 - 2x^2 + 3x$ on $cal(D) = RR$ subject to
    $g(x) = 1/2 - x <= 0$ ($x >= 1/2$). Since $4x^3 - 4x >= -8/(3 sqrt(3)) > -3$ for all $x >= 0$, we have
    $f'(x) > 0$ on $[1/2, infinity)$, so $x^* = 1/2$ and $p^* = f(1/2) = 17/16$. Yet
    $L(x, lambda) = x^4 - 2x^2 + (3 - lambda)x + lambda/2$. At $lambda = 3$, $L(x, 3) = (x^2 - 1)^2 + 1/2 >= 1/2$
    (attained at $x = plus.minus 1$), giving $q(3) = 1/2$. For any $lambda >= 0$,
    $q(lambda) <= (1/4) L(-1, lambda) + (3/4) L(1, lambda) = 1/2$. Hence $d^* = 1/2 < 17/16 = p^*$, leaving a strict
    gap of $9/16$ even though $x = 1$ is strictly feasible.
] <oc-u3-ex-duality-gap>

#theorem("Weak duality")[
  For every $x in cal(D)$, $lambda in RR_+^m$, and $nu in RR^r$,
  $
    ((forall i, thin g_(i)(x) <= 0) and (forall j, thin h_(j)(x) = 0)) \
    quad ==> quad q(lambda, nu) <= d^* <= p^* <= f(x),
  $
  with extended-real values ordered as usual.
] <oc-u3-thm-weak-duality>

#proof[
  For any primal-feasible $x$ and $lambda >= 0$, we have $g_(i)(x) <= 0$ and $h_(j)(x) = 0$, so $lambda_i g_(i)(x) <= 0$
  and $nu_j h_(j)(x) = 0$. Therefore $q(lambda, nu) <= L(x, lambda, nu) <= f(x)$. Taking the infimum over
  primal-feasible $x$ gives $q(lambda, nu) <= p^*$; taking the supremum over $lambda >= 0, nu in RR^r$ yields
  $d^* <= p^*$.
]

Notice that @oc-u3-thm-weak-duality requires neither convexity nor differentiability: every dual-feasible pair
certifies a valid lower bound on $p^*$, and matching $q(lambda, nu) = f(x)$ immediately proves global optimality of
both $x$ and $(lambda, nu)$. Moreover, the dual problem is always structurally convex.

#proposition("Concavity of the dual function")[
  The Lagrange dual function $q(lambda, nu) = inf_(x in cal(D)) L(x, lambda, nu)$ is concave in $(lambda, nu)$ on
  ${(lambda, nu) : lambda >= 0, q(lambda, nu) > -infinity}$, regardless of whether $f, g_i, h_j$ are convex.
] <oc-u3-prop-dual-concave>

#proof[
  For each fixed $x in cal(D)$, $(lambda, nu) |-> L(x, lambda, nu)$ is affine. Fix two dual points $z_1 = (lambda_1, nu_1)$
  and $z_2 = (lambda_2, nu_2)$ where $q(z_1), q(z_2) > -infinity$, and $0 <= t <= 1$. For every $x in cal(D)$,
  $
    L(x, (1 - t) z_1 + t z_2) = (1 - t) L(x, z_1) + t L(x, z_2) >= (1 - t) q(z_1) + t q(z_2).
  $
  Taking the infimum over $x in cal(D)$ gives $q((1 - t) z_1 + t z_2) >= (1 - t) q(z_1) + t q(z_2)$.
]

== KKT Conditions <oc-u3-sec-kkt>

When strong duality ($d^* = p^*$) holds at an attained primal optimum $x^*$ and dual optimum $(lambda^*, nu^*)$,
sandwiching $L(x^*, lambda^*, nu^*)$ between $q(lambda^*, nu^*)$ and $f(x^*)$ forces every inequality in the weak
duality proof to be an equality. Under differentiability, those equalities become the KKT system.

#definition("KKT system")[
  For differentiable $f, g_i, h_j$ on an open domain, a triple $(x^*, lambda^*, nu^*) in RR^n times RR^m times RR^r$
  satisfies the _Karush--Kuhn--Tucker (KKT) conditions_ if
  + *Primal feasibility:* $forall i in {1, dots, m}, thin g_(i)(x^*) <= 0$ and $forall j in {1, dots, r}, thin h_(j)(x^*) = 0$;
  + *Dual feasibility:* $forall i in {1, dots, m}, thin lambda_i^* >= 0$;
  + *Stationarity:*
    $
      nabla f(x^*) + sum_(i=1)^m lambda_i^* nabla g_(i)(x^*) + sum_(j=1)^r nu_j^* nabla h_(j)(x^*) = 0;
    $
  + *Complementary slackness:* $forall i in {1, dots, m}, thin lambda_i^* g_(i)(x^*) = 0$.
] <oc-u3-def-kkt>

Geometrically, complementary slackness ensures that only *active* inequalities ($g_(i)(x^*) = 0$) can carry positive
multipliers ($lambda_i^* > 0$); an inactive constraint ($g_(i)(x^*) < 0$) forces $lambda_i^* = 0$. Stationarity then
places $-nabla f(x^*)$ inside the cone generated by active inequality gradients and the subspace spanned by
equality gradients. When the problem is convex, KKT alone guarantees global optimality without checking any
second derivatives.

#theorem("KKT sufficiency for a convex problem")[
  Suppose $f$ and every $g_i$ are convex and differentiable on an open convex domain $cal(D) subset.eq RR^n$, every
  $h_j$ is affine, and a triple $(x^*, lambda^*, nu^*)$ satisfies the KKT conditions. Then $x^*$ is a global
  minimizer of the primal problem, $(lambda^*, nu^*)$ maximizes the dual, and $d^* = p^*$.
] <oc-u3-thm-kkt-sufficiency>

#proof[
  Because $f$ and every $g_i$ are convex, $lambda_i^* >= 0$, and each $h_j$ is affine, the function
  $x |-> L(x, lambda^*, nu^*)$ is convex and differentiable on the open convex set $cal(D)$ (@oc-u1-prop-func-operations).
  KKT stationarity states $nabla_x L(x^*, lambda^*, nu^*) = 0$, so @oc-u1-prop-subgradient makes $x^*$ a global
  minimizer of $L(dot, lambda^*, nu^*)$ over $cal(D)$; hence $q(lambda^*, nu^*) = L(x^*, lambda^*, nu^*)$. By primal
  feasibility and complementary slackness, $L(x^*, lambda^*, nu^*) = f(x^*)$. Weak duality (@oc-u3-thm-weak-duality)
  now traps $f(x^*) = q(lambda^*, nu^*) <= d^* <= p^* <= f(x^*)$, proving global optimality of $x^*$, dual optimality
  of $(lambda^*, nu^*)$, and zero duality gap.
]

#example("A convex KKT system with one active and one inactive constraint")[
  Minimize $f(x_1, x_2) = (x_1 - 2)^2 + (x_2 - 2)^2$ subject to $g_1(x) = x_1 + x_2 - 2 <= 0$ and
  $g_2(x) = -x_1 <= 0$. Trying $g_1$ active and $g_2$ inactive ($lambda_2 = 0$) gives stationarity
  $(2(x_1 - 2), 2(x_2 - 2)) + lambda_1 (1, 1) = (0, 0)$, so $x_1 = x_2 = 2 - lambda_1/2$. Enforcing $x_1 + x_2 = 2$
  yields $x^* = (1, 1)$ and $lambda_1^* = 2 >= 0$. Both $g_1(1, 1) = 0$ and $g_2(1, 1) = -1 < 0$ hold, so
  $(x^*, lambda^*) = ((1, 1), (2, 0))$ satisfies KKT; by @oc-u3-thm-kkt-sufficiency, $(1, 1)$ is the global minimizer
  with optimal value $2$.
] <oc-u3-ex-2d-kkt>

Without convexity of the primal problem, the KKT equations are *not* sufficient even for local optimality:
consider minimizing $f(x) = -x^2$ subject to $g(x) = x - 1 <= 0$. At $x^* = 0$, $g(0) = -1 < 0$ and $f'(0) = 0$,
so $(x^*, lambda^*) = (0, 0)$ satisfies every KKT condition---yet $x^* = 0$ is a strict global *maximum* on $(-infinity, 1]$.

== Constraint Qualifications and Strong Duality <oc-u3-sec-cq>

Can a convex problem still fail strong duality, dual attainment, or KKT necessity? Yes---and understanding those
degenerate cases motivates both global convex regularity (Slater) and local differentiable regularity (LICQ/MFCQ).

#remark("Failure of KKT without regularity")[
  Minimize $f(x) = x$ subject to $g(x) = x^2 <= 0$. The problem is convex and the feasible set is the singleton
  ${0}$, so $x^* = 0$ is the unique global minimizer. Yet $g'(0) = 0$ and $f'(0) = 1$, so stationarity
  $1 + lambda g'(0) = 0$ fails for every $lambda >= 0$. Here the feasible set is nonempty and attained, yet no
  multiplier exists because the constraint gradient vanishes at the boundary.
] <oc-u3-rem-cq>

#example("Strong duality need not give an attained dual multiplier")[
  For the same feasible singleton $g(x) = x^2 <= 0$, take $f(x) = -x$. Then $p^* = 0$ at $x^* = 0$ with $f'(0) = -1$ and
  $p^* = 0$. For $lambda > 0$, $q(lambda) = inf_x (-x + lambda x^2) = -1 / (4 lambda)$; for $lambda = 0$,
  $q(0) = -infinity$. Thus $d^* = sup_(lambda >= 0) q(lambda) = 0 = p^*$ holds with zero duality gap, yet no finite
  multiplier $lambda >= 0$ attains $q(lambda) = 0$.
] <oc-u3-ex-dual-attainment>

Both pathologies disappear once the constraints admit a strictly feasible point inside the relative interior of
the domain.

#definition("Slater condition")[
  Consider a convex problem on a convex domain $cal(D) subset.eq RR^n$ with convex inequalities $g_i : cal(D) -> RR$
  and affine equalities $h_(j)(x) = a_j^T x - b_j = 0$. The _Slater condition_ holds if there exists a strictly
  feasible point inside $op("relint") cal(D)$ (the interior of $cal(D)$ inside its affine hull $op("aff") cal(D)$):
  $
    exists x^s in op("relint") cal(D), quad &(forall i in {1, dots, m}, thin g_(i)(x^s) < 0) and \
      &(forall j in {1, dots, r}, thin h_(j)(x^s) = 0).
  $
] <oc-u3-def-slater>

#theorem("Strong duality under Slater")[
  Suppose $cal(D) subset.eq RR^n$ is convex, $f$ and each $g_i$ are convex on $cal(D)$, each $h_j$ is affine, and
  Slater's condition (@oc-u3-def-slater) holds. If the primal optimal value $p^*$ is finite, then $d^* = p^*$ and
  the dual supremum is attained by some $(lambda^*, nu^*) in RR_+^m times RR^r$. Moreover, if $x^* in op("int") cal(D)$
  attains $p^*$ and $f, g_i$ are differentiable at $x^*$, then $(x^*, lambda^*, nu^*)$ satisfies the KKT conditions.
] <oc-u3-thm-slater>

*Proof strategy.* Map $x in cal(D)$ to all dominated constraint-objective triples $(u, w, t)$ with $g(x) <= u$,
$A x - b = w$, and $f(x) <= t$. This convex set has $(0, 0, p^*)$ on its boundary inside the subspace of attainable
equality perturbations; applying @oc-u1-thm-supporting-hyperplane gives a separating normal $(tilde(lambda), tilde(nu), mu)$
whose objective component $mu$ cannot vanish because of Slater's strict inequality point $x^s$. Dividing by $mu$
produces the optimal dual multipliers.

#proof[
  Write $h(x) = A x - b$ and let $V = op("aff") cal(D) - x^s$ be the subspace parallel to $op("aff") cal(D)$. Set
  $S = A(V) subset.eq RR^r$, the subspace of attainable equality values relative to $x^s$. Define
  $
    cal(A) = { (u, w, t) in RR^m times S times RR : exists x in cal(D), g(x) <= u, A x - b = w, f(x) <= t }.
  $
  Note $A x - b = A(x - x^s) in S$ for all $x in cal(D)$. Convexity of $cal(D), f, g$ and affinity of $A x - b$ make
  $cal(A)$ convex. Because $p^* = inf {f(x) : x in cal(D), g(x) <= 0, A x - b = 0}$ is finite, $(0, 0, p^*)$ lies in
  $overline(cal(A))$ while $(0, 0, s) in.not cal(A)$ for every $s < p^*$; hence $(0, 0, p^*) in op("bd") cal(A)$ inside
  the Euclidean space $RR^m times S times RR$.

  Applying the supporting hyperplane theorem (@oc-u1-thm-supporting-hyperplane) on $RR^m times S times RR$ (whose
  inner product restricts the standard inner product of $RR^m times RR^r times RR$) yields a nonzero vector
  $(tilde(lambda), tilde(nu), mu) in RR^m times S times RR$ such that
  $
    tilde(lambda)^T u + tilde(nu)^T w + mu t >= mu p^* quad ((u, w, t) in cal(A)).
  $
  Since $u_i$ and $t$ can be taken arbitrarily large while staying in $cal(A)$, we must have $tilde(lambda) >= 0$ and
  $mu >= 0$. Testing $(u, w, t) = (g(x), A x - b, f(x)) in cal(A)$ gives
  $
    tilde(lambda)^T g(x) + tilde(nu)^T (A x - b) + mu f(x) >= mu p^* quad (x in cal(D)).
  $
  We claim $mu > 0$. If $mu = 0$, setting $x = x^s$ yields $tilde(lambda)^T g(x^s) >= 0$, which forces $tilde(lambda) = 0$
  because $tilde(lambda) >= 0$ and $g_(i)(x^s) < 0$ for all $i$. Then $tilde(nu)^T A(x - x^s) >= 0$ for all $x in cal(D)$.
  Because $x^s in op("relint") cal(D)$, for any $v in V$ we have $x^s plus.minus delta v in cal(D)$ for small
  $delta > 0$, forcing $tilde(nu)^T A v = 0$ for all $v in V$. Since $tilde(nu) in S = A(V)$, writing $tilde(nu) = A v_0$
  gives $norm(tilde(nu))^2 = tilde(nu)^T A v_0 = 0$, so $tilde(nu) = 0$, contradicting $(tilde(lambda), tilde(nu), mu) != 0$.

  Therefore $mu > 0$. Setting $lambda^* = tilde(lambda) / mu >= 0$ and $nu^* = tilde(nu) / mu in RR^r$ yields
  $L(x, lambda^*, nu^*) >= p^*$ for all $x in cal(D)$, so $q(lambda^*, nu^*) >= p^*$. Combined with weak duality
  (@oc-u3-thm-weak-duality), $q(lambda^*, nu^*) = d^* = p^*$. Finally, if $x^* in op("int") cal(D)$ attains $p^*$, then
  $
    p^* = q(lambda^*, nu^*) <= L(x^*, lambda^*, nu^*) = f(x^*) + sum_(i=1)^m lambda_i^* g_(i)(x^*) <= f(x^*) = p^*,
  $
  forcing $lambda_i^* g_(i)(x^*) = 0$ for every $i$ and making $x^*$ minimize $x |-> L(x, lambda^*, nu^*)$ on $cal(D)$.
  When $f, g_i$ are differentiable at $x^* in op("int") cal(D)$, @oc-u2-thm-first-order-necessary yields
  $nabla_x L(x^*, lambda^*, nu^*) = 0$.
]

When the objective or constraints have kinks (such as $abs(x)$), strong duality still holds under Slater, and
minimizing $L(dot, lambda^*, nu^*)$ translates into a subdifferential inclusion.

#proposition("Nonsmooth KKT conditions under Slater")[
  In finite dimension, suppose $f, g_1, dots, g_m : RR^n -> RR$ are finite-valued convex functions, $h_j$ are
  affine, Slater's condition holds, and $x^*$ is an attained primal optimum. Then there exist multipliers
  $lambda^* in RR_+^m$ and $nu^* in RR^r$ satisfying primal feasibility, complementary slackness, and subdifferential stationarity:
  $
    exists lambda^* in RR_+^m, exists nu^* in RR^r, \
    forall i, thin (g_(i)(x^*) <= 0 and lambda_i^* g_(i)(x^*) = 0), quad forall j, thin h_(j)(x^*) = 0, \
    0 in partial f(x^*) + sum_(i=1)^m lambda_i^* partial g_(i)(x^*) + sum_(j=1)^r nu_j^* nabla h_(j)(x^*).
  $
] <oc-u3-prop-nonsmooth-kkt>

#proof-sketch[
  By @oc-u3-thm-slater, an optimal dual pair $(lambda^*, nu^*)$ achieves $q(lambda^*, nu^*) = p^* = f(x^*)$, which
  implies $lambda_i^* g_(i)(x^*) = 0$ and $0 in partial_x L(x^*, lambda^*, nu^*)$. Splitting the subdifferential of
  the sum $f + sum_i lambda_i^* g_i + sum_j nu_j^* h_j$ into the sum of individual subdifferentials uses the
  Moreau--Rockafellar subdifferential sum theorem (Rockafellar, *Convex Analysis*, #link(<oc-ref-10>)[[10, Theorem 23.8]]):
  for proper convex functions $phi_0, dots, phi_k : RR^n -> (-infinity, +infinity]$,
  $partial (sum_r phi_r)(x^*) = sum_r partial phi_r (x^*)$ holds whenever the relative interiors of their effective
  domains have a common point ($inter.big_r op("relint") op("dom") phi_r != emptyset$). Here every function has
  domain $RR^n$ (so the qualification holds trivially and every $partial g_(i)(x^*)$ is nonempty, giving
  $0 dot partial g_(i)(x^*) = {0}$); for extended-real-valued proper convex functions on a restricted convex
  domain $cal(D) = op("dom") f inter inter.big_i op("dom") g_i$, applying Rockafellar's sum rule to
  $f + sum_(lambda_i^* > 0) lambda_i^* g_i + sum_j nu_j^* h_j + iota_(cal(D))$ (summing only over constraints
  with strictly positive multipliers $lambda_i^* > 0$, since an inactive constraint with $lambda_i^* = 0$ may
  have empty subdifferential at a boundary point of $cal(D)$) yields
  $0 in partial f(x^*) + sum_(lambda_i^* > 0) lambda_i^* partial g_(i)(x^*) + sum_j nu_j^* nabla h_(j)(x^*) + N_(cal(D))(x^*)$
  provided $op("relint") op("dom") f inter inter.big_(i=1)^m op("relint") op("dom") g_i != emptyset$.
]

#example("A convex optimum with an exact dual certificate")[
  Minimize $f(x) = (x - 2)^2$ subject to $x >= 3$, written $g(x) = 3 - x <= 0$. Feasibility forces $x^* = 3$ with
  value $p^* = 1$. Stationarity $2(x - 2) - lambda = 0$ gives $lambda^* = 2$; complementary slackness holds since
  $g(3) = 0$. The dual function is
  $
    q(lambda) = inf_x ((x - 2)^2 + lambda (3 - x)) = lambda - lambda^2 / 4 quad (lambda >= 0),
  $
  whose maximum occurs at $lambda^* = 2$ with $q(2) = 1 = p^*$. The strict point $x^s = 4$ ($g(4) = -1 < 0$)
  verifies Slater's condition.
] <oc-u3-ex-one-dimensional>

== Local Regularity: LICQ and MFCQ <oc-u3-sec-licq-mfcq>

Slater's condition is global and requires convexity. What guarantees that KKT conditions still hold at a local
minimizer of a general smooth *nonconvex* problem? Notice from @oc-u3-rem-cq ($x^2 <= 0$) that regularity depends on
the algebraic gradients of the *active* constraints at $x^*$: writing the same singleton ${0}$ as $x = 0$ makes
the constraint gradient $1 != 0$ and restores KKT.

#definition("Active set, LICQ, and MFCQ")[
  Let $f, g_1, dots, g_m, h_1, dots, h_r$ be continuously differentiable near a feasible point $x^*$, and let
  $I(x^*) = { i in {1, dots, m} : g_(i)(x^*) = 0 }$ be the _active inequality set_.
  + *Linear independence constraint qualification (LICQ):* The active inequality gradients $(nabla g_(i)(x^*))_(i in I(x^*))$
    together with the equality gradients $(nabla h_(j)(x^*))_(j=1)^r$ are linearly independent:
    $
      forall alpha in RR^(I(x^*)), forall beta in RR^r, \
      quad sum_(i in I(x^*)) alpha_i nabla g_(i)(x^*) + sum_(j=1)^r beta_j nabla h_(j)(x^*) = 0 \
      quad ==> quad (alpha = 0 and beta = 0).
    $
  + *Mangasarian--Fromovitz constraint qualification (MFCQ):* The equality gradients $(nabla h_(j)(x^*))_(j=1)^r$
    are linearly independent and admit a strictly inward feasible direction $d_0 in RR^n$:
    $
      &forall beta in RR^r, quad (sum_(j=1)^r beta_j nabla h_(j)(x^*) = 0 ==> beta = 0), \
      &exists d_0 in RR^n: quad (forall j in {1, dots, r}, thin nabla h_(j)(x^*)^T d_0 = 0) and \
      &wide quad (forall i in I(x^*), thin nabla g_(i)(x^*)^T d_0 < 0).
    $
] <oc-u3-def-cq>

LICQ always implies MFCQ: when the combined active gradients are linearly independent, solving the full-row-rank
linear system $nabla h_(j)(x^*)^T d_0 = 0$, $nabla g_(i)(x^*)^T d_0 = -1$ ($i in I(x^*)$) immediately supplies $d_0$.

#example("Comparing LICQ and MFCQ in the plane")[
  At $x^* = (0, 0)$ in $RR^2$, impose three constraints $g_1(x) = -x_1 <= 0$, $g_2(x) = -x_2 <= 0$, and
  $g_3(x) = -x_1 - x_2 <= 0$. All three are active at $(0, 0)$ with gradients $(-1, 0), (0, -1), (-1, -1)$, which
  are linearly dependent in $RR^2$, so LICQ fails. Yet $d_0 = (1, 1)$ satisfies $nabla g_(i)(0)^T d_0 < 0$ for all
  $i = 1, 2, 3$, so MFCQ holds. Minimizing $x_1 + x_2$ here admits the closed line segment of valid KKT
  multipliers $lambda = (1 - t, 1 - t, t)$ ($0 <= t <= 1$) connecting $(1, 1, 0)$ and $(0, 0, 1)$---bounded yet
  nonunique under MFCQ, whereas LICQ forces multipliers to be unique.
] <oc-u3-ex-licq-mfcq>

To convert a first-order feasible-direction inequality into nonnegative multipliers, we first prove a clean
Farkas-type closedness lemma using Carath#("\u{00E9}")odory's theorem (@oc-u1-thm-caratheodory) and separation
(@oc-u1-thm-separation).

#lemma("Closedness and duality of finitely generated cones")[
  Let $A in RR^(p times n)$ and $B in RR^(r times n)$ be real matrices. The cone
  $K = { A^T y + B^T z : y in RR_+^p, z in RR^r }$ is closed and convex in $RR^n$. Consequently, membership in $K$
  is characterized by a dual inequality over feasible directions:
  $
    w in K quad <=> quad forall d in RR^n, quad ((A d >= 0 and B d = 0) ==> w^T d >= 0).
  $
] <oc-u3-lem-farkas-cone>

*Proof strategy.* Write $z = z^+ - z^-$ so $K = {M^T alpha : alpha >= 0}$ is generated by finitely many columns.
Carath#("\u{00E9}")odory's reduction expresses every element of $K$ using linearly independent generators, turning $K$ into a
finite union of closed simplicial cones; separation then yields the dual inequality characterization.

#proof[
  Writing $z = z^+ - z^-$ with $z^+, z^- >= 0$ shows $K = { M^T alpha : alpha >= 0 }$, where the columns
  $c_1, dots, c_N$ of $M^T$ are the columns of $A^T$, $B^T$, and $-B^T$. Clearly $K$ is a convex cone containing $0$.
  Just as in the proof of @oc-u1-thm-caratheodory, if $w = sum_(k=1)^N alpha_k c_k$ ($alpha_k >= 0$) uses linearly
  dependent positive-weight columns, subtracting a scalar multiple of a nontrivial relation $sum beta_k c_k = 0$
  (choosing at least one $beta_k > 0$) drives some positive weight to $0$. Iterating expresses every $w in K$ as
  $M_I alpha$ for a linearly independent column subset $I subset.eq {1, dots, N}$ and $alpha >= 0$.

  For each linearly independent subset $I$, the matrix $M_I^T M_I$ is invertible, so if $w_k = M_I alpha_k -> w$ with
  $alpha_k >= 0$, then $alpha_k = (M_I^T M_I)^(-1) M_I^T w_k -> (M_I^T M_I)^(-1) M_I^T w >= 0$, placing $w = M_I alpha$
  in that subcone. Since there are finitely many subsets $I$, $K$ is a finite union of closed sets and is closed.

  Now, if $w = A^T y + B^T z in K$ ($y >= 0$) and $A d >= 0, B d = 0$, then
  $w^T d = y^T (A d) + z^T (B d) >= 0$. Conversely, if $w in.not K$, @oc-u1-thm-separation applied to closed convex
  $K$ gives $v != 0$ with $v^T u <= v^T y_0 < v^T w$ for all $u in K$. Setting $d = -v$ yields $d^T w < d^T y_0 <= d^T u$
  for all $u in K$. Because $0 in K$ and $theta u in K$ for all $theta > 0$ and $u in K$, we must have $d^T w < 0$
  and $d^T u >= 0$ for all $u in K$; testing generators $u in K$ gives $A d >= 0$ and $plus.minus B d >= 0$ (so
  $B d = 0$).
]

#recall("Implicit function theorem")[
  By #part-ref(<ra-u03-thm-ift>, [Part VI, Chapter 3's implicit function theorem]), if a $C^1$ map
  $F(x, t)$ satisfies $F(x^*, 0) = 0$ and its Jacobian $D_x F(x^*, 0)$ is invertible, then near $t = 0$ the equation
  $F(x, t) = 0$ uniquely defines a $C^1$ curve $x = gamma(t)$ with $gamma(0) = x^*$ and
  $gamma'(0) = -D_x F(x^*, 0)^(-1) D_t F(x^*, 0)$.
]

#theorem("KKT necessity under LICQ or MFCQ")[
  Suppose $f$, $g_i$, and $h_j$ are continuously differentiable near a feasible point $x^*$, and $x^*$ is a local
  minimizer subject to $g_(i)(x) <= 0$ and $h_(j)(x) = 0$. If LICQ or MFCQ holds at $x^*$, then there exist multipliers
  $lambda^* in RR_+^m$ and $nu^* in RR^r$ satisfying stationarity and complementary slackness:
  $
    exists lambda^* in RR_+^m, exists nu^* in RR^r, \
    nabla f(x^*) + sum_(i=1)^m lambda_i^* nabla g_(i)(x^*) + sum_(j=1)^r nu_j^* nabla h_(j)(x^*) &= 0, \
    forall i in {1, dots, m}, quad lambda_i^* g_(i)(x^*) &= 0.
  $
] <oc-u3-thm-kkt-necessity-cq>

*Proof strategy.* Since LICQ implies MFCQ, assume MFCQ. For any tangent direction $d$ satisfying $D h(x^*) d = 0$ and
strict inequality decrease $nabla g_(i)(x^*)^T d < 0$ ($i in I(x^*)$), extend $D h(x^*)$ to an invertible square
matrix and use the implicit function theorem to trace a $C^1$ feasible curve $gamma(t)$ with $gamma'(0) = d$, so
@oc-u2-thm-tangent-necessary gives $nabla f(x^*)^T d >= 0$. Perturbing with the MFCQ direction $d_0$ extends this
inequality to $nabla g_(i)(x^*)^T d <= 0$, after which @oc-u3-lem-farkas-cone extracts the multipliers.

#proof[
  As noted after @oc-u3-def-cq, LICQ implies MFCQ, so assume MFCQ holds at $x^*$ with strict direction $d_0$. Let
  $I = I(x^*)$ be the active inequality indices. Since the $r$ rows of $D h(x^*)$ are linearly independent, pick an
  $(n - r) times n$ matrix $E$ whose rows complete the rows of $D h(x^*)$ to a basis of $RR^n$, so the $n times n$
  matrix $M = mat(D h(x^*); E)$ is invertible.

  First fix any $d in RR^n$ with $D h(x^*) d = 0$ and $nabla g_(i)(x^*)^T d < 0$ for every $i in I$. Consider the $C^1$
  map $F(x, t) = (h(x), E(x - x^* - t d))$ into $RR^r times RR^(n-r)$. Then $F(x^*, 0) = (0, 0)$ and
  $D_x F(x^*, 0) = M$ is invertible. By the implicit function theorem (#part-ref(<ra-u03-thm-ift>, [Part VI,
  Chapter 3])), there exist $delta > 0$ and a $C^1$ curve $gamma : (-delta, delta) -> RR^n$ with $gamma(0) = x^*$ and
  $F(gamma(t), t) = 0$. Thus $h(gamma(t)) = 0$ for all $abs(t) < delta$, and differentiating at $t = 0$ yields
  $D h(x^*) gamma'(0) = 0$ and $E(gamma'(0) - d) = 0$, so $M(gamma'(0) - d) = 0$ and hence $gamma'(0) = d$. For each
  $i in I$, $(d / (d t)) g_(i)(gamma(t))|_(t=0) = nabla g_(i)(x^*)^T d < 0$, so $g_(i)(gamma(t)) < 0$ for small $t > 0$; for
  $i in.not I$, $g_(i)(gamma(t)) < 0$ near $t = 0$ by continuity. Therefore $gamma(t)$ is feasible for small $t > 0$,
  placing $d in T_(C)(x^*)$ and giving $nabla f(x^*)^T d >= 0$ by @oc-u2-thm-tangent-necessary.

  Now let $d in RR^n$ satisfy $D h(x^*) d = 0$ and $-nabla g_(i)(x^*)^T d >= 0$ for all $i in I$. For every
  $epsilon > 0$, $d_epsilon = d + epsilon d_0$ satisfies $D h(x^*) d_epsilon = 0$ and
  $nabla g_(i)(x^*)^T d_epsilon <= epsilon nabla g_(i)(x^*)^T d_0 < 0$ ($i in I$), so $nabla f(x^*)^T d_epsilon >= 0$.
  Letting $epsilon arrow.b 0$ yields $nabla f(x^*)^T d >= 0$. Applying @oc-u3-lem-farkas-cone with rows
  $-nabla g_(i)(x^*)^T$ ($i in I$) in $A$ and $D h(x^*)$ in $B$ gives multipliers $lambda_i^* >= 0$ ($i in I$) and
  $nu^* in RR^r$ such that
  $
    nabla f(x^*) = sum_(i in I) lambda_i^* (-nabla g_(i)(x^*)) + sum_(j=1)^r nu_j^* (-nabla h_(j)(x^*))
  $
  (taking $-nu^*$ for $z$). Setting $lambda_i^* = 0$ for $i in.not I$ yields KKT stationarity and $lambda_i^* g_(i)(x^*) = 0$.
]

== Duality as Geometry and Sensitivity <oc-u3-sec-sensitivity>

Lagrange multipliers also measure how fast the optimal value responds when constraint budgets tighten or relax.
Define the _perturbation value function_
$
  v(u, w) = inf { f(x) : x in cal(D), g_(i)(x) <= u_i, h_(j)(x) = w_j },
$
so $v(0, 0) = p^*$. Whenever strong duality holds at $(lambda^*, nu^*)$, weak duality on the perturbed problem gives
$
  v(u, w) #pdf-math-align >= inf_(x in cal(D)) (f(x) + sum_(i=1)^m lambda_i^* (g_(i)(x) - u_i) + sum_(j=1)^r nu_j^* (h_(j)(x) - w_j)) #pdf-math-break
  #pdf-math-align = p^* - (lambda^*)^T u - (nu^*)^T w.
$
For a convex problem, $v(u, w)$ is a convex function of $(u, w)$. Writing the lower bound above as
$(lambda^*)^T u + (nu^*)^T w + t >= p^*$ for every $(u, w, t) in op("epi") v$ shows that $op("epi") v$ is
supported at $(0, 0, p^*)$ by the hyperplane $(lambda^*)^T u + (nu^*)^T w + t = p^*$, which has inward normal
$(lambda^*, nu^*, 1)$ (or outward normal $(-lambda^*, -nu^*, -1)$ under the convention of
@oc-u1-def-supporting-hyperplane), while $(-lambda^*, -nu^*)$ is a subgradient of $v$ at $(0, 0)$. In particular, if $v$
is differentiable at $(0, 0)$, relaxing $g_(i)(x) <= 0$ to $g_(i)(x) <= delta$ decreases $p^*$ at first-order rate
$-lambda_i^* = ((partial v) / (partial u_i))(0, 0)$ (shadow price); at a kink where $v$ is not differentiable, multiple
dual optimal multipliers correspond to multiple supporting slopes. Linear programming in Chapter 5 specializes this
perturbation geometry to polyhedral sets, where closedness of finitely generated cones removes Slater's condition
altogether.

#example("Perturbation value function and normal vector for a scalar budget")[
  Perturb @oc-u3-ex-one-dimensional by a scalar budget $u in RR$: minimize $f(x) = (x - 2)^2$ subject to
  $3 - x <= u$ ($x >= 3 - u$). For $u <= 1$ the constraint is active at $x = 3 - u$, while for $u >= 1$ the
  unconstrained minimizer $x = 2$ is feasible, so
  $
    v(u) = cases((1 - u)^2 &"if" u <= 1, 0 &"if" u >= 1.)
  $
  At $u = 0$, $p^* = v(0) = 1$ and $lambda^* = 2$. The sensitivity bound $t >= 1 - 2 u$ defines the supporting
  line $2 u + t = 1$ of slope $v'(0) = -lambda^* = -2$, tangent direction $(1, -2)$, inward normal
  $(lambda^*, 1) = (2, 1)$ into $op("epi") v$, and outward normal $(-lambda^*, -1) = (-2, -1)$.
] <oc-u3-ex-sensitivity>

#figure(
  cetz.canvas(length: 1.35cm, {
    import cetz.draw: *

    let epi = rgb("#eaf2fb")
    let curve = rgb("#1d4ed8")
    let tangent = rgb("#c2410c")
    let normal = rgb("#15803d")

    // Shaded epigraph t >= v(u) for u in [-0.6, 1.8], t <= 2.7
    let pts = range(-6, 11).map(k => {
      let u = k / 10
      (u, calc.pow(1 - u, 2))
    })
    line(..pts, (1.8, 0), (1.8, 2.7), (-0.6, 2.7), close: true, fill: epi, stroke: none)

    // Axes
    line((-0.8, 0), (2.0, 0), stroke: rgb("#374151") + 0.75pt, mark: (end: "stealth"))
    line((0, -0.6), (0, 2.85), stroke: rgb("#374151") + 0.75pt, mark: (end: "stealth"))
    content((2.05, 0), [$u$], anchor: "west")
    content((0.06, 2.85), [$t$], anchor: "south")

    // Ticks
    line((1, -0.05), (1, 0.05), stroke: rgb("#374151") + 0.5pt)
    content((1, -0.1), text(size: 8pt)[$1$], anchor: "north")
    line((-0.05, 1), (0.05, 1), stroke: rgb("#374151") + 0.5pt)

    // Value curve v(u)
    line(..pts, (1.8, 0), stroke: curve + 1.2pt)
    content((1.22, 2.15), text(size: 9pt, fill: curve)[$op("epi") v$], anchor: "mid")
    content((-0.52, 2.35), text(size: 8.5pt, fill: curve)[$t = v(u)$], anchor: "east")

    // Supporting line 2u + t = 1
    line((-0.6, 2.2), (0.7, -0.4), stroke: tangent + 1.1pt)
    content((0.72, -0.45), text(size: 8pt, fill: tangent)[$2u + t = 1$ (slope $-lambda^* = -2$)], anchor: "west")

    // Right-angle square and normal vectors at (0, 1)
    // Unit tangent along (1, -2)/sqrt(5), unit inward normal along (2, 1)/sqrt(5)
    let s = 0.14 / calc.sqrt(5)
    let tvec = (s, -2 * s)
    let nvec = (2 * s, s)
    line((tvec.at(0), 1 + tvec.at(1)), (tvec.at(0) + nvec.at(0), 1 + tvec.at(1) + nvec.at(1)), (nvec.at(0), 1 + nvec.at(1)), stroke: normal + 0.6pt)

    line((0, 1), (1.0, 1.5), stroke: normal + 1.2pt, mark: (end: "stealth"))
    content((1.04, 1.54), text(size: 8.5pt, fill: normal)[$(lambda^*, 1) = (2, 1)$], anchor: "west")
    line((0, 1), (-0.7, 0.65), stroke: normal + 0.9pt, dash: "dashed", mark: (end: "stealth"))
    content((-0.72, 0.62), text(size: 8pt, fill: normal)[$(-2, -1)$], anchor: "east")

    circle((0, 1), radius: 3pt, fill: tangent, stroke: white + 0.6pt)
    content((-0.09, 1.02), text(size: 8pt)[$(0, p^*) = (0, 1)$], anchor: "east")
  }),
  caption: [Epigraph of $v(u) = (max(0, 1 - u))^2$, supporting line $2u + t = 1$ of slope $-lambda^* = -2$, and normal vectors $(2, 1)$ and $(-2, -1)$.],
  kind: "diagram",
  supplement: [Diagram],
  placement: none,
) <oc-u3-fig-sensitivity>

#key-idea[
  Lagrangian weak duality ($d^* <= p^*$) holds unconditionally and certifies lower bounds without convexity.
  Under convexity and Slater's strict-feasibility condition, strong duality and dual attainment hold ($d^* = p^*$);
  for general differentiable problems, LICQ or MFCQ ensures KKT necessity at local minima, while convexity makes KKT
  sufficient for global optimality and turns optimal multipliers into shadow prices of constraint perturbations.
]

#reference-note[
  Lagrangian duality, KKT conditions, Slater's theorem, and perturbation sensitivity follow Boyd and Vandenberghe,
  *Convex Optimization* #link(<oc-ref-1>)[[1, Ch. 5]]. All theorems except @oc-u3-prop-nonsmooth-kkt (whose
  Moreau--Rockafellar subdifferential sum step is marked as a proof sketch citing Rockafellar #link(<oc-ref-10>)[[10, Theorem 23.8]])
  are proved in full from convex
  separation, Carath#("\u{00E9}")odory's theorem, and Part VI's implicit function theorem. For the order-theoretic reformulation of Legendre--Fenchel duality as an antitone Galois connection, see #note-ref(<p14-note-cat-geom-opt>, [Part XIV Extended Note 1]).
]

== Exercises

#exercise("Derive the dual of a scalar bound (foundational)")[
  For $min_x (x - a)^2$ subject to $x >= b$ with $b > a$, derive $q(lambda)$, maximize it over $lambda >= 0$, and
  verify the KKT conditions.
] <oc-u3-exer-scalar-dual>

#exercise("Complementary slackness")[
  For $min x^2$ subject to $x >= 1$ and $x >= -2$, write the KKT system and determine which constraint is active at
  the solution.
] <oc-u3-exer-complementary>

#exercise("Slater and equality constraints")[
  State Slater's condition for a convex problem with affine equalities. Explain why the equalities need hold
  exactly at the strict-feasible point rather than being made strict.
] <oc-u3-exer-slater>

#exercise("A degenerate constraint")[
  Analyze $min_x x$ subject to $x^2 <= 0$. Identify the primal solution, its feasible directions, and why no KKT
  multiplier exists.
] <oc-u3-exer-degenerate>

#exercise("Dual lower bounds")[
  Let $f(x) = x^2$ and impose $x >= 2$. Find a dual-feasible multiplier yielding a lower bound within $1/4$ of the
  optimum. Compare the bound with the optimal multiplier.
] <oc-u3-exer-bound>
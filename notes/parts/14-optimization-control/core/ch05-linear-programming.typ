#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note, lean-source, prerequisites, recall
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/common/lean.typ": lean-snippet
#import "@preview/cetz:0.5.3"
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

= Linear Programming and Polyhedral Geometry <oc-unit-linear-programming>

In Chapter 3, strong duality and dual attainment for convex programs relied on Slater's strict-feasibility
condition: without a strictly feasible point, a convex problem such as $min (-x)$ subject to $x^2 <= 0$ could
achieve zero duality gap only in the limit without a finite optimal multiplier. Yet in resource allocation,
blending, and routing models, constraints are linear equalities and inequalities---often holding on flat boundary
faces or thin slices where no strict interior exists.

Does linearity of both objective and constraints eliminate the need for Slater's condition? And when minimizing
a linear function with finite infimum over a nonempty standard-form polyhedron, must some optimum occur at a vertex?
Polyhedral geometry answers yes to both questions and turns linear inequalities into exact optimality,
infeasibility, and sensitivity certificates.

#prerequisites[
  - *Part XIV Chs. 1, 3:* Convex sets and hyperplane separation (@oc-u1-prop-set-operations,
    @oc-u1-thm-separation), weak duality and KKT conditions (@oc-u3-thm-weak-duality, @oc-u3-def-kkt), and the
    closedness/duality lemma for finitely generated cones (@oc-u3-lem-farkas-cone).
  - *Linear algebra (Part IV):* Bases, dimension, matrix rank, and invertible square submatrices
    (#part-ref(<co3-def-basis>, [Part IV, Chapter 3 bases]) and #part-ref(<co3-thm-rank-nullity>, [rank--nullity])).
  - *Informal intuition (for motivation only):* Sliding a parallel ruler across a polygon until it leaves at a
    corner motivates vertex optimality; formal proofs use basis reductions and cone separation.
]

#reading-guide((
  ([Polyhedra, vertices, and basic feasible solutions], [MIT 15.053 #link(<oc-ref-5>)[[5, L2--L3]]; Boyd--Vandenberghe #link(<oc-ref-1>)[[1, #("\u{00A7}")2.2.4]]], [@oc-u5-thm-vertex-optimum]),
  ([LP duality and complementary slackness], [Boyd--Vandenberghe #link(<oc-ref-1>)[[1, #("\u{00A7}")5.2]]; MIT 15.053 #link(<oc-ref-5>)[[5, L5]]], [@oc-u5-thm-lp-strong-duality]),
  ([Farkas alternative and recession rays], [Boyd--Vandenberghe #link(<oc-ref-1>)[[1, #("\u{00A7}")5.8]]; MIT 15.053 #link(<oc-ref-5>)[[5, L3]]], [@oc-u5-thm-farkas]),
  ([Basis sensitivity and shadow prices], [MIT 15.053 #link(<oc-ref-5>)[[5, L6]]; Boyd--Vandenberghe #link(<oc-ref-1>)[[1, #("\u{00A7}")5.6]]], [@oc-u5-prop-basis-sensitivity]),
))

== Polyhedra, Faces, and Vertices <oc-u5-sec-polyhedra>

Linear programs optimize a linear cost $c^T x$ over a set carved out by finitely many half-spaces and
hyperplanes. By @oc-u1-prop-set-operations, every such set is closed and convex.

#definition("Polyhedron, face, and vertex")[
  A _polyhedron_ is a set $P = {x in RR^n : A x <= b, C x = d}$ defined by finitely many linear inequalities and
  equalities. A point $x in P$ is a _vertex_ (or _extreme point_) if it cannot be written as a strict convex
  combination of two distinct points of $P$, and a _face_ of $P$ is $emptyset$, $P$, or the intersection of $P$ with a
  supporting hyperplane:
  $
    x in P "is a vertex" &<=> forall u, v in P, forall theta in (0, 1), \
      &wide (x = theta u + (1 - theta) v ==> u = v = x), \
    F "is a face of" P &<=> F = emptyset or F = P or exists a in RR^n without {0}, exists alpha in RR, \
      &wide ((forall x in P, thin a^T x <= alpha) and F = {x in P : a^T x = alpha}).
  $
] <oc-u5-def-polyhedron>

A polyhedron is _pointed_ if it contains no complete line ${x_0 + t d : t in RR}$ ($d != 0$). Every polyhedron
in nonnegative orthant form $P = {x in RR^n : A x = b, x >= 0}$ is automatically pointed: if $x_0 + t d >= 0$
for all $t in RR$, taking $t -> plus.minus infinity$ forces $d = 0$. To pass from geometric corners to linear
algebra, we introduce basic feasible solutions.

#definition("Standard-form LP and basic feasible solution")[
  A linear program is in _standard form_ when written as
  $
    min_(x in RR^n) c^T x quad "subject to" quad A x = b, quad x >= 0,
  $
  where $A in RR^(m times n)$ has full row rank $m <= n$. Given a subset $B subset.eq {1, dots, n}$ of $m$
  indices whose columns form an invertible $m times m$ submatrix $A_B$ (a _basis_), let $N = {1, dots, n} without B$ be
  the nonbasic indices. Setting $x_N = 0$ and $x_B = A_B^(-1) b$ defines a _basic solution_, which is a
  _basic feasible solution (BFS)_ when $x_B >= 0$, and _degenerate_ when some basic entry vanishes:
  $
    x "is basic for" B &<=> (abs(B) = m and det A_B != 0 and x_N = 0 and x_B = A_B^(-1) b), \
    x "is a BFS for" B &<=> (x "is basic for" B and x_B >= 0), \
    x "is a degenerate BFS for" B &<=> (x "is a BFS for" B and exists j in B, thin x_j = 0).
  $
] <oc-u5-def-bfs>

#example("Vertices, degenerate bases, and an unpointed polyhedron")[
  - *Unpointed strip with no vertices:* The strip $P_0 = {(x_1, x_2) in RR^2 : 0 <= x_1 <= 1}$ contains vertical
    lines $(x_1, x_2 + t)$ and has zero vertices: every $(x_1, x_2)$ is the midpoint of $(x_1, x_2 - 1)$ and
    $(x_1, x_2 + 1)$. Standard form rules out lines because $x >= 0$ bounds every coordinate below.
  - *Degenerate BFS in standard form:* Consider $x_1 + x_2 + x_3 = 1$, $x_2 + x_4 = 0$, $x >= 0$ ($m = 2$, $n = 4$).
    The point $(1, 0, 0, 0)$ is a single geometric vertex, yet both bases $B = {1, 2}$ and $B' = {1, 4}$ represent
    it because the basic coordinate $x_2 = 0$ (or $x_4 = 0$) vanishes.
] <oc-u5-ex-bfs-degenerate>

#proposition("Vertices of a standard-form polyhedron are basic feasible solutions")[
  Let $P = {x in RR^n : A x = b, x >= 0}$ where $A in RR^(m times n)$ has full row rank $m$. A point $x in P$ is a
  vertex of $P$ iff the columns ${A_j : x_j > 0}$ are linearly independent---equivalently, iff $x$ is a basic
  feasible solution:
  $
    x "is a vertex of" P &<=> forall d in RR^n, \
      &wide (A d = 0 and (forall j, thin x_j = 0 ==> d_j = 0) ==> d = 0) \
      &<=> exists B subset.eq {1, dots, n}, quad x "is a BFS for" B.
  $
] <oc-u5-prop-vertex-bfs>

#proof[
  Write $J_+(x) = {j : x_j > 0}$. Suppose first that ${A_j : j in J_+(x)}$ is linearly dependent, so there exists
  $d != 0$ supported on $J_+(x)$ ($d_j = 0$ for $j in.not J_+(x)$) with $A d = 0$. Choosing $epsilon > 0$ small
  enough that $x_j plus.minus epsilon d_j >= 0$ for all $j in J_+(x)$ puts both $u = x + epsilon d$ and
  $v = x - epsilon d$ in $P$, with $u != v$ and $x = (u + v)/2$, so $x$ is not a vertex.

  Conversely, suppose ${A_j : j in J_+(x)}$ is linearly independent. If $x = theta u + (1 - theta) v$ for
  $u, v in P$ and $0 < theta < 1$, then $u, v >= 0$ forces $u_j = v_j = 0$ whenever $x_j = 0$. Hence $u - v$ is
  supported on $J_+(x)$ and satisfies $A(u - v) = b - b = 0$; linear independence forces $u - v = 0$, so
  $u = v = x$ and $x$ is a vertex. Finally, because $op("rank") A = m$, any linearly independent set
  ${A_j : j in J_+(x)}$ extends to a basis $B$ of $m$ columns of $A$, exhibiting $x$ as a BFS; conversely, in any
  BFS, $J_+(x) subset.eq B$ has linearly independent columns.
]

#theorem("Finite optimum occurs at a vertex in standard form")[
  If $P = {x >= 0 : A x = b}$ is nonempty (after removing redundant equality rows so $A$ has full row rank) and
  $c^T x$ has a finite infimum on $P$, then $c^T x$ attains its minimum on $P$ and at least one optimal solution
  is a vertex (equivalently, a basic feasible solution) of $P$.
] <oc-u5-thm-vertex-optimum>

*Proof strategy.* Starting from any $x in P$, whenever the columns ${A_j : x_j > 0}$ are linearly dependent,
move along a nullspace direction $d$ with $c^T d <= 0$ and at least one negative entry until a positive
coordinate drops to zero. Repeating yields a BFS $tilde(x)$ with $c^T tilde(x) <= c^T x$; minimizing over the
finitely many BFSs proves both attainment and vertex optimality.

#proof[
  Let $x in P$ and put $J_+(x) = {j : x_j > 0}$. While ${A_j : j in J_+(x)}$ is linearly dependent, choose a
  nonzero vector $d$ supported on $J_+(x)$ with $A d = 0$. Replacing $d$ by $-d$ if needed, assume $c^T d <= 0$.
  Notice $d$ must contain a negative entry: if $d >= 0$ and $c^T d < 0$, then $x + t d in P$ for all $t >= 0$ with
  $c^(T)(x + t d) -> -infinity$, contradicting finiteness of the infimum; if $d >= 0$ and $c^T d = 0$, replacing
  $d$ by $-d$ preserves $c^(T)(-d) = 0$ and supplies negative entries since $d != 0$. Setting
  $
    t^* = min { -x_j / d_j : d_j < 0 } > 0
  $
  gives $x' = x + t^* d in P$ with $c^T x' = c^T x + t^* c^T d <= c^T x$ and at least one fewer positive
  coordinate. Repeating at most $n$ times reaches a BFS $tilde(x) in P$ (@oc-u5-prop-vertex-bfs) with
  $c^T tilde(x) <= c^T x$.

  Because an $m times n$ matrix has at most $binom(n, m)$ bases $B$, $P$ contains only finitely many vertices. Every
  $x in P$ satisfies $c^T x >= min { c^T v : v "is a vertex of" P }$, so the best vertex in this nonempty finite
  set attains the global minimum over $P$.
]

The _simplex method_ moves from one BFS to an adjacent BFS by exchanging one nonbasic column into $B$ and one
basic column out whenever reduced costs improve $c^T x$. Although @oc-u5-thm-vertex-optimum guarantees a vertex
optimum, degenerate bases (@oc-u5-ex-bfs-degenerate) allow zero-length pivots that can cycle indefinitely unless
paired with an anti-cycling rule (such as Bland's smallest-index rule).

By contrast, interior-point methods move along a smooth central path while keeping inequality constraints strictly
satisfied---a distinction that requires separating three notions of interior for a standard-form polyhedron
$P = {x in RR^n : A x = b, thin x >= 0}$. Whenever $A != 0$ ($m >= 1$), $P$ lies inside a proper affine subspace
of $RR^n$, so its _ambient topological interior_ $op("int") P$ in $RR^n$ is empty: for instance, the feasible
line segment $x_1 + x_2 = 2$, $x_1, x_2 >= 0$ (@oc-u5-exer-basis) contains no open disk in $RR^2$, even though its
midpoint $(1, 1)$ satisfies $x > 0$ and lies in the _relative interior_ $op("relint") P$ (the interior inside
$op("aff") P$). Whenever $P$ contains at least one strictly positive point $x > 0$, $op("relint") P = {x in P : x > 0}$,
and interior-point methods traverse this strictly feasible set. If instead some variables are forced to vanish
identically across all of $P$ (as $x_2 = x_4 = 0$ in @oc-u5-ex-bfs-degenerate), ${x in P : x > 0}$ is empty and
one must first restrict to the corresponding boundary face---fixing those coordinates to $0$ and dropping redundant
equations---before taking strictly positive iterates inside $op("relint") P$.

#figure(
  cetz.canvas(length: 1.25cm, {
    import cetz.draw: *

    let boundary = rgb("#1d4ed8")
    let mid = rgb("#c2410c")

    line((-0.3, 0), (2.5, 0), stroke: rgb("#374151") + 0.75pt, mark: (end: "stealth"))
    line((0, -0.3), (0, 2.5), stroke: rgb("#374151") + 0.75pt, mark: (end: "stealth"))
    content((2.55, 0), [$x_1$], anchor: "west")
    content((0.06, 2.55), [$x_2$], anchor: "south")

    for k in (1, 2) {
      line((k, -0.05), (k, 0.05), stroke: rgb("#374151") + 0.5pt)
      content((k, -0.1), text(size: 8pt)[#k], anchor: "north")
      line((-0.05, k), (0.05, k), stroke: rgb("#374151") + 0.5pt)
      content((-0.08, k), text(size: 8pt)[#k], anchor: "east")
    }

    line((2, 0), (0, 2), stroke: boundary + 1.8pt)
    circle((2, 0), radius: 2.8pt, fill: boundary, stroke: white + 0.5pt)
    circle((0, 2), radius: 2.8pt, fill: boundary, stroke: white + 0.5pt)
    circle((1, 1), radius: 3.1pt, fill: mid, stroke: white + 0.6pt)

    content((1.12, 1.15), text(size: 8.5pt, fill: mid)[$(1, 1) in op("relint") P$ ($x > 0$)], anchor: "south-west")
    content((1.5, 0.6), text(size: 8pt, fill: boundary)[$x_1 + x_2 = 2$], anchor: "south-west")
    content((1.2, 2.25), text(size: 8pt, fill: rgb("#4b5563"))[$op("int") P = emptyset$ in $RR^2$], anchor: "west")
  }),
  caption: [Standard-form segment $P = {(x_1, x_2) >= 0 : x_1 + x_2 = 2}$: empty ambient interior in $RR^2$, nonempty relative interior with strictly positive midpoint $(1, 1)$.],
  kind: "diagram",
  supplement: [Diagram],
  placement: none,
) <oc-u5-fig-relint>

#example("A 2D simplex walk across corners")[
  Minimize $-3 x_1 - 2 x_2$ subject to $x_1 + x_2 + s_1 = 4$, $x_1 + s_2 = 2$, $x_2 + s_3 = 3$, and
  $(x_1, x_2, s_1, s_2, s_3) >= 0$. Starting at the origin vertex $B_0 = {s_1, s_2, s_3}$ gives
  $(x_1, x_2) = (0, 0)$ with cost $0$. Increasing $x_1$ hits $s_2 = 0$ at $x_1 = 2$, pivoting to
  $B_1 = {x_1, s_1, s_3}$ at $(2, 0)$ with cost $-6$. Next, increasing $x_2$ hits $s_1 = 0$ at $x_2 = 2$, pivoting
  to $B_2 = {x_1, x_2, s_3}$ at $(2, 2)$ with cost $-10$, where no feasible direction reduces the cost further.
] <oc-u5-ex-simplex-walk>

== Deriving the LP Dual <oc-u5-sec-duality>

Applying Chapter 3's Lagrangian directly to a standard-form linear program produces a dual linear program and
turns complementary slackness into an exact optimality certificate.

#definition("Primal\u{2013}dual LP pair")[
  For $A in RR^(m times n)$, $b in RR^m$, and $c in RR^n$, the _standard-form primal LP_ and its _Lagrange dual LP_ are
  $
  (P) quad #pdf-math-align min c^T x quad "s.t." quad A x = b, quad x >= 0; #pdf-math-break
  quad quad (D) quad #pdf-math-align max b^T y quad "s.t." quad A^T y <= c, quad y in RR^m.
  $
] <oc-u5-def-lp-dual>

To derive $(D)$ from @oc-u3-def-dual, attach an unrestricted multiplier $y in RR^m$ to $b - A x = 0$ over the
domain $cal(D) = RR_+^n$:
$
  L(x, y) = c^T x + y^T (b - A x) = b^T y + (c - A^T y)^T x.
$
The infimum over $x >= 0$ equals $b^T y$ when $c - A^T y >= 0$ (attained at $x = 0$) and $-infinity$ whenever
$(c - A^T y)_i < 0$ for some $i$ (sending $x_i -> +infinity$). Maximizing this dual function gives $(D)$.

#theorem("LP weak duality and complementary slackness")[
  If $x$ is primal-feasible for $(P)$ and $y$ is dual-feasible for $(D)$, then $b^T y <= c^T x$, with equality iff
  complementary slackness holds at every coordinate:
  $
    b^T y &<= c^T x, \
    b^T y = c^T x &<=> forall i in {1, dots, n}, quad x_i (c_i - (A^T y)_i) = 0.
  $
  Conversely, primal feasibility, dual feasibility, and these complementary-slackness equations imply equality of
  objectives and optimality of both points.
] <oc-u5-thm-lp-weak-duality>

#proof[
  Since $A x = b$, we have
  $
    c^T x - b^T y = c^T x - y^T A x = (c - A^T y)^T x = sum_(i=1)^n x_i (c_i - (A^T y)_i).
  $
  Every summand is nonnegative because $x_i >= 0$ and $c_i - (A^T y)_i >= 0$, so $b^T y <= c^T x$. A sum of
  nonnegative terms vanishes iff each product $x_i (c_i - (A^T y)_i) = 0$. When equality holds, weak duality
  immediately makes both feasible points optimal.
]

#lean-source("/lean/Optimization/LinearProgramming.lean", "scalar_weak_duality")
#lean-snippet("/lean/Optimization/LinearProgramming.lean", "scalar_weak_duality")

The Lean snippet formalizes the one-dimensional weak-duality inequality for $max c x$ with $a x <= b$, $x >= 0$
and a nonnegative dual multiplier $y$ satisfying $c <= a y$. It verifies only this scalar statement, not general
LP strong duality.

Unlike general convex programs (recall @oc-u3-rem-cq and @oc-u3-ex-dual-attainment), linear programs *never*
require Slater's condition for strong duality or dual attainment: polyhedral cones are automatically closed.

#theorem("Strong duality for linear programming")[
  If a finite-dimensional linear program $(P)$ has a feasible point and a finite optimal value $p^*$, then its
  dual $(D)$ is feasible and attains the same optimal value $d^* = p^*$. The same assertion holds with primal and
  dual interchanged.
] <oc-u5-thm-lp-strong-duality>

*Proof strategy.* Form the finitely generated cone $K = {(A x, c^T x + r) : x >= 0, r >= 0}$, which is closed and
convex by @oc-u3-lem-farkas-cone. For every $epsilon > 0$, $(b, p^* - epsilon) in.not K$; separating it from $K$
via @oc-u1-thm-separation produces a dual-feasible $y$ with $b^T y > p^* - epsilon$. Writing $(D)$ in standard
form and applying @oc-u5-thm-vertex-optimum establishes dual attainment.

#proof[
  First suppose $(P)$ is feasible with finite optimal value $p^*$. The cone
  $K = {(A x, c^T x + r) in RR^m times RR : x >= 0, r >= 0}$ is generated by finitely many vectors $(A_j, c_j)$
  and $(0, 1)$, hence is nonempty, closed, and convex by @oc-u3-lem-farkas-cone. Because $p^*$ is the infimum on
  $(P)$, $(b, p^* - epsilon) in.not K$ for every $epsilon > 0$. By @oc-u1-thm-separation in $RR^(m+1)$, there exist
  $(u, alpha) in RR^m times RR$ and $gamma in RR$ such that
  $
    u^T (A x) + alpha (c^T x + r) >= gamma > u^T b + alpha (p^* - epsilon) quad (x >= 0, r >= 0).
  $
  Testing $(x, r) = (0, 0) in K$ yields $gamma <= 0$, so $u^T b + alpha (p^* - epsilon) < 0$. Letting $x_j$ and $r$
  grow arbitrarily large forces $A^T u + alpha c >= 0$ and $alpha >= 0$. If $alpha = 0$, then $A^T u >= 0$ and
  $u^T b < 0$; taking any primal-feasible $x_0 >= 0$ with $A x_0 = b$ gives
  $0 > u^T b = u^T A x_0 = (A^T u)^T x_0 >= 0$, a contradiction. Thus $alpha > 0$. Setting $y = -u / alpha$ gives
  $A^T y <= c$ and $b^T y > p^* - epsilon$.

  Hence $(D)$ is feasible with supremum $d^* = p^*$. Splitting $y = y^+ - y^-$ ($y^+, y^- >= 0$) and introducing
  slacks $s = c - A^(T)(y^+ - y^-) >= 0$ represents $(D)$ as the minimization of $-b^T y^+ + b^T y^-$
  subject to $A^T y^+ - A^T y^- + s = c$, $(y^+, y^-, s) >= 0$. Its constraint matrix has full row rank
  $n$ via $I_n$. By @oc-u5-thm-vertex-optimum, this bounded-below problem attains its minimum, yielding
  $y^*$ with $b^T y^* = p^*$. If instead $(D)$ has a finite supremum and is feasible, applying the same
  argument to this standard-form minimization gives a dual optimum of value $-d^*$. Its dual maximizes
  $c^T w$ subject to $A w <= -b$, $-A w <= b$, and $w <= 0$, so $x = -w$ recovers an optimum for $(P)$.
]

Because $(P)$ is convex with affine constraints and strong duality holds without Slater's condition, primal
feasibility, dual feasibility, and complementary slackness $x_i (c_i - (A^T y)_i) = 0$ are jointly necessary and
sufficient for global optimality of $x$ and $y$.

== Maximization Form and a Worked Certificate <oc-u5-sec-maximization>

For the maximization form $max c^T x$ subject to $A x <= b$, $x >= 0$, introducing slacks $s = b - A x >= 0$ and
applying @oc-u5-def-lp-dual gives the dual $min b^T y$ subject to $A^T y >= c$, $y >= 0$. Both inequality
orientations reverse together; reversing only one invalidates weak duality.

#example("A two-variable LP solved by matching bounds")[
  Maximize $3x + 2y$ subject to $x + y <= 4$, $x <= 2$, $y <= 3$, $x, y >= 0$. The feasible point $(2, 2)$ has
  value $10$. The dual constraints for multipliers $(u, v, w) >= 0$ are $u + v >= 3$, $u + w >= 2$, with
  objective $4u + 2v + 3w$. The dual point $(u, v, w) = (2, 1, 0)$ is feasible and has value $10$. Weak duality
  traps the optimum between $10$ and $10$, so both points are optimal. The primal slack in the third constraint
  is $1$, paired with $w = 0$; both positive primal variables have tight dual constraints.
] <oc-u5-ex-lp>

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *

    let feasible = rgb("#eaf2fb")
    let boundary = rgb("#1d4ed8")
    let support = rgb("#c2410c")

    line((0, 0), (2, 0), (2, 2), (1, 3), (0, 3), close: true, fill: feasible, stroke: none)
    grid((0, 0), (3.5, 5), step: 1, stroke: rgb("#cbd5e1") + 0.2pt)
    line((0, 0), (2, 0), (2, 2), (1, 3), (0, 3), close: true, stroke: boundary + 1pt)
    line((0, 5), (10/3, 0), stroke: support + 1.2pt)

    line((0, 0), (3.8, 0), stroke: rgb("#374151") + 0.8pt, mark: (end: "stealth"))
    line((0, 0), (0, 5.35), stroke: rgb("#374151") + 0.8pt, mark: (end: "stealth"))

    for x in (1, 2, 3) {
      line((x, -0.05), (x, 0.05), stroke: rgb("#374151") + 0.5pt)
      content((x, -0.14), text(size: 8pt)[#x], anchor: "north")
    }
    for y in (1, 2, 3, 4, 5) {
      line((-0.05, y), (0.05, y), stroke: rgb("#374151") + 0.5pt)
      content((-0.14, y), text(size: 8pt)[#y], anchor: "east")
    }

    content((3.8, 0), [$x$], anchor: "west")
    content((0.08, 5.35), [$y$], anchor: "south")
    content((0.55, 1.2), text(size: 9pt, fill: boundary)[Feasible], anchor: "mid")
    content((2.12, 2.08), text(size: 9pt, fill: rgb("#111827") )[$(2,2)$], anchor: "west")
    content((2.35, 1.5), text(size: 8pt, fill: support)[$3x+2y=10$], anchor: "west")

    circle((2, 2), radius: 3.4pt, fill: support, stroke: white + 0.7pt)
  }),
  caption: [The feasible polygon and the supporting objective line at the optimum.],
  kind: "diagram",
  supplement: [Diagram],
  placement: none,
) <oc-u5-fig-lp-certificate>

In the diagram, the supporting line $3x + 2y = 10$ is formed algebraically as the nonnegative combination of the two
edges active at $(2, 2)$ weighted by $(u, v, w) = (2, 1, 0)$:
$
  2(x + y <= 4) + (x <= 2) quad ==> quad 3x + 2y <= 10.
$
The inactive boundary $y <= 3$ receives weight $w = 0$ and plays no part in generating this supporting bound.

== Infeasibility, Unboundedness, and Sensitivity <oc-u5-sec-sensitivity>

By weak duality (@oc-u5-thm-lp-weak-duality), if $(P)$ is unbounded below then $(D)$ must be infeasible. Beware
the converse: dual infeasibility alone does *not* imply primal unboundedness, because primal and dual can both be
infeasible simultaneously.

#example("Primal and dual simultaneously infeasible")[
  Consider the standard-form LP $min (-x_1 - x_2)$ subject to $x_1 - x_2 = 1$, $x_1 - x_2 - x_3 = 2$, and $x >= 0$.
  The equality rows are independent, but the equalities force $x_3 = -1$, so the primal is infeasible. Its dual
  maximizes $y_1 + 2 y_2$ subject to $y_1 + y_2 <= -1$, $-y_1 - y_2 <= -1$, and $-y_2 <= 0$. Adding the first two
  constraints gives $0 <= -2$, so the dual is also infeasible.
] <oc-u5-ex-both-infeasible>

When a linear inequality system has no solution, @oc-u3-lem-farkas-cone yields an explicit linear contradiction
certifying infeasibility.

#theorem("Farkas alternative for linear inequalities")[
  Let $A$ be an $m$-by-$n$ real matrix and $b in RR^m$. Exactly one of the following alternatives holds:
  $
    (exists x in RR^n, quad A x <= b) quad "or" quad (exists y in RR^m, quad y >= 0 and y^T A = 0 and y^T b < 0).
  $
] <oc-u5-thm-farkas>

#proof[
  Notice $A x <= b$ has a solution $x in RR^n$ iff there exist $x in RR^n$ and $s in RR_+^m$ such that
  $s + A x = b$, i.e., $b in K = { I_m s + (A^T)^T x : s >= 0, x in RR^n }$. By @oc-u3-lem-farkas-cone (applied
  with matrices $I_m$ and $A^T$), $b in K$ iff $b^T y >= 0$ for every $y in RR^m$ satisfying $I_m y >= 0$ and
  $A^T y = 0$. Negating both sides shows $A x <= b$ is infeasible iff there exists $y >= 0$ with $y^T A = 0$ and
  $y^T b < 0$.
]

A second duality certificate characterizes when a feasible standard-form LP has objective tending to $-infinity$.

#theorem("Recession-ray criterion for unboundedness")[
  For the standard-form problem $min c^T x$ subject to $A x = b$ and $x >= 0$, unboundedness below is
  equivalent to feasibility together with existence of a recession direction $d in RR^n$:
  $
    P != emptyset and inf_(x in P) c^T x = -infinity quad <=> quad &(exists x_0 in RR^n, thin A x_0 = b and x_0 >= 0) and \
      &(exists d in RR^n, thin d >= 0 and A d = 0 and c^T d < 0).
  $
] <oc-u5-thm-recession-ray>

#proof[
  If $x_0$ is feasible and $d >= 0$ satisfies $A d = 0$ and $c^T d < 0$, then $x_0 + t d$ is feasible for every
  $t >= 0$ and $c^T (x_0 + t d) -> -infinity$ as $t -> +infinity$. Conversely, assume $P$ is nonempty and
  unbounded below. If no $d >= 0$ with $A d = 0$ satisfied $c^T d < 0$, then $c^T d >= 0$ would hold for every
  $d$ with $I_n d >= 0$ and $A d = 0$. By @oc-u3-lem-farkas-cone, $c = y + A^T z$ for some $y >= 0$ and
  $z in RR^m$, meaning $A^T z <= c$. Thus $z$ would be dual-feasible, and weak duality (@oc-u5-thm-lp-weak-duality)
  would bound $c^T x >= b^T z > -infinity$ on $P$, contradicting unboundedness.
]

Finally, when an optimal basis $B$ stays feasible under small perturbations of $b$, the optimal value $v(b)$ is
locally affine in $b$ and its gradient equals the dual optimal vector $y$---the polyhedral version of Chapter 3's
shadow-price sensitivity.

#proposition("Basis sensitivity and shadow prices")[
  For the standard-form primal, let $B$ be a nonsingular basis that remains primal- and dual-feasible under a
  perturbation of $b$ in a neighborhood $U$, and let $c_B$ be its basic cost vector. If $y$ solves
  $A_B^T y = c_B$, then on $U$ the optimal value $v(b)$ satisfies
  $
    A_B^T y &= c_B, quad x_B = A_B^(-1) b, \
    v(b) &= c_B^T A_B^(-1) b = y^T b, quad nabla_b v = y.
  $
] <oc-u5-prop-basis-sensitivity>

#proof[
  Because $x_B = A_B^(-1) b >= 0$ (with $x_N = 0$) is primal-feasible and $y = (A_B^T)^(-1) c_B$ is dual-feasible
  with $c_B - A_B^T y = 0$ (and $x_N = 0$), complementary slackness (@oc-u5-thm-lp-weak-duality) makes both
  optimal with value $v(b) = c_B^T x_B = (A_B^T y)^T x_B = y^T A_B x_B = y^T b$. Differentiating $y^T b$ with
  respect to $b$ gives $nabla_b v = y$.
]

When a basic coordinate reaches $0$, a further perturbation may force a change of basis. The value function
can have a kink if distinct optimal dual vectors give distinct supporting slopes, but a basis change alone does
not imply one. For example, with columns $e_1$, $e_2$, $(1, 1)^T$ and $c = 0$, crossing $b_1 = b_2 > 0$ makes
one of the bases ${1, 3}$ or ${2, 3}$ infeasible, yet $v(b)$ is identically zero in a neighborhood of the crossing.

#key-idea[
  Every bounded feasible standard-form LP attains its optimum at a vertex (basic feasible solution). Because
  finitely generated cones are closed, LP strong duality and dual attainment hold unconditionally without
  Slater's condition; complementary slackness certifies optimality, Farkas' alternative certifies infeasibility,
  and optimal dual vectors give shadow prices of constraint perturbations.
]

#reference-note[
  Polyhedral vertices, standard-form simplex geometry, Farkas' alternative, and basis sensitivity follow MIT 15.053
  #link(<oc-ref-5>)[[5, Lectures 2--6]] and Boyd and Vandenberghe, *Convex Optimization* #link(<oc-ref-1>)[[1, #("\u{00A7}")2.2.4, #("\u{00A7}")4.3, #("\u{00A7}")#("\u{00A7}")5.2, 5.6, 5.8]]. All
  theorems and propositions in this chapter are proved in full from Chapters 1 and 3.
]

== Exercises

#exercise("Standard-form dual (foundational)")[
  Derive the dual of $min c^T x$ subject to $A x = b$, $x >= 0$ from the Lagrangian. Explain why $y$ is
  unrestricted but $x$ is constrained.
] <oc-u5-exer-standard-dual>

#exercise("Complementary slackness test")[
  For the worked two-variable LP, verify every primal slack, dual slack, and complementary-slackness product.
  Explain why the certificate proves optimality without enumerating vertices.
] <oc-u5-exer-slackness>

#exercise("A vertex and its basis")[
  For $x_1 + x_2 = 2$, $x_1, x_2 >= 0$, list all basic feasible solutions and identify which are vertices.
  Minimize $x_1 + 3 x_2$, and explain why the feasible set has empty interior in $RR^2$ while $(1, 1)$ lies in its
  relative interior.
] <oc-u5-exer-basis>

#exercise("A primal-dual gap")[
  Give a primal-feasible and dual-feasible pair for a maximization LP whose objective values differ. Use weak
  duality to bound the unknown optimum.
] <oc-u5-exer-gap>

#exercise("Farkas certificate")[
  Show that the system $x_1 + x_2 <= 1$, $x_1 + x_2 >= 3$ is infeasible by a nonnegative linear combination of
  its inequalities.
] <oc-u5-exer-farkas>

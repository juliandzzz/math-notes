#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note, prerequisites, recall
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

= Integer Programming and Network Structure <oc-unit-integer-networks>

Linear programming in Chapter 5 guarantees that every bounded feasible problem attains its optimum at a vertex
with zero duality gap. Yet countless discrete decisions---assigning whole crews, routing indivisible packets, or
selecting yes/no binary investments---require variables to lie in $ZZ$. Restricting variables to $ZZ$ destroys
convexity: the feasible set becomes isolated lattice points, KKT gradients no longer apply, and naively rounding a
fractional LP optimum can violate constraints or land far below the true integer optimum.

How do we solve and certify discrete problems when convexity breaks? Dropping integrality gives an LP relaxation
that brackets the optimum, while branching and integer-rounding cuts close the gap systematically. Remarkably,
one class of matrices---totally unimodular matrices, including directed graph incidence matrices---forces every LP
vertex to be integral automatically, collapsing integer and linear optimization back together.

#prerequisites[
  - *Part XIV Chs. 1, 5:* Convex hulls and polyhedra (@oc-u1-def-hull-cone, @oc-u5-def-polyhedron), vertex
    optimality (@oc-u5-thm-vertex-optimum), and LP weak and strong duality (@oc-u5-thm-lp-weak-duality,
    @oc-u5-thm-lp-strong-duality).
  - *Linear algebra (Part IV):* Determinants, cofactor expansion, and the adjugate matrix inverse formula
    (#part-ref(<co3-def-matrix>, [Part IV, Chapter 5])).
  - *Graph theory (Part XII):* Directed flow networks, $s$--$t$ cuts, and the max-flow/min-cut theorem
    (#part-ref(<dm-g-def-network>, [Part XII, Chapter 2 network model]), #part-ref(<dm-g-thm-maxflow>, [max-flow/min-cut]),
    and #part-ref(<dm-g-cor-integral>, [integral-flow corollary])).
  - *Informal intuition (for motivation only):* Choosing indivisible items or discrete routes motivates the model;
    formal proofs rely on integer rounding, determinants, and LP duality.
]

#reading-guide((
  ([Integer programs, relaxations, and gaps], [MIT 15.053 #link(<oc-ref-5>)[[5, L10--L12]]], [@oc-u6-def-ip]),
  ([Branch-and-bound and cutting planes], [MIT 15.053 #link(<oc-ref-5>)[[5, L12--L13]]], [@oc-u6-prop-cg-cut]),
  ([Total unimodularity and integral vertices], [MIT 15.053 #link(<oc-ref-5>)[[5, L16]]; Bertsekas #link(<oc-ref-6>)[[6, Ch. 5]]], [@oc-u6-thm-tu-integrality]),
  ([Network flows, shortest paths, and potentials], [MIT 15.053 #link(<oc-ref-5>)[[5, L15--L16]]; Bertsekas #link(<oc-ref-6>)[[6, Chs. 1--4, 10]]], [@oc-u6-thm-max-flow-min-cut]),
))

== Integer Programs and Relaxations <oc-u6-sec-ip>

To bridge discrete feasible sets and polyhedral geometry, we pair every integer program with the linear program
obtained by forgetting the integrality requirements.

#definition("Integer program and LP relaxation")[
  A _mixed-integer linear program (MILP)_ has the form
  $
    min c^T x quad "subject to" quad A x <= b, quad forall j in cal(I), thin x_j in ZZ,
  $
  where $cal(I) subset.eq {1, dots, n}$ indexes the integer-constrained coordinates and the remaining coordinates
  are real, so its feasible set sits inside that of its _LP relaxation_:
  $
    cal(F)_("MILP") = {x in RR^n : A x <= b and forall j in cal(I), thin x_j in ZZ} subset.eq cal(F)_("LP") = {x in RR^n : A x <= b}.
  $
  When $cal(I) = {1, dots, n}$, the problem is a _pure integer program (IP)_.
] <oc-u6-def-ip>

Because every MILP-feasible point is automatically feasible for the LP relaxation, the relaxation value always
bounds the discrete optimum: $z_("LP")^* <= z_("IP")^*$ for minimization, and $z_("LP")^* >= z_("IP")^*$ for
maximization. Whenever an optimal solution of the LP relaxation happens to satisfy $x_j^* in ZZ$ for all
$j in cal(I)$, it is immediately optimal for the MILP. Usually, however, a strict gap separates the two values.

#example("A one-variable integrality gap")[
  Maximize $x$ subject to $2 x <= 3$, $x >= 0$, $x in ZZ$. The LP relaxation chooses $x = 3/2$ with value $3/2$,
  while the integer optimum is $x = 1$ with value $1$. The relaxation bound is valid and not exact; under the
  maximization ratio convention $z_("LP")^* / z_("IP")^*$, the integrality gap is $3/2$.
] <oc-u6-ex-integrality-gap>

#example("Rounding a fractional LP optimum fails both feasibility and optimality")[
  Maximize $x_1 + 5 x_2$ subject to $x_1 + 10 x_2 <= 20$, $x_1 <= 2$, and $x_1, x_2 in ZZ_+$. The LP relaxation
  maximizes over the quadrilateral with vertices $(0, 0), (2, 0), (2, 1.8), (0, 2)$, attaining $z_("LP")^* = 11$
  at $(2, 1.8)$. Rounding up to $(2, 2)$ violates $x_1 + 10 x_2 <= 20$ ($22 > 20$); rounding down to $(2, 1)$ gives
  value $7$, missing the true integer optimum $(0, 2)$ whose value is $10$.
] <oc-u6-ex-rounding-failure>

Geometrically, an integer program replaces the polyhedron $P = {x : A x <= b}$ with $P inter ZZ^n$, whose convex
hull $P_I = op("conv")(P inter ZZ^n)$ is a tighter polyhedron when $P$ is rational or bounded.

#proposition("Ideal convex-hull characterization of a bounded integer program")[
  Let $P subset.eq RR^n$ be a bounded polyhedron with $P inter ZZ^n != emptyset$. Then $P_I = op("conv")(P inter ZZ^n)$
  is a compact convex set whose extreme points all lie in $P inter ZZ^n$, and for every $c in RR^n$,
  $
    min_(x in P inter ZZ^n) c^T x = min_(x in P_I) c^T x.
  $
] <oc-u6-prop-convex-hull>

#proof[
  Because $P$ is bounded, $S = P inter ZZ^n$ is finite and nonempty. Every $x in P_I$ is a convex combination
  $x = sum_(i=1)^k theta_i s_i$ of points $s_i in S$, so
  $
    c^T x = sum_(i=1)^k theta_i (c^T s_i) >= min_(s in S) c^T s,
  $
  and $P_I$ is compact (closed image of the compact standard simplex under a continuous map). Since $S subset.eq P_I$,
  the reverse inequality holds, establishing equality of the minima. Moreover, any extreme point of $P_I$ must lie
  in $S$ because any $x in P_I without S$ is a nontrivial convex combination of points of $S subset.eq P_I$.
]

Although $P_I$ turns any bounded IP into an exact linear program in principle, describing all facets of $P_I$
explicitly generally requires exponentially many inequalities. Practical algorithms instead tighten $P$ lazily
through branching and valid cuts.

== Branch-and-Bound and Cutting Planes <oc-u6-sec-bb-cuts>

Branch-and-bound divides a hard discrete feasible set into smaller subproblems whose LP relaxations progressively
tighten upper bounds while feasible integer solutions (incumbents) supply lower bounds.

#definition("Branch-and-bound partition and pruning rules")[
  Consider maximizing $c^T x$ over $P inter ZZ^n$ with best known feasible integer _incumbent_ value $underline(z)$
  (initially $-infinity$). Assume the root relaxation is bounded, so every nonempty node polyhedron
  $Q subset.eq P$ has an LP optimum. Solve the relaxation to obtain the upper bound $overline(z)_Q$:
  + *Prune by infeasibility:* if $Q = emptyset$, discard the node.
  + *Prune by bound:* if $overline(z)_Q <= underline(z)$, no integer point in $Q$ can improve the incumbent; discard.
  + *Prune by integrality:* if an LP optimum $x^*$ of $Q$ lies in $ZZ^n$, discard the node, first replacing
    the incumbent by $x^*$ if $c^T x^* > underline(z)$.
  + *Branch:* otherwise pick a fractional coordinate $x_j^* in.not ZZ$ and split $Q$ into two child nodes
    $Q inter {x : x_j <= floor(x_j^*)}$ and $Q inter {x : x_j >= ceil(x_j^*)}$.
] <oc-u6-def-branch-and-bound>

Notice why branching never loses an integer solution: for any integer $x_j in ZZ$ and fractional $x_j^* in.not ZZ$,
either $x_j <= floor(x_j^*)$ or $x_j >= ceil(x_j^*) = floor(x_j^*) + 1$, so the two child polyhedra partition
$Q inter ZZ^n$ into disjoint halves while strictly removing $x^*$ from both children.

#example("Tracing a branch-and-bound tree in two variables")[
  Maximize $x_1 + x_2$ subject to $2 x_1 + 3 x_2 <= 7$, $2 x_1 <= 3$, and $x_1, x_2 in ZZ_+$. To illustrate the
  full branching rules of @oc-u6-def-branch-and-bound, we prune using unrounded LP bounds $overline(z)_Q$ alone:
  - *Root $N_0$:* The LP optimum is $(3/2, 4/3)$ with upper bound $overline(z)_0 = 17/6 approx 2.833$. Checking
    $(1, 1)$ initializes the integer incumbent at $underline(z) = 2$. Branch on $x_1 = 3/2$ into $x_1 <= 1$ and
    $x_1 >= 2$.
  - *Child $N_2$ ($x_1 >= 2$):* Conflicts with $2 x_1 <= 3$, so $N_2$ is pruned immediately by infeasibility.
  - *Child $N_1$ ($x_1 <= 1$):* Its LP optimum is $(1, 5/3)$ with $overline(z)_1 = 8/3 > 2$. Branch on $x_2 = 5/3$:
    - *Grandchild $N_(1a)$ ($x_1 <= 1, x_2 <= 1$):* LP optimum $(1, 1)$ is integral with value $2 <= underline(z)$,
      pruned by integrality.
    - *Grandchild $N_(1b)$ ($x_1 <= 1, x_2 >= 2$):* LP optimum $(1/2, 2)$ has value $5/2 > 2$. Branch on $x_1 = 1/2$:
      - *Node $N_(1 b 2)$ ($x_1 <= 1, x_1 >= 1, x_2 >= 2$):* Forces $x_1 = 1, x_2 >= 2$, giving $2 + 6 > 7$
        (pruned by infeasibility).
      - *Node $N_(1 b 1)$ ($x_1 <= 0, x_2 >= 2$):* Combined with $x_1 >= 0$ and $2 x_1 + 3 x_2 <= 7$, this forces
        $x_1 = 0$ and $2 <= x_2 <= 7/3$, so the LP optimum is $(0, 7/3)$ with bound $overline(z)_(1 b 1) = 7/3 > 2$
        (not pruned under unrounded LP bounds). Branching once more on $x_2 = 7/3$:
        - *Leaf $N_(1 b 1 a)$ ($x_1 <= 0, 2 <= x_2 <= 2$):* Integral LP optimum $(0, 2)$ with value $2 <= underline(z)$
          (pruned by integrality).
        - *Leaf $N_(1 b 1 b)$ ($x_1 <= 0, x_2 >= 3$):* Forces $3 x_2 >= 9 > 7$ (pruned by infeasibility).
  With no active nodes left, $underline(z) = 2$ is certified globally optimal (attained by $(1, 1)$ and $(0, 2)$).
] <oc-u6-ex-bnb-trace>

#figure(
  cetz.canvas(length: 0.92cm, {
    import cetz.draw: *

    let active = rgb("#eaf2fb")
    let intfill = rgb("#dcfce7")
    let inffill = rgb("#fee2e2")
    let border = rgb("#1d4ed8")
    let intborder = rgb("#15803d")
    let infborder = rgb("#b91c1c")

    let hh = 0.48
    let hw = 0.94
    let node(pos, label, sub, fillcol, strokeCol) = {
      rect((pos.at(0) - hw, pos.at(1) - hh), (pos.at(0) + hw, pos.at(1) + hh), fill: fillcol, stroke: strokeCol + 0.8pt, radius: 3pt)
      content((pos.at(0), pos.at(1) + 0.18), text(size: 7.5pt, weight: "bold")[#label], anchor: "mid")
      content((pos.at(0), pos.at(1) - 0.18), text(size: 7pt)[#sub], anchor: "mid")
    }

    let p0 = (0, 5.1)
    let p1 = (-1.15, 3.4)
    let p2 = (1.65, 3.4)
    let p1a = (-2.2, 1.7)
    let p1b = (0.15, 1.7)
    let p1b1 = (-1.05, 0.0)
    let p1b2 = (1.65, 0.0)
    let p1b1a = (-2.2, -1.7)
    let p1b1b = (0.35, -1.7)

    line((p0.at(0) - 0.25, p0.at(1) - hh), (p1.at(0), p1.at(1) + hh), stroke: rgb("#475569") + 0.7pt)
    line((p0.at(0) + 0.25, p0.at(1) - hh), (p2.at(0), p2.at(1) + hh), stroke: rgb("#475569") + 0.7pt)
    line((p1.at(0) - 0.2, p1.at(1) - hh), (p1a.at(0), p1a.at(1) + hh), stroke: rgb("#475569") + 0.7pt)
    line((p1.at(0) + 0.2, p1.at(1) - hh), (p1b.at(0), p1b.at(1) + hh), stroke: rgb("#475569") + 0.7pt)
    line((p1b.at(0) - 0.2, p1b.at(1) - hh), (p1b1.at(0), p1b1.at(1) + hh), stroke: rgb("#475569") + 0.7pt)
    line((p1b.at(0) + 0.2, p1b.at(1) - hh), (p1b2.at(0), p1b2.at(1) + hh), stroke: rgb("#475569") + 0.7pt)
    line((p1b1.at(0) - 0.2, p1b1.at(1) - hh), (p1b1a.at(0), p1b1a.at(1) + hh), stroke: rgb("#475569") + 0.7pt)
    line((p1b1.at(0) + 0.2, p1b1.at(1) - hh), (p1b1b.at(0), p1b1b.at(1) + hh), stroke: rgb("#475569") + 0.7pt)

    content((-0.85, 4.35), text(size: 7pt)[$x_1 <= 1$], anchor: "east")
    content((1.05, 4.35), text(size: 7pt)[$x_1 >= 2$], anchor: "west")
    content((-1.88, 2.65), text(size: 7pt)[$x_2 <= 1$], anchor: "east")
    content((-0.25, 2.65), text(size: 7pt)[$x_2 >= 2$], anchor: "west")
    content((-0.72, 0.95), text(size: 7pt)[$x_1 <= 0$], anchor: "east")
    content((1.02, 0.95), text(size: 7pt)[$x_1 >= 1$], anchor: "west")
    content((-1.85, -0.75), text(size: 7pt)[$x_2 <= 2$], anchor: "east")
    content((-0.12, -0.75), text(size: 7pt)[$x_2 >= 3$], anchor: "west")

    node(p0, [$N_0$], [$(3/2, 4/3), thin 17/6$], active, border)
    node(p1, [$N_1$], [$(1, 5/3), thin 8/3$], active, border)
    node(p2, [$N_2$], [infeasible], inffill, infborder)
    node(p1a, [$N_(1a)$], [$(1, 1), thin z = 2$], intfill, intborder)
    node(p1b, [$N_(1b)$], [$(1/2, 2), thin 5/2$], active, border)
    node(p1b1, [$N_(1 b 1)$], [$(0, 7/3), thin 7/3$], active, border)
    node(p1b2, [$N_(1 b 2)$], [infeasible], inffill, infborder)
    node(p1b1a, [$N_(1 b 1 a)$], [$(0, 2), thin z = 2$], intfill, intborder)
    node(p1b1b, [$N_(1 b 1 b)$], [infeasible], inffill, infborder)
  }),
  caption: [Branch-and-bound tree using unrounded LP upper bounds, showing the fractional node $N_(1 b 1)$ at $(0, 7/3)$ and its final branch on $x_2$.],
  kind: "diagram",
  supplement: [Diagram],
  placement: none,
) <oc-u6-fig-bnb-tree>

#remark("Integer-objective bound rounding")[
  Because $x_1 + x_2$ takes integer values on $ZZ^2$, any feasible integer point in a node with LP value
  $overline(z)_Q$ has objective at most $floor(overline(z)_Q)$. Using this rounded bound, node $N_(1 b 1)$ would
  prune immediately via $floor(7/3) = 2 <= underline(z)$---and in fact the root $N_0$ already satisfies
  $floor(17/6) = 2 = underline(z)$, which closes the search at the root once $(1, 1)$ is found.
] <oc-u6-rem-rounding>

#remark("Bounds are certificates, not guesses")[
  Once all nodes have been pruned, the incumbent is globally optimal if it exists; otherwise the integer
  problem is infeasible. A time-limited search has a valid upper bound given by the larger of $underline(z)$
  and the largest active node upper bound. A finite optimality gap requires an incumbent, which may not yet exist.
] <oc-u6-rem-bounds>

Instead of splitting the domain, _cutting-plane_ methods tighten the LP polyhedron by adding linear inequalities
satisfied by every integer feasible point yet violated by the current fractional LP optimum.

#definition("Valid inequality and Chv\u{00E1}tal\u{2013}Gomory cut")[
  An inequality $alpha^T x <= beta$ is _valid_ for $S = P inter ZZ^n$ if it holds on all of $S$, and a _cutting plane_
  separating a fractional relaxation optimum $x^*$ if in addition $alpha^T x^* > beta$:
  $
    (alpha^T x <= beta "is valid for" S) &<=> forall x in S, quad alpha^T x <= beta, \
    (alpha^T x <= beta "cuts off" x^*) &<=> (forall x in S, quad alpha^T x <= beta) and alpha^T x^* > beta.
  $
  When $P = {x >= 0 : A x <= b}$, a _Chv#("\u{00E1}")tal--Gomory (CG) rounding cut_ takes weights $u >= 0$ and
  rounds every coefficient down to the nearest integer:
  $
    sum_(j=1)^n floor((u^T A)_j) x_j <= floor(u^T b).
  $
] <oc-u6-def-cut>

#proposition("Validity of Chv\u{00E1}tal\u{2013}Gomory rounding cuts")[
  For every $u >= 0$ and every $x in ZZ_+^n$,
  $
    A x <= b quad ==> quad sum_(j=1)^n floor((u^T A)_j) x_j <= floor(u^T b).
  $
] <oc-u6-prop-cg-cut>

#proof[
  Because $u >= 0$ and $A x <= b$, we have $(u^T A) x <= u^T b$. Since $floor((u^T A)_j) <= (u^T A)_j$ and
  $x_j >= 0$, monotonicity gives
  $
    sum_(j=1)^n floor((u^T A)_j) x_j <= (u^T A) x <= u^T b.
  $
  Finally, because $floor((u^T A)_j)$ and $x_j$ are all integers, the left-hand side is an integer at most $u^T b$, hence at most
  $floor(u^T b)$.
]

#example("A single Gomory cut closes the 2D gap")[
  Return to @oc-u6-ex-bnb-trace: $max x_1 + x_2$ subject to $2 x_1 + 3 x_2 <= 7$, $2 x_1 <= 3$,
  $x_1, x_2 in ZZ_+$, whose LP optimum is $(3/2, 4/3)$ with value $17/6$. Take multipliers $u_1 = 1/3$ and
  $u_2 = 1/6$:
  $
    (1/3)(2 x_1 + 3 x_2) + (1/6)(2 x_1) = x_1 + x_2 <= 7/3 + 3/6 = 17/6.
  $
  Applying @oc-u6-prop-cg-cut gives the valid cut $x_1 + x_2 <= floor(17/6) = 2$. This single cut slices off
  $(3/2, 4/3)$ (where $x_1 + x_2 = 17/6 > 2$), preserves $(0, 2)$ and $(1, 1)$, and reduces the LP upper bound
  immediately to the true integer optimum $2$. Notice why integrality of *every* variable in the combination
  matters: if $x_1$ were continuous, $x_1 + x_2$ need not be an integer and rounding $17/6$ to $2$ would falsely
  discard valid fractional solutions like $(1/2, 2)$.
] <oc-u6-ex-gomory-cut>

== Integrality from Total Unimodularity <oc-u6-sec-tu>

When does an LP relaxation solve an integer program *automatically*, without any branching or cuts? By Cramer's
rule, a basic solution $x_B = A_B^(-1) b$ is guaranteed to be integral for every integral right-hand side $b$ when
every square basis matrix $A_B$ has determinant $plus.minus 1$.

#definition("Totally unimodular matrix")[
  An integer matrix $A in ZZ^(m times n)$ is _totally unimodular (TU)_ if every square submatrix $A_(I, J)$ (of any
  size $k times k$ with $1 <= k <= min(m, n)$) has determinant in ${-1, 0, 1}$:
  $
    A "is TU" quad <=> quad &forall k in {1, dots, min(m, n)}, \
      &forall I subset.eq {1, dots, m}, forall J subset.eq {1, dots, n}, \
      &(abs(I) = abs(J) = k ==> det A_(I, J) in {-1, 0, 1}).
  $
] <oc-u6-def-tu>

Taking $1 times 1$ submatrices shows every entry of a TU matrix lies in ${-1, 0, 1}$. Moreover, transposing $A$,
multiplying any row or column by $-1$, or appending signed unit rows/columns $plus.minus e_i^T$ preserves total
unimodularity (cofactor expansion along a unit vector reduces the determinant to a smaller submatrix up to a
sign).

#theorem("TU constraint matrices yield integral vertices")[
  Let $A in ZZ^(m times n)$ be totally unimodular and $b in ZZ^m$ be integral. Every vertex of
  $P = {x in RR^n : A x <= b, x >= 0}$ is integral. Consequently, if $P$ is nonempty and a linear objective
  $c^T x$ has a finite infimum on $P$, then $c^T x$ attains its minimum at an integral vertex.
] <oc-u6-thm-tu-integrality>

*Proof strategy.* Introduce nonnegative slack variables $s = b - A x >= 0$ to convert $P$ into standard form
$[A | I_m] (x, s)^T = b$. Because appending identity columns preserves total unimodularity, every basis submatrix
$M$ of $[A | I_m]$ has $det M = plus.minus 1$, so the adjugate formula makes $M^(-1)$ an integer matrix and
forces every BFS to be integral.

#proof[
  Introduce slack variables $s = b - A x >= 0$, writing $P$ as the projection onto $x$ of the standard-form
  polyhedron $tilde(P) = {(x, s) in RR^(n+m) : A x + I_m s = b, x >= 0, s >= 0}$. Note that $x$ is a vertex of
  $P$ iff $(x, b - A x)$ is a vertex of $tilde(P)$ (affinity of $x |-> (x, b - A x)$ preserves strict convex
  combinations). Appending the identity matrix $I_m$ preserves total unimodularity: any square submatrix of
  $[A | I_m]$ expands by cofactors along its columns from $I_m$ down to a square submatrix of $A$ (or $0$ if an
  $I_m$ column lies in no selected row), giving determinant in ${-1, 0, 1}$.

  Since $[A | I_m]$ has full row rank $m$, @oc-u5-prop-vertex-bfs says every vertex $(x, s)$ of $tilde(P)$ is a
  BFS with invertible $m times m$ basis submatrix $B$ of $[A | I_m]$. Because $B$ is nonsingular and TU, we have
  $det B in {-1, 1}$. By the adjugate formula (#part-ref(<co3-def-matrix>, [Part IV, Chapter 5])),
  $B^(-1) = (op("adj")(B)) / det(B)$ is an integer matrix, so the basic coordinates $B^(-1) b in ZZ^m$ are integral
  whenever $b in ZZ^m$, while nonbasic coordinates equal $0$. Hence $x in ZZ^n$. Finally, if $c^T x$ has a finite
  infimum on $P$, @oc-u5-thm-vertex-optimum on $tilde(P)$ guarantees attainment at a vertex of $tilde(P)$, whose
  $x$-part is an integral vertex of $P$.
]

#example("Non-TU matrix with fractional vertex versus TU matrix")[
  Let $A = mat(1, 1; 1, -1)$ and $b = (1, 0)^T$ with $x >= 0$. Although every entry of $A$ is $plus.minus 1$,
  $det A = -2 in.not {-1, 0, 1}$, so $A$ is not TU; solving $A x = b$ gives the fractional vertex $(1/2, 1/2)$.
  By contrast, replacing $A$ by any directed-graph incidence matrix ensures every determinant stays in
  ${-1, 0, 1}$ and every vertex stays integral.
] <oc-u6-ex-non-tu>

Why do directed network constraints satisfy @oc-u6-def-tu automatically?

#theorem("Directed incidence matrices are totally unimodular")[
  Let $G = (V, E)$ be a directed graph with node-edge incidence matrix $M in ZZ^(|V| times |E|)$, whose column for
  a non-loop directed edge $e = (u -> v)$ has $+1$ in row $u$, $-1$ in row $v$, and $0$ elsewhere. Then $M$ is
  totally unimodular (and appending loop zero-columns or capacity unit rows $plus.minus e_e^T$ preserves TU).
] <oc-u6-thm-incidence-tu>

#proof[
  Induct on the size $k >= 1$ of a square submatrix $S$ of $M$. For $k = 1$, every entry lies in ${-1, 0, 1}$.
  Suppose $k >= 2$ and every $(k - 1) times (k - 1)$ submatrix has determinant in ${-1, 0, 1}$.
  - If some column of $S$ has only zeros, then $det S = 0$.
  - If some column of $S$ has exactly one nonzero entry ($plus.minus 1$), cofactor expansion along that column
    gives $det S = plus.minus det S'$ for a $(k - 1) times (k - 1)$ submatrix $S'$, which lies in ${-1, 0, 1}$ by
    the induction hypothesis.
  - Otherwise, every column of $S$ contains both the $+1$ and $-1$ entries of its edge, so the sum of all $k$
    rows of $S$ is the zero vector. Hence the rows of $S$ are linearly dependent and $det S = 0$.
  Appending zero columns or signed unit rows preserves TU by cofactor expansion along those rows.
]

== Network Optimization <oc-u6-sec-networks>

#recall("Network flows and max-flow/min-cut")[
  By #part-ref(<dm-g-def-network>, [Part XII, Chapter 2]), a flow $f$ on a directed network $(V, E)$ with source
  $s$, sink $t$, and capacities $u_e >= 0$ satisfies $0 <= f_e <= u_e$ on every arc and flow conservation
  $sum_(e in delta^+(v)) f_e - sum_(e in delta^-(v)) f_e = 0$ at every intermediate node $v in V without {s, t}$.
]

#definition("Minimum-cost flow and shortest-path LP")[
  Given node supplies $b_v in RR$ ($sum_(v in V) b_v = 0$), arc capacities $u_e >= 0$, and arc costs $c_e in RR$
  on a directed graph $G = (V, E)$ with incidence matrix $M$, the _minimum-cost flow problem_ is the LP
  $
    min_(f in RR^E) sum_(e in E) c_e f_e quad "subject to" quad M f = b, quad 0 <= f <= u.
  $
  Two classical problems are special cases: the _shortest $s$--$t$ path LP_ sets $b_s = 1$, $b_t = -1$, $b_v = 0$
  otherwise, and $u_e = +infinity$ (with nonnegative or conservative arc costs); the _maximum $s$--$t$ flow LP_
  maximizes the net flow $F$ out of $s$ with $b_s = F$, $b_t = -F$, and $b_v = 0$ otherwise.
] <oc-u6-def-min-cost-flow>

By @oc-u6-thm-incidence-tu and @oc-u6-thm-tu-integrality, whenever supplies $b$ and capacities $u$ are
integral, every vertex of the flow polyhedron is automatically integral---justifying integral flows without
imposing integer variables.

#remark("Max-flow/min-cut reference")[
  These results are proved in
  #part-ref(<dm-g-thm-maxflow>, [Part XII, Chapter 2: max-flow/min-cut theorem])
  and #part-ref(<dm-g-cor-integral>, [Part XII, Chapter 2: integral-flow corollary]).
  The network formulation uses them; the total-unimodularity argument above supplies the distinct LP integrality
  perspective.
] <oc-u6-thm-max-flow-min-cut>

LP duality (@oc-u5-thm-lp-strong-duality) also turns node multipliers into dual certificates for shortest paths.

#proposition("Dual potential certificate for shortest paths")[
  Consider the shortest $s$--$t$ path LP $min sum_(e in E) c_e f_e$ subject to $M f = e_s - e_t$ and $f >= 0$. Its
  LP dual maximizes $p_s - p_t$ over node potentials $p in RR^V$:
  $
    max_(p in RR^V) (p_s - p_t) quad "subject to" quad forall (u -> v) in E, quad p_u - p_v <= c_(u, v).
  $
  Consequently, any feasible $s$--$t$ path $P$ and feasible potentials $p$ matching the path cost certify optimality:
  $
    (forall (u -> v) in E, thin p_u - p_v <= c_(u, v)) and p_s - p_t = sum_(e in P) c_e \
    quad ==> quad P "is a shortest path from" s "to" t.
  $
] <oc-u6-prop-network-duals>

#proof[
  For an arc $e = (u -> v)$, column $e$ of $M$ is $e_u - e_v$, so $(M^T p)_e = p_u - p_v$. Applying
@oc-u5-def-lp-dual directly with $b = e_s - e_t$ gives objective $(e_s - e_t)^T p = p_s - p_t$ and dual
  inequalities $M^T p <= c$, i.e., $p_u - p_v <= c_(u, v)$. Weak duality (@oc-u5-thm-lp-weak-duality) bounds
  every feasible flow cost below by $p_s - p_t$, so equality certifies optimality.
]

#example("A shortest path with a dual potential certificate")[
  Consider arcs $s -> a$ of cost $2$, $a -> t$ of cost $2$, $s -> b$ of cost $1$, $b -> t$ of cost $5$, and
  $a -> b$ of cost $0$. The path $s -> a -> t$ has cost $4$. Node potentials $p_s = 4, p_a = 2, p_b = 3, p_t = 0$
  yield differences $p_u - p_v$ equal to $2, 2, 1, 3, -1$ on the five arcs, all at most their arc costs
$2, 2, 1, 5, 0$. Since $p_s - p_t = 4$ matches the path cost, weak duality (@oc-u6-prop-network-duals) proves
$s -> a -> t$ is shortest.
] <oc-u6-ex-shortest-path>

#key-idea[
  Integrality breaks convexity and creates integrality gaps between discrete problems and their LP relaxations.
  Branch-and-bound and Chv#("\u{00E1}")tal--Gomory cuts close that gap algorithmically, while totally unimodular matrices---including
  directed graph incidence matrices---keep every LP vertex integral automatically for integral data.
]

#reference-note[
  Integer formulations, branch-and-bound, cutting planes, and network flows follow MIT 15.053 #link(<oc-ref-5>)[[5, Lectures 10--17]]
  and Bertsekas, *Network Optimization: Continuous and Discrete Models* #link(<oc-ref-6>)[[6, Chs. 1--5, 10]]. All results in this
  chapter are proved in full from Chapter 5 and Part XII.
]

== Exercises

#exercise("Branch on a fractional variable (foundational)")[
  For $max x_1 + x_2$ subject to $2 x_1 + 2 x_2 <= 5$, $x_1, x_2 >= 0$ integers, solve the LP relaxation and carry
  out one branch on a fractional coordinate. Give valid bounds for both children, and explain how many branches
  are actually needed to certify the integer optimum once integrality of the objective is used.
] <oc-u6-exer-branch>

#exercise("A valid integer cut")[
  For integer $x >= 0$ satisfying $3 x <= 8$, find a valid inequality cutting off the LP optimum and prove it
  preserves every integer-feasible point.
] <oc-u6-exer-cut>

#exercise("Total unimodularity of a small incidence matrix")[
  Write the incidence matrix of the directed path $1 -> 2 -> 3$ and verify total unimodularity by checking its
  square minors. Identify the integral flow polyhedron for a unit flow from $1$ to $3$.
] <oc-u6-exer-incidence>

#exercise("A max-flow / cut pair")[
  In a network with arcs $s -> a$ capacity $3$, $s -> b$ capacity $2$, $a -> t$ capacity $2$, $b -> t$ capacity
  $3$, and $a -> b$ capacity $1$, give a feasible flow of value $5$ and a cut of capacity $5$.
] <oc-u6-exer-flow-cut>

#exercise("When a relaxation is exact")[
  Give a condition on a constraint matrix and right-hand side that makes every LP vertex integral. Explain why
  total unimodularity of $A$ alone is not enough if $b$ is nonintegral.
] <oc-u6-exer-integral>

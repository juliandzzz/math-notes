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

= Convex Geometry and Supporting Hyperplanes <oc-unit-convex-geometry>

In single- and multivariable calculus, setting the derivative to zero identifies candidates for an interior minimum, yet this test has two blind spots. First, for a nonconvex objective such as $f(x) = x^4 - 2x^2$, the local test $f'(x) = 0$ cannot distinguish a global minimum at $x = plus.minus 1$ from the local maximum at $x = 0$, nor can a tangent line at one point constrain the value of $f$ far away. Second, when a feasible region has boundary walls---for instance minimizing $f(x) = x$ over $x >= 0$---the minimum occurs at $x = 0$ where $f'(0) = 1 != 0$, because every feasible step points away from the wall.

What geometric property turns local derivative or separation data into a global inequality valid across the entire space? Convexity supplies that upgrade: any point outside a closed convex set can be strictly separated from it by a hyperplane, and any tangent plane to a differentiable convex function lies globally beneath its graph. Throughout this chapter, sets lie in $RR^n$ equipped with its Euclidean inner product and norm, and functions on an open convex set are real-valued unless explicitly extended to $+infinity$.

#prerequisites[
  - *Linear algebra (Part IV):* Finite-dimensional real vector spaces, linear independence, Euclidean inner products, Cauchy--Schwarz (#part-ref(<co3-thm-cauchy-schwarz>, [Part IV, Chapter 5])), and the real spectral theorem (#part-ref(<co3-thm-spectral-real>, [Part IV, Chapter 5])).
  - *Topology and real analysis (Parts V--VI):* Open, closed, and compact sets in $RR^n$ (#part-ref(<ra-u02-thm-heine-borel>, [Part VI's Heine--Borel theorem])), #part-ref(<ra-u03-thm-taylor>, [Part VI, Chapter 3's Taylor theorem]), #part-ref(<ra-u03-sec-multivariable>, [multivariable Fr#("\u{00E9}")chet differentiation and chain rule]), and #part-ref(<co4-u4-thm-projection>, [Part VI, Chapter 8's Hilbert-space projection theorem]).
  - *Informal intuition (for motivation only):* Visual analogies with polygons, disks, and tangent lines in the plane motivate the definitions below and are never used in place of formal proofs.
]

#reading-guide((
  ([Convex sets, cones, and Carath#("\u{00E9}")odory], [Boyd--Vandenberghe #link(<oc-ref-1>)[[1, Ch. 2, #("\u{00A7}")#("\u{00A7}")2.1--2.3]]], [@oc-u1-thm-caratheodory]),
  ([Projection, separation, and supporting hyperplanes], [Boyd--Vandenberghe #link(<oc-ref-1>)[[1, #("\u{00A7}")2.5]]], [@oc-u1-thm-separation]),
  ([Convex functions, epigraphs, and Jensen], [Boyd--Vandenberghe #link(<oc-ref-1>)[[1, #("\u{00A7}")#("\u{00A7}")3.1--3.2]]], [@oc-u1-prop-jensen]),
  ([Supporting inequalities, subgradients, strong convexity], [Boyd--Vandenberghe #link(<oc-ref-1>)[[1, #("\u{00A7}")#("\u{00A7}")3.1, 3.3, 9.1]]], [@oc-u1-thm-first-order]),
))

== Convex Sets, Cones, and Hulls <oc-u1-sec-sets>

As an informal picture, a set in $RR^2$ is convex if it has no dents or disconnected islands: whenever two points lie in the set, the straight path joining them stays inside. If a set contains a crescent or two separate disks, a chord connecting two points leaves the set, allowing averages of feasible choices to become infeasible. Formalizing this segment-closure property gives the basic geometric building block of optimization.

#definition("Convex combination and convex set")[
  Given $x_1, dots, x_m in RR^n$, a _convex combination_ is a sum $sum_(i=1)^m theta_i x_i$ with nonnegative weights $theta_i >= 0$ satisfying
  $
    sum_(i=1)^m theta_i = 1.
  $
  A set $C subset.eq RR^n$ is _convex_ if every line segment joining two points of $C$ stays in $C$:
  $
    C "is convex" quad <=> quad forall x, y in C, forall t in [0, 1], quad (1 - t) x + t y in C.
  $
] <oc-u1-def-convex-set>

Notice two conventions built into @oc-u1-def-convex-set: the empty set $emptyset$ and every singleton ${x}$ are vacuously convex, and the condition requires the *entire* line segment between $x$ and $y$ to belong to $C$ (testing only the midpoint $t = 1/2$ does not force convexity for arbitrary sets---for example, $QQ subset.eq RR$ is closed under midpoints yet not convex).

#example("Polyhedra, balls, and a nonconvex failure")[
  - *Half-spaces and polyhedra:* For nonzero $a in RR^n$ and $b in RR$, the closed half-space $H_- = {x in RR^n : a^T x <= b}$ is convex: if $a^T x <= b$ and $a^T y <= b$, then for $0 <= t <= 1$,
    $ a^T ((1 - t) x + t y) = (1 - t) a^T x + t a^T y <= (1 - t) b + t b = b. $
    Likewise, hyperplanes ${x : a^T x = b}$ and Euclidean norm balls ${x : norm(x - x_0) <= r}$ are convex (the ball by the triangle inequality).
  - *Failure for unions and circles:* The unit circle $S^1 = {(x_1, x_2) : x_1^2 + x_2^2 = 1}$ fails convexity because $(1, 0)$ and $(-1, 0)$ lie in $S^1$ while their midpoint $(0, 0)$ does not. Similarly, the union of two disjoint intervals $[0, 1] union [2, 3]$ is not convex.
] <oc-u1-ex-sets>

To compare arbitrary sets with their convex envelopes and to analyze constraint directions in Chapters 2, 3, and 5, we also record affine combinations, convex hulls, and cones.

#definition("Affine combination, convex hull, and cone")[
  Let $S subset.eq RR^n$.
  + An _affine combination_ of $x_1, dots, x_m in S$ is $sum_(i=1)^m theta_i x_i$ with $sum_(i=1)^m theta_i = 1$ (weights may be negative). The _affine hull_ is
    $
      op("aff") S &= { sum_(i=1)^m theta_i x_i : m >= 1, thin x_i in S, thin theta_i in RR, \
        &wide quad sum_(i=1)^m theta_i = 1 }.
    $
  + The _convex hull_ $op("conv") S$ is the set of all finite convex combinations of points of $S$:
    $
      op("conv") S &= { sum_(i=1)^m theta_i x_i : m >= 1, thin x_i in S, thin theta_i >= 0, \
        &wide quad sum_(i=1)^m theta_i = 1 }.
    $
  + A set $K subset.eq RR^n$ is a _cone_ if it is closed under nonnegative scaling, and a _convex cone_ if it is closed under nonnegative linear combinations:
    $
      K "is a cone" &<=> forall x in K, forall theta >= 0, quad theta x in K, \
      K "is a convex cone" &<=> forall x_1, x_2 in K, forall theta_1, theta_2 >= 0, \
        &wide theta_1 x_1 + theta_2 x_2 in K.
    $
] <oc-u1-def-hull-cone>

Even when $S subset.eq RR^n$ has infinitely many points, a single point $x in op("conv") S$ never needs arbitrarily many generators: dimension caps the count at $n + 1$.

#theorem("Carath\u{00E9}odory's theorem")[
  Let $S subset.eq RR^n$. Every $x in op("conv") S$ can be written as a convex combination of at most $n + 1$ points of $S$:
  $
    forall x in op("conv") S, exists r in {1, dots, n + 1}, exists s_1, dots, s_r in S, \
    exists theta_1, dots, theta_r >= 0, quad (sum_(i=1)^r theta_i = 1 and x = sum_(i=1)^r theta_i s_i).
  $
] <oc-u1-thm-caratheodory>

*Proof strategy.* Start from any finite convex combination representing $x$ and discard points with zero weight. Whenever more than $n + 1$ points carry positive weights, their difference vectors from the first point are linearly dependent in $RR^n$, producing a zero-sum linear shift that drives at least one positive weight to zero while keeping all remaining weights nonnegative and summing to $1$.

#proof[
  By @oc-u1-def-hull-cone, $x = sum_(i=1)^m theta_i s_i$ for some finite $m >= 1$, $s_i in S$, $theta_i >= 0$, and $sum_(i=1)^m theta_i = 1$. Discarding terms with $theta_i = 0$ leaves a representation $x = sum_(i=1)^r theta_i s_i$ with all $theta_i > 0$. If $r <= n + 1$, we are done.

  Suppose $r > n + 1$. Then the $r - 1 > n$ vectors $s_2 - s_1, dots, s_r - s_1$ in $RR^n$ are linearly dependent, so there exist scalars $alpha_2, dots, alpha_r$, not all zero, such that $sum_(i=2)^r alpha_i (s_i - s_1) = 0$. Setting $alpha_1 = -sum_(i=2)^r alpha_i$ gives scalars $alpha_1, dots, alpha_r$ not all zero satisfying
  $
    sum_(i=1)^r alpha_i = 0 quad "and" quad sum_(i=1)^r alpha_i s_i = 0.
  $
  Because the $alpha_i$ sum to zero and are not all zero, at least one $alpha_i$ is strictly positive. Define
  $
    t = min { theta_i / alpha_i : alpha_i > 0 } > 0,
  $
  and set $theta'_i = theta_i - t alpha_i$ for $i = 1, dots, r$. For indices with $alpha_i <= 0$, $theta'_i >= theta_i > 0$; for indices with $alpha_i > 0$, the choice of $t$ ensures $theta'_i >= 0$ with equality for at least one index attaining the minimum. Moreover,
  $
    sum_(i=1)^r theta'_i = sum_(i=1)^r theta_i - t sum_(i=1)^r alpha_i = 1, quad sum_(i=1)^r theta'_i s_i = sum_(i=1)^r theta_i s_i - t sum_(i=1)^r alpha_i s_i = x.
  $
  Dropping the zeroed weights yields a convex combination for $x$ with at most $r - 1$ points. Repeating this reduction finitely many times produces a representation with at most $n + 1$ points.
]

#example("Sharpness of Carath\u{00E9}odory's bound")[
  In $RR^2$, let $S = {(0, 0), (1, 0), (0, 1)}$. The centroid $x = (1/3, 1/3)$ lies in $op("conv") S$ using all $3 = 2 + 1$ vertices with weights $1/3$. Every convex combination of only two vertices lies on a boundary edge of the triangle, so $r = n + 1 = 3$ cannot be reduced in general.
] <oc-u1-ex-caratheodory>

Two structural operations construct almost all feasible sets in optimization---including polyhedra (Chapter 5), second-order cones, and epigraphs---without rechecking segments by hand.

#proposition("Convexity is preserved by affine preimages and intersections")[
  If each $C_alpha subset.eq RR^n$ in an arbitrary family is convex, then $inter.big_alpha C_alpha$ is convex. If $C subset.eq RR^m$ is convex and $A : RR^n -> RR^m$ is affine ($A(x) = M x + b$), then the preimage ${x in RR^n : A(x) in C}$ is convex.
] <oc-u1-prop-set-operations>

#proof[
  If $x, y in inter.big_alpha C_alpha$ and $0 <= t <= 1$, convexity of each $C_alpha$ places $(1 - t)x + t y$ in every $C_alpha$, hence in the intersection. For the preimage, if $A(x), A(y) in C$, affinity gives $A((1 - t)x + t y) = (1 - t)A(x) + t A(y)$, which belongs to $C$ by convexity of $C$.
]

Thus any polyhedron---defined as an intersection of finitely many closed half-spaces and hyperplanes---is both closed (as an intersection of closed sets) and convex, a fact used throughout Chapter 5.

== Separation and Projection <oc-u1-sec-separation>

Given a point $p in RR^n$ and a convex feasible set $C$, how can we *prove* that $p in.not C$ in one linear test? If there exists a vector $v != 0$ such that $v^T z < v^T p$ for all $z in C$ (or $v^T z <= b < v^T p$), then evaluating a single inner product immediately rules out $p in C$. Finding that vector $v$ rests on orthogonal projection onto $C$.

#recall("Hilbert-space projection theorem")[
  Because $RR^n$ with $x dot y = x^T y$ is a finite-dimensional real Hilbert space, #part-ref(<co4-u4-thm-projection>, [the Hilbert-space projection theorem in Part VI, Chapter 8]) guarantees that for any nonempty closed convex set $C subset.eq RR^n$ and any $p in RR^n$, there exists a unique closest point $y in C$ minimizing $norm(p - z)$, characterized by the variational inequality $(p - y)^T (z - y) <= 0$ for all $z in C$.
]

#theorem("Projection gives a separating hyperplane")[
  Let $C subset.eq RR^n$ be nonempty, closed, and convex, and let $p in.not C$. Let $y in C$ be the unique closest point to $p$ in $C$, given by #part-ref(<co4-u4-thm-projection>, [the Hilbert-space projection theorem in Part VI, Chapter 8]). With $v = p - y$ and $alpha = (v^T y + v^T p)/2$, we have
  $
    v != 0 quad "and" quad forall z in C, quad v^T z <= v^T y < alpha < v^T p.
  $
  Thus the hyperplane ${x in RR^n : v^T x = alpha}$ strictly separates $p$ from $C$.
] <oc-u1-thm-separation>

#proof[
  Let $y in C$ be the projection of $p$ onto $C$. By the variational characterization in #part-ref(<co4-u4-thm-projection>, [Part VI, Chapter 8's projection theorem]), $(p - y)^T (z - y) <= 0$ for every $z in C$, which rearranges to $v^T z <= v^T y$. Since $p in.not C$ while $y in C$, we have $v = p - y != 0$, so $norm(v)^2 > 0$ and
  $
    v^T p = v^T (y + v) = v^T y + norm(v)^2 > v^T y.
  $
  Setting $alpha = (v^T y + v^T p)/2$ gives $v^T z <= v^T y < alpha < v^T p$ for all $z in C$.
]

Every hypothesis of @oc-u1-thm-separation is essential: dropping either closedness or convexity allows separation to fail.

#example("Why closedness and convexity are required for strict separation")[
  - *Failure without closedness:* Let $C = (0, 1) subset.eq RR$ and $p = 1 in.not C$. Every linear functional $v x$ ($v != 0$) maps $(0, 1)$ onto an interval whose closure contains $v$, so no $v$ satisfies $v z <= b < v dot 1$ for all $z in (0, 1)$: there is no strict separating gap, and no closest point in $C$ exists.
  - *Failure without convexity:* Let $C = S^1 subset.eq RR^2$ be the unit circle (closed and nonempty, but not convex) and $p = (0, 0) in.not C$. Every point on $S^1$ has distance $1$ from $p$, so the projection is not unique, and for every $v != 0$ the point $v / norm(v) in C$ satisfies $v^T (v / norm(v)) = norm(v) > 0 = v^T p$, ruling out separation.
] <oc-u1-ex-separation-failure>

#example("A projected point separates from a half-space")[
  Take $C = {(x_1, x_2) : x_1 <= 0}$ and $p = (2, 1)$. The closest point in $C$ is $y = (0, 1)$, so $v = p - y = (2, 0)$. Every $z in C$ satisfies $v^T z = 2 z_1 <= 0 = v^T y$, whereas $v^T p = 4$. The vertical line $x_1 = 0$ supports $C$ at $y$, and $x_1 = 1$ strictly separates $p$ from $C$.
] <oc-u1-ex-projection>

#figure(
  cetz.canvas(length: 1cm, {
    import cetz.draw: *

    let boundary = rgb("#1d4ed8")
    let vector = rgb("#c2410c")

    rect((-2.4, -0.45), (0, 2.2), fill: rgb("#eaf2fb"), stroke: none)
    line((-2.4, 0), (3, 0), stroke: rgb("#374151") + 0.7pt, mark: (end: "stealth"))
    line((0, -0.45), (0, 2.2), stroke: boundary + 1pt, mark: (end: "stealth"))
    line((0, 1), (2, 1), stroke: vector + 1.2pt, mark: (end: "stealth"))

    circle((0, 1), radius: 3.2pt, fill: boundary, stroke: white + 0.5pt)
    circle((2, 1), radius: 3.2pt, fill: vector, stroke: white + 0.5pt)

    content((-1.8, 1.7), text(size: 10pt, fill: boundary)[$C$], anchor: "mid")
    content((0.1, -0.3), text(size: 8pt, fill: boundary)[$x_1=0$], anchor: "west")
    content((3, 0), [$x_1$], anchor: "west")
    content((0.1, 2.2), [$x_2$], anchor: "south")
    content((-0.1, 0.72), text(size: 9pt, fill: boundary)[$y=(0,1)$], anchor: "east")
    content((2.1, 0.72), text(size: 9pt, fill: vector)[$p=(2,1)$], anchor: "west")
    content((1.4, 1.35), text(size: 9pt, fill: vector)[$v=p-y=(2,0)$], anchor: "south")
  }),
  caption: [Projection onto the half-space and the separating normal vector.],
  kind: "diagram",
  supplement: [Diagram],
  placement: none,
) <oc-u1-fig-projection-separation>

What happens when $x_0$ is not strictly outside $C$, but sits on its boundary $op("bd") C = overline(C) without op("int") C$? Strict separation fails, yet passing to a limit of exterior normal vectors still produces a hyperplane holding $C$ on one closed side.

#definition("Supporting hyperplane")[
  Let $C subset.eq RR^n$ be nonempty and let $x_0 in op("bd") C$. A hyperplane $H = {x in RR^n : v^T x = v^T x_0}$ ($v != 0$) is a _supporting hyperplane_ to $C$ at $x_0$ if $C$ lies entirely in one closed half-space bounded by $H$:
  $
    H "supports" C "at" x_0 quad <=> quad (v != 0 and forall x in C, quad v^T x <= v^T x_0).
  $
] <oc-u1-def-supporting-hyperplane>

#theorem("Supporting hyperplane theorem")[
  Let $C subset.eq RR^n$ be nonempty and convex, and let $x_0 in op("bd") C$. Then $C$ has a supporting hyperplane at $x_0$:
  $
    exists v in RR^n without {0}, forall x in C, quad v^T x <= v^T x_0.
  $
] <oc-u1-thm-supporting-hyperplane>

*Proof strategy.* First verify that the closure $overline(C)$ is convex and that $x_0$ cannot lie in the interior of $overline(C)$ (otherwise a small simplex around $x_0$ in $overline(C)$ could be perturbed into $C$, placing $x_0 in op("int") C$). Hence a sequence $p_k in.not overline(C)$ converges to $x_0$; separating each $p_k$ from $overline(C)$ gives unit normals on the compact unit sphere whose limit supports $C$ at $x_0$.

#proof[
  First, $overline(C)$ is convex: if $x, y in overline(C)$, choose sequences $x_k -> x$ and $y_k -> y$ in $C$; then $(1 - t)x_k + t y_k in C$ converges to $(1 - t)x + t y in overline(C)$ for $0 <= t <= 1$.

  We claim $x_0 in.not op("int") overline(C)$. Suppose to the contrary that $B(x_0, delta) subset.eq overline(C)$ for some $delta > 0$. Set $r = delta / (2 sqrt(n))$ and choose $w_j = x_0 + r e_j$ ($j = 1, dots, n$) and $w_0 = x_0 - r sum_(j=1)^n e_j$ inside $B(x_0, delta)$, so $x_0 = (1/(n + 1)) sum_(j=0)^n w_j$. The $(n+1) times (n+1)$ matrix with columns $(w_j, 1)^T$ is invertible because $w_1 - w_0, dots, w_n - w_0$ form a basis of $RR^n$. Since matrix inversion depends continuously on matrix entries, choosing $c_j in C$ sufficiently close to $w_j$ keeps that matrix invertible and forces the unique weights solving $sum_(j=0)^n theta_j c_j = y$, $sum_(j=0)^n theta_j = 1$ to stay strictly positive for all $y$ in some open ball $B(x_0, rho)$. Then $B(x_0, rho) subset.eq op("conv"){c_0, dots, c_n} subset.eq C$, contradicting $x_0 in op("bd") C$.

  Because $x_0 in.not op("int") overline(C)$, every ball $B(x_0, 1/k)$ ($k >= 1$) contains a point $p_k in.not overline(C)$. Applying @oc-u1-thm-separation to the closed convex set $overline(C)$ and $p_k$ produces $y_k in overline(C)$ with $p_k - y_k != 0$ such that the unit normal $u_k = (p_k - y_k) / norm(p_k - y_k)$ satisfies
  $
    u_k^T z <= u_k^T p_k quad (z in overline(C)).
  $
  The unit sphere ${u in RR^n : norm(u) = 1}$ is closed and bounded in $RR^n$, hence compact by #part-ref(<ra-u02-thm-heine-borel>, [Part VI's Heine--Borel theorem]). Passing to a convergent subsequence $u_(k_j) -> v$ gives $norm(v) = 1$ (so $v != 0$). Since $p_(k_j) -> x_0$, letting $j -> infinity$ yields $v^T z <= v^T x_0$ for every $z in overline(C)$, and hence for every $z in C$.
]

== Convex Functions and Epigraphs <oc-u1-sec-functions>

Convexity passes from sets to functions via the region sitting on or above a function's graph. Viewing a function through this higher-dimensional set converts algebraic function inequalities into supporting hyperplanes.

#definition("Convex function and epigraph")[
  Let $C subset.eq RR^n$ be a convex set. A function $f : C -> RR$ is _convex_ if every chord on its graph lies on or above the graph, _strictly convex_ if strict inequality holds on open chords between distinct points, and $g : C -> RR$ is _concave_ if $-g$ is convex; the _epigraph_ of $f$ is the set of points on or above its graph:
  $
    f "is convex" &<=> forall x, y in C, forall t in [0, 1], \
      &wide f((1 - t) x + t y) <= (1 - t) f(x) + t f(y), \
    f "is strictly convex" &<=> forall x, y in C, forall t in (0, 1), \
      &wide (x != y ==> f((1 - t) x + t y) < (1 - t) f(x) + t f(y)), \
    g "is concave" &<=> -g "is convex", \
    op("epi") f &= { (x, r) in C times RR : r >= f(x) }.
  $
] <oc-u1-def-convex-function>

#proposition("Epigraph and sublevel set characterization")[
  A function $f : C -> RR$ on a convex set $C subset.eq RR^n$ is convex iff its epigraph $op("epi") f subset.eq RR^(n+1)$ is convex, and convexity of $f$ makes every sublevel set $S_alpha = {x in C : f(x) <= alpha}$ convex:
  $
    f "is convex" &<=> op("epi") f "is convex", \
    f "is convex" &==> forall alpha in RR, quad S_alpha = {x in C : f(x) <= alpha} "is convex".
  $
] <oc-u1-prop-epigraph>

#proof[
  Suppose $f$ is convex and $(x, r), (y, s) in op("epi") f$. For $0 <= t <= 1$, convexity of $C$ puts $(1 - t)x + t y in C$, and
  $
    (1 - t) r + t s >= (1 - t) f(x) + t f(y) >= f((1 - t) x + t y),
  $
  so $((1 - t)x + t y, (1 - t)r + t s) in op("epi") f$. Conversely, if $op("epi") f$ is convex and $x, y in C$, then $(x, f(x))$ and $(y, f(y))$ lie in $op("epi") f$, so their convex combination $((1 - t)x + t y, (1 - t)f(x) + t f(y))$ lies in $op("epi") f$, giving the defining inequality of convexity. Finally, if $x, y in S_alpha$ and $0 <= t <= 1$, convexity of $f$ gives $f((1 - t)x + t y) <= (1 - t) alpha + t alpha = alpha$, so $S_alpha$ is convex.
]

The converse of the sublevel property fails: convex sublevel sets alone do *not* force $f$ to be convex. For example, $f(x) = sqrt(abs(x))$ on $RR$ has convex sublevel sets $[-alpha^2, alpha^2]$ for $alpha >= 0$, yet $f(0) = 0$ and $f(2) = sqrt(2)$ give $f(1) = 1 > (0 + sqrt(2))/2 approx 0.707$.

By induction, the two-point definition of convexity extends to arbitrary finite convex mixtures.

#proposition("Jensen's inequality for a finite mixture")[
  If $f : C -> RR$ is convex, $x_1, dots, x_m in C$, $theta_i >= 0$, and $sum_(i=1)^m theta_i = 1$, then
  $
    f(sum_(i=1)^m theta_i x_i) <= sum_(i=1)^m theta_i f(x_i).
  $
] <oc-u1-prop-jensen>

#proof[
  Induct on $m >= 1$. The case $m = 1$ is trivial ($theta_1 = 1$), and $m = 2$ is @oc-u1-def-convex-function. For $m >= 3$, if $theta_m = 1$ then all other $theta_i = 0$ and equality holds. If $theta_m < 1$, set $y = sum_(i=1)^(m-1) (theta_i / (1 - theta_m)) x_i$. Because the normalized weights $theta_i / (1 - theta_m)$ are nonnegative and sum to $1$, convexity of $C$ keeps $y in C$, and the two-point definition plus the induction hypothesis on $y$ yields
  $
    f(sum_(i=1)^m theta_i x_i) &= f((1 - theta_m) y + theta_m x_m) \
    &<= (1 - theta_m) f(y) + theta_m f(x_m) <= sum_(i=1)^m theta_i f(x_i).
  $
]

Just as intersections and affine preimages build convex sets, three operations generate convex functions cleanly without returning to the segment inequality.

#proposition("Operations preserving convexity")[
  + *Nonnegative weighted sums:* If $f_1, dots, f_m : C -> RR$ are convex and $w_1, dots, w_m >= 0$, then $sum_(i=1)^m w_i f_i$ is convex.
  + *Affine precomposition:* If $f : C -> RR$ is convex and $A(x) = M x + b$, then $x |-> f(M x + b)$ is convex on ${x : M x + b in C}$.
  + *Pointwise supremum:* If ${f_alpha}_(alpha in cal(A))$ is a family of convex functions on $C$ such that $f(x) = sup_(alpha in cal(A)) f_alpha (x) < infinity$ for all $x in C$, then $f$ is convex.
] <oc-u1-prop-func-operations>

#proof[
  Part (1) follows by summing $w_i f_i ((1 - t)x + t y) <= w_i ((1 - t)f_i (x) + t f_i (y))$. Part (2) uses affinity $A((1 - t)x + t y) = (1 - t)A(x) + t A(y)$. For part (3), $op("epi") f = inter.big_(alpha in cal(A)) op("epi") f_alpha$, which is convex by @oc-u1-prop-set-operations and @oc-u1-prop-epigraph.
]

By part (3), the pointwise *infimum* of a family of affine functions is concave---the exact mechanism that makes every Lagrange dual function concave in Chapter 3, even for nonconvex primal problems.

#example("A log-sum-exp epigraph is convex")[
  The log-sum-exp function $f : RR^n -> RR$ is defined by
  $
    f(x) = log(sum_(i=1)^m exp(a_i^T x + b_i)).
  $
  Writing $w_i = exp(a_i^T x + b_i) / sum_j exp(a_j^T x + b_j) > 0$ (so $sum_i w_i = 1$), direct differentiation gives $nabla f(x) = sum_i w_i a_i$ and Hessian quadratic form
  $
    d^T nabla^2 f(x) d = sum_(i=1)^m w_i (a_i^T d)^2 - (sum_(j=1)^m w_j a_j^T d)^2 = sum_(i=1)^m w_i (a_i^T d - overline(a)_d)^2 >= 0,
  $
  where $overline(a)_d = sum_j w_j a_j^T d$. Because $nabla^2 f(x)$ is globally positive semidefinite, @oc-u1-thm-second-order-convex below establishes that $f$ is convex and its epigraph $op("epi") f$ is convex.
] <oc-u1-ex-logsumexp>

== Supporting Inequalities and Strong Convexity <oc-u1-sec-supporting>

We now pass from segment inequalities to differential certificates: first-order tangent minorants, second-order Hessian curvature, and subgradients at kinks.

#recall("Multivariable derivative and chain rule")[
  By #part-ref(<ra-u03-sec-multivariable>, [Part VI, Chapter 3's multivariable differentiation theory]), if $f : U -> RR$ is differentiable on an open set $U subset.eq RR^n$, its Fr#("\u{00E9}")chet derivative at $x$ is the linear map $h |-> nabla f(x)^T h$, and for any $C^1$ path $gamma(t)$ in $U$, the composite $phi(t) = f(gamma(t))$ satisfies $phi'(t) = nabla f(gamma(t))^T gamma'(t)$.
]

#theorem("First-order characterization on an open convex domain")[
  Let $C subset.eq RR^n$ be open and convex and let $f : C -> RR$ be differentiable. Then $f$ is convex iff its first-order Taylor minorant holds everywhere:
  $
    f "is convex" quad <=> quad forall x, y in C, quad f(y) >= f(x) + nabla f(x)^T (y - x).
  $
] <oc-u1-thm-first-order>

#proof[
  Suppose $f$ is convex and fix $x, y in C$. For $0 < t <= 1$, convexity gives $f(x + t(y - x)) <= (1 - t) f(x) + t f(y)$, so
  $
    (f(x + t(y - x)) - f(x)) / t <= f(y) - f(x).
  $
  With $phi(t) = f(x + t(y - x))$, the chain rule gives $phi'(0) = nabla f(x)^T (y - x)$, so letting $t arrow.b 0$ yields $nabla f(x)^T (y - x) <= f(y) - f(x)$.

  Conversely, assume the supporting inequality holds for all pairs in $C$. Fix $x, y in C$, $0 <= t <= 1$, and set $z = (1 - t) x + t y in C$. Applying the inequality based at $z$ to $x$ and $y$ gives
  $
    f(x) &>= f(z) + nabla f(z)^T (x - z), \
    f(y) &>= f(z) + nabla f(z)^T (y - z).
  $
  Multiplying the first inequality by $1 - t >= 0$, the second by $t >= 0$, and adding makes the gradient terms cancel because $(1 - t)(x - z) + t(y - z) = 0$, leaving $(1 - t) f(x) + t f(y) >= f(z)$.
]

Geometrically, @oc-u1-thm-first-order says that the affine tangent function $y |-> f(x) + nabla f(x)^T (y - x)$ supports $op("epi") f$ from below everywhere on $C$. When $f$ is twice continuously differentiable, this global supporting property reduces to positive semidefiniteness of the Hessian matrix.

#theorem("Second-order Hessian characterization")[
  Let $C subset.eq RR^n$ be open and convex and let $f : C -> RR$ be twice continuously differentiable. Then $f$ is convex iff $nabla^2 f(x)$ is symmetric positive semidefinite for every $x in C$:
  $
    f "is convex" quad <=> quad forall x in C, forall d in RR^n, quad d^T nabla^2 f(x) d >= 0.
  $
] <oc-u1-thm-second-order-convex>

*Proof strategy.* Reduce to one variable along line segments $x + t d$, comparing @oc-u1-thm-first-order against Taylor's second-order remainder from #part-ref(<ra-u03-thm-taylor>, [Part VI, Chapter 3]).

#proof[
  First, symmetry of $nabla^2 f(x)$ holds by equality of mixed partial derivatives (#part-ref(<ra-u03-sec-multivariable>, [Part VI, Chapter 3 multivariable calculus])). Suppose $f$ is convex and fix $x in C$ and $d in RR^n$. Because $C$ is open, $phi(t) = f(x + t d)$ is defined and $C^2$ on $(-delta, delta)$ for some $delta > 0$, with $phi'(0) = nabla f(x)^T d$ and $phi''(0) = d^T nabla^2 f(x) d$. By @oc-u1-thm-first-order and #part-ref(<ra-u03-thm-taylor>, [Taylor's theorem in Part VI, Chapter 3]),
  $
    phi(0) + phi'(0) t <= phi(t) = phi(0) + phi'(0) t + (1/2) phi''(0) t^2 + o(t^2)
  $
  as $t -> 0$. Subtracting $phi(0) + phi'(0) t$, dividing by $t^2 > 0$, and letting $t -> 0$ gives $d^T nabla^2 f(x) d = phi''(0) >= 0$.

  Conversely, suppose $nabla^2 f(z)$ is positive semidefinite for all $z in C$. Fix $x, y in C$ and set $psi(t) = f(x + t(y - x))$ on $[0, 1]$. By the chain rule, $psi'(0) = nabla f(x)^T (y - x)$ and $psi''(t) = (y - x)^T nabla^2 f(x + t(y - x))(y - x) >= 0$ for $t in [0, 1]$. Taylor's theorem gives $xi in (0, 1)$ such that
  $
    f(y) = psi(1) = psi(0) + psi'(0) + (1/2) psi''(xi) >= f(x) + nabla f(x)^T (y - x).
  $
  By @oc-u1-thm-first-order, $f$ is convex.
]

Many convex objectives in optimization---such as the $ell_1$-norm $abs(x)$ or hinge loss $max(0, 1 - x)$---have kinks where the gradient fails to exist. Replacing the unique tangent plane by all supporting affine minorants recovers the global optimality test without differentiability.

#definition("Subgradient and subdifferential")[
  Let $f : C -> RR$ be convex on a convex set $C subset.eq RR^n$ and let $x in C$. A vector $g in RR^n$ is a _subgradient_ of $f$ at $x$ if $f(y) >= f(x) + g^T (y - x)$ for every $y in C$; the _subdifferential_ $partial f(x)$ collects all subgradients of $f$ at $x$:
  $
    partial f(x) = { g in RR^n : forall y in C, quad f(y) >= f(x) + g^T (y - x) }.
  $
] <oc-u1-def-subgradient>

#example("Subdifferential of the absolute value")[
  For $f(x) = abs(x)$ on $RR$, suppose $x > 0$ and $g in partial f(x)$, so $abs(y) >= x + g(y - x)$ for all $y in RR$. Testing from both sides gives
  $
    y = 0 &==> 0 >= x - g x ==> g >= 1, \
    y = 2x &==> 2x >= x + g x ==> g <= 1.
  $
  Thus $g = 1$ is the only candidate, and indeed $abs(y) >= y = x + 1 dot (y - x)$ holds for every $y in RR$, so $partial f(x) = {1}$. Similarly, $partial f(x) = {-1}$ for $x < 0$. At the kink $x = 0$, the inequality becomes $abs(y) >= g y$ for all $y in RR$, which holds iff $abs(g) <= 1$; hence $partial f(0) = [-1, 1]$.
] <oc-u1-ex-abs-subgrad>

#proposition("Subgradient support and Fermat criterion")[
  For a convex function $f : C -> RR$ on a convex set $C$ and any $x, x^* in C$,
  $
    g in partial f(x) &<=> forall y in C, quad f(y) >= f(x) + g^T (y - x), \
    x^* in op("argmin")_C f &<=> 0 in partial f(x^*).
  $
  When $f$ is differentiable on an open convex set $C$, $partial f(x) = {nabla f(x)}$, so $nabla f(x^*) = 0$ is necessary and sufficient for global optimality.
] <oc-u1-prop-subgradient>

#proof[
  The equivalence restates @oc-u1-def-subgradient. Taking $g = 0$ yields $f(y) >= f(x^*)$ for every $y in C$, which is precisely $x^* in op("argmin")_C f$. If $f$ is differentiable on open $C$, @oc-u1-thm-first-order places $nabla f(x) in partial f(x)$; conversely, if $g in partial f(x)$, testing $y = x plus.minus t d$ for small $t > 0$ gives $plus.minus t g^T d <= f(x plus.minus t d) - f(x) = plus.minus t nabla f(x)^T d + o(t)$, forcing $g^T d = nabla f(x)^T d$ for every $d in RR^n$, hence $g = nabla f(x)$.
]

Notice the asymmetry between convex and nonconvex objectives: without convexity, $nabla f(x^*) = 0$ need not produce even a local minimum, and at a boundary point of a constrained convex set, $nabla f(x^*)$ need not vanish---only the supporting condition against feasible points $y in C$ holds (Chapter 2).

Plain convexity still permits flat plateaus where minimizers are nonunique (such as a constant function). Upgrading the affine lower bound to a quadratic lower bound enforces curvature and uniqueness.

#definition("Strong convexity")[
  Let $C subset.eq RR^n$ be convex and $mu > 0$. A function $f : C -> RR$ is _$mu$-strongly convex_ if the shifted function $h(x) = f(x) - (mu/2) norm(x)^2$ is convex on $C$:
  $
    forall x, y in C, forall t in [0, 1], quad h((1 - t) x + t y) <= (1 - t) h(x) + t h(y).
  $
] <oc-u1-def-strong-convexity>

#proposition("Quadratic lower bound, uniqueness, and Hessian test")[
  Let $C subset.eq RR^n$ be open and convex, $mu > 0$, and $f : C -> RR$.
  + If $f$ is differentiable, $f$ is $mu$-strongly convex iff
    $
      forall x, y in C, quad f(y) >= f(x) + nabla f(x)^T (y - x) + (mu / 2) norm(y - x)^2.
    $
  + Any $mu$-strongly convex function on a convex set $C$ has at most one minimizer on $C$:
    $
      forall x_1, x_2 in op("argmin")_C f, quad x_1 = x_2.
    $
  + If $f$ is twice continuously differentiable, $f$ is $mu$-strongly convex iff $nabla^2 f(x) - mu I$ is positive semidefinite for every $x in C$:
    $
      forall x in C, forall d in RR^n, quad d^T nabla^2 f(x) d >= mu norm(d)^2.
    $
] <oc-u1-prop-strong-convexity>

#proof[
  Let $h(x) = f(x) - (mu/2) norm(x)^2$, so $nabla h(x) = nabla f(x) - mu x$. Applying @oc-u1-thm-first-order to $h$ gives
  $
    f(y) - (mu/2) norm(y)^2 >= f(x) - (mu/2) norm(x)^2 + (nabla f(x) - mu x)^T (y - x),
  $
  and expanding $(mu/2)(norm(y)^2 - norm(x)^2 - 2 x^T (y - x)) = (mu/2) norm(y - x)^2$ proves (1). For (2), if $x_1 != x_2$ both attained the infimum $p^*$ of $f$ on $C$, convexity of $h$ at $t = 1/2$ yields
  $
    f((x_1 + x_2)/2) <= (1/2) f(x_1) + (1/2) f(x_2) - (mu/8) norm(x_1 - x_2)^2 < p^*,
  $
  a contradiction. Part (3) follows by applying @oc-u1-thm-second-order-convex to $h$, whose Hessian is $nabla^2 f(x) - mu I$.
]

Uniqueness in part (2) does not by itself imply existence on nonclosed domains (for instance, $(x - 1)^2$ on $(1, 2)$ has no minimizer). Chapter 2 proves attainment and uniqueness for a differentiable strongly convex function on $RR^n$ minimized over a nonempty closed convex set.

#remark("A Hessian can be inconclusive")[
  For $f(x) = x^4$, $f''(0) = 0$, yet $0$ is a strict global minimizer ($f$ is convex, though not strongly convex). For $f(x) = -x^4$, the same zero Hessian occurs at a strict local maximum. Checking positive definiteness at a single point gives only local information (Chapter 2), whereas global strong convexity requires the curvature bound everywhere on $C$.
] <oc-u1-rem-hessian>

Returning to the opening question, convex geometry turns local data into global statements through two complementary mechanisms: @oc-u1-thm-separation and @oc-u1-thm-supporting-hyperplane certify membership and boundaries by global linear inequalities, while @oc-u1-thm-first-order and @oc-u1-prop-subgradient turn tangents and subgradients into global lower bounds across the domain.

#key-idea[
  A set is convex when it contains every segment between its points; a function is convex when its epigraph is a convex set. By projection onto closed convex sets, strict separation and supporting hyperplanes turn local geometry into global linear lower bounds---upgrading stationarity to global optimality and quadratic curvature to uniqueness.
]

#reference-note[
  Convex sets, Carath#("\u{00E9}")odory's theorem, and hyperplane separation follow Boyd and Vandenberghe, *Convex Optimization* #link(<oc-ref-1>)[[1, Ch. 2]]; convex functions, epigraphs, first- and second-order characterizations, and strong convexity follow #link(<oc-ref-1>)[[1, Ch. 3, #("\u{00A7}")#("\u{00A7}")3.1--3.3]] and #link(<oc-ref-1>)[[1, #("\u{00A7}")9.1]]. Carath#("\u{00E9}")odory's theorem, the supporting hyperplane theorem, and the second-order Hessian characterization are proved in full above.
]

== Exercises

#exercise("Convex hull from finite mixtures (foundational)")[
  Prove that the set of all finite convex combinations of a set $S subset.eq RR^n$ is convex, and is contained in every convex set containing $S$.
] <oc-u1-exer-convex-hull>

#exercise("Affine images")[
  If $C$ is convex and $A$ is affine, prove $A(C)$ is convex. Give a nonconvex set whose image under a constant affine map is convex.
] <oc-u1-exer-affine-image>

#exercise("A supporting line")[
  For $C = {(x, y) : y >= x^2}$, find a supporting line at $(a, a^2)$ and prove that the entire epigraph lies on one side.
] <oc-u1-exer-support-line>

#exercise("Convexity of a quadratic form")[
  Let $Q$ be a real symmetric matrix. Show $x^T Q x$ is convex iff $Q$ is positive semidefinite. Explain why $Q$ positive definite gives a unique minimizer at $0$.
] <oc-u1-exer-quadratic-form>

#exercise("Strict separation needs a hypothesis")[
  Give two disjoint convex sets in $RR$ that cannot be strictly separated by a positive gap. Which compactness/closedness hypothesis in the projection theorem fails?
] <oc-u1-exer-separation-limit>

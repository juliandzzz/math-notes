#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, proof, proof-sketch, recall, reference-note, solution, lean-source
#import "/notes/parts/05-topology-homology/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Metric and Topological Spaces <co3-unit-topology>

In multivariable calculus, continuity of a map $f : RR^n -> RR^m$ and convergence $x_k -> x$ are defined through Euclidean distance and open balls. Yet replacing Euclidean distance on $RR^n$ by the taxicab distance $sum_(i=1)^n abs(x_i - y_i)$ or the sup distance $max_(1 <= i <= n) abs(x_i - y_i)$ changes the shape of every ball from a sphere to a diamond or a cube while leaving every convergent sequence and every continuous function completely unchanged. Stranger still, on $RR$ the bounded distance $d' (x, y) = abs(arctan x - arctan y)$ produces the same convergent sequences and continuous maps as $abs(x - y)$, even though $x_k = k$ is Cauchy for $d'$ and unbounded for $abs(x - y)$.

Worse failures appear when we glue points together: identifying $x tilde y$ on $RR$ whenever $x - y in QQ$, or gluing two copies of $RR$ at every point except $0$, yields spaces in which sequences can converge to two distinct limits at once and no distance function can reproduce the open sets at all. Which structural properties actually govern continuity, convergence, connectedness, and separation once numerical distances are discarded---and which spaces still admit continuous "blending weights" capable of assembling locally defined functions or metrics into global ones?

#prerequisites[
  - *Formal Part I Core:* Sets, power sets, arbitrary unions and finite intersections, equivalence relations and quotient sets, and preimages of functions (#part-ref(<co2>, [Part I Chapter 2]), #part-ref(<co3>, [Chapter 3]), #part-ref(<co4>, [Chapter 4])).
  - *Formal Part II Core (used in @co3-sec-top-categorical):* Categories, functors, products, and universal properties (#part-ref(<co2-unit-categories>, [Part II Chapter 1]), #part-ref(<co2-unit-functors>, [Chapter 2]), #part-ref(<co2-unit-limits>, [Chapter 4])).
  - *Informal intuition (for motivation only):* Undergraduate real-line completeness (suprema of bounded nonempty subsets of $RR$), elementary calculus bounds ($abs(arctan x) < pi slash 2$), and $epsilon$-$delta$ continuity on $RR^n$ motivate definitions and examples; completeness of $RR$ is formalized in #part-ref(<ra-u01>, [Part VI Chapter 1]) and compactness for analysis in #part-ref(<co3-sec-compact>, [Part VI Chapter 2]).
]

#reading-guide((
  ([Metric spaces and the metric topology], [Raksit, MIT 18.901 (Fall 2024), L1--L2], [@co3-sec-metric]),
  ([Open sets, bases, and closure], [18.901, L3--L4], [@co3-sec-spaces]),
  ([Continuity, homeomorphisms, pasting], [18.901, L4], [@co3-sec-continuity]),
  ([Subspace, product, and quotient topologies], [18.901, L5--L6], [@co3-sec-constructions]),
  ([Connectedness and path-connectedness], [18.901, L9], [@co3-sec-connected]),
  ([Separation axioms $T_0$--$T_4$], [18.901, L3, L10; Morris, Ch. 10], [@co3-sec-separation]),
  ([Paracompactness and partitions of unity], [18.901, L7--L8, L10--L11; Morris, Ch. 10], [@co3-sec-paracompact]),
  ([Metric vs. topological properties], [18.901, L1--L6], [@co3-sec-structural, @co3-sec-top-categorical]),
))

Throughout this chapter, a metric space is a pair $(X, d)$, and omitting $d$ refers to its induced topology. Because the 18.901 notes define $T_1$ (L3) and normality (L10) while using Hausdorff implicitly, $T_2$ and the full implication chain $T_4 => T_3 => T_2 => T_1 => T_0$ are written out here; compactness and Urysohn's lemma are developed inline in @co3-sec-paracompact to establish paracompactness and continuous partitions of unity from zero for manifolds in Part IX, while compactness for real analysis is revisited in #part-ref(<co3-sec-compact>, [Part VI Chapter 2]) and general metrization in #note-ref(<ext3E>, [the Extended Note on separation and metrization in Part VI]).

== Metrics and the Metric Topology <co3-sec-metric>

To isolate which analytic properties depend on exact numerical distances and which depend only on nearness, we begin by axiomatizing distance functions and extracting their open sets.

#definition("Metric space")[
  A _metric_ on a set $X$ is a function $d : X times X -> RR$ that is (i) nonnegative and definite, (ii) symmetric, and (iii) satisfies the triangle inequality: for all $x, y, z in X$,
  $
    &"(i)" quad d (x, y) >= 0 " and " (d (x, y) = 0 <=> x = y), \
    &"(ii)" quad d (x, y) = d (y, x), \
    &"(iii)" quad d (x, z) <= d (x, y) + d (y, z).
  $

  A _metric space_ is a pair $(X, d)$ with underlying set $X$ and distance $d$. For $x in X$ and $r > 0$, the _open ball_ of radius $r$ centered at $x$ is $B (x, r) = {y in X : d (x, y) < r}$. A map $f : (X, d) -> (Y, e)$ is an _isometry_ when it preserves distances between every pair of points:
  $ forall x, y in X, quad e (f (x), f (y)) = d (x, y). $
] <co3-def-metric>

Each axiom in @co3-def-metric prevents a concrete pathology: dropping $d (x, y) = 0 => x = y$ yields a _pseudometric_ in which distinct points cannot be separated, dropping symmetry yields a _quasimetric_ where neighborhoods need not be mutual, and the triangle inequality (iii) is precisely what allows open balls to be nested inside intersections of other open balls. A single underlying set admits metrics with markedly different ball shapes and scales.

#example([Euclidean, taxicab and sup metrics on $RR^n$])[
  On $RR^n$ the Euclidean, taxicab, and sup metrics are:
  $
    d_2 (x, y) &= sqrt(sum_(i=1)^n (x_i - y_i)^2) \
    d_1 (x, y) &= sum_(i=1)^n abs(x_i - y_i) \
    d_infinity (x, y) &= max_(1 <= i <= n) abs(x_i - y_i).
  $
  The triangle inequality for $d_2$ follows by expanding $norm(u + v)^2$ and bounding the cross term by Cauchy--Schwarz, for $d_1$ it is the triangle inequality in $RR$, and for $d_infinity$ it is checked coordinatewise. The metric $d_2$ is the _Euclidean metric_ and $d_infinity$ the _sup metric_ on $RR^n$. Because $d_infinity <= d_2 <= d_1 <= n d_infinity$, every ball of one metric contains a scaled ball of any other.
] <co3-ex-euclidean>

#example("The discrete metric")[
  For any set $X$, $d (x, y) = 0$ if $x = y$ and $d (x, y) = 1$ otherwise is a metric, the _discrete metric_. Its balls are $B (x, r) = {x}$ for $0 < r <= 1$ and $B (x, r) = X$ for $r > 1$, so every subset is a union of open balls.
] <co3-ex-discrete-metric>

#example([The $p$-adic metric])[
  Let $p$ be a prime. For $x in QQ^times$ let $v_p (x)$ be the exponent of $p$ in the factorization of $x$, and set $abs(x)_p = p^(-v_p (x))$, with $v_p (0) = infinity$ and $abs(0)_p = 0$. Then $abs(x y)_p = abs(x)_p abs(y)_p$ and $ abs(x + y)_p <= max(abs(x)_p, abs(y)_p), $ because $v_p (x + y) >= min(v_p (x), v_p (y))$; this is the _ultrametric inequality_, and it implies the triangle inequality. Hence $d_p (x, y) = abs(x - y)_p$ is a metric on $QQ$, the $p$-adic metric. In it $p^n -> 0$, and every point of an open ball is a center: if $d_p (x, y) < r$ then $B (x, r) = B (y, r)$, since $d_p (x, z) <= max(d_p (x, y), d_p (y, z))$ makes the two inequalities equivalent.
] <co3-ex-padic>

#example("The sup metric on bounded functions")[
  Let $B [0, 1]$ be the set of bounded functions $f : [0, 1] -> RR$ and set
  $
    d_infinity (f, g) = sup_(t in [0, 1]) abs(f (t) - g (t)).
  $
  The supremum is finite because both functions are bounded, and the axioms follow from those of $abs(dot)$ on $RR$. The continuous functions form the subset $C [0, 1]$, which inherits a metric; this is the standard example of a complete metric space whose closed bounded subsets need not be compact (#part-ref(<co3-ex-bounded-not-compact>, [the example of a closed bounded non-compact set])). The same formula with the maximum of the coordinates defines a metric on a product of two metric spaces, $d ((x, y), (x', y')) = max(d_X (x, x'), d_Y (y, y'))$, whose balls are $B ((x, y), r) = B_X (x, r) times B_Y (y, r)$.
] <co3-ex-sup-metric>

#remark("The word metric")[
  If $G$ is generated by a finite symmetric set $S$, and $ell (g)$ is the least $n$ with $g = s_1 dots s_n$ for $s_i in S$, then $d_S (g, h) = ell (g^(-1) h)$ is a metric, the _word metric_, invariant under left translation. Replacing $S$ by another finite symmetric generating set changes individual distances but preserves $d_S$ up to multiplicative constants, since each generator of one set has finite word length in the other.
] <co3-rem-word-metric>

Defining open sets from open balls requires that the intersection of two open balls contain an open ball around each of its points; the triangle inequality supplies the shrinking radius $t = min(r - d (z, x), s - d (z, y)) > 0$ from the remaining room inside each ball.

#lemma("Balls form a base")[
  Let $(X, d)$ be a metric space and $cal(B) = {B (x, r) : x in X, r > 0}$. Then every point lies in a ball, and any point in the intersection of two balls lies in a smaller ball inside that intersection:
  $
    &forall x in X, exists B in cal(B), x in B, \
    &forall B_1, B_2 in cal(B), forall z in B_1 inter B_2, \
    &quad exists B in cal(B), (z in B and B subset.eq B_1 inter B_2).
  $
] <co3-lem-balls-base>

#proof[
  The first claim is $x in B (x, 1)$. For the second write $B_1 = B (x, r)$, $B_2 = B (y, s)$ and put $ t = min(r - d (z, x), s - d (z, y)) > 0. $ If $w in B (z, t)$ then $d (w, x) <= d (w, z) + d (z, x) < t + d (z, x) <= r$, so $w in B_1$, and the same argument with $y$ and $s$ gives $w in B_2$.
]

#definition("Metric topology")[
  Let $(X, d)$ be a metric space. A subset $U subset.eq X$ is _open_ when
  $ forall x in U, exists r > 0, B (x, r) subset.eq U. $
  The collection $tau_d$ of open subsets is the _metric topology_ on $X$.
] <co3-def-metric-topology>

On $(RR, abs(dot))$, every open interval $(a, b)$ is open in $tau_d$ (around $x in (a, b)$ take $r = min(x - a, b - x)$), whereas $[0, 1)$ is not open because no ball $(-r, r)$ around $0$ fits inside $[0, 1)$. @co3-lem-balls-base guarantees that the open subsets of any metric space obey the closure properties of a topology.

#proposition("The metric topology is a topology")[
  For every metric $d$ on $X$, the collection $tau_d$ contains $emptyset$ and $X$, is closed under arbitrary unions and is closed under finite intersections.
] <co3-prop-metric-topology>

#proof[
  The empty set is open vacuously and $X$ is open because $B (x, 1) subset.eq X$. If the open sets $U_i$ have union
  $
    U = union.big_(i in I) U_i
  $
  and $x in U$, then $x in U_i$ for some $i$, and a ball inside $U_i$ is a ball inside $U$. For the intersection it suffices to treat two sets: if $x in U inter V$, choose $r, s > 0$ with $B (x, r) subset.eq U$ and $B (x, s) subset.eq V$; then $B (x, min(r, s)) subset.eq U inter V$.
]

Every open set is a union of balls:
$
  U = union.big_(x in U) B (x, r_x)
$
for any choice of radius $r_x > 0$ with $B (x, r_x) subset.eq U$, so $cal(B)$ is a base for $tau_d$ and the base criterion of @co3-thm-base-criterion applies.

#definition("Convergent sequence")[
  A sequence $(x_n)$ in a metric space $(X, d)$ _converges_ to $x in X$ when $d (x_n, x) -> 0$, that is, when
  $ forall epsilon > 0, exists N, forall n >= N, d (x_n, x) < epsilon. $
  In a topological space $(X, tau)$, $x_n -> x$ when every open neighborhood of $x$ eventually contains the sequence:
  $ forall U in tau, (x in U ==> exists N, forall n >= N, x_n in U). $
] <co3-def-convergence>

#lemma("Convergence is a topological notion")[
  Let $(X, d)$ be a metric space. A sequence converges to $x$ in the metric sense if and only if it converges to $x$ in the topology $tau_d$.
] <co3-lem-convergence-topological>

#proof[
  If $x_n -> x$ in the metric sense and $U$ is an open neighborhood of $x$, choose $epsilon > 0$ with $B (x, epsilon) subset.eq U$; eventually $x_n in B (x, epsilon) subset.eq U$. Conversely, given $epsilon > 0$, apply the topological definition to the open set $B (x, epsilon)$.
]

Thus equal metric topologies have the same convergent sequences. Remarkably, for metrics the converse holds too.

*Proof strategy.* To recover the open sets of $tau'$ from convergent sequences, test a $tau$-open set $U$ around $x$ along shrinking $d'$-balls $B' (x, 1 slash n)$: if no $d'$-ball stays inside $U$, picking one point $x_n in B' (x, 1 slash n) without U$ builds a $d'$-convergent sequence that cannot converge in $tau$.

#theorem("Same topology, same convergent sequences")[
  Let $d$ and $d'$ be metrics on a set $X$ with metric topologies $tau$ and $tau'$. The following are equivalent: (i) $tau = tau'$; (ii) for every sequence $(x_n)$ and every $x in X$, $x_n -> x$ with respect to $d$ if and only if $x_n -> x$ with respect to $d'$.
] <co3-thm-same-sequences>

#proof[
  By @co3-lem-convergence-topological the second condition is the first with "open set" read in $tau$ and in $tau'$, so (i) implies (ii). Conversely, assume (ii) and let $U in tau$. If $U in.not tau'$, there is $x in U$ such that no ball of $d'$ about $x$ lies in $U$; choosing $x_n in B' (x, 1 slash n)$ with $x_n in.not U$ (using countable choice) gives $x_n -> x$ for $d'$, hence $x_n -> x$ for $d$; since $U$ is a $tau$-open neighborhood of $x$, eventually $x_n in U$, a contradiction. Hence $U in tau'$ and by symmetry $tau = tau'$.
]

#remark("First countability is what the proof uses")[
  The converse direction used a countable neighborhood basis $B' (x, 1 slash n)$ at $x$, which every metric space has and a general topological space need not, so the equivalence above is a theorem about metric spaces and not about topologies in general. On $RR$ the discrete and the cocountable topologies have the same convergent sequences, namely the eventually constant ones, with the same limits, yet different open sets.
]

== Topological Spaces and Bases <co3-sec-spaces>

Abstracting @co3-prop-metric-topology discards distances entirely and retains only the family of open sets.

#definition("Topological space")[
  A _topology_ on a set $X$ is a collection $tau subset.eq cal(P) (X)$ containing $emptyset$ and $X$, closed under arbitrary unions, and closed under finite (equivalently, pairwise) intersections:
  $
    &emptyset in tau quad "and" quad X in tau, \
    &forall cal(U) subset.eq tau, quad union.big_(U in cal(U)) U in tau, \
    &forall U, V in tau, quad U inter V in tau.
  $
  A _topological space_ is a pair $(X, tau)$; the members of $tau$ are its _open sets_, and a subset $F subset.eq X$ is _closed_ when $X without F in tau$.
] <co3-def-topology>

Why require closure under *arbitrary* unions but only *finite* intersections? Infinite intersections of open sets routinely fail to stay open: in Euclidean $RR$, every $(-1 slash n, 1 slash n)$ is open, yet $inter.big_(n=1)^infinity (-1 slash n, 1 slash n) = {0}$ is closed and not open. Arbitrary unions, by contrast, reflect the local character of openness: if a point lies in a union of open sets, it already lies in one of them.

#example("Discrete, indiscrete and cofinite topologies")[
  On any set $X$ the _discrete topology_ is $cal(P) (X)$ and the _indiscrete topology_ is ${emptyset, X}$; they are the finest and the coarsest topologies on $X$. The _cofinite topology_ consists of $emptyset$ together with the subsets of finite complement; it is a topology because complements convert unions into intersections and finite intersections into finite unions. On an infinite set, any two nonempty cofinite open sets intersect (their complements are finite), so the cofinite topology cannot come from any metric: we will see in @co3-sec-separation that every metric space separates distinct points by disjoint open sets.
] <co3-ex-basic-topologies>

Listing every open set in a topology is rarely practical; instead one specifies a smaller generating collection of basic open sets, just as open balls generate a metric topology.

#definition("Base")[
  A _base_ for a topology $tau$ on $X$ is a collection $cal(B) subset.eq tau$ such that every member of $tau$ is a union of members of $cal(B)$:
  $ forall U in tau, exists cal(S) subset.eq cal(B), quad U = union.big_(B in cal(S)) B. $
  A space $(X, tau)$ is _second-countable_ if $tau$ admits a countable base. A collection $cal(B)$ is a _base for a topology_ when it is a base for the topology it generates, and the next theorem characterizes when this happens without mentioning the topology in advance.
] <co3-def-base>

#theorem("Base criterion")[
  A collection $cal(B) subset.eq cal(P) (X)$ is a base for a topology on $X$ if and only if (i) it covers $X$ and (ii) every point in the intersection of two base sets lies in a base set inside that intersection:
  $
    &"(i)" quad forall x in X, exists B in cal(B), x in B, \
    &"(ii)" quad forall B_1, B_2 in cal(B), forall x in B_1 inter B_2, \
    &quad exists B in cal(B), (x in B and B subset.eq B_1 inter B_2).
  $
] <co3-thm-base-criterion>

#proof[
  If $cal(B)$ is a base for $tau$ then $X in tau$ is a union of base elements, so some $B$ contains $x$; and $B_1 inter B_2 in tau$ is a union of base elements, so one of them contains $x$ and lies in the intersection. Conversely, let $tau_(cal(B))$ consist of those $U$ such that every $x in U$ lies in some $B in cal(B)$ with $B subset.eq U$. Condition (i) puts $X$ in $tau_(cal(B))$, and $emptyset$ is in it vacuously; arbitrary unions are immediate. For $U, V in tau_(cal(B))$ and $x in U inter V$, choose $B_1 subset.eq U$ and $B_2 subset.eq V$ through $x$; condition (ii) gives $B in cal(B)$ with $x in B subset.eq B_1 inter B_2 subset.eq U inter V$. Each $B in cal(B)$ lies in $tau_(cal(B))$, and each member of $tau_(cal(B))$ is a union of members of $cal(B)$; so $cal(B)$ is a base for $tau_(cal(B))$, and it is the coarsest topology containing $cal(B)$, since any topology containing $cal(B)$ contains all its unions.
]

#definition("Closure")[
  Let $(X, tau)$ be a topological space and $A subset.eq X$. The _closure_ $overline(A)$ is the intersection of all closed sets containing $A$ (the smallest closed superset of $A$), and the _interior_ $op("int")(A)$ is the union of all open sets contained in $A$ (the largest open subset of $A$):
  $
    overline(A) &= inter.big {F subset.eq X : X without F in tau and A subset.eq F}, \
    op("int")(A) &= union.big {U in tau : U subset.eq A}.
  $
] <co3-def-closure>

#lemma("Points of the closure")[
  Let $(X, tau)$ be a topological space, $A subset.eq X$, and $x in X$. Then $x in overline(A)$ if and only if every open neighborhood of $x$ meets $A$:
  $ x in overline(A) quad <=> quad forall U in tau, (x in U ==> U inter A != emptyset). $
  In a metric space $(X, d)$, equivalently $forall r > 0, B (x, r) inter A != emptyset$.
] <co3-lem-closure>

#proof[
  If $U$ is an open neighborhood of $x$ disjoint from $A$, then $X without U$ is a closed set containing $A$, so $macron(A) subset.eq X without U$ and $x in.not macron(A)$. Conversely, if $x in.not macron(A)$, then $X without macron(A)$ is an open neighborhood of $x$ disjoint from $A$. The metric statement follows because every neighborhood contains a ball.
]

#example("Countable bases and closures on R^n")[
  On $RR$, the family $cal(B) = {(p, q) : p, q in QQ, p < q}$ satisfies (i) and (ii) of @co3-thm-base-criterion and generates the Euclidean topology (every open interval $(a, b)$ is a union of rational intervals), so $RR$ is second-countable; similarly, open balls with centers in $QQ^n$ and rational radii form a countable base for $RR^n$. By @co3-lem-closure, $macron((0, 1)) = [0, 1]$ and $macron(QQ) = RR$ (every nonempty open interval meets $QQ$), whereas in the discrete topology $macron(A) = A$ for every subset $A$.
] <co3-ex-base-closure>

== Continuity and Homeomorphisms <co3-sec-continuity>

For general topological spaces, $epsilon$-$delta$ balls are unavailable, so continuity must be phrased solely in terms of open sets. Reversing the map direction---requiring preimages rather than images of open sets to be open---is essential: even the constant map $RR -> RR$, $x |-> 0$, sends the open interval $(0, 1)$ to the non-open singleton ${0}$.

#definition("Continuous map")[
  Let $(X, tau_X)$ and $(Y, tau_Y)$ be topological spaces. A map $f : X -> Y$ is _continuous_ when the preimage of every open set in $Y$ is open in $X$ (equivalently, $f^(-1) (F)$ is closed for every closed $F subset.eq Y$):
  $ forall U in tau_Y, quad f^(-1) (U) in tau_X. $
  A _homeomorphism_ is a bijection $f : X -> Y$ such that both $f$ and $f^(-1)$ are continuous; $X$ and $Y$ are _homeomorphic_, written $X tilde.equiv Y$, when such an $f$ exists.
] <co3-def-continuous>

#example("Testing continuity via preimages")[
  Any constant map $c : X -> Y$ is continuous because $c ^(-1) (U)$ is either $X$ or $emptyset$. On $RR$ with the Euclidean topology, the indicator function $chi_([0, infinity)) : RR -> RR$ is discontinuous because $chi_([0, infinity)) ^(-1) ((1 slash 2, 3 slash 2)) = [0, infinity)$ is not open. On the other hand, if $X$ carries the discrete topology then *every* function $X -> Y$ is continuous, and if $Y$ carries the indiscrete topology then *every* function $X -> Y$ is continuous.
] <co3-ex-continuity-test>

Checking preimages on every open set in $Y$ is redundant once we have a base, and on metric spaces the open-set condition recovers the classical $epsilon$-$delta$ criterion.

#proposition("Continuity on a base")[
  Let $cal(B)$ be a base for the topology $tau_Y$ of $Y$. A map $f : (X, tau_X) -> (Y, tau_Y)$ is continuous if and only if every basic open set pulls back to an open set:
  $ f "is continuous" quad <=> quad forall B in cal(B), f^(-1) (B) in tau_X. $
] <co3-prop-continuity-base>

#proof[
  Every $B in cal(B)$ is open, so one direction is the definition. For the other let $U subset.eq Y$ be open and write it as a union of basic sets, with each $B_i in cal(B)$:
  $
    U &= union.big_(i in I) B_i \
    f ^(-1) (U) &= union.big_(i in I) f ^(-1) (B_i).
  $
  The preimages are unions of open sets, hence open.
]

#theorem([Continuity in metric spaces is $epsilon$-$delta$])[
  Let $(X, d)$ and $(Y, e)$ be metric spaces and $f : X -> Y$. Then $f$ is continuous if and only if for every $x in X$ and $epsilon > 0$ there is $delta > 0$ with $f (B (x, delta)) subset.eq B (f (x), epsilon)$:
  $
    forall x in X, forall epsilon > 0, exists delta > 0, forall y in X, \
    quad (d (x, y) < delta ==> e (f (x), f (y)) < epsilon).
  $
] <co3-thm-epsilon-delta>

#proof[
  If $f$ is continuous, $B (f (x), epsilon)$ is open, so its preimage is an open set containing $x$ and hence contains some $B (x, delta)$. Conversely, let $V subset.eq Y$ be open and $x in f ^(-1) (V)$; choose $epsilon > 0$ with $B (f (x), epsilon) subset.eq V$, and then $delta$ as in the statement. Every point of $B (x, delta)$ maps into $V$, so $B (x, delta) subset.eq f ^(-1) (V)$ and the preimage is open.
]

Two fundamental tools for building new continuous maps are composition and gluing compatible maps defined on overlapping pieces---the *pasting lemma*, which we will use repeatedly when concatenating paths and homotopies in @co4-unit-topology.

#theorem("Composites of continuous maps")[
  If $f : X -> Y$ and $g : Y -> Z$ are continuous then $g compose f : X -> Z$ is continuous.
] <co3-thm-continuity-composition>

#proof[
  For open $U subset.eq Z$ one has $(g compose f) ^(-1) (U) = f ^(-1) (g ^(-1) (U))$: a point $x$ maps into $U$ exactly when $g (f (x)) in U$. The set $g ^(-1) (U)$ is open because $g$ is continuous, and its preimage under $f$ is open because $f$ is.
]

#proposition("Pasting lemma")[
  Let $X$ be a topological space and $f : X -> Y$ a function.
  + If $X = union.big_(i in I) U_i$ is an open cover and $f|_(U_i)$ is continuous for every $i$, then $f$ is continuous.
  + If $X = F_1 union dots union F_k$ is a finite union of closed subsets and $f|_(F_j)$ is continuous for each $j$, then $f$ is continuous.
] <co3-prop-pasting>

#proof[
  For an open cover, if $W subset.eq Y$ is open, then $f ^(-1) (W) = union.big_(i in I) (f|_(U_i)) ^(-1) (W)$ is a union of sets open in $U_i$ and hence open in $X$. For a finite closed cover, if $C subset.eq Y$ is closed, then $f ^(-1) (C) = union.big_(j=1)^k (f|_(F_j)) ^(-1) (C)$ is a finite union of sets closed in $F_j$ (and thus closed in $X$ since each $F_j$ is closed in $X$), hence closed.
]

Note why finiteness is required in (2) of @co3-prop-pasting: every singleton ${x}$ in $RR$ is closed, and any function $f : RR -> RR$ restricts continuously to each singleton, yet arbitrary functions on $RR$ are not continuous.

#proposition("Homeomorphism is an equivalence relation")[
  The identity is a homeomorphism; the inverse of a homeomorphism is a homeomorphism; a composite of homeomorphisms is a homeomorphism. A continuous bijection $f$ is a homeomorphism if and only if it is an open map, if and only if it is a closed map.
] <co3-prop-homeomorphism>

#proof[
  The first three clauses follow from the definition, using $(g compose f) ^(-1) = f ^(-1) compose g ^(-1)$ for the third. If $f$ is a homeomorphism then $f (U) = (f ^(-1)) ^(-1) (U)$ is open for open $U$, so $f$ is open, and similarly closed. Conversely, if $f : X -> Y$ is a continuous open bijection and $U subset.eq X$ is open, then $(f ^(-1)) ^(-1) (U) = f (U)$ is open, so $f ^(-1)$ is continuous. The closed-map converse likewise uses preimages of closed sets under $f ^(-1)$.
]

A continuous bijection need not be a homeomorphism; the next two examples separate two obstructions: passing to a strictly coarser topology on the same set, and wrapping a half-open interval onto a closed curve so that an open endpoint neighborhood has no open image.

#example("The identity between different topologies")[
  Let $X = RR$ with $d$ the Euclidean metric and $d_"disc"$ the discrete metric. The identity $op("id") : (RR, d_"disc") -> (RR, d)$ is continuous, because every subset of $RR$ is open in the discrete topology. The identity in the other direction is not continuous: the preimage of the open set ${0}$ is ${0}$, which is not Euclidean open. So a bijection can be continuous in one direction and not in the other, and the two metrics induce different topologies.
] <co3-ex-identity-not-homeo>

#example("A continuous bijection that is not a homeomorphism")[
  Let $S^1 = {(x, y) in RR^2 : x^2 + y^2 = 1}$ and $f : [0, 1) -> S^1$, $f (t) = (cos 2 pi t, sin 2 pi t)$. Both components are continuous, so $f$ is continuous; it is bijective because every point of $S^1$ is $(cos theta, sin theta)$ for a unique $theta in [0, 2 pi)$. The subset $U = [0, 1 slash 2)$ is open in $[0, 1)$, but $ f (U) = {(x, y) in S^1 : y >= 0} without {(-1, 0)} $ is not: every ball about $(1, 0) = f (0)$ meets $S^1$ in points with $y < 0$, outside $f (U)$. Hence $f$ is not an open map and, by #part-ref(<co3-prop-homeomorphism>, [the homeomorphism criterion]), not a homeomorphism.
] <co3-ex-continuous-bijection>

== Subspace, Product and Quotient Topologies <co3-sec-constructions>

Each topology below is fixed by a universal property: the subspace topology is the coarsest making the inclusion $i : Y -> X$ continuous, the product topology is the coarsest making the projections $p_1, p_2$ continuous, and the quotient topology is the finest making the quotient surjection $q : X -> Y$ continuous.

#definition("Subspace topology")[
  Let $(X, tau)$ be a topological space and $Y subset.eq X$. The _subspace topology_ on $Y$ is $tau_Y = {U inter Y : U in tau}$; with it $Y$ is a _subspace_ of $X$. A subset of $Y$ is open in $Y$ exactly when it is the trace of an open subset of $X$.
] <co3-def-subspace>

#theorem("Characteristic property of the subspace")[
  Let $Y subset.eq X$ carry the subspace topology and let $i : Y -> X$ be the inclusion. For every space $W$ and every map $f : W -> Y$, the map $f$ is continuous if and only if $i compose f : W -> X$ is continuous.
] <co3-thm-subspace-characteristic>

#proof[
  If $f$ is continuous then $i compose f$ is continuous by @co3-thm-continuity-composition, since $i$ is. Conversely, let $i compose f$ be continuous and let $V subset.eq Y$ be open; write $V = U inter Y$ with $U$ open in $X$. Then $f ^(-1) (V) = (i compose f) ^(-1) (U)$ is open. The subspace topology is the coarsest topology on $Y$ making $i$ continuous, because any such topology must contain every $U inter Y$.
]

#definition("Product topology")[
  Let $X$ and $Y$ be topological spaces and $p_1 : X times Y -> X$, $p_2 : X times Y -> Y$ the projections. The _product topology_ on $X times Y$ is the topology generated by the base ${U times V : U "open in" X, V "open in" Y}$; with it $X times Y$ is the _product_ of $X$ and $Y$.
] <co3-def-product>

#theorem("Characteristic property of the product")[
  A map $f : W -> X times Y$ is continuous if and only if both components $p_1 compose f : W -> X$ and $p_2 compose f : W -> Y$ are continuous.
] <co3-thm-product-characteristic>

#proof[
  If $f$ is continuous then both composites are, as composites of continuous maps. Conversely, suppose the components are continuous. By @co3-prop-continuity-base it is enough to test the base elements $U times V$, and $ f ^(-1) (U times V) = (p_1 compose f) ^(-1) (U) inter (p_2 compose f) ^(-1) (V) $ is open. Hence $f$ is continuous.
]

#dgm-img("part3-core-unit05-metric-topological-214")

The product topology is the coarsest making both projections continuous, and #part-ref(<co3-thm-product-characteristic>, [the product characteristic theorem]) is the categorical statement that $X times Y$ is a product in $op("Top")$. For metric spaces it is the metric topology of the sup metric, because $B ((x, y), r) = B (x, r) times B (y, r)$; this is why the three metrics of @co3-ex-euclidean induce the same topology on $RR^n$.

#recall("Equivalence relations and quotient sets")[
  By #part-ref(<co3>, [Part I Chapter 3]), an equivalence relation $tilde$ on a set $X$ partitions $X$ into equivalence classes $[x]$, and the canonical surjection $q : X -> X slash tilde$, $x |-> [x]$, has the universal property that functions $X slash tilde -> Z$ correspond bijectively to functions $X -> Z$ constant on every equivalence class.
]

#definition("Quotient topology")[
  Let $X$ be a topological space, $Y$ a set and $q : X -> Y$ a surjection. The _quotient topology_ on $Y$ is $ tau_q = {U subset.eq Y : q ^(-1) (U) "is open in" X}. $ With it $q$ is a _quotient map_. For an equivalence relation $tilde$ on $X$ the quotient $X slash tilde$ always carries this topology, with $q$ the class map.
] <co3-def-quotient-space>

#theorem("Characteristic property of the quotient")[
  Let $q : X -> Y$ be a quotient map. A map $f : Y -> Z$ is continuous if and only if $f compose q : X -> Z$ is continuous.
] <co3-thm-quotient-characteristic>

#proof[
  If $f$ is continuous then $f compose q$ is. Conversely, let $f compose q$ be continuous and let $U subset.eq Z$ be open. Then $q ^(-1) (f ^(-1) (U)) = (f compose q) ^(-1) (U)$ is open in $X$, so $f ^(-1) (U)$ is open in $Y$ by the definition of the quotient topology. The quotient topology is the finest topology on $Y$ making $q$ continuous, so it is the one with the most continuous maps out.
]

#dgm-img("part3-core-unit05-metric-topological-238")

#example("Subspace openness and gluing a circle from an interval")[
  + In the subspace $[0, 1] subset.eq RR$, the set $[0, 1 slash 2) = (-1, 1 slash 2) inter [0, 1]$ is open in $[0, 1]$ even though it is not open in $RR$.
  + Identify $0 tilde 1$ on $I = [0, 1]$ to form $I slash {0, 1}$. The map $tilde(f) : I -> S^1$, $tilde(f) (t) = (cos 2 pi t, sin 2 pi t)$, satisfies $tilde(f) (0) = tilde(f) (1)$, so by @co3-thm-quotient-characteristic it descends to a continuous bijection $f : I slash {0, 1} -> S^1$---unlike @co3-ex-continuous-bijection, gluing $0$ to $1$ turns open neighborhoods of $0$ and $1$ into an open neighborhood of the glued point.
] <co3-ex-subspace-quotient>

Even when the starting space $X$ is the real line with its Euclidean metric, passing to a quotient can destroy every separation property at once.

*Proof strategy.* Show that any nonempty open subset $U subset.eq RR slash tilde$ pulls back to an open subset of $RR$ invariant under $QQ$-translation; since every coset $x + QQ$ is dense in $RR$, every nonempty open set in the quotient pulls back to a dense open set in $RR$, forcing any two nonempty open sets in $RR slash tilde$ to intersect.

#theorem("A quotient of a Hausdorff space need not be Hausdorff")[
  Let $tilde$ be the equivalence relation on $RR$ given by $x tilde y$ if and only if $x - y in QQ$. Then $RR slash tilde$, with the quotient topology, is not Hausdorff, although $RR$ is.
] <co3-thm-quotient-not-hausdorff>

#proof[
  Let $q : RR -> RR slash tilde$ be the quotient map and let $U subset.eq RR slash tilde$ be nonempty and open. Then $A = q ^(-1) (U)$ is nonempty and open, and it is invariant under translation by rationals: if $x in A$ and $r in QQ$ then $q (x + r) = q (x) in U$, so $x + r in A$. Hence $A$ contains the coset $x + QQ$ of any of its points, and that coset is dense in $RR$ because between any two reals there is a rational; a set containing a dense set is dense, so $A$ is dense. If $V$ is another nonempty open subset with preimage $B$, then $B$ is nonempty and open, and a dense set meets every nonempty open set, so $A inter B != emptyset$ and hence $U inter V != emptyset$. Thus any two nonempty open subsets of $RR slash tilde$ meet, and two distinct points cannot have disjoint neighborhoods.
]

#remark("Where the failure comes from")[
  Every equivalence class is dense, so the saturated preimage of any nonempty open set meets, and therefore contains, every class. Thus the quotient topology is indiscrete. The quotient $[0, 1] slash {0, 1}$ behaves better: $t |-> (cos 2 pi t, sin 2 pi t)$ on $[0, 1]$ descends to a continuous bijection from a compact space to the Hausdorff space $S^1$, hence to a homeomorphism by #part-ref(<co3-cor-compact-hausdorff-bijection>, [the compact-to-Hausdorff homeomorphism corollary]) (and directly by @co3-lem-compact-hausdorff-normal below).
]

== Connectedness <co3-sec-connected>

To distinguish spaces up to homeomorphism without metrics, we extract topological properties invariant under all continuous maps or homeomorphisms. The simplest is connectedness: whether a space can be split into two disjoint nonempty open pieces.

#definition("Connected space")[
  A topological space $(X, tau)$ is _connected_ when it is not the union of two nonempty disjoint open subsets:
  $
    not exists U, V in tau, (U != emptyset and V != emptyset \
    quad and U inter V = emptyset and U union V = X).
  $
  A subset is connected when it is connected with the subspace topology.
] <co3-def-connected>

#proposition("Connected means no clopen sets")[
  A space $(X, tau)$ is connected if and only if its only clopen (simultaneously closed and open) subsets are $emptyset$ and $X$:
  $
    X "is connected" quad <=> quad forall A subset.eq X, \
    quad ((A in tau and X without A in tau) ==> (A = emptyset or A = X)).
  $
] <co3-prop-connected-clopen>

#proof[
  If $A$ is clopen and neither $emptyset$ nor $X$, then $A$ and $X without A$ are nonempty disjoint open sets covering $X$. Conversely such a pair $U, V$ makes $U$ clopen, since its complement $V$ is open.
]

#example("The rationals are disconnected")[
  Let $a < b$ be rationals and choose an irrational $c$ with $a < c < b$. Then $U = QQ inter (-infinity, c)$ and $V = QQ inter (c, infinity)$ are nonempty, disjoint, open in $QQ$ and cover $QQ$. In fact the only connected subsets of $QQ$ are the empty set and the one-point sets.
] <co3-ex-rationals-disconnected>

#theorem("Continuous images of connected spaces")[
  Let $f : X -> Y$ be continuous and let $X$ be connected. Then $f (X)$ is connected.
] <co3-thm-connected-image>

#proof[
  Suppose $f (X) = U union V$ with $U, V$ nonempty, disjoint and open in $f (X)$. Then $f ^(-1) (U)$ and $f ^(-1) (V)$ are nonempty, disjoint and open in $X$, and they cover $X$, contradicting the connectedness of $X$.
]

*Proof strategy.* On a closed interval $[a, b]$ split into open sets $U$ and $V$ with $a in U$, let $c$ be the supremum of all $s in [a, b]$ whose entire initial segment $[a, s]$ stays inside $U$. Openness of $V$ prevents $c in V$, while openness of $U$ pushes past $c$ unless $c = b$, contradicting $V != emptyset$.

#theorem("The real line is connected")[
  Every interval in $RR$ is connected; in particular $RR$ is connected.
] <co3-thm-real-connected>

#proof[
  Let $[a, b]$ be a closed interval and suppose $[a, b] = U union V$ with $U, V$ nonempty, disjoint and open in $[a, b]$. Assume $a in U$ and let $c = sup {s in [a, b] : [a, s] subset.eq U}$. The set is nonempty because $U$ is a neighborhood of $a$, so $c > a$. For $s < c$ close to $c$ we have $s in U$; if $c in V$, then $V$ being open gives an interval $(c - epsilon, c]$ inside $V$, contradicting the choice of $c$. Hence $c in U$. If $c < b$, openness of $U$ gives $0 < epsilon <= b - c$ with $[c, c + epsilon) subset.eq U$, and $[a, c) subset.eq U$ by the supremum property; hence $c + epsilon slash 2$ would belong to the set whose supremum is $c$. Hence $c = b$ and $[a, b] subset.eq U$, contradicting that $V$ is nonempty.

  For an arbitrary interval $I$ and a separation $I = U union V$, choose one point from each piece, and exchange the names of the pieces if needed to obtain $a in U$ and $b in V$ with $a < b$; then $[a, b] subset.eq I$ and the traces $U inter [a, b]$, $V inter [a, b]$ separate $[a, b]$, which was just excluded. Finally $RR$ is an interval.
]

#theorem("Connected subsets of the line")[
  A subset $A subset.eq RR$ is connected if and only if it is an interval.
] <co3-thm-connected-interval>

#proof[
  If $A$ is not an interval, choose $a, b in A$ and $c in RR$ with $a < c < b$ but $c in.not A$. Then $A inter (-infinity, c)$ and $A inter (c, infinity)$ are nonempty (containing $a$ and $b$), disjoint, relatively open in $A$, and cover $A$, so $A$ is disconnected. Conversely, if $A$ is an interval, then $A$ is connected by @co3-thm-real-connected.
]

#corollary("Intermediate value theorem")[
  Let $f : [a, b] -> RR$ be continuous. Then
  $ forall t in RR, ((min(f (a), f (b)) <= t and \
    t <= max(f (a), f (b))) => exists c in [a, b], f (c) = t). $
] <co3-cor-intermediate-value>

#proof[
  By @co3-thm-connected-image, $f ([a, b])$ is connected, hence an interval by @co3-thm-connected-interval. It contains $f (a)$ and $f (b)$, so it contains every $t$ between them; such a $t$ therefore equals $f (c)$ for some $c in [a, b]$.
]

#example("Separating R from S^1 and R^2 by cut points")[
  Connectedness already separates $RR$ from $S^1$: removing $0$ leaves $RR without {0} = (-infinity, 0) union (0, infinity)$ disconnected, whereas removing any point $p in S^1$ leaves $S^1 without {p} tilde.equiv (0, 1)$, which is connected by @co3-thm-real-connected and @co3-thm-connected-image. Hence $RR tilde.equiv.not S^1$. However, removing a point from $RR^2$ leaves $RR^2 without {0}$ connected (and path-connected), so connectedness alone cannot distinguish $RR^2$ from $RR^2 without {0}$---the motivation for the fundamental group in @co4-unit-topology.
] <co3-ex-cut-points>

#definition("Path-connected space")[
  A _path_ in $X$ from $x$ to $y$ is a continuous map $gamma : [0, 1] -> X$ with $gamma (0) = x$ and $gamma (1) = y$. The space $X$ is _path-connected_ when any two of its points are joined by a path:
  $
    forall x, y in X, exists gamma : [0, 1] -> X "continuous", \
    quad (gamma (0) = x and gamma (1) = y).
  $
] <co3-def-path-connected>

#theorem("Path-connected implies connected")[
  A path-connected space is connected.
] <co3-thm-path-connected>

#proof[
  Suppose $X = U union V$ is a separation and choose $x in U$, $y in V$. Let $gamma$ be a path from $x$ to $y$. Then $gamma ^(-1) (U)$ and $gamma ^(-1) (V)$ are nonempty, disjoint, open subsets of $[0, 1]$ covering it, contradicting @co3-thm-real-connected.
]

#example("The topologist's sine curve")[
  Let $G = {(x, sin(1 slash x)) : 0 < x <= 1} subset.eq RR^2$ and $S = macron(G)$, the _topologist's sine curve_; then $S = G union ({0} times [-1, 1])$. The set $G$ is the image of the connected interval $(0, 1]$ under $x |-> (x, sin(1 slash x))$, so $G$ is connected by @co3-thm-connected-image. Moreover, the closure of any connected subset $G$ is connected: if $macron(G) = U union V$ with $U, V$ disjoint and open in $macron(G)$, then $G = (G inter U) union (G inter V)$ separates $G$ unless one intersection is empty; if $G inter V = emptyset$, write $V = W inter macron(G)$ with $W$ open in $RR^2$, so $W inter G = emptyset$ and no point of $V$ can lie in $macron(G)$ by @co3-lem-closure, forcing $V = emptyset$. Hence $S$ is connected. It is not path-connected: if $gamma : [0, 1] -> S$ is a path with $gamma (0) = (0, 0)$ and $gamma (1) in G$, write $gamma (t) = (a (t), b (t))$ and $t_0 = sup {t : a (t) = 0}$. Then $a (t_0) = 0$ and $a (t) > 0$ for $t > t_0$. For $x_n = 1 slash (pi slash 2 + n pi)$ let $u_n$ be the first time in $[t_0, 1]$ at which $a (u_n) = x_n$. This first time exists for all sufficiently large $n$ by the intermediate value theorem and closedness of the level set. For any $t in (t_0, 1]$, eventually $x_n < a (t)$, so the intermediate value theorem on $[t_0, t]$ gives $u_n < t$. Thus $u_n -> t_0$. But $b (u_n) = sin(1 slash x_n) = (-1)^n$, which does not converge, while continuity of $gamma$ at $t_0$ would force $b (u_n) -> b (t_0)$. So no such path exists.
] <co3-ex-sine-curve>

== Separation Axioms <co3-sec-separation>

The quotient $RR slash tilde$ in @co3-thm-quotient-not-hausdorff collapsed because distinct points shared every open neighborhood. The separation axioms organize topological spaces by whether open sets distinguish points from points, points from closed sets, and closed sets from closed sets.

#definition("Separation axioms")[
  Let $(X, tau)$ be a topological space, and write $cal(F) = {F subset.eq X : X without F in tau}$ for its closed sets.
  - $X$ is _$T_0$_ when distinct points are distinguished by at least one open set:
    $
      forall x, y in X, (x != y ==> exists U in tau, \
      quad ((x in U and y in.not U) or (y in U and x in.not U))).
    $
  - $X$ is _$T_1$_ when for any two distinct points, the first has an open neighborhood missing the second (equivalently, every singleton is closed):
    $
      forall x, y in X, (x != y ==> exists U in tau, (x in U and y in.not U)).
    $
  - $X$ is _$T_2$_ (or _Hausdorff_) when distinct points admit disjoint open neighborhoods:
    $
      forall x, y in X, (x != y ==> exists U, V in tau, \
      quad (x in U and y in V and U inter V = emptyset)).
    $
  - $X$ is _$T_3$_ (or _regular_) when it is $T_1$ and a point and a closed set not containing it admit disjoint open neighborhoods:
    $
      forall x in X, forall F in cal(F), (x in.not F ==> exists U, V in tau, \
      quad (x in U and F subset.eq V and U inter V = emptyset)).
    $
  - $X$ is _$T_4$_ (or _normal_) when it is $T_1$ and two disjoint closed sets admit disjoint open neighborhoods:
    $
      forall A, B in cal(F), (A inter B = emptyset ==> exists U, V in tau, \
      quad (A subset.eq U and B subset.eq V and U inter V = emptyset)).
    $
] <co3-def-separation>

Notice why $T_1$ is built into $T_3$ and $T_4$: without $T_1$, the indiscrete two-point space ${0, 1}$ has only $emptyset$ and ${0, 1}$ as closed sets, so separating disjoint closed sets holds vacuously even though the space fails $T_0$. Including $T_1$ forces singletons to be closed and produces a strict hierarchy.

#theorem("The separation axioms are nested")[
  $ T_4 => T_3 => T_2 => T_1 => T_0. $
] <co3-thm-separation-nested>

#proof[
  If $X$ is $T_1$ and $x != y$ then $X without {y}$ is an open set containing $x$ and not $y$, so $X$ is $T_0$. If $X$ is $T_2$ and $x != y$, choose disjoint open $U, V$ with $x in U$, $y in V$; then $V subset.eq X without {x}$, so ${x}$ is closed and $X$ is $T_1$. If $X$ is $T_3$ then it is $T_1$, and distinct points are separated because ${y}$ is closed and does not contain $x$. If $X$ is $T_4$ and $x in.not F$ with $F$ closed, then ${x}$ is closed and disjoint from $F$, so normality separates them.
]

#proposition("Metric spaces are normal")[
  Every metrizable space is $T_4$, hence $T_3$, $T_2$, $T_1$ and $T_0$.
] <co3-prop-metric-normal>

#proof[
  Let $d$ induce the topology, let $A, B$ be disjoint nonempty closed sets and put $f (x) = d (x, A) - d (x, B)$, where $d (x, A) = inf_(a in A) d (x, a)$. The inequality $abs(d (x, A) - d (y, A)) <= d (x, y)$ follows from the triangle inequality, so $f$ is continuous. Then $U = f ^(-1) ((-infinity, 0))$ and $V = f ^(-1) ((0, infinity))$ are disjoint open sets with $A subset.eq U$ and $B subset.eq V$; if one of $A, B$ is empty the separation is trivial. Finally ${x}$ is closed because $d (x, dot)$ is continuous and ${0}$ is closed in $RR$, so the space is $T_1$.
]

#example("Counterexamples separating the axioms")[
  The _Sierpi#("\u{0144}")ski space_ ${0, 1}$ with open sets ${emptyset, {1}, {0, 1}}$ is $T_0$ (the open set ${1}$ contains $1$ and not $0$) but not $T_1$: the singleton ${1}$ is not closed (equivalently, every open set containing $0$ also contains $1$). The cofinite topology on an infinite set is $T_1$ but not $T_2$, because two nonempty open sets have finite complements, so their intersection is nonempty. The _K-topology_ on $RR$, generated by the open intervals together with the sets $(a, b) without K$ for $K = {1 slash n : n >= 1}$, is $T_2$ but not $T_3$. The _Sorgenfrey plane_, the product of the lower limit topology on $RR$ with itself, is $T_3$ but not $T_4$. The verification of the last two is in #note-ref(<ext3E>, [the Extended Note on separation and metrization in Part VI]), which also discusses metrization.
] <co3-ex-separation-counterexamples>

== Paracompactness and Partitions of Unity <co3-sec-paracompact>

Geometric and analytic constructions---such as integrating differential forms or assembling a Riemannian metric on a manifold---produce data only locally on the sets $U_alpha$ of an open cover. Merging those local pieces into a single global object requires nonnegative continuous weight functions $rho_i : X -> [0, 1]$ supported inside individual sets $U_(alpha(i))$ and summing to $1$. On a non-compact space such as $RR$ or an open manifold, convergence of $sum_i rho_i (x)$ requires no separate estimate if every point admits a neighborhood on which all but finitely many $rho_i$ vanish identically: the sum is then locally finite.

To construct such covers and weights without forward dependencies on Part VI, we introduce compactness and local compactness inline here; #part-ref(<co3-sec-compact>, [Part VI Chapter 2]) develops compactness systematically for real analysis.

#definition("Compact and locally compact spaces")[
  Let $(X, tau)$ be a topological space. An _open cover_ of $X$ is a family $cal(U) subset.eq tau$ (or $(U_i)_(i in I)$ in $tau$) with $union.big_(U in cal(U)) U = X$; a _subcover_ is a subfamily that still covers $X$. The space $X$ is _compact_ if every open cover has a finite subcover:
  $
    forall cal(U) subset.eq tau, quad &X = union.big_(U in cal(U)) U \
    &==> exists cal(F) subset.eq cal(U) "finite", quad X = union.big_(U in cal(F)) U,
  $
  and a subset $K subset.eq X$ is compact if it is compact in the subspace topology. A subset $A subset.eq X$ is _precompact_ (or _relatively compact_) if its closure $overline(A)$ is compact. The space $X$ is _locally compact_ if every point $x in X$ lies in an open set $U$ contained in some compact subset $K subset.eq X$:
  $
    forall x in X, exists U in tau, exists K subset.eq X "compact", \
    quad x in U subset.eq K.
  $
] <co3-def-compact-local>

#example("Intervals, boxes, and Euclidean space")[
  Every finite space is compact, whereas $RR$ is not compact because the open cover ${(-n, n) : n >= 1}$ has no finite subcover. By contrast, $[a, b] subset.eq RR$ is compact: given an open cover $(U_i)$ of $[a, b]$, let $c = sup {s in [a, b] : [a, s] "has a finite subcover"}$ (exactly as in @co3-thm-real-connected); take a cover member $U_i$ containing $c$, and a finitely covered initial segment with right endpoint $s <= c$ close enough that $[s, c] subset.eq U_i$. Adding $U_i$ covers $[a, c]$ and reaches past $c$ if $c < b$, so $c = b$ and $[a, b]$ is finitely covered. Consequently $RR^n$ is second-countable (@co3-ex-base-closure), Hausdorff (@co3-prop-metric-normal), and locally compact (every $x in RR^n$ lies in a bounded open box contained in a closed box $[-R, R]^n$, which is compact by @co3-lem-compact-hausdorff-normal below).
] <co3-ex-compact-local>

Combining compactness with Hausdorff separation produces the normality and shrinking properties needed for partitions of unity.

*Proof strategy.* Parts (a) and (b) use open complements and finite subcovers to pass compactness to closed subsets and closedness to compact subsets in a Hausdorff space; (c) repeats the finite-subcover separation once more to separate disjoint closed sets; (d) shrinks inside a compact neighborhood $K$ using regularity of $K$; and (e) covers each slice ${x} times Y$ by finitely many open rectangles and intersects their $X$-projections (the tube lemma).

#lemma("Compact Hausdorff spaces, normality, and finite products")[
  Let $X$ and $Y$ be topological spaces.
  + A closed subset of a compact space is compact.
  + A compact subset of a Hausdorff space is closed.
  + Every compact Hausdorff space is $T_3$ and $T_4$ (normal).
  + If $X$ is locally compact Hausdorff, then for every $x in X$ and open neighborhood $U$ of $x$, there is a precompact open neighborhood $V$ of $x$ with $macron(V) subset.eq U$.
  + If $X$ and $Y$ are compact, then $X times Y$ is compact.
] <co3-lem-compact-hausdorff-normal>

#proof[
  *(1)* Let $F subset.eq X$ be closed in compact $X$, and let $(U_i)_(i in I)$ be open in $X$ covering $F$. Then $(U_i)_(i in I)$ together with $X without F$ covers $X$, so a finite subcover remains a finite subcover of $F$ after dropping $X without F$.

  *(2)* Let $K subset.eq X$ be compact in Hausdorff $X$ and let $x in X without K$. For each $y in K$, pick disjoint open sets $U_y$ around $x$ and $V_y$ around $y$. Finitely many $V_(y_1), dots, V_(y_m)$ cover $K$; then $inter.big_(k=1)^m U_(y_k)$ is an open neighborhood of $x$ disjoint from $union.big_(k=1)^m V_(y_k) supset.eq K$, so $X without K$ is open.

  *(3)* Let $K$ be compact Hausdorff. It is $T_1$ by @co3-thm-separation-nested. Given closed disjoint $A, B subset.eq K$, both are compact by (1). For each $a in A$, apply the argument of (2) to $a in.not B$ to find disjoint open sets $U_a supset.eq {a}$ and $W_a supset.eq B$. Finitely many $U_(a_1), dots, U_(a_r)$ cover $A$, and then $U = union.big_(j=1)^r U_(a_j)$ and $W = inter.big_(j=1)^r W_(a_j)$ are disjoint open sets containing $A$ and $B$. Taking $A = {x}$ gives $T_3$ as well.

  *(4)* Choose an open neighborhood $O$ of $x$ inside a compact set $K subset.eq X$. Replacing $O$ by $O inter U$, we have $x in O subset.eq K inter U$. By (2), $K$ is closed in $X$, and $K$ is compact Hausdorff in the subspace topology, hence $T_3$ by (3). Since $K without O$ is closed in $K$ and omits $x$, there are disjoint relatively open sets $A, B subset.eq K$ with $x in A$ and $K without O subset.eq B$. Write $A = G inter K$ with $G$ open in $X$, and set $V = G inter O$, which is open in $X$ and contains $x$. Then $V subset.eq A subset.eq K without B$; since $K without B$ is closed in $K$ and $K$ is closed in $X$, $K without B$ is closed in $X$. Hence $macron(V) subset.eq K without B subset.eq O subset.eq U$, and $macron(V)$ is compact by (1).

  *(5)* Any open cover of $X times Y$ refines to basic rectangles $U_i times V_i$. For each $x in X$, the slice ${x} times Y tilde.equiv Y$ is compact, so finitely many $U_i times V_i$ with $x in U_i$ cover ${x} times Y$. Letting $W_x$ be the intersection of those finitely many $U_i$, each $W_x times Y$ is covered by finitely many rectangles; covering $X$ by finitely many $W_(x_1), dots, W_(x_m)$ yields a finite subcover of $X times Y$.
]

We can now state the central covering and weight-blending definitions needed for topological and smooth manifolds.

#definition("Refinement, locally finite family, paracompactness, and partitions of unity")[
  Let $(X, tau)$ be a topological space and $cal(U) = {U_alpha}_(alpha in A)$ an open cover of $X$.
  - An open cover $cal(V) = {V_beta}_(beta in B)$ is an _open refinement_ of $cal(U)$ if every member of $cal(V)$ lies inside some member of $cal(U)$:
    $ forall beta in B, exists alpha in A, V_beta subset.eq U_alpha. $
  - A family ${S_i}_(i in I)$ of subsets of $X$ is _locally finite_ if every point has an open neighborhood meeting only finitely many members of the family:
    $
      forall x in X, exists W in tau, (x in W \
      quad and {i in I : W inter S_i != emptyset} "is finite").
    $
  - The space $X$ is _paracompact_ if every open cover of $X$ admits a locally finite open refinement.
  - For a continuous function $f : X -> RR$, its _support_ is $op("supp")(f) = overline({x in X : f (x) != 0})$. A _continuous partition of unity_ on $X$ is a family of continuous functions ${rho_i : X -> [0, 1]}_(i in I)$ such that (i) ${op("supp")(rho_i)}_(i in I)$ is locally finite, and (ii) $forall x in X, sum_(i in I) rho_i (x) = 1$ (a finite sum on a neighborhood of $x$ by (i)). It is _subordinate to_ $cal(U)$ if $forall i in I, exists alpha(i) in A, op("supp")(rho_i) subset.eq U_(alpha(i))$ (and _indexed by $cal(U)$_ when $I = A$ with $op("supp")(rho_alpha) subset.eq U_alpha$).
] <co3-def-paracompact>

Let us test both concepts concretely on $RR$: first exhibiting a locally finite refinement and explicit tent-function weights, and then seeing how dropping Hausdorffness breaks paracompactness even on a second-countable space.

#example("Locally finite covers and partitions of unity on R vs. a non-Hausdorff failure")[
  + *A locally finite refinement on $RR$:* With $n in ZZ$, put $U_n = (n - 2, n + 2)$ and $V_n = (n - 1, n + 1)$. Then $cal(V) = {V_n}_(n in ZZ)$ is a locally finite open refinement of $cal(U) = {U_n}_(n in ZZ)$: the $V_n$ cover $RR$, each is contained in $U_n$, and a bounded open neighborhood meets only finitely many $V_n$.
    Setting $psi_n (x) = max(0, 3 slash 4 - abs(x - n))$ ensures $psi_n >= 1 slash 4$ on $[n - 1 slash 2, n + 1 slash 2]$ (which covers $RR$) and $op("supp")(psi_n) = [n - 3 slash 4, n + 3 slash 4]$. Because this support lies inside $(n - 1, n + 1)$, the sum $S (x) = sum_(n in ZZ) psi_n (x)$ is locally finite and strictly positive, so $rho_n = psi_n slash S$ is a continuous partition of unity subordinate to $cal(V)$ (and thus to $cal(U)$).
  + *Failure without Hausdorffness:* Equip $RR$ with the upper-ray topology $tau = {emptyset, RR} union {(a, infinity) : a in RR}$, which has countable base ${(q, infinity) : q in QQ}$ and is $T_0$ but not $T_1$ or Hausdorff. Every nonempty open set contains $(M, infinity)$ for some $M$, so any two nonempty open sets intersect. The open cover ${(-n, infinity) : n >= 1}$ admits no locally finite open refinement: any refinement by proper open sets must contain infinitely many distinct intervals $(a_beta, infinity)$ (finitely many cover only $(min a_k, infinity) != RR$), and every open neighborhood of $0$ contains $(0, infinity)$ and meets all of them.
] <co3-ex-paracompact-examples>

To pass from locally finite open refinements to continuous functions, we first establish Urysohn's lemma for normal spaces.

*Proof strategy.* Inductively construct open sets $U_r$ indexed by dyadic rationals $r in QQ_2 inter [0, 1]$ with $A subset.eq U_0$, $U_1 = X without B$, and $macron(U_r) subset.eq U_s$ whenever $r < s$ by interpolating closed-in-open pairs via normality. Defining $f (x) = inf {r : x in U_r}$ (or $1$ on $B$) makes sublevel sets unions of $U_r$ and superlevel sets unions of $X without macron(U_r)$, proving continuity.

#lemma("Urysohn's lemma for normal spaces")[
  Let $X$ be a normal ($T_4$) space and let $A, B subset.eq X$ be disjoint closed subsets. Then there exists a continuous function $f : X -> [0, 1]$ such that $f (x) = 0$ for all $x in A$ and $f (x) = 1$ for all $x in B$.
] <co3-lem-urysohn>

#proof[
  In a normal space, whenever $F subset.eq W$ with $F$ closed and $W$ open, $F$ and $X without W$ are disjoint closed sets; separating them yields disjoint open sets $G supset.eq F$ and $H supset.eq X without W$, so $F subset.eq G subset.eq macron(G) subset.eq X without H subset.eq W$.

  Let $D_n = {k slash 2^n : 0 <= k <= 2^n}$ and $D = union.big_(n >= 0) D_n$. Set $U_1 = X without B$, and by the interpolation property choose open $U_0$ with $A subset.eq U_0 subset.eq macron(U_0) subset.eq U_1$. Inductively on $n >= 1$, for each new dyadic rational $r = (2 k + 1) slash 2^n in D_n without D_(n-1)$, we already have $macron(U_(r - 2^(-n))) subset.eq U_(r + 2^(-n))$, so choose open $U_r$ with $macron(U_(r - 2^(-n))) subset.eq U_r subset.eq macron(U_r) subset.eq U_(r + 2^(-n))$. By induction, $macron(U_r) subset.eq U_s$ whenever $r < s$ in $D$.

  Define $f (x) = inf {r in D : x in U_r}$ for $x in U_1$, and $f (x) = 1$ for $x in B$. Clearly $0 <= f (x) <= 1$, $f = 0$ on $A subset.eq U_0$, and $f = 1$ on $B$. For $a in (0, 1]$, we have $f (x) < a$ iff $x in U_r$ for some $r in D$ with $r < a$, so $f ^(-1) ([0, a)) = union.big_(r in D, r < a) U_r$ is open. For $b in [0, 1)$, if $f (x) > b$, density of $D$ gives $r, s in D$ with $b < r < s < f (x)$; then $x in.not U_s supset.eq macron(U_r)$, so $x in X without macron(U_r)$. Conversely, if $x in X without macron(U_r)$ for some $r > b$, then $x in.not U_t$ for all $t <= r$, so $f (x) >= r > b$. Thus $f ^(-1) ((b, 1]) = union.big_(r in D, r > b) (X without macron(U_r))$ is open. Because intervals $[0, a)$ and $(b, 1]$ generate the topology of $[0, 1]$ via finite intersections, $f$ is continuous by @co3-prop-continuity-base.
]

Next we prove that every second-countable locally compact Hausdorff space is paracompact, building directly the shrinking refinement needed for partitions of unity.

*Proof strategy.* Filter a countable base to its precompact members to build a compact exhaustion $K_1 subset.eq op("int")(K_2) subset.eq K_2 subset.eq dots$ covering $X$. Each compact shell $C_n = K_n without op("int")(K_(n-1))$ sits inside the open shell $W_n = op("int")(K_(n+1)) without K_(n-2)$; covering each $C_n$ by finitely many nested precompact neighborhoods inside $W_n$ produces a countable locally finite refinement because $W_n$ misses $op("int")(K_m)$ for all $n >= m + 2$.

#theorem("Second-countable locally compact Hausdorff spaces are paracompact")[
  Let $X$ be a second-countable, locally compact, Hausdorff space. Then $X$ admits a compact exhaustion $K_1 subset.eq op("int")(K_2) subset.eq K_2 subset.eq dots$ with $X = union.big_(n=1)^infinity K_n$, and $X$ is paracompact. More precisely, for every open cover $cal(U) = {U_alpha}_(alpha in A)$ of $X$, there exist countable open covers ${W_i}_(i in I)$ and ${V_i}_(i in I)$ and indices $alpha(i) in A$ such that ${macron(V_i)}_(i in I)$ is locally finite, each $macron(V_i)$ is compact, and $macron(W_i) subset.eq V_i subset.eq macron(V_i) subset.eq U_(alpha(i))$ for all $i in I$.
] <co3-thm-paracompact-lch>

#proof[
  If $X = emptyset$, the claim is vacuous; assume $X != emptyset$. Let $cal(B)$ be a countable base and let $cal(B)_0 = {B in cal(B) : macron(B) "is compact"}$. By @co3-lem-compact-hausdorff-normal (4), every open neighborhood of any point contains a precompact open neighborhood $V$, which in turn contains a base element $B in cal(B)$ with $B subset.eq V$; then $macron(B) subset.eq macron(V)$ is compact by @co3-lem-compact-hausdorff-normal (1), so $cal(B)_0$ is a countable base covering $X$. Enumerate $cal(B)_0$ as $B_1, B_2, dots$ (repeating terms if $cal(B)_0$ is finite).

  Define compact sets $K_n$ inductively by setting $K_1 = macron(B_1)$, and once $K_n$ is defined and compact, cover $K_n union macron(B_1) union dots union macron(B_(n+1))$ by finitely many sets $B_1, dots, B_(m_n)$ from $cal(B)_0$ with $m_n >= n + 1$; set $K_(n+1) = union.big_(j=1)^(m_n) macron(B_j)$. Each $K_n$ is compact as a finite union of compact sets, $K_n subset.eq union.big_(j=1)^(m_n) B_j subset.eq op("int")(K_(n+1)) subset.eq K_(n+1)$, and $macron(B_(n+1)) subset.eq K_(n+1)$, so $X = union.big_(n=1)^infinity K_n = union.big_(n=1)^infinity op("int")(K_n)$.

  Set $K_0 = K_(-1) = emptyset$, and for each $n >= 1$ put $C_n = K_n without op("int")(K_(n-1))$ and $S_n = op("int")(K_(n+1)) without K_(n-2)$. Since $K_(n-1)$ and $K_(n-2)$ are compact and hence closed by @co3-lem-compact-hausdorff-normal (2), $C_n$ is closed in $K_n$ (thus compact by (1)) and $S_n$ is open in $X$, with $C_n subset.eq S_n$. For each $x in C_n$, pick $alpha(x) in A$ with $x in U_(alpha(x))$. Applying @co3-lem-compact-hausdorff-normal (4) twice yields precompact open neighborhoods $V_(n,x)$ and $W_(n,x)$ of $x$ such that
  $ x in W_(n,x) subset.eq macron(W_(n,x)) subset.eq V_(n,x) subset.eq macron(V_(n,x)) subset.eq U_(alpha(x)) inter S_n. $
  By compactness of $C_n$, finitely many $W_(n, x_1), dots, W_(n, x_(k_n))$ cover $C_n$. Collecting these over all $n >= 1$ produces countable open families ${W_i}_(i in I)$ and ${V_i}_(i in I)$ satisfying $macron(W_i) subset.eq V_i subset.eq macron(V_i) subset.eq U_(alpha(i))$ and $X = union.big_(n=1)^infinity C_n subset.eq union.big_(i in I) W_i subset.eq union.big_(i in I) V_i$ (for any $x in X$, the least $n$ with $x in K_n$ has $x in C_n$).

  Finally, for any $x in X$, choose $m >= 1$ with $x in op("int")(K_m)$. Whenever $n >= m + 2$, we have $K_m subset.eq K_(n-2)$, so $op("int")(K_m) inter S_n = emptyset$ and hence $op("int")(K_m)$ is disjoint from every $macron(V_(n, x_j)) subset.eq S_n$. Thus $op("int")(K_m)$ meets only the finitely many sets $macron(V_i)$ coming from $1 <= n <= m + 1$. Therefore both ${macron(V_i)}$ and ${V_i}$ are locally finite, so ${V_i}$ is a locally finite open refinement of $cal(U)$ and $X$ is paracompact.
]

*Proof strategy.* Apply @co3-thm-paracompact-lch to obtain compact shells $K_(n+1)$ containing $macron(V_i)$ in their interiors, build a Urysohn bump $psi_i$ on $K_(n+1)$ equal to $1$ on $macron(W_i)$ and $0$ outside $V_i$, extend by zero across the open cover $op("int")(K_(n+1)) union (X without macron(V_i))$, and normalize by the locally finite positive sum $sum_i psi_i$.

#theorem("Continuous partitions of unity")[
  Let $X$ be a second-countable, locally compact, Hausdorff space and let $cal(U) = {U_alpha}_(alpha in A)$ be an open cover of $X$. Then $X$ admits a countable continuous partition of unity ${tilde(rho)_i}_(i in I)$ subordinate to $cal(U)$ with compact supports $op("supp")(tilde(rho)_i) subset.eq U_(alpha(i))$, as well as a continuous partition of unity ${rho_alpha}_(alpha in A)$ indexed by $cal(U)$ with $op("supp")(rho_alpha) subset.eq U_alpha$ for every $alpha in A$.
] <co3-thm-partition-unity>

#proof[
  Choose $K_n$, ${W_i}_(i in I)$, ${V_i}_(i in I)$, and $alpha(i) in A$ as in @co3-thm-paracompact-lch, where each $i$ came from shell $n = n(i)$ with $macron(W_i) subset.eq V_i subset.eq macron(V_i) subset.eq U_(alpha(i)) inter S_n subset.eq op("int")(K_(n+1))$. Inside the compact Hausdorff (hence normal, @co3-lem-compact-hausdorff-normal (3)) subspace $K_(n+1)$, the sets $macron(W_i)$ and $K_(n+1) without V_i$ are disjoint and closed. By @co3-lem-urysohn there is a continuous function $f_i : K_(n+1) -> [0, 1]$ with $f_i = 1$ on $macron(W_i)$ and $f_i = 0$ on $K_(n+1) without V_i$.

  Extend $f_i$ by $0$ outside $K_(n+1)$ to define $psi_i : X -> [0, 1]$. On the open set $op("int")(K_(n+1))$, $psi_i$ agrees with $f_i$; on the open set $X without macron(V_i)$, $psi_i$ vanishes identically since $f_i = 0$ on $K_(n+1) without V_i supset.eq K_(n+1) without macron(V_i)$. Because $macron(V_i) subset.eq op("int")(K_(n+1))$, these two open sets cover $X$, so $psi_i$ is continuous by @co3-prop-pasting (1). Its nonzero set lies in $V_i$, giving $op("supp")(psi_i) subset.eq macron(V_i) subset.eq U_(alpha(i))$, so the supports are compact closed subsets of the compact sets $macron(V_i)$ and form a locally finite family. By local finiteness, every point $x in X$ has an open neighborhood $O$ on which $S (y) = sum_(i in I) psi_i (y)$ reduces to a finite sum of continuous functions and is therefore continuous; since ${W_i}$ covers $X$ and $psi_i = 1$ on $W_i$, $S (y) >= 1$ everywhere. Setting $tilde(rho)_i = psi_i slash S$ yields the countable subordinate continuous partition of unity.

  To reindex by $A$, set $rho_alpha (x) = sum_(i in I : alpha(i) = alpha) tilde(rho)_i (x)$ (zero if no $i$ has $alpha(i) = alpha$). On the neighborhood $O$ meeting only finitely many $macron(V_i)$, each $rho_alpha$ is a finite sum of continuous functions and at most finitely many $alpha$ have $O$ meeting $union.big_(alpha(i) = alpha) macron(V_i)$. Moreover, any locally finite union $F_alpha = union.big_(alpha(i) = alpha) macron(V_i)$ of closed sets is closed: if $x in.not F_alpha$, a neighborhood of $x$ meets only finitely many $macron(V_i)$ in the union, and removing those finitely many closed sets leaves an open neighborhood of $x$ disjoint from $F_alpha$. Hence $op("supp")(rho_alpha) subset.eq F_alpha subset.eq U_alpha$, ${op("supp")(rho_alpha)}_(alpha in A)$ is locally finite, and $sum_(alpha in A) rho_alpha = sum_(i in I) tilde(rho)_i = 1$.
]

#remark("Topological manifolds and smooth partitions in Part IX")[
  Every second-countable, Hausdorff, locally Euclidean space (a topological $n$-manifold) is locally compact: each point lies in a coordinate chart homeomorphic to an open set of $RR^n$, which contains a closed Euclidean ball compact by @co3-ex-compact-local. Thus @co3-thm-paracompact-lch and @co3-thm-partition-unity close the topological prerequisites for smooth manifolds and smooth partitions of unity in #part-ref(<dg-ch01-thm-partition-unity>, [Part IX Chapter 1]), where Urysohn bump functions are replaced by smooth coordinate bumps.
] <co3-rem-manifolds-paracompact>

#reference-note[
  Compactness, Hausdorffness, finite partitions of unity on compact Hausdorff spaces, and Urysohn's lemma appear in Raksit, *18.901 Lecture Notes* (L7--L8, L10 #("\u{00A7}")#("\u{00A7}")10.1--10.3, and L11 #("\u{00A7}")11.1); see also Morris, *Topology Without Tears* (Ch. 10, pp. 279, 302, 308) for Urysohn's lemma and shrinking. All proofs in @co3-sec-paracompact above are complete and self-contained; the smooth refinement on manifolds in Part IX follows Lee, *Introduction to Smooth Manifolds*, 2nd ed., Ch. 2.
]

== Continuity as a Structural Property <co3-sec-structural>

Because continuity is defined purely by open sets, two metrics generating the same topology admit the same continuous maps even when they disagree on boundedness, Cauchy sequences, and uniform continuity.

#theorem("Continuity depends only on the topologies")[
  Let $X$ and $Y$ be sets with topologies $tau_X, tau_Y$ and $sigma_X, sigma_Y$. If $tau_X = sigma_X$ and $tau_Y = sigma_Y$ then $f : X -> Y$ is continuous with respect to $(tau_X, tau_Y)$ if and only if it is continuous with respect to $(sigma_X, sigma_Y)$. In particular, if $d, d'$ induce the same topology on $X$ and $e, e'$ induce the same topology on $Y$, then $f$ is $(d, e)$-continuous exactly when it is $(d', e')$-continuous.
] <co3-thm-continuity-topological>

#proof[
  Both definitions quantify over the same open sets: $f$ is continuous when $f ^(-1) (U)$ is open for every open $U$. Replacing a topology by an equal one changes neither the quantifier nor the condition. The metric statement is the special case in which the topologies are the metric topologies.
]

#corollary("Equivalent metrics")[
  Two metrics on $X$ induce the same topology if and only if the identity map is a homeomorphism between the two metric spaces.
] <co3-cor-equivalent-metrics>

#theorem("Homeomorphisms preserve topological properties")[
  Let $h : X -> Y$ be a homeomorphism. Then $U |-> h (U)$ is a bijection from the open sets of $X$ to the open sets of $Y$ preserving arbitrary unions and finite intersections, and it maps closed sets bijectively to closed sets. Consequently $X$ is compact if and only if $Y$ is; $X$ is connected if and only if $Y$ is; $X$ is path-connected if and only if $Y$ is; $X$ is $T_i$ if and only if $Y$ is, for $i = 0, 1, 2, 3, 4$; $X$ is paracompact if and only if $Y$ is; and $X$ has a countable base if and only if $Y$ does.
] <co3-thm-homeomorphism-preserves>

#proof[
  For the first clause, $h$ and $h ^(-1)$ are continuous, so images and preimages of open sets are open; a bijection of sets induces a bijection of power sets preserving unions and intersections, and $h (X without F) = Y without h (F)$ makes closed sets correspond. For compactness and paracompactness, pull a cover of $Y$ back along $h$, take a finite subcover or locally finite open refinement, and map it forward. For connectedness, pull a separation of $Y$ back. Paths in $X$ compose with $h$ to give paths in $Y$, and $h ^(-1)$ reverses the construction. The separation axioms are statements about points, closed sets and open neighborhoods, all transported by the first clause. Finally the image of a countable base is a countable base.
]

#theorem("Changing coordinates")[
  Let $phi : X -> X'$ be a homeomorphism and $f : X' -> RR$. Then $f$ is continuous if and only if $f compose phi$ is continuous. Consequently, if $f compose phi$ is continuous and $f$ is not, then $phi$ is not a homeomorphism.
] <co3-thm-coordinate-change>

#proof[
  If $f$ is continuous then $f compose phi$ is a composite of continuous maps. If $f compose phi$ is continuous then $f = (f compose phi) compose phi ^(-1)$ is a composite of continuous maps. The last sentence is the contrapositive of the equivalence, read in one direction.
]

#example("Polar coordinates")[
  Let $Phi : (0, infinity) times [0, 2 pi) -> RR^2 without {(0, 0)}$ be $Phi (r, theta) = (r cos theta, r sin theta)$. It is a continuous bijection, but not a homeomorphism: the inverse assigns to a point its angle in $[0, 2 pi)$, and that angle is not continuous at the positive $x$-axis, where angles approach $2 pi$ from one side and $0$ from the other. Let $f : RR^2 without {(0, 0)} -> RR$ be the angle. In polar coordinates $f$ is the second projection, which is continuous; in Cartesian coordinates it is not continuous at $(1, 0)$, since along this sequence:
  $
    f (cos(2 pi - 1 slash n), sin(2 pi - 1 slash n)) &-> 2 pi \
    &!= 0 \
    &= f (1, 0).
  $
  By @co3-thm-coordinate-change the discrepancy is possible only because $Phi$ is not a homeomorphism.
] <co3-ex-polar-coordinates>

#example("Same topology, different uniform behavior")[
  On $RR$ let $d (x, y) = abs(x - y)$ and $d' (x, y) = abs(arctan x - arctan y)$. The second is a metric because $arctan$ is injective, and it induces the same topology, because $arctan : RR -> (-pi slash 2, pi slash 2)$ is a homeomorphism. The sequence $x_n = n$ is Cauchy for $d'$, since $arctan n -> pi slash 2$, but not for $d$, because $d (n, n + 1) = 1$; so being Cauchy is not a topological property. By the mean value theorem, $d' (x, y) <= d (x, y)$, so the identity $(RR, d) -> (RR, d')$ is $1$-Lipschitz and hence uniformly continuous. In the opposite direction, the identity $(RR, d') -> (RR, d)$ is continuous (the two metrics induce the same topology) yet not uniformly continuous: for any $c > 0$, the pairs $n, n + c$ satisfy $d' (n, n + c) -> 0$ while $d (n, n + c) = c$. By contrast $min(d, 1)$ induces the same topology as $d$ and has the same Cauchy sequences, since the identity is uniformly continuous in both directions; it changes only boundedness, so the truncated metric does not witness the distinction. Topological properties are those of @co3-thm-homeomorphism-preserves; boundedness, Cauchyness and uniform continuity are properties of the metric.
] <co3-ex-same-topology-different-uniform>

== The Categorical Picture <co3-sec-top-categorical>

#recall("Categories, faithful functors, and limits")[
  By #part-ref(<co2-unit-categories>, [Part II Chapter 1]), #part-ref(<co2-unit-functors>, [Chapter 2]), and #part-ref(<co2-unit-limits>, [Chapter 4]), a functor $U : cal(C) -> cal(D)$ is *faithful* if it is injective on every hom-set, *full* if surjective on every hom-set, and *essentially surjective* if every object of $cal(D)$ is isomorphic to some $U X$; products and equalizers are characterized up to unique isomorphism by universal properties.
]

Fixing the morphisms turns metric spaces into a category: with continuous maps it is $op("Met")_"cont"$, with uniformly continuous maps $op("Met")_"unif"$, with Lipschitz maps $op("Met")_"Lip"$. Each has a faithful forgetful functor to $op("Top")$ keeping the underlying space and the map, and the isomorphisms are respectively homeomorphisms, uniform homeomorphisms and bi-Lipschitz maps. The constructions of @co3-sec-constructions are the limits and colimits in $op("Top")$: the product topology is the product, the subspace topology the initial topology for the inclusion, and the quotient topology the final topology for the quotient map. The two diagrams in @co3-sec-constructions display these universal properties; for an equivalence relation $tilde$, the quotient property identifies continuous maps out of $X slash tilde$ with continuous maps out of $X$ that are constant on every equivalence class.

#proposition([Forgetful functors between $op("Met")_"Lip"$, $op("Met")_"unif"$, $op("Met")_"cont"$, and $op("Top")$])[
  The functor $op("Met")_"cont" -> op("Top")$ is faithful but not essentially surjective, so it is not an equivalence. The functors $op("Met")_"unif" -> op("Met")_"cont"$ and $op("Met")_"Lip" -> op("Met")_"unif"$ are faithful but not full.
] <co3-prop-met-not-top>

#proof[
  Faithfulness is immediate, since a morphism of metric spaces is a function and the functor does not change it. The cofinite topology on $RR$ is not induced by any metric: a metrizable space is $T_2$ by #part-ref(<co3-prop-metric-normal>, [the normality of metric spaces]), while the cofinite topology is not $T_2$ by @co3-ex-separation-counterexamples. So the functor misses an object up to isomorphism. For the second claim, the identity $(RR, d') -> (RR, d)$ of @co3-ex-same-topology-different-uniform is continuous yet not uniformly continuous (whereas its inverse $(RR, d) -> (RR, d')$ is $1$-Lipschitz since $d' <= d$), so the hom-set inclusion $op("Met")_"unif" ((RR, d'), (RR, d)) subset.neq op("Met")_"cont" ((RR, d'), (RR, d))$ is strict; for the third, $x |-> sqrt(x)$ on $[0, infinity)$ is uniformly continuous (since $abs(sqrt(x) - sqrt(y)) <= sqrt(abs(x - y))$) but not Lipschitz near $0$.
]

Returning to the opening contrast between distances and open sets, we see the complete division of labor: open sets capture continuity, convergence, connectedness, separation, compactness, and paracompactness, while metric structure governs Cauchy sequences, boundedness, and uniform continuity. Together with subspace, product, quotient, and partition-of-unity constructions, this topological interface feeds directly into Chapter 2's categorical comparison, Chapter 3's fundamental group, Part VI's analysis, and Part IX's smooth manifolds.

#key-idea[
  A *topology* abstracts the open sets of a metric space so that continuity ($f^(-1)(U)$ open), sequence convergence, connectedness, separation axioms $T_0$--$T_4$, and universal subspace/product/quotient constructions depend only on open sets rather than distances. Second-countable locally compact Hausdorff spaces always admit locally finite open refinements (*paracompactness*) and *continuous partitions of unity*, enabling global objects to be patched from local ones.
]

== In Lean <co3-sec-topology-lean>

In mathlib, `MetricSpace` is a type class extending `TopologicalSpace`, whose fields are the open-set axioms; `IsOpen` is membership in the topology, `IsClosed` is openness of the complement, and `Continuous` is openness of preimages. Each snippet below uses anonymous `example` declarations whose types Lean checks directly, recording what the library interface accepts without asserting properties of any particular concrete space.

The first region records the metric topology: a ball is a set defined by the distance, balls are open, `MetricSpace` gives `TopologicalSpace` by an instance, and a positive ball is a neighborhood of its center. The last declaration is proved from `Metric.isOpen_iff`, so the metric reading of openness is a theorem, not an assumption.

#lean-source("/lean/TopologyAndHomology/MetricAndTopologicalSpaces.lean", "co3-metric")
#lean-snippet("/lean/TopologyAndHomology/MetricAndTopologicalSpaces.lean", "co3-metric")

The second region records the open-set axioms in the form used in the text. The arbitrary-union axiom is `isOpen_iUnion`, indexed by an arbitrary type, while the finite-intersection axiom is stated for two sets and extended by induction. The last declaration says that the family of all open sets is a basis for the topology.

#lean-source("/lean/TopologyAndHomology/MetricAndTopologicalSpaces.lean", "co3-topology")
#lean-snippet("/lean/TopologyAndHomology/MetricAndTopologicalSpaces.lean", "co3-topology")

The third region records continuity as `continuous_def`, the equivalence with preimages of open sets, then the $epsilon$-$delta$ form `Metric.continuous_iff`, composition `Continuous.comp`, and the reflexivity of `Homeomorph`. The equivalence is the one of @co3-thm-epsilon-delta; the displayed example uses metric spaces, while the library theorem itself holds for pseudometric spaces. Symmetry and transitivity of homeomorphism are `Homeomorph.symm` and `Homeomorph.trans`; they are not displayed, so the snippet establishes reflexivity only.

#lean-source("/lean/TopologyAndHomology/MetricAndTopologicalSpaces.lean", "co3-continuity")
#lean-snippet("/lean/TopologyAndHomology/MetricAndTopologicalSpaces.lean", "co3-continuity")

The fourth region records compactness as the elimination rule for finite subcovers, its preservation by continuous images, the Hausdorff step that makes compact subsets closed (@co3-lem-compact-hausdorff-normal), the image property for connected sets (mathlib's `IsConnected` includes nonemptiness), and the instance that a compact Hausdorff space is normal. The last statement corresponds to part (3) of @co3-lem-compact-hausdorff-normal (and is revisited in #note-ref(<ext3E>, [the Extended Note on separation and metrization in Part VI])); it is an instance rather than a restatement, so the snippet checks that the library's hierarchy contains the implication, not that any particular proof is used.

#lean-source("/lean/TopologyAndHomology/MetricAndTopologicalSpaces.lean", "co3-compact")
#lean-snippet("/lean/TopologyAndHomology/MetricAndTopologicalSpaces.lean", "co3-compact")

== Exercises <co3-sec-exercises>

#exercise("The truncated and arctangent metrics (foundational) \u{25C6}")[
  (a) Show that if $d$ is a metric on $X$ then $min(d, 1)$ is a metric on $X$. (b) Show that $d' (x, y) = abs(arctan x - arctan y)$ is a metric on $RR$ inducing the same topology as the Euclidean metric. (c) Show that $min(d, 1)$ has the same Cauchy sequences as $d$, and explain why this is consistent with @co3-ex-same-topology-different-uniform.
] <co3-exer-truncated-metric>

#exercise("Ultrametric triangles (foundational)")[
  Let $(X, d)$ be a metric space whose metric satisfies the ultrametric inequality $d (x, z) <= max(d (x, y), d (y, z))$. Show that every triangle is isosceles with the two longer sides equal, and deduce that in the $p$-adic metric an open ball has every one of its points as a center.
] <co3-exer-ultrametric>

#exercise("Equivalent metrics and convergent sequences \u{25C6}")[
  Let $d$ and $d'$ be metrics on $X$ inducing the same topology. Show directly, without using @co3-thm-same-sequences, that $(x_n)$ converges to $x$ for $d$ if and only if it does for $d'$. Then give two distinct topologies on the same set with the same convergent sequences, and explain why this does not contradict the metric-space theorem.
] <co3-exer-same-sequences>

#exercise("A quotient that is not Hausdorff \u{25C6}")[
  Let $X = RR times {0, 1}$ and let $tilde$ identify $(x, 0)$ with $(x, 1)$ for every $x != 0$, leaving $(0, 0)$ and $(0, 1)$ distinct. Show that $X slash tilde$, the _line with two origins_, is not Hausdorff, and identify the two points that cannot be separated. Show also that the classes of $(1 slash n, 0)$ converge to both origins, so limits are not unique.
] <co3-exer-line-two-origins>

#exercise("A continuous bijection onto a circle")[
  Show that $f : [0, 1) -> S^1$, $f (t) = (cos 2 pi t, sin 2 pi t)$, is a continuous bijection that is not a homeomorphism, by exhibiting an open subset of $[0, 1)$ whose image is not open. Then show that the same formula on $[0, 1]$ is not injective, and explain why no continuous bijection from a compact space to $S^1$ can fail to be a homeomorphism.
] <co3-exer-circle-bijection>

#exercise("Connected subsets of the line")[
  Show that a subset of $RR$ is connected if and only if it is an interval, and deduce that a continuous function $f : [a, b] -> RR$ takes every value between $f (a)$ and $f (b)$.
] <co3-exer-connected-line>

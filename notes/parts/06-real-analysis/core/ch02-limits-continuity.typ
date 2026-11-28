#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note, lean-source
#import "/notes/parts/06-real-analysis/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet

= Limits, Continuity, and Compactness <ra-u02>

Knowing how sequences converge on $RR$ still leaves two surprises when we pass to functions
and function spaces. First, pointwise continuity does not guarantee global control: on the
open interval $(0, 1)$, the continuous function $f(x) = 1/x$ is unbounded and has no maximum,
and on $RR$ the continuous function $f(x) = x^2$ requires ever smaller step sizes $delta$ as
$x$ grows. Second, pointwise limits of continuous functions need not remain continuous: each
power $f_n (x) = x^n$ is continuous on $[0, 1]$, yet their pointwise limit jumps from $0$ to
$1$ at $x = 1$.

What property of a domain such as $[0, 1]$ upgrades pointwise continuity to global boundedness,
attained extrema, and uniform step control? What convergence mode preserves continuity and
makes $C(K)$ complete, so that every contraction on it has a unique fixed point?

#prerequisites[
  - *Formal Part VI Core:* Real completeness, Archimedean property, monotone convergence,
    Cauchy sequences, and complete metric spaces (@ra-u01-def-complete, @ra-u01-thm-monotone,
    @ra-u01-def-cauchy, @ra-u01-thm-cauchy-criterion, @ra-u01-thm-limit-unique-squeeze).
  - *Formal topological background:* Metric spaces, open balls, topological spaces, bases,
    subspace and product topologies, Hausdorff separation, continuity, and homeomorphisms
    from Part V (#part-ref(<co3-unit-topology>, [Part V, Chapter 1])), recalled inline before
    their first substantial use below.
  - *Informal intuition (for motivation only):* Graphs of $1/x$, $x^2$, and $x^n$ from
    undergraduate calculus illustrate why pointwise control fails and are never invoked inside
    Core proofs.
]

#reading-guide((
  ([Metric spaces and compactness], [Rock, *Arbitrarily Close*, Ch. 3 #("\u{00A7}")#("\u{00A7}")3.1--3.6], [Part V, Chapter 1], [#("\u{00A7}")2.1--2.2]),
  ([Continuity and sequential criteria], [Rock, Ch. 4 #("\u{00A7}")#("\u{00A7}")4.1--4.5], [Definitions and proofs in this chapter], [#("\u{00A7}")2.1]),
  ([Uniform continuity and function limits], [Rock, Ch. 7], [Axler assumes these undergraduate foundations], [#("\u{00A7}")2.3--2.5]),
))

== Metric-space limits <ra-u02-sec-metric>

#recall("Metric Spaces and Continuity")[
  From #part-ref(<co3-def-metric>, [Part V, Chapter 1]), a metric space $(X, d)$ carries
  open balls and a metric topology whose continuous maps satisfy the global
  $epsilon$-$delta$ criterion (#part-ref(<co3-thm-epsilon-delta>, [Part V, Chapter 1])).
]

#definition("Metric space and open ball")[
  By #part-ref(<co3-def-metric>, [Part V, Chapter 1's metric-space definition]),
  $(X, d)$ is a metric space. For $x in X$ and $r > 0$, write
  $B(x, r) = {y in X : d(x, y) < r}$ for the open ball about $x$.
] <ra-u02-def-metric>

A punctured limit of $f(x)$ as $x -> a$ examines points arbitrarily close to, but distinct
from, $a$. At a non-isolated point, continuity at $a$ asks that this limit exist and equal
$f(a)$. At an isolated point, continuity is automatic.

#definition("Limit and continuity in metric spaces")[
  For $f : X -> Y$ between metric spaces and $a in X$ (a limit point of $X$ when taking a
  punctured limit), $lim_(x -> a) f(x) = L$ if
  $
    forall epsilon > 0, exists delta > 0, forall x in X, \
    ((0 < d_X (x, a) and d_X (x, a) < delta) ==> d_Y (f(x), L) < epsilon).
  $
  The map $f$ is _continuous at $a$_ when the punctured condition $0 < d_X (x, a)$ is dropped
  (equivalently $lim_(x -> a) f(x) = f(a)$ when $a$ is non-isolated):
  $
    forall epsilon > 0, exists delta > 0, forall x in X, \
    (d_X (x, a) < delta ==> d_Y (f(x), f(a)) < epsilon),
  $
  and $f$ is _continuous_ on $X$ when $forall a in X$, $f$ is continuous at $a$. This agrees
  with the metric $epsilon$-$delta$ criterion in #part-ref(<co3-thm-epsilon-delta>,
  [Part V, Chapter 1's continuity theorem]).
] <ra-u02-def-limit>

Working with sequences often simplifies limit proofs and counterexamples because sequences in
$RR$ obey @ra-u01-thm-limit-unique-squeeze and @ra-u01-thm-monotone.

#proposition("Sequential characterization of continuity")[
  A map $f : X -> Y$ between metric spaces is continuous at $a in X$ iff every sequence
  converging to $a$ maps to a sequence converging to $f(a)$:
  $
    f text("continuous at") a quad <=> quad &forall (x_n)_(n in NN) subset.eq X, \
      &(x_n -> a ==> f(x_n) -> f(a)).
  $
] <ra-u02-prop-sequential>

#proof[
  If $f$ is continuous at $a$, given $epsilon > 0$ choose $delta > 0$ as in @ra-u02-def-limit.
  If $x_n -> a$, choose $N$ with $d_X (x_n, a) < delta$ for all $n >= N$; then
  $d_Y (f(x_n), f(a)) < epsilon$ for $n >= N$, so $f(x_n) -> f(a)$.

  Conversely, if continuity at $a$ fails, there is $epsilon_0 > 0$ such that for every
  $n >= 1$ (taking $delta = 1/n$) one can choose $x_n in X$ with $d_X (x_n, a) < 1/n$ and
  $d_Y (f(x_n), f(a)) >= epsilon_0$. Then $x_n -> a$ while $f(x_n)$ does not converge to
  $f(a)$, a contradiction.
]

#example("Pointwise convergence need not preserve continuity")[
  On $[0, 1]$, $f_n (x) = x^n$ is continuous for every $n$ (each $f_n$ is a polynomial), but
  its pointwise limit equals $0$ for $0 <= x < 1$ and $1$ at $x = 1$, which is discontinuous
  by @ra-u02-prop-sequential along $x_k = 1 - 1/k$. Because the step size $delta$ needed for
  $x^n < epsilon$ shrinks toward $0$ as $x -> 1^-$, pointwise convergence of continuous
  functions need not preserve continuity.
] <ra-u02-example-powers>

== Compactness <co3-sec-compact>

How do we capture finiteness of a closed bounded interval in purely topological terms---without
referring to coordinates or a metric? By requiring that every cover by open sets already
reduces to finitely many of them.

#recall("Topological Spaces, Subspaces, and Hausdorffness")[
  From #part-ref(<co3-def-topology>, [Part V, Chapter 1]), a topological space $(X, tau)$
  specifies open sets $U in tau$, a subspace $K subset.eq X$ carries the induced open sets
  $U inter K$ (#part-ref(<co3-def-subspace>, [Part V, Chapter 1])), and $X$ is _Hausdorff_
  ($T_2$) if distinct points $x != y$ admit disjoint open neighborhoods $U, V$.
]

#definition("Compact space")[
  Let $X$ be a topological space, with topology as in #part-ref(<co3-def-topology>,
  [Part V, Chapter 1's topological-space definition]). An _open cover_ is a family
  $(U_i)_(i in I)$ of open subsets satisfying
  $
    X = union.big_(i in I) U_i;
  $
  a _subcover_ is a subfamily that still covers $X$. The space $X$ is _compact_ when every
  open cover admits a finite subcover:
  $
    X text("is compact") quad <=> quad &forall {U_i}_(i in I) text("open cover of") X, \
      &exists J subset.eq I text("finite"), quad X = union.big_(i in J) U_i.
  $
  A subset $K subset.eq X$ is compact when it is compact with its subspace topology from
  #part-ref(<co3-def-subspace>, [Part V, Chapter 1's subspace definition]).
] <co3-def-compact>

Before proving structural theorems, test @co3-def-compact on concrete spaces: finite covers
can fail either because the space escapes to infinity or because an open boundary misses
limit points.

#example("Compact and non-compact spaces")[
  A space with finitely many points is compact: pick one open set from the cover for each
  point. The closed interval $[0, 1]$ is compact (@co3-thm-heine-borel). The open interval
  $(0, 1)$ is not: the cover by $(1 slash n, 1)$, $n >= 2$, is nested and has no finite
  subcover. The real line is not compact, since $(-n, n)$, $n >= 1$, has none, and an
  infinite set with the discrete topology is not compact, since its cover by singletons has
  none.
] <co3-ex-compact-examples>

Compactness interacts cleanly with continuous maps and closed subsets: continuous images
preserve compactness, and inside a compact space closedness passes down to subspaces.

#theorem("Continuous images of compact spaces")[
  Let $f : X -> Y$ be continuous and let $X$ be compact. Then $f(X)$ is a compact subset of $Y$.
] <co3-thm-compact-image>

#proof[
  Let $(V_i)_(i in I)$ be open subsets of $Y$ covering $f(X)$ (any open cover in the subspace
  topology of $f(X)$ has the form $(V_i inter f(X))_(i in I)$ for open $V_i subset.eq Y$).
  Then $(f^(-1)(V_i))_(i in I)$ is an open cover of $X$, so finitely many of them, say with
  $i in J$, cover $X$. For $y in f(X)$ choose $x$ with $f(x) = y$; then $x in f^(-1)(V_i)$
  for some $i in J$, so $y in V_i$. Hence $(V_i)_(i in J)$ covers $f(X)$.
]

#theorem("Closed subspaces of compact spaces")[
  Let $X$ be compact and let $F subset.eq X$ be closed. Then $F$ is compact.
] <co3-thm-closed-in-compact>

#proof[
  Let $(U_i inter F)_(i in I)$ be an open cover of $F$, where each $U_i$ is open in $X$. Then
  $(U_i)_(i in I)$ together with $X without F$ is an open cover of $X$, because $F$ is closed
  and any point outside $F$ lies in $X without F$. A finite subcover of this cover of $X$,
  with $X without F$ removed if present, yields a finite subcover of $F$ by the $U_i$.
]

In the reverse direction, every compact subset of a Hausdorff space is closed---an
argument that replaces single-point separation with a finite subcover around $K$.

#theorem("Compact subsets of Hausdorff spaces are closed")[
  Let $X$ be Hausdorff and let $K subset.eq X$ be compact. Then $K$ is closed.
] <co3-thm-compact-hausdorff-closed>

#proof[
  Let $x in X without K$. For each $y in K$ choose disjoint open sets $U_y$ and $V_y$ with
  $x in U_y$ and $y in V_y$. The family $(V_y)_(y in K)$ covers $K$, so finitely many
  $V_(y_1), dots, V_(y_n)$ cover $K$. Then $U = U_(y_1) inter dots.c inter U_(y_n)$ is an
  open neighborhood of $x$ disjoint from $V = V_(y_1) union dots.c union V_(y_n)$, and
  $K subset.eq V$. Hence $U subset.eq X without K$, so $X without K$ is open and $K$ is
  closed.
]

Combining @co3-thm-closed-in-compact, @co3-thm-compact-image, and
@co3-thm-compact-hausdorff-closed gives a purely topological way to invert a continuous
bijection without explicitly estimating $f^(-1)$.

#corollary("Continuous bijections from compact to Hausdorff")[
  Let $f : X -> Y$ be a continuous bijection with $X$ compact and $Y$ Hausdorff. Then $f$ is
  a homeomorphism.
] <co3-cor-compact-hausdorff-bijection>

#proof[
  Let $F subset.eq X$ be closed. Then $F$ is compact by @co3-thm-closed-in-compact, so
  $f(F)$ is compact by @co3-thm-compact-image, hence closed in $Y$ by
  @co3-thm-compact-hausdorff-closed. Thus $f$ is a closed map, and a homeomorphism by
  #part-ref(<co3-prop-homeomorphism>, [the homeomorphism criterion]).
]

Compactness of $X$ is essential in @co3-cor-compact-hausdorff-bijection: the bijection
$f : [0, 1) -> S^1$, $f(t) = (cos 2 pi t, sin 2 pi t)$, is continuous onto a Hausdorff
space, yet $f^(-1)$ jumps at $(1, 0)$ because $[0, 1)$ is not compact.

Next we turn to products of compact spaces, which are needed for boxes in $RR^n$. To keep
the product cover manageable, we first restrict attention to open covers drawn from a base.

#lemma("Checking compactness on a base")[
  Let $cal(B)$ be a base for the topology of $X$. If every cover of $X$ by members of
  $cal(B)$ has a finite subcover, then $X$ is compact.
] <co3-lem-compact-base>

#proof[
  Let $(U_i)_(i in I)$ be an open cover of $X$. For each $x in X$ choose $i(x)$ with
  $x in U_(i(x))$ and then $B_x in cal(B)$ with $x in B_x subset.eq U_(i(x))$. The family
  $(B_x)_(x in X)$ is a base cover, so finitely many $B_(x_1), dots, B_(x_n)$ cover $X$, and
  the corresponding $U_(i(x_1)), dots, U_(i(x_n))$ cover $X$.
]

*Proof strategy.* To show $X times Y$ is compact when $X$ and $Y$ are compact, cover each
vertical slice ${x} times Y$ by finitely many basic rectangles $U_i times V_i$. Intersecting
the corresponding $U_i$ containing $x$ produces a "tube" $W_x times Y$ covered by those
finitely many rectangles, reducing the problem to covering $X$ by the open sets $W_x$.

#theorem("Finite products of compact spaces")[
  If $X$ and $Y$ are compact then $X times Y$ is compact.
] <co3-thm-finite-products-compact>

#proof[
  By @co3-lem-compact-base it suffices to consider covers by basic open sets $U times V$.
  Let $(U_i times V_i)_(i in I)$ be such a cover. For each $x in X$ the slice
  ${x} times Y$ is homeomorphic to $Y$, hence compact, so finitely many sets
  $U_(i_1) times V_(i_1), dots, U_(i_k) times V_(i_k)$ cover ${x} times Y$. Discarding any
  indices with $x in.not U_(i_r)$, the remaining $V_(i_r)$ cover $Y$, and the finite
  intersection $W_x = inter.big_r U_(i_r)$ is an open neighborhood of $x$ such that
  $W_x times Y$ is covered by those finitely many rectangles. The family $(W_x)_(x in X)$
  covers $X$, so finitely many $W_(x_1), dots, W_(x_m)$ cover $X$, and the union of their
  associated finite families of rectangles is a finite subcover of $X times Y$.
]

#corollary("Compact boxes")[
  If $X_1, dots, X_n$ are compact then $X_1 times dots times X_n$ is compact. In particular
  $[a_1, b_1] times dots times [a_n, b_n]$ is compact once closed intervals are compact.
] <co3-cor-compact-boxes>

Inducting on $n$ with @co3-thm-finite-products-compact proves @co3-cor-compact-boxes.
Together with completeness of $RR$ (@ra-u01-def-complete), compactness now solves the two
problems raised in the opening hook: attaining extrema and characterizing compact subsets of
$RR^n$.

#theorem("Extreme value theorem")[
  Let $X$ be a nonempty compact space and $f : X -> RR$ continuous. Then $f$ is bounded and
  attains its bounds:
  $
    exists x_"min", x_"max" in X, forall x in X, quad f(x_"min") <= f(x) <= f(x_"max").
  $
] <co3-thm-extreme-value>

#proof[
  The image $f(X)$ is compact by @co3-thm-compact-image. A compact subset of $RR$ is
  bounded, because the cover by the balls $B(0, n) = (-n, n)$ has a finite subcover, and
  closed, because $RR$ is Hausdorff and @co3-thm-compact-hausdorff-closed applies. Let
  $M = sup f(X)$, which exists by boundedness and completeness of $RR$. By @ra-u01-def-complete,
  for every $n >= 1$ there is $y_n in f(X)$ with $M - 1/n < y_n <= M$, so $y_n -> M$. Since
  $f(X)$ is closed, $M in f(X)$, hence $M = f(x_"max")$ for some $x_"max" in X$; the minimum
  follows identically using $inf f(X)$.
]

#example("When the Extreme Value Theorem fails")[
  On the non-compact domain $(0, 1)$, $f(x) = 1/x$ is continuous yet unbounded, while
  $g(x) = x$ is bounded and continuous yet attains neither its infimum $0$ nor its supremum
  $1$ on $(0, 1)$. Compactness of $X$ cannot be omitted in @co3-thm-extreme-value.
] <ra-u02-ex-noncompact-evt>

*Proof strategy.* To establish Heine--Borel on $RR^n$, first show $[0, 1]$ is compact by
taking the supremum $c$ of points $s in [0, 1]$ such that $[0, s]$ admits a finite subcover
and using an open interval around $c$ to force $c = 1$. Scaling transfers compactness to all
closed intervals, @co3-cor-compact-boxes covers boxes $[-R, R]^n$, and @co3-thm-closed-in-compact
handles any closed bounded subset.

#theorem("Heine\u{2013}Borel")[
  A subset $K subset.eq RR^n$ is compact if and only if it is closed and bounded.
] <co3-thm-heine-borel>

#proof[
  First we show $[0, 1]$ is compact. Let $(U_i)_(i in I)$ be an open cover of $[0, 1]$ and
  let $S$ be the set of $s in [0, 1]$ such that $[0, s]$ is covered by finitely many $U_i$.
  The set $S$ is nonempty because some $U_(i_0)$ contains $0$, and bounded above by $1$, so
  $c = sup S in [0, 1]$ exists by completeness. Some $U_(i_1)$ contains $c$; by openness it
  contains $[c - epsilon, c + epsilon] inter [0, 1]$ for some $epsilon > 0$. Choosing
  $s in S$ with $s > c - epsilon$ (or $s = 0$ if $c = 0$) and adjoining $U_(i_1)$ shows that
  $[0, c]$ has a finite subcover, so $c in S$. If $c < 1$, the same neighborhood $U_(i_1)$
  covers $[c, min(1, c + epsilon/2)]$, contradicting $c = sup S$. Hence $c = 1$ and $[0, 1]$
  is compact.

  Every closed interval $[a, b]$ is the continuous image of $[0, 1]$ under $t |-> a + (b-a) t$,
  hence compact by @co3-thm-compact-image, and every box $[a_1, b_1] times dots times [a_n, b_n]$
  is compact by @co3-cor-compact-boxes. For the theorem, a compact $K subset.eq RR^n$ is
  closed because $RR^n$ is Hausdorff (@co3-thm-compact-hausdorff-closed), and bounded because
  its cover by the balls $B(0, m)$, $m >= 1$, has a finite subcover. Conversely, if $K$ is
  closed and bounded then $K subset.eq [-R, R]^n$ for some $R > 0$, so $K$ is a closed subset
  of a compact space and hence compact by @co3-thm-closed-in-compact.
]

#example("Closed and bounded does not imply compact")[
  Let $X$ be an infinite set with the discrete metric. Then $X$ is closed in itself and
  bounded, since $d(x, y) <= 1$, but not compact by @co3-ex-compact-examples. A non-discrete
  example is the closed unit ball of $C[0, 1]$: the sequence $f_n (t) = t^n$ lies in it and
  has no uniformly convergent subsequence, because a uniform limit of continuous functions is
  continuous (@ra-u02-thm-uniform-limit) while the pointwise limit is $0$ on $[0, 1)$ and $1$
  at $1$. Thus @co3-thm-heine-borel depends on finite dimension: closed and bounded implies
  compact in $RR^n$ (and in every finite-dimensional normed space), but fails in
  infinite-dimensional normed spaces and in general metric spaces.
] <co3-ex-bounded-not-compact>

== Compactness and extreme values <ra-u02-sec-compact>

In general topological spaces, open-cover compactness and sequential compactness can diverge.
Inside metric spaces, however, countable ball bases force the two notions to coincide.

#definition("Sequential compactness")[
  A subset $K$ of a metric space is _sequentially compact_ if every sequence in $K$ has a
  subsequence converging to a point of $K$:
  $
    K text("is sequentially compact") quad <=> quad &forall (x_n)_(n in NN) subset.eq K, \
      &exists (n_k)_(k in NN) text("strictly increasing"), exists x in K, quad x_(n_k) -> x.
  $
  Open-cover compactness is defined for arbitrary topological spaces in @co3-def-compact; the
  two notions agree in a metric space.
] <ra-u02-def-compact>

*Proof strategy.* From an open-cover compact metric set $K$, any sequence without a cluster
point would give every point of $K$ an open ball seeing only finitely many indices, contradicting
finiteness of a subcover. Conversely, from sequential compactness we derive both total
boundedness (finitely many $r$-balls cover $K$ for every $r > 0$) and a Lebesgue number
$delta > 0$ (every $delta$-ball in $K$ sits inside a single cover member), yielding a finite
subcover.

#proposition("Open-cover and sequential compactness agree")[
  A subset $K$ of a metric space is compact in the sense of @co3-def-compact if
  and only if it is sequentially compact.
] <ra-u02-prop-compact-equivalence>

#proof[
  Suppose $K$ is open-cover compact and let $(x_n)$ be a sequence in $K$. If $(x_n)$ had no
  cluster point in $K$, then for every $x in K$ there would exist an open ball $B(x, r_x)$
  containing $x_n$ for only finitely many indices $n$. The open cover $(B(x, r_x))_(x in K)$
  of $K$ would admit a finite subcover, which could contain $x_n$ for only finitely many $n$,
  a contradiction. Thus some $x in K$ is a cluster point: for every $k >= 1$ the ball
  $B(x, 1/k)$ contains infinitely many terms, allowing us to pick $n_1 < n_2 < dots$ with
  $d(x_(n_k), x) < 1/k$, so $x_(n_k) -> x in K$.

  Conversely, assume $K$ is sequentially compact and let $(U_i)_(i in I)$ be an open cover
  of $K$. First, there exists a Lebesgue number $delta > 0$ such that every ball
  $B_K (x, delta) = B(x, delta) inter K$ ($x in K$) lies inside some $U_i$. Otherwise, for
  each $n >= 1$ choose $x_n in K$ with $B_K (x_n, 1/n)$ contained in no $U_i$. Extract a
  convergent subsequence $x_(n_k) -> x in K$; choosing $U_(i_0)$ with $x in U_(i_0)$ and
  $r > 0$ with $B_K (x, r) subset.eq U_(i_0)$, for large $k$ we have $d(x_(n_k), x) < r/2$ and
  $1/n_k < r/2$, forcing $B_K (x_(n_k), 1/n_k) subset.eq B_K (x, r) subset.eq U_(i_0)$, a
  contradiction.

  Second, $K$ can be covered by finitely many balls of radius $delta$: otherwise we could
  recursively pick $y_1 in K$ and $y_(m+1) in K without union.big_(j=1)^m B_K (y_j, delta)$,
  yielding a sequence $(y_m)$ with $d(y_m, y_j) >= delta$ for all $m != j$, which has no
  Cauchy (hence no convergent) subsequence. Taking one $U_i supset.eq B_K (y_j, delta)$ for
  each of the finitely many centers $y_1, dots, y_m$ produces a finite subcover of $K$.
] <ra-u02-proof-compact-equivalence>

#corollary("Heine\u{2013}Borel, metric form")[
  A subset of $RR^n$ is sequentially compact iff it is closed and bounded.
] <ra-u02-thm-heine-borel>

#proof[
  Apply @co3-thm-heine-borel together with the equivalence of open-cover and
  sequential compactness in @ra-u02-prop-compact-equivalence.
]

Completeness of $RR$ also underpins the intermediate value property on intervals, while
compactness yields the metric form of extreme values.

#theorem("Intermediate value theorem")[
  If $f : [a, b] -> RR$ is continuous and $f(a) < c < f(b)$, then there is $x in (a, b)$
  with $f(x) = c$.
] <ra-u02-thm-ivt>

#proof[
  Let $S = {x in [a, b] : f(x) <= c}$. Because $a in S$ and $S subset.eq [a, b]$,
  $x_0 = sup S in [a, b]$ exists by completeness. Since $f(a) < c < f(b)$, continuity at $a$
  and $b$ gives points near $a$ in $S$ and keeps points near $b$ outside $S$, so
  $a < x_0 < b$. For every $epsilon > 0$, continuity at $x_0$ gives $delta > 0$ such that
  $|s - x_0| < delta$ implies $f(x_0) < f(s) + epsilon$; by the definition of $sup S$ there
  is $s in S$ with $x_0 - delta < s <= x_0$, so $f(x_0) < f(s) + epsilon <= c + epsilon$.
  Letting $epsilon -> 0$ gives $f(x_0) <= c$. If $f(x_0) < c$, continuity at $x_0$ would
  produce $eta > 0$ such that $f(x) < c$ on $[x_0, x_0 + eta) subset.eq [a, b]$, putting
  points larger than $x_0$ in $S$ and contradicting $x_0 = sup S$. Therefore $f(x_0) = c$.
]

#corollary("Extreme value theorem, metric form")[
  A continuous real-valued function on a nonempty compact metric space is bounded
  and attains its maximum and minimum.
] <ra-u02-thm-extreme>

#proof[
  Apply @co3-thm-extreme-value directly to the metric space: the continuous image
  is a compact subset of $RR$, hence closed and bounded, and therefore contains
  its supremum and infimum.
]

== Uniform continuity and uniform convergence <ra-u02-sec-uniform>

Ordinary continuity lets $delta$ depend on the point $a$; uniform continuity demands a
single $delta$ working simultaneously across the entire domain.

#definition("Uniform continuity")[
  A map $f : X -> Y$ between metric spaces is _uniformly continuous_ if
  $
    forall epsilon > 0, exists delta > 0, forall x, y in X, \
    (d_X (x, y) < delta ==> d_Y (f(x), f(y)) < epsilon).
  $
  Unlike ordinary continuity, $delta$ does not depend on the point.
] <ra-u02-def-uniform>

#theorem("Heine\u{2013}Cantor")[
  A continuous map from a compact metric space $K$ to a metric space $Y$ is uniformly
  continuous.
] <ra-u02-thm-heine-cantor>

#proof[
  Suppose uniform continuity fails. Then some $epsilon_0 > 0$ and sequences $x_n, y_n in K$
  satisfy $d_X (x_n, y_n) < 1/n$ while $d_Y (f(x_n), f(y_n)) >= epsilon_0$. By sequential
  compactness (@ra-u02-prop-compact-equivalence), $K$ gives a convergent subsequence
  $x_(n_k) -> x in K$; since $d_X (x_(n_k), y_(n_k)) -> 0$, the triangle inequality forces
  $y_(n_k) -> x$ as well. Continuity of $f$ at $x$ implies both $f(x_(n_k)) -> f(x)$ and
  $f(y_(n_k)) -> f(x)$, contradicting $d_Y (f(x_(n_k)), f(y_(n_k))) >= epsilon_0$.
]

#example("Continuity without uniform continuity")[
  The function $f(x) = x^2$ is continuous on $RR$ but not uniformly continuous: with
  $x_n = n$ and $y_n = n + 1/n$, the input distance tends to zero while
  $|y_n^2 - x_n^2| = 2 + 1/n^2 >= 2$ does not. Thus uniform continuity is strictly stronger
  than continuity on non-compact domains; restricting $x^2$ to the compact interval $[0, 1]$
  restores uniform continuity by Heine--Cantor.
] <ra-u02-ex-not-uniform>

Just as uniform continuity chooses one $delta$ for all points $x$, uniform convergence
chooses one index $N$ for all points $x$.

#definition("Uniform convergence")[
  A sequence $f_n : X -> Y$ converges _uniformly_ to $f : X -> Y$ if
  $
    forall epsilon > 0, exists N, forall n >= N, forall x in X,
    d_Y (f_n (x), f(x)) < epsilon.
  $
] <ra-u02-def-uniform-conv>

#example("Uniform versus pointwise convergence on an interval")[
  For $g_n (x) = x/(1 + n x^2)$ on $RR$, completing the square shows $2 sqrt(n) |x| <= 1 + n x^2$,
  so $sup_(x in RR) |g_n (x)| <= 1/(2 sqrt(n)) -> 0$ and $g_n -> 0$ uniformly on all of $RR$.
  By contrast, $f_n (x) = x^n$ (@ra-u02-example-powers) converges pointwise on $[0, 1]$, yet
  $sup_(x in [0, 1]) |f_n (x) - f(x)| = 1$ for every $n$, failing uniform convergence.
] <ra-u02-ex-uniform-conv>

#theorem("Uniform limits preserve continuity")[
  If each $f_n : X -> Y$ is continuous and $f_n$ converges uniformly to $f$, then
  $f$ is continuous.
] <ra-u02-thm-uniform-limit>

#proof[
  Fix $a in X$ and $epsilon > 0$. By uniform convergence, choose $n$ with
  $d_Y (f_n (x), f(x)) < epsilon/3$ for all $x in X$. By continuity of $f_n$ at $a$, choose
  $delta > 0$ so that $d_X (x, a) < delta$ implies $d_Y (f_n (x), f_n (a)) < epsilon/3$. Whenever
  $d_X (x, a) < delta$, the triangle inequality gives
  $
    d_Y (f(x), f(a))
    &<= d_Y (f(x), f_n (x)) + d_Y (f_n (x), f_n (a)) + d_Y (f_n (a), f(a)) \
    &< epsilon/3 + epsilon/3 + epsilon/3 = epsilon.
  $
]

== Function spaces as metric spaces <ra-u02-sec-functions>

For a nonempty compact metric space $K$, every continuous function $f in C(K)$ (the set of
continuous maps $K -> RR$) is bounded by @ra-u02-thm-extreme, so the uniform metric
$d_infinity (f, g) = sup_(x in K) |f(x) - g(x)|$ is finite on $C(K)$. Convergence in $d_infinity$
is precisely uniform convergence, turning global bounds on sequences of functions into
completeness of a metric space.

#proposition([Completeness of $C(K)$])[
  For any nonempty compact metric space $K$, $(C(K), d_infinity)$ is a complete metric space.
] <ra-u02-prop-ck-complete>

#proof[
  Let $(f_n)$ be Cauchy in $(C(K), d_infinity)$. For each fixed $x in K$,
  $|f_n (x) - f_m (x)| <= d_infinity (f_n, f_m)$, so $(f_n (x))$ is Cauchy in $RR$ and converges
  by @ra-u01-thm-cauchy-criterion to a limit $f(x) in RR$. Given $epsilon > 0$, choose $N$
  such that $d_infinity (f_n, f_m) < epsilon/2$ for all $n, m >= N$. For each $x in K$ and
  $n >= N$, letting $m -> infinity$ in $|f_n (x) - f_m (x)| < epsilon/2$ yields
  $|f_n (x) - f(x)| <= epsilon/2 < epsilon$. Thus $f_n -> f$ uniformly on $K$, so
  $f in C(K)$ by @ra-u02-thm-uniform-limit and $d_infinity (f_n, f) -> 0$.
]

Completeness of metric spaces such as $RR^n$ and $C(K)$ gives a powerful existence engine
for nonlinear equations and differential equations: any map that shrinks all distances by a
strict factor $q < 1$ possesses a unique fixed point obtained by iteration.

#definition("Contraction mapping")[
  Let $(X, d)$ be a metric space. A map $T : X -> X$ is a _contraction_ (with contraction
  factor $q$) if some factor $0 <= q < 1$ contracts all distances:
  $
    exists q in [0, 1), forall x, y in X, quad d(T(x), T(y)) <= q d(x, y).
  $
] <ra-u02-def-contraction>

Notice the strict requirement $q < 1$. Merely satisfying $d(T(x), T(y)) < d(x, y)$ for
$x != y$ is not enough: on the complete space $[0, infinity)$, the map
$T(x) = x + 1/(x + 1)$ satisfies $|T(x) - T(y)| < |x - y|$ for distinct $x, y$ (because
$0 < T'(x) = 1 - 1/(x+1)^2 < 1$), yet $T(x) > x$ everywhere so $T$ has no fixed point.
Likewise, on the incomplete space $(0, 1]$, $T(x) = x/2$ is a $1/2$-contraction whose iterates
approach $0 in.not (0, 1]$.

*Proof strategy.* Starting from any $x_0 in X$, form the Picard iterates $x_(n+1) = T(x_n)$.
Successive distances shrink geometrically by $q^n d(x_1, x_0)$, making $(x_n)$ Cauchy by the
geometric series bound; completeness yields a limit $x^*$, continuity of $T$ gives
$T(x^*) = x^*$, and the contraction inequality forces uniqueness.

#theorem("Banach contraction mapping theorem")[
  Let $(X, d)$ be a nonempty complete metric space and $T : X -> X$ a contraction with
  constant $0 <= q < 1$. Then $T$ has a unique fixed point $x^* in X$ ($T(x^*) = x^*$).
  Moreover, for any initial point $x_0 in X$, the sequence defined by $x_(n+1) = T(x_n)$
  converges to $x^*$ with error estimate
  $
    d(x_n, x^*) <= q^n/(1 - q) d(x_1, x_0) quad (n >= 0).
  $
] <ra-u02-thm-banach-contraction>

#proof[
  If $x^*$ and $y^*$ are both fixed points, then $d(x^*, y^*) = d(T(x^*), T(y^*)) <=
  q d(x^*, y^*)$; since $q < 1$, this forces $d(x^*, y^*) = 0$, proving uniqueness.

  For existence, fix $x_0 in X$ and define $x_(n+1) = T(x_n)$ recursively. By induction on
  $k >= 0$, $d(x_(k+1), x_k) <= q^k d(x_1, x_0)$. For any $m > n >= 0$, the triangle
  inequality and the finite geometric sum (@ra-u01-ex-geometric) give
  $
    d(x_m, x_n) <= sum_(k=n)^(m-1) d(x_(k+1), x_k) <= (sum_(k=n)^(m-1) q^k) d(x_1, x_0) <= q^n/(1 - q) d(x_1, x_0).
  $
  Since $0 <= q < 1$, $q^n -> 0$, so $(x_n)$ is Cauchy. Because $(X, d)$ is complete, there
  exists $x^* in X$ with $x_n -> x^*$. Every contraction is continuous (take $delta = epsilon$
  when $q = 0$, or $delta = epsilon/q$), so $x_(n+1) = T(x_n) -> T(x^*)$; uniqueness of
  limits (@ra-u01-thm-limit-unique-squeeze) gives $T(x^*) = x^*$. Letting $m -> infinity$ in
  the Cauchy bound above yields $d(x_n, x^*) <= (q^n/(1 - q)) d(x_1, x_0)$.
]

#example("Solving a fixed-point equation by contraction")[
  On the closed (hence complete) interval $X = [0, 1]$, define $T(x) = (x^2 + 1)/4$. For
  every $x in [0, 1]$ we have $T(x) in [1/4, 1/2] subset.eq [0, 1]$, and for all
  $x, y in [0, 1]$,
  $
    |T(x) - T(y)| = abs(x + y)/4 dot |x - y| <= 1/2 |x - y|.
  $
  Thus $T$ is a $1/2$-contraction on $[0, 1]$, so @ra-u02-thm-banach-contraction guarantees
  a unique fixed point $x^* = 2 - sqrt(3) in [0, 1]$ with $2^(-n)$ convergence from any
  starting point $x_0 in [0, 1]$.
] <ra-u02-ex-contraction>

#lean-source("/lean/RealAnalysis/RealFoundations.lean", "ra-uniform-continuity")
#lean-snippet("/lean/RealAnalysis/RealFoundations.lean", "ra-uniform-continuity")

The Lean snippet records `CompactSpace.uniformContinuous_of_continuous` directly as a
mathlib topological theorem for compact metric spaces, whereas the prose proof of
@ra-u02-thm-heine-cantor uses sequential compactness and a contradiction sequence.

Returning to the questions that opened this chapter: compactness replaces finite cardinality
by finite open subcovers, forcing continuous functions on compact domains to attain their
extrema and share a single modulus $delta$ (uniform continuity). Uniform convergence is the
matching global mode for function sequences, preserving continuity and making $C(K)$ a
complete metric space where @ra-u02-thm-banach-contraction constructs unique fixed points.

#key-idea[
  Compactness converts pointwise continuity into one modulus of continuity shared over the
  entire domain. Uniform convergence is the corresponding global mode for sequences of
  functions, making $C(K)$ complete and unlocking contraction fixed points.
]

== Exercises <ra-u02-sec-exercises>

#exercise("Closed subspaces and continuous images of compact spaces")[
  Let $X$ be a compact topological space.
  (a) Let $F subset.eq X$ be closed. Construct an open cover of $X$ from any open cover of
  $F$ to prove that $F$ is compact.
  (b) Let $f : X -> Y$ be continuous. Construct an open cover of $X$ from any open cover
  of $f(X)$ in $Y$ to prove directly that $f(X)$ is compact.
  Compare the two open-cover constructions: pinpoint where closedness of $F$ enters in (a),
  where continuity of $f$ enters in (b), and why (b) is proved directly rather than deduced
  from (a).
] <ra-u02-ex-closed>

#exercise("Failure of uniform convergence for powers")[
  Show that $x^n$ does not converge uniformly on $[0,1]$ to its pointwise
  limit. Determine whether convergence is uniform on $[0,r]$ for $0<r<1$.
] <ra-u02-ex-powers>

#exercise([Completeness of $C(K)$])[
  Fill in the proof that $C(K)$ is complete for the uniform metric, identifying
  exactly where completeness of $RR$ and uniform convergence are used.
] <ra-u02-ex-ck>

#exercise([Closed bounded subsets of $C [0, 1]$])[
  Show that the closed unit ball of $C [0, 1]$ with the sup metric is closed and bounded but
  not compact, by proving that the sequence $f_n (t) = t^n$ has no uniformly convergent
  subsequence. Which hypothesis of @co3-thm-heine-borel fails, and why is the theorem not
  contradicted?
] <co3-exer-c01-ball>

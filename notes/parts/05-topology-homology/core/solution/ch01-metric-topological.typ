#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 1 --- Metric and Topological Spaces])

#solution(<co3-exer-truncated-metric>)[
  *(a) The truncated metric.* Positivity, symmetry and the identity of indiscernibles
  for $min(d, 1)$ are inherited from $d$. For the triangle inequality it is enough to show
  $ min(d (x, z), 1) <= min(d (x, y), 1) + min(d (y, z), 1). $ If either term on the right
  equals $1$ then the right side is at least $1$, which bounds the left side. Otherwise both terms
  are $d (x, y)$ and $d (y, z)$, so the right side is at least $d (x, z)$, which is at
  least $min(d (x, z), 1)$.

  *(b) The arctangent metric.* $arctan$ is injective, so $d' (x, y) = abs(arctan x - arctan y)$
  is the pullback of the Euclidean metric along an injection and is a metric. That $d'$
  induces the Euclidean topology is the statement that $arctan : RR -> (-pi slash 2, pi slash 2)$
  is a homeomorphism, and it also follows from the $epsilon$-$delta$ criterion of
  @co3-thm-epsilon-delta: $arctan$ is continuous, which gives $delta$ for prescribed
  $epsilon$, and its inverse $tan$ is continuous at $arctan x$, which gives the converse.

  *(c) Cauchy sequences.* If $(x_n)$ is Cauchy for $d$ and $epsilon in (0, 1)$, then
  $d (x_m, x_n) < epsilon$ for large $m, n$, and for those indices
  $min(d (x_m, x_n), 1) = d (x_m, x_n) < epsilon$; so $(x_n)$ is Cauchy for $min(d, 1)$,
  and the converse is the same estimate read backwards. There is no contradiction with
  @co3-ex-same-topology-different-uniform: that example separates the metrics by the
  arctangent metric, whose Cauchy sequences differ, not by truncation, which preserves them.
  What truncation destroys is boundedness: $d$ is unbounded on $RR$ while $min(d, 1)$ is
  bounded by $1$, and the topology is unchanged, so boundedness is not topological.
]

#solution(<co3-exer-same-sequences>)[
  *(a) The direct proof.* Suppose $tau_d = tau_(d')$ and let $x_n -> x$ for $d$. Given
  $epsilon > 0$, the ball $B_(d') (x, epsilon)$ is $tau_(d')$-open, hence $tau_d$-open, so it
  contains some $B_d (x, delta)$ with $delta > 0$. Since $x_n -> x$ for $d$, the points
  $x_n$ lie in $B_d (x, delta)$ for all large $n$, hence in $B_(d') (x, epsilon)$. So
  $x_n -> x$ for $d'$, and the converse is the same argument with the metrics exchanged.

  *(b) Same sequences, different topologies.* On $RR$ let $tau_"disc"$ be the discrete
  topology and $tau_"coc"$ the cocountable topology. A sequence converges to $x$ in
  $tau_"disc"$ exactly when it is eventually equal to $x$, because ${x}$ is open. It
  converges to $x$ in $tau_"coc"$ exactly when it is eventually equal to $x$: if $x_n != x$
  for infinitely many $n$, then $A = {x_n : n in NN, x_n != x}$ is countable, so
  $RR without A$ is a cocountable open set containing $x$ and containing none of those
  terms, contradicting convergence. So the two topologies have exactly the same convergent
  sequences with the same limits, and they differ, since ${0}$ is $tau_"disc"$-open and not
  $tau_"coc"$-open.

  *(c) Why the theorem is not contradicted.* @co3-thm-same-sequences compares two *metrics*
  on the same set, and its proof uses a countable neighborhood basis at each point. The
  pair above is a pair of topologies, and the cocountable topology on $RR$ is induced by no
  metric: it is not $T_2$, while every metrizable space is $T_4$ by #part-ref(<co3-prop-metric-normal>, [the normality of metric spaces]).
  So there is no pair of metrics to which the theorem could apply, and the hypothesis that
  both topologies are metric is exactly what fails.
]

#solution(<co3-exer-line-two-origins>)[
  Let $X = RR times {0, 1}$, let $q : X -> Y$ be the quotient map identifying $(x, 0)$ with
  $(x, 1)$ for every $x != 0$, and let $p = q (0, 0)$ and $q_0 = q (0, 1)$ be the origins.

  *(a) The origins are not separated.* Let $U, V subset.eq Y$ be open with $p in U$ and
  $q_0 in V$, and put $A = q ^(-1) (U)$, $B = q ^(-1) (V)$. Both are open in $X$ and saturated:
  for $x != 0$ one has $(x, 0) in A$ if and only if $(x, 1) in A$, and similarly for $B$.
  Since $A$ contains $(0, 0)$ and is open, there is $epsilon > 0$ with
  $(-epsilon, epsilon) times {0} subset.eq A$, and by saturation
  $(-epsilon, epsilon) without {0} times {1} subset.eq A$ as well. Since $B$ contains
  $(0, 1)$, there is $delta > 0$ with $(-delta, delta) times {1} subset.eq B$, and by
  saturation $(-delta, delta) without {0} times {0} subset.eq B$. For $t != 0$ with
  $abs(t) < min(epsilon, delta)$ the point $(t, 0)$ lies in $A$, because $abs(t) < epsilon$,
  and in $B$, because $(t, 1) in B$ and $B$ is saturated. Hence $U inter V != emptyset$:
  the origins have no disjoint neighborhoods.

  *(b) The origins are both limits.* Let $U$ be an open neighborhood of $p$ and
  $A = q ^(-1) (U)$, so $A$ is saturated, open and contains $(0, 0)$. Choose $epsilon > 0$ with
  $(-epsilon, epsilon) times {0} subset.eq A$. For $n > 1 slash epsilon$ the point
  $(1 slash n, 0)$ lies in $A$, so the class $q (1 slash n, 0)$ lies in $U$. Hence the classes
  of $(1 slash n, 0)$ converge to $p$, and the same argument with $q_0$ in place of $p$ shows
  that they converge to $q_0$ as well: limits are not unique.

  *(c) What the example shows.* The space $X = RR times {0, 1}$ is metrizable, so a quotient
  of a metric space need not be $T_2$; this is a $T_1$ instance of the failure exhibited in
  @co3-thm-quotient-not-hausdorff, where the source was $RR$. The quotient $Y$ is nevertheless
  $T_1$: the preimage of ${p}$ is ${(0, 0)}$, which is closed in $X$, and the preimages of the
  other one-point sets are closed for the same reason. So $Y$ is a $T_1$ space that is not
  $T_2$ arising as a quotient of a metric space, and no pair of open sets separates the two
  origins.
]

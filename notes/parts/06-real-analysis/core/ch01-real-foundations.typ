#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note, lean-source
#import "/notes/parts/06-real-analysis/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet

= Completeness, Sequences, and Series <ra-u01>

In informal calculus, one routinely passes to limits of decimal approximations---writing
$1, 1.4, 1.41, 1.414, dots -> sqrt(2)$---and sums infinite geometric or Taylor series without
asking whether the ambient number system actually contains the limit. Inside the rational
numbers $QQ$, that assumption fails immediately: the decimal truncations of $sqrt(2)$ move
arbitrarily close to one another, yet no rational number $q$ satisfies $q^2 = 2$. Likewise,
knowing that successive terms $a_n$ of a sequence satisfy $a_(n+1) - a_n -> 0$ is not enough
to guarantee convergence, as the partial sums $1 + 1/2 + dots + 1/n$ grow without bound.

To put analysis on solid ground, we need an axiom separating $RR$ from $QQ$ that guarantees
the existence of limits without naming them in advance, together with an internal test that
recognizes convergent sequences and series directly from their own terms.

#prerequisites[
  - *Formal foundations:* Sets, functions, and natural-number induction from Part I
    (#part-ref(<co5-thm-induction>, [Part I, Chapter 5])); upper and lower bounds in ordered
    sets (#part-ref(<co3-def-bounds>, [Part I, Chapter 3])); and the ordered-field axioms of
    $QQ$ and $RR$ (specifically, $RR$ is an ordered field containing $QQ$ and $NN$).
  - *Formal metric vocabulary:* The notion of a metric space $(X, d)$ from Part V
    (#part-ref(<co3-def-metric>, [Part V, Chapter 1])), recalled inline before its first use in
    @ra-u01-def-cauchy.
  - *Informal intuition (for motivation only):* Decimal expansions, rational approximations, and
    elementary series from undergraduate calculus motivate examples and are never invoked as
    justifications inside Core proofs.
]

#reading-guide((
  ([Completeness and ordered-field properties], [Rock, *Arbitrarily Close*, #("\u{00A7}")#("\u{00A7}")1.2--1.4], [Source metadata and license in `textbook/part06/SOURCES.md`], [#("\u{00A7}")1.1]),
  ([Convergent/Cauchy sequences and Bolzano--Weierstrass], [Rock, Ch. 2, #("\u{00A7}")#("\u{00A7}")2.1--2.7], [Axler assumes the elementary real-analysis route], [#("\u{00A7}")1.2--1.3]),
  ([Series and convergence tests], [Rock, Ch. 8], [Geometric and comparison arguments in this chapter], [#("\u{00A7}")1.4]),
))

== Completeness and order <ra-u01-sec-completeness>

Informal arithmetic treats $RR$ as a continuous line with no gaps. Formally, that geometric
picture is captured by a single order axiom: every nonempty set of real numbers that cannot
escape to $+infinity$ has a sharp ceiling.

#definition("Least upper bound and completeness")[
  A number $s in RR$ is a _least upper bound_ (supremum, written $sup A$) of a subset
  $A subset.eq RR$ if it is an upper bound of $A$ and no strictly smaller real number $t < s$ is
  an upper bound:
  $
    (forall a in A, a <= s) quad and quad (forall t < s, exists a in A, t < a).
  $
  The real line is _complete_ if every nonempty set $A subset.eq RR$ bounded above has a least
  upper bound in $RR$:
  $
    forall A subset.eq RR, quad &((A != emptyset and exists M in RR, forall a in A, a <= M) \
      &==> exists s in RR, s = sup A).
  $
  Equivalently, by passing to $-A$, every nonempty set bounded below has a greatest lower
  bound (infimum, written $inf A$).
] <ra-u01-def-complete>

Notice the distinct roles of the two clauses in @ra-u01-def-complete. The first clause guarantees
that $s$ sits at or above all elements of $A$; the second rules out strict excess---given any
$epsilon > 0$, setting $t = s - epsilon < s$ produces $a in A$ with $s - epsilon < a <= s$.
Crucially, $sup A$ need not belong to $A$ itself.

#example("Suprema inside and outside a set")[
  + For $A = [0, 1)$, the number $s = 1$ satisfies $a <= 1$ for every $a in A$. If $t < 1$, put
    $a = max(0, (t + 1)/2) in [0, 1)$, so $t < a$. Hence $sup [0, 1) = 1$, even though
    $1 in.not A$.
  + In contrast, let $B = {q in QQ : q^2 < 2, q > 0}$. In $RR$, completeness yields $s = sup B$,
    and one checks $s^2 = 2$; in $QQ$ itself, $B$ is nonempty and bounded above by $2$, yet
    no rational number satisfies both clauses of a least upper bound.
] <ra-u01-ex-supremum>

Three foundational tools follow directly from completeness: natural numbers cannot be bounded
above, rational numbers sit arbitrarily close to any real number, and bounded monotone sequences
always converge.

#lemma("Archimedean property and density of the rationals")[
  (a) For every $x in RR$ there is $n in NN$ with $x < n$. (b) If $a < b$ in $RR$, there is
  $q in QQ$ with $a < q < b$.
] <ra-u01-lem-archimedean>

#proof[
  If $NN$ were bounded above, completeness would give $s = sup NN$. Then $s - 1 < s$ is not an
  upper bound, so some $n in NN$ satisfies $s - 1 < n$; hence $s < n + 1 in NN$, contradicting
  that $s$ is an upper bound of $NN$. This proves (a).

  For (b), since $b - a > 0$, part (a) gives $n in NN$ with $n > 1/(b - a)$, so $1/n < b - a$.
  Applying (a) to $|n a|$ produces integers bounding $n a$ above and below, so the set of
  integers $m > n a$ is nonempty and bounded below; taking its least element $m in ZZ$ gives
  $m - 1 <= n a < m$, hence $n a < m <= n a + 1$. Dividing by $n$ yields
  $
    a < m/n <= a + 1/n < b,
  $
  so $q = m/n in QQ$ lies strictly between $a$ and $b$.
]

#proposition("Monotone convergence for real sequences")[
  If $(x_n)$ is increasing ($x_n <= x_(n+1)$ for all $n$) and bounded above, then it converges
  to $L = sup {x_n : n in NN}$. If $(x_n)$ is decreasing and bounded below, it converges to
  $inf {x_n : n in NN}$.
] <ra-u01-thm-monotone>

#proof[
  Let $L = sup {x_n : n in NN}$, which exists by completeness. Given $epsilon > 0$, $L - epsilon$
  is not an upper bound, so some $N$ satisfies $L - epsilon < x_N$. For every $n >= N$,
  monotonicity and the upper-bound property give $L - epsilon < x_N <= x_n <= L$. Thus
  $abs(x_n - L) < epsilon$ for all $n >= N$, so $x_n -> L$. Applying this result to $(-x_n)$
  yields the decreasing case.
]

#example("Why the rational numbers are incomplete")[
  Choose rational $q_n$ to be the decimal truncation of $sqrt(2)$ after $n$ digits (more
  explicitly, the largest multiple of $10^(-n)$ whose square is below $2$). Then
  $|q_n - q_m| <= 10^(-n)$ for $m >= n$, so $(q_n)$ is Cauchy in $QQ$ (@ra-u01-def-cauchy).
  It has no rational limit: if $q_n -> q in QQ$, algebraic limit laws give $q^2 = 2$, which
  is impossible in $QQ$ since any reduced fraction $p/r$ with $p^2 = 2 r^2$ forces both $p$
  and $r$ to be even. In $RR$, monotone convergence applies directly because $(q_n)$ is
  increasing and bounded above by $2$, producing the limit $sqrt(2) in RR$.
] <ra-u01-ex-rationals>

== Limits and Cauchy sequences <ra-u01-sec-sequences>

Monotone convergence applies only to monotone sequences. To test general sequences---especially
oscillating ones whose limit we do not yet know---we replace closeness to an unknown target $x$
by closeness among the terms themselves.

#recall("Metric Spaces")[
  By #part-ref(<co3-def-metric>, [Part V, Chapter 1]), a _metric space_ $(X, d)$ consists of
  a set $X$ and a function $d : X times X -> [0, infinity)$ satisfying positivity ($d(x, y) = 0$
  iff $x = y$), symmetry ($d(x, y) = d(y, x)$), and the triangle inequality
  $d(x, z) <= d(x, y) + d(y, z)$. On $RR$, the standard metric is $d(x, y) = |x - y|$.
]

#definition("Convergence and Cauchy condition")[
  A sequence $(x_n)$ in a metric space $(X, d)$ _converges_ to $x in X$ (written $x_n -> x$) if
  $
    forall epsilon > 0, exists N, forall n >= N, quad d(x_n, x) < epsilon.
  $
  It is _Cauchy_ if
  $
    forall epsilon > 0, exists N, forall m, n >= N, quad d(x_m, x_n) < epsilon.
  $
  The metric space $(X, d)$ is _complete_ if every Cauchy sequence in $X$ converges to a point
  of $X$:
  $
    (X, d) text("is complete") quad <=> quad &forall (x_n)_(n in NN) subset.eq X, \
      &((x_n) text("is Cauchy") ==> exists x in X, x_n -> x).
  $
] <ra-u01-def-cauchy>

Notice that the Cauchy condition quantifies over *both* $m >= N$ and $n >= N$, not merely
adjacent terms $n$ and $n + 1$. Requiring only $d(x_(n+1), x_n) -> 0$ is strictly weaker.

#example("Adjacent differences tending to zero do not force convergence")[
  + Let $x_n = 1/n$ in $RR$ ($n >= 1$). For $m, n >= N$, $|1/m - 1/n| <= 1/N$, so $(x_n)$ is
    Cauchy and converges to $0$.
  + Let $H_n = sum_(k=1)^n 1/k$. Adjacent terms satisfy $H_(n+1) - H_n = 1/(n+1) -> 0$, yet
    $
      H_(2n) - H_n = sum_(k=n+1)^(2n) 1/k >= n dot 1/(2n) = 1/2
    $
    for every $n >= 1$. Thus $(H_n)$ fails the Cauchy condition for $epsilon = 1/2$ and diverges.
] <ra-u01-ex-cauchy-vs-adjacent>

#theorem("A convergent sequence is Cauchy")[
  Every convergent sequence in a metric space is Cauchy.
] <ra-u01-thm-conv-cauchy>

#proof[
  Suppose $x_n -> x$. Given $epsilon > 0$, choose $N$ such that $d(x_n, x) < epsilon/2$ for all
  $n >= N$. Then for any $m, n >= N$, the triangle inequality gives
  $
    d(x_m, x_n) <= d(x_m, x) + d(x, x_n) < epsilon/2 + epsilon/2 = epsilon.
  $
]

The converse fails in incomplete spaces such as $QQ$ (@ra-u01-ex-rationals), but holds in $RR$
precisely because order completeness creates limits via nested intervals.

*Proof strategy.* To prove that every real Cauchy sequence converges, first check that a Cauchy
sequence is bounded. Then repeatedly bisect a closed interval containing the sequence to extract
a convergent subsequence (Bolzano--Weierstrass), using completeness to locate the common point of
the nested intervals; finally, use the Cauchy estimate to pull the entire sequence into any
neighborhood of that subsequential limit.

#theorem("Cauchy criterion for real convergence")[
  A sequence of real numbers converges in $RR$ if and only if it is Cauchy.
] <ra-u01-thm-cauchy-criterion>

#proof[
  One direction is @ra-u01-thm-conv-cauchy. Conversely, suppose $(x_n)$ is Cauchy in $RR$.
  Taking $epsilon = 1$ gives $N$ such that $|x_n - x_N| < 1$ for all $n >= N$, so $|x_n| <=
  max(|x_0|, dots, |x_(N-1)|, |x_N| + 1) =: M$ for every $n$: thus $(x_n)$ lies in $[-M, M]$.

  Next construct nested intervals $I_k = [a_k, b_k]$ inductively starting from $I_0 = [-M, M]$,
  each containing $x_n$ for infinitely many indices $n$. Given $I_k = [a_k, b_k]$, split it at
  its midpoint $m_k = (a_k + b_k)/2$ into $[a_k, m_k]$ and $[m_k, b_k]$; at least one half
  contains $x_n$ for infinitely many $n$, and we choose that half as $I_(k+1)$. Then
  $b_k - a_k = 2 M dot 2^(-k) -> 0$, the left endpoints $(a_k)$ increase and are bounded above
  by $M$, and @ra-u01-thm-monotone yields $x = sup_k a_k in RR$. Because $a_n <= b_k$ for all
  $n, k$, we have $a_k <= x <= b_k$ for every $k$. Picking $n_0 < n_1 < dots$ inductively with
  $x_(n_k) in I_k$ gives $|x_(n_k) - x| <= b_k - a_k -> 0$, so $x_(n_k) -> x$.

  Finally, given $epsilon > 0$, choose $N$ so that $|x_m - x_n| < epsilon/2$ for all
  $m, n >= N$, and then choose $k$ with $n_k >= N$ and $|x_(n_k) - x| < epsilon/2$. For every
  $n >= N$,
  $
    |x_n - x| <= |x_n - x_(n_k)| + |x_(n_k) - x| < epsilon/2 + epsilon/2 = epsilon.
  $
  Hence $x_n -> x$.
]

#theorem("Uniqueness of limits and the squeeze principle")[
  A convergent sequence in a metric space has at most one limit. In $RR$, if
  $x_n <= y_n <= z_n$ eventually and $x_n, z_n -> L$, then $y_n -> L$.
] <ra-u01-thm-limit-unique-squeeze>

#proof[
  If $x_n -> x$ and $x_n -> y$, then $0 <= d(x, y) <= d(x, x_n) + d(x_n, y)$. Given
  $epsilon > 0$, taking $n$ sufficiently large makes both terms on the right less than
  $epsilon/2$, so $d(x, y) < epsilon$ for every $epsilon > 0$, forcing $d(x, y) = 0$ and
  $x = y$. For the squeeze statement, given $epsilon > 0$, choose $N$ such that for all
  $n >= N$ we have $x_n <= y_n <= z_n$, $L - epsilon < x_n$, and $z_n < L + epsilon$. Then
  $L - epsilon < y_n < L + epsilon$ for all $n >= N$, so $y_n -> L$.
]

#lean-source("/lean/RealAnalysis/RealFoundations.lean", "ra-sequences")
#lean-snippet("/lean/RealAnalysis/RealFoundations.lean", "ra-sequences")

The Lean companion formalizes both `convergent_sequence_is_cauchy` (matching the
$epsilon/2$ and triangle-inequality proof above) and `limit_unique` in arbitrary metric
spaces; in mathlib, limit uniqueness follows from the Hausdorffness of every metric space,
while completeness of $RR$ is carried separately by the `CompleteSpace RR` instance.

Even when a bounded real sequence $(x_n)$ oscillates without converging, its asymptotic
upper and lower envelopes always exist in $RR union {-infinity, +infinity}$ and govern
series tests.

#definition("Limit superior and limit inferior")[
  Let $(x_n)$ be a real sequence. For each $N in NN$, set $s_N = sup_(n >= N) x_n in
  (-infinity, +infinity]$ and $i_N = inf_(n >= N) x_n in [-infinity, +infinity)$. Since $(s_N)$
  is nonincreasing and $(i_N)$ is nondecreasing, define
  $
    limsup_(n -> infinity) x_n = inf_(N in NN) s_N = lim_(N -> infinity) sup_(n >= N) x_n,
    quad
    liminf_(n -> infinity) x_n = sup_(N in NN) i_N = lim_(N -> infinity) inf_(n >= N) x_n,
  $
  taking values in $[-infinity, +infinity]$ (with $limsup x_n = +infinity$ if $x_n$ is
  unbounded above, and $liminf x_n = -infinity$ if $x_n$ is unbounded below).
] <ra-u01-def-limsup>

Unpacking @ra-u01-def-limsup yields the working threshold rules used in convergence tests:
if $limsup x_n < r$, then some tail $s_N < r$, so $x_n < r$ for all $n >= N$; conversely,
if $limsup x_n > r$, then $s_N > r$ for every $N$, so $x_n > r$ for infinitely many $n$.

#example("Asymptotic envelopes of an oscillating sequence")[
  For $x_n = (-1)^n (1 + 1/n)$ ($n >= 1$), even terms satisfy $x_(2k) = 1 + 1/(2k) -> 1$
  and odd terms satisfy $x_(2k+1) = -(1 + 1/(2k+1)) -> -1$. For $N >= 1$,
  $s_N = 1 + 1/N$ (or $1 + 1/(N+1)$ if $N$ is odd), so $limsup_(n -> infinity) x_n = 1$,
  while $liminf_(n -> infinity) x_n = -1$. The sequence does not converge because its
  upper and lower limits disagree.
] <ra-u01-ex-limsup>

== Infinite series <ra-u01-sec-series>

An infinite sum has no algebraic meaning on its own; it is defined strictly as a limit of
finite partial sums, and absolute convergence ensures that cancellations cannot disguise
divergent tails.

#definition("Series and absolute convergence")[
  For a sequence $(a_n)$ in $RR$, the _series_ is
  $
    sum_(n=0)^infinity a_n = lim_(N -> infinity) s_N, quad s_N = sum_(n=0)^N a_n,
  $
  whenever this limit of partial sums exists in $RR$. The series _converges absolutely_ if
  $sum_(n=0)^infinity |a_n|$ converges.
] <ra-u01-def-series>

#theorem("Absolute convergence implies convergence")[
  If $sum_(n=0)^infinity |a_n|$ converges, then $sum_(n=0)^infinity a_n$ converges.
] <ra-u01-thm-absolute>

#proof[
  The partial sums $T_N = sum_(n=0)^N |a_n|$ are nondecreasing and convergent, hence Cauchy by
  @ra-u01-thm-conv-cauchy. For any $M > N$, the triangle inequality gives
  $
    abs(sum_(n=N+1)^M a_n) <= sum_(n=N+1)^M |a_n| = T_M - T_N.
  $
  Given $epsilon > 0$, choose $N_0$ so that $T_M - T_N < epsilon$ whenever $M > N >= N_0$.
  Then $|s_M - s_N| < epsilon$ for all $M > N >= N_0$, so $(s_N)$ is Cauchy and converges in
  $RR$ by @ra-u01-thm-cauchy-criterion.
]

#example("Geometric series and the harmonic series")[
  For $|r| < 1$, multiplying $(1 - r)$ by the partial sum telescopes to
  $
    sum_(n=0)^N r^n = (1 - r^(N+1))/(1 - r) -> 1/(1 - r) quad (N -> infinity),
  $
  so $sum_(n=0)^infinity r^n = 1/(1 - r)$; for $|r| >= 1$, $|r^n| >= 1$ does not tend to $0$
  and the series diverges. On the other hand, for the harmonic series $sum_(n=1)^infinity 1/n$,
  the block from $2^k + 1$ through $2^(k+1)$ has $2^k$ terms each at least $1/2^(k+1)$, so
  every block adds at least $1/2$ and the partial sums are unbounded. Thus $a_n -> 0$ is
  necessary for series convergence (since $a_n = s_n - s_(n-1)$), but not sufficient.
] <ra-u01-ex-geometric>

Comparison against convergent geometric series yields the two standard tests.

#proposition("Comparison and ratio tests")[
  If $0 <= a_n <= b_n$ eventually and $sum b_n$ converges, then $sum a_n$ converges. If
  $a_n > 0$ eventually and
  $
    limsup_(n -> infinity) (a_(n+1)/a_n) < 1,
  $
  then $sum a_n$ converges. If $a_n > 0$ eventually and
  $
    liminf_(n -> infinity) (a_(n+1)/a_n) > 1,
  $
  then $a_n$ does not tend to zero and $sum a_n$ diverges.
] <ra-u01-prop-tests>

#proof[
  For comparison, choose $N_0$ such that $0 <= a_n <= b_n$ for all $n >= N_0$. For
  $M > N >= N_0$, we have $0 <= sum_(n=N+1)^M a_n <= sum_(n=N+1)^M b_n$; since the partial
  sums of $sum b_n$ are Cauchy, so are those of $sum a_n$, and @ra-u01-thm-cauchy-criterion
  gives convergence.

  For the ratio test, suppose $L = limsup_(n -> infinity) (a_(n+1)/a_n) < 1$ and choose $r$
  with $L < r < 1$. By @ra-u01-def-limsup, there exists $N$ such that $a_n > 0$ and
  $a_(n+1)/a_n <= r$ for all $n >= N$. By induction on $k >= 0$, $a_(N+k) <= a_N r^k$. Since
  $0 < r < 1$, the geometric series $sum_(k=0)^infinity a_N r^k$ converges
  (@ra-u01-ex-geometric), so $sum a_n$ converges by comparison. Conversely, if
  $liminf_(n -> infinity) (a_(n+1)/a_n) > 1$, choose $r > 1$ below the lower limit; then
  eventually $a_(n+1)/a_n >= r > 1$, so $a_(N+k) >= a_N r^k >= a_N > 0$ for $k >= 0$. Hence
  $a_n$ does not tend to zero, so the partial sums cannot be Cauchy and $sum a_n$ diverges.
]

#theorem("Root test")[
  Let $(a_n)$ be a real sequence and put
  $
    L = limsup_(n -> infinity) abs(a_n)^(1/n).
  $
  If $L < 1$, then $sum abs(a_n)$ converges (and hence $sum a_n$ converges). If $L > 1$, then
  $a_n$ does not tend to zero and $sum a_n$ diverges. When $L = 1$, the test is
  inconclusive.
] <ra-u01-thm-root-test>

#proof[
  If $L < 1$, choose $r$ with $L < r < 1$. By @ra-u01-def-limsup, there exists $N$ such that
  $abs(a_n)^(1/n) <= r$, and hence $abs(a_n) <= r^n$, for all $n >= N$. Because
  $sum r^n$ converges, comparison (@ra-u01-prop-tests) shows that $sum abs(a_n)$ converges,
  and @ra-u01-thm-absolute yields convergence of $sum a_n$.

  If $L > 1$, choose $r$ with $1 < r < L$. By @ra-u01-def-limsup, $abs(a_n)^(1/n) > r > 1$,
  and hence $abs(a_n) > 1$, holds for infinitely many indices $n$. Thus $a_n$ cannot converge
  to $0$, so the partial sums are not Cauchy and $sum a_n$ diverges. When $L = 1$, both
  divergent series such as $sum 1/n$ and convergent series such as $sum 1/n^2$ occur, so the
  test is inconclusive.
]

#example("Borderline and conditional behavior")[
  + For $a_n = 1/n$ and $b_n = 1/n^2$, both have ratio limit $1$ and root limit $1$, yet
    $sum 1/n$ diverges while $sum 1/n^2$ converges. Indeed, for every $n >= 2$,
    $
      1/n^2 <= 1/(n(n - 1)) = 1/(n - 1) - 1/n.
    $
    The partial sums of $sum_(n=2)^infinity (1/(n - 1) - 1/n)$ telescope to $1 - 1/N -> 1$,
    so the telescoping majorant converges and comparison (@ra-u01-prop-tests) yields
    convergence of $sum_(n=1)^infinity 1/n^2$ (see also @ra-u01-ex-series for a direct tail
    estimate).
  + The alternating series $sum_(n=1)^infinity (-1)^(n-1)/n$ satisfies $L = 1$ and converges
    conditionally (its even and odd partial sums form adjacent nested bounds shrinking by
    $1/n$), even though $sum 1/n$ diverges.
] <ra-u01-ex-borderline-series>

Order completeness of $RR$ thus powers every convergence tool in this chapter: it supplies
suprema for bounded monotone sequences, locates cluster points via nested bisection in the
Cauchy criterion, and anchors the tail estimates behind absolute, comparison, ratio, and
root convergence.

#key-idea[
  Completeness converts internal estimates into existence of limits: bounded monotone
  sequences converge to their supremum, and real Cauchy sequences converge because boundedness
  yields a convergent subsequence that the Cauchy condition forces the full sequence to track.
]

== Exercises <ra-u01-sec-exercises>

#exercise("A sequence of nested intervals")[
  Let $I_n = [a_n,b_n]$ be nested nonempty closed intervals with
  $b_n-a_n -> 0$. Prove that their intersection contains exactly one point.
] <ra-u01-ex-nested>

#exercise("A Cauchy sequence with no rational limit")[
  Give a construction of rational approximations to $sqrt(3)$ and prove that
  they form a Cauchy sequence in $QQ$ but do not converge in $QQ$.
] <ra-u01-ex-sqrt3>

#exercise("Term-by-term tail control for a series")[
  For $0 < r < 1$, use the Cauchy criterion to prove convergence of
  $
    sum_(n=1)^infinity (r^n + 1/n^2)
  $
  directly by bounding each tail $sum_(n=N+1)^M (r^n + 1/n^2)$ term by term with the
  geometric-series tail (@ra-u01-ex-geometric) and the telescoping bound
  $1/n^2 <= 1/(n(n - 1)) = 1/(n - 1) - 1/n$ ($n >= 2$).
] <ra-u01-ex-series>

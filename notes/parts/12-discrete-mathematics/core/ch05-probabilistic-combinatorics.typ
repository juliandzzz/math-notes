#import "/notes/common/template.typ": definition, theorem, lemma, example, exercise, key-idea, prerequisites, recall, proof, proof-sketch, reference-note, lean-source
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/12-discrete-mathematics/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet
#import "@preview/cetz:0.5.3"

= Probabilistic Combinatorics <dm-p-chapter>

In Chapter 4, counting colorings showed that $R(k, k) > floor(2^((k - 1) slash 2))$ without ever exhibiting an explicit coloring: if fewer than all $2^(binom(N, 2))$ colorings contain a monochromatic $K_k$, at least one avoiding coloring must exist. Turning that counting trick into expectation on a finite probability space turns existence proofs into clean calculations with indicator variables---and requires zero independence.

Yet two natural obstructions immediately stop the first moment cold. First, knowing that an average count $E[X]$ grows to infinity does not prove $P(X > 0)$ is large, because $X$ might explode on one tiny event and vanish almost everywhere. Second, in random hypergraph coloring, the probabilities of exponentially many bad events can sum to more than $1$ even when each hyperedge meets only a handful of others. How do second moments tame fluctuations around the mean, and how does a local dependency graph rescue existence when the union bound fails?

#prerequisites[
  - *Formal Part XII Core:* Finite sets, counting rules, and binomial coefficients (@dm-c-sec-principles, @dm-c-def-perm); finite simple graphs, degrees, and independent sets (@dm-g-def-graph, @dm-g-def-bipartite); and Ramsey lower-bound counting (@dm-e-thm-ramsey-bounds).
  - *Formal Part IV & Part XI Core:* Cauchy--Schwarz for finite weighted sums from Part IV, #part-ref(<co3-thm-cauchy-schwarz>, [Chapter 5, Linear Operators])\; general probability spaces, independence, Markov's inequality, and Hoeffding's concentration inequality from Part XI, #part-ref(<ps-u1-def-space>, [Chapter 1, Probability and Random Variables]) (#part-ref(<ps-u1-def-independence>, [independence]), #part-ref(<ps-u1-thm-hoeffding>, [Hoeffding's inequality])). Finite probability spaces are developed self-containedly in #("\u{00A7}")1 for discrete arguments.
  - *Informal intuition (for motivation only):* Fair coin flips and average outcomes motivate probability constructions and never replace explicit finite-space proofs.
]

#reading-guide((
  ([Finite probability spaces and expectation], [Alon--Spencer, *The Probabilistic Method*, 4th ed., Chs. 1--2], [#("\u{00A7}")1]),
  ([First and second moments], [Alon--Spencer, Chs. 2 and 4], [#("\u{00A7}")2]),
  ([Lov#("\u{00E1}")sz Local Lemma], [Alon--Spencer, Ch. 5], [#("\u{00A7}")3]),
  ([Independent sets and hypergraph colorings], [Alon--Spencer, Chs. 1, 3 and 5], [#("\u{00A7}")4]),
))

== Finite probability spaces and expectation <dm-p-sec-probability>

#definition("Finite probability space and random variable")[
  A *finite probability space* is a finite nonempty set $Omega$ together with a function $p : Omega -> [0, 1]$ satisfying
  $ sum_(omega in Omega) p(omega) = 1 . $
  An *event* is a subset $A subset.eq Omega$, with probability $P(A) = sum_(omega in A) p(omega)$, and complement $A^c = Omega without A$. A *real-valued random variable* is a function $X : Omega -> RR$, and its *expectation* is
  $ E[X] = sum_(omega in Omega) p(omega) X(omega) . $
  The space is *uniform* when $p(omega) = 1 slash |Omega|$ for every $omega in Omega$; then $E[X] = (sum_(omega in Omega) X(omega)) slash |Omega|$. The *indicator* of $A$, written $1_A$, equals $1$ on $A$ and $0$ on $A^c$.
] <dm-p-def-space>

Because finite probability weights sum to $1$, expectation behaves like a normalized weighted sum: decomposing a complicated count into a sum of $0$--$1$ indicators lets us compute $E[X]$ term by term without tracking how those indicators correlate.

#lemma("Indicators and linearity of expectation")[
  For any event $A$, $E[1_A] = P(A)$. For real-valued random variables $X_1, dots, X_m$ and constants $a_1, dots, a_m in RR$,
  $ E[sum_(i = 1)^m a_i X_i] = sum_(i = 1)^m a_i E[X_i] . $
] <dm-p-lem-linearity>

#proof[
  By definition,
  $
    E[1_A]
    &= sum_(omega in Omega) p(omega) 1_A (omega)
    = sum_(omega in A) p(omega)
    = P(A) .
  $
  For the second identity, expand the finite sum over $Omega$ and distribute:
  $
    sum_(omega in Omega) p(omega) sum_(i = 1)^m a_i X_i (omega)
    &= sum_(i = 1)^m a_i sum_(omega in Omega) p(omega) X_i (omega)
    = sum_(i = 1)^m a_i E[X_i] .
  $
  Exchanging the two finite sums requires no independence hypothesis.
]

#example("A random subset and its expected size")[
  Let $V$ be a finite set of size $n$, and choose $S subset.eq V$ uniformly among all $2^n$ subsets. For each $v in V$, let $I_v = 1$ if $v in S$ and $0$ otherwise. Exactly $2^(n - 1)$ subsets contain $v$, so $E[I_v] = 1 slash 2$. Since $|S| = sum_(v in V) I_v$, linearity gives $E[|S|] = n slash 2$. Note that this average alone says neither that every subset has size $n slash 2$ nor that any fixed vertex lies in $S$.
] <dm-p-ex-random-subset>

Combining indicators with linearity immediately gives Boole's union bound for any finite family of events.

#theorem("Boole's union bound")[
  Let $A_1, dots, A_m$ be events in a finite probability space. Then
  $ P(union.big_(i = 1)^m A_i) <= sum_(i = 1)^m P(A_i) . $
] <dm-p-thm-union-bound>

#proof[
  For every $omega in Omega$, because any element in the union belongs to at least one $A_i$, we have
  $
    1_(union.big_(i = 1)^m A_i)(omega) <= sum_(i = 1)^m 1_(A_i)(omega) .
  $
  Taking expectations and applying @dm-p-lem-linearity gives the inequality.
]

Equality holds when $A_1, dots, A_m$ are pairwise disjoint. Conversely, if $A_i = A$ for every $i$, the union has probability $P(A)$ while the right-hand side is $m P(A)$, showing how heavy overlap makes the union bound arbitrarily loose. Chapter 6 applies Boole's union bound over vertex subsets in the connectivity threshold (@dm-rg-thm-connectivity-threshold); for exponential concentration under *independent* bounded variables, see #part-ref(<ps-u1-thm-hoeffding>, [Part XI, Chapter 1, Hoeffding's inequality]).

#key-idea[
  Choose a finite probability space whose outcomes are the combinatorial objects of interest. Define a statistic measuring the bad features, compute or bound its expectation via linearity, and use the elementary principle that a finite average cannot strictly exceed every outcome being averaged.
]

== First and second moments <dm-p-sec-moments>

Markov's inequality bounds the upper tail of any nonnegative random variable solely from $E[X]$. When $X$ takes values in $NN_0$, every nonzero value is at least $1$, turning $E[X] < 1$ directly into $P(X = 0) > 0$ (the *first-moment method*).

#theorem("Markov's inequality and the first-moment method")[
  Let $X >= 0$ be a random variable on a finite probability space. For every $t > 0$,
  $ P(X >= t) <= E[X] slash t . $
  In particular, if $X$ takes nonnegative integer values and $E[X] < 1$, then $P(X = 0) > 0$, so some outcome $omega in Omega$ has $X(omega) = 0$.
] <dm-p-thm-markov>

#proof[
  Put $A = {omega in Omega : X(omega) >= t}$. Since $X >= 0$, the pointwise inequality $X(omega) >= t 1_A (omega)$ holds for every $omega in Omega$. Taking expectations and using $E[1_A] = P(A)$ yields $E[X] >= t P(A)$, giving Markov's inequality. If $X$ is integer-valued and nonnegative, then $X != 0$ coincides with $X >= 1$, so $P(X != 0) = P(X >= 1) <= E[X] < 1$, leaving $P(X = 0) = 1 - P(X != 0) > 0$.
]

On a nonempty uniform finite space, $E[X] < 1$ is equivalent to the integer-sum inequality $sum_(omega in Omega) X(omega) < |Omega|$. The Lean declaration below verifies that finite sum implication for any finite type `Omega` and `X : alpha -> Nat`; it does not formalize general probability spaces, Markov's real inequality, or the Local Lemma.

#lean-source("/lean/DiscreteMathematics/ProbabilisticCombinatorics.lean", "dm-first-moment-zero")
#block(width: 100%)[
  #scale(90%, reflow: true, origin: left+top)[
    #lean-snippet("/lean/DiscreteMathematics/ProbabilisticCombinatorics.lean", "dm-first-moment-zero")
  ]
]

The source statement is literally
$ sum_(omega in Omega) X(omega) < |Omega| => exists omega in Omega, space X(omega) = 0 . $
Notice that on the empty set the strict inequality $0 < 0$ is vacuously false, so the sum implication holds without a nonempty hypothesis, whereas normalizing by $|Omega|$ to interpret it as $E[X] < 1$ requires $Omega != emptyset$.

#example("A first-moment existence argument")[
  Let $G = (V, E)$ be a finite graph and pick $S subset.eq V$ by including each vertex independently with probability $1 slash 2$. Let $X$ count edges with both endpoints in $S$. Each edge contributes $1$ with probability $1 slash 4$, so $E[X] = |E| slash 4$. If $|E| < 4$, then $E[X] < 1$, guaranteeing a choice of $S$ spanning no edges of $G$. Notice why $|E| < 4$ is weak: $X = 0$ permits $S = emptyset$! Finding a *large* independent set instead balances $|S|$ against $X$ or optimizes the probability space as in @dm-p-thm-independent.
] <dm-p-ex-first-moment>

Can we reverse Markov's inequality to prove $P(X > 0)$ is *large* whenever $E[X]$ is large? Not from $E[X]$ alone: a random variable can take an enormous value with tiny probability and equal $0$ almost everywhere. Controlling downward fluctuations requires the *second moment* $E[X^2]$ and *variance*.

#definition("Variance and second moment")[
  For a real-valued random variable $X$ on a finite probability space, $E[X^2]$ is its *second moment*, and its *variance* is
  $ "Var"(X) = E[(X - E[X])^2] . $
  Its nonnegative square root $sqrt("Var"(X))$ is the *standard deviation* of $X$.
] <dm-p-def-variance>

#lemma("Variance identity")[
  For every real-valued random variable $X$ on a finite probability space,
  $ "Var"(X) = E[X^2] - (E[X])^2 . $
]

#proof[
  Expanding the square with $mu = E[X]$ constant and applying @dm-p-lem-linearity gives
  $
    E[(X - mu)^2]
    &= E[X^2 - 2 mu X + mu^2]
    = E[X^2] - 2 mu E[X] + mu^2 E[1] \
    &= E[X^2] - 2 mu^2 + mu^2
    = E[X^2] - (E[X])^2 .
  $
]

#recall("Cauchy\u{2013}Schwarz for finite weighted sums")[
  Applying #part-ref(<co3-thm-cauchy-schwarz>, [Part IV, Chapter 5, Cauchy--Schwarz]) to the weighted vectors $(sqrt(p(omega)) f(omega))$ and $(sqrt(p(omega)) g(omega))$ in $RR^Omega$ yields $(E[f g])^2 <= E[f^2] E[g^2]$ on any finite probability space.
]

#theorem("Second-moment inequality")[
  Let $X >= 0$ and suppose $E[X^2] > 0$. Then
  $ P(X > 0) >= frac((E[X])^2, E[X^2]) . $
] <dm-p-thm-second-moment>

#proof[
  Because $X = X dot 1_(X > 0)$ everywhere on $Omega$, Cauchy--Schwarz gives
  $
    E[X]
    &= E[X dot 1_(X > 0)]
    <= sqrt(E[X^2] E[1_(X > 0)^2])
    = sqrt(E[X^2] P(X > 0)) .
  $
  Squaring both sides and dividing by $E[X^2] > 0$ yields $P(X > 0) >= (E[X])^2 slash E[X^2]$. (When $E[X^2] = 0$, $X = 0$ on every positive-probability outcome.)
]

#example("Diverging mean without high positivity probability")[
  Let $X_n$ take the value $n^2$ with probability $1 slash n$ and $0$ with probability $1 - 1 slash n$. Then $E[X_n] = n -> infinity$, yet $P(X_n > 0) = 1 slash n -> 0$! Here $E[X_n^2] = n^4 dot (1 slash n) = n^3$, so @dm-p-thm-second-moment gives $(E[X_n])^2 slash E[X_n^2] = n^2 slash n^3 = 1 slash n$, which is exact. By contrast, when $S_n = sum_(i=1)^n I_i$ counts heads in $n$ independent fair coin flips, $E[S_n] = n slash 2$ and $"Var"(S_n) = n slash 4 = o((E[S_n])^2)$, so $E[S_n^2] = (E[S_n])^2 + "Var"(S_n) tilde.op (E[S_n])^2$ forces
  $
    P(S_n > 0) >= frac(n^2 slash 4, n^2 slash 4 + n slash 4) = frac(n, n + 1) -> 1 .
  $
] <dm-p-ex-second-moment-gap>

For a sequence of nonnegative variables with positive means, dividing the variance identity by $(E[X])^2$ shows why $"Var"(X) = o((E[X])^2)$ forces $P(X > 0) -> 1$. Chebyshev's inequality quantifies the same variance control as a two-sided deviation bound around $E[X]$.

#theorem("Chebyshev's inequality")[
  For every real-valued random variable $X$ and every $t > 0$,
  $ P(|X - E[X]| >= t) <= frac("Var"(X), t^2) . $
] <dm-p-thm-chebyshev>

#proof[
  Apply @dm-p-thm-markov to the nonnegative variable $Y = (X - E[X])^2$ and threshold $t^2 > 0$: $E[Y] = "Var"(X)$, and the event $Y >= t^2$ coincides with $|X - E[X]| >= t$.
]

#exercise("Indicators and a binomial count")[
  On $Omega = {0, 1}^n$ with the uniform distribution, let $X(omega)$ count the coordinates equal to $1$. Use indicator variables and linearity to compute $E[X]$. Then compute $E[X^2]$ by separating the diagonal terms from pairs of distinct coordinates, and find $"Var"(X)$.
] <dm-p-exer-binomial>

#exercise("A first-moment threshold")[
  Let $X$ be a nonnegative integer-valued random variable. (a) Prove $P(X >= 1) <= E[X]$. (b) Give a finite probability space with $E[X] = 1$ and no outcome with $X = 0$, showing why the strict inequality in the existence consequence cannot simply be replaced by $E[X] <= 1$.
] <dm-p-exer-threshold>

#exercise("Second moment and concentration")[
  Let $X$ take the values $0$ and $m$ with probabilities $1 - q$ and $q$, where $0 < q < 1$ and $m > 0$. Compute $E[X]$, $E[X^2]$, and $"Var"(X)$. Compare the second-moment lower bound for $P(X > 0)$ with the exact probability, and apply Chebyshev's inequality at a threshold of your choice.
] <dm-p-exer-moments>

== The Lov#("\u{00E1}")sz Local Lemma <dm-p-sec-lll>

The first-moment method and Boole's union bound collapse as soon as $sum_(i in I) P(A_i) >= 1$, which occurs routinely when there are thousands of rare bad events $A_i$. If all $A_i$ were mutually independent with $P(A_i) < 1$, then
$
  P(inter.big_(i in I) A_i^c) = product_(i in I) (1 - P(A_i)) > 0
$
regardless of how large $|I|$ is! The Lov#("\u{00E1}")sz Local Lemma bridges these extremes when each $A_i$ depends on only a small neighborhood of other events.

#recall("Joint independence of finite event families")[
  In a finite probability space (#part-ref(<ps-u1-def-independence>, [Part XI, Chapter 1])), an event $A$ is *jointly independent* of a finite family $(B_j)_(j in J)$ if for every Boolean combination $C$ generated by $(B_j)_(j in J)$ (equivalently, every atomic event $inter.big_(j in J) B_j^(epsilon_j)$ where $B_j^1 = B_j$ and $B_j^0 = B_j^c$), $P(A inter C) = P(A) P(C)$.
]

#definition("Dependency graph for events")[
  Let $(A_i)_(i in I)$ be a finite family of events in a finite probability space. A *dependency graph* is a simple graph on vertex set $I$ such that every event $A_i$ is jointly independent of the entire algebra of events generated by its non-neighbors $J_i = I without ({i} union Gamma(i))$, where $Gamma(i)$ is the set of neighbors of $i$ in the graph. Writing $A_j^1 = A_j$ and $A_j^0 = A_j^c$, this requires
  $
    forall i in I, space forall (epsilon_j)_(j in J_i) in {0, 1}^(J_i), \
    P(A_i inter inter.big_(j in J_i) A_j^(epsilon_j)) = P(A_i) P(inter.big_(j in J_i) A_j^(epsilon_j)).
  $
  Note that joint independence from the full non-neighbor family is strictly stronger than pairwise independence from each non-neighbor separately; in practice, one verifies it by showing that $A_i$ and the entire collection $(A_j)_(j in J_i)$ depend on disjoint sets of independent random choices (as in @dm-p-ex-lll-vs-union and @dm-p-thm-hypergraph-color).
] <dm-p-def-dependency>

#example("Pairwise independence fails to define a dependency graph")[
  Flip two independent fair coins $Z_1, Z_2 in {0, 1}$ ($|Omega| = 4$) and set $A_1 = {Z_1 = 1}$, $A_2 = {Z_2 = 1}$, and $A_3 = {Z_1 = Z_2}$. Each event has probability $1 slash 2$, and every pair is independent ($P(A_1 inter A_3) = P(Z_1 = Z_2 = 1) = 1 slash 4 = P(A_1) P(A_3)$, and similarly for $(A_2, A_3)$). Yet the edgeless graph on ${1, 2, 3}$ is *not* a valid dependency graph: $A_3$ is not independent of $A_1 inter A_2$, since
  $
    P(A_3 inter A_1 inter A_2) = frac(1, 4) != frac(1, 2) dot frac(1, 4) = frac(1, 8) ,
  $
  violating independence! In fact $P(A_1^c inter A_2^c inter A_3^c) = 0$ even though pairwise products are positive.
] <dm-p-ex-pairwise-vs-joint>

#theorem("Asymmetric Lov\u{00E1}sz Local Lemma")[
  Let $(A_i)_(i in I)$ be a finite family of events with a dependency graph as in @dm-p-def-dependency. Suppose there exist real numbers $x_i in [0, 1)$ for all $i in I$ such that
  $ P(A_i) <= x_i product_(j in Gamma(i)) (1 - x_j) quad "for every" i in I . $
  Then
  $ P(inter.big_(i in I) A_i^c) >= product_(i in I) (1 - x_i) > 0 . $
] <dm-p-thm-lll-asym>

#reference-note[
  The asymmetric Lov#("\u{00E1}")sz Local Lemma is quoted here without proof; its proof inducts on $|S|$ to bound conditional probabilities $P(A_i | inter.big_(j in S) A_j^c) <= x_i$ for every $S subset.eq I without {i}$. See Alon--Spencer, *The Probabilistic Method*, 4th ed. (2016), Ch. 5.
]

Specializing all weights $x_i$ to a single value $1 slash (d + 1)$ turns the asymmetric condition into a simple local degree bound.

#theorem("Symmetric Lov\u{00E1}sz Local Lemma")[
  Let $(A_i)_(i in I)$ be a finite family of events with a dependency graph of maximum degree at most $d$ (a nonnegative integer), and suppose $P(A_i) <= p$ for every $i in I$. If
  $ p <= frac(1, e (d + 1)) , $
  then $P(inter.big_(i in I) A_i^c) > 0$.
] <dm-p-thm-lll-sym>

#proof[
  Apply @dm-p-thm-lll-asym. When $d = 0$, take $x_i = 1 slash 2$: the empty product is $1$ and $p <= 1 slash e < 1 slash 2 = x_i$. When $d >= 1$, set $x_i = 1 slash (d + 1)$ for every $i in I$. Because $|Gamma(i)| <= d$ and $(1 + 1 slash d)^d < e$, we obtain
  $
    x_i product_(j in Gamma(i)) (1 - x_j)
    &>= frac(1, d + 1) (frac(d, d + 1))^d
    = frac(1, (d + 1) (1 + 1 slash d)^d)
    > frac(1, e (d + 1)) >= p .
  $
  Thus the asymmetric hypothesis holds and $P(inter.big_(i in I) A_i^c) > 0$.
]

#example("Beating the union bound on a 1000-digit cycle")[
  Choose $1000$ independent uniformly random decimal digits $X_1, dots, X_1000 in {0, 1, dots, 9}$ arranged around a cycle of length $1000$ (indices modulo $1000$, so $X_1001 = X_1$; $|Omega| = 10^1000$). For each $i in {1, dots, 1000}$, let $A_i = {X_i = 0 and X_(i + 1) = 0}$ be the bad event that digits $i$ and $i + 1$ are both zero, so $P(A_i) = 1 slash 100$.

  Join $i$ and $j$ on the index set ${1, dots, 1000}$ whenever $j equiv i plus.minus 1 mod 1000$, forming the $1000$-cycle dependency graph of maximum degree $d = 2$ (@dm-p-fig-cyclic-dependency). To verify @dm-p-def-dependency, fix $i$: its non-neighbors $J_i = {1, dots, 1000} without {i - 1, i, i + 1}$ index consecutive pairs disjoint from ${i, i + 1}$. Hence $A_i$ depends solely on $(X_i, X_(i + 1))$, whereas every atomic event $inter.big_(j in J_i) A_j^(epsilon_j)$ generated by all non-neighbors depends solely on the disjoint coordinate set ${X_k : k in.not {i, i + 1}}$, yielding joint independence by coordinate independence.

  Boole's union bound sums to $1000 dot (1 slash 100) = 10 >= 1$ and yields nothing. Yet $e (d + 1) = 3 e approx 8.15 < 100$, so $p = 1 slash 100 <= 1 slash (3 e)$ satisfies @dm-p-thm-lll-sym and proves $P(inter.big_(i = 1)^1000 A_i^c) > 0$: a cyclic $1000$-digit word with no adjacent zeros exists.
] <dm-p-ex-lll-vs-union>

#figure(
  cetz.canvas(length: 0.92cm, padding: 0.15, {
    import cetz.draw: *
    let ink = rgb("#243B53")
    let muted = rgb("#64748B")
    let warm = rgb("#C2410C")
    let accent = rgb("#1D4ED8")
    let ok = rgb("#15803D")

    // Top row: cyclic decimal coordinates
    let xs = (-4.0, -2.4, -0.8, 0.8, 2.4, 4.0)
    let dlabels = ($X_(i-2)$, $X_(i-1)$, $X_i$, $X_(i+1)$, $X_(i+2)$, $X_(i+3)$)
    content((-5.05, 1.8), text(size: 8.5pt, fill: muted)[$dots$])
    content((5.05, 1.8), text(size: 8.5pt, fill: muted)[$dots$])
    for k in range(6) {
      let x = xs.at(k)
      let is-target = (k == 2 or k == 3)
      let fcol = if is-target { rgb("#FFF7ED") } else { rgb("#F8FAFC") }
      let scol = if is-target { warm } else { muted }
      rect((x - 0.58, 1.48), (x + 0.58, 2.12), radius: 0.1, fill: fcol, stroke: scol + 0.9pt)
      content((x, 1.8), text(size: 8pt, fill: if is-target { warm } else { ink }, dlabels.at(k)))
    }

    // Dependency graph nodes below
    let nxs = (-3.2, -1.6, 0.0, 1.6, 3.2)
    let elabels = ($A_(i-2)$, $A_(i-1)$, $A_i$, $A_(i+1)$, $A_(i+2)$)
    line((-4.4, 0.0), (-3.2, 0.0), stroke: (paint: muted, thickness: 0.8pt, dash: "dashed"))
    line((3.2, 0.0), (4.4, 0.0), stroke: (paint: muted, thickness: 0.8pt, dash: "dashed"))
    content((-4.75, 0.0), text(size: 8.5pt, fill: muted)[$dots$])
    content((4.75, 0.0), text(size: 8.5pt, fill: muted)[$dots$])
    for k in range(4) {
      let x1 = nxs.at(k)
      let x2 = nxs.at(k + 1)
      let adj = (k == 1 or k == 2)
      line((x1, 0.0), (x2, 0.0), stroke: (if adj { warm } else { muted }) + (if adj { 1.3pt } else { 0.9pt }))
    }
    for k in range(5) {
      let x = nxs.at(k)
      let col = if k == 2 { warm } else if (k == 1 or k == 3) { accent } else { ok }
      let fcol = if k == 2 { rgb("#FFF7ED") } else if (k == 1 or k == 3) { rgb("#EFF6FF") } else { rgb("#F0FDF4") }
      // Link each event node lightly to its two digits
      line((x, 0.34), (xs.at(k), 1.48), stroke: (paint: col, thickness: 0.65pt, dash: "dotted"))
      line((x, 0.34), (xs.at(k + 1), 1.48), stroke: (paint: col, thickness: 0.65pt, dash: "dotted"))
      circle((x, 0.0), radius: 0.36, fill: fcol, stroke: col + 1.1pt)
      content((x, 0.0), text(size: 8pt, fill: col, elabels.at(k)))
    }
    content((-3.2, -0.66), text(size: 7.5pt, fill: ok)[$in J_i$])
    content((3.2, -0.66), text(size: 7.5pt, fill: ok)[$in J_i$])
    content((-1.6, -0.66), text(size: 7.5pt, fill: accent)[$in Gamma(i)$])
    content((1.6, -0.66), text(size: 7.5pt, fill: accent)[$in Gamma(i)$])
    content((0.0, -1.14), text(size: 8pt, fill: warm)[$A_i$ reads only $(X_i, X_(i+1))$])
  }),
  caption: [Local neighborhood of $A_i$ in the $1000$-cycle dependency graph. Dotted lines indicate which digit coordinates each event depends on: $A_i$ touches only $(X_i, X_(i + 1))$, while all non-neighbors $J_i$ (green) depend only on disjoint coordinates.],
  kind: "diagram",
  supplement: [Diagram],
  placement: none,
) <dm-p-fig-cyclic-dependency>

== Two combinatorial applications <dm-p-sec-applications>

We close with two signature existence theorems: a first-moment random-ordering proof of a large independent set, and a Local Lemma coloring criterion for hypergraphs.

#theorem("An independent-set bound from a random ordering")[
  Let $G = (V, E)$ be a nonempty finite simple graph with $n = |V|$ and maximum degree $Delta$. Then $G$ contains an independent set of size at least $n slash (Delta + 1)$.
] <dm-p-thm-independent>

*Proof strategy.* Choose a uniformly random permutation of $V$, select every vertex that precedes all of its neighbors, verify deterministically that selected vertices are nonadjacent, and sum their selection probabilities $1 slash (d(v) + 1)$ by linearity.

#proof[
  Endow the set of all $n!$ linear orderings of $V$ with the uniform probability distribution. For a chosen ordering, let $S$ be the set of vertices $v in V$ that appear strictly before every neighbor $u in N(v)$.

  First, $S$ is always an independent set: if $u v in E$ and $u, v in S$, then $u$ would precede $v$ and $v$ would precede $u$, impossible. Second, for each fixed vertex $v$, restricting a uniformly random ordering of $V$ to the $(d(v) + 1)$-element set ${v} union N(v)$ gives each of those $d(v) + 1$ vertices equal probability of coming first, so $P(v in S) = 1 slash (d(v) + 1)$. By linearity of expectation (@dm-p-lem-linearity),
  $
    E[|S|]
    &= sum_(v in V) P(v in S)
    = sum_(v in V) frac(1, d(v) + 1)
    >= sum_(v in V) frac(1, Delta + 1)
    = frac(n, Delta + 1) .
  $
  Because $E[|S|]$ averages $|S|$ over finitely many orderings, some ordering realizes $|S| >= E[|S|] >= n slash (Delta + 1)$.
]

#example("The bound on a regular graph")[
  If $G$ is a finite $r$-regular graph on $n$ vertices, @dm-p-thm-independent yields an independent set of size at least $n slash (r + 1)$. For $G = K_(r + 1)$ (or a disjoint union of copies of $K_(r + 1)$), equality holds because every independent set meets each clique in at most $1$ vertex, proving sharpness.
] <dm-p-ex-independent>

For our second application, we generalize simple graphs (whose edges are $2$-element sets) to hypergraphs and apply @dm-p-thm-lll-sym.

#definition("Hypergraph and proper two-coloring")[
  A *finite hypergraph* $H = (V, E)$ consists of a finite vertex set $V$ and a finite family $E$ of nonempty subsets of $V$ called *hyperedges*. A *proper red--blue coloring* (or *two-coloring without monochromatic hyperedges*) is a map $c : V -> {"red", "blue"}$ assigning at least two distinct colors inside every hyperedge:
  $
    E &subset.eq {e subset.eq V : e != emptyset}, \
    c "is proper" &<=> forall e in E, exists u, v in e, space c(u) != c(v).
  $
] <dm-p-def-hypergraph>

#theorem("A hypergraph two-coloring criterion")[
  Let $H = (V, E)$ be a finite hypergraph in which every hyperedge has size at least $k >= 1$ and intersects at most $D$ other hyperedges (where $D >= 0$ is an integer). If
  $ 2^(1 - k) <= frac(1, e (D + 1)) , $
  then $H$ admits a proper red--blue coloring with no monochromatic hyperedge.
] <dm-p-thm-hypergraph-color>

*Proof strategy.* Color each vertex independently red or blue with probability $1 slash 2$, verify that disjointness of hyperedges yields joint independence for the monochromaticity bad events $A_e$, and invoke the symmetric Local Lemma.

#proof[
  Assign each vertex $v in V$ color red or blue independently with probability $1 slash 2$ (uniform over the $2^(|V|)$ colorings). For each hyperedge $e in E$, let $A_e$ be the event that all vertices in $e$ receive the same color; then $P(A_e) = 2 dot 2^(-|e|) = 2^(1 - |e|) <= 2^(1 - k)$.

  Form a graph on index set $E$ joining distinct hyperedges $e, e'$ whenever $e inter e' != emptyset$. This graph has maximum degree at most $D$. Moreover, it is a valid dependency graph (@dm-p-def-dependency): for any fixed $e in E$, every non-neighbor $e'$ satisfies $e' subset.eq V without e$, so $A_e$ depends solely on the independent color choices in $e$, whereas the entire joint family ${A_(e') : e' inter e = emptyset}$ depends solely on the disjoint set of independent color choices in $V without e$. Since $2^(1 - k) <= 1 slash (e (D + 1))$, @dm-p-thm-lll-sym gives $P(inter.big_(e in E) A_e^c) > 0$, so at least one coloring avoids every monochromatic hyperedge.
]

Returning to our opening questions, linearity of expectation turns indicator counts into existence theorems without independence, second moments and Chebyshev's inequality bridge averages back to concentration, and dependency graphs isolate local overlap so the Lov#("\u{00E1}")sz Local Lemma overcomes exponential union-bound blowups. Unlike deterministic min--max characterizations such as Hall's theorem (@dm-g-thm-hall), probabilistic arguments supply clean sufficient criteria; @dm-rg-chapter applies both first- and second-moment bounds to determine phase transitions in random graphs $G(n, p)$.

#key-idea[
  A probabilistic existence proof relies on an explicit finite probability space and a target statistic or bad-event family. When the sum of bad-event probabilities is below $1$, the first-moment method succeeds with no independence assumption; when a large mean must force positivity or concentration, control $"Var"(X) slash (E[X])^2$; and when global sums exceed $1$ under bounded local overlap, verify a joint-independence dependency graph and apply the Lov#("\u{00E1}")sz Local Lemma.
]

#reference-note[
  Noga Alon and Joel H. Spencer, *The Probabilistic Method*, 4th ed. (Wiley, 2016), Chs. 1--5, is the primary reference for linearity of expectation, second-moment bounds, and the Local Lemma. Linearity, Boole's union bound, Markov, Chebyshev, the second-moment inequality, the independent-set ordering theorem, and the hypergraph two-coloring deduction are proved in full; the asymmetric Lov#("\u{00E1}")sz Local Lemma (@dm-p-thm-lll-asym) is explicitly cited.
]

== Exercises <dm-p-sec-exercises>

#exercise("Use a random ordering")[
  For a finite graph $G$, choose a uniformly random ordering of its vertices and select each vertex that is first among itself and its neighbors. (a) Prove directly that the selected vertices form an independent set. (b) Compute the expected size when $G$ is a path on $n >= 2$ vertices, distinguishing its two endpoints from its internal vertices. (c) Compare the resulting lower bound with $n slash (Delta + 1)$.
] <dm-p-exer-ordering>

#exercise("Checking a dependency graph")[
  Let $(Z_v)_(v in V)$ be independent fair bits on a finite set $V$. For each $i$ in a finite index set, let $S_i subset.eq V$ and let $A_i$ be an event determined only by the bits $(Z_v)_(v in S_i)$. Prove that the graph joining $i$ and $j$ when $S_i inter S_j != emptyset$ is a dependency graph in the joint-independence sense of @dm-p-def-dependency. Explain why the definition asks for independence from the joint sigma-algebra, rather than merely listing pairwise statements.
] <dm-p-exer-dependency>

#exercise("A numerical Local Lemma check")[
  Suppose a finite family of events has a dependency graph of maximum degree at most $5$, and each event has probability at most $1 slash (20 e)$. Verify that the symmetric Local Lemma applies. Does the criterion still apply if the bound is replaced by $1 slash (5 e)$? Distinguish failure of this sufficient criterion from failure of the desired avoidance event.
] <dm-p-exer-lll>

#exercise("Hypergraph coloring")[
  Let $H$ be a finite hypergraph in which every hyperedge has at least $4$ vertices and intersects at most one other hyperedge. Use the criterion of @dm-p-thm-hypergraph-color to prove that $H$ is two-colorable without a monochromatic hyperedge. Identify the probability space and the dependency graph in this application.
] <dm-p-exer-hypergraph>

#exercise("First moment for a family of bad events")[
  Let a finite family of events be given, and suppose the sum of their probabilities is less than one. Prove that some outcome avoids every event. Explain why no independence hypothesis is required, and compare this condition with the Local Lemma when the family is large.
] <dm-p-exer-bad-events>

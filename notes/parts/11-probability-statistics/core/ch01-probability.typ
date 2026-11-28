#import "/notes/common/template.typ": (
  corollary,
  definition,
  example,
  exercise,
  key-idea,
  lean-source,
  lemma,
  pdf-math-align,
  pdf-math-break,
  prerequisites,
  proof,
  proof-sketch,
  proposition,
  recall,
  reference-note,
  remark,
  theorem,
)
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/common/references.typ": part-ref
#import "/notes/common/tables.typ": data-table, guide-table

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.05fr, 2.05fr, 1.2fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Probability and Random Variables <ps-u1-unit>

In finite experiments such as coin tosses or dice, assigning a nonnegative weight to each outcome immediately fixes the probability of every subset by addition. Yet even the simplest continuous experiment---selecting a point uniformly at random from $[0, 1]$---breaks that recipe: every individual point must carry probability zero, so summing point masses gives zero rather than one on any subinterval. Worse, when an experiment is repeated indefinitely, "getting close to a limit on typical trials" and "converging along almost every infinite sequence of outcomes" are genuinely distinct behaviors: a shrinking pulse sliding repeatedly across $[0, 1]$ can vanish in average size while still visiting every point infinitely often.

Resolving these difficulties requires modeling chance on normalized measure spaces, encoding numerical quantities as measurable maps whose pushed-forward distributions integrate cleanly under Lebesgue theory, and separating four distinct modes of convergence. Once those foundations are in place, expectation becomes an integral, conditioning becomes both a Radon--Nikodym density and a Hilbert-space orthogonal projection, and quantitative tail bounds connect finite-sample error rates to the laws of large numbers and the central limit theorem.

#prerequisites[
  - *Formal Part VI Core:* Sigma-algebras, Borel sets, measures, continuity of measure, and simple-function approximation (#part-ref(<ra-u05>, [Part VI Core Chapter 5]), including #part-ref(<ra-u05-def-sigma>, [sigma-algebras]), #part-ref(<ra-u05-def-measure>, [measures]), and #part-ref(<ra-u05-thm-continuity-measure>, [continuity of measure])); pushforward and product measures (#part-ref(<ra-extB-def-pushforward>, [pushforward measures]) and #part-ref(<ra-extB-thm-product>, [product measures])); Lebesgue integration, MCT, Fatou, DCT, and Tonelli/Fubini (#part-ref(<ra-u06>, [Part VI Core Chapter 7])); Hilbert-space orthogonal projection (#part-ref(<co4-u4-thm-projection>, [Part VI Core Chapter 8])); $L^p$ spaces and Radon--Nikodym (#part-ref(<ra-u07-def-lp>, [$L^p$ spaces]) and #part-ref(<ra-u07-thm-rn>, [Radon--Nikodym])); and calculus tools (#part-ref(<ra-u03-thm-taylor>, [Taylor's theorem]), #part-ref(<ra-u04-thm-substitution>, [substitution]), and #part-ref(<ra-u03-sec-multivariable>, [multivariable differentiation])).
  - *Informal intuition (for motivation only):* Elementary coin-flip frequencies, histograms, and single-variable Riemann integrals motivate the definitions and examples and are never used as logical justification inside Core proofs.
]

#reading-guide((
  (
    [Probability spaces, measurable maps, and integration],
    [MIT OCW 18.175 (*Theory of Probability*, Spring 2014), Lecture 4; Billingsley, *Probability and Measure*, 3rd ed. (1995)],
    [@ps-u1-sec-spaces, @ps-u1-sec-distributions],
  ),
  (
    [Conditioning, independence, and projection],
    [MIT OCW 18.600 (*Probability and Random Variables*, Fall 2019); Williams, *Probability with Martingales* (1991)],
    [@ps-u1-sec-conditioning],
  ),
  (
    [Convergence modes, Borel--Cantelli, LLN, and CLT],
    [MIT OCW 18.600; Billingsley, *Probability and Measure*, 3rd ed. (1995)],
    [@ps-u1-sec-convergence, @ps-u1-sec-limit],
  ),
  (
    [Finite-sample exponential concentration],
    [Hoeffding, "Probability inequalities for sums of bounded random variables" (1963)],
    [@ps-u1-thm-hoeffding],
  ),
))

== Probability Spaces and Random Variables <ps-u1-sec-spaces>

To assign probabilities consistently under complements and countable unions---without encountering non-measurable sets on uncountable spaces like $[0, 1]$---we restrict probability assignment to a sigma-algebra of events rather than the entire power set.

#recall("Sigma-algebras and continuity of measure")[
  By #part-ref(<ra-u05-def-sigma>, [Part VI Core Chapter 5]), a sigma-algebra $cal(A)$ on $Omega$ contains $Omega$ and is closed under complements and countable unions. By #part-ref(<ra-u05-thm-continuity-measure>, [continuity of measure]), any finite measure $P$ satisfies $P(A_n) arrow.t P(A)$ whenever $A_n arrow.t A$ and $P(A_n) arrow.b P(A)$ whenever $A_n arrow.b A$; on a probability space $P(Omega) = 1 < infinity$, so continuity from above requires no extra finiteness hypothesis.
]

#definition("Measurable space and probability space")[
  A _sigma-algebra_ $cal(A) subset.eq 2^Omega$ on a set $Omega$ contains $Omega$, is closed under complements, and is closed under countable unions:
  $
    &Omega in cal(A), \
    &forall A in cal(A), quad A^c in cal(A), \
    &(forall n >= 1, A_n in cal(A)) ==> union.big_(n=1)^infinity A_n in cal(A).
  $
  The pair $(Omega, cal(A))$ is a _measurable space_. A _probability measure_ $P : cal(A) -> [0, 1]$ on it satisfies $P(Omega) = 1$, $P(A) >= 0$ for every $A in cal(A)$, and countable additivity: for every sequence $(A_n)_(n >= 1)$ in $cal(A)$,
  $
    (forall i != j, A_i inter A_j = emptyset) ==> P(union.big_(n=1)^infinity A_n) = sum_(n=1)^infinity P(A_n).
  $
  The triple $(Omega, cal(A), P)$ is a _probability space_.
] <ps-u1-def-space>

Every probability space immediately inherits basic set-algebra rules from finite and countable additivity: $P(emptyset) = 0$, monotonicity ($A subset.eq B => P(A) <= P(B)$), complementation ($P(A^c) = 1 - P(A)$), and Boole's union bound:
$ P(union.big_(n=1)^infinity A_n) <= sum_(n=1)^infinity P(A_n) $
for any sequence of events $A_n in cal(A)$, proved by disjointifying $B_1 = A_1$, $B_n = A_n \ union.big_(k=1)^(n-1) A_k$. The Borel sigma-algebra $cal(B)(S)$ of a topological space $S$ (#part-ref(<ra-u05-def-borel>, [Part VI Borel sigma-algebra])) is the smallest sigma-algebra containing the open sets (on $RR^d$, equivalently generated by open rectangles or half-infinite rays), so continuous maps are Borel-measurable and checking measurability reduces to checking generating sets. Almost-sure statements ignore events of probability zero; completing a probability space adjoins all subsets of null sets so that every subset of a null event is measurable, a hypothesis not required below unless explicitly stated.

#definition("Random variable and almost-sure equality")[
  For a measurable target space $(S, cal(S))$, a _random variable_ (more generally, an $S$-valued random element) is a measurable map $X : Omega -> S$ satisfying
  $ forall B in cal(S), quad X^(-1)(B) in cal(A). $
  Real-valued variables use $(RR, cal(B)(RR))$. We write $X = Y$ almost surely when they agree outside a measurable $P$-null set. If the target has a measurable diagonal (in particular, if it is standard Borel), this is equivalent to $P(X != Y) = 0$. For real-valued variables this is equality in the usual spaces $L^p$ of equivalence classes.
] <ps-u1-def-rv>

On a finite or countable sample space $Omega$, taking $cal(A) = 2^Omega$ and any nonnegative weights $(p_omega)$ with total mass
$ sum_(omega in Omega) p_omega = 1 $
defines a probability measure via
$ P(A) = sum_(omega in A) p_omega. $
Point masses cannot produce continuous distributions such as Lebesgue measure on $([0, 1], cal(B)([0, 1]))$, where every singleton has mass zero while every nontrivial interval carries positive probability equal to its length. Whether $Omega$ is finite or continuous, requiring $X^(-1)(B) in cal(A)$ guarantees that every event ${X in B}$ is eligible to receive a well-defined probability.

#example("Two tosses and a pushed-forward count")[
  Let $Omega = {omega_1, omega_2, omega_3, omega_4}$ with $cal(A) = 2^Omega$ and mass $1/4$ at each outcome, representing two fair coin tosses $(H, H), (H, T), (T, H), (T, T)$, and let $X$ count heads: $X(omega_1) = 2$, $X(omega_2) = X(omega_3) = 1$, and $X(omega_4) = 0$. Because two outcomes map to the same count, summing over preimages yields $P(X = 0) = 1/4$, $P(X = 1) = 1/2$, and $P(X = 2) = 1/4$; this pushforward depends only on preimage probabilities, not on the sample space being finite.
] <ps-u1-ex-tosses>

#example("Measurability depends on the sigma-algebra")[
  Let $Omega = {1, 2, 3}$ carry the coarse sigma-algebra $cal(A) = {emptyset, {1}, {2, 3}, Omega}$, which records only whether the outcome equals $1$. The indicator $Y = 1_({1})$ is measurable because $Y^(-1)(B)$ is always one of the four sets in $cal(A)$. By contrast, the identity map $X(omega) = omega$ is *not* a random variable on $(Omega, cal(A))$ because $X^(-1)({2}) = {2} in.not cal(A)$: the sigma-algebra does not contain enough information to distinguish outcome $2$ from outcome $3$.
] <ps-u1-ex-nonmeasurable>

== Distributions, Integration, and Standard Laws <ps-u1-sec-distributions>

Once a random variable $X : Omega -> S$ is fixed, most questions depend only on the probabilities $P(X in B)$ rather than the underlying space $Omega$. Pushing $P$ forward along $X$ packages all distributional information into a single measure on $S$.

#definition("Pushforward distribution and joint law")[
  If $X : Omega -> S$ is measurable, its _pushforward law_ (distribution) is the probability measure $P_X = P compose X^(-1)$ on $S$, so $P_(X)(B) = P(X in B)$. For $X : Omega -> S$ and $Y : Omega -> T$, their _joint law_ is $P_(X, Y)$ on $S times T$; its marginals are the pushforwards $P_X$ and $P_Y$ under the coordinate projections. The variables are independent exactly when $P_(X, Y) = P_X times.o P_Y$. Equivalently,
  $ forall A in cal(S), forall B in cal(T), quad P(X in A, Y in B) = P_(X)(A) P_(Y)(B). $
] <ps-u1-def-law>

Because preimages commute with complements and countable unions, $P_X$ automatically satisfies countable additivity and $P_(X)(S) = 1$ (see #part-ref(<ra-extB-def-pushforward>, [pushforward measures in Part VI])). Notice also that $P_X$ and $P_Y$ alone do not determine $P_(X, Y)$ unless independence holds.

#example("Identical marginals with distinct joint laws")[
  Let $X$ take values $0, 1$ with probability $1/2$ each. On one hand, let $Y_1 = X$, so both marginals are Bernoulli$(1/2)$ while $P(X = 1, Y_1 = 0) = 0$. On the other hand, let $Y_2$ be an independent Bernoulli$(1/2)$ toss, so $P(X = 1, Y_2 = 0) = 1/4$. Both pairs $(X, Y_1)$ and $(X, Y_2)$ share the exact same marginal distributions, yet their joint laws differ completely.
] <ps-u1-ex-joint-marginals>

For real-valued random variables, the distribution $P_X$ on $(RR, cal(B)(RR))$ is completely encoded by the cumulative distribution function $F_(X)(x) = P(X <= x)$, which behaves uniformly whether $X$ is discrete, continuous, or a mixture of the two.

#proposition("CDF properties and atoms")[
  For a real-valued $X$, $F_(X)(x) = P(X <= x)$ is nondecreasing and right-continuous, with $lim_(x -> -infinity) F_(X)(x) = 0$ and $lim_(x -> infinity) F_(X)(x) = 1$. Define $F_(X)(x-) = lim_(y -> x, y < x) F_(X)(y)$. Then
  $ P(X = x) = F_(X)(x) - F_(X)(x-). $
] <ps-u1-prop-cdf-properties>

#proof[
  *Proof strategy.* Express monotonicity via nested sublevel events and deduce right-continuity, tail limits, and left-limits directly from continuity of the probability measure $P$.

  If $x <= y$, then ${X <= x} subset.eq {X <= y}$, so monotonicity of $P$ gives $F_(X)(x) <= F_(X)(y)$. For right-continuity, let $x_n arrow.b x$; then ${X <= x_n} arrow.b {X <= x}$ because $X(omega) <= x$ if and only if $X(omega) <= x_n$ for every $n$. Continuity of probability from above yields $F_(X)(x_n) -> F_(X)(x)$, and since $F_X$ is monotone, this holds for every sequence $x_n arrow.b x$, giving right-continuity.

  Similarly, ${X <= n} arrow.t Omega$ as $n -> infinity$ and ${X <= -n} arrow.b emptyset$ as $n -> infinity$, so continuity from below and above yield $F_(X)(n) -> 1$ and $F_(X)(-n) -> 0$; monotonicity extends these sequential limits to $lim_(x -> infinity) F_(X)(x) = 1$ and $lim_(x -> -infinity) F_(X)(x) = 0$. Finally, for any increasing sequence $y_n arrow.t x$ with $y_n < x$, we have $union.big_(n=1)^infinity {X <= y_n} = {X < x}$, so continuity from below gives $F_(X)(x-) = P(X < x)$. Subtracting ${X < x}$ from ${X <= x}$ leaves the disjoint event ${X = x}$, whence $P(X = x) = F_(X)(x) - F_(X)(x-)$.
]

#example("A mixed discrete-continuous CDF with an atom")[
  Let $U$ be uniform on $[0, 1]$ and set $X = max(U - 1/2, 0)$. For $x < 0$, $F_(X)(x) = 0$. At $x = 0$, $X <= 0$ whenever $U <= 1/2$, so $F_(X)(0) = 1/2$ while $F_(X)(0-) = 0$, revealing an atom $P(X = 0) = 1/2$. On $[0, 1/2]$, $F_(X)(x) = P(U <= x + 1/2) = x + 1/2$, and for $x >= 1/2$, $F_(X)(x) = 1$. Thus $X$ has neither a pure mass function nor a pure Lebesgue density, yet its CDF captures the whole law.
] <ps-u1-ex-mixed-cdf>

When $X$ has a Lebesgue density $f_X$, meaning $P(X in B) = integral_B f_(X)(x) dif x$ for all $B in cal(B)(RR)$ with $f_X >= 0$ and $integral_(-infinity)^infinity f_(X)(x) dif x = 1$, smooth transformations $Y = g(X)$ inherit a density through change of variables.

#proposition("Change of variables for densities")[
  For measurable $g$, the transformed CDF is $F_(g(X))(y) = P(g(X) <= y)$. If $X$ has density $f_X$ on an open interval $I$ and $g : I -> J$ is a $C^1$ bijection onto an open interval $J$ with $g'(x) != 0$ everywhere on $I$, then $Y = g(X)$ has density
  $ f_(Y)(y) = f_(X)(g^(-1)(y)) abs((g^(-1))'(y)), quad y in J. $
  More generally, if $I$ partitions into finitely many open intervals $I_1, dots, I_m$ (up to endpoints of measure zero) on each of which $g|_(I_k)$ is a $C^1$ bijection onto an open interval $J_k$ with nonzero derivative, then $Y = g(X)$ has density
  $ f_(Y)(y) = sum_(k : y in J_k) frac(f_(X)((g|_(I_k))^(-1)(y)), abs(g'((g|_(I_k))^(-1)(y)))). $
] <ps-u1-prop-change-variable>

#proof[
  *Proof strategy.* Express $P(g(X) <= y)$ by pulling the event back through each monotone branch of $g$, apply the change-of-variables rule for Lebesgue/Riemann integrals (#part-ref(<ra-u04-thm-substitution>, [substitution])), and read off the nonnegative integrand as the density of $Y$.

  First assume $g : I -> J$ is a $C^1$ bijection with $g'(x) != 0$. By the intermediate value theorem, $g$ is either strictly increasing or strictly decreasing. If $g$ is strictly increasing, then for every $y in J$ and every Borel subset $B subset.eq J$, $g(X) in B$ if and only if $X in g^(-1)(B)$. Substituting $x = g^(-1)(u)$ gives $dif x = (g^(-1))'(u) dif u = abs((g^(-1))'(u)) dif u$, so
  $ P(Y in B) = integral_(g^(-1)(B)) f_(X)(x) dif x = integral_B f_(X)(g^(-1)(u)) abs((g^(-1))'(u)) dif u. $
  If $g$ is strictly decreasing, reversing the orientation of integration reverses the sign of $(g^(-1))'(u)$, so the absolute value again produces the positive Jacobian factor $abs((g^(-1))'(u))$. Outside $J$, $P(Y in.not J) = 0$, so setting $f_(Y)(y) = 0$ outside $J$ gives the required density.

  For the finite-to-one case, $P(X in I \ union.big_(k=1)^m I_k) = 0$ because the excluded endpoints have Lebesgue measure zero. For any Borel set $B subset.eq RR$, the disjoint decomposition $g^(-1)(B) inter (union.big_(k=1)^m I_k) = union.sq.big_(k=1)^m (g|_(I_k))^(-1)(B inter J_k)$ yields
  $
    P(Y in B)
    &= sum_(k=1)^m integral_(B inter J_k) frac(f_(X)((g|_(I_k))^(-1)(u)), abs(g'((g|_(I_k))^(-1)(u)))) dif u \
    &= integral_B sum_(k : u in J_k) frac(f_(X)((g|_(I_k))^(-1)(u)), abs(g'((g|_(I_k))^(-1)(u)))) dif u,
  $
  where the inverse derivative identity $(h^(-1))'(u) = 1 / (h'(h^(-1)(u)))$ applies on each branch.
]

#example("Squaring a symmetric uniform variable")[
  Let $U$ be uniform on $(-1, 1)$, so $f_(U)(x) = 1/2$ for $x in (-1, 1)$, and let $Y = U^2$. Splitting $(-1, 1) \ {0}$ into $(-1, 0)$ and $(0, 1)$, both branches map bijectively onto $J = (0, 1)$ with $g'(x) = 2 x$. For each $y in (0, 1)$, the two preimages are $x = plus.minus sqrt(y)$, giving
  $ f_(Y)(y) = (1/2) / (2 sqrt(y)) + (1/2) / (2 sqrt(y)) = 1 / (2 sqrt(y)), quad y in (0, 1). $
  Notice how $g'(0) = 0$ causes the density to blow up near $y = 0$, yet $integral_0^1 (2 sqrt(y))^(-1) dif y = 1$.
] <ps-u1-ex-square-uniform>

Whether or not a density or mass function exists, the cumulative distribution function $F_(X)(x) = P(X <= x)$ uniquely determines the law $P_X$ because the half-lines $(-infinity, x]$ generate $cal(B)(RR)$. To pass from distributions to numerical summaries such as mean and variance, we integrate random variables as measurable functions against $P$.

#recall("Lebesgue integral and convergence theorems")[
  From #part-ref(<ra-u06-def-integral>, [Part VI Core Chapter 7]), the Lebesgue integral of a nonnegative measurable function is the supremum of integrals of nonnegative simple functions beneath it, and a real function $X$ is integrable when $integral abs(X) dif P < infinity$. By #part-ref(<ra-u06-thm-mct>, [monotone convergence (MCT)]), $0 <= f_n arrow.t f$ implies $integral f_n dif P -> integral f dif P$; by #part-ref(<ra-u06-thm-dct>, [dominated convergence (DCT)]), $f_n -> f$ a.s. with $abs(f_n) <= g$ for an integrable $g$ implies $integral f_n dif P -> integral f dif P$.
]

#definition("Expectation and integrability")[
  For a measurable real $X$, its expectation is
  $ E[X] = integral_Omega X dif P $
  when $X$ is integrable, meaning $E[abs(X)] < infinity$ (so $E[X] = E[X^+] - E[X^-]$ with both parts finite). Nonnegative $X$ has an extended expectation in $[0, infinity]$. When $X in L^2(P)$, its variance is $op("Var")(X) = E[(X - E[X])^2]$. For $1 <= p < infinity$, $L^(p)(P)$ denotes the general measure-theoretic space $L^(p)(mu)$ at $mu = P$ from #part-ref(<ra-u07-def-lp>, [Part VI Core Chapter 9]), with elements taken modulo almost-sure equality; in particular the real Hilbert-space inner product on $L^2(P)$ is $E[X Y]$.
] <ps-u1-def-expectation>

Requiring $E[abs(X)] < infinity$ before defining $E[X]$ is essential: for a standard Cauchy random variable with density $f(x) = (pi (1 + x^2))^(-1)$ on $RR$, both positive and negative tails satisfy $E[X^+] = E[X^-] = infinity$, so $E[X]$ does not exist even though the density is symmetric about zero. Whenever $X$ is integrable or nonnegative, the next theorem shows that expectations of functions $g(X)$ depend only on the pushforward law $P_X$ and never require returning to $Omega$.

#theorem("Law of the unconscious statistician (LOTUS)")[
  If $X$ has law $P_X$ and $g : S -> [0, infinity]$ is measurable, then
  $ E[g(X)] = integral_S g dif P_X, $
  including possibly infinite values. If $g$ is real-valued and $E[abs(g(X))] < infinity$, the same identity holds as a finite signed integral.
] <ps-u1-thm-lotus>

#proof[
  *Proof strategy.* Verify the identity on indicator functions directly from the pushforward definition, extend by linearity to simple functions, pass to arbitrary nonnegative measurable functions via monotone convergence, and split signed functions into positive and negative parts.

  For any measurable subset $B in cal(S)$, $1_(B)(X(omega)) = 1_(X^(-1)(B))(omega)$, so
  $ integral_S 1_B dif P_X = P_(X)(B) = P(X^(-1)(B)) = integral_Omega 1_(X^(-1)(B)) dif P = E[1_(B)(X)]. $
  By linearity of the Lebesgue integral, $E[g(X)] = integral_S g dif P_X$ holds for every nonnegative simple function $g = sum_(k=1)^m c_k 1_(B_k)$.

  For an arbitrary measurable $g : S -> [0, infinity]$, #part-ref(<ra-u05-thm-simple-approx>, [simple-function approximation]) supplies nonnegative simple functions $0 <= g_n arrow.t g$ pointwise on $S$, whence $0 <= g_(n)(X) arrow.t g(X)$ pointwise on $Omega$. Applying #part-ref(<ra-u06-thm-mct>, [monotone convergence]) simultaneously on $(S, P_X)$ and $(Omega, P)$ yields
  $ E[g(X)] = lim_(n -> infinity) E[g_(n)(X)] = lim_(n -> infinity) integral_S g_n dif P_X = integral_S g dif P_X. $
  Finally, if $g$ is real-valued and $E[abs(g(X))] < infinity$, the nonnegative case gives $E[g^+(X)] + E[g^-(X)] = E[abs(g(X))] < infinity$, so subtracting the two finite integrals establishes $E[g(X)] = integral_S g dif P_X$.
]

#example("Expectation and variance of a Bernoulli variable")[
  For $X$ taking values $1, 0$ with probabilities $p, 1 - p$, LOTUS gives $E[X] = p$ and $E[X^2] = p$, so
  $ op("Var")(X) = E[(X - E[X])^2] = E[X^2] - (E[X])^2 = p(1 - p). $
  In an $n$-trial binomial count $S_n = sum_(i=1)^n X_i$ from independent Bernoulli$(p)$ variables, linearity (proved next) gives $E[S_n] = n p$ and independence gives $op("Var")(S_n) = n p(1 - p)$.
] <ps-u1-ex-bernoulli>

By LOTUS, expectations of measurable functions depend only on the pushforward law, so standard parametric families can be cataloged directly by their mass functions or Lebesgue densities. The table below summarizes six foundational distributions used throughout Chapters 1--3.

#data-table(
  (
    ([Bernoulli$(p)$], [$p in [0, 1]$], [$p^k (1 - p)^(1-k)$ on ${0, 1}$], [$p$], [$p(1 - p)$]),
    ([Binomial$(n, p)$], [$n in NN, p in [0, 1]$], [$binom(n, k) p^k (1 - p)^(n-k)$ on ${0, dots, n}$], [$n p$], [$n p(1 - p)$]),
    ([Poisson$(lambda)$], [$lambda > 0$], [$e^(-lambda) lambda^k slash k!$ on $NN$], [$lambda$], [$lambda$]),
    ([Uniform$(a, b)$], [$a < b$], [$1 slash (b - a)$ on $(a, b)$], [$(a + b) slash 2$], [$(b - a)^2 slash 12$]),
    ([Exponential$(lambda)$], [$lambda > 0$], [$lambda e^(-lambda x)$ on $[0, infinity)$], [$1 slash lambda$], [$1 slash lambda^2$]),
    ([Normal$(mu, sigma^2)$], [$mu in RR, sigma > 0$], [$(2 pi sigma^2)^(-1/2) e^(-(x - mu)^2 slash (2 sigma^2))$ on $RR$], [$mu$], [$sigma^2$]),
  ),
  columns: (1.0fr, 0.9fr, 1.9fr, 0.65fr, 0.75fr),
  header: ([Family], [Parameters], [PMF or density], [Mean], [Variance]),
  inset: 4.5pt,
)

The binomial distribution models counts of independent Bernoulli trials, the Poisson arises as its rare-event limit ($n -> infinity$, $p_n -> 0$, $n p_n -> lambda$), the exponential governs waiting times between Poisson arrivals in Chapter 2, and the normal family provides both the central limit law and exact Gaussian models in Chapter 3.

#proposition("Expectation identities")[
  If $X, Y$ are integrable and $a, b in RR$, then $E[a X + b Y] = a E[X] + b E[Y]$. If $X <= Y$ almost surely and both are integrable, then $E[X] <= E[Y]$. If $X, Y$ are independent and integrable, then $E[X Y] = E[X] E[Y]$ whenever the product is integrable (in particular, whenever $X, Y >= 0$ or $X, Y in L^2(P)$).
] <ps-u1-prop-exp-identities>

#proof[
  *Proof strategy.* Linearity and monotonicity are direct properties of the Lebesgue integral (#part-ref(<ra-u06-prop-basic>, [Part VI Core Chapter 7])); factorization under independence follows from the product-measure law $P_(X, Y) = P_X times.o P_Y$ and Tonelli/Fubini.

  Linearity and monotonicity hold directly by #part-ref(<ra-u06-prop-basic>, [basic integral properties]) because $X <= Y$ a.s. makes $Y - X >= 0$ a.s. When $X, Y$ are independent, $(X, Y)$ has joint law $P_X times.o P_Y$. For nonnegative measurable $X, Y$, LOTUS on $S times T = RR^2$ and #part-ref(<ra-u06-thm-tonelli>, [Tonelli's theorem]) give
  $
    E[X Y]
    &= integral_(RR times RR) x y dif (P_X times.o P_Y)(x, y) \
    &= (integral_RR x dif P_(X)(x)) (integral_RR y dif P_(Y)(y)) = E[X] E[Y],
  $
  and in particular $E[abs(X Y)] = E[abs(X)] E[abs(Y)] < infinity$ whenever $X, Y in L^1(P)$. Applying this factorization to $(X^+ - X^-)(Y^+ - Y^-)$ and expanding the four nonnegative products gives $E[X Y] = E[X] E[Y]$ for integrable independent $X, Y$ (note that Cauchy--Schwarz also ensures $E[abs(X Y)] <= E[X^2]^(1/2) E[Y^2]^(1/2) < infinity$ for any $X, Y in L^2(P)$ even without independence).
]

Notice the structural distinction: linearity holds *without* independence, whereas product factorization $E[X Y] = E[X] E[Y]$ can fail dramatically when variables are dependent. Conversely, having zero covariance does not force independence.

#example("Uncorrelated yet strongly dependent variables")[
  Let $X$ take values $-1, 0, 1$ with probability $1/3$ each, and set $Y = X^2$. Then $E[X] = 0$ and $E[Y] = 2/3$, so
  $ E[X Y] = E[X^3] = 0 = E[X] E[Y] quad ==> quad op("Cov")(X, Y) = 0. $
  Yet
  $ P(X = 0, Y = 0) = 1/3 != (1/3)(1/3) = P(X = 0) P(Y = 0), $
  showing that $X$ and $Y$ are strongly dependent.
] <ps-u1-ex-uncorrelated-dependent>

#proposition("Variance-covariance formula for sums")[
  For square-integrable $X_1, dots, X_n$,
  $ op("Var")(sum_(i=1)^n X_i) = sum_(i=1)^n op("Var")(X_i) + 2 sum_(1 <= i < j <= n) op("Cov")(X_i, X_j), $
  where $op("Cov")(X, Y) = E[(X - E[X])(Y - E[Y])]$. In particular, pairwise independent variables in $L^2(P)$ satisfy
  $ op("Var")(sum_(i=1)^n X_i) = sum_(i=1)^n op("Var")(X_i). $
] <ps-u1-prop-var-cov>

#proof[
  Set $Z_i = X_i - E[X_i] in L^2(P)$. By linearity of expectation,
  $ sum_(i=1)^n X_i - E[sum_(i=1)^n X_i] = sum_(i=1)^n Z_i. $
  Squaring and using linearity of expectation again (each cross product $Z_i Z_j$ is integrable by Cauchy--Schwarz) gives
  $ op("Var")(sum_(i=1)^n X_i) = E[(sum_(i=1)^n Z_i)^2] = sum_(i=1)^n E[Z_i^2] + 2 sum_(1 <= i < j <= n) E[Z_i Z_j]. $
  Here $E[Z_i^2] = op("Var")(X_i)$ and $E[Z_i Z_j] = op("Cov")(X_i, X_j)$. When the $X_i$ are pairwise independent, @ps-u1-prop-exp-identities yields $E[Z_i Z_j] = E[Z_i] E[Z_j] = 0$ for all $i < j$.
]

== Conditioning and Independence <ps-u1-sec-conditioning>

Elementary conditional probability defines $P(A | B) = P(A inter B) / P(B)$ whenever $P(B) > 0$. That formula collapses as soon as we condition on a continuous observation such as ${Y = y}$, which typically has $P(Y = y) = 0$. Rather than dividing zero by zero, measure-theoretic conditioning replaces a single conditioning event $B$ with a sub-sigma-algebra $cal(G) subset.eq cal(A)$ representing all observable information, and specifies the conditional expectation $E[X | cal(G)]$ by matching integrals over every event $G in cal(G)$.

#recall("Radon\u{2013}Nikodym theorem and Hilbert projection")[
  By #part-ref(<ra-u07-thm-rn>, [the Radon--Nikodym theorem in Part VI Core Chapter 9]), if a finite signed measure $nu$ on $(Omega, cal(G))$ satisfies $nu << P|_(cal(G))$ (every $P$-null set in $cal(G)$ is $nu$-null), there exists a $P|_(cal(G))$-a.s. unique $cal(G)$-measurable $Y in L^1(P|_(cal(G)))$ with $nu(G) = integral_G Y dif P$ for all $G in cal(G)$. Moreover, by #part-ref(<co4-u4-thm-projection>, [the Hilbert-space projection theorem]), every closed subspace of a Hilbert space admits a unique orthogonal projection.
]

#definition("Conditional probability and conditional expectation")[
  If $P(B) > 0$, $P(A | B) = P(A inter B) / P(B)$. For a sub-sigma-algebra $cal(G) subset.eq cal(A)$ and $X in L^1(P)$, a _conditional expectation_ $Y = E[X | cal(G)]$ is a $cal(G)$-measurable integrable variable whose integrals match those of $X$ on every event in $cal(G)$:
  $
    Y "is a version of" E[X | cal(G)] &<=> Y "is" cal(G)"-measurable", Y in L^1(P), \
    &quad "and" quad forall G in cal(G), quad integral_G Y dif P = integral_G X dif P.
  $
  It is unique almost surely, and $P(A | cal(G)) := E[1_A | cal(G)]$.
] <ps-u1-def-condexp>

Existence and almost-sure uniqueness of $E[X | cal(G)]$ follow directly from #part-ref(<ra-u07-thm-rn>, [Radon--Nikodym]): splitting $X = X^+ - X^-$ defines the finite signed measure $nu(G) = integral_G X dif P$ on $(Omega, cal(G))$, which is absolutely continuous with respect to $P|_(cal(G))$ because $P(G) = 0$ forces $integral_G X dif P = 0$. The Radon--Nikodym derivative $(dif nu) / (dif P|_(cal(G)))$ is then a $cal(G)$-measurable integrable function satisfying the defining integral identity. Notice that two versions of $E[X | cal(G)]$ can differ only on a $cal(G)$-measurable $P$-null set, and for any random variable $W$, we write $E[X | W] := E[X | sigma(W)]$.

#example("Conditioning on a finite measurable partition")[
  Suppose $cal(G) = sigma(B_1, dots, B_m)$ is generated by a finite partition of $Omega$ into events $B_k$ with $P(B_k) > 0$. Any $cal(G)$-measurable variable $Y$ is constant on each atom $B_k$, say $Y = sum_(k=1)^m c_k 1_(B_k)$. Testing the integral identity on $G = B_k$ requires
  $ c_k P(B_k) = integral_(B_k) Y dif P = integral_(B_k) X dif P, $
  so $c_k = E[X 1_(B_k)] / P(B_k)$. Hence the measure-theoretic definition reduces on finite partitions to taking the ordinary conditional average on each partition cell.
] <ps-u1-ex-partition>

The integral definition immediately implies positivity ($X >= 0$ a.s. implies $E[X | cal(G)] >= 0$ a.s., tested on the $cal(G)$-measurable set ${E[X | cal(G)] < 0}$), monotonicity, and linearity, along with the three workhorse algebraic identities below.

#proposition("Conditional-expectation calculus")[
  Let $cal(G) subset.eq cal(H) subset.eq cal(A)$ be sub-sigma-algebras and let $X in L^1(P)$. The _tower property_ is
  $ E[E[X | cal(H)] | cal(G)] = E[X | cal(G)] quad "a.s." $
  In particular, taking $cal(G) = {emptyset, Omega}$ gives _total expectation_:
  $ E[E[X | cal(H)]] = E[X]. $
  If $Y$ is $cal(G)$-measurable and $E[abs(X Y)] < infinity$, the _pull-out property_ is
  $ E[Y X | cal(G)] = Y E[X | cal(G)] quad "a.s." $
] <ps-u1-prop-condexp-calculus>

#proof[
  *Proof strategy.* Verify the tower property by evaluating the defining integral on arbitrary $G in cal(G) subset.eq cal(H)$, and prove the pull-out property first for $cal(G)$-indicators, then simple functions, then nonnegative variables via MCT, and finally signed variables via integrability of $abs(Y) E[abs(X) | cal(G)]$.

  For any $G in cal(G)$, since $cal(G) subset.eq cal(H)$ we also have $G in cal(H)$, so the defining identities for $cal(G)$ and $cal(H)$ yield
  $ integral_G E[E[X | cal(H)] | cal(G)] dif P = integral_G E[X | cal(H)] dif P = integral_G X dif P. $
  Because $E[E[X | cal(H)] | cal(G)]$ is $cal(G)$-measurable, a.s. uniqueness gives the tower property. Taking $G = Omega$ yields $E[E[X | cal(H)]] = E[X]$.

  For the pull-out property, first let $Y = 1_B$ with $B in cal(G)$. For every $G in cal(G)$, we have $G inter B in cal(G)$, so
  $
    integral_G 1_B E[X | cal(G)] dif P
    &= integral_(G inter B) E[X | cal(G)] dif P \
    &= integral_(G inter B) X dif P = integral_G 1_B X dif P,
  $
  which proves $E[1_B X | cal(G)] = 1_B E[X | cal(G)]$ a.s. By linearity, the identity holds whenever $Y$ is a $cal(G)$-measurable simple function. Next suppose $X >= 0$ and $Y >= 0$ is $cal(G)$-measurable with $E[Y X] < infinity$. Choosing nonnegative $cal(G)$-simple functions $0 <= Y_n arrow.t Y$, monotone convergence on both sides of $integral_G Y_n E[X | cal(G)] dif P = integral_G Y_n X dif P$ gives
  $ integral_G Y E[X | cal(G)] dif P = integral_G Y X dif P, $
  so $E[Y X | cal(G)] = Y E[X | cal(G)]$ a.s. (with $Y E[X | cal(G)]$ integrable on taking $G = Omega$). Finally, for general $X in L^1(P)$ and $cal(G)$-measurable $Y$ with $E[abs(X Y)] < infinity$, monotonicity of conditional expectation gives $abs(E[X | cal(G)]) <= E[abs(X) | cal(G)]$ a.s.; by the nonnegative case applied to $abs(Y)$ and $abs(X)$, $E[abs(Y) E[abs(X) | cal(G)]] = E[abs(Y X)] < infinity$, so $Y E[X | cal(G)] in L^1(P)$. Splitting $X = X^+ - X^-$ and $Y = Y^+ - Y^-$ and applying linearity finishes the proof.
]

For square-integrable variables, conditional expectation acquires a crisp geometric meaning: among all $cal(G)$-measurable random variables, $E[X | cal(G)]$ is the unique best mean-square predictor of $X$.

#theorem("Conditional expectation as orthogonal projection")[
  Suppose $X in L^2(P)$ and $cal(G)$ is a sub-sigma-algebra of $cal(A)$. By #part-ref(<co4-u4-thm-projection>, [the Hilbert-space projection theorem in Part VI Core Chapter 8]), the closed subspace
  $ L^2(cal(G)) = {Z in L^2(P) : Z "has a" cal(G)"-measurable representative"} $
  of $L^2(P)$ has a unique orthogonal projection $Y = P_(L^2(cal(G))) X$, which is a version of $E[X | cal(G)]$. Equivalently, $Y in L^2(cal(G))$ and $E[(X - Y) Z] = 0$ for every $Z in L^2(cal(G))$.
] <ps-u1-thm-projection>

#proof[
  *Proof strategy.* Check that $L^2(cal(G))$ is a closed linear subspace of $L^2(P)$ so orthogonal projection applies, then specialize the orthogonality condition $E[(X - Y) Z] = 0$ to indicators $Z = 1_G$.

  Linearity of $L^2(cal(G))$ is immediate. To see it is closed in $L^2(P)$, note that $(Omega, cal(G), P|_(cal(G)))$ is itself a probability space, so by #part-ref(<ra-u07-thm-riesz-fischer>, [the Riesz--Fischer theorem]), $L^2(Omega, cal(G), P|_(cal(G)))$ is complete under the $L^2$-norm; hence any $L^2(P)$-Cauchy sequence in $L^2(cal(G))$ has a limit in $L^2(cal(G))$ (equivalently, extracting an a.s.-convergent subsequence yields a $cal(G)$-measurable limit up to null sets). Applying #part-ref(<co4-u4-thm-projection>, [the orthogonal projection theorem]) produces a unique $Y in L^2(cal(G))$ minimizing $E[(X - Z)^2]$ over $Z in L^2(cal(G))$, characterized by $E[(X - Y) Z] = 0$ for all $Z in L^2(cal(G))$. Taking $Z = 1_G$ for an arbitrary $G in cal(G)$ gives
  $ integral_G Y dif P = integral_G X dif P, $
  so any $cal(G)$-measurable representative of $Y$ satisfies @ps-u1-def-condexp and is a version of $E[X | cal(G)]$.
]

That Hilbert-space orthogonality immediately yields a Pythagorean variance decomposition that will drive the Rao--Blackwell theorem in Chapter 3.

#proposition("Conditional variance and law of total variance")[
  For $X in L^2(P)$ and a sub-sigma-algebra $cal(G) subset.eq cal(A)$, define $op("Var")(X | cal(G)) := E[(X - E[X | cal(G)])^2 | cal(G)]$. Then
  $ op("Var")(X) = E[op("Var")(X | cal(G))] + op("Var")(E[X | cal(G)]). $
  In particular, $op("Var")(E[X | cal(G)]) <= op("Var")(X)$.
] <ps-u1-prop-total-variance>

#proof[
  Set $Y = E[X | cal(G)]$ and $mu = E[X] = E[Y]$. Because $Y - mu in L^2(cal(G))$, @ps-u1-thm-projection gives $E[(X - Y)(Y - mu)] = 0$. Expanding $X - mu = (X - Y) + (Y - mu)$ therefore cancels the cross term:
  $ E[(X - mu)^2] = E[(X - Y)^2] + E[(Y - mu)^2]. $
  By total expectation, $E[(X - Y)^2] = E[E[(X - Y)^2 | cal(G)]] = E[op("Var")(X | cal(G))] >= 0$, while $E[(Y - mu)^2] = op("Var")(Y)$.
]

#example("Conditioning a fair die")[
  Let $X$ be the result of a fair die on ${1, dots, 6}$ and let $cal(G)$ record only whether the result is even. Then $E[X | cal(G)] = 4$ on the even event and $3$ on the odd event: these are the conditional means of ${2, 4, 6}$ and ${1, 3, 5}$. Total expectation checks $E[E[X | cal(G)]] = (4 + 3)/2 = 3.5 = E[X]$, while total variance checks $op("Var")(E[X | cal(G)]) = 1/4$ plus $E[op("Var")(X | cal(G))] = 8/3$ equals $35/12 = op("Var")(X)$.
] <ps-u1-ex-die>

At the opposite extreme from complete determination by $cal(G)$ lies independence, where knowing $cal(G)$ reveals nothing about an event or random variable. Notice that checking independence requires checking *joint* intersections of arbitrarily many sub-sigma-algebras, not merely pairs.

#definition("Independence of sigma-algebras")[
  Sigma-algebras $cal(G)$ and $cal(H)$ are _independent_ if $P(G inter H) = P(G) P(H)$ for every $G in cal(G)$ and $H in cal(H)$:
  $ cal(G), cal(H) "independent" quad <=> quad forall G in cal(G), forall H in cal(H), quad P(G inter H) = P(G) P(H). $
  Variables are independent if their generated sigma-algebras are independent. A family $(cal(G)_i)_(i in I)$ is _mutually independent_ when every finite subcollection factors over arbitrary event choices:
  $
    (cal(G)_i)_(i in I) "mutually independent" &<=> forall "nonempty finite" J subset.eq I, \
    &quad (forall j in J, G_j in cal(G)_j) ==> P(inter.big_(j in J) G_j) = product_(j in J) P(G_j).
  $
  Pairwise independence alone (restricting to $abs(J) = 2$) is strictly weaker.
] <ps-u1-def-independence>

#example("Pairwise independent yet mutually dependent coin tosses")[
  Let $X_1, X_2$ be independent fair Bernoulli$(1/2)$ bits, and set $X_3 = (X_1 + X_2) mod 2$. Checking all four combinations shows that every pair $(X_1, X_2)$, $(X_1, X_3)$, and $(X_2, X_3)$ takes each of $(0, 0), (0, 1), (1, 0), (1, 1)$ with probability $1/4$, so the three variables are pairwise independent. Yet $P(X_1 = 1, X_2 = 1, X_3 = 1) = 0 != (1/2)^3 = 1/8$, so they are not mutually independent.
] <ps-u1-ex-pairwise-vs-mutual>

== Modes of Convergence and Borel--Cantelli <ps-u1-sec-convergence>

In real analysis, a sequence of numbers converges or does not. For random variables $X_n : Omega -> RR$, we can demand convergence along almost every individual outcome $omega$, convergence of the probability of a large discrepancy, convergence of average $p$th-power error, or merely convergence of distribution shapes. These four notions behave very differently.

#definition("Four modes of convergence")[
  For random variables $X_n, X$:
  (a) _almost surely_ (a.s.) if $P(lim_(n -> infinity) X_n = X) = 1$, equivalently convergence $P$-almost everywhere (the null-set language for general measures is developed in #part-ref(<ra-u05-sec-measures>, [Part VI Core Chapter 5]));
  (b) _in probability_ if for every $epsilon > 0$, $P(abs(X_n - X) > epsilon) -> 0$ as $n -> infinity$, which is convergence in measure for $P$;
  (c) _in $L^p$_, for $1 <= p < infinity$ and $X_n, X in L^p(P)$, if $E[abs(X_n - X)^p] -> 0$, with $L^(p)(P)$ the probability-measure instance of general $L^(p)(mu)$ from #part-ref(<ra-u07-def-lp>, [Part VI Core Chapter 9])\;
  (d) _in distribution_ (written $X_n => X$) if $F_(X_n)(x) -> F_(X)(x)$ at every continuity point $x$ of $F_X$.
  In quantified form (highlighting the quantifier-order contrast between (a) and (b)):
  $
    X_n -> X "a.s." &<=> P({omega in Omega : forall epsilon > 0, exists N >= 1, \
    &quad forall n >= N, abs(X_(n)(omega) - X(omega)) <= epsilon}) = 1, \
    X_n ->^P X &<=> forall epsilon > 0, quad lim_(n -> infinity) P(abs(X_n - X) > epsilon) = 0, \
     X_n -> X "in" L^p &<=> lim_(n -> infinity) E[abs(X_n - X)^p] = 0 quad (X_n, X in L^p(P)), \
    X_n => X &<=> forall x in RR, \
    &quad (F_X "continuous at" x ==> lim_(n -> infinity) F_(X_n)(x) = F_(X)(x)).
  $
] <ps-u1-def-convergence>

Before proving which implications hold among these modes, we examine concrete examples showing that all reverse arrows fail in general.

#example("The typewriter sequence and other mode separations")[
  Let $(Omega, cal(A), P) = ([0, 1], cal(B)([0, 1]), op("Leb"))$.
  + *In $L^p$ and in probability, yet nowhere almost surely (the typewriter sequence):* Write each $n >= 1$ uniquely as $n = 2^k + j$ with $k >= 0$ and $0 <= j < 2^k$, and set $I_n = [j 2^(-k), (j + 1) 2^(-k)]$ and $X_n = 1_(I_n)$. Then $E[abs(X_n)^p] = P(X_n != 0) = 2^(-k) -> 0$, so $X_n -> 0$ in $L^p$ for every $p >= 1$ and in probability. Yet for every $omega in [0, 1]$ and every $k >= 0$, there is some $j$ with $omega in I_(2^k + j)$, and for every $k >= 2$ there is some $j'$ with $omega in.not I_(2^k + j')$ (since any point lies in at most two adjacent closed intervals of level $k$, whereas level $k >= 2$ has $2^k >= 4$ intervals; at $k = 1$, $omega = 1/2$ lies in both $[0, 1/2]$ and $[1/2, 1]$); hence $limsup_n X_(n)(omega) = 1$ and $liminf_n X_(n)(omega) = 0$ at *every* point $omega in [0, 1]$.
  + *Almost surely, yet not in $L^1$:* Set $Y_n = n 1_([0, 1/n])$. For each $omega > 0$, $Y_(n)(omega) = 0$ once $n > 1/omega$, so $Y_n -> 0$ a.s. (since ${0}$ has measure zero), while $E[abs(Y_n)] = n dot (1/n) = 1$ for all $n$.
  + *In distribution, yet not in probability:* Let $Z ~ "Bernoulli"(1/2)$, set $Z_n = Z$ for all $n$, and let $W = 1 - Z$. Every $Z_n$ has the exact same CDF as $W$, so $Z_n => W$, yet $abs(Z_n - W) = 1$ everywhere, so $P(abs(Z_n - W) > 1/2) = 1$.
] <ps-u1-ex-typewriter>

#proposition("Implications among convergence modes")[
  For real random variables $X_n, X$ on a probability space:
  + Convergence in $L^p$ ($p >= 1$) implies convergence in probability.
  + Almost-sure convergence implies convergence in probability.
  + Convergence in probability implies convergence in distribution.
] <ps-u1-prop-conv-implications>

#proof[
  *Proof strategy.* Deduce (1) from Markov's inequality (derived cleanly from pointwise domination $epsilon^p 1_(abs(X_n - X) > epsilon) <= abs(X_n - X)^p$), deduce (2) from continuity of probability from above on tail unions, and deduce (3) by bracketing $F_(X_n)(x)$ around continuity points of $F_X$.

  For (1), fix $epsilon > 0$; pointwise $epsilon^p 1_(abs(X_n - X) > epsilon) <= abs(X_n - X)^p$, so integrating gives
  $ P(abs(X_n - X) > epsilon) <= E[abs(X_n - X)^p] / epsilon^p -> 0. $
  For (2), fix $epsilon > 0$ and define the tail events $B_m = union.big_(n >= m) {abs(X_n - X) > epsilon}$. Then $B_1 supset.eq B_2 supset.eq dots.c$ and any $omega in inter.big_(m >= 1) B_m$ fails to satisfy $X_(n)(omega) -> X(omega)$. Since $X_n -> X$ a.s., $P(inter.big_(m >= 1) B_m) = 0$, so continuity of probability from above yields
  $ P(abs(X_m - X) > epsilon) <= P(B_m) arrow.b 0. $
  For (3), let $x$ be a continuity point of $F_X$ and fix $delta > 0$. By splitting on whether $abs(X_n - X) <= delta$,
  $ F_(X_n)(x) = P(X_n <= x) <= P(X <= x + delta) + P(abs(X_n - X) > delta), $
  and similarly $F_(X)(x - delta) <= F_(X_n)(x) + P(abs(X_n - X) > delta)$. Letting $n -> infinity$ eliminates $P(abs(X_n - X) > delta)$, yielding
  $ F_(X)(x - delta) <= liminf_(n -> infinity) F_(X_n)(x) <= limsup_(n -> infinity) F_(X_n)(x) <= F_(X)(x + delta). $
  Letting $delta arrow.b 0$ and using continuity of $F_X$ at $x$ yields $F_(X_n)(x) -> F_(X)(x)$.
]

Combining a sequence converging in distribution with a sequence converging in probability to a constant---essential whenever a limit theorem standardizes by an estimated scale---is governed by Slutsky's theorem and the continuous mapping theorem.

#theorem("Slutsky and continuous mapping")[
  Let $X_n, X, Y_n$ be real-valued random variables and $c in RR$. If $X_n$ converges in distribution to $X$ and $Y_n$ converges in probability to $c$, then
  $ (X_n, Y_n) => (X, c). $
  For continuous $g : RR^2 -> RR$, the continuous mapping theorem gives
  $ g(X_n, Y_n) => g(X, c). $
  In particular, sums and products satisfy $X_n + Y_n => X + c$ and $X_n Y_n => c X$. Its multivariate extension is the limit rule used by the Delta method in Chapter 3 (@ps-u3-thm-clt-delta).
] <ps-u1-thm-slutsky-cmt>

#proof-sketch[
  For the sum $X_n + Y_n$ directly from CDFs, choose $delta > 0$ such that $z - c plus.minus delta$ are continuity points of $F_X$ (all but countably many $delta$ qualify because monotone functions have at most countably many jumps), and apply the bracketing argument of @ps-u1-prop-conv-implications using $P(abs(Y_n - c) > delta) -> 0$ before letting $delta arrow.b 0$. Extending this to general continuous functions $g(X_n, Y_n)$ uses the Portmanteau characterization $E[h(Z_n)] -> E[h(Z)]$ for bounded continuous $h$, tightening $X_n$ to a compact interval $[-M, M]$ where $g$ is uniformly continuous, and bounding $abs(h(g(X_n, Y_n)) - h(g(X_n, c)))$ via $Y_n ->^P c$. Full details of the Portmanteau equivalence and joint weak convergence on $RR^2$ are omitted; see Billingsley, *Probability and Measure*, 3rd ed. (1995).
]

#example("Scaling a distributional limit by a consistent estimator")[
   Suppose $Z_n => Z ~ "Normal"(0, 1)$ and $S_n -> sigma > 0$ in probability. Define $Z_n / S_n$ arbitrarily on ${S_n = 0}$. Applying @ps-u1-thm-slutsky-cmt with $g(x, y) = x / max(y, sigma / 2)$ (which is continuous on $RR^2$ and agrees with $x / y$ on ${y > sigma / 2}$, an event of probability tending to one) yields $Z_n / S_n => Z / sigma ~ "Normal"(0, sigma^(-2))$. Notice that individual realizations need not converge in probability for the quotient's distribution to stabilize.
] <ps-u1-ex-slutsky>

A partial converse to @ps-u1-prop-conv-implications holds: convergence in probability always implies almost-sure convergence along a sufficiently fast subsequence. The key tool---and the gateway to almost-sure limit laws---is the Borel--Cantelli lemma, framed in terms of the limsup event.

#definition("Limsup of events")[
  For events $A_n$,
  $
    limsup_(n -> infinity) A_n &= inter.big_(m >= 1) union.big_(n >= m) A_n \
    &= {omega in Omega : forall m >= 1, exists n >= m, quad omega in A_n}
  $
  is the event that infinitely many $A_n$ occur, written $A_n "i.o."$
] <ps-u1-def-limsup>

Unpacking the quantifiers: $omega in limsup_n A_n$ means that for every threshold $m >= 1$, there exists $n >= m$ with $omega in A_n$. Its complement is the liminf event $liminf_n A_n^c = union.big_(m >= 1) inter.big_(n >= m) A_n^c$, the event that $A_n$ fails for all sufficiently large $n$.

#theorem("Borel\u{2013}Cantelli lemmas")[
  (I) If the probability sum is finite,
  $ sum_(n=1)^infinity P(A_n) < infinity, $
  then $P(A_n "i.o.") = 0$. (II) If the events $A_n$ are mutually independent and the probability sum is infinite,
  $ sum_(n=1)^infinity P(A_n) = infinity, $
  then $P(A_n "i.o.") = 1$.
] <ps-u1-thm-bc>

#proof[
  *Proof strategy.* For (I), bound the tail unions $union.big_(n >= m) A_n$ by the tail of a convergent series. For (II), use independence to factor the finite-horizon complement probability $P(inter.big_(n=m)^N A_n^c)$, bound $1 - p_n <= e^(-p_n)$, and let $N -> infinity$ before taking a countable union over $m$.

  For (I), let $B_m = union.big_(n >= m) A_n$. By countable subadditivity,
  $ P(A_n "i.o.") <= P(B_m) <= sum_(n=m)^infinity P(A_n). $
  Because $sum_(n=1)^infinity P(A_n) < infinity$, the tail sums tend to zero as $m -> infinity$, forcing $P(A_n "i.o.") = 0$.

  For (II), put $p_n = P(A_n)$ and fix $m >= 1$. By mutual independence, the complements $A_n^c$ are also independent, so for every $N >= m$,
  $ P(inter.big_(n=m)^N A_n^c) = product_(n=m)^N (1 - p_n) <= exp(- sum_(n=m)^N p_n), $
  using the elementary inequality $1 - x <= e^(-x)$ for all $x in RR$. Because $sum_(n=m)^infinity p_n = infinity$, the right side tends to zero as $N -> infinity$. By continuity of probability from above,
  $ P(inter.big_(n=m)^infinity A_n^c) = lim_(N -> infinity) P(inter.big_(n=m)^N A_n^c) = 0. $
  Since the complement of $A_n "i.o."$ is the countable union $union.big_(m=1)^infinity inter.big_(n=m)^infinity A_n^c$, countable subadditivity gives $P((A_n "i.o.")^c) = 0$, hence $P(A_n "i.o.") = 1$.
]

As an immediate payoff, whenever $X_n -> X$ in probability, choosing indices $n_1 < n_2 < dots.c$ with $P(abs(X_(n_k) - X) > 2^(-k)) <= 2^(-k)$ gives a summable series, so Borel--Cantelli I forces $P(abs(X_(n_k) - X) > 2^(-k) "i.o.") = 0$ and thus $X_(n_k) -> X$ almost surely. Notice also how sharply the independence hypothesis in Borel--Cantelli II matters.

#example("Independent harmonic trials versus nested intervals")[
  Compare two sequences of events each satisfying $P(A_n) = 1/n$ (so $sum_n P(A_n) = infinity$):
  + If $A_n$ are mutually independent events on a probability space with $P(A_n) = 1/n$, Borel--Cantelli II yields $P(A_n "i.o.") = 1$.
  + On $([0, 1], cal(B)([0, 1]), op("Leb"))$, take the nested intervals $B_n = [0, 1/n]$. Still $sum_n P(B_n) = sum_n 1/n = infinity$, yet $inter.big_(m=1)^infinity union.big_(n=m)^infinity B_n = {0}$ has probability zero! Dropping independence destroys the conclusion of Borel--Cantelli II.
  In the same spirit, taking $C_n$ independent with $P(C_n) = 1/n$ and $X_n = 1_(C_n)$ gives $X_n -> 0$ in probability while $P(X_n = 1 "i.o.") = 1$, producing an independent probabilistic analog of the typewriter sequence.
] <ps-u1-ex-bc-counter>

== Laws of Large Numbers, CLT, and Concentration <ps-u1-sec-limit>

Asymptotic limit laws determine where sample averages $overline(X)_n = S_n / n$ settle as $n -> infinity$, where $S_n = sum_(i=1)^n X_i$. Quantitative tail inequalities, by contrast, bound $P(abs(overline(X)_n - mu) >= epsilon)$ at every *finite* sample size $n$. We start with the two fundamental moment bounds, then derive the weak law directly from Chebyshev's inequality.

#theorem("Markov and Chebyshev inequalities")[
  If $Y >= 0$ is integrable and $t > 0$, then
  $ P(Y >= t) <= E[Y] / t quad "(Markov)." $
  If $X$ has finite mean $mu$ and variance $sigma^2$, then for every $t > 0$,
  $ P(abs(X - mu) >= t) <= sigma^2 / t^2 quad "(Chebyshev)." $
] <ps-u1-thm-markov>

#proof[
  For Markov's inequality, notice that pointwise on $Omega$,
  $ t 1_(Y >= t) <= Y, $
  because the left side equals $t <= Y$ when $Y >= t$ and $0 <= Y$ when $Y < t$. Integrating both sides and using monotonicity and linearity of expectation yields $t P(Y >= t) <= E[Y]$, so dividing by $t > 0$ gives the claim. For Chebyshev's inequality, apply Markov's inequality to the nonnegative integrable variable $Y = (X - mu)^2$ with threshold $t^2 > 0$, noting $E[Y] = sigma^2$ and ${abs(X - mu) >= t} = {(X - mu)^2 >= t^2}$.
]

#example("Comparing Markov and Chebyshev on a nonnegative variable")[
  Suppose $Y >= 0$ has mean $mu = 1$ and variance $sigma^2 = 1/4$. At threshold $t = 3$, Markov's inequality uses only the mean and gives $P(Y >= 3) <= 1/3$. Chebyshev's inequality uses the variance to control deviations from $1$ and gives $P(Y >= 3) <= P(abs(Y - 1) >= 2) <= (1/4) / 4 = 1/16$, a substantially sharper bound when the second moment is small.
] <ps-u1-ex-markov-chebyshev>

#theorem("Weak law for iid finite-variance variables")[
  If $X_i$ are i.i.d. real variables with $mu = E[X_1]$ finite and $sigma^2 = op("Var")(X_1) < infinity$, then for every $epsilon > 0$,
  $ P(abs(overline(X)_n - mu) >= epsilon) -> 0. $
] <ps-u1-thm-wlln>

#proof[
  Linearity gives $E[overline(X)_n] = (1/n) sum_(i=1)^n E[X_i] = mu$, and pairwise independence together with @ps-u1-prop-var-cov gives
  $ op("Var")(overline(X)_n) = 1 / n^2 sum_(i=1)^n op("Var")(X_i) = sigma^2 / n. $
  Applying Chebyshev's inequality (@ps-u1-thm-markov) to $overline(X)_n$ at threshold $t = epsilon > 0$ yields
  $ P(abs(overline(X)_n - mu) >= epsilon) <= sigma^2 / (n epsilon^2) -> 0 quad (n -> infinity). $
]

Notice why Chebyshev alone cannot prove almost-sure convergence: the bound $sum_(n=1)^infinity sigma^2 / (n epsilon^2)$ diverges logarithmically, so Borel--Cantelli I does not apply directly. Under a fourth-moment hypothesis $E[X_1^4] < infinity$, however, Borel--Cantelli I *does* immediately yield almost-sure convergence---showing why the general $L^1$ strong law below requires deeper truncation arguments.

#proposition("Fourth-moment strong law via Borel\u{2013}Cantelli")[
  If $X_1, X_2, dots$ are i.i.d. with $mu = E[X_1]$ and $E[X_1^4] < infinity$, then $overline(X)_n -> mu$ almost surely.
] <ps-u1-prop-fourth-moment-slln>

#proof[
  *Proof strategy.* Expand $E[(sum_(i=1)^n (X_i - mu))^4]$ using independence and $E[X_i - mu] = 0$, show the expectation is $O(n^2)$ so $E[(overline(X)_n - mu)^4] = O(n^(-2))$, and apply Markov's inequality with Borel--Cantelli I.

  Put $Y_i = X_i - mu$; then $E[Y_i] = 0$ and $kappa_4 := E[Y_1^4] < infinity$, $sigma^2 := E[Y_1^2] <= kappa_4^(1/2) < infinity$. Expanding $(sum_(i=1)^n Y_i)^4$, any term containing a single isolated factor $Y_i$ has expectation zero by independence since $E[Y_i] = 0$. The remaining nonzero terms have either four identical indices ($n$ terms, each $kappa_4$) or two pairs of identical indices ($3 n (n - 1)$ terms, each $sigma^4$). Hence
  $ E[(overline(X)_n - mu)^4] = (n kappa_4 + 3 n(n - 1) sigma^4) / n^4 <= (kappa_4 + 3 sigma^4) / n^2. $
  By Markov's inequality (@ps-u1-thm-markov) for any $epsilon > 0$,
  $ sum_(n=1)^infinity P(abs(overline(X)_n - mu) >= epsilon) <= sum_(n=1)^infinity (kappa_4 + 3 sigma^4) / (n^2 epsilon^4) < infinity. $
  Borel--Cantelli I (@ps-u1-thm-bc) yields $P(abs(overline(X)_n - mu) >= epsilon "i.o.") = 0$. Intersecting over $epsilon = 1/k$ ($k in NN_(>= 1)$) shows $overline(X)_n -> mu$ almost surely.
]

#theorem("Strong law of large numbers (iid form)")[
  If $X_i$ are i.i.d. real-valued and $E[abs(X_1)] < infinity$, then $overline(X)_n -> E[X_1]$ almost surely. Unlike the weak law above, no finite-variance hypothesis is required; both integrability and the i.i.d. hypothesis are needed for this form.
] <ps-u1-thm-slln>

#reference-note[
  The general $L^1$ strong law is stated, not proved. MIT OCW 18.600 covers introductory laws of large numbers; for the integrable i.i.d. almost-sure version (established via truncation and Etemadi's or Kolmogorov's theorem) and its measure-theoretic context, consult Billingsley, *Probability and Measure*, 3rd ed. (1995).
]

Whereas the laws of large numbers show that $overline(X)_n$ collapses to the deterministic constant $mu$, magnifying the residual $overline(X)_n - mu$ by $sqrt(n)$ reveals universal Gaussian fluctuations governed by the central limit theorem.

#theorem("Classical iid central limit theorem")[
  If $X_i$ are i.i.d. real variables with $E[X_1] = mu$ and $0 < op("Var")(X_1) = sigma^2 < infinity$, then
  $ sqrt(n) (overline(X)_n - mu) / sigma => "Normal"(0, 1). $
  The conclusion is convergence in distribution, not almost-sure or in-probability convergence to a fixed real random variable.
] <ps-u1-thm-clt>

#reference-note[
  The CLT is stated, not proved. MIT OCW 18.600 covers the introductory central limit theorem; Billingsley, *Probability and Measure*, 3rd ed. (1995), gives the full characteristic-function proof. The theorem above is the classical i.i.d. finite-positive-variance version; triangular-array and dependent versions require different assumptions.
]

#example("When the LLN or CLT hypotheses fail")[
  + *Cauchy trials violate $L^1$ integrability:* If $X_1, X_2, dots$ are i.i.d. standard Cauchy with density $(pi (1 + x^2))^(-1)$, then $E[abs(X_1)] = infinity$ and characteristic-function calculation shows that $overline(X)_n$ has the *exact* same Cauchy law as $X_1$ for every $n$---neither the weak law nor the strong law nor the CLT applies.
  + *Finite mean with infinite variance:* For a Pareto density $f(x) = alpha x^(-alpha - 1)$ on $[1, infinity)$ with $alpha = 3/2$, we have $E[X_1] = 3 < infinity$ so the strong law @ps-u1-thm-slln holds ($overline(X)_n -> 3$ a.s.), yet $E[X_1^2] = infinity$, so $sqrt(n)(overline(X)_n - 3)$ does not converge to a finite-variance normal law.
] <ps-u1-ex-heavy-tail>

Chebyshev's bound decays only as $O(1/n)$. When variables are bounded almost surely, the exponential Markov method (Chernoff bound) upgrades that $1/n$ polynomial decay to exponential decay $e^(-c n epsilon^2)$, proved cleanly through Hoeffding's lemma.

#lemma("Hoeffding's lemma")[
  If $Y$ is a real random variable with $E[Y] = 0$ and $a <= Y <= b$ almost surely ($a <= b$), then for every $lambda in RR$,
  $ E[e^(lambda Y)] <= exp(lambda^2 (b - a)^2 / 8). $
] <ps-u1-lem-hoeffding>

#proof[
  *Proof strategy.* Bound $e^(lambda y)$ above on $[a, b]$ by the secant line through the endpoints, take expectations using $E[Y] = 0$ to express the bound as $e^(phi(h))$, and apply Taylor's theorem with second-derivative bound $phi'' <= 1/4$.

  If $a = b$, then $Y = 0$ a.s. and both sides equal $1$. Assume $a < b$. Because $y |-> e^(lambda y)$ is convex, for every $y in [a, b]$ writing $y = ((b - y)/(b - a)) a + ((y - a)/(b - a)) b$ gives
  $ e^(lambda y) <= (b - y) / (b - a) e^(lambda a) + (y - a) / (b - a) e^(lambda b). $
  Taking expectations and substituting $E[Y] = 0$ yields
  $ E[e^(lambda Y)] <= (b e^(lambda a) - a e^(lambda b)) / (b - a) = e^(phi(h)), $
  where $h = lambda(b - a)$, $p = -a / (b - a) in [0, 1]$ (since $a <= E[Y] = 0 <= b$), and
  $ phi(h) = -p h + log(1 - p + p e^h). $
  Differentiating gives $phi(0) = 0$, $phi'(h) = -p + (p e^h) / (1 - p + p e^h)$ with $phi'(0) = 0$, and
  $ phi''(h) = (p (1 - p) e^h) / (1 - p + p e^h)^2. $
  Setting $u = 1 - p$ and $v = p e^h$, the elementary inequality $u v <= (u + v)^2 / 4$ gives $phi''(h) <= 1/4$ for all $h in RR$. By #part-ref(<ra-u03-thm-taylor>, [Taylor's theorem]), there exists $xi$ between $0$ and $h$ such that
  $ phi(h) = phi(0) + phi'(0) h + 1/2 phi''(xi) h^2 <= h^2 / 8 = lambda^2 (b - a)^2 / 8, $
  which proves $E[e^(lambda Y)] <= exp(lambda^2 (b - a)^2 / 8)$.
]

#theorem("Hoeffding's inequality")[
  Let $X_1, dots, X_n$ be independent with $a_i <= X_i <= b_i$ almost surely, and set
  $ D = sum_(i=1)^n (b_i - a_i)^2. $
  For every $t > 0$, if $D > 0$,
  $ P(sum_(i=1)^n (X_i - E[X_i]) >= t) <= exp(-2 t^2 / D), $
  and the same bound holds for the lower-tail event $P(sum_(i=1)^n (X_i - E[X_i]) <= -t)$, so the two-sided probability is at most $2 exp(-2 t^2 / D)$. If $D = 0$, every $X_i = a_i$ almost surely, so both tails are zero for every $t > 0$. If every range has length at most $1$ and $t = n epsilon$, then
  $ P(abs(overline(X)_n - E[overline(X)_n]) >= epsilon) <= 2 exp(-2 n epsilon^2). $
] <ps-u1-thm-hoeffding>

#proof[
  *Proof strategy.* Apply Markov's inequality to the exponential $exp(lambda sum_i (X_i - E[X_i]))$ for $lambda > 0$ (Chernoff's method), factor by independence, apply @ps-u1-lem-hoeffding to each centered term $Y_i = X_i - E[X_i]$, and minimize over $lambda > 0$.

  If $D = 0$, $a_i = b_i$ for every $i$, so $X_i = E[X_i]$ a.s. and the tail events have probability zero. Assume $D > 0$ and fix $t > 0$ and any $lambda > 0$. Since $x |-> e^(lambda x)$ is strictly increasing, applying Markov's inequality (@ps-u1-thm-markov) and independence (@ps-u1-prop-exp-identities) gives
  $
    P(sum_(i=1)^n (X_i - E[X_i]) >= t)
    #pdf-math-align <= e^(-lambda t) E[exp(lambda sum_(i=1)^n (X_i - E[X_i]))] #pdf-math-break
    #pdf-math-align = e^(-lambda t) product_(i=1)^n E[e^(lambda (X_i - E[X_i]))].
  $
  Each centered variable $Y_i = X_i - E[X_i]$ satisfies $a_i - E[X_i] <= Y_i <= b_i - E[X_i]$ a.s., an interval of width $b_i - a_i$, so @ps-u1-lem-hoeffding bounds the product by $exp(lambda^2 D / 8)$, giving
  $ P(sum_(i=1)^n (X_i - E[X_i]) >= t) <= exp(-lambda t + lambda^2 D / 8). $
  Evaluating at the minimizer $lambda = 4 t / D > 0$ makes the exponent $-2 t^2 / D$. Applying the same bound to $-X_i$ (which takes values in $[-b_i, -a_i]$ of equal width $b_i - a_i$) gives the identical lower-tail bound, and a union bound yields the two-sided inequality. When $b_i - a_i <= 1$ for every $i$, $D <= n$, so setting $t = n epsilon$ gives $2 exp(-2 n^2 epsilon^2 / D) <= 2 exp(-2 n epsilon^2)$.
]

#reference-note[
  See Hoeffding, "Probability inequalities for sums of bounded random variables" (1963) for the original formulation and extensions to sampling without replacement and martingales with bounded differences.
]

#example("A tail estimate for an average")[
  For i.i.d. Bernoulli$(p)$ observations, $op("Var")(overline(X)_n) = p(1 - p) / n$. Chebyshev gives $P(abs(overline(X)_n - p) >= epsilon) <= p(1 - p) / (n epsilon^2)$, while Hoeffding gives the distribution-free bound $2 e^(-2 n epsilon^2)$. Chebyshev decays only inversely in sample size $n$ (and can beat Hoeffding at small $n$ when $p$ is tiny), whereas Hoeffding uses only the range $[0, 1]$ and decays exponentially in $n epsilon^2$.
] <ps-u1-ex-tail>

== Real-Analysis Bridge <ps-u1-sec-analysis>

Every probabilistic construction in this chapter resolves the opening tension between uncountable outcomes and limiting stability by translating chance into measure and integration. Pushforward laws move calculations from an abstract sample space $Omega$ onto $(RR, cal(B)(RR))$; simple-function approximation and MCT establish LOTUS and product factorization; Radon--Nikodym and $L^2$ projection define conditional expectation without dividing by zero; and Borel--Cantelli, Chebyshev, and Chernoff bounds turn moment or boundedness assumptions into almost-sure convergence and exponential tail guarantees.

#key-idea[
  A probability statement is a normalized measure statement on $(Omega, cal(A), P)$. A distribution is a pushforward; an expectation is a Lebesgue integral against that pushforward; conditioning is a Radon--Nikodym derivative, and in $L^2(P)$ it is also an orthogonal projection. Limit theorems are never interchangeable: the weak law gives $L^2$-driven convergence in probability, the strong law gives $L^1$ almost-sure convergence, the CLT scales fluctuations in distribution, and Hoeffding delivers finite-sample exponential concentration for bounded independent sums.
]

This chapter exports the core probabilistic toolkit to the remainder of Part XI: Chapter 2 introduces time-indexed filtrations to build Markov chains, martingales, Brownian motion, and It#("\u{00F4}") stochastic differential equations, while Chapter 3 uses pushforward models, conditional expectations, convergence modes, and the CLT to analyze estimators, confidence intervals, and hypothesis tests.

== Exercises <ps-u1-sec-exercises>

#exercise("A three-point law")[
  Let $X$ take values $-1, 0, 2$ with probabilities $1/4, 1/2, 1/4$. Compute its distribution function, $E[X]$, $E[X^2]$, and $op("Var")(X)$. Verify LOTUS directly for $g(x) = x^2 + 1$.
] <ps-u1-ex-1>

#exercise("A pushforward and a joint law")[
  Let $U$ be uniform on $[0, 1]$, $X = U^2$, and $Y = 1_(U > 1/2)$. Find $F_(X)(x)$ for all real $x$, and compute $P(X <= 1/4, Y = 0)$. Explain why $X, Y$ are not independent.
] <ps-u1-ex-2>

#exercise("Conditional averaging")[
  Let $X$ be uniform on ${1, 2, 3, 4}$ and let $cal(G)$ record only whether $X$ is in ${1, 2}$ or ${3, 4}$. Find $E[X | cal(G)]$ and verify its integral identity on every event of $cal(G)$.
] <ps-u1-ex-3>

#exercise("Convergence modes")[
  Let $X_n = 1_([0, 1/n])$ on $([0, 1], cal(B), op("Leb"))$. Determine whether $X_n$ converges to zero a.s., in probability, in $L^1$, and in distribution. Give a reason for each answer.
] <ps-u1-ex-4>

#exercise("Borel\u{2013}Cantelli and harmonic events")[
  Suppose independent events satisfy $P(A_n) = 1/n$ for $n >= 1$. Prove that $A_n$ occurs infinitely often almost surely. Which hypothesis permits use of Borel--Cantelli II?
] <ps-u1-ex-5>

#exercise("Weak law with a quantitative rate")[
  Suppose $X_i$ are iid with mean $mu$ and variance $sigma^2 < infinity$. Derive an explicit upper bound for $P(abs(overline(X)_n - mu) >= epsilon)$, and state the mode in which the weak law concludes convergence.
] <ps-u1-ex-6>

#exercise("Hoeffding versus Chebyshev")[
  Let $X_i$ be independent Bernoulli$(p_i)$ variables. Give a Hoeffding bound for the event
  $ P(abs(sum_(i=1)^n (X_i - p_i)) >= t). $
  Also give a Chebyshev bound and state the variance used. Which bound has a better dependence on $t$ for fixed $n$?
] <ps-u1-ex-7>

== A Lean Check <ps-u1-sec-lean>

The Lean formalization below encodes a finite probability mass function on a `Fintype` via nonnegative weights summing to one, and proves nonnegativity and the upper bound one for every event probability `eventProbability`. Unlike the general measure-theoretic framework of @ps-u1-def-space over arbitrary sigma-algebras, this checked model uses finite sums (`Finset`) and therefore omits countable additivity and uncountable sample spaces.

#lean-source("/lean/ProbabilityStatistics/ProbabilitySpaces.lean", "ps-prob-finite")
#lean-snippet("/lean/ProbabilityStatistics/ProbabilitySpaces.lean", "ps-prob-finite")

== Further Reading <ps-u1-sec-reading>

MIT OpenCourseWare, *18.600 Probability and Random Variables*, Fall 2019, Scott Sheffield, official course materials at `https://ocw.mit.edu/courses/18-600-probability-and-random-variables-fall-2019/` (CC BY-NC-SA 4.0 per course-page footer). For deeper measure-theoretic foundations, Billingsley, *Probability and Measure*, 3rd ed. (1995). For martingale-oriented treatment of conditional expectation and convergence, Williams, *Probability with Martingales* (1991). These are reading recommendations; this chapter makes no unsupported page-specific attribution.

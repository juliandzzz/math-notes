#import "/notes/common/template.typ": (
  corollary,
  definition,
  example,
  exercise,
  key-idea,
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
#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/tables.typ": guide-table
#import "@preview/lilaq:0.6.0" as lq

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.05fr, 2.05fr, 1.2fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Stochastic Processes <ps-u2-unit>

Chapter 1 studies static random variables and independent repetitions, where every calculation sees the whole outcome at once. Yet real random phenomena unfold over time: a gambler decides whether to quit after each coin toss, arrivals hit a server in random bursts, and a diffusing particle jitters continuously. Immediately two obstructions appear that Chapter 1's static machinery cannot solve. First, when a gambler plays a fair game using a doubling-until-first-win rule, the stopping time is almost surely finite and yields a guaranteed positive payout---seeming to break fairness unless we rigorously classify which information is available at each time and what integrability keeps optional stopping valid. Second, a continuous diffusive trajectory oscillates so violently at fine scales that its squared increments over $[0, T]$ accumulate to $T$ rather than zero, causing ordinary pathwise Riemann--Stieltjes sums to depend on whether we sample left or right endpoints and adding an unexpected second-order correction to the chain rule.

Resolving both obstructions requires modeling information flow via filtrations, separating memoryless Markov dynamics from zero-drift martingales, and building a mean-square stochastic integral that preserves fairness while converting nonzero quadratic variation into a calculus of stochastic differential equations. Unless stated otherwise, all random variables are defined on one probability space $(Omega, cal(A), PP)$, and equalities of random variables are understood almost surely.

#prerequisites[
  - *Formal Part XI Chapter 1 Core:* Probability spaces (@ps-u1-def-space), pushforward laws and independence (@ps-u1-def-law, @ps-u1-def-independence), expectation and LOTUS (@ps-u1-def-expectation, @ps-u1-thm-lotus), convergence modes and Borel--Cantelli (@ps-u1-def-convergence, @ps-u1-thm-bc), and conditional expectation with its tower, pull-out, and projection properties (@ps-u1-def-condexp, @ps-u1-prop-condexp-calculus, @ps-u1-thm-projection).
  - *Formal Part IV, VI & VIII Core:* Eigenvalues and linear operators (#part-ref(<co3-def-eigenvalue>, [Part IV linear operators])); $L^p$ completeness (#part-ref(<ra-u07-thm-riesz-fischer>, [Riesz--Fischer])), monotone and dominated convergence (#part-ref(<ra-u06-thm-mct>, [MCT]), #part-ref(<ra-u06-thm-dct>, [DCT])), Taylor's theorem and multivariable chain rule (#part-ref(<ra-u03-thm-taylor>, [Taylor's theorem]), #part-ref(<ra-u03-sec-multivariable>, [multivariable differentiation])); and Gr#("\u{00F6}")nwall's inequality (#part-ref(<de-ode-gronwall>, [Part VIII ODE toolkit])).
  - *Informal intuition (for motivation only):* Coin-tossing betting strategies, discrete queue arrivals, and particle trajectories motivate the definitions and examples and are never used inside Core proofs.
]

#reading-guide((
  (
    [Discrete-time Markov chains and stationary laws],
    [MIT OCW 18.445 (*Introduction to Stochastic Processes*, Spring 2015), Lectures 1--2],
    [@ps-u2-sec-markov],
  ),
  (
    [Poisson processes and arrival times],
    [MIT OCW 18.445, Lecture 20],
    [@ps-u2-sec-poisson],
  ),
  (
    [Finite-state continuous-time chains and generators],
    [MIT OCW 18.445, Lectures 21--24],
    [@ps-u2-sec-ctmc],
  ),
  (
    [Filtrations, conditional expectation, and martingales],
    [MIT OCW 18.445, Lectures 15--18; Williams, *Probability with Martingales* (1991)],
    [@ps-u2-sec-filtration, @ps-u2-sec-martingale],
  ),
  (
    [Brownian motion, It#("\u{00F4}") integrals, and SDEs],
    [MIT OCW *Stochastic Calculus*, Lectures 24--25; S#("\u{00E4}")rkk#("\u{00E4}") & Solin, *Applied Stochastic Differential Equations*, Chs. 3--5],
    [@ps-u2-sec-sde, @ps-u2-sec-sde-existence],
  ),
))

== Information growing in time <ps-u2-sec-filtration>

To forbid a stochastic process or betting strategy from peeking into future randomness, we attach to each instant $t$ the sub-sigma-algebra of events already decided by time $t$.

#recall("Conditional expectation and generated sigma-algebras")[
  By @ps-u1-def-condexp and @ps-u1-prop-condexp-calculus, for any sub-sigma-algebra $cal(G) subset.eq cal(A)$ and $X in L^1(PP)$, $EE[X | cal(G)]$ is the unique $cal(G)$-measurable average matching integrals over every $G in cal(G)$; when $cal(G) subset.eq cal(H)$, the tower rule gives $EE[EE[X | cal(H)] | cal(G)] = EE[X | cal(G)]$. For a random variable $X$, $sigma(X)$ denotes the smallest sigma-algebra making $X$ measurable.
]

#definition("Filtered probability space")[
  A *filtration* on $(Omega, cal(A), PP)$ is an increasing family $(FF_t)_(t in T)$ of sub-$sigma$-algebras of $cal(A)$:
  $
    forall t in T, &quad FF_t "is a sub-"sigma"-algebra of" cal(A), \
    forall s, t in T, &quad (s <= t ==> FF_s subset.eq FF_t).
  $
  The tuple $(Omega, cal(A), (FF_t), PP)$ is a *filtered probability space*, recording the events observable by time $t$. In continuous time, $T = [0, infinity)$ is standard; in discrete time, $T = NN$.
] <ps-u2-def-filtered-space>

A filtration is *complete* if every subset of every $PP$-null set in $cal(A)$ belongs to every $FF_t$, and *right-continuous* if $FF_t = inter.big_(s > t) FF_s$; together these are the *usual conditions*. Completeness keeps almost-sure limits of adapted processes (such as Picard iterates below) adapted. For a right-continuous adapted real process, the first entrance time $tau$ into an open set is a stopping time under a right-continuous filtration: ${tau < t}$ can be checked at rational times less than $t$, and ${tau <= t} = inter.big_(n>=1) {tau < t + 1/n}$. Neither usual condition holds automatically.

#example("Natural filtration of two coin flips")[
  Let $Omega = {H H, H T, T H, T T}$ carry uniform probability $1/4$ per outcome, and let $xi_k$ denote the $k$th flip ($+1$ for $H$, $-1$ for $T$). The natural filtration $FF_n = sigma(xi_1, dots, xi_n)$ grows strictly in time:
  - $FF_0 = {emptyset, Omega}$ (nothing observed yet; only constants are $FF_0$-measurable);
  - $FF_1 = {emptyset, {H H, H T}, {T H, T T}, Omega}$ (only the first flip is known);
  - $FF_2 = 2^Omega$ (both flips are known).
  Thus $X_1 = xi_1$ is $FF_1$-measurable, whereas $Y_1 = xi_2$ is *not* $FF_1$-measurable because $Y_1$ looks one step into the future.
] <ps-u2-ex-coin-filtration>

In continuous time, knowing that $H_t$ is $FF_t$-measurable at each fixed $t$ does not by itself make $(t, omega) |-> H_(t)(omega)$ jointly measurable---and for stochastic integration we must prevent the integrand from anticipating increments $(W_(t_(k+1)) - W_(t_k))$ across $(t_k, t_(k+1)]$.

#definition("Adaptation and measurability in time")[
  A process $X = (X_t)_(t in T)$ is *adapted* if $X_t$ is $FF_t$-measurable for each $t in T$. For a jointly measurable process $H : [0, T] times Omega -> RR$, *progressive measurability* means that for each $t in [0, T]$, the restriction to $[0, t] times Omega$ is $frak(B)([0, t]) times.o FF_t$-measurable. The *predictable $sigma$-algebra* $cal(P)$ is generated by left-continuous adapted processes, and a process is *predictable* if it is $cal(P)$-measurable:
  $
    X "adapted" &<=> forall t in T, quad X_t "is" FF_t"-measurable", \
    H "progressive" &<=> forall t in [0, T], \
    &quad H|_([0, t] times Omega) "is" frak(B)([0, t]) times.o FF_t"-measurable", \
    cal(P) &:= sigma({H : [0, T] times Omega -> RR : \
    &quad H "is left-continuous and adapted"}).
  $
  Predictable processes are progressive under the usual conditions, while every continuous adapted process is predictable. Adaptation alone is not enough for an It#("\u{00F4}") integrand: a suitable joint measurability condition is needed.
] <ps-u2-def-measurability>

Notice why left-continuous adapted step processes $H_s = xi_k 1_((t_k, t_(k+1)]](s)$ with $xi_k$ $FF_(t_k)$-measurable are predictable: on the open-left interval $(t_k, t_(k+1)]$, the coefficient $xi_k$ is already determined at the left endpoint $t_k$, strictly before the Brownian increment across $(t_k, t_(k+1)]$ unfolds.

== Discrete-time Markov chains <ps-u2-sec-markov>

The simplest temporal dependence is memorylessness: conditional on the full past through time $n$, the law of the next state at time $n + 1$ depends solely on the current state $X_n$.

#definition("Markov property and transition kernel")[
  Let $(X_n)_(n in NN)$ take values in a countable state space $S$, and let $(FF_n)_(n in NN)$ be a filtration to which $(X_n)$ is adapted (for example $FF_n = sigma(X_0, dots, X_n)$). In the time-homogeneous case, $(X_n)$ is a *Markov chain* with transition kernel $P : S times S -> [0, 1]$ if
  $
    forall n in NN, forall j in S, &quad PP(X_(n+1) = j | FF_n) = P(X_n, j) quad "a.s.", \
    forall i, j in S, &quad P(i, j) >= 0 quad "and" quad sum_(k in S) P(i, k) = 1.
  $
  (In the time-inhomogeneous case, the one-step kernel $P_n$ may depend on $n$.) Its $m$-step iterates satisfy the Chapman--Kolmogorov identity
  $ forall n, m in NN, forall i, j in S, quad P^(n+m)(i, j) = sum_(k in S) P^(n)(i, k) P^(m)(k, j). $
] <ps-u2-def-markov>

Viewing a probability distribution $mu$ on $S$ as a row vector $(mu(i))_(i in S)$, one step of the chain advances $mu$ by right-multiplication to $mu P$, where $(mu P)(j) = sum_(i in S) mu(i) P(i, j)$. A distribution $mu$ is *stationary* (or *invariant*) if $mu P = mu$, which is the fixed-point condition for marginal distribution evolution.

#theorem("A stationary initial law remains stationary")[
  For a time-homogeneous countable-state chain, if $X_0 tilde.op mu$ and $mu P = mu$, then $X_n tilde.op mu$ for every $n >= 0$.
] <ps-u2-thm-stationary-chain>

#proof[
  We argue by induction on $n >= 0$. The base case $n = 0$ holds by hypothesis. Suppose $X_n tilde.op mu$, so $PP(X_n = i) = mu(i)$ for all $i in S$. Since $1_(X_(n+1) = j) = sum_(i in S) 1_(X_n = i) 1_(X_(n+1) = j)$, nonnegativity allows #part-ref(<ra-u06-thm-tonelli>, [Tonelli's theorem]) to interchange summation and expectation; applying total expectation (@ps-u1-prop-condexp-calculus) and pulling out $1_(X_n = i) in FF_n$ gives
  $
    PP(X_(n+1) = j)
    &= sum_(i in S) EE[1_(X_n = i) PP(X_(n+1) = j | FF_n)] \
    &= sum_(i in S) EE[1_(X_n = i) P(X_n, j)] = sum_(i in S) mu(i) P(i, j).
  $
  Because $mu P = mu$, this sum equals $mu(j)$, completing the induction.
]

#example("A two-state chain and explicit n-step matrix")[
  On $S = {0, 1}$ take
  $ P = mat(1 - a, a; b, 1 - b), quad a, b in [0, 1], quad a + b > 0. $
  Solving $mu P = mu$ with $mu(0) + mu(1) = 1$ gives $mu(0) = b / (a + b)$ and $mu(1) = a / (a + b)$. Moreover, $P$ has eigenvalues $1$ and $lambda = 1 - a - b$, and direct matrix algebra gives
  $ P^n = mat(b/(a+b), a/(a+b); b/(a+b), a/(a+b)) + (1 - a - b)^n / (a + b) mat(a, -a; -b, b). $
  When $0 < a + b < 2$, $abs(1 - a - b) < 1$ so $P^(n)(i, j) -> mu(j)$ exponentially fast from every starting state. For $a = b = 1/4$, the stationary law is uniform $(1/2, 1/2)$. By contrast, if $a = b = 0$, $P = I$ has absorbing states and *every* distribution on ${0, 1}$ is stationary, showing that without irreducibility a stationary law need not be unique. Reducibility alone does not rule out uniqueness: if $a = 1$ and $b = 0$, the unique stationary law is the point mass at $1$.
] <ps-u2-ex-twostate>

To extend convergence from two states to general finite Markov chains, we formalize the two hypotheses seen in @ps-u2-ex-twostate: every state must be reachable from every other (*irreducibility*), and return times must not be trapped in deterministic cycles (*aperiodicity*).

#definition("Irreducibility and aperiodicity")[
  A Markov chain on a countable state space $S$ is *irreducible* if every state can reach every other in finitely many steps, and a state $i in S$ is *aperiodic* if its return times have greatest common divisor $1$:
  $
    P "irreducible" &<=> forall i, j in S, exists n >= 1, quad P^(n)(i, j) > 0, \
    d(i) &:= gcd{n >= 1 : P^(n)(i, i) > 0}, \
    i "aperiodic" &<=> d(i) = 1,
  $
  with $d(i) = infinity$ if no $n >= 1$ satisfies $P^(n)(i, i) > 0$. An irreducible chain is *aperiodic* if every (equivalently, some) state $i in S$ has $d(i) = 1$.
] <ps-u2-def-chain-classification>

#theorem("Finite irreducible Markov-chain convergence")[
  For a transition matrix $P$ on a finite state space, irreducibility implies a unique stationary distribution $pi$ with $pi(j) > 0$ for every state. If $P$ is also aperiodic, then for every pair of states $i, j$,
  $ lim_(n -> infinity) P^(n)(i, j) = pi(j). $
] <ps-u2-thm-finite-chain-conv>

#proof-sketch[
  By the Perron--Frobenius theorem for finite irreducible nonnegative matrices, $1$ is a simple eigenvalue of $P$ with a strictly positive left eigenvector $pi$ (normalized to sum to $1$). Aperiodicity forces every other eigenvalue $lambda$ of $P$ to satisfy $abs(lambda) < 1$, so expanding $P^n$ along its spectral / Jordan decomposition (or using a coupling argument on the product chain) makes $P^n$ converge to the rank-one matrix whose rows equal $pi$. The full Perron--Frobenius and coupling proofs are omitted; see MIT OCW 18.445, Lectures 1--2.
]

#example("Periodicity prevents convergence")[
  Setting $a = b = 1$ in @ps-u2-ex-twostate yields the irreducible matrix $P = mat(0, 1; 1, 0)$, which has unique stationary distribution $pi = (1/2, 1/2)$ and period $d(0) = d(1) = 2$ (eigenvalues $1$ and $-1$). Then $P^(2n) = I$ and $P^(2n+1) = P$, so $P^(n)(0, 0)$ alternates between $1$ and $0$ and never converges. The absorbing case $a = b = 0$ in @ps-u2-ex-twostate shows the complementary failure: without irreducibility, stationary distributions need not be unique.
] <ps-u2-ex-period-two>

The Lean companion below formalizes the symmetric two-state chain $P = ((3/4, 1/4), (1/4, 3/4))$ over `Fin 2` with rational entries `Rat`, proving row normalization (`twoStateTransition_row_sum`) and invariance of the uniform distribution (`twoStateTransition_stationary`). Unlike the real-valued general convergence theorem @ps-u2-thm-finite-chain-conv, this finite rational check is decided exhaustively by `fin_cases` and `norm_num`.

#lean-snippet("/lean/ProbabilityStatistics/StochasticProcesses.lean", "ps-markov-finite")

== Poisson processes <ps-u2-sec-poisson>

In discrete time, jumps happen on integer steps $n = 1, 2, dots$; in continuous time, events such as radioactive decays or packet arrivals occur at random real instants. Modeling memoryless continuous-time arrivals starts with the Poisson process.

#definition("Poisson process")[
  A right-continuous, nondecreasing, integer-valued counting process $(N_t)_(t >= 0)$ of rate $lambda > 0$ is a *Poisson process* if $N_0 = 0$, increments over disjoint intervals are mutually independent, and $N_t - N_s$ has Poisson distribution with parameter $lambda(t - s)$ for $0 <= s < t$:
  $
    &N_0 = 0, \
    &forall m >= 1, forall 0 <= t_0 < t_1 < dots.c < t_m, \
    &quad N_(t_1) - N_(t_0), dots, N_(t_m) - N_(t_(m-1)) "are mutually independent", \
    &forall 0 <= s < t, forall k in NN, \
    &quad PP(N_t - N_s = k) = e^(-lambda(t - s)) (lambda(t - s))^k / k!.
  $
  In particular, $PP(N_t = k) = e^(-lambda t) (lambda t)^k / k!$, and $EE[N_t] = op("Var")(N_t) = lambda t$.
] <ps-u2-def-poisson>

Independent increments immediately imply the Markov property with respect to $FF_s = sigma(N_u : u <= s)$: because $N_t - N_s$ is independent of $FF_s$, the conditional law of $N_t = N_s + (N_t - N_s)$ given $FF_s$ depends only on $N_s$. Expanding the Poisson formula as $h arrow.b 0$ gives
$
  PP(N_(t+h) - N_t = 1) = lambda h e^(-lambda h) = lambda h + o(h), quad #pdf-math-break
  PP(N_(t+h) - N_t >= 2) = 1 - e^(-lambda h)(1 + lambda h) = o(h).
$
These infinitesimal rates follow from the definition and characterize Poisson arrivals once independent stationary increments are also assumed.

#example("First arrival and memorylessness")[
  Let $T_1 = inf{t >= 0 : N_t >= 1}$ be the first arrival time. Since $N_t$ is nondecreasing, $T_1 > t$ holds if and only if $N_t = 0$, so
  $ PP(T_1 > t) = PP(N_t = 0) = e^(-lambda t), quad t >= 0. $
  Hence $T_1 tilde.op "Exponential"(lambda)$ with mean $1/lambda$. Moreover, for any $s, t >= 0$,
  $ PP(T_1 > s + t | T_1 > s) = e^(-lambda(s + t)) / e^(-lambda s) = e^(-lambda t) = PP(T_1 > t), $
  exhibiting the *memoryless property* of exponential waiting times. At rate $lambda = 2$ and $t = 1$, the probability of no arrival is $e^(-2)$.
] <ps-u2-ex-arrival>

Tracking the $k$th arrival time $T_k = inf{t >= 0 : N_t >= k}$ links the discrete Poisson counts directly to the continuous Gamma family.

#proposition("Gamma distribution of arrival times")[
  For every integer $k >= 1$, the $k$th arrival time $T_k = inf{t >= 0 : N_t >= k}$ of a rate-$lambda$ Poisson process has the $"Gamma"(k, lambda)$ density
  $ f_(T_k)(t) = (lambda^k t^(k-1) e^(-lambda t)) / (k - 1)! quad (t > 0). $
] <ps-u2-prop-gamma-arrivals>

#proof[
  For $t > 0$, the event ${T_k <= t}$ coincides with ${N_t >= k}$, so
  $ F_(T_k)(t) = PP(N_t >= k) = 1 - sum_(j=0)^(k-1) e^(-lambda t) (lambda t)^j / j!. $
  Differentiating with respect to $t > 0$ via the product rule gives a telescoping sum:
  $
    f_(T_k)(t)
    &= sum_(j=0)^(k-1) lambda e^(-lambda t) (lambda t)^j / j! - sum_(j=1)^(k-1) lambda e^(-lambda t) (lambda t)^(j-1) / (j - 1)! \
    &= (lambda^k t^(k-1) e^(-lambda t)) / (k - 1)!.
  $
  For $t <= 0$, $F_(T_k)(t) = 0$.
]

Equivalently, the inter-arrival gaps $T_1, T_2 - T_1, dots$ are independent exponential random variables of rate $lambda$ (cited; see MIT OCW 18.445, Lecture 20).

== Finite-state continuous-time chains <ps-u2-sec-ctmc>

Combining discrete state transitions with exponential holding times produces continuous-time Markov chains, whose finite-state dynamics are driven by a single rate matrix called the generator.

#definition("Generator and transition semigroup")[
  A time-homogeneous continuous-time Markov chain on a finite state space $S$ has transition matrices $(P_t)_(t >= 0)$ satisfying the semigroup and stochastic-matrix axioms:
  $
    P_0 = I, quad &forall s, t >= 0, quad P_(s+t) = P_s P_t, \
    &forall t >= 0, forall i, j in S, quad P_(t)(i, j) >= 0 quad "and" quad sum_(k in S) P_(t)(i, k) = 1.
  $
  Its *generator* is
  $ Q = lim_(h arrow.b 0) (P_h - I) / h, $
  when this limit exists entrywise. Then $q_(i j) >= 0$ for $i != j$ and $q_(i i) = -sum_(j != i) q_(i j)$; the backward equation is $frac(dif P_t, dif t) = Q P_t$, and the forward equation is $frac(dif P_t, dif t) = P_t Q$, giving $P_t = e^(t Q)$.
] <ps-u2-def-generator>

Why do both matrix ODEs follow from the semigroup property? Writing $(P_(t+h) - P_t) / h = ((P_h - I) / h) P_t = P_t ((P_h - I) / h)$ and letting $h arrow.b 0$ yields $frac(dif P_t, dif t) = Q P_t = P_t Q$, whose unique solution with $P_0 = I$ is the matrix exponential $P_t = e^(t Q) = sum_(k=0)^infinity (t^k / k!) Q^k$. Likewise, a distribution row vector $pi$ satisfies $pi P_t = pi$ for all $t >= 0$ if and only if $pi Q = 0$: differentiating $pi P_t = pi$ at $t = 0$ proves necessity, while $pi Q^k = 0$ for all $k >= 1$ implies $pi e^(t Q) = pi$ term by term. Intuitively, a state with exit rate $-q_(i i) > 0$ holds for an exponential time of rate $-q_(i i)$ and jumps to $j != i$ with probability $q_(i j) / (-q_(i i))$ (path construction and jump-chain equivalence are cited from MIT OCW 18.445, Lectures 21--24).

#example("Two-state continuous-time chain and explicit exponential")[
  Set
  $ Q = mat(-alpha, alpha; beta, -beta), quad alpha, beta > 0. $
  Solving $pi Q = 0$ with $pi(0) + pi(1) = 1$ yields $pi = (beta / (alpha + beta), alpha / (alpha + beta))$. Moreover, direct multiplication gives $Q^2 = -(alpha + beta) Q$, hence $Q^k = (-(alpha + beta))^(k-1) Q$ for $k >= 1$. Summing the matrix exponential $P_t = I + sum_(k=1)^infinity (t^k / k!) Q^k$ yields
  $
    P_t
    &= I + (1 - e^(-(alpha + beta) t)) / (alpha + beta) Q \
    &= 1 / (alpha + beta) mat(beta + alpha e^(-(alpha+beta)t), alpha - alpha e^(-(alpha+beta)t); beta - beta e^(-(alpha+beta)t), alpha + beta e^(-(alpha+beta)t)).
  $
  From state $0$ the holding time is exponential of rate $alpha$; from state $1$ it has rate $beta$; and as $t -> infinity$, $P_t$ converges exponentially at rate $alpha + beta$ to the rank-one matrix with rows $pi$.
] <ps-u2-ex-ctmc>

#theorem("Finite irreducible CTMC convergence")[
  For a generator $Q$ of a finite irreducible continuous-time chain, there is a unique stationary distribution $pi$ satisfying $pi Q = 0$. Its transition matrices $P_t = e^(t Q)$ satisfy
  $ lim_(t -> infinity) P_(t)(i, j) = pi(j). $
] <ps-u2-thm-ctmc-conv>

#proof-sketch[
  Choose $epsilon > 0$ small enough that $I + epsilon Q$ has nonnegative entries (since $q_(i i) = -sum_(j != i) q_(i j)$ is bounded below) and strictly positive diagonal entries $1 + epsilon q_(i i) > 0$. Irreducibility of $Q$ makes the stochastic matrix $P_epsilon^* = I + epsilon Q$ irreducible and aperiodic (positive diagonal prevents periodicity). By @ps-u2-thm-finite-chain-conv, $P_epsilon^*$ has a unique stationary distribution $pi$ (so $pi Q = 0$), $1$ is a simple eigenvalue of $P_epsilon^*$, and every other eigenvalue $mu$ satisfies $abs(mu) < 1$. Therefore $0$ is a simple eigenvalue of $Q$ and every other eigenvalue $lambda = (mu - 1)/epsilon$ has strictly negative real part $op("Re")(lambda) < 0$, forcing $e^(t Q)$ to converge to the projection onto the stationary eigenspace. Full Jordan/spectral details are omitted; see MIT OCW 18.445, Lectures 21--24.
]

Notice the stark contrast with discrete time (@ps-u2-ex-period-two): continuous holding times destroy deterministic parity cycles, so finite irreducible continuous-time chains *never* need an aperiodicity hypothesis.

== Martingales and stopping <ps-u2-sec-martingale>

Whereas Markov chains constrain future transitions given the present, a martingale constrains the *expected increment* given the past: in a fair game, knowing the entire history up to step $n$ leaves your expected fortune tomorrow equal to your fortune today.

#definition("Martingale, supermartingale, stopping time")[
  An adapted process $(M_n)_(n in NN)$ is an integrable *martingale* if each $M_n$ is integrable and satisfies the conditional zero-drift property:
  $
    (M_n) "is a martingale" &<=> forall n in NN, quad (M_n "is" FF_n"-measurable", \
    &quad EE[abs(M_n)] < infinity, quad "and" quad EE[M_(n+1) | FF_n] = M_n "a.s.").
  $
  A *supermartingale* replaces the conditional equality by $<=$; a *submartingale* by $>=$. A random time $tau$ taking values in $NN union {infinity}$ (or $[0, infinity]$ in continuous time) is a *stopping time* if
  $
    forall n in NN, &quad {tau <= n} in FF_n quad ("discrete"), \
    forall t in [0, infinity), &quad {tau <= t} in FF_t quad ("continuous").
  $
] <ps-u2-def-martingale>

Unpacking the condition ${tau <= n} in FF_n$: you must be able to decide at time $n$, using only information observed up through time $n$, whether to stop at or before $n$. By complementation, ${tau > n} in FF_n$, and ${tau = n} = {tau <= n} \ {tau <= n - 1} in FF_n$. First hitting times such as $tau_1 = inf{n >= 0 : M_n >= 1}$ are stopping times because ${tau_1 <= n} = union.big_(k=0)^n {M_k >= 1} in FF_n$. By contrast, the *last* visit time $L = max{n <= N : M_n = 0}$ is generally *not* a stopping time: deciding whether $L <= 2$ requires inspecting $M_3, dots, M_N$ in the future.

#example("Fair random walk, compensated square, and the doubling trap")[
  Let $xi_1, xi_2, dots$ be independent symmetric variables with $PP(xi_k = +1) = PP(xi_k = -1) = 1/2$, $FF_n = sigma(xi_1, dots, xi_n)$, and $S_n = sum_(k=1)^n xi_k$ ($S_0 = 0$).
  + *Fair walk and quadratic martingale:* Because $xi_(n+1)$ is independent of $FF_n$ with mean $0$ and variance $1$, $EE[S_(n+1) - S_n | FF_n] = EE[xi_(n+1)] = 0$, so $S_n$ is a martingale. Likewise, $S_(n+1)^2 - S_n^2 = 2 S_n xi_(n+1) + xi_(n+1)^2$, so $EE[S_(n+1)^2 - (n + 1) | FF_n] = S_n^2 - n$, showing $S_n^2 - n$ is also a martingale.
  + *The doubling strategy counterexample:* Bet $2^(k-1)$ on round $k$ until the first heads ($xi_k = +1$); let $tau = inf{k >= 1 : xi_k = +1}$ and let $M_n$ be cumulative winnings ($M_0 = 0$). Then $M_(n+1) - M_n = 2^n 1_(tau > n) xi_(n+1)$ has conditional mean zero (since ${tau > n} in FF_n$), so $(M_n)$ is a genuine martingale with $EE[M_n] = 0$ for all $n$. Furthermore $PP(tau < infinity) = 1$ since $PP(tau > n) = 2^(-n) -> 0$. Yet at time $tau$, all prior losses $-(1 + 2 + dots.c + 2^(tau - 2)) = -(2^(tau - 1) - 1)$ are recouped plus $2^(tau - 1)$, giving $M_tau = 1$ *almost surely*, so $EE[M_tau] = 1 != 0 = EE[M_0]$.
] <ps-u2-ex-doubling-trap>

Why did optional stopping fail in the doubling game even though $PP(tau < infinity) = 1$? Because $tau$ is unbounded and the stopped fortunes $(M_(n and tau))$ can suffer arbitrarily catastrophic temporary losses before winning. As soon as $tau$ is bounded by a deterministic ceiling $N$, no catastrophe can hide beyond the horizon.

#theorem("Optional stopping at a bounded discrete stopping time")[
   If $(M_n)$ is an integrable martingale and $tau$ is a stopping time satisfying $tau <= N$ almost surely for a deterministic finite $N$, then
  $ EE[M_tau] = EE[M_0]. $
] <ps-u2-thm-ost-bounded>

#proof[
  *Proof strategy.* Write the stopped value $M_(N and tau)$ as $M_0$ plus a finite telescoping sum of increments $1_(tau > n)(M_(n+1) - M_n)$, verify integrability, and show each stopped increment has expectation zero because ${tau > n} in FF_n$.

  Consider the stopped process $M_n^tau := M_(n and tau)$. Note that $M_n^tau$ is $FF_n$-measurable and integrable because
  $ abs(M_(n and tau)) <= sum_(k=0)^n abs(M_k) in L^1(PP). $
  Because $tau <= N$ almost surely, $M_tau = M_(N and tau)$ a.s. and we may decompose
  $ M_(N and tau) = M_0 + sum_(n=0)^(N-1) 1_(tau > n) (M_(n+1) - M_n). $
  Since $tau$ is a stopping time, ${tau > n} = {tau <= n}^c in FF_n$, so $1_(tau > n)$ is bounded and $FF_n$-measurable. Using the pull-out property (@ps-u1-prop-condexp-calculus) and the martingale identity $EE[M_(n+1) - M_n | FF_n] = 0$,
  $
    EE[1_(tau > n)(M_(n+1) - M_n)]
    &= EE[EE[1_(tau > n)(M_(n+1) - M_n) | FF_n]] \
    &= EE[1_(tau > n) EE[M_(n+1) - M_n | FF_n]] = 0.
  $
  Summing over $n = 0, dots, N - 1$ gives $EE[M_tau] = EE[M_(N and tau)] = EE[M_0]$.
]

#example("A fair bet stopped at a fixed horizon")[
  Let $S_n$ be the simple symmetric random walk of @ps-u2-ex-doubling-trap and let $tau <= N$ be any bounded stopping time. Applying @ps-u2-thm-ost-bounded to both martingales $S_n$ and $S_n^2 - n$ gives $EE[S_tau] = 0$ and $EE[S_tau^2 - tau] = 0$, i.e., Wald's second identity $EE[S_tau^2] = EE[tau]$. Notice that for the unbounded doubling game of @ps-u2-ex-doubling-trap, $M_(n and tau)$ equals $+1$ with probability $1 - 2^(-n)$ and $-(2^n - 1)$ with probability $2^(-n)$, so $EE[M_(n and tau)] = 0$ at every finite cap $n$, yet $EE[abs(M_(n and tau))] = 2(1 - 2^(-n)) -> 2$ as mass escapes into extreme negative excursions.
] <ps-u2-ex-bounded-stop>

To pass from $EE[M_(n and tau)] = EE[M_0]$ at finite horizons $n$ to $EE[M_tau] = EE[M_0]$ at an unbounded stopping time $tau < infinity$ a.s., a sufficient condition is *uniform integrability*: it prevents probability mass from hiding arbitrarily large values in the tails and gives $L^1$ convergence of the stopped values.

#definition("Uniform integrability")[
  A family of random variables $(Y_i)_(i in I)$ on $(Omega, cal(A), PP)$ is *uniformly integrable* (UI) if its tail expectations vanish uniformly across $i in I$:
  $
    (Y_i)_(i in I) "is UI" &<=> lim_(K -> infinity) sup_(i in I) EE[abs(Y_i) 1_(abs(Y_i) > K)] = 0 \
    &<=> forall epsilon > 0, exists K > 0, forall i in I, \
    &quad EE[abs(Y_i) 1_(abs(Y_i) > K)] < epsilon.
  $
  In particular, any family dominated by an integrable variable ($abs(Y_i) <= Z$ with $EE[Z] < infinity$), or any $L^p$-bounded family with $p > 1$ ($sup_i EE[abs(Y_i)^p] < infinity$), is uniformly integrable.
] <ps-u2-def-ui>

#theorem("Optional stopping under uniform integrability")[
  Let $(M_n)$ be an integrable martingale and let $tau$ be a stopping time with $PP(tau < infinity) = 1$. If the stopped family $(M_(n and tau))_(n >= 0)$ is uniformly integrable, then $M_tau in L^1(PP)$ and
  $ EE[M_tau] = EE[M_0]. $
] <ps-u2-thm-ost-ui>

#proof[
  *Proof strategy.* Fix each finite horizon $n$ to obtain $EE[M_(n and tau)] = EE[M_0]$ by @ps-u2-thm-ost-bounded, prove $M_tau in L^1(PP)$ via Fatou's lemma, and use uniform integrability plus dominated convergence on truncated variables to upgrade a.s. convergence $M_(n and tau) -> M_tau$ to $L^1$ convergence.

  For each $n in NN$, the truncated time $n and tau <= n$ is a bounded stopping time, so @ps-u2-thm-ost-bounded gives $EE[M_(n and tau)] = EE[M_0]$. Because $PP(tau < infinity) = 1$, $M_(n and tau) -> M_tau$ almost surely as $n -> infinity$. Uniform integrability guarantees $C := sup_(n >= 0) EE[abs(M_(n and tau))] < infinity$ (choose $K$ so tail expectation is at most $1$; then $EE[abs(Y_i)] <= K + 1$), so #part-ref(<ra-u06-thm-fatou>, [Fatou's lemma]) yields $EE[abs(M_tau)] <= liminf_n EE[abs(M_(n and tau))] <= C < infinity$.

  Now let $epsilon > 0$. Because $M_tau in L^1(PP)$ and $(M_(n and tau))$ is uniformly integrable, choose $K > 0$ large enough that both $EE[abs(M_tau) 1_(abs(M_tau) > K)] < epsilon$ and $sup_(n >= 0) EE[abs(M_(n and tau)) 1_(abs(M_(n and tau)) > K)] < epsilon$. Define the bounded truncation $phi_(K)(x) := max(-K, min(x, K))$. Since $abs(x - phi_(K)(x)) <= abs(x) 1_(abs(x) > K)$, the triangle inequality gives
  $ EE[abs(M_(n and tau) - M_tau)] <= EE[abs(phi_(K)(M_(n and tau)) - phi_(K)(M_tau))] + 2 epsilon. $
  Because $abs(phi_(K)(M_(n and tau)) - phi_(K)(M_tau)) <= 2 K$ and converges to $0$ almost surely, #part-ref(<ra-u06-thm-dct>, [dominated convergence]) makes the first term $< epsilon$ for all sufficiently large $n$. Thus $EE[abs(M_(n and tau) - M_tau)] -> 0$, and therefore
  $ EE[M_tau] = lim_(n -> infinity) EE[M_(n and tau)] = EE[M_0]. $
]

Notice what goes wrong in the doubling trap (@ps-u2-ex-doubling-trap): for every $K > 0$, choosing $n$ with $2^n - 1 > K$ gives $EE[abs(M_(n and tau)) 1_(abs(M_(n and tau)) > K)] >= (2^n - 1) 2^(-n) -> 1 != 0$, so uniform integrability fails and Vitali/$L^1$ convergence breaks down.

== Brownian motion and It#("\u{00F4}") calculus <ps-u2-sec-sde>

We now move from discrete jumps to continuous random motion. Standard Brownian motion models continuous-time noise whose increments over disjoint intervals are independent Gaussian fluctuations with variance equal to elapsed time.

#recall("Hilbert completeness, Borel\u{2013}Cantelli, and Taylor's theorem")[
  From #part-ref(<ra-u07-thm-riesz-fischer>, [Part VI Core Chapter 9]), $L^2$ spaces are complete metric spaces, so every $L^2$-Cauchy sequence converges in $L^2$. From @ps-u1-thm-bc, summable tail probabilities yield almost-sure eventual bounds via Borel--Cantelli I. From #part-ref(<ra-u03-thm-taylor>, [Taylor's theorem]), a $C^2$ function admits a second-order expansion with remainder controlled by the modulus of continuity of its second derivative.
]

#definition("Brownian motion")[
  A standard *Brownian motion* $W = (W_t)_(t >= 0)$ relative to $(FF_t)_(t >= 0)$ is an adapted continuous-path process starting at zero with independent stationary Gaussian increments:
  $
    W_0 = 0, &quad forall t >= 0, quad W_t "is" FF_t"-measurable", \
    forall omega in Omega, &quad t |-> W_(t)(omega) "is continuous on" [0, infinity), \
    forall 0 <= s < t, &quad W_t - W_s "is independent of" FF_s \
    &quad "and" quad W_t - W_s tilde.op N(0, t - s).
  $
  With the usual augmentation of its natural filtration, $W_t$ is a martingale and $W_t^2 - t$ is a martingale.
] <ps-u2-def-brownian>

Both martingale properties follow straight from independent centered increments: for $s < t$,
$ EE[W_t - W_s | FF_s] = EE[W_t - W_s] = 0 => EE[W_t | FF_s] = W_s, $
and expanding $W_t^2 = (W_s + (W_t - W_s))^2$ with $W_s in FF_s$ and $EE[(W_t - W_s)^2 | FF_s] = t - s$ gives
$ EE[W_t^2 - t | FF_s] = W_s^2 + 2 W_s EE[W_t - W_s | FF_s] + (t - s) - t = W_s^2 - s. $
At the same time, increments over step $h$ scale like $sqrt(h)$ rather than $h$, so pathwise total variation is infinite almost surely. That roughness forces us to define $integral_0^T H_s d W_s$ in $L^2$---and makes the choice of evaluation point inside each partition interval decisive.

#example("Left-endpoint versus right-endpoint sums for Brownian motion")[
  Fix a partition $pi : 0 = t_0 < t_1 < dots.c < t_n = T$ with $Delta t_k = t_(k+1) - t_k$, $Delta W_k = W_(t_(k+1)) - W_(t_k)$, and mesh $abs(pi) = max_k Delta t_k$, and compare two Riemann-style approximations to $integral_0^T W_s d W_s$:
  + *Left-endpoint sum (It#("\u{00F4}")):* $L_pi = sum_(k=0)^(n-1) W_(t_k) Delta W_k$. Since $W_(t_k)$ is $FF_(t_k)$-measurable and $Delta W_k$ is independent of $FF_(t_k)$ with mean zero, $EE[L_pi] = 0$.
  + *Right-endpoint sum:* $R_pi = sum_(k=0)^(n-1) W_(t_(k+1)) Delta W_k$. Rewriting $W_(t_(k+1)) = W_(t_k) + Delta W_k$ gives $R_pi - L_pi = Q_pi$, where $Q_pi := sum_(k=0)^(n-1) (Delta W_k)^2$. Because the increments $Delta W_k tilde.op N(0, Delta t_k)$ are independent with $EE[(Delta W_k)^2] = Delta t_k$ and $EE[(Delta W_k)^4] = 3 (Delta t_k)^2$,
    $
      EE[Q_pi] &= sum_(k=0)^(n-1) Delta t_k = T, \
      op("Var")(Q_pi) &= sum_(k=0)^(n-1) op("Var")((Delta W_k)^2) = 2 sum_(k=0)^(n-1) (Delta t_k)^2 <= 2 T abs(pi).
    $
  Thus $EE[(R_pi - L_pi - T)^2] = op("Var")(Q_pi) <= 2 T abs(pi) -> 0$ as $abs(pi) -> 0$: the difference $R_pi - L_pi$ converges to $T$ in $L^2$ (hence in probability, and almost surely along refinements with summable meshes such as dyadic partitions), rather than merely differing in expectation. Almost surely, therefore, Riemann--Stieltjes sums with arbitrary sample points on the same path cannot converge to a common limit; choosing the non-anticipating left endpoint preserves the zero-mean martingale property.
] <ps-u2-ex-left-right>

#theorem("Brownian It\u{00F4} integral and isometry")[
  Let $(Omega, cal(A), (FF_t)_(0 <= t <= T), PP)$ satisfy the usual conditions, and let $W$ be Brownian relative to this filtration. For a deterministic partition $0 = t_0 < dots.c < t_n = T$, a *simple predictable integrand* has the form
  $ H_s = sum_(k=0)^(n-1) xi_k 1_((t_k, t_(k+1)])(s), $
  where $xi_k$ is $FF_(t_k)$-measurable and $EE[abs(xi_k)^2] < infinity$. Define
  $ I_(t)(H) = sum_(k=0)^(n-1) xi_k (W_(t and t_(k+1)) - W_(t and t_k)). $
  The simple-integrand integral is a continuous square-integrable martingale and
  $ EE[abs(I_(T)(H))^2] = EE[integral_0^T abs(H_s)^2 d s]. $
  The *It#("\u{00F4}") integral* for a predictable $H$ with $EE[integral_0^T abs(H_s)^2 d s] < infinity$ is the unique $L^2$-isometric extension from simple predictable integrands. It has a continuous adapted modification $I_(t)(H) = integral_0^t H_s d W_s$, is a mean-zero square-integrable martingale, and satisfies
  $ EE[abs(I_(t)(H))^2] = EE[integral_0^t abs(H_s)^2 d s] quad (0 <= t <= T). $
  For an $m$-dimensional Brownian motion and matrix-valued integrands, the same statements hold componentwise, with the Frobenius norm in the isometry.
] <ps-u2-thm-ito-integral>

#proof[
  *Proof strategy.* Establish the martingale property and It#("\u{00F4}") isometry directly for simple predictable integrands using independent Brownian increments, approximate general square-integrable predictable integrands in $L^2(d s times.o PP)$ by simple ones, and use Doob's $L^2$ maximal inequality to extract a continuous adapted modification.

   For simple $H$, fix $0 <= s < t <= T$ and put $a_k = max(s, t_k)$ and $b_k = min(t, t_(k+1))$. In $I_t(H) - I_s(H)$, the $k$th summand is zero if $a_k >= b_k$ and otherwise equals $xi_k (W_(b_k) - W_(a_k))$. In the latter case $xi_k$ is $FF_(a_k)$-measurable, so the increment has mean zero conditional on $FF_(a_k)$ and hence on $FF_s$. The simple integral is continuous and adapted, and its second moments are finite by independence and square-integrability of each coefficient. For the isometry at $T$, set $Delta W_k = W_(t_(k+1)) - W_(t_k)$. For $j < k$, $xi_j Delta W_j xi_k$ is $FF_(t_k)$-measurable, so conditioning on $FF_(t_k)$ gives $EE[xi_j Delta W_j xi_k Delta W_k] = 0$; on the diagonal,
  $ EE[xi_k^2 (Delta W_k)^2] = EE[xi_k^2 EE[(Delta W_k)^2 | FF_(t_k)]] = EE[xi_k^2] (t_(k+1) - t_k). $
  Summing over $k$ yields $EE[abs(I_(T)(H))^2] = EE[integral_0^T abs(H_s)^2 d s]$.

  The predictable sigma-algebra is generated, up to the $d s times.o PP$-null slice at $s = 0$, by measurable rectangles $A times (s, t]$ with $A in FF_s$, whose indicators are simple predictable integrands. Standard $L^2(d s times.o PP)$ simple-function approximation therefore makes simple predictable integrands dense in $L^2([0, T] times Omega, cal(P), d s times.o PP)$, so the linear isometry extends uniquely to the completion. If simple $H^n -> H$ in $L^2(d s times.o PP)$, Doob's $L^2$ maximal inequality (cited in the reference note below) combined with the isometry yields
  $ EE[sup_(t <= T) abs(I_(t)(H^n) - I_(t)(H^m))^2] <= 4 EE[integral_0^T abs(H^n_s - H^m_s)^2 d s] -> 0. $
  Passing to a subsequence with summable $L^2$-supremum increments and applying Borel--Cantelli I (@ps-u1-thm-bc) shows uniform pathwise convergence almost surely to a continuous adapted process $I_(t)(H)$ (adaptedness uses completeness of the filtration), which preserves the martingale property because conditional expectation is an $L^2$-contraction (@ps-u1-thm-projection) and satisfies the isometry at every $t in [0, T]$ by repeating on $[0, t]$. A progressively measurable square-integrable integrand agrees $d s times.o PP$-a.e. with a predictable representative (obtained via left-continuous adapted time averages), extending the integral to that class.
]

For a general predictable integrand satisfying $integral_0^T H_s^2 d s < infinity$ almost surely, stopping times $tau_R = inf{t >= 0 : integral_0^t H_s^2 d s >= R}$ localize the integral to a sequence of continuous square-integrable martingales, defining a continuous local martingale. The next lemma quantifies the exact quadratic variation driving It#("\u{00F4}")'s chain rule.

#lemma("Quadratic variation of Brownian It\u{00F4} processes")[
  Let $M_t = integral_0^t sigma_s d W_s$, with predictable $sigma$ bounded by $K$, and let $0 = t_0 < dots.c < t_n = T$ be deterministic partitions with mesh $abs(pi) = max_k (t_(k+1) - t_k)$. There is a universal constant $C$ such that
  $ EE[(sum_(k=0)^(n-1) (M_(t_(k+1)) - M_(t_k))^2 - integral_0^T sigma_s^2 d s)^2] <= C K^4 T abs(pi). $
  Thus the squared-increment sums converge in probability to $integral_0^T sigma_s^2 d s$. If $X_t = X_0 + integral_0^t b_s d s + M_t$, where $integral_0^T abs(b_s) d s < infinity$ almost surely, then the same limit holds with increments of $X$. Moreover, for every bounded continuous adapted $G$, the weighted sums
  $ sum_(k=0)^(n-1) G_(t_k) (X_(t_(k+1)) - X_(t_k))^2 -> integral_0^T G_s sigma_s^2 d s $
  converge in probability. The boundedness restrictions are removed locally by stopping and truncating $sigma$.
] <ps-u2-lem-qv>

#proof[
  *Proof strategy.* Control the bounded martingale part via $L^2$-orthogonal increment errors and Burkholder--Davis--Gundy ($p = 4$), show the finite-variation and cross terms vanish using Cauchy--Schwarz, extend to continuous weights $G$ by freezing $G$ on a fixed coarse partition, and localize by stopping.

  Set
  $ Z_k = (M_(t_(k+1)) - M_(t_k))^2 - integral_(t_k)^(t_(k+1)) sigma_s^2 d s. $
  By the conditional It#("\u{00F4}") isometry on $[t_k, t_(k+1)]$, $EE[Z_k | FF_(t_k)] = 0$, so for $j < k$ conditioning on $FF_(t_k)$ makes $EE[Z_j Z_k] = 0$; hence $EE[(sum_k Z_k)^2] = sum_k EE[Z_k^2]$. Applying the $p = 4$ Burkholder--Davis--Gundy inequality (cited below) together with $abs(sigma) <= K$ gives
  $ EE[abs(M_(t_(k+1)) - M_(t_k))^4] <= C_1 K^4 (t_(k+1) - t_k)^2, $
  and directly
  $ EE[(integral_(t_k)^(t_(k+1)) sigma_s^2 d s)^2] <= K^4 (t_(k+1) - t_k)^2. $
  Since $(a - b)^2 <= 2 a^2 + 2 b^2$ and
  $ sum_(k=0)^(n-1) (t_(k+1) - t_k)^2 <= T abs(pi), $
  summing over $k$ yields $EE[(sum_k Z_k)^2] <= C K^4 T abs(pi)$, proving $L^2$ (hence in-probability) convergence of the unweighted sum for $M$.

  For the finite-variation drift $B_t = integral_0^t b_s d s$, continuity of $t |-> integral_0^t abs(b_s) d s$ gives
  $ sum_(k=0)^(n-1) abs(B_(t_(k+1)) - B_(t_k))^2 <= (max_k integral_(t_k)^(t_(k+1)) abs(b_s) d s) integral_0^T abs(b_s) d s -> 0 $
  pathwise as $abs(pi) -> 0$. Writing $Delta X_k = Delta B_k + Delta M_k$, Cauchy--Schwarz bounds the cross sum by
  $ abs(sum_(k=0)^(n-1) Delta B_k Delta M_k) <= (sum_(k=0)^(n-1) (Delta B_k)^2)^(1/2) (sum_(k=0)^(n-1) (Delta M_k)^2)^(1/2) -> 0 $
  in probability, establishing the unweighted limit for $X$. For bounded continuous adapted $G$, approximate $G_(t_k)$ on each subinterval of a fixed coarse partition $0 = s_0 < dots.c < s_m = T$ by $G_(s_j)$; the discrepancy is bounded by the pathwise modulus of continuity of $G$ times $sum_k (Delta X_k)^2$ (which is bounded in probability), while on each coarse piece $[s_j, s_(j+1)]$ the unweighted limit yields $G_(s_j) integral_(s_j)^(s_(j+1)) sigma_s^2 d s$. Letting first $abs(pi) -> 0$ and then the coarse mesh tend to zero yields the weighted limit. Finally, stopping at bounded $integral_0^t abs(b_s) d s$, $integral_0^t sigma_s^2 d s$, and truncating $sigma$ via It#("\u{00F4}")-isometry/Doob bounds removes the global boundedness assumption locally.
]

#figure(
  grid(
    columns: (1fr, 1fr),
    gutter: 8pt,
    lq.diagram(
      width: 5.4cm,
      height: 3.4cm,
      title: [One fixed finite-mesh path],
      xlabel: [$t$],
      ylabel: [$W_t$],
      xlim: (0, 1),
      ylim: (-0.85, 0.5),
      grid: rgb("#dfe5eb"),
      lq.plot(
        range(0, 33).map(i => i / 32),
        (0.0000, -0.0154, -0.1816, 0.1487, 0.1330, 0.4150, 0.3533, 0.3713, 0.0981, 0.1292, -0.1714, -0.4845, -0.5267, -0.6350, -0.7287, -0.7340, -0.6799, -0.5575, -0.5823, -0.6536, -0.7150, -0.7203, -0.5395, -0.6188, -0.5548, -0.5178, -0.6728, -0.6256, -0.6921, -0.2508, 0.0036, -0.0751, 0.0308),
        stroke: 1.2pt + rgb("#245f85"),
        mark: "o",
        mark-size: 2pt,
        every: 4,
      ),
    ),
    lq.diagram(
      width: 5.4cm,
      height: 3.4cm,
      title: [Dyadic quadratic variation],
      xlabel: [refinement level $m$],
      ylabel: [$Q_(m)(1)$],
      xlim: (1, 5),
      ylim: (0.75, 1.15),
      grid: rgb("#dfe5eb"),
      lq.plot(
        (1, 2, 3, 4, 5),
        (0.967358, 0.973485, 1.001084, 1.044869, 0.886570),
        stroke: 1.2pt + rgb("#245f85"),
        mark: "o",
        mark-size: 2.7pt,
      ),
      lq.plot(
        (1, 5),
        (1, 1),
        stroke: 0.8pt + luma(130),
        mark: none,
      ),
    ),
  ),
  caption: [
    Left: a stored 32-increment normal simulation, linearly joined between mesh points. Right: the same path's squared-increment sums on nested dyadic partitions with $2^m$ subintervals; the horizontal line marks $T=1$. These finite values are illustrative only.
  ],
  kind: "diagram",
  supplement: [Diagram],
  placement: none,
) <ps-u2-fig-brownian-qv>

On this simulated path the dyadic sums $Q_1(1) = 0.9674$, $Q_2(1) = 0.9735$, $Q_3(1) = 1.0011$, $Q_4(1) = 1.0449$, and $Q_5(1) = 0.8866$ fluctuate rather than increase monotonically, because squaring increments does not make sums monotone under partition refinement (unlike total variation). For standard Brownian motion ($sigma_s equiv 1$) and each fixed $T > 0$, the dyadic sums satisfy
$ lim_(m -> infinity) sum_(k=1)^(2^m) (W_(k T / 2^m) - W_((k-1) T / 2^m))^2 = T quad "a.s.", $
which follows from the variance bound in @ps-u2-lem-qv ($EE[(Q_(m)(T) - T)^2] <= C T^2 2^(-m)$) and Borel--Cantelli I along dyadic refinements, not from any finite-mesh realization.

#theorem("Brownian It\u{00F4} formula")[
  Let $X_t = X_0 + integral_0^t b_s d s + integral_0^t sigma_s d W_s$ on a filtered probability space satisfying the usual conditions. Let $W$ be Brownian relative to this filtration. Assume $X_0$ is $FF_0$-measurable, $b, sigma$ are predictable, and $integral_0^T (abs(b_s) + sigma_s^2) d s < infinity$ almost surely. For $f in C^(1, 2)([0, T] times RR)$, up to indistinguishability,
  $
    f(t, X_t) &= f(0, X_0) + integral_0^t f_(t)(s, X_s) d s + integral_0^t f_(x)(s, X_s) b_s d s \
              &quad + integral_0^t f_(x)(s, X_s) sigma_s d W_s + 1/2 integral_0^t f_(x x)(s, X_s) sigma_s^2 d s.
  $
  All terms are defined locally. The stochastic term is a true square-integrable martingale if
  $ EE[integral_0^T abs(f_(x)(s, X_s) sigma_s)^2 d s] < infinity; $
   taking expectations term by term also requires integrability of $f(0, X_0)$ and of the three time-integral terms.
] <ps-u2-thm-ito>

#proof[
   *Proof strategy.* Stop the coefficient integrals and cut off $f$ outside a compact spatial range. Expand increments $f(t_(k+1), X_(t_(k+1))) - f(t_k, X_(t_k))$ to second order via Taylor's theorem, pass each sum to its limit via @ps-u2-thm-ito-integral and @ps-u2-lem-qv, and upgrade fixed-$t$ a.s. equality to indistinguishability by continuity.

   For $R > 0$, let $tau_R = inf{t in [0,T] : integral_0^t (abs(b_s) + sigma_s^2) d s >= R} and T$. Replace $X$ by $X_(dot and tau_R)$, its coefficients by $(b_s 1_(s <= tau_R), sigma_s 1_(s <= tau_R))$, and $f$ by a smooth spatial cutoff of $f$ that equals $f$ for $abs(x) <= R$ and vanishes for $abs(x) >= 2R$. These replacements bound the coefficient integrals and make the needed derivatives bounded and uniformly continuous without imposing boundedness on $X_0$. Write $X,b,sigma,f$ for these replacements. On a deterministic partition $0 = t_0 < dots.c < t_n = t$, applying Taylor's theorem (#part-ref(<ra-u03-thm-taylor>, [Part VI])) gives
  $
    f(t_(k+1), X_(t_(k+1))) - f(t_k, X_(t_k)) &= f_(t)(t_k, X_(t_k)) Delta t_k + f_(x)(t_k, X_(t_k)) Delta X_k \
                                            &quad + 1/2 f_(x x)(t_k, X_(t_k)) (Delta X_k)^2 + R_k,
  $
  where $Delta t_k = t_(k+1) - t_k$ and $Delta X_k = X_(t_(k+1)) - X_(t_k)$. Uniform continuity of $f_t$ and $f_(x x)$ on $[0, T] times RR$ provides moduli of continuity $omega_t, omega_x$ such that
  $ abs(sum_(k=0)^(n-1) R_k) <= T omega_(t)(abs(pi) + max_k abs(Delta X_k)) + omega_(x)(max_k abs(Delta X_k)) sum_(k=0)^(n-1) (Delta X_k)^2. $
  Because $X$ has continuous paths, $max_k abs(Delta X_k) -> 0$ pathwise, while @ps-u2-lem-qv ensures $sum_k (Delta X_k)^2$ is bounded in probability; hence $sum_k R_k -> 0$ in probability.

  As $abs(pi) -> 0$, the first-order Riemann sums converge pathwise to $integral_0^t f_(t)(s, X_s) d s + integral_0^t f_(x)(s, X_s) b_s d s$. Meanwhile, boundedness and continuity of $f_x$ imply the step processes $f_(x)(t_k, X_(t_k))$ converge boundedly to $f_(x)(s, X_s)$, so $L^2(sigma_s^2 d s times.o PP)$ convergence and the It#("\u{00F4}") isometry (@ps-u2-thm-ito-integral) give $sum_k f_(x)(t_k, X_(t_k)) integral_(t_k)^(t_(k+1)) sigma_s d W_s -> integral_0^t f_(x)(s, X_s) sigma_s d W_s$ in $L^2$ (hence in probability). Finally, applying the weighted quadratic-variation convergence of @ps-u2-lem-qv with $G_s = f_(x x)(s, X_s)$ sends $1/2 sum_k f_(x x)(t_k, X_(t_k)) (Delta X_k)^2 -> 1/2 integral_0^t f_(x x)(s, X_s) sigma_s^2 d s$ in probability.

  Extracting a common subsequence along which all terms converge almost surely establishes the It#("\u{00F4}") formula almost surely for each fixed rational $t in [0, T] inter QQ$. Since both sides have continuous sample paths, taking the union of countably many null sets yields indistinguishability on $[0, T]$ for the stopped process; letting integer $R -> infinity$ proves the original identity: almost surely, for large enough $R$, the coefficient integral is less than $R$ and $sup_(t <= T) abs(X_t) < R$. Stochastic integrals agree up to the first exit from the cutoff range or the coefficient stopping time, whichever is earlier, by locality of the integral.
]

#example("A geometric Brownian motion calculation")[
  For $d X_t = mu X_t d t + sigma X_t d W_t$, $X_0 = x > 0$, apply @ps-u2-thm-ito to $f(y) = log y$ (before any hit of zero; the explicit formula below remains strictly positive for all $t >= 0$). Since $f'(y) = 1/y$ and $f''(y) = -1/y^2$, the quadratic-variation term adds a negative half-variance correction absent in ordinary calculus:
  $ d(log X_t) = (mu - sigma^2 / 2) d t + sigma d W_t. $
  Integrating gives
  $ X_t = x exp((mu - sigma^2 / 2) t + sigma W_t). $
  Notice the striking consequence when $0 < mu < sigma^2 / 2$: even though $EE[X_t] = x e^(mu t)$ grows exponentially (using $EE[e^(sigma W_t)] = e^(sigma^2 t / 2)$), the strong law for $W_t / t -> 0$ a.s. implies $X_t -> 0$ almost surely because the It#("\u{00F4}") correction $-sigma^2 / 2$ drags typical trajectories downward while rare upward paths dominate the mean.
] <ps-u2-ex-gbm>

The same second-order correction extends beyond Brownian-driven processes to any continuous semimartingale, where the quadratic variation $lr(chevron.l M chevron.r)_s$ replaces $integral_0^s sigma_u^2 d u$.

#theorem("It\u{00F4} formula for continuous semimartingales (cited)")[
  On a filtered space satisfying the usual conditions, let $X = X_0 + A + M$ be a continuous semimartingale, where $A$ is a continuous adapted finite-variation process and $M$ is a continuous local martingale, both starting at zero. For $f in C^(1, 2)([0, T] times RR)$, the cited formula is
  $
    f(t, X_t) &= f(0, X_0) + integral_0^t f_(t)(s, X_s) d s + integral_0^t f_(x)(s, X_s) d A_s \
              &quad + integral_0^t f_(x)(s, X_s) d M_s + 1/2 integral_0^t f_(x x)(s, X_s) d lr(chevron.l M chevron.r)_s.
  $
  The identity is local and holds up to indistinguishability after the usual localization. No true-martingale or expectation conclusion follows unless the relevant integrability is separately verified.
] <ps-u2-thm-ito-semimartingale>

#reference-note[
  The general semimartingale formula above is cited, not proved here; its assumptions are precisely a continuous finite-variation part, a continuous local-martingale part, and $f in C^(1, 2)$, with localization. The quadratic-variation proof in @ps-u2-lem-qv uses the $p = 4$ Burkholder--Davis--Gundy inequality: for a continuous local martingale $M$ with $M_0 = 0$ and $EE[lr(chevron.l M chevron.r)_T^2] < infinity$, $EE[abs(M_T)^4] <= C EE[lr(chevron.l M chevron.r)_T^2]$, applied also to stopped increments. The It#("\u{00F4}")-integral construction and Picard proof use Doob's $L^2$ maximal inequality, $EE[sup_(t <= T) abs(N_t)^2] <= 4 EE[abs(N_T)^2]$ for a square-integrable martingale $N$ with $N_0 = 0$, and the integral Gr#("\u{00F6}")nwall inequality (#part-ref(<de-ode-gronwall>, [Part VIII Gr#("\u{00F6}")nwall inequality])): if $g(t) <= a + K integral_0^t g(s) d s$ for nonnegative integrable $g$, then $g(t) <= a e^(K t)$. See MIT OCW, *Stochastic Calculus*, Lecture 24 (`https://learn.mit.edu/c/unit/mitx?resource=21033`), Williams, *Probability with Martingales* (1991), and Protter, *Stochastic Integration and Differential Equations*, 2nd ed., for the cited stochastic-calculus results.
]

== Stochastic differential equations <ps-u2-sec-sde-existence>

Differential equations with random noise coefficients are formulated rigorously as integral equations because Brownian paths are nowhere differentiable.

#definition("Strong solution of an SDE")[
  Given an $m$-dimensional Brownian motion $W$ on $(Omega, cal(A), (FF_t), PP)$, coefficients $b : [0, T] times RR^d -> RR^d$ and $sigma : [0, T] times RR^d -> RR^(d times m)$, and an $FF_0$-measurable initial value $X_0$, a *strong solution* of the stochastic differential equation
  $ d X_t = b(t, X_t) d t + sigma(t, X_t) d W_t $
  on $[0, T]$ is a continuous adapted process $(X_t)_(0 <= t <= T)$ such that $integral_0^T (abs(b(s, X_s)) + abs(sigma(s, X_s))^2) d s < infinity$ a.s. and
  $ X_t = X_0 + integral_0^t b(s, X_s) d s + integral_0^t sigma(s, X_s) d W_s $
  holds almost surely for all $t in [0, T]$.
] <ps-u2-def-strong-solution>

Just as in ordinary differential equations, existence and uniqueness of global solutions on $[0, T]$ cannot hold for arbitrary continuous coefficients: non-Lipschitz behavior permits multiple solutions from the same initial state, while superlinear growth can allow finite-time explosion. At the same time, neither global Lipschitz continuity nor linear growth is *necessary* for global well-posedness.

#example("What can happen when the hypotheses are dropped")[
  Even when $sigma equiv 0$ (deterministic ODEs), dropping the Picard hypotheses can break uniqueness or global existence---yet need not do so:
  + *Dropping Lipschitz continuity:* The initial-value problem $d X_t = 3 X_t^(2/3) d t$, $X_0 = 0$ has continuous drift satisfying linear growth, yet both $X_t equiv 0$ and $X_t = t^3$ are strong solutions on $[0, T]$.
  + *Dropping linear growth:* The locally Lipschitz equation $d X_t = X_t^2 d t$, $X_0 = 1$ has unique local solution $X_t = (1 - t)^(-1)$, which explodes to $+infinity$ at $t = 1$ and admits no global solution on $[0, 2]$.
  + *Sufficient, not necessary:* The drift $b(x) = -x^3$ ($sigma equiv 0$) fails *both* global Lipschitz continuity and linear growth, yet for every $X_0 = x_0 in RR$ the ODE $d X_t = -X_t^3 d t$ admits the unique global strong solution
    $ X_t = x_0 / sqrt(1 + 2 x_0^2 t) quad (t in [0, T]) $
    for every $T < infinity$. (Uniqueness holds because any solution satisfies $frac(d(X_t^2), d t) = -2 X_t^4 <= 0$, keeping $abs(X_t) <= abs(x_0)$ on a compact interval where $-x^3$ is Lipschitz.) In contrast with the outward quadratic drift $+X_t^2$, the inward cubic drift prevents blowup, showing that global Lipschitz continuity and linear growth are sufficient rather than necessary.
] <ps-u2-ex-sde-counterexamples>

Imposing both uniform spatial Lipschitz continuity and uniform linear growth rules out both pathologies universally, enabling Picard iteration on $[0, T]$.

#theorem("Strong existence and uniqueness for globally Lipschitz SDEs")[
  Fix $T < infinity$. Let $W$ be an $m$-dimensional Brownian motion relative to a filtration satisfying the usual conditions, and let $X_0$ be $FF_0$-measurable with $EE[abs(X_0)^2] < infinity$. Suppose $b : [0, T] times RR^d -> RR^d$ and $sigma : [0, T] times RR^d -> RR^(d times m)$ are jointly measurable, globally Lipschitz in space uniformly in time, and satisfy linear growth uniformly in time: for constants $L, C < infinity$ and all $t, x, y$,
  $
    abs(b(t, x) - b(t, y)) + abs(sigma(t, x) - sigma(t, y)) &<= L abs(x - y), \
    abs(b(t, x)) + abs(sigma(t, x)) &<= C(1 + abs(x)),
  $
  where matrix norms are Frobenius norms. Then the SDE has a strong solution on $[0, T]$, unique up to indistinguishability among solutions driven by this $W$ with this initial value, and $EE[sup_(t <= T) abs(X_t)^2] < infinity$. The stated linear-growth condition follows, for example, from uniform global Lipschitz continuity together with bounded $abs(b(t, 0)) + abs(sigma(t, 0))$.
] <ps-u2-thm-sde-existence>

#proof[
  *Proof strategy.* Define Picard iterates $X^n$, combine Cauchy--Schwarz for drift with Doob's $L^2$ maximal inequality and the It#("\u{00F4}") isometry for diffusion to obtain the recursive bound $a_(n)(t) <= K integral_0^t a_(n-1)(s) d s$, deduce both $L^2(Omega; C([0, T]))$ and uniform almost-sure convergence via Borel--Cantelli I, verify the limit solves the SDE, and prove uniqueness via Gr#("\u{00F6}")nwall's inequality after localization.

  Define Picard iterates inductively by $X^0_t = X_0$ and
  $ X^(n+1)_t = X_0 + integral_0^t b(s, X^n_s) d s + integral_0^t sigma(s, X^n_s) d W_s. $
  Each coefficient process $(s, omega) |-> (b(s, X^n_s), sigma(s, X^n_s))$ is progressively measurable; linear growth and induction ensure $EE[integral_0^T abs(sigma(s, X^n_s))^2 d s] < infinity$, so @ps-u2-thm-ito-integral produces a continuous adapted version of $X^(n+1)$. Linear growth and $EE[abs(X_0)^2] < infinity$ also give $C_0 := EE[sup_(t <= T) abs(X^1_t - X^0_t)^2] < infinity$.

  For $n >= 1$, put $D^n = X^(n+1) - X^n$ and $a_(n)(t) = EE[sup_(r <= t) abs(D^n_r)^2]$. Using $(u + v)^2 <= 2 u^2 + 2 v^2$, Cauchy--Schwarz on the drift integral, Doob's $L^2$ maximal inequality with the It#("\u{00F4}") isometry on the stochastic integral, and the Lipschitz bound yields, for $t <= T$,
  $
    a_(n)(t) #pdf-math-align <= 2 T EE[integral_0^t abs(b(s, X^n_s) - b(s, X^(n-1)_s))^2 d s] #pdf-math-break
    #pdf-math-align + 8 EE[integral_0^t abs(sigma(s, X^n_s) - sigma(s, X^(n-1)_s))^2 d s] #pdf-math-break
    #pdf-math-align <= K integral_0^t a_(n-1)(s) d s,
  $
  where $K = (2 T + 8) L^2$. Iterating this bound gives $a_(n)(t) <= C_0 K^n t^n / n!$. Because
  $ sum_(n=0)^infinity sqrt(C_0 K^n T^n / n!) < infinity, $
  $ PP(sup_(t <= T) abs(D^n_t) > 2^(-n)) <= 4^n C_0 K^n T^n / n!, $
  which is summable over $n$. Borel--Cantelli I (@ps-u1-thm-bc) therefore implies that, almost surely, $sup_(t <= T) abs(D^n_t) <= 2^(-n)$ for all large $n$, so $X^n$ converges uniformly on $[0, T]$ almost surely to a continuous limit $X$ (adapted by completeness of the filtration), which agrees with the $L^2(Omega; C([0, T]))$ limit and satisfies $EE[sup_(t <= T) abs(X_t)^2] < infinity$.

  By the Lipschitz bounds, Cauchy--Schwarz, the It#("\u{00F4}") isometry, and Doob's inequality, both $integral_0^t b(s, X^n_s) d s$ and $integral_0^t sigma(s, X^n_s) d W_s$ converge in $L^2(Omega; C([0, T]))$ to the corresponding integrals of $X$. Passing to the limit establishes the SDE identity for $X$. For uniqueness, if $X, Y$ are two strong solutions with the same $X_0$ and $W$, define stopping times $tau_R = inf{t >= 0 : abs(X_t) + abs(Y_t) >= R} and T$. Setting
  $ g_(R)(t) = EE[sup_(r <= t and tau_R) abs(X_r - Y_r)^2], $
  boundedness by $R$ ensures $g_(R)(t) < infinity$ and the same Lipschitz/Doob/Cauchy--Schwarz estimate gives $g_(R)(t) <= K integral_0^t g_(R)(s) d s$. Gr#("\u{00F6}")nwall's inequality (#part-ref(<de-ode-gronwall>, [Part VIII])) forces $g_(R)(t) = 0$ for all $t <= T$. Letting $R -> infinity$ (with $tau_R -> T$ a.s. by path continuity) proves $PP(X_t = Y_t "for all" t in [0, T]) = 1$.
]

#example("Ornstein\u{2013}Uhlenbeck equation")[
  For $d X_t = -theta X_t d t + sigma d W_t$, where $theta > 0$ and $sigma in RR$ are constants, the coefficients are globally Lipschitz with linear growth, so @ps-u2-thm-sde-existence guarantees a unique strong solution. Applying @ps-u2-thm-ito to $f(t, x) = e^(theta t) x$ (where $f_(x x) = 0$) cancels the drift:
  $ d(e^(theta t) X_t) = theta e^(theta t) X_t d t + e^(theta t)(-theta X_t d t + sigma d W_t) = sigma e^(theta t) d W_t. $
  Integrating and multiplying by $e^(-theta t)$ yields the explicit solution
  $ X_t = e^(-theta t) X_0 + sigma integral_0^t e^(-theta(t - s)) d W_s. $
  When $X_0$ is deterministic (or integrable and independent of $W$), the deterministic integrand $e^(-theta(t - s))$ makes the stochastic integral a mean-zero Gaussian variable whose variance follows directly from the It#("\u{00F4}") isometry (@ps-u2-thm-ito-integral):
  $ op("Var")(sigma integral_0^t e^(-theta(t - s)) d W_s) = sigma^2 integral_0^t e^(-2 theta (t - s)) d s = sigma^2 / (2 theta) (1 - e^(-2 theta t)). $
  As $t -> infinity$, the mean-reverting drift pulls $X_t$ toward the stationary Gaussian law $N(0, sigma^2 / (2 theta))$.
] <ps-u2-ex-ou>

Returning to the two obstructions that opened the chapter, filtrations and martingales give sufficient conditions under which random stopping preserves fairness (boundedness or uniform integrability of the stopped family; $tau < infinity$ a.s. alone does not suffice), while Brownian quadratic variation explains why stochastic integration uses left endpoints and why It#("\u{00F4}")'s chain rule picks up the exact second-order term $1/2 f_(x x) sigma^2 d s$. Together with Picard iteration, these tools turn random differential equations into a well-posed calculus.

#key-idea[
  A filtration $(FF_t)$ enforces non-anticipation over time. Under it, Markov processes decouple the future from the past given the present state, while martingales encode zero conditional drift and satisfy optional stopping under boundedness or uniform integrability. Because Brownian motion has quadratic variation $lr(chevron.l W chevron.r)_t = t$, the It#("\u{00F4}") integral is constructed as a mean-square $L^2$ isometry from left-endpoint predictable sums, yielding the second-order correction in It#("\u{00F4}")'s formula and global strong solutions to Lipschitz linear-growth SDEs.
]

Chapter 3 turns to the inverse problem of statistical inference from data, while Extended Note 1 builds directly on the filtrations, invariant distributions, and It#("\u{00F4}") integrals developed here to study ergodic theorems, large deviations, and infinite-dimensional stochastic PDEs, and #note-ref(<p11-note-cat-prob>, [Extended Note 2]) recasts Markov kernels, Chapman--Kolmogorov composition, and disintegration through the Giry monad and Markov categories.

== Exercises <ps-u2-sec-exercises>

#exercise("Stationarity check")[For $P=((3/4,1/4),(1/4,3/4))$, verify that $(1/2,1/2)$ is stationary and compute the probability of being in state 1 after one step from initial state 0.] <ps-u2-exer-stationary>

#exercise("Poisson waiting time")[For a rate-$lambda$ Poisson process, derive the distribution and mean of the first arrival time. Compute $PP(N_2=0)$ when $lambda=3$.] <ps-u2-exer-poisson>

#exercise("Generator and stationary law")[For $Q=mat(-3,3;2,-2)$ find its stationary distribution by solving $pi Q=0$ and normalize it.] <ps-u2-exer-generator>

#exercise("Bounded stopping")[If $(M_n)$ is a martingale and $tau <=4$ is a stopping time, write the stopped increment from $n$ to $n+1$ and state the resulting expectation identity.] <ps-u2-exer-stop>

#exercise("Brownian It\u{00F4} calculation")[Use It#("\u{00F4}")'s formula to compute $W_t^2$ in terms of a stochastic integral and time; identify why the expectation of the integral vanishes.] <ps-u2-exer-ito>

#exercise("Geometric Brownian motion")[For $d X_t=mu X_t d t+sigma X_t d W_t$, $X_0=x>0$, derive the explicit solution with It#("\u{00F4}")'s formula applied to $log X_t$.] <ps-u2-exer-gbm>

#exercise("SDE assumptions")[State sufficient hypotheses from this chapter ensuring a unique strong solution to an SDE, and identify which assumption makes the standard It#("\u{00F4}") integral square-integrable.] <ps-u2-exer-assumptions>

== References <ps-u2-sec-references>

#reference-note[
  MIT OpenCourseWare, *18.445 Introduction to Stochastic Processes*, Spring 2015, Hao Wu, lectures 1--2, 15--18, 20--24 (`https://ocw.mit.edu/courses/18-445-introduction-to-stochastic-processes-spring-2015/`, CC BY-NC-SA 4.0 per course footer). MIT OpenCourseWare, *Stochastic Calculus*, Lecture 24 (`https://learn.mit.edu/c/unit/mitx?resource=21033`), and *Stochastic Calculus (cont.); Stochastic Differential Equations*, Lecture 25 (`https://learn.mit.edu/c/unit/ocw?resource=21034`). The Picard theorem and Brownian It#("\u{00F4}") formula are proved here; the semimartingale form and the stated Burkholder--Davis--Gundy estimate are cited. S. S#("\u{00E4}")rkk#("\u{00E4}") and A. Solin, *Applied Stochastic Differential Equations*, Cambridge University Press, 2019, Chapters 3--5 (external reading only; no material reproduced). No finer page or section citations are asserted here.
]

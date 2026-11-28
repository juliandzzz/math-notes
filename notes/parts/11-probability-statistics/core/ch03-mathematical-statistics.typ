#import "/notes/common/template.typ": (
  corollary,
  definition,
  example,
  exercise,
  key-idea,
  lean-source,
  lemma,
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

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.05fr, 2.05fr, 1.2fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Mathematical Statistics <ps-u3-unit>

Probability theory takes a known distribution $P$ and asks what samples $X_1, dots, X_n$ look like. Statistical inference reverses the arrow: nature hands us a single realized sample $x = (x_1, dots, x_n)$ and hides the data-generating law inside a parameterized family $(P_theta : theta in Theta)$. Immediately three traps confront us. First, compressing $n$ numbers into a low-dimensional summary can silently discard information about $theta$ unless the summary captures everything the model can distinguish. Second, naive intuition about "unbiased" estimation can mislead: deliberately adding a small bias can strictly reduce mean squared error, while every regular unbiased estimator faces a hard lower bound on its variance. Third, once data are observed, a fixed parameter $theta$ has no probability distribution of its own unless we impose a prior---so repeated-sampling error rates and Bayesian posterior probabilities answer fundamentally different questions.

To navigate these traps cleanly, every inferential statement separates three objects: the *model* assigning distributions to possible samples, the *procedure* (estimator, confidence set, or test) computed from the sample, and the *claim* justified about the parameter. Below we build that framework from Chapter 1's measure-theoretic foundations.

#prerequisites[
  - *Formal Part XI Chapter 1 Core:* Probability spaces, pushforward laws, and product laws (@ps-u1-def-space, @ps-u1-def-law); expectation, LOTUS, and variance-covariance identities (@ps-u1-def-expectation, @ps-u1-thm-lotus, @ps-u1-prop-var-cov); conditional expectation, orthogonal projection, and law of total variance (@ps-u1-def-condexp, @ps-u1-thm-projection, @ps-u1-prop-total-variance); and convergence modes, Slutsky/continuous mapping, WLLN, SLLN, and CLT (@ps-u1-def-convergence, @ps-u1-thm-slutsky-cmt, @ps-u1-thm-wlln, @ps-u1-thm-slln, @ps-u1-thm-clt).
  - *Formal Part IV & VI Core:* Finite-dimensional inner products and orthogonal projection (#part-ref(<co3-def-orthogonal-projection>, [Part IV linear operators]), #part-ref(<co3-thm-orthogonal-decomposition>, [orthogonal decomposition])); Cauchy--Schwarz and Radon--Nikodym (#part-ref(<co4-u4-lem-cs>, [Cauchy--Schwarz]), #part-ref(<ra-u07-thm-rn>, [Radon--Nikodym])); and multivariable Fr#("\u{00E9}")chet differentiation and Taylor approximation (#part-ref(<ra-u03-sec-multivariable>, [multivariable differentiation]), #part-ref(<ra-u03-def-frechet>, [Fr#("\u{00E9}")chet derivative]), #part-ref(<ra-u03-thm-taylor>, [Taylor's theorem])).
  - *Informal intuition (for motivation only):* Coin tossing, polling proportions, best-fit lines, and diagnostic tests motivate the definitions and examples and are never used inside Core proofs.
]

== Reading guide <ps-u3-reading-guide>

#reading-guide((
  (
    [Models, likelihood, sufficiency, and optimality],
    [Casella & Berger, *Statistical Inference*, 2nd ed. (2002); MIT OCW 18.05 (Spring 2022), Class 10],
    [@ps-u3-sec-models, @ps-u3-sec-likelihood, @ps-u3-sec-estimators],
  ),
  (
    [Confidence intervals, tests, and p-values],
    [MIT OCW 18.05, Classes 17 and 22; OpenIntro Statistics, 4th ed. (2019)],
    [@ps-u3-sec-tests],
  ),
  (
    [Asymptotics, MLE limits, and bootstrap],
    [Casella & Berger, 2nd ed. (2002); MIT OCW 18.05, Classes 10 and 24],
    [@ps-u3-sec-asymptotics, @ps-u3-sec-nonparametric],
  ),
  (
    [Bayesian inference, conjugate priors, and regression],
    [MIT OCW 18.05, Classes 11, 15, and 26],
    [@ps-u3-sec-bayes, @ps-u3-sec-regression],
  ),
))

== Statistical models and data <ps-u3-sec-models>

Inference begins by specifying the family of candidate probability laws capable of generating the observed sample.

#definition("Statistical model and sample")[
  A *statistical model* is a family $cal(P) = (P_theta : theta in Theta)$ of probability measures on a measurable sample space $(cal(X), cal(A))$. A parameter $theta$ is an index for the data-generating law, not a random variable unless a Bayesian model explicitly places a distribution on it. A sample $X_1, dots, X_n$ is *i.i.d.* from $P_theta$ when the coordinates on $(cal(X)^n, cal(A)^(times.o n), P_theta^(times.o n))$ are independent and each has law $P_theta$. An observed data vector $x$ is a realized point of this space.
] <ps-u3-def-model>

A statistical model need not be *identifiable*: distinct parameter values $theta != eta$ may generate the exact same measure $P_theta = P_eta$. For example, if a single observation $X$ follows $"Normal"(mu_1 + mu_2, 1)$ indexed by $theta = (mu_1, mu_2) in RR^2$, replacing $(mu_1, mu_2)$ by $(mu_1 + c, mu_2 - c)$ leaves $P_theta$ completely unchanged, so no procedure can ever recover $mu_1$ and $mu_2$ individually from $X$. Identifiability means $theta |-> P_theta$ is injective on $Theta$ (or on the target parameter of interest). In this chapter the model is usually *dominated*: a fixed sigma-finite measure $mu$ exists such that each $P_theta$ has Radon--Nikodym density $f_theta = frac(dif P_theta, dif mu)$ (#part-ref(<ra-u07-thm-rn>, [Part VI Radon--Nikodym theorem])). For i.i.d. data, the joint density relative to $mu^(times.o n)$ is $f_theta^(n)(x) = product_(i=1)^n f_(theta)(x_i)$.

#example("Bernoulli and Normal sampling models")[
  + *Discrete dominated model:* Let $X_i in {0, 1}$ be i.i.d. $"Bernoulli"(theta)$ observations with $theta in [0, 1]$. Relative to counting measure on ${0, 1}^n$, the joint mass is
    $ f_theta^(n)(x) = theta^(sum_(i=1)^n x_i) (1 - theta)^(n - sum_(i=1)^n x_i), quad x in {0, 1}^n. $
    The vector $x = (1, 0, 1, 1)$ is realized data; $theta$ is the unknown success probability. At $theta = 0$ or $1$, the mass is interpreted directly with $0^0 := 1$ rather than taking indeterminate logarithms.
  + *Continuous dominated model:* Let $X_1, dots, X_n$ be i.i.d. $"Normal"(mu, sigma^2)$ with $theta = (mu, sigma^2) in RR times (0, infinity)$. Relative to $n$-dimensional Lebesgue measure on $RR^n$, the joint density is
    $ f_theta^(n)(x) = (2 pi sigma^2)^(-n/2) exp(- 1 / (2 sigma^2) sum_(i=1)^n (x_i - mu)^2). $
] <ps-u3-ex-binom-model>

== Likelihood, sufficiency, and information <ps-u3-sec-likelihood>

Given a dominated model and realized data $x$, evaluating the joint density as a function of the unknown parameter $theta$ produces the likelihood function.

#definition("Likelihood and log-likelihood")[
  For fixed observed $x$, the *likelihood* is the function $L_(x)(theta) = f_(theta)(x)$, viewed as a function of $theta in Theta$. Where $L_(x)(theta) > 0$, the *log-likelihood* is $ell_(x)(theta) = log L_(x)(theta)$. For an i.i.d. sample with positive densities,
  $ ell_(x)(theta) = sum_(i=1)^n log f_(theta)(x_i). $
  The likelihood is not a probability density over $theta$: it need not integrate to one over $Theta$, and multiplying $f_(theta)(x)$ by a $theta$-free constant leaves all likelihood ratios $frac(L_(x)(theta_1), L_(x)(theta_2))$ unchanged.
] <ps-u3-def-likelihood>

Two classical methods construct point estimators directly from the model: maximizing the likelihood over $Theta$, or matching theoretical moments to empirical averages.

#definition("Maximum-likelihood estimator")[
  Given a model with likelihood $L_(x)(theta)$, a *maximum-likelihood estimator* (MLE) is any measurable statistic $hat(theta)(X) in Theta$ satisfying
  $ L_(X)(hat(theta)(X)) = sup_(theta in Theta) L_(X)(theta) $
  whenever such a measurable maximizer exists.
] <ps-u3-def-mle>

An MLE need not exist, be unique, or satisfy the interior calculus condition $nabla_theta ell_(x)(theta) = 0$: boundary points or parameter-dependent supports require direct optimization.

#example("Bernoulli MLE and nonregular Uniform MLEs")[
  + *Bernoulli sample:* Put $S = sum_(i=1)^n X_i$. For $0 < theta < 1$, $ell_(x)(theta) = S log theta + (n - S) log(1 - theta)$. When $0 < S < n$, differentiating gives $ell'_(x)(theta) = S/theta - (n - S)/(1 - theta) = 0$ at $hat(theta) = S/n$, and $ell''_(x)(theta) = -S/theta^2 - (n - S)/(1 - theta)^2 < 0$ makes $S/n$ the unique global maximizer. When $S = 0$ (or $S = n$), $L_(x)(theta) = (1 - theta)^n$ (respectively $theta^n$) attains its maximum on $[0, 1]$ at the boundary $hat(theta) = 0$ (respectively $1$), which the open-interval derivative test misses.
   + *Boundary discontinuity ($"Uniform"(0, theta)$):* For $X_1, dots, X_n$ i.i.d. $"Uniform"(0, theta)$ ($theta > 0$), use the density version $theta^(-1) 1_(0 < x <= theta)$. For positive observed values, the likelihood decreases on $[max_i x_i, infinity)$, so the unique MLE is $hat(theta) = max_i X_i$. The equally valid open-support density version gives the same supremum but does not attain it: here the choice of density version matters for the pointwise maximization.
  + *Non-uniqueness ($"Uniform"(theta - 1/2, theta + 1/2)$):* Using the closed-support density version, $L_(x)(theta) = 1$ whenever $max_i x_i - 1/2 <= theta <= min_i x_i + 1/2$ and $0$ otherwise, so every point in that interval is an MLE.
] <ps-u3-ex-mle-cases>

#definition("Method of moments")[
  For i.i.d. $X_1, dots, X_n$ and moment functions $g_1, dots, g_r$ with finite expectations $m_(j)(theta) = E_(theta)[g_(j)(X_1)]$, the *method of moments* estimates $theta$ by solving
  $ 1 / n sum_(i=1)^n g_(j)(X_i) = m_(j)(theta), quad j = 1, dots, r. $
  A solution may fail to exist or be nonunique; identifiability requires the selected moment map to distinguish parameter values. For Bernoulli data, $g(x) = x$ gives $hat(theta) = overline(X)$, which agrees with the MLE.
] <ps-u3-def-moments>

#example("Method of moments in a Gamma model")[
  Let $X_1, dots, X_n$ be i.i.d. $"Gamma"(alpha, beta)$ with density $beta^alpha x^(alpha-1) e^(-beta x) / Gamma(alpha)$ on $(0, infinity)$, where $E_(theta)[X_1] = alpha / beta$ and
  $ E_(theta)[X_1^2] = (alpha(alpha + 1)) / beta^2 = (alpha/beta)^2 + alpha / beta^2. $
  Matching sample moments $hat(m)_1 = overline(X)$ and $hat(m)_2 = n^(-1) sum_(i=1)^n X_i^2$ solves explicitly to $hat(alpha) = hat(m)_1^2 / (hat(m)_2 - hat(m)_1^2)$ and $hat(beta) = hat(m)_1 / (hat(m)_2 - hat(m)_1^2)$ whenever $hat(m)_2 > hat(m)_1^2$ (almost surely for $n >= 2$), avoiding transcendental equations involving $frac(Gamma'(alpha), Gamma(alpha))$.
] <ps-u3-ex-mom-gamma>

Can we reduce an entire $n$-tuple $X = (X_1, dots, X_n)$ to a lower-dimensional statistic $T(X)$ without losing *any* statistical information about $theta$? Sufficiency formalizes lossless compression via conditional distributions.

#recall("Conditional expectation and Radon\u{2013}Nikodym")[
  From @ps-u1-def-condexp, for any event $A$ and statistic $T$, the conditional probability $P_(theta)(A | T) = E_(theta)[1_A | sigma(T)]$ is a $sigma(T)$-measurable function matching $P_(theta)(A inter B)$ when integrated over any $B in sigma(T)$. In a dominated model with densities $f_theta = frac(dif P_theta, dif mu)$ (#part-ref(<ra-u07-thm-rn>, [Part VI Radon--Nikodym theorem])), all laws share a common reference measure $mu$.
]

#definition("Sufficiency")[
  A statistic $T : cal(X) -> cal(T)$ is *sufficient* for $theta$ if the conditional distribution of the data $X$ given $T$ can be chosen independently of $theta$ (up to $P_theta$-almost-sure equivalence):
  $
    T "is sufficient for" theta &<=> forall A in cal(A), exists "measurable" q_A : cal(T) -> [0, 1], \
    &quad forall theta in Theta, quad P_(theta)(A | T) = q_(A)(T) quad P_theta"-a.s."
  $
  Notice that $q_A$ is chosen before quantifying over $theta in Theta$ and therefore cannot depend on $theta$.
] <ps-u3-def-sufficient>

Checking sufficiency directly from conditional laws for every event $A$ can be tedious. In dominated families, the Fisher--Neyman factorization theorem reduces sufficiency to factoring the density $f_(theta)(x)$ cleanly into a piece involving $theta$ only through $T(x)$ and a piece involving $x$ free of $theta$.

#theorem("Fisher\u{2013}Neyman factorization")[
  In a dominated family $(f_theta : theta in Theta)$ relative to a sigma-finite measure $mu$ on standard Borel sample and statistic spaces, $T$ is sufficient for $theta$ if and only if there exist nonnegative measurable functions $h$ (independent of $theta$) and $g_theta$ factoring each density:
  $
    T "is sufficient for" theta &<=> exists "measurable" h : cal(X) -> [0, infinity), forall theta in Theta, \
    &quad exists "measurable" g_theta : cal(T) -> [0, infinity), \
    &quad f_(theta)(x) = g_(theta)(T(x)) h(x) quad mu"-a.e."
  $
] <ps-u3-thm-factorization>

#proof-sketch[
  In the discrete countable case (with $mu$ counting measure), both directions are elementary. If $f_(theta)(x) = g_(theta)(T(x)) h(x)$, summing over the fiber $T^(-1)({t})$ gives $P_(theta)(T = t) = g_(theta)(t) sum_(y : T(y) = t) h(y)$. Whenever $P_(theta)(T = t) > 0$, dividing cancels $g_(theta)(t)$:
  $ P_(theta)(X = x | T = t) = cases(frac(h(x), sum_(y : T(y) = t) h(y)) & "if" T(x) = t, 0 & "otherwise,") $
  which does not depend on $theta$. Conversely, if $q(x | t) := P_(theta)(X = x | T = t)$ is independent of $theta$, then $f_(theta)(x) = P_(theta)(T = T(x)) q(x | T(x)) = g_(theta)(T(x)) h(x)$ with $g_(theta)(t) = P_(theta)(T = t)$ and $h(x) = q(x | T(x))$. On general uncountable Borel spaces, the same logic uses Radon--Nikodym densities and existence of regular conditional distributions $P_(theta)(dot | T = t)$; the measure-theoretic construction of those regular conditional kernels and null-set coherence across uncountable $Theta$ is omitted here---see Casella & Berger, *Statistical Inference*, 2nd ed. (2002), and Billingsley, *Probability and Measure*, 3rd ed. (1995).
]

#example("Sufficient statistics in Bernoulli and Normal samples")[
  + *Bernoulli total count:* For $n$ i.i.d. $"Bernoulli"(theta)$ variables, put $S(x) = sum_(i=1)^n x_i$. The joint mass factors as
    $ f_theta^(n)(x) = theta^(S(x)) (1 - theta)^(n - S(x)) dot 1, $
    so @ps-u3-thm-factorization proves $S$ is sufficient. Directly, given $S = s$, every binary vector with $s$ ones has equal conditional probability $binom(n, s)^(-1)$, independent of $theta$.
  + *Normal mean and variance:* Expanding
    $ sum_(i=1)^n (x_i - mu)^2 = sum_(i=1)^n (x_i - overline(x))^2 + n(overline(x) - mu)^2 $
     in @ps-u3-ex-binom-model shows via @ps-u3-thm-factorization that $T(x) = (overline(x), sum_(i=1)^n (x_i - overline(x))^2)$ is sufficient for $(mu, sigma^2)$. For $n >= 2$ and unknown $sigma^2$, $overline(X)$ is not sufficient: the normal contrast $X_1 - X_2$ is independent of $overline(X)$ and has distribution $"Normal"(0, 2 sigma^2)$, so its conditional law still depends on $sigma^2$. For $n = 1$, $overline(X) = X_1$ is sufficient.
] <ps-u3-ex-sufficiency>

When the log-likelihood is smooth in $theta$, its gradient---the score---measures sensitivity to small parameter changes. Its second moment is the Fisher information; in regular models with centered score this is its variance or covariance.

#definition("Score and Fisher information")[
  On an open parameter set $Theta subset.eq RR^d$, the *score* is $U_(theta)(X) = nabla_theta ell_(X)(theta)$ where the density is positive and differentiable. If the score is square-integrable, the *Fisher information* is
  $ I_(n)(theta) = E_(theta)[U_(theta)(X) U_(theta)(X)^T]. $
  For a scalar parameter, $I_(n)(theta) = E_(theta)[U_(theta)(X)^2]$. Whenever regularity conditions permit differentiating twice under the integral sign in $integral f_(theta)(x) dif mu(x) = 1$, we obtain $E_(theta)[U_(theta)(X)] = 0$ and the second-derivative identity $I_(n)(theta) = -E_(theta)[nabla_theta^2 ell_(X)(theta)]$; these identities are not automatic without interchange hypotheses.
] <ps-u3-def-information>

#example("Fisher information for Bernoulli versus Uniform(0, theta)")[
  For a single $"Bernoulli"(theta)$ trial with $theta in (0, 1)$, $ell_(x)(theta) = x log theta + (1 - x) log(1 - theta)$ gives score $U_(theta)(x) = (x - theta) / (theta(1 - theta))$. Direct calculation confirms $E_(theta)[U_theta] = 0$, and
  $ I_1(theta) = op("Var")_(theta)(X) / (theta^2 (1 - theta)^2) = 1 / (theta(1 - theta)) = -E_(theta)[ell''_(X)(theta)]. $
  Notice how $I_1(theta) -> infinity$ as $theta -> 0$ or $1$, reflecting extreme sensitivity near the boundary. By contrast, for $X tilde.op "Uniform"(0, theta)$ ($f_(theta)(x) = theta^(-1) 1_(0 < x < theta)$), on the support $0 < x < theta$ we have $ell'_(x)(theta) = -1/theta$, so $E_(theta)[U_theta] = -1/theta != 0$: parameter-dependent support invalidates differentiation under the integral sign.
] <ps-u3-ex-fisher-calc>

== Estimators, risk, and classical bounds <ps-u3-sec-estimators>

Given an unknown target quantity $tau(theta)$, how do we compare competing estimators $delta(X)$? Measuring average squared error splits cleanly into variance plus squared bias.

#definition("Estimand, estimator, bias, and MSE")[
  An *estimand* is the target $tau(theta)$ (or a specified functional of the data law), and an *estimator* is a measurable statistic $delta(X)$ used to estimate it. When the relevant moments exist, its *bias*, *unbiasedness*, *variance*, and *mean squared error* are given by
  $
    op("Bias")_(theta)(delta) &= E_(theta)[delta] - tau(theta), \
    delta "is unbiased for" tau(theta) &<=> forall theta in Theta, quad E_(theta)[delta] = tau(theta), \
    op("Var")_(theta)(delta) &= E_(theta)[(delta - E_(theta)[delta])^2], \
    op("MSE")_(theta)(delta) &= E_(theta)[(delta - tau(theta))^2].
  $
] <ps-u3-def-estimator>

#proposition("Bias\u{2013}variance decomposition")[
  If $E_(theta)[delta^2] < infinity$, then
  $ op("MSE")_(theta)(delta) = op("Var")_(theta)(delta) + op("Bias")_(theta)(delta)^2. $
] <ps-u3-prop-mse>

#proof[
  Write $delta - tau(theta) = (delta - E_(theta)[delta]) + (E_(theta)[delta] - tau(theta))$. Squaring and taking expectations gives
  $
    op("MSE")_(theta)(delta)
    &= E_(theta)[(delta - E_(theta)[delta])^2] + 2(E_(theta)[delta] - tau(theta)) E_(theta)[delta - E_(theta)[delta]] \
    &quad + (E_(theta)[delta] - tau(theta))^2.
  $
  The middle cross term vanishes because $E_(theta)[delta - E_(theta)[delta]] = 0$, leaving $op("Var")_(theta)(delta) + op("Bias")_(theta)(delta)^2$.
]

#example("Biased and unbiased estimates of a Bernoulli probability")[
  For $X_1, dots, X_n$ i.i.d. $"Bernoulli"(theta)$, the sample mean $overline(X) = S/n$ is unbiased with $op("MSE")_(theta)(overline(X)) = theta(1 - theta)/n$. The shrinkage estimator $delta_c = (S + c) / (n + 2 c)$ ($c > 0$) has bias $c(1 - 2 theta) / (n + 2 c)$ and variance $n theta(1 - theta) / (n + 2 c)^2$. For instance, at $n = 10$ and $c = 1$:
  $ op("MSE")_(1/2)(delta_1) = 5 / 288 < 1 / 40 = op("MSE")_(1/2)(overline(X)), quad op("MSE")_0(overline(X)) = 0 < 1 / 144 = op("MSE")_0(delta_1). $
  Neither estimator dominates uniformly across $[0, 1]$.
] <ps-u3-ex-bias>

If we fix an estimator $delta(X)$ that depends on information beyond a sufficient statistic $T$, conditioning on $T$ systematically improves---or never worsens---mean squared error without requiring knowledge of $theta$.

#theorem("Rao\u{2013}Blackwell improvement")[
  Let $T$ be sufficient for $theta$, and let $delta$ be an estimator of $tau(theta)$ with finite second moment under every $theta in Theta$. Define the Rao--Blackwell estimator $delta^*(T) = E_(theta)[delta | T]$. Because $T$ is sufficient, a version of $delta^*(T)$ can be chosen independently of $theta$; it has the same expectation as $delta$ and satisfies
  $ op("Var")_(theta)(delta^*) <= op("Var")_(theta)(delta), quad op("MSE")_(theta)(delta^*) <= op("MSE")_(theta)(delta), $
  for every $theta in Theta$ (preserving unbiasedness whenever $delta$ is unbiased), with strict inequality whenever $P_(theta)(delta != delta^*(T)) > 0$.
] <ps-u3-thm-rao-blackwell>

#proof[
  *Proof strategy.* Invoke sufficiency so $E_(theta)[delta | T]$ defines a parameter-free statistic, verify preservation of the mean by total expectation, and apply the $L^2$ orthogonal projection / total variance theorem (@ps-u1-thm-projection and @ps-u1-prop-total-variance) to conclude variance and MSE reduction.

   For a nonnegative simple function of the sample, @ps-u3-def-sufficient and linearity give a parameter-free version of its conditional expectation. Approximate each of $delta^+$ and $delta^-$ by an increasing sequence of such functions and take the measurable limit superior of the corresponding conditional versions. For each $theta$ this agrees almost surely with conditional monotone convergence; both limits are finite $P_theta$-a.s. by integrability. Taking their difference, set to zero wherever a limit is infinite, defines $delta^*(T)$ independently of $theta$. By total expectation (@ps-u1-prop-condexp-calculus), $E_(theta)[delta^*(T)] = E_(theta)[delta]$, so $op("Bias")_(theta)(delta^*) = op("Bias")_(theta)(delta)$. Moreover, by @ps-u1-prop-total-variance applied with $cal(G) = sigma(T)$ under $P_theta$,
  $ op("Var")_(theta)(delta) = E_(theta)[op("Var")_(theta)(delta | T)] + op("Var")_(theta)(delta^*), $
  and since $op("Var")_(theta)(delta | T) >= 0$ a.s., we obtain $op("Var")_(theta)(delta^*) <= op("Var")_(theta)(delta)$, with equality only when $delta = delta^*(T)$ $P_theta$-a.s. Applying @ps-u3-prop-mse with identical bias gives
  $
    op("MSE")_(theta)(delta^*)
    &= op("Var")_(theta)(delta^*) + op("Bias")_(theta)(delta)^2 \
    &<= op("Var")_(theta)(delta) + op("Bias")_(theta)(delta)^2 = op("MSE")_(theta)(delta).
  $
]

#example("Rao\u{2013}Blackwellizing a single Bernoulli trial")[
  For $X_1, dots, X_n$ i.i.d. $"Bernoulli"(theta)$, the crude estimator $delta_0(X) = X_1$ is unbiased for $theta$ with variance $theta(1 - theta)$. Conditioning on the sufficient statistic $S = sum_(i=1)^n X_i$ (@ps-u3-ex-sufficiency) symmetry gives
  $ E[X_1 | S = s] = 1 / n sum_(i=1)^n E[X_i | S = s] = s / n, $
  recovering the sample mean $overline(X)$ whose variance $theta(1 - theta)/n$ improves on $delta_0$ by a factor of $n$.
] <ps-u3-ex-rao-blackwell>

Rao--Blackwell guarantees that any optimal unbiased estimator should depend only on a sufficient statistic $T$. When $T$ is also *complete*---admitting no nontrivial unbiased estimators of zero---there is at most one unbiased function of $T$, making it uniformly best among all unbiased estimators.

#definition("Complete statistic")[
  A statistic $T$ is *complete* for the model $(P_theta : theta in Theta)$ if no nontrivial integrable function of $T$ has expectation identically zero across $Theta$:
  $
    forall "measurable" g, quad &(forall theta in Theta, E_(theta)[abs(g(T))] < infinity and E_(theta)[g(T)] = 0) \
    &==> forall theta in Theta, quad P_(theta)(g(T) = 0) = 1.
  $
] <ps-u3-def-complete>

#example("Completeness of the binomial sum versus an incomplete pair")[
  For $n$ i.i.d. $"Bernoulli"(theta)$ trials with $theta in (0, 1)$, suppose $E_(theta)[g(S)] = 0$ for all $theta in (0, 1)$. Setting $rho = theta / (1 - theta) in (0, infinity)$ gives
  $ (1 - theta)^n sum_(s=0)^n g(s) binom(n, s) rho^s = 0 quad forall rho > 0. $
  A polynomial vanishing on $(0, infinity)$ has all coefficients zero, forcing $g(s) = 0$ for all $s = 0, dots, n$; thus $S$ is complete. By contrast, for $n = 2$ i.i.d. $"Normal"(theta, 1)$ observations, the statistic $T(X) = X_1 - X_2 tilde.op "Normal"(0, 2)$ has $E_(theta)[T] = 0$ for every $theta in RR$, so $g(t) = t$ yields $E_(theta)[g(T)] = 0$ even though $P_(theta)(T = 0) = 0$; hence $X_1 - X_2$ is not complete.
] <ps-u3-ex-completeness>

#theorem("Lehmann\u{2013}Scheff\u{00E9} theorem")[
  If $T$ is complete and sufficient and $delta(T)$ is an unbiased estimator of $tau(theta)$ with finite variance under every $theta in Theta$, then $delta(T)$ is the unique uniformly minimum-variance unbiased (UMVU) estimator among all finite-variance unbiased estimators of $tau(theta)$: for every unbiased estimator $eta$ of $tau(theta)$ with finite variance under every $theta in Theta$,
  $ forall theta in Theta, quad op("Var")_(theta)(delta(T)) <= op("Var")_(theta)(eta), $
  with equality at $theta$ only when $eta = delta(T)$ $P_theta$-a.s.
] <ps-u3-thm-lehmann-scheffe>

#proof[
  *Proof strategy.* Apply Rao--Blackwell (@ps-u3-thm-rao-blackwell) to any competing unbiased finite-variance estimator $eta$, use completeness to identify $E[eta | T]$ with $delta(T)$ almost surely, and infer uniqueness from the strict-inequality clause of Rao--Blackwell.

  Let $eta$ be any unbiased estimator of $tau(theta)$ with $E_(theta)[eta^2] < infinity$ for all $theta in Theta$. By @ps-u3-thm-rao-blackwell, $eta^*(T) := E[eta | T]$ is a parameter-free statistic satisfying $E_(theta)[eta^*(T)] = tau(theta)$ and $op("Var")_(theta)(eta^*(T)) <= op("Var")_(theta)(eta)$ for every $theta$. Since $E_(theta)[eta^*(T) - delta(T)] = tau(theta) - tau(theta) = 0$ for all $theta in Theta$, completeness of $T$ (@ps-u3-def-complete) forces $P_(theta)(eta^*(T) = delta(T)) = 1$ for every $theta$. Hence
  $ op("Var")_(theta)(delta(T)) = op("Var")_(theta)(eta^*(T)) <= op("Var")_(theta)(eta) quad forall theta in Theta. $
  If another unbiased estimator $eta$ attains equality $op("Var")_(theta)(eta) = op("Var")_(theta)(delta(T))$ at some $theta$, then $op("Var")_(theta)(eta) = op("Var")_(theta)(eta^*(T))$, so the total-variance equality in @ps-u3-thm-rao-blackwell forces $E_(theta)[(eta - eta^*(T))^2] = 0$, hence $eta = eta^*(T) = delta(T)$ $P_theta$-a.s.
]

Even without finding a complete sufficient statistic, smoothness of the likelihood places a universal lower bound on the variance of any unbiased estimator in terms of Fisher information.

#theorem("Cram\u{00E9}r\u{2013}Rao lower bound, scalar form")[
  Let $X$ have density $f_theta$ relative to a fixed measure $mu$, with $theta$ in an open interval $Theta subset.eq RR$. Assume: (i) the support ${x : f_(theta)(x) > 0}$ is independent of $theta$ up to $mu$-null sets; (ii) $f_(theta)(x)$ is differentiable in $theta$ for $mu$-a.e. $x$; (iii) differentiation may be interchanged with integration so that $E_(theta)[U_theta] = 0$ and $frac(dif E_(theta)[delta], dif theta) = E_(theta)[delta U_theta]$; and (iv) $delta$ and $U_theta$ are square-integrable, with $0 < I(theta) = E_(theta)[U_theta^2] < infinity$. If $tau(theta) := E_(theta)[delta]$ is differentiable, then
  $ op("Var")_(theta)(delta) >= (tau'(theta))^2 / I(theta). $
  In particular, for any unbiased estimator of $theta$ ($tau(theta) = theta$), $op("Var")_(theta)(delta) >= 1 / I(theta)$. For $n$ independent identically distributed observations under the same conditions, the joint information is $I_(n)(theta) = n I_1(theta)$. Vector versions require a nonsingular information matrix and yield a positive-semidefinite covariance bound.
] <ps-u3-thm-cramer-rao>

#proof[
  *Proof strategy.* Express $tau'(theta)$ as the covariance $op("Cov")_(theta)(delta, U_theta)$ via the interchange hypotheses, then apply the Cauchy--Schwarz inequality (#part-ref(<co4-u4-lem-cs>, [Part VI Cauchy--Schwarz])) in $L^2(P_theta)$.

  By assumption (iii), $E_(theta)[U_theta] = 0$ and $tau'(theta) = E_(theta)[delta U_theta]$, so
  $
    op("Cov")_(theta)(delta, U_theta) &= E_(theta)[(delta - tau(theta)) U_theta] \
                                    &= E_(theta)[delta U_theta] - tau(theta) E_(theta)[U_theta] = tau'(theta).
  $
  Applying Cauchy--Schwarz in $L^2(P_theta)$ to $delta - tau(theta)$ and $U_theta$ gives
  $
    (tau'(theta))^2 = op("Cov")_(theta)(delta, U_theta)^2
    &<= op("Var")_(theta)(delta) op("Var")_(theta)(U_theta) \
    &= op("Var")_(theta)(delta) I(theta).
  $
  Since $I(theta) > 0$, dividing by $I(theta)$ yields $op("Var")_(theta)(delta) >= (tau'(theta))^2 / I(theta)$.

  For $n$ i.i.d. observations, $ell_(X)(theta) = sum_(i=1)^n log f_(theta)(X_i)$, so the total score is $U_theta^(n) = sum_(i=1)^n U_(theta, i)$, where the individual scores $U_(theta, i)$ are independent and satisfy $E_(theta)[U_(theta, i)] = 0$ and $op("Var")_(theta)(U_(theta, i)) = I_1(theta)$. By @ps-u1-prop-var-cov,
  $ I_(n)(theta) = op("Var")_(theta)(sum_(i=1)^n U_(theta, i)) = sum_(i=1)^n op("Var")_(theta)(U_(theta, i)) = n I_1(theta). $
]

#example("Achieving Cram\u{00E9}r\u{2013}Rao versus breaking support regularity")[
  + *Achieving the bound:* For $n$ i.i.d. $"Bernoulli"(theta)$ trials, @ps-u3-ex-fisher-calc gives $I_1(theta) = (theta(1 - theta))^(-1)$, so $I_(n)(theta) = n / (theta(1 - theta))$. The Cram#("\u{00E9}")r--Rao lower bound for unbiased estimators of $theta$ is $theta(1 - theta) / n$, which $overline(X) = S/n$ achieves with exact equality.
  + *Breaking hypothesis (i):* For $X_1, dots, X_n$ i.i.d. $"Uniform"(0, theta)$, the support $(0, theta)$ depends on $theta$. Writing $M_n = max_i X_i$, one checks $P_(theta)(M_n <= t) = (t/theta)^n$ on $(0, theta)$, giving $E_(theta)[M_n] = n theta / (n + 1)$ and $op("Var")_(theta)(M_n) = n theta^2 / ((n + 1)^2 (n + 2))$. The unbiased rescaling $delta(X) = (n + 1) M_n / n$ has variance $theta^2 / (n(n + 2)) = O(n^(-2))$, beating the regular $O(n^(-1))$ rate because hypothesis (i) fails.
] <ps-u3-ex-cramer-rao-break>

== Confidence intervals, tests, and p-values <ps-u3-sec-tests>

Point estimates carry no measure of uncertainty. Confidence intervals and hypothesis tests quantify sampling uncertainty over repeated draws at fixed $theta$---and turn out to be dual faces of the same acceptance regions.

#definition("Confidence set and confidence interval")[
  A $(1 - alpha)$ *confidence set* (or *confidence procedure*) for $tau(theta)$ is a data-dependent set $C(X) subset.eq RR$ (or $Theta$) satisfying finite-sample *coverage*
  $ forall theta in Theta, quad P_(theta)(tau(theta) in C(X)) >= 1 - alpha. $
  When every realization $C(x)$ is an interval, $C(X)$ is a $(1 - alpha)$ *confidence interval*. The probability is over repeated samples at fixed $theta$; after observing data $x$, $C(x)$ is deterministic and either contains $tau(theta)$ or does not. We distinguish *finite-sample validity*---where the non-asymptotic bound $P_(theta)(tau(theta) in C(X)) >= 1 - alpha$ holds for every $theta in Theta$ at the fixed sample size (often called "exact" in contrast to large-sample approximations)---from *exact equal coverage*, meaning $P_(theta)(tau(theta) in C(X)) = 1 - alpha$ for all $theta in Theta$. *Asymptotic coverage* $1 - alpha$ means $forall theta in Theta, liminf_(n -> infinity) P_(theta)(tau(theta) in C_(n)(X)) >= 1 - alpha$ under named assumptions.
] <ps-u3-def-ci>

#example("Test inversion and the Clopper\u{2013}Pearson binomial interval")[
  Let $S$ be the number of successes in $n$ independent $"Bernoulli"(theta)$ trials, and fix $0 < alpha < 1$. For *any* family of level-$alpha$ tests rejecting $H_0 : theta = theta_0$ on $R(theta_0) subset.eq {0, dots, n}$ with $P_(theta_0)(S in R(theta_0)) <= alpha$, inverting the acceptance regions gives $C(S) = {theta_0 in [0, 1] : S in.not R(theta_0)}$. Since $theta in C(S)$ iff $S in.not R(theta)$, coverage satisfies
  $ P_(theta)(theta in C(S)) = 1 - P_(theta)(S in R(theta)) >= 1 - alpha quad forall theta in [0, 1]. $
  An arbitrary family $R(theta_0)$ guarantees a finite-sample confidence *set*, not necessarily an interval. To obtain a confidence *interval* (the Clopper--Pearson interval), take the equal-tailed rejection set
  $ R(theta_0) = {s in {0, dots, n} : P_(theta_0)(S <= s) < alpha / 2 "or" P_(theta_0)(S >= s) < alpha / 2}. $
  Because $s |-> P_(theta_0)(S <= s)$ is nondecreasing and $s |-> P_(theta_0)(S >= s)$ is nonincreasing, each tail event has probability at most $alpha / 2$, so $P_(theta_0)(S in R(theta_0)) <= alpha$. For a realized count $s$, the inverted set is
  $ C(s) = {theta_0 in [0, 1] : P_(theta_0)(S >= s) >= alpha / 2 "and" P_(theta_0)(S <= s) >= alpha / 2}. $
  By coupling $X_i = 1_(U_i <= theta_0)$ for i.i.d. $"Uniform"(0, 1)$ variables $U_i$ (or directly from the polynomial tail sums), $theta_0 |-> P_(theta_0)(S >= s)$ is continuous and nondecreasing on $[0, 1]$ while $theta_0 |-> P_(theta_0)(S <= s)$ is continuous and nonincreasing on $[0, 1]$. Thus the two inequalities cut out closed subintervals $[underline(theta)(s), 1]$ and $[0, overline(theta)(s)]$, whose intersection is a closed interval $[underline(theta)(s), overline(theta)(s)]$ (nonempty because $P_(theta_0)(S >= s) + P_(theta_0)(S <= s) = 1 + P_(theta_0)(S = s) >= 1 > alpha$, so the two intervals must overlap). Here "exact" means *finite-sample valid* for every $n$ without normal approximation---not equal coverage, since discreteness of $S$ generally forces $P_(theta)(theta in C(S)) > 1 - alpha$.
] <ps-u3-ex-ci>

#definition("Test, errors, and p-value")[
  A *test* of a null hypothesis $H_0 : theta in Theta_0$ against an alternative $H_1 : theta in Theta_1$ is a measurable rejection rule $phi(X) in {0, 1}$; a *randomized test* allows $phi(X) in [0, 1]$ as a rejection probability. *Type I error* is rejecting when $H_0$ is true, controlled by the *size*; *Type II error* at $theta in Theta_1$ is $E_(theta)[1 - phi]$, and *power* at $theta in Theta_1$ is $E_(theta)[phi]$. A *p-value* $p(X)$ is, under a specified null and test statistic, the null probability of an outcome at least as extreme against $H_0$ as the observed outcome under a declared ordering:
  $
    op("size")(phi) &= sup_(theta in Theta_0) E_(theta)[phi], \
    op("power")_(phi)(theta) &= E_(theta)[phi] = 1 - E_(theta)[1 - phi] quad (theta in Theta_1), \
    p(X) "is a valid p-value" &<=> forall theta in Theta_0, forall alpha in [0, 1], \
    &quad P_(theta)(p(X) <= alpha) <= alpha.
  $
] <ps-u3-def-test>

When testing one simple distribution $P_0$ against one simple alternative $P_1$, how should we spend a fixed Type I error budget $alpha$ to maximize power under $P_1$? Just as a greedy knapsack choice picks items with highest value-to-cost ratio $f_1 / f_0$, the Neyman--Pearson lemma proves that thresholding the likelihood ratio is optimal.

#theorem("Neyman\u{2013}Pearson lemma")[
  Let $P_0, P_1$ be simple hypotheses with densities $f_0, f_1$ relative to a common sigma-finite measure $mu$, and let $0 < alpha < 1$. A randomized test is a measurable $phi$ with values in $[0, 1]$, and its size is $E_0[phi]$. Choose $c >= 0$ and $r in [0, 1]$ so that $phi^*$ has size $E_0[phi^*] = alpha$, rejecting ($phi^*(x) = 1$) when $f_1(x) > c f_0(x)$, accepting ($phi^*(x) = 0$) when $f_1(x) < c f_0(x)$, and rejecting with probability $r$ when $f_1(x) = c f_0(x)$ (in particular, where $f_0(x) = 0 < f_1(x)$, $f_1(x) > c f_0(x)$ holds for every $c >= 0$, so $phi^*(x) = 1$). Then $phi^*$ is most powerful among all tests $phi$ of size at most $alpha$:
  $
    forall "measurable" phi : cal(X) -> [0, 1], quad (E_0[phi] <= alpha ==> E_1[phi] <= E_1[phi^*]).
  $
] <ps-u3-thm-neyman-pearson>

#proof[
  *Proof strategy.* Verify the existence of $(c, r)$ achieving exact size $alpha$ by monotonicity and right-continuity of $H(t) = P_0(f_1 > t f_0)$, then prove $(phi(x) - phi^*(x))(f_1(x) - c f_0(x)) <= 0$ pointwise everywhere and integrate against $mu$.

  First check that $(c, r)$ exists: the function $H(t) := P_0(f_1 > t f_0)$ for $t >= 0$ is nonincreasing and right-continuous (by continuity of $P_0$ from above/below, exactly as in @ps-u1-prop-cdf-properties), with $H(0) <= 1$. Because
  $ P_0(f_0 = 0) = integral_({f_0 = 0}) f_0 dif mu = 0, $
  we also have $lim_(t -> infinity) H(t) = P_0(f_0 = 0, f_1 > 0) = 0$. Setting $c = inf{t >= 0 : H(t) <= alpha}$ gives $H(c) <= alpha <= H(c-)$ (with $H(0-) := 1$). If $P_0(f_1 = c f_0) = H(c-) - H(c) = 0$, take $r = 0$; otherwise set $r = (alpha - H(c)) / (P_0(f_1 = c f_0)) in [0, 1]$, giving $E_0[phi^*] = H(c) + r P_0(f_1 = c f_0) = alpha$.

  Now let $phi : cal(X) -> [0, 1]$ be any measurable test with $E_0[phi] <= alpha$. Check the sign of $(phi(x) - phi^*(x))(f_1(x) - c f_0(x))$ at every $x in cal(X)$:
  - Where $f_1(x) > c f_0(x)$, we have $phi^*(x) = 1 >= phi(x)$, so $phi(x) - phi^*(x) <= 0$ and $f_1(x) - c f_0(x) > 0$.
  - Where $f_1(x) < c f_0(x)$, we have $phi^*(x) = 0 <= phi(x)$, so $phi(x) - phi^*(x) >= 0$ and $f_1(x) - c f_0(x) < 0$.
  - Where $f_1(x) = c f_0(x)$, the second factor is zero.
  In every case, $(phi(x) - phi^*(x))(f_1(x) - c f_0(x)) <= 0$ everywhere. Integrating against $mu$ and substituting $E_0[phi^*] = alpha$ gives
  $ E_1[phi] - E_1[phi^*] <= c (E_0[phi] - E_0[phi^*]) = c (E_0[phi] - alpha) <= 0, $
  because $c >= 0$ and $E_0[phi] <= alpha$. Hence $E_1[phi] <= E_1[phi^*]$.
]

A p-value is *not* $P(H_0 | "data")$ and is *not* the probability that "chance alone" produced the observation; statistical significance also does not measure practical effect size. A fixed threshold $alpha$ bounds a long-run Type I error rate under the null model without assigning a posterior probability to a hypothesis.

#example("Normal mean with known variance and optimal test")[
  If $X_1, dots, X_n$ are i.i.d. $"Normal"(mu, sigma^2)$ with known $sigma > 0$, then $overline(X)$ is exactly $"Normal"(mu, sigma^2 / n)$, so $Z = sqrt(n)(overline(X) - mu) / sigma$ has the parameter-free $"Normal"(0, 1)$ distribution. Inverting the two-sided acceptance event $abs(Z) <= z_(1 - alpha/2)$ (where $z_q$ is the standard normal quantile) produces the exact $(1 - alpha)$ confidence interval
  $ overline(X) plus.minus z_(1 - alpha/2) sigma / sqrt(n). $
  Testing $H_0 : mu = mu_0$ against $H_1 : mu = mu_1 > mu_0$ via @ps-u3-thm-neyman-pearson gives log likelihood ratio
  $ log (frac(f_(mu_1)^(n)(x), f_(mu_0)^(n)(x))) = (n (mu_1 - mu_0) / sigma^2) (overline(x) - (mu_1 + mu_0) / 2), $
  which increases strictly in $overline(x)$ for every $mu_1 > mu_0$. Rejecting when $(overline(X) - mu_0) / (sigma / sqrt(n)) >= z_(1 - alpha)$ is therefore uniformly most powerful against all alternatives $mu_1 > mu_0$. Unknown $sigma$ requires a Student-$t$ reference distribution and additional modeling; the normal quantile $z$ is not justified in that case.
] <ps-u3-ex-normal>

#example("Base-rate contrast: p-value versus posterior probability")[
  Suppose a screening test for a rare hypothesis $H_1$ ($P(H_1) = 0.01$, $P(H_0) = 0.99$) has Type I error size $alpha = 0.05$ and power $0.95$. When the binary test result is the statistic and positive is the more extreme outcome, the simple-null p-value of a positive is $0.05$, yet Bayes' rule gives
  $ P(H_0 | "positive") = (0.99 dot 0.05) / (0.99 dot 0.05 + 0.01 dot 0.95) = 495 / 590 approx 0.839. $
  Even though the frequentist error rate under $H_0$ is $5\%$, $H_0$ remains over $83\%$ likely under the stated prior---confirming that a p-value is never $P(H_0 | "data")$.
] <ps-u3-ex-pvalue-bayes>

== Consistency and large-sample approximations <ps-u3-sec-asymptotics>

Outside exponential and Gaussian models, exact finite-sample distributions are rarely tractable. Asymptotic theory studies whether an estimator concentrates around the true parameter as $n -> infinity$ and characterizes the rescaled fluctuation distribution.

#recall("Convergence modes, Slutsky, and CLT")[
  From @ps-u1-def-convergence, convergence in probability on $RR^m$ ($P(norm(W_n - W) > epsilon) -> 0$) governs consistency, whereas convergence in distribution ($=>$) governs scaled fluctuations. By @ps-u1-thm-clt, i.i.d. real variables with mean $mu$ and variance $0 < sigma^2 < infinity$ satisfy $sqrt(n)(overline(X)_n - mu)/sigma => "Normal"(0, 1)$. On $RR^m$, convergence in distribution $W_n => W$ is characterized by the Portmanteau property noted in the proof sketch of @ps-u1-thm-slutsky-cmt: $E[h(W_n)] -> E[h(W)]$ for every bounded continuous $h : RR^m -> RR$ (which reduces on $RR$ to CDF convergence at continuity points of $F_W$).
]

#definition("Consistency and asymptotic normality")[
  A sequence of estimators $hat(theta)_n$ is *consistent* at $theta$ if it converges in $P_theta$-probability to $theta$, and *asymptotically normal* with covariance scale $V(theta) / n$ if its scaled fluctuations converge in distribution under $P_theta$ to $"Normal"(0, V(theta))$:
  $
    hat(theta)_n "consistent at" theta &<=> forall epsilon > 0, quad lim_(n -> infinity) P_(theta)(norm(hat(theta)_n - theta) > epsilon) = 0, \
    sqrt(n)(hat(theta)_n - theta) &=> "Normal"(0, V(theta)) quad ("under" P_theta).
  $
] <ps-u3-def-consistency>

#proposition("A basic consistency check")[
  For i.i.d. observations with finite mean $mu$ and finite variance $sigma^2$, $overline(X)_n$ is consistent for $mu$.
] <ps-u3-prop-wlln-consistent>

#proof[
  By @ps-u1-thm-wlln (via Chebyshev's inequality), $P(abs(overline(X)_n - mu) >= epsilon) <= sigma^2 / (n epsilon^2) -> 0$ for every $epsilon > 0$.
]

When an estimator $T_n$ is asymptotically normal and we report a smooth nonlinear transformation $g(T_n)$ (such as odds $p/(1 - p)$ or variance $p(1 - p)$), the first-order Delta method transfers asymptotic normality through the differential $D g(theta)$ (#part-ref(<ra-u03-def-frechet>, [Fr#("\u{00E9}")chet derivative in Part VI])). Before proving the Delta method in arbitrary dimension, we lift continuous mapping, tightness, and additive Slutsky from @ps-u1-thm-slutsky-cmt to $RR^m$.

#lemma("Multivariate continuous mapping, tightness, and additive Slutsky")[
  Let $W_n, W$ be $RR^m$-valued random vectors with $W_n => W$, and let $U_n, U, V_n$ be $RR^k$-valued random vectors.
  + *Continuous mapping:* If $f : RR^m -> RR^p$ is continuous everywhere, then $f(W_n) => f(W)$.
  + *Tightness:* For every $epsilon > 0$, there exists $M > 0$ such that $P(norm(W_n) > M) < epsilon$ for all sufficiently large $n$.
  + *Additive Slutsky:* If $U_n => U$ and $V_n -> 0$ in probability (meaning $P(norm(V_n) > delta) -> 0$ for every $delta > 0$), then $U_n + V_n => U$.
] <ps-u3-lem-multivar-slutsky>

#proof[
  *Proof strategy.* Use the Portmanteau characterization $E[h(W_n)] -> E[h(W)]$ for bounded continuous $h$: (1) follows by composition $h compose f$, (2) follows from a continuous radial cutoff $psi_M$, and (3) splits on whether $norm(U_n) <= M$ and $norm(V_n) <= delta$ using uniform continuity of $h$ on compact balls.

  For (1), if $h : RR^p -> RR$ is bounded and continuous, then $h compose f : RR^m -> RR$ is bounded and continuous, so $E[h(f(W_n))] -> E[h(f(W))]$.

  For (2), fix $epsilon > 0$. Since $inter.big_(j >= 1) {norm(W) > j} = emptyset$, continuity of probability from above gives $M > 0$ with $P(norm(W) > M / 2) < epsilon / 2$. Define the continuous bounded function $psi_(M)(w) = max(0, min(1, 2 - 2 norm(w) / M))$ on $RR^m$. Then $1_(norm(w) <= M / 2) <= psi_(M)(w) <= 1_(norm(w) <= M)$, so
  $ liminf_(n -> infinity) P(norm(W_n) <= M) >= lim_(n -> infinity) E[psi_(M)(W_n)] = E[psi_(M)(W)] >= P(norm(W) <= M / 2) > 1 - epsilon / 2. $
  Hence $P(norm(W_n) > M) < epsilon$ for all sufficiently large $n$.

  For (3), let $h : RR^k -> RR$ be bounded and continuous with $abs(h) <= B$, and fix $epsilon > 0$. By (2), choose $M > 0$ with $P(norm(U_n) > M) < epsilon$ for all large $n$. Because the closed ball ${u in RR^k : norm(u) <= M + 1}$ is compact, $h$ is uniformly continuous on it, so there exists $delta in (0, 1)$ such that $abs(h(u + v) - h(u)) < epsilon$ whenever $norm(u) <= M$ and $norm(v) <= delta$. Splitting on ${norm(U_n) <= M, norm(V_n) <= delta}$ and its complement gives, for all sufficiently large $n$,
  $
    abs(E[h(U_n + V_n)] - E[h(U_n)])
    &<= epsilon + 2 B (P(norm(U_n) > M) + P(norm(V_n) > delta)) \
    &< (1 + 4 B) epsilon.
  $
  Since $E[h(U_n)] -> E[h(U)]$ and $epsilon > 0$ is arbitrary, $E[h(U_n + V_n)] -> E[h(U)]$, proving $U_n + V_n => U$.
]

Armed with @ps-u3-lem-multivar-slutsky, the multivariate Delta method follows directly from differentiability of $g$ at $theta$, without needing global continuity of the remainder $R$.

#theorem("Sample-mean CLT and Delta method")[
  If $X_i$ are i.i.d. real random variables with $E[X_i] = mu$ and $0 < op("Var")(X_i) = sigma^2 < infinity$, then $sqrt(n)(overline(X)_n - mu) => "Normal"(0, sigma^2)$. Moreover, if a sequence $T_n in RR^d$ satisfies $sqrt(n)(T_n - theta) => Z tilde.op "Normal"(0, V)$ and $g : RR^d -> RR^k$ is Borel measurable and differentiable at $theta$ with Jacobian matrix $D g(theta)$, then
  $ sqrt(n)(g(T_n) - g(theta)) => "Normal"(0, D g(theta) V D g(theta)^T). $
] <ps-u3-thm-clt-delta>

#proof[
  *Proof strategy.* Invoke @ps-u1-thm-clt for the sample-mean CLT, write the Fr#("\u{00E9}")chet differentiability remainder $g(x) - g(theta) = D g(theta)(x - theta) + R(x) norm(x - theta)$, use @ps-u3-lem-multivar-slutsky to deduce $sqrt(n) norm(T_n - theta) = O_(P)(1)$ and $T_n -> theta$ in probability, conclude $R(T_n) -> 0$ in probability from continuity of $R$ at $theta$, and combine the linear term with the $o_(P)(1)$ remainder via @ps-u3-lem-multivar-slutsky.

  The sample-mean statement is @ps-u1-thm-clt scaled by $sigma$. For the Delta method, set $W_n = sqrt(n)(T_n - theta) in RR^d$ and define $R : RR^d -> RR^k$ by $R(theta) = 0$ and
  $ R(x) = (g(x) - g(theta) - D g(theta)(x - theta)) / norm(x - theta) quad (x != theta). $
  By #part-ref(<ra-u03-def-frechet>, [Fr#("\u{00E9}")chet differentiability]) of $g$ at $theta$, $lim_(x -> theta) R(x) = 0 = R(theta)$, so $R$ is continuous at $theta$ (though not necessarily elsewhere). Because $W_n => Z$, tightness in @ps-u3-lem-multivar-slutsky implies that for any $epsilon > 0$ there exists $M > 0$ such that $P(norm(W_n) > M) < epsilon$ for all large $n$. Consequently $T_n -> theta$ in probability: for any $delta > 0$, once $sqrt(n) > M / delta$,
  $ P(norm(T_n - theta) > delta) = P(norm(W_n) > sqrt(n) delta) <= P(norm(W_n) > M) < epsilon, $
  so $T_n - theta -> 0$ in probability (note that $T_n - theta$, not $Z$, has limit degenerate at $0$).

  Given any $eta > 0$, continuity of $R$ at $theta$ with $R(theta) = 0$ supplies $delta > 0$ such that $norm(R(x)) <= eta$ whenever $norm(x - theta) <= delta$. Thus $P(norm(R(T_n)) > eta) <= P(norm(T_n - theta) > delta) -> 0$, so $R(T_n) -> 0$ in probability. Combining this with tightness of $W_n$ gives, for any $eta > 0$ and $epsilon > 0$ with $M$ chosen as above,
  $ P(norm(R(T_n)) norm(W_n) > eta) <= P(norm(W_n) > M) + P(norm(R(T_n)) > eta / M) < 2 epsilon $
  for all sufficiently large $n$; thus $V_n := R(T_n) norm(W_n) -> 0$ in probability in $RR^k$. Finally, decompose
  $ sqrt(n)(g(T_n) - g(theta)) = D g(theta) W_n + R(T_n) norm(W_n). $
  Because $v |-> D g(theta) v$ is continuous everywhere from $RR^d$ to $RR^k$, continuous mapping in @ps-u3-lem-multivar-slutsky gives $D g(theta) W_n => D g(theta) Z tilde.op "Normal"(0, D g(theta) V D g(theta)^T)$, and additive Slutsky in @ps-u3-lem-multivar-slutsky with $V_n -> 0$ in probability yields
  $ sqrt(n)(g(T_n) - g(theta)) => D g(theta) Z tilde.op "Normal"(0, D g(theta) V D g(theta)^T). $
]

#reference-note[
  The classical sample-mean CLT is cited from @ps-u1-thm-clt (MIT OCW 18.600; Billingsley, *Probability and Measure*, 3rd ed., 1995), and weak convergence on $RR^m$ uses the Portmanteau characterization noted in the proof sketch of @ps-u1-thm-slutsky-cmt (Billingsley, *Probability and Measure*, 3rd ed., 1995). Given that characterization and #part-ref(<ra-u03-def-frechet>, [Part VI multivariable differentiability]), @ps-u3-lem-multivar-slutsky and the Delta method derivation above are complete and require measurability of $R$ but continuity only at $theta$ (one can alternatively invoke Billingsley's full multivariate continuous mapping theorem for functions continuous almost surely under the limit distribution).
]

#example("Delta method for sample Bernoulli variance and breakdown when g'(theta) = 0")[
  Let $hat(p)_n = overline(X)_n$ for i.i.d. $"Bernoulli"(p)$ trials ($0 < p < 1$), so $sqrt(n)(hat(p)_n - p) => "Normal"(0, p(1 - p))$. For $g(x) = x(1 - x)$, $g'(p) = 1 - 2 p$, so @ps-u3-thm-clt-delta gives
  $ sqrt(n)(hat(p)_n (1 - hat(p)_n) - p(1 - p)) => "Normal"(0, (1 - 2 p)^2 p(1 - p)). $
  When $p = 1/2$, $g'(1/2) = 0$, so the first-order limit degenerates to $0$: indeed $hat(p)_n (1 - hat(p)_n) - 1/4 = -(hat(p)_n - 1/2)^2$, which scales as $1/n$ rather than $1/sqrt(n)$ and requires second-order Taylor expansion.
] <ps-u3-ex-delta-degenerate>

In the regular setting below, the MLE has limiting normal variance equal to the Cram#("\u{00E9}")r--Rao bound at the $sqrt(n)$ scale. This is a statement about the limiting law, not by itself about convergence of variances.

#theorem("Asymptotic normality of the MLE \u{2014} regular-model theorem (cited result)")[
   Let the data be i.i.d. from an identifiable dominated scalar model, with true parameter $theta_0$ interior to an open parameter set. Assume the score at $theta_0$ is centered and has variance $0 < I_1(theta_0) < infinity$. Assume the log-likelihood is twice continuously differentiable near $theta_0$ almost surely and the normalized second derivative $n^(-1) ell''_(n)$ converges uniformly in probability there to a continuous function with value $-I_1(theta_0)$ at $theta_0$. If a consistent MLE satisfies the interior score equation with probability tending to one, then
  $ sqrt(n)(hat(theta)_n - theta_0) => "Normal"(0, I_1(theta_0)^(-1)). $
  This is a cited regular asymptotic result, not proved in full here; the hypotheses above are one sufficient formulation. Boundary parameters, non-identifiability, singular information, parameter-dependent support, or failure of consistency can produce different limits.
] <ps-u3-thm-mle-asymptotic>

#proof-sketch[
  Expand the normalized score equation $0 = n^(-1) ell'_(n)(hat(theta)_n)$ around $theta_0$ by Taylor's theorem:
  $ 0 = n^(-1) ell'_(n)(theta_0) + n^(-1) ell''_(n)(tilde(theta)_n)(hat(theta)_n - theta_0) $
  for an intermediate point $tilde(theta)_n$ between $hat(theta)_n$ and $theta_0$. Rearranging gives
  $ sqrt(n)(hat(theta)_n - theta_0) = (n^(-1/2) ell'_(n)(theta_0)) / (-n^(-1) ell''_(n)(tilde(theta)_n)). $
  By the CLT (@ps-u1-thm-clt), the numerator converges in distribution to $"Normal"(0, I_1(theta_0))$ because $E_(theta_0)[ell'_1(theta_0)] = 0$ and $op("Var")_(theta_0)(ell'_1(theta_0)) = I_1(theta_0)$. By consistency and uniform convergence of the normalized second derivative, the denominator converges in probability to $I_1(theta_0)$. Slutsky's theorem (@ps-u1-thm-slutsky-cmt) therefore yields
  $ sqrt(n)(hat(theta)_n - theta_0) => "Normal"(0, frac(I_1(theta_0), I_1(theta_0)^2)) = "Normal"(0, I_1(theta_0)^(-1)). $
  For conditions used to verify the uniform Hessian limit and consistency in models, see Casella & Berger, *Statistical Inference*, 2nd ed. (2002), and MIT OCW 18.05, Class 10.
]

#example("Asymptotic variance of the Exponential MLE")[
  For i.i.d. $"Exponential"(lambda)$ observations ($lambda > 0$), $ell_1(lambda) = log lambda - lambda X_1$, so $ell'_1(lambda) = lambda^(-1) - X_1$, $hat(lambda)_n = 1 / overline(X)_n$, and $I_1(lambda) = -E_(lambda)[ell''_1(lambda)] = lambda^(-2)$. By @ps-u3-thm-mle-asymptotic, $sqrt(n)(hat(lambda)_n - lambda) => "Normal"(0, lambda^2)$. Independently, applying the Delta method (@ps-u3-thm-clt-delta) with $g(x) = 1/x$ for $x > 0$ and $0$ otherwise ($g'(1/lambda) = -lambda^2$) to $sqrt(n)(overline(X)_n - 1/lambda) => "Normal"(0, lambda^(-2))$ yields the exact same limiting variance $(-lambda^2)^2 lambda^(-2) = lambda^2$.
] <ps-u3-ex-mle-exp>

== Bayesian inference <ps-u3-sec-bayes>

Frequentist procedures treat $theta$ as fixed and average over hypothetical repetitions of $X$. Bayesian inference treats $theta$ itself as a random variable endowed with a *prior* distribution $Pi$, and updates $Pi$ via Bayes' rule conditional on the observed sample $X = x$.

#definition("Prior, likelihood, posterior")[
   In a dominated Bayesian model, assign a *prior* probability measure $Pi$ on the measurable parameter space $Theta$ and use a jointly measurable likelihood density $(theta,x) |-> L_(x)(theta)$ relative to a common sigma-finite sample reference measure. A *posterior* version is given by
  $ Pi(A | x) = (integral_A L_(x)(theta) Pi(dif theta)) / (integral_Theta L_(x)(theta) Pi(dif theta)) $
  whenever the normalizing denominator is finite and positive. The prior and likelihood are distinct inputs; the posterior is a distribution conditional on the observed data and the stated prior--model pair.
] <ps-u3-def-bayes>

#example("Fully worked Beta\u{2013}Binomial update")[
  Suppose $X_1, dots, X_n$ are conditionally i.i.d. $"Bernoulli"(theta)$ and take a $"Beta"(a, b)$ prior ($a, b > 0$) with density proportional to $theta^(a-1) (1 - theta)^(b-1)$ on $(0, 1)$. For observed total $S = s$, the likelihood kernel is $theta^s (1 - theta)^(n - s)$. Multiplying prior by likelihood gives the posterior kernel
  $ theta^(a + s - 1) (1 - theta)^(b + n - s - 1), $
  hence $theta | x tilde.op "Beta"(a + s, b + n - s)$. Its posterior mean is $(a + s) / (a + b + n)$ and its posterior variance is
  $ ((a + s)(b + n - s)) / ((a + b + n)^2 (a + b + n + 1)). $

  For a concrete update, take $a = 2$, $b = 3$, $n = 5$, and observe $s = 4$. The prior is $"Beta"(2, 3)$ (mean $2/5 = 0.4$) and the posterior is $"Beta"(6, 4)$, with mean $6/10 = 0.6$ and variance $(6 dot 4) / (10^2 dot 11) = 6/275$. The posterior probability of $theta > 1/2$ is
  $ 1 / B(6, 4) integral_(1/2)^1 theta^5 (1 - theta)^3 dif theta, $
  an exact tail probability under the specified prior--model pair, whereas a frequentist confidence interval carries a repeated-sampling interpretation.
] <ps-u3-ex-beta-binomial>

Notice how the Beta--Binomial posterior mean $(a + s)/(a + b + n)$ writes cleanly as a convex combination of the prior mean $a/(a + b)$ and the MLE $s/n$: the prior acts like $a + b$ pseudo-observations whose influence shrinks at rate $O(1/n)$ as sample size $n$ grows. The same conjugate precision-weighting structure governs Gaussian updating.

#example("Normal\u{2013}Normal conjugate update and credible interval")[
  Suppose $X_1, dots, X_n$ are conditionally i.i.d. $"Normal"(mu, sigma^2)$ with known $sigma > 0$, and place a $"Normal"(mu_0, tau_0^2)$ prior on $mu$. Completing the square in the joint log-density $-((mu - mu_0)^2 / (2 tau_0^2) + n (overline(x) - mu)^2 / (2 sigma^2))$ shows that the posterior is $"Normal"(mu_n, tau_n^2)$, where
  $ 1 / tau_n^2 = 1 / tau_0^2 + n / sigma^2, quad mu_n = tau_n^2 (mu_0 / tau_0^2 + (n overline(x)) / sigma^2). $
  Thus posterior precision equals prior precision plus sample precision $n / sigma^2$, and the posterior mean is the precision-weighted average of $mu_0$ and $overline(x)$. In particular, the $95\%$ Bayesian credible interval $mu_n plus.minus z_(0.975) tau_n$ conditions on the observed $overline(x)$ and depends on $(mu_0, tau_0^2)$, whereas the frequentist interval of @ps-u3-ex-normal holds $mu$ fixed and averages over repeated samples.
] <ps-u3-ex-normal-bayes>

== Regression and generalized linear models <ps-u3-sec-regression>

When each response $y_i$ accompanies predictor covariates $x_i in RR^p$, regression models how the conditional expectation $E[Y_i | x_i]$ varies with $x_i$. In linear regression, fitting by least squares is pure Euclidean orthogonal projection.

#recall("Orthogonal projection in finite dimensions")[
  By #part-ref(<co3-def-orthogonal-projection>, [Part IV linear operators]) and #part-ref(<co3-thm-orthogonal-decomposition>, [orthogonal decomposition]), for any linear subspace $W subset.eq RR^n$, the closest point $hat(y) in W$ to $y in RR^n$ in Euclidean norm is characterized uniquely by the orthogonality condition $y - hat(y) perp W$.
]

#definition("Least-squares regression")[
  Given responses $y in RR^n$ and a design matrix $X in RR^(n times p)$, *ordinary least squares* (OLS) minimizes $norm(y - X beta)_2^2$ over $beta in RR^p$. Any minimizer satisfies the *normal equations* $X^T X hat(beta) = X^T y$; if $X$ has full column rank $p$, then $X^T X$ is invertible and the unique minimizer is
  $ hat(beta) = (X^T X)^(-1) X^T y. $
  This is a geometric optimization fact independent of any probability model; interpreting standard errors and sampling distributions requires probabilistic assumptions such as fixed design and mean-zero errors with specified covariance.
] <ps-u3-def-ols>

#proposition("Normal equations and Pythagorean optimality")[
  A vector $hat(beta) in RR^p$ minimizes $norm(y - X beta)_2^2$ if and only if $X^(T)(y - X hat(beta)) = 0$:
  $
    (forall beta in RR^p, quad norm(y - X hat(beta))_2^2 <= norm(y - X beta)_2^2) quad <=> quad X^(T)(y - X hat(beta)) = 0.
  $
  In that case, for every $beta in RR^p$,
  $ norm(y - X beta)_2^2 = norm(y - X hat(beta))_2^2 + norm(X(hat(beta) - beta))_2^2. $
] <ps-u3-prop-normal-eq>

#proof[
  Write $y - X beta = (y - X hat(beta)) + X(hat(beta) - beta)$. Expanding the squared Euclidean norm gives
  $
    norm(y - X beta)_2^2
    &= norm(y - X hat(beta))_2^2 + 2 (y - X hat(beta))^T X (hat(beta) - beta) \
    &quad + norm(X(hat(beta) - beta))_2^2.
  $
  If $X^(T)(y - X hat(beta)) = 0$, the cross term vanishes for all $beta in RR^p$, proving both the Pythagorean identity and $norm(y - X beta)_2^2 >= norm(y - X hat(beta))_2^2$ with equality iff $X beta = X hat(beta)$. Conversely, if $hat(beta)$ is a minimizer, expanding $t |-> norm(y - X(hat(beta) + t v))_2^2$ at $t = 0$ forces $v^T X^T (y - X hat(beta)) = 0$ for all $v in RR^p$, hence $X^(T)(y - X hat(beta)) = 0$. Finally, if $X$ has full column rank $p$, then $X v = 0 => v = 0$, so $v^T (X^T X) v = norm(X v)_2^2 > 0$ for $v != 0$, making $X^T X$ positive definite and invertible.
]

#example("A two-point fitted line and rank deficiency")[
  For observations $(x_1, y_1) = (0, 1)$ and $(x_2, y_2) = (2, 5)$ with intercept ($X = mat(1, 0; 1, 2)$), $X$ has rank $2$ and $hat(beta) = (X^T X)^(-1) X^T y = (1, 2)^T$, giving $hat(y) = 1 + 2 x$ with zero residual sum of squares. By contrast, if both predictors coincide at $x_1 = x_2 = 1$, then $X = mat(1, 1; 1, 1)$ has rank $1 < 2$, $X^T X$ is singular, and infinitely many lines pass through the mean response---confirming that uniqueness requires full column rank (and never by itself implies causation or extrapolation accuracy).
] <ps-u3-ex-ols>

When responses are counts or binary indicators rather than continuous normal variables, generalized linear models keep the linear predictor $x_i^T beta$ while mapping it to the mean of an exponential family through a link function.

#definition("Exponential family and GLM")[
  A full-rank one-parameter *exponential-family* density has the canonical form
  $ f_(theta)(y) = h(y) exp(eta(theta) T(y) - A(theta)) $
  relative to a specified dominating measure, with $A$ the log-partition function and parameters restricted so $e^(A(theta)) = integral h(y) e^(eta(theta) T(y)) dif mu(y) < infinity$. A *generalized linear model* (GLM) specifies a conditional response distribution from an exponential family, a linear predictor $eta_i = x_i^T beta$, and an invertible link $g$ relating the conditional mean to it:
  $ g(E[Y_i | x_i]) = x_i^T beta. $
  Independent-observation likelihood and design assumptions must be stated explicitly for inference.
] <ps-u3-def-glm>

#example("Logistic regression")[
  First check that $"Bernoulli"(p)$ is a canonical exponential family: writing $p^y (1 - p)^(1 - y) = exp(y log(p / (1 - p)) + log(1 - p))$ for $y in {0, 1}$ identifies $h(y) = 1$, $T(y) = y$, natural parameter $eta = log(p / (1 - p))$, and $A(eta) = log(1 + e^eta)$ (notice $A'(eta) = e^eta / (1 + e^eta) = p$). Now for fixed design vectors $x_i$, suppose binary responses are conditionally independent with $Y_i | x_i tilde.op "Bernoulli"(p_i)$ under the canonical logit link $log(p_i / (1 - p_i)) = x_i^T beta$. Then $p_i = (1 + exp(-x_i^T beta))^(-1)$ and the product log-likelihood is
  $ ell(beta) = sum_(i=1)^n (y_i x_i^T beta - log(1 + exp(x_i^T beta))). $
  The Hessian is $-sum_i p_(i)(1 - p_i) x_i x_i^T$, making $ell$ concave; yet if a hyperplane separates $y_i = 1$ from $y_i = 0$ completely, $ell(t beta)$ increases monotonically as $t -> infinity$ and no finite MLE exists.
] <ps-u3-ex-logistic>

#reference-note[
  Asymptotic normality of GLM estimators is cited rather than proved here; it requires independent observations, correct conditional mean and variance specification, identifiable full-rank design limits, an interior true parameter, nonsingular limiting information, and likelihood regularity conditions (see Casella & Berger, *Statistical Inference*, 2nd ed., 2002, and MIT OCW 18.05, Class 26). Even under those hypotheses, regression estimates conditional associations rather than causal effects unless the study design and causal assumptions justify a causal interpretation.
]

== A nonparametric method: empirical CDF <ps-u3-sec-nonparametric>

What if no parametric family $(P_theta)$ is trustworthy? For real-valued i.i.d. observations, the empirical distribution function estimates the entire cumulative distribution function $F(x)$ simultaneously without any parametric form.

#definition("Empirical distribution function")[
  For real-valued i.i.d. observations $X_1, dots, X_n$ with common cumulative distribution function $F$, the *empirical CDF* is
  $ hat(F)_(n)(x) = 1 / n sum_(i=1)^n 1_(X_i <= x). $
  For each fixed $x in RR$, the indicators $1_(X_i <= x)$ are i.i.d. $"Bernoulli"(F(x))$, so $E[hat(F)_(n)(x)] = F(x)$ and $op("Var")(hat(F)_(n)(x)) = F(x)(1 - F(x)) / n <= 1 / (4 n)$.
] <ps-u3-def-ecdf>

#example("Empirical CDF of a small sample")[
  For the realized sample $x = (0.2, 1.1, 1.1, 2.5)$ ($n = 4$), $hat(F)_4(t) = 0$ for $t < 0.2$, $1/4$ on $[0.2, 1.1)$, $3/4$ on $[1.1, 2.5)$ (jumping by $2/4$ at the repeated value $1.1$), and $1$ for $t >= 2.5$. At any fixed threshold $x$, $hat(F)_(n)(x) -> F(x)$ a.s. by @ps-u1-thm-slln.
] <ps-u3-ex-ecdf>

Remarkably, this pointwise strong-law convergence holds *uniformly* across the entire real line without even assuming $F$ is continuous.

#theorem("Glivenko\u{2013}Cantelli theorem (cited result)")[
  For i.i.d. real-valued observations from any cumulative distribution function $F$,
  $ sup_(x in RR) abs(hat(F)_(n)(x) - F(x)) -> 0 quad "almost surely." $
  No continuity assumption on $F$ is required. This uniform strong consistency is the classical Glivenko--Cantelli theorem; only the fixed-$x$ expectation, variance, and pointwise SLLN calculation above are proved here.
] <ps-u3-thm-glivenko-cantelli>

#proof-sketch[
  At any fixed finite grid of thresholds $t_1 < dots.c < t_m$, applying the strong law (@ps-u1-thm-slln) simultaneously to $hat(F)_(n)(t_j)$ and the left-limit empirical functions $hat(F)_(n)(t_j-)$ yields simultaneous almost-sure convergence at every grid point. Choosing the grid from $epsilon$-quantiles so each open subinterval $(t_j, t_(j+1))$ carries probability $F(t_(j+1)-) - F(t_j) <= epsilon$, monotonicity of both $hat(F)_n$ and $F$ traps $abs(hat(F)_(n)(x) - F(x))$ inside the grid error plus $epsilon$ everywhere on $RR$. Care with arbitrary jump discontinuities in $F$ when constructing the finite grid is omitted here; see Billingsley, *Probability and Measure*, 3rd ed. (1995) (and MIT OCW 18.05, Class 24, for resampling bootstrap intervals built from $hat(F)_n$).
]

#key-idea[
  Statistical inference inverts probability by treating the data-generating law as an unknown member of a model $(P_theta)$. Sufficiency compresses data without losing parameter information; bias--variance decomposition, Rao--Blackwell, Lehmann--Scheff#("\u{00E9}"), and Cram#("\u{00E9}")r--Rao govern estimation risk and minimum variance; Neyman--Pearson and pivotal test inversion govern optimal tests and confidence sets; and Slutsky/Delta asymptotics, Bayesian updating, linear/GLM regression, and empirical CDFs match different structural assumptions to the inferential question asked.
]

#remark("Categorical viewpoint on sufficiency and Bayesian updating")[
  Both Bayesian posterior updating and the Fisher--Neyman sufficiency factorization admit coordinate-free formulations as commuting diagrams of Markov kernels in the Kleisli category of the Giry monad; see #note-ref(<p11-note-cat-prob>, [Part XI Extended Note 2]).
]

== Exercises <ps-u3-exercises>

#exercise[
  For $n$ i.i.d. Bernoulli$(theta)$ observations, derive the MLE including the cases $S=0$ and $S=n$. Show that $S$ is sufficient and compute $E_(theta)[S/n]$ and its variance.
] <ps-u3-exer-bernoulli>

#exercise[
  Let $delta_c=(S+c)/(n+2c)$ with $c>0$. Derive its bias and variance and verify the MSE decomposition. For which $theta$ does its bias vanish?
] <ps-u3-exer-shrinkage>

#exercise[
  Let $X_i$ be i.i.d. $N(mu,sigma^2)$ with known $sigma$. Derive an exact $(1-alpha)$ confidence interval for $mu$ and explain the repeated-sampling meaning of its coverage.
] <ps-u3-exer-ci>

#exercise[
  A test has rejection probability $0.04$ at each parameter in its null set and rejection probability $0.7$ at a fixed alternative. Identify its size (if these are the supremum and alternative power), Type I error bound, power, and Type II error probability at that alternative. Explain why a p-value is not a posterior probability.
] <ps-u3-exer-testing>

#exercise[
  Under the regularity hypotheses in the scalar Cram#("\u{00E9}")r--Rao theorem, show that an unbiased estimator of $theta$ has variance at least $1/I(theta)$. Name two assumptions whose failure can invalidate this derivation.
] <ps-u3-exer-cramer-rao>

#exercise[
  With prior $"Beta"(1,1)$ and $n=8$ Bernoulli trials yielding $s=3$ successes, find the posterior distribution, mean, and variance. Contrast the posterior mean with the MLE.
] <ps-u3-exer-beta>

#exercise[
  For the line with intercept $y_i=beta_0+beta_1 x_i+epsilon_i$ at $x=(0,1,2)$, $y=(1,2,4)$, compute the least-squares coefficients by the normal equations and state the design-rank condition for uniqueness.
] <ps-u3-exer-ols>

#exercise[
  For i.i.d. observations with CDF $F$, derive the expectation and variance of $hat(F)_(n)(x)$ at a fixed $x$. State precisely the stronger conclusion supplied by Glivenko--Cantelli and its sampling assumption.
] <ps-u3-exer-ecdf>

== A Lean check <ps-u3-sec-lean>

The marked region in `Statistics.lean` proves unbiasedness (`bernoulliValue_unbiased`) and the variance formula `p * (1 - p)` (`bernoulliValue_variance`) for a success indicator in a two-outcome Bernoulli model on `Bool` over `Real`. While the hypotheses `0 <= p <= 1` interpret `bernoulliExpectation` as a probability law, the proofs reduce algebraically (`simp`, `ring`) and do not formalize measure-theoretic sufficiency, Cram#("\u{00E9}")r--Rao, or asymptotics.

#lean-source("/lean/ProbabilityStatistics/MathematicalStatistics.lean", "ps-statistics-finite")
#lean-snippet("/lean/ProbabilityStatistics/MathematicalStatistics.lean", "ps-statistics-finite")

== Closing perspective <ps-u3-conclusion>

Across this chapter, sharper inferential guarantees require stronger structural hypotheses. Rao--Blackwell relies on sufficiency within the assumed model, Cram#("\u{00E9}")r--Rao and regular MLE asymptotics require smoothness and parameter-independent support, and exact normal intervals require known variance and normality. Glivenko--Cantelli drops parametric form while still requiring i.i.d. sampling. Frequentist risk, confidence coverage, and test size average over repeated samples at a fixed parameter, whereas Bayesian posteriors condition on the realized sample together with a prior; neither framework removes the assumptions of the other.

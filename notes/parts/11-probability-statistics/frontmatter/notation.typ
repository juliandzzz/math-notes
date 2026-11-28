#import "/notes/common/template.typ": part-opening

#part-opening([Notation]) <ps-sec-notation>

The chapters use standard measure-theoretic, stochastic-process, and statistical
notation. The symbols below are shared across the course; local definitions and
hypotheses take precedence where a theorem specializes them.

#heading(level: 2, numbering: none, outlined: false)[Probability]

- $(Omega, cal(A), PP)$ is a probability space; $cal(A)$ is its sigma-algebra and $PP$ its
  probability measure. $BB(RR)$ denotes the Borel sigma-algebra on $RR$.
- $P_X$ is the pushforward law of a random variable $X$; $E[X]$ is expectation
  when the relevant integrability condition holds; $L^(p)(PP)$ identifies
  almost-surely equal variables with finite $p$th moment.
- $X_n -> X$ is always qualified by its stated mode: almost surely, in
  probability, in $L^p$, or in distribution. These modes are not interchangeable.

#heading(level: 2, numbering: none, outlined: false)[Stochastic processes]

- $(FF_t)_(t>=0)$ is a filtration; adaptedness and the stated joint measurability
  condition govern which processes may be used as stochastic integrands.
- $W_t$ denotes Brownian motion relative to the filtration under discussion;
  $integral H_t d W_t$ is the It#("\u{00F4}") integral, not an ordinary pathwise integral.
- $b$ and $sigma$ denote drift and diffusion coefficients in an SDE. Local
  integrability and square-integrability are stated where needed; global
  existence theorems include their coefficient and initial-data assumptions.

#heading(level: 2, numbering: none, outlined: false)[Statistics]

- $P_theta$ denotes the sampling law indexed by parameter $theta$; $f_theta$ is its density
  or mass function relative to the stated dominating measure. An estimator is
  a measurable statistic of the observed sample.
- $hat(theta)$ is an estimator, not a random parameter unless a Bayesian prior is
  explicitly introduced. A confidence procedure concerns repeated-sampling
  coverage; a posterior is conditional on data and a specified prior-model pair.
- $n$ is sample size, $overline(X)_n$ a sample mean, and $hat(F)_n$ an empirical CDF.
  Asymptotic conclusions specify the mode of convergence and their hypotheses.
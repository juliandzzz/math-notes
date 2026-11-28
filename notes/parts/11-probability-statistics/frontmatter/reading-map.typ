#import "/notes/common/template.typ": part-opening

#part-opening([Reading Map]) <ps-sec-reading-map>

Chapter 2 builds on the probability spaces, conditional expectation, and
convergence results of Chapter 1 to define filtrations, martingales, and It#("\u{00F4}")
integrals. Chapter 3 relies on Chapter 1's pushforward laws, expectations, and
convergence modes to formulate sampling distributions, consistency, and
asymptotic normality.

#heading(level: 2, numbering: none, outlined: false)[Course route]

- *Chapter 1 --- Probability and Random Variables:* measurable spaces and laws,
  integration and conditioning, independence, convergence modes, laws of large
  numbers, the central limit theorem, and concentration inequalities.
- *Chapter 2 --- Stochastic Processes:* filtrations and adaptation, Markov chains,
  Poisson and finite-state continuous-time Markov processes, martingales and
  stopping, Brownian motion, It#("\u{00F4}") integration, It#("\u{00F4}")'s formula, and Lipschitz SDE
  existence and uniqueness.
- *Chapter 3 --- Mathematical Statistics:* models and likelihood, sufficiency,
  estimation, confidence procedures and tests, asymptotics, Bayesian updating,
  regression and GLMs, and empirical-distribution inference.

Chapters 1--3 follow their dependency order. With prior measure theory, Chapter 1
can be entered at its convergence and limit-theorem sections; inference-focused
study can begin with Chapter 3 and refer back to Chapter 1 for the limit
theorems behind its asymptotics.

#heading(level: 2, numbering: none, outlined: false)[Proof and formalization status]

A `#proof` block is a complete argument from the stated hypotheses. A
`#proof-sketch` records the main idea and the omitted steps; a `#reference-note`
marks a result stated and cited rather than reproved. The Brownian
It#("\u{00F4}") formula and the globally Lipschitz SDE existence-and-uniqueness theorem are
proved in the stochastic-process chapter; the general semimartingale form,
infinite-dimensional stochastic integration, the strong law, the classical CLT,
regular-model MLE asymptotics, and Glivenko--Cantelli are stated with their
hypotheses and cited rather than proved. Finite examples check definitions and
never establish general theorems.

Each chapter includes a representative Lean source region. The probability and
statistics formalizations are finite models, and the Markov formalization is a
two-state rational chain; they verify only their encoded finite statements, not
the surrounding general measure-theoretic or asymptotic mathematics. Source and
license provenance for the local course materials is recorded in
`textbook/part11/SOURCES.md`.
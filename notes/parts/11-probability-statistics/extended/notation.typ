#import "/notes/common/template.typ": part-opening

#part-opening([Notation])

#table(
  columns: (1.1fr, 2.9fr),
  inset: 5pt,
  align: (left, left),
  table.header([*Symbol*], [*Meaning in the Extended Note*]),
  [$T : (X, cal(A), mu) -> (X, cal(A), mu)$], [a measurable, measure-preserving transformation of the probability space],
  [$I : E -> [0, infinity]$], [a rate function on the Polish state space $E$; it is *good* when its sublevel sets are compact],
  [$Lambda(theta) = ln EE[e^(theta X_1)]$], [the log moment-generating function of an i.i.d. sample variable, when finite],
  [$X_t$, $K(s,t)$], [a Gaussian field and its covariance kernel, $K(s,t)=op("Cov")(X_s,X_t)$],
  [$S(t)=e^(t Delta)$, $W_t^Q$, $Q$], [the heat semigroup and an $H$-valued $Q$-Wiener process; $Q$ is nonnegative, self-adjoint, and trace-class],
  [$Z_(N)(beta,h)$, $p(beta,h)$], [the finite-volume Curie--Weiss partition function and its limiting pressure],
  [$kappa : X arrow.r.squiggly Y$, $eta compose_K kappa$], [a Markov kernel and Chapman--Kolmogorov (Kleisli) composition in $op("Stoch")$],
  [$cal(G)(X)$, $op("copy")_X$, $op("del")_X$], [the Giry probability-measure monad and the copy/discard structure of a Markov category],
)

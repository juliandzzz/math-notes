#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 3 --- Mathematical Statistics])

#solution(<ps-u3-exer-bernoulli>)[
  Let $S$ be the number of successes:
$
  S=sum_i X_i
$
On the open interval $0<theta<1$, the log-likelihood is
  $ ell(theta)=S log(theta)+(n-S)log(1-theta), $
  with derivative $S/theta-(n-S)/(1-theta)$. When $0<S<n$, strict concavity makes the unique critical point $S/n$ the global maximizer. At the boundaries, avoiding the indeterminate logarithm shows directly that $(1-theta)^n$ is maximized at $theta=0$ when $S=0$ and $theta^n$ at $theta=1$ when $S=n$, so $hat(theta)=S/n$ in all cases.

  The joint mass factors as $theta^(S(x))(1-theta)^(n-S(x)) times 1$, with the first factor depending on data only through $S$. Fisher--Neyman factorization proves sufficiency. Also $E[X_i]=theta$ and $op("Var")(X_i)=theta(1-theta)$, so linearity and independence yield $E[S/n]=theta$ and $op("Var")(S/n)=op("Var")(S)/n^2=theta(1-theta)/n$.
]

#solution(<ps-u3-exer-beta>)[
  The uniform prior $"Beta"(1,1)$ has constant density, so multiplying by the binomial likelihood kernel $theta^3(1-theta)^5$ gives a $"Beta"(4,6)$ posterior with mean $4/(4+6)=0.4$ and variance
  $ frac(4 dot 6, 10^2 dot 11)=24/1100=6/275. $
  The MLE is $s/n=3/8=0.375$; the posterior mean pulls this estimate toward the prior mean one-half because the uniform prior contributes one pseudo-success and one pseudo-failure.
]

#solution(<ps-u3-exer-ci>)[
  Because $overline(X)~N(mu,sigma^2/n)$ exactly, $Z=sqrt(n)(overline(X)-mu)/sigma$ is a standard-normal pivot whose law does not depend on $mu$; inverting its symmetric acceptance event gives
  $ P_(mu)(overline(X)-z_(1-alpha/2)sigma/sqrt(n) <= mu <= overline(X)+z_(1-alpha/2)sigma/sqrt(n))=1-alpha. $
  Coverage is exact over repeated sampling at fixed $mu$: once the sample is observed, the endpoints are fixed numbers, so the confidence level does not assign a posterior probability to $mu$.
]
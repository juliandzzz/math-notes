#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 3 --- Asymptotic Enumeration])

#solution(<dm-a-exer-pole>)[
  Partial fractions give
  $ 1/((1-z)(1-2z)) = -1/(1-z) + 2/(1-2z). $
  Expanding both geometric series, the coefficient of $z^n$ is
  $ a_n = -1 + 2 dot 2^n = 2^(n+1) - 1 $
  for every $n>=0$. Hence
  $a_n tilde.op 2^(n+1)$. The poles are at $z=1$ and $z=1/2$; the nearer pole
  $z=1/2$ produces the dominant exponential factor $2^n$, while the pole at
  $1$ contributes only the constant $-1$.
]

#solution(<dm-a-exer-catalan>)[
  A full ordered binary tree is either a leaf or a root with an ordered pair
  of full binary subtrees. If the left subtree has $i$ internal vertices, the
  right one has $n-1-i$, so $C_0=1$ and
  $ C_n = sum_(i=0)^(n-1) C_i C_(n-1-i) $
  for $n>=1$.
  Iterating gives
  $C_1=1$, $C_2=2$, $C_3=2+1+2=5$,
  $C_4=5+2+2+5=14$, and
  $C_5=14+5+4+5+14=42$.

  By the asymptotic in @dm-a-thm-catalan,
  $ C_20 approx 4^20/(sqrt(pi) 20^(3/2)) approx 6.9 times 10^9, $
  which rounds to $7 times 10^9$ to one significant figure. The factor
  $20^(-3/2)$ is the polynomial correction from the square-root singularity
  at $z=1/4$; it reduces the scale from $4^20$ without changing the
  exponential growth base $4$.
]
#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 5 --- Riemannian metrics and geodesics])

#solution(<dg-exer-conformal>)[
  Here $g_(i j) = e^(2u) delta_(i j)$ and $g^(i j) = e^(-2u) delta_(i j)$. Substitution in the Christoffel
  formula gives
  $ Gamma^k_(i j) = delta^k_j u_i + delta^k_i u_j - delta_(i j) u^k. $
  Here $u_i = partial_i u$ and $u^k = sum_ell delta^(k ell) u_ell$ uses Euclidean index raising. If $u=x$, the nonzero terms are
  $Gamma^1_(11) = 1$, $Gamma^1_(22) = -1$, and
  $Gamma^2_(12) = Gamma^2_(21) = 1$. Thus
  $ dot.double(x) + (dot(x))^2 - (dot(y))^2 = 0 quad "and" quad dot.double(y) + 2 dot(x) dot(y) = 0. $
]

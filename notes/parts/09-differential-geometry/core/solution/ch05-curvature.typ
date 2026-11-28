#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 6 --- Curvature and geodesic variation])

#solution(<dg-exer-conformal-curvature>)[
  The Christoffel formula for a conformal plane gives
  $
    Gamma^k_(i j) = delta^k_j u_i + delta^k_i u_j - delta_(i j) u^k.
  $
  Direct computation gives $R^1_(212) = -(u_(x x) + u_(y y))$. Lowering the index with
  $g_(11) = e^(2u)$ yields
  $
    g(R(partial_1, partial_2) partial_2, partial_1) &= g_(11) R^1_(212) \
                                                    &= e^(2u) R^1_(212),
  $
  and dividing by $det g = e^(4u)$ (equivalently, $K = e^(-2u) R^1_(212)$) gives
  $ K = -e^(-2u) (u_(x x) + u_(y y)). $
  For $u = -log y$,
  $u_(x x) + u_(y y) = 1/y^2$ and $e^(-2u) = y^2$, so $K = -1$.
]

#solution(<dg-exer-jacobi-sphere>)[
  Along a unit-speed geodesic on the unit sphere, the perpendicular curvature
  is $1$. Write $J(t) = j(t) N(t)$ for a parallel unit normal $N$. The Jacobi
  equation becomes $j'' + j = 0$; for $w != 0$, choosing $N(0)$ in the direction
  of $w$ gives $j(t) = |w| sin t$. This vanishes at every positive integer
  multiple $t = k pi$ ($k = 1, 2, ...$), so conjugate points to the initial
  point occur along the great circle at all $t = k pi$: odd $k$ correspond to
  the antipodal point (with the first conjugate point at $t = pi$), and even $k$
  return to the initial point itself.
  If $w = 0$, the unique solution is identically zero and does not witness conjugacy.
]

#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 7 --- Flows and symmetries])

#solution(<dg-exer-lie>)[
  The flow is $(x,y) |-> (e^t x, e^(-t) y)$, so its Jacobian determinant is $1$ and
  it preserves $dif x and dif y$; hence $cal(L)_X omega = 0$. Cartan gives
  $i_X omega = x dif y + y dif x = dif(x y)$, so $dif(i_X omega) = 0$, while $dif omega = 0$. Therefore
  $ cal(L)_X omega = dif(i_X omega) + i_X (dif omega) = 0, $
  agreeing with the flow calculation.
]

#solution(<dg-exer-radial-flow>)[
  The solution is $(r(t), theta(t)) = (r_0 e^t, theta_0)$, defined for all $t in RR$, so the
  vector field is complete. For $omega = dif r and dif theta$,
  $i_X omega = r dif theta$, and Cartan gives
  $ cal(L)_X omega = dif(r dif theta) = dif r and dif theta = omega; $
  equivalently the flow pulls the form back to
  $e^t omega$.
]
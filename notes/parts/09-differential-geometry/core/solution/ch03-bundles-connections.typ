#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 4 --- Vector bundles and connections])

#solution(<dg-exer-frame>)[
  The gauge rule for a line frame is $A' = A + g^(-1) dif g$. Since $g$ is scalar,
  $ dif (g^(-1) dif g) = dif (g^(-1)) and dif g = -g^(-2) dif g and dif g = 0; $
  hence $dif A' = dif A$. Curvature is a two-form
  with values in $op("End")(E)$, so for a line bundle it is an ordinary two-form and
  is frame-independent (conjugation is trivial).
]

#solution(<dg-exer-trivial-connection>)[
  The matrix $A$ is diagonal and its only nonzero entry is $x dif y$; its wedge
  square is zero, so $F = op("diag")(dif x and dif y, 0)$. Along $gamma(t) = (t, t^2)$, the first
  component satisfies $u' + 2 t^2 u = 0$, hence
  $ u(t) = u_0 exp(-2 t^3 / 3). $
  The second component is constant $v(t) = v_0$.
]
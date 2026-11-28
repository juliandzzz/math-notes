#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Extended Note B --- Curvature bounds])

#solution(<dg-extB-exercise>)[
  A round sphere of radius $R$ has $K = 1/R^2$ and area $4 pi R^2$, so
  $ integral K dif A = 4 pi. $
  A flat torus has $K = 0$, so the total is zero. Scaling changes
  pointwise curvature by $R^(-2)$ and area by $R^2$, leaving the total unchanged;
  Gauss--Bonnet identifies these values with $2 pi chi(S^2) = 4 pi$ and
  $2 pi chi(T^2) = 0$.
]
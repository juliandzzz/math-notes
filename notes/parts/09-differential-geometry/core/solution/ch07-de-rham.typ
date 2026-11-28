#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 8 --- de Rham cohomology and topology])

#solution(<dg-exer-torus-periods>)[
  Integrating around the first coordinate circle gives $a$; around the second
  gives $b$. If $alpha = dif f$, both periods vanish because the integral of an exact
  form around a closed loop is zero, so $a = b = 0$. Conversely, when both
  coefficients vanish, $alpha = 0 = dif(0)$. Under the displayed basis its class is
  $a [dif theta_1] + b [dif theta_2]$.
]

#solution(<dg-exer-sphere-top>)[
  If there were a one-form $eta$ with $dif eta = omega$, Stokes on the closed surface
  would give
  $
    integral_(S^2) omega &= integral_(partial S^2) eta \
                         &= 0,
  $
  contradicting the normalization $1$. By the
  de Rham theorem and the singular cohomology of the sphere,
  $H^0_"dR" (S^2) tilde.eq RR$, $H^2_"dR" (S^2) tilde.eq RR$, and all other degrees vanish.
]
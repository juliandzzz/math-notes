#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Chapter 3 --- Differential forms and Stokes])

#solution(<dg-exer-period>)[
  Put $r^2=x^2+y^2$. Differentiating the coefficients gives
  $ dif alpha = dif (-y/r^2) and dif x + dif (x/r^2) and dif y = 0 $
  after the terms are collected (equivalently,
  $alpha = dif theta$ on every simply connected angular chart). On the unit circle
  $x=cos t$, $y=sin t$, so $alpha = dif t$ and its period is
  $
    integral alpha = 2 pi.
  $
  An exact form $dif f$ integrates
  to $f(c(2 pi)) - f(c(0)) = 0$, contradiction. The punctured plane is not star-shaped
  about a point in its domain and is not contractible; its nontrivial loop is
  the obstruction to global exactness.
]

#solution(<dg-exer-cylinder>)[
  Orient the cylinder by $(partial_theta, partial_z)$, whose cross product is the outward normal.
  On the top circle $z=L$, the outward normal is $+partial_z$ and $(partial_z, -partial_theta)$ has the same orientation as $(partial_theta, partial_z)$, so outward-first induces $-partial_theta$ and contributes
  $ integral_(2 pi)^0 (1 + L) dif theta = -2 pi (1 + L). $
  On the bottom circle $z=0$, the outward normal is $-partial_z$ and $(-partial_z, +partial_theta)$ matches $(partial_theta, partial_z)$, so outward-first induces $+partial_theta$ and contributes
  $ integral_0^(2 pi) (1 + 0) dif theta = 2 pi. $
  The total boundary integral is therefore $-2 pi (1 + L) + 2 pi = -2 pi L$. Since
  $dif ((1 + z) dif theta) = dif z and dif theta$, and $(dif z and dif theta)(partial_theta, partial_z) = -1$, the surface integral is also
  $ -integral_0^L integral_0^(2 pi) dif theta dif z = -2 pi L. $
]
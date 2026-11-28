#import "/notes/common/template.typ": appendix-section, solution

#appendix-section([Extended Note A --- Geodesic completeness])

#solution(<dg-extA-exercise-warped>)[
  The radial curve has unit speed because the metric contains $dif r^2$, so its
  length from $r_0$ to $epsilon$ is $r_0 - epsilon$; as $epsilon arrow.b 0$ the missing end is at finite
  distance. More generally, in $dif r^2 + f(r)^2 dif theta^2$ every path has length at least
  the absolute change in $r$, while a radial path realizes that lower bound.
  Thus an endpoint $r_*$ is at finite distance exactly when its coordinate
  distance $|r_0 - r_*|$ is finite; the function $f$ does not change this radial
  distance test.
]
#import "/notes/common/template.typ": solution

== Chapter 1 #("\u{00B7}") Holomorphic functions

#solution(<cha-ex-cr>)[The partial derivatives are $u_x=2x$, $u_y=-2y$, $v_x=2y$, and $v_y=2x$, so both Cauchy--Riemann equations hold. The derivative is
$ f'(z)=u_x+i v_x=2x+2i y=2z . $
]

#solution(<cha-ex-real>)[Write $f=u$. The Cauchy--Riemann equations give $u_x=u_y=0$, so $u$ is locally constant. A connected open subset of the plane is path-connected; along any polygonal path, the derivative of $u$ vanishes on each segment, so its endpoint values agree. Thus $u$ is constant on the domain.]

#solution(<cha-ex-false-cr>)[For $(x,y)!=(0,0)$ let
$ f(x+i y)=(x^3+i y^3)/(x^2+y^2) , quad f(0)=0 . $
At the origin, $u_x=v_y=1$ and $u_y=v_x=0$, so the Cauchy--Riemann equations hold. Along the real axis, $f(t)/t=1$; along $y=x=t$, $f(t+i t)/(t+i t)=1/2$. The derivative does not exist. The real differentiability hypothesis in the criterion fails: the candidate first-order map would be $h mapsto h$, but along the diagonal $f(h)-h$ is of order $|h|$, not $o(|h|)$.]

#solution(<cha-ex-c1-frechet>)[For $0 < |h| < r$, the closed coordinate rectangle with
corners $(x_0, y_0)$ and $(x_0 + h_1, y_0 + h_2)$ lies in $B((x_0, y_0), r)$. On each
nondegenerate segment, the mean-value theorem gives an intermediate point: $xi$ between
$x_0$ and $x_0 + h_1$ on the horizontal segment, or $eta$ between $y_0$ and $y_0 + h_2$
on the vertical segment. If a segment is degenerate, take its auxiliary coordinate at
the common endpoint; the corresponding contribution is zero. In all cases,
$
  u(x_0 + h_1, y_0 + h_2) - u(x_0, y_0)
  &= (u(x_0 + h_1, y_0 + h_2) - u(x_0, y_0 + h_2)) \
  &quad + (u(x_0, y_0 + h_2) - u(x_0, y_0)) \
  &= u_x (xi, y_0 + h_2) h_1 + u_y (x_0, eta) h_2.
$
Since $|h_1|, |h_2| <= |h|$,
$
  &|u(x_0 + h_1, y_0 + h_2) - u(x_0, y_0) - u_x (x_0, y_0) h_1 - u_y (x_0, y_0) h_2| \
  &quad <= (|u_x (xi, y_0 + h_2) - u_x (x_0, y_0)| \
  &quad quad + |u_y (x_0, eta) - u_y (x_0, y_0)|) |h|.
$
Continuity of $u_x$ and $u_y$ at $(x_0, y_0)$ sends the parenthetical factor to $0$ as $h -> 0$, proving Fr#("\u{00E9}")chet differentiability of $u$ at $(x_0, y_0)$.]

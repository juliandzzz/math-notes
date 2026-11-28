#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution

== Partial differential equations <de-solutions-pde>

#solution(<de-pde-ex01>)[
  Along $X(s)=xi+2s$, the source is $X(s)=xi+2s$, so
  $ u(xi+2t,t)=g(xi)+integral_0^t (xi+2s) dif s=g(xi)+xi t+t^2. $
  Since $xi=x-2t$, this becomes
  $ u(x,t)=g(x-2t)+x t-t^2. $
  For $g in C^1$ it is a $C^1$ classical solution;
  for continuous $g$ it is continuous, but differentiability need not hold.
]

#solution(<de-pde-ex02>)[
  The characteristic starting at $xi$ is $x=xi+t u_0(xi)$ and carries the value
  $u_0(xi)$. Its Jacobian is $1+t u'_0(xi)$, and while that is nonzero the
  implicit-function theorem gives
  $ u_x=(u'_0(xi))/(1+t u'_0(xi)). $
  If $u'_0$ attains a negative minimum $m<0$,
  the first loss of invertibility occurs at $t_*=-1/m$. The denominator tends
  to zero there while the numerator is nonzero, so the slope blows up. Once
  characteristics cross, a single-valued classical solution is no longer
  defined by these data; an entropy condition is additional information needed
  to select a weak continuation.
]

#solution(<de-pde-ex03>)[
  With $lambda_n=n pi/L$, integration by parts gives
  $ b_n=(2/L)integral_0^L x(L-x) sin(lambda_n x)d x
  =4(1-(-1)^n)L^2/(n^3 pi^3). $
  Thus $b_n=8L^2/(n^3 pi^3)$ for odd $n$ and zero
  for even $n$, and
  $ u(x,t)=sum_(n=1)^infinity (4(1-(-1)^n)L^2/(n^3 pi^3)) e^(-kappa n^2 pi^2 t/L^2) sin(n pi x/L). $
  The coefficients are absolutely summable, so the initial sine series
  converges uniformly to the continuous function $x(L-x)$; for $t>0$ the
  exponential damping gives smooth convergence. The zero endpoint values make
  the zeroth-order boundary compatibility hold. But $f''=-2$ at both endpoints,
  whereas a solution that is $C^(2,1)$ up to the initial corners and has fixed
  zero boundary values would require $u_t=0$ there and hence $f''=0$ by the PDE.
  The initial profile therefore fails this higher-order compatibility condition.
]

#solution(<de-pde-ex04>)[
  Integration by parts and $u_t=0$ at the fixed endpoints give
  $ (d E)/(d t)=integral_0^L (u_t u_(t t)+c^2 u_x u_(x t))d x
  =integral_0^L u_(t)(u_(t t)-c^2 u_(x x))d x=0. $
  The separated solution is
  $ u(x,t)=cos(3 pi c t/L) sin(3 pi x/L) + L/(pi c) sin(2 pi c t/L) sin(2 pi x/L). $
  Its initial displacement and velocity are the prescribed modes. The finite
  energy class $u in C([0,T];H_0^1(0,L))$, $u_t in C([0,T];L^2(0,L))$ supports the
  energy uniqueness argument.
]

#solution(<de-pde-ex05>)[
  The boundary mode has wavenumber $lambda_2=2 pi/L$ (corresponding to eigenvalue $lambda_2^2=(2 pi/L)^2$ of $-partial_x^2$), so
  $ u(x,y)=sinh(lambda_2 (H-y))/sinh(lambda_2 H) sin(lambda_2 x). $
  The sine factor gives $u=0$ on the vertical sides, the hyperbolic-sine factor
  gives zero on the top and one on the bottom, and
  $ u_(x x)+u_(y y)=(-lambda_2^2+lambda_2^2) u=0. $
  The maximum principle implies uniqueness
  among functions continuous on the closed rectangle and harmonic inside.
]

#solution(<de-pde-ex06>)[
  Multiply $-Delta u=f$ by a test function $phi in C_c^(infinity)(Omega)$ and integrate by parts:
  $ integral_Omega nabla u dot nabla phi d x=lr(chevron.l f, phi chevron.r). $
  Here the right side is the dual pairing, equal to $integral_Omega f phi dif x$ for $f in L^2(Omega)$. Density extends the
  identity to every $phi in H_0^1(Omega)$. If $Omega$ is bounded and open and
  $f in H^(-1)(Omega)$, Poincar#("\u{00E9}")'s inequality makes the bilinear form coercive and
  Lax--Milgram gives a unique $u in H_0^1(Omega)$. If additionally the boundary is
  $C^2$ and $f in L^2(Omega)$, elliptic regularity gives $u in H^2(Omega)$.
]

#solution(<de-pde-ex07>)[
  For $lambda_n=n pi/L$, a forward heat mode has multiplier
  $e^(-kappa lambda_n^2 T)$. Backward recovery multiplies a terminal coefficient by
  $e^(kappa lambda_n^2 T)$. For example, take terminal data
  $g_(n)(x)=e^(-kappa lambda_n^2 T) sin(lambda_n x)$; then $norm(g_n)_(L^2)->0$, but the recovered
  initial profile is $sin(lambda_n x)$, whose norm is the fixed value $sqrt(L/2)$.
  Thus the terminal-to-initial map is not continuous. Each single mode is
  individually solvable backward; arbitrary $L^2$ terminal data need not lie in
  the range of the forward heat semigroup, so the issue is not nonexistence for
  every datum.
]

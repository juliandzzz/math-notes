#import "/notes/common/template.typ": solution

#import "/notes/common/template.typ": solution

== Energy estimates and weak formulations

#solution(<de-extC-ex-boundary-flux>)[
  For a smooth solution on $(a,b)$,
  $ E'(t)=1/2 u(a,t)^T A u(a,t)-1/2 u(b,t)^T A u(b,t). $
  The boundary traces must therefore satisfy $u(b)^T A u(b)-u(a)^T A u(a)>=0$ for the energy to be nonincreasing. This flux inequality is sufficient for the estimate; it is not a classification of every admissible boundary condition.
]

#solution(<de-extC-ex-damped-wave>)[
  Multiplying by $u_t$ and integrating by parts with homogeneous Dirichlet data gives
  $ E'(t)=integral_Omega F u_t dif x-beta integral_Omega |u_t|^2 dif x, $
  where the energy is

  $
    E=1/2 integral_Omega (|u_t|^2+c^2|gradient u|^2)dif x
  $

  With $F=0$ and $beta>=0$, energy is nonincreasing; the damping term removes energy at rate $beta norm(u_t)_2^2$.
]

#solution(<de-extC-ex-neumann-wave>)[
  For $F=0$, a spatially constant Neumann mode has the form $u_0(t)=A+B t$, since its Laplacian vanishes and the wave equation reduces to $u''_0=0$. Its gradient energy is zero for every value of $A$, so that energy does not control the displacement's constant component; the initial spatial mean fixes $A=overline(u)(0)$, and the initial mean velocity fixes $B=overline(u)'(0)$. When a source $F$ is present, testing the weak Neumann equation against the constant function $phi eq.triple 1$ (where $gradient 1=0$) gives $overline(u)''(t)=overline(F)(t)$, and integrating twice yields
  $ overline(u)(t)=A+B t+integral_0^t (t-s) overline(F)(s) dif s. $
]

#solution(<de-extC-ex-lower-order>)[
  For $u_(t t)-c^2 Delta u+b(x)u=F$, the lower-order contribution to the basic energy derivative is bounded by
  $ |integral_Omega b u u_t dif x|<=norm(b)_infinity C_P norm(gradient u)_2 norm(u_t)_2<= (norm(b)_infinity C_P/c)E, $
  where Poincar#("\u{00E9}")'s inequality applies to the homogeneous Dirichlet displacement and $E=1/2(norm(u_t)_2^2+c^2 norm(gradient u)_2^2)$. Young's inequality on the source then yields
  $ E'<=(1+norm(b)_infinity C_P/c)E+1/2 norm(F)_2^2, $
  and Gr#("\u{00F6}")nwall with $C=1+norm(b)_infinity C_P/c$ gives $E(t)<=e^(C t)(E(0)+1/2 integral_0^t e^(-C s)norm(F(s))_2^2 dif s)$. If $b>=0$, the potential $1/2 integral_Omega b u^2 dif x$ is nonnegative and the modified energy is still coercive. A negative part small enough that $norm(max(-b,0))_infinity C_P^2<c^2$ is also compatible with coercivity, by Poincar#("\u{00E9}")'s inequality. In contrast, a constant $b=-c^2 lambda_1$, where $lambda_1$ is the first Dirichlet eigenvalue of $-Delta$, gives zero modified energy for a first eigenfunction at rest. The basic finite-time estimate does not require this coercivity.
]

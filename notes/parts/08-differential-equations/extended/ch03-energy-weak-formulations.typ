#import "/notes/common/template.typ": definition, theorem, example, exercise, proof, recall, remark

= Energy Estimates and Weak Hyperbolic Formulations <de-extC-title>

For evolution PDEs without a maximum principle or smoothing semigroup, such as symmetric hyperbolic systems and wave equations, energy identities give a priori stability bounds and often imply uniqueness. Differentiating the energy, controlling the boundary flux, and applying Gr#("\u{00F6}")nwall's inequality close the bound. The integrations by parts below are first carried out on smooth solutions; extending them to weak solutions requires an approximation argument or a cited theorem.

== The energy method for symmetric hyperbolic systems <de-extC-symmetric-hyperbolic>

Consider a system with constant principal matrices on a bounded $C^1$ domain $Omega subset RR^d$:

$ u_t+sum_(j=1)^d A_j partial_(x_j)u+B(x,t)u=F, $

where $u$ is $RR^m$-valued, each matrix $A_j$ is symmetric, and the symmetric part $B_s=(B+B^T)/2$ is essentially bounded. Write $A_n=sum_j n_j A_j$ on the boundary, where $n$ is the outward unit normal. For a smooth solution, symmetry and constancy of each $A_j$ turn $u^T A_j partial_(x_j) u$ into the exact divergence $1/2 partial_(x_j)(u^T A_j u)$, so taking the Euclidean inner product with $u$ and applying the divergence theorem gives the exact balance

$ d/(d t) (1/2 integral_Omega |u|^2 d x) + 1/2 integral_(partial Omega) u^T A_n u d S = integral_Omega F dot.c u d x - integral_Omega u^T B_s u d x. $

Only the symmetric part of $B$ contributes to the scalar product $u^T B u$. The boundary term is the energy flux: a boundary condition that makes its integral nonnegative is dissipative for this estimate. Such a sign condition is sufficient for the bound below; it is not a complete characterization of admissible boundary conditions for every system.

#theorem("Energy inequality for a dissipative boundary condition")[Let $E(t)=1/2 norm(u(t))_(L^2(Omega))^2$ for a smooth solution of the system above, and suppose $integral_(partial Omega)u^T A_n u d S>=0$ for almost every time. If $K=norm(B_s)_(L^(infinity)(Omega times (0,T)))$ and $F in L^2(0,T;L^2(Omega))$, then

$ E'(t)<=(1+2K)E(t)+1/2 norm(F(t))_(L^2(Omega))^2. $

Consequently, Gr#("\u{00F6}")nwall's inequality bounds $E(t)$ by the initial energy and the time-integrated source norm.]

#proof[
The balance law and the boundary sign imply $E'<=norm(F)_2 norm(u)_2+K norm(u)_2^2$. Since $norm(u)_2=sqrt(2E)$, Young's inequality gives $sqrt(2E)norm(F)_2<=E+1/2 norm(F)_2^2$ and $K norm(u)_2^2=2K E$. Combining them gives the stated differential inequality. Gr#("\u{00F6}")nwall then yields

$ E(t)<=e^(C t)(E(0)+1/2 integral_0^t e^(-C s)norm(F(s))_2^2 d s), quad C=1+2K. $
]

On $[0,T]$ this bounds the solution in $C([0,T];L^2(Omega))$ by the initial state and the source. For uniqueness and continuous dependence, apply the bound to $w=u_1-u_2$: the common boundary condition must give a nonnegative flux for the difference (as for homogeneous linear dissipative conditions or differences with the same prescribed data). Nonnegative flux for each solution separately is not enough.

For example, for $u_t+u_x=0$ on $(0,1)$, take $0<T<1$, let $h(s)=exp(-1/s)$ for $s>0$ and $h(s)=0$ otherwise, and compare $u_1=1$ with $u_2=1-h(t-x)$. Both have initial state $1$ and $u_j(1,t)^2>=u_j(0,t)^2$, but they differ and $w$ has strictly negative flux for $t>0$. To extend an energy bound to an appropriate weak class one must justify it by approximation or a weak energy identity; formal differentiation alone does not prove existence.

== Weak wave equation and energy control <de-extC-wave>

Let $Omega$ be bounded and Lipschitz, $c>0$, and impose homogeneous Dirichlet data. For $f in H_0^1(Omega)$, $g in L^2(Omega)$, and $F in L^1(0,T;L^2(Omega))$, the finite-energy solution class is

$ u in C([0,T];H_0^1(Omega)), quad u_t in C([0,T];L^2(Omega)). $

A weak solution of $u_(t t)-c^2 Delta u=F$ in this class has $u(0)=f$, $u_(t)(0)=g$, and satisfies, for each $phi in H_0^1(Omega)$ in the distributional time sense,

$ d^2/(d t^2) integral_Omega u(t) phi d x + c^2 integral_Omega gradient u(t) dot.c gradient phi d x = integral_Omega F(t) phi d x. $

This test identity moves the spatial derivatives onto $phi$ and does not require a pointwise second derivative of $u$. The boundary condition is encoded by $u(t)in H_0^1(Omega)$ (zero trace). The cited Galerkin/energy theorem gives a unique solution in this class under the stated assumptions; its full existence proof and the trace/compactness tools are not reproduced here [6, Ch. 8; 7, Ch. 2; 20, Ch. 6].

For a smooth solution, multiply the equation by $u_t$ and integrate by parts. Since $u_t$ has zero boundary trace, the boundary term vanishes and

$ E(t)=1/2 integral_Omega (|u_t|^2+c^2|gradient u|^2)d x, quad E'(t)=integral_Omega F u_t d x. $

Cauchy--Schwarz therefore gives

$ sqrt(2E(t))<=sqrt(2E(0))+integral_0^t norm(F(s))_(L^2(Omega)) d s. $

At zeros of $E$, this differential argument is justified by replacing $sqrt(2E)$ with $sqrt(2E+epsilon)$ and letting $epsilon arrow.b 0$. For weak solutions, approximation yields the same integrated estimate on $[0,T]$ (and globally on $[0,infinity)$ when $F in L^1_("loc")([0,infinity);L^2(Omega))$). The estimate bounds

$
  sup_(0<=t<=T)(norm(u_(t)(t))_(L^2)^2+c^2 norm(gradient u(t))_(L^2)^2)^(1/2)
$

linearly---with no exponential Gr#("\u{00F6}")nwall factor---by the initial energy norm and $norm(F)_(L^1(0,T;L^2(Omega)))$. With $F=0$ energy is conserved, and applying the bound to the difference of two weak solutions gives uniqueness and continuous dependence in $C([0,T];H_0^1(Omega))inter C^1([0,T];L^2(Omega))$.

#remark("Coercivity, constants, and what the energy controls")[
On a bounded domain, Poincar#("\u{00E9}")'s inequality makes $norm(gradient u)_2$ equivalent to the full $H_0^1$ norm, so the wave energy controls the state $(u,u_t)$ in $H_0^1 times L^2$. For Neumann conditions, the gradient alone does not control a spatial constant; a mean constraint or a separate control of that mode is needed. This is the same nullspace issue encountered for the Neumann Poisson problem. In first-order symmetric hyperbolic systems the $L^2$ energy is positive definite directly, but boundary flux signs and lower-order growth still have to be controlled.]

== A reusable estimate strategy <de-extC-strategy>

For a new evolution equation, the energy method can be organized in five steps.

+ Select a nonnegative energy $E(t)$ whose square root controls the desired solution norm, or identify any modes not seen by it. A wave energy typically combines the squared $L^2$ norms of velocity and of the displacement gradient.
+ Test the equation by the time derivative or the state, as dictated by the principal part. Integrate spatial derivatives by parts and retain the boundary flux rather than discarding it.
+ State the boundary condition that makes the flux vanish or have a favorable sign. If the sign is indefinite, estimate the boundary term with trace inequalities and the relevant boundary data; the closed-domain calculation does not apply unchanged.
+ Estimate source and lower-order terms by Cauchy--Schwarz and Young. Aim for $E'(t)<=C E(t)+G(t)$ with $C$ integrable and $G$ controlled by the forcing.
+ Apply Gr#("\u{00F6}")nwall for stability, then pass from smooth approximations to the weak solution class. For uniqueness, apply the same estimate to the difference and use zero difference data.

Coercivity in the target norm is sufficient for zero difference energy to force the solutions to coincide, but it is not necessary for uniqueness. For example, in the Neumann wave problem on a connected domain, zero difference energy leaves at most a constant displacement, and equal initial data fix that constant to zero. A bound for the difference can establish uniqueness and stability, whereas existence requires a construction such as compactness, Galerkin approximation, or a semigroup argument.

#recall("Difference-energy uniqueness for the Dirichlet wave equation")[
  Core already establishes uniqueness by applying conserved wave energy to the difference $w = u_1 - u_2$ on $(0, L)$ and notes its extension to finite-energy weak solutions (@de-pde-thm-wave-energy). On a general bounded Lipschitz domain $Omega subset RR^d$, @de-extC-wave derives the same difference bound in the weak energy class and Poincar#("\u{00E9}")'s inequality (@de-pde-thm-poincare) forces $w(t) = 0$ in $H_0^1(Omega)$ and $w_(t)(t) = 0$ in $L^2(Omega)$ without pointwise smoothness.
]

== Exercises <de-extC-exercises>

#exercise("Boundary flux for a system")[In one space dimension consider $u_t+A u_x=0$ with a constant symmetric matrix $A$. Derive the energy flux at the endpoints. Which sign condition on the boundary traces makes the energy nonincreasing?] <de-extC-ex-boundary-flux>

#exercise("A damped wave estimate")[For $u_(t t)-c^2 Delta u+beta u_t=F$ with $beta >=0$ and homogeneous Dirichlet data, derive the energy identity and show how damping changes the source-free energy law.] <de-extC-ex-damped-wave>

#exercise("Neumann wave mode")[For the source-free homogeneous Neumann wave problem $u_(t t)-c^2 Delta u=0$ on a bounded connected domain $Omega$, identify the spatially constant mode and show why the gradient energy does not control its displacement. When a source $F$ is present, derive the equation for the spatial mean $overline(u)(t)=1/abs(Omega) integral_Omega u(x,t) dif x$ and find $overline(u)(t)$ in terms of the initial spatial means and $overline(F)$.] <de-extC-ex-neumann-wave>

#exercise("Energy estimate with a lower-order term")[Suppose the wave equation with homogeneous Dirichlet data has an additional term $b(x)u$ on the left, with bounded real $b$ and $F in L^2(0,T;L^2(Omega))$. Estimate its contribution to $E'$ by Young's inequality and state a Gr#("\u{00F6}")nwall bound. Explain how a negative potential can affect coercivity of the modified energy even when a finite-time bound remains available.] <de-extC-ex-lower-order>

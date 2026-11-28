#import "/notes/common/template.typ": definition, theorem, example, exercise, proof, proof-sketch, remark

= Fundamental Solutions and Green Functions <de-extA-title>

A fundamental solution $E$ of a constant-coefficient operator $P(partial)$ solves $P(partial)E=delta_0$ in the distributional sense of @de-pde-weak and gives a right inverse by convolution whenever that convolution is defined. The free-space kernel fixes no boundary values. For the Dirichlet Laplacian on a bounded domain, the Green function $G(x,y)$ is obtained by correcting the free-space kernel by a harmonic function.

== Fundamental solutions as distributional inverses <de-extA-fundamental-solutions>

#definition("Fundamental solution")[For a constant-coefficient differential operator $P(partial)$ on $RR^d$, a distribution $E$ is a fundamental solution if $P(partial)E=delta_0$ in the distributional sense. The sign convention is part of the operator: for the positive Laplacian $-Delta$, the equation is $-Delta E=delta_0$.]

Whenever the convolution $E * f$ is defined, distributional derivatives commute with convolution, yielding

$ P(partial)(E * f) = (P(partial)E) * f = delta_0 * f = f. $

For $f in C_c^(infinity)(RR^d)$ this holds immediately in $cal(D)'(RR^d)$, whereas extending $E * f$ to rougher or noncompactly supported data requires integrability or decay assumptions to define the convolution; even when $E * f$ is defined, the identity alone establishes neither uniqueness nor boundary conditions.

#theorem([Free-space fundamental solution for $-Delta$])[Let $d>=3$ and let $omega_(d-1)$ be the surface area of the unit sphere in $RR^d$. Then

$ Phi_(d)(x) = 1/((d-2)omega_(d-1)) |x|^(2-d) $

is locally integrable and satisfies $-Delta Phi_d=delta_0$. In dimension two, $Phi_2(x)=-(1/(2 pi)) log |x|$ has the same property.]

#proof[
Away from the origin, a radial function $h(r)$ satisfies $Delta h=h''+(d-1)h'/r$. Substitution shows that each displayed $Phi_d$ is harmonic for $r>0$. In dimensions $d>=3$ its radial derivative is

$ partial_r Phi_(d)(r) = -1/omega_(d-1) r^(1-d), $

so the outward flux of $-gradient Phi_d$ through every sphere of radius $r$ is exactly one. For $d=2$, $partial_r Phi_2=-1/(2 pi r)$, and the same flux calculation gives one. Integrating by parts on ${|x|>epsilon}$ against $phi in C_c^(infinity)(RR^d)$, the flux integral $-integral_(|x|=epsilon) phi partial_r Phi_d d S$ averages $phi$ over the sphere of radius $epsilon$ and converges to $phi(0)$ by continuity, while the remaining inner-boundary integral $integral_(|x|=epsilon) Phi_d partial_r phi d S$ is $O(epsilon)$ for $d>=3$ (and $O(epsilon|log epsilon|)$ for $d=2$) and vanishes as $epsilon arrow.b 0$. Thus $-Delta Phi_d$ acts on every test function as evaluation at zero, which is $delta_0$.
]

In one dimension the corresponding identity is $-partial_x^2(-|x|/2)=delta_0$. The singularity at the origin is essential: these kernels are not classical solutions there. The distributional calculation is valid because the singularities are locally integrable and their flux records the point source.

#example("A point source in three dimensions")[For a point source of nonzero strength $m$ at the origin, $u(x)=m/(4 pi|x|)$ solves $-Delta u=m delta_0$ distributionally in $RR^3$. Away from zero it is harmonic. Its potential decays at infinity, but it is unbounded at the source; no pointwise equation at the origin is claimed.]

== Causal kernels for heat and waves <de-extA-causal-kernels>

For the whole-space heat equation $u_t-kappa Delta u=0$ with $kappa>0$, define

$ K_(kappa)(x,t) = cases((4 pi kappa t)^(-d/2) exp(-|x|^2/(4 kappa t)) & quad t>0, 0 & quad t<0). $

For each $t>0$, this is a Gaussian of total mass one. Direct differentiation gives $(partial_t-kappa Delta) K_kappa=0$ for $t>0$, while the Gaussian converges to $delta_0$ as $t arrow.b 0$. Integrating against a smooth compactly supported test function in space-time and integrating by parts across $t=0$ therefore gives

$ (partial_t-kappa Delta) K_kappa = delta_(x=0) delta_(t=0) $

in distributions. The zero value for negative time makes this the *causal* (retarded) kernel. For smooth compactly supported initial data $u_0$, $K_(kappa)(dot.op,t)*u_0$ solves the free-space initial-value problem; for a source $F$, the zero-initial-data formula is

$ u(x,t)=integral_0^t integral_(RR^d) K_(kappa)(x-y,t-s) F(y,s) d y d s. $

For smooth compactly supported data, these formulas are proved by differentiating under the integral sign and passing to the approximate-identity limit as $t arrow.b 0$. Because $K_(kappa)(dot.op,t)>=0$ has $L^1(RR^d)$ mass one for all $t>0$, the convolution $u_0 |-> K_(kappa)(dot.op,t)*u_0$ is directly defined on every $L^(p)(RR^d)$ ($1<=p<=infinity$), and Young's convolution inequality yields the global forward contraction bound $norm(K_(kappa)(dot.op,t)*u_0)_(L^p)<=norm(u_0)_(L^p)$ for all $t>0$. For $1<=p<infinity$, density of $C_c^(infinity)(RR^d)$ in $L^(p)(RR^d)$ together with this uniform contraction bound yields strong initial continuity $norm(K_(kappa)(dot.op,t)*u_0-u_0)_(L^p)->0$ as $t arrow.b 0$. At the endpoint $p=infinity$, $C_c^(infinity)(RR^d)$ is not dense in $L^(infinity)(RR^d)$ and $L^infinity$ norm convergence fails in general---for a step function such as $u_0(x)=1_(x_1>0)$, Gaussian smoothing gives $norm(K_(kappa)(dot.op,t)*u_0-u_0)_(L^infinity)=1/2$ for every $t>0$---so the initial condition instead holds weak-star in $L^(infinity)(RR^d)=(L^1(RR^d))^*$ (and uniformly only on subspaces such as $C_0(RR^d)$); extension to energy or distributional data still requires justifying the corresponding convolution and initial-trace limits. Because $K_(kappa)(x,t)>0$ for every $x in RR^d$ and $t>0$, diffusion has infinite propagation speed.

For the one-dimensional wave operator $partial_t^2-c^2 partial_x^2$, $c>0$, a retarded free-space fundamental solution is

$ W_(c)(x,t)=1/(2c) 1_(t>=|x|/c). $

To verify the normalization, set $r=t-x/c$, $s=t+x/c$, so $W_c=(1/(2c))1_(r>=0)1_(s>=0)$ and $partial_t^2-c^2 partial_x^2=4 partial_r partial_s$. Thus $(partial_t^2-c^2 partial_x^2)W_c=(2/c)delta_0(r)delta_0(s)=delta_0(x)delta_0(t)$, using the absolute Jacobian $2/c$ of $(x,t) |-> (r,s)$. The support is the forward light cone. Convolution with a smooth source restricted to positive time gives the zero-initial-data solution

$ u(x,t)=1/(2c) integral_0^t integral_(x-c(t-s))^(x+c(t-s)) F(y,s) d y d s. $

The integration region displays finite propagation: a source value contributes only if it lies in the backward cone of $(x,t)$. Both kernels are translation-invariant whole-space objects; neither imposes a boundary condition on a bounded region. Free-space heat, wave, and potential-theoretic constructions are treated in [6, Chs. 6--8; 7, Chs. 2--4; 20, Chs. 2--3, 6].

== Green identities and boundary data <de-extA-green-identities>

For $u,v in C^2(overline(Omega))$ on a bounded domain with sufficiently smooth boundary, the divergence theorem first gives Green's first identity,

$ integral_Omega gradient u dot.c gradient v d x = -integral_Omega u Delta v d x + integral_(partial Omega) u partial_n v d S, $

and, after subtracting the same formula with $u,v$ interchanged, the second Green identity

$ integral_Omega (v Delta u-u Delta v) d x = integral_(partial Omega) (v partial_n u-u partial_n v) d S. $

These are integration-by-parts identities, not existence theorems. To see the first sign, apply the divergence theorem to $u gradient v$; the second follows by cancellation of the cross terms. For the operator $-Delta$, both source terms change sign together.

#definition("Dirichlet Green function")[For a bounded domain $Omega$, a Dirichlet Green function for $-Delta$ is a kernel $G(x,y)$ such that, for fixed interior $x$, $-Delta_y G(x,y)=delta_x$ distributionally in $y$ and $G(x,y)=0$ for $y in partial Omega$. The pole singularity is locally the free-space fundamental solution; the boundary condition selects the correction by a harmonic function.]

#theorem("Symmetry of the Dirichlet Green function")[
  For a bounded sufficiently smooth domain, its Dirichlet Green kernel for
  $-Delta$ satisfies $G(x,y)=G(y,x)$ for distinct interior points.
] <de-extA-thm-green-symmetry>

#proof-sketch[Fix distinct interior points $x,y$ and apply Green's second identity to
  $G(x,z)$ and $G(y,z)$ on the domain with small balls about $x$ and $y$ removed.
  The outer-boundary terms vanish by the Dirichlet condition. The outward normal of the
  punctured domain points into each removed ball. The flux of $gradient G(x,z)$ with
  that normal tends to one at the sphere about $x$, by the normalization
  $-Delta_z G(x,z)=delta_x$. The singularity at $y$ contributes in the same way for
  $G(y,z)$. The other terms at the two spheres vanish in the limit, so the boundary
  integral tends to $G(y,x)-G(x,y)$ and must be zero.
]

Assume a bounded $C^2$ domain has a Dirichlet Green function, and that $u$ is a classical solution of $-Delta u=f$ with boundary trace $g$. Apply the second Green identity in the $y$ variable to $u(y)$ and $G(x,y)$ on the domain with a small ball about $x$ removed, then let its radius go to zero. The inner flux gives $u(x)$ and the outer boundary term gives the Poisson contribution:

$ u(x)=integral_Omega G(x,y) f(y) d y + integral_(partial Omega) P(x,y) g(y) d S_y, quad P(x,y)=-partial_(n_y)G(x,y). $

In particular, for homogeneous Dirichlet data only the volume potential remains. The formula is derived here for regular data and solutions; weak versions require trace and integrability hypotheses. Existence of Green functions, boundary regularity, and extensions to rough data are separate elliptic results [6, #("\u{00A7}")#("\u{00A7}")6.2--6.4; 7, Ch. 4; 20, Chs. 2, 5].

#example("The interval Green function")[On $0<x<L$, the Dirichlet Green function for $-partial_x^2$ is

$ G(x,y)=cases((x(L-y))/L & quad x<=y, (y(L-x))/L & quad y<=x). $

It is continuous at $x=y$, vanishes at both endpoints, and its $x$-derivative has jump $partial_x G(y^+,y)-partial_x G(y^-,y)=-1$. Hence $-partial_x^2 G(dot.op,y)=delta_y$. For continuous $f$, the function $u(x)=integral_0^L G(x,y)f(y)d y$ satisfies $-u''=f$ and $u(0)=u(L)=0$. Differentiating the two integrals split at $y=x$ verifies this directly.]

#remark("What a Green function does not guarantee")[
A fundamental solution need not be unique: adding any nonzero solution of $P(partial)h=0$ gives another one. A Green function additionally encodes a domain and boundary condition, but may fail to exist in the desired class or may have poor regularity near a nonsmooth boundary. On an unbounded domain uniqueness may require a further condition at infinity; for an oscillatory operator such as the Helmholtz operator, an outgoing radiation condition can be essential. A Green representation is therefore a construction tool only after the operator, domain, data class, and solution concept have been fixed.]

== Exercises <de-extA-exercises>

#exercise("Check the planar flux")[Compute $partial_r Phi_2$ and use the divergence theorem on an annulus to verify the coefficient in $Phi_2=-(1/(2 pi))log|x|$. Explain why the logarithm is locally integrable.] <de-extA-ex-planar-flux>

#exercise("Heat source formula")[Starting from the causal heat kernel, differentiate the Duhamel formula for smooth compactly supported $F$ and verify $u_t-kappa Delta u=F$ with $u(dot.op,0)=0$. Identify where the approximate-identity limit is used.] <de-extA-ex-heat-source>

#exercise("Build an interval Green function")[For $-u''+alpha u=f$ on $(0,L)$ with zero endpoint values and $alpha>0$, determine the two homogeneous solutions to use on either side of the pole and impose continuity and the derivative jump. Compare the resulting kernel with the one for $alpha=0$.] <de-extA-ex-interval-green>

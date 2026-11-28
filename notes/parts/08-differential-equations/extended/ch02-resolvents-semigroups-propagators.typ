#import "/notes/common/template.typ": definition, theorem, example, exercise, proof, proof-sketch, recall, remark

= Resolvents, Semigroups, and Propagators <de-extB-title>

The Fourier-mode solutions of the heat and wave equations (@de-pde-models) are instances of strongly continuous semigroups $T(t)$ on a Banach space $X$. In a boundary-value problem, the generator domain encodes the boundary conditions and the regularity needed for $A$ to act. For $Re(lambda)$ above the exponential growth rate of $T(t)$, the resolvent $(lambda I-A)^(-1)$ is the Laplace transform of $T(t)$.

== Strongly continuous semigroups and generators <de-extB-semigroups>

#definition("Semigroup and generator")[Let $X$ be a Banach space. A strongly continuous semigroup on $X$ is a family of bounded linear maps $T(t)$, $t>=0$, satisfying

$ T(0)=I, quad T(t+s)=T(t)T(s), \
  quad forall x in X, lim_(t arrow.b 0)T(t)x=x. $

Its generator is the operator

$ A x = lim_(h arrow.b 0) (T(h)x-x)/h $

on the domain $D(A)$ of those $x$ for which the limit exists. The generator is generally unbounded and its domain is part of its definition.]

#theorem("Generator structure proposition")[
  The generator $A$ of a strongly continuous semigroup on a Banach space $X$ is
  densely defined and closed.
] <de-extB-thm-generator-structure>

#proof-sketch[For $h>0$, define $x_h=(1/h)integral_0^h T(s)x d s$. Strong continuity gives
  $x_h -> x$, and the semigroup law gives $A x_h=(T(h)x-x)/h$, so $x_h in D(A)$
  and the domain is dense. For closedness, suppose $x_n -> x$ and $A x_n -> y$.
  Passing to the limit in the integrated orbit identity gives

  $ T(t)x-x=integral_0^t T(s)y d s. $

  Dividing by positive $t$ and letting $t$ tend to zero yields $x in D(A)$ and
  $A x=y$.
]

For $x in D(A)$, the semigroup law implies $d/(d t)(T(t)x)=T(t)A x=A T(t)x$, so $t |-> T(t)x$ belongs to $C^1([0,infinity);X) inter C([0,infinity);D(A))$ and solves $u_t=A u$ globally on $[0,infinity)$. For general $x in X$, continuity of $T(t)$ yields only a continuous trajectory in $C([0,infinity);X)$ (a mild solution), without asserting a classical derivative at $t=0$.

#definition("Resolvent")[For a closed operator $A$ on a complex Banach space $X$, the resolvent set consists of those $lambda in CC$ for which $lambda I-A:D(A)->X$ is bijective and has a bounded inverse on $X$. That inverse, when it exists, is $R(lambda,A)=(lambda I-A)^(-1)$. (When a semigroup is initially posed on a real Banach space $X_RR$, one restricts to real $lambda$ or passes to the complexification $X=X_RR+i X_RR$.)]

#theorem("Laplace-transform formula for the resolvent")[Suppose $T(t)$ is a strongly continuous semigroup on a complex Banach space $X$ with $norm(T(t))<=M e^(omega t)$ for constants $M,omega$, and let $A$ be its generator. If $Re(lambda)>omega$, then $lambda$ belongs to the resolvent set of $A$ and

$ R(lambda,A)x = integral_0^infinity e^(-lambda t) T(t)x d t. $
]

#proof[
For $Re(lambda)>omega$, the bound $norm(e^(-lambda t)T(t)x)<=M e^(-(Re(lambda)-omega)t)norm(x)$ makes the integral converge absolutely in $X$ and gives the operator-norm estimate $norm(R_lambda)<=M/(Re(lambda)-omega)$, where $R_lambda x$ denotes the integral. By the semigroup law and a change of variables,

$ T(h)R_lambda x = e^(lambda h)(R_lambda x-integral_0^h e^(-lambda s)T(s)x d s). $

Strong continuity gives, on taking the difference quotient as $h arrow.b 0$, $A R_lambda x=lambda R_lambda x-x$. Hence $R_lambda x in D(A)$ and $(lambda I-A)R_lambda x=x$. Conversely, for $y in D(A)$, integrate

$ -d/(d t)(e^(-lambda t)T(t)y) = e^(-lambda t)T(t)(lambda I-A)y $

from zero to infinity. The exponential growth bound makes the term at infinity vanish, leaving $R_(lambda)(lambda I-A)y=y$. Thus $R_lambda$ is the bounded two-sided inverse.
]

The theorem starts with a given semigroup; generation criteria for an operator are a separate result of functional analysis (see Pazy [19, Chs. 1--2]). For the homogeneous evolution $u_t=A u$, $u(0)=f$, its Laplace transform $v=integral_0^infinity e^(-lambda t) u(t) dif t$ solves the stationary equation $(lambda I-A)v=f$. For a forced evolution the right-hand side is $u(0)+hat(F)(lambda)$ wherever the transforms converge; in particular, a constant forcing $F(t)=f$ contributes $f/lambda$ when $Re(lambda)>0$.

== The heat semigroup and its resolvent <de-extB-heat>

Let $X = L^2(0, L)$ be the complex Hilbert space of square-integrable functions (extending Core's real sine expansion linearly to complex data), $kappa > 0$, and impose homogeneous Dirichlet boundary conditions, with the $L^2$-orthonormal sine eigenbasis and decay rates

$ e_(n)(x) = sqrt(2 / L) sin(n pi x / L), quad mu_n = kappa (n pi / L)^2. $

#recall("Dirichlet heat Fourier solution and weak uniqueness")[
  For every $f in L^2(0, L)$, @de-pde-prop-heat-fourier proves that the Fourier sine solution $T(t)f = sum_(n=1)^infinity e^(-mu_n t) (f, e_n) e_n$ belongs to $C([0, infinity); X)$ with $T(0)f = f$, satisfies the $L^2$ contraction bound $norm(T(t)f)_(L^2) <= norm(f)_(L^2)$ for all $t >= 0$, and is $C^infinity$ on $[0, L] times (0, infinity)$ (with no classical derivative claimed at $t = 0$ for arbitrary $L^2$ data). By uniqueness in @de-pde-thm-weak-heat, it coincides with the homogeneous energy weak solution.
]

The exponential multipliers yield $T(t+s)=T(t)T(s)$ mode by mode; Core's continuity at $t=0$ and the contraction bound thus make this a strongly continuous contraction semigroup. Its generator has Fourier coefficients $-mu_n(f,e_n)$, by taking the difference quotient in each mode. Parseval and $|(e^(-mu_n t)-1)/t|<=mu_n$ show that the generator domain consists exactly of those with $sum_n mu_n^2 |(f,e_n)|^2<infinity$. By the sine characterization of the Dirichlet Laplacian this domain is $D(A)=H^2(0,L) inter H_0^1(0,L)$, where $A= kappa partial_(x x)$.

Because the heat semigroup is a contraction ($M=1$, $omega=0$), the Laplace-transform theorem places the entire right half-plane $Re(lambda)>0$ in the resolvent set; spectrally,

$ R(lambda,A)g = sum_(n=1)^infinity (g,e_n)/(lambda+mu_n) e_n. $

Applying $lambda I-A$ coefficientwise returns $g$; since $|lambda+mu_n|>=Re(lambda)+mu_1>0$, Parseval gives the $L^2$ operator-norm bound $norm(R(lambda,A))<=(Re(lambda)+mu_1)^(-1)$, and weighted summability with $mu_n^2$ places $R(lambda,A)g$ in $D(A)=H^2(0,L)inter H_0^1(0,L)$. The result is the unique weak solution of

$ lambda v-kappa v''=g, quad v(0)=v(L)=0. $

Here the series verifies the resolvent identity directly, while the preceding theorem explains why it is also the Laplace transform of the heat evolution.

#theorem("Spectrum of the Dirichlet heat generator")[
  In the setting above,

  $ sigma(A)={-mu_n:n>=1}. $

  For $lambda in.not sigma(A)$, the eigenbasis diagonalizes the resolvent:

  $ R(lambda,A)e_n=(lambda+mu_n)^(-1)e_n. $

  Since $A$ is self-adjoint, its resolvent norm is

  $ norm(R(lambda,A))=1/inf_(n>=1) abs(lambda+mu_n). $
] <de-extB-thm-heat-spectrum>

#proof-sketch[
  Each $-mu_n$ obstructs invertibility by the eigenvector $e_n$. For $lambda$ not in
  this set, $mu_n -> infinity$ ensures that $1/(lambda+mu_n)$ and $mu_n/(lambda+mu_n)$
  are bounded in $n$. The first multiplier is therefore a bounded map on $L^2$, and
  the second places its range in $D(A)$. The inverse identities hold coefficientwise,
  and Parseval gives the stated norm (sharp by testing single modes).
]

#example("One resolvent mode")[Take $g=e_2$. Since $A e_2=-4 kappa pi^2/L^2 e_2$, the unique resolvent solution for $Re(lambda)>0$ is

$ v=1/(lambda+4 kappa pi^2/L^2)e_2. $

Substitution into $lambda v-kappa v''=e_2$ verifies the equation and the endpoint data. The pole at $lambda=-4 kappa pi^2/L^2$ is an eigenvalue obstruction, not a singularity of the resolvent in its stated half-plane.]

== Wave propagators and variation of constants <de-extB-wave>

For the Dirichlet wave equation $u_(t t) = c^2 u_(x x)$ ($c > 0$) on $(0, L)$, write the state as $U = (u, v)$ with $v = u_t$ in the energy space $X_w = H_0^1(0, L) times L^2(0, L)$. The formal generator is

$ A_(w)(u, v) = (v, c^2 u_(x x)), quad D(A_w) = (H^2(0, L) inter H_0^1(0, L)) times H_0^1(0, L). $

#recall("Dirichlet wave modes and energy conservation")[
  On $(0, L)$ with homogeneous Dirichlet data, separation of variables (@de-pde-models) with frequencies $omega_n = c n pi / L$ solves the wave equation in sine modes, and @de-pde-thm-wave-energy proves conservation of the energy $E(t) = 1/2 integral_0^L (u_t^2 + c^2 u_x^2) dif x$ and uniqueness for all $t in RR$, extending by approximation to $C(RR; H_0^1(0, L)) inter C^1(RR; L^2(0, L))$ [6, Ch. 7; 7, Ch. 2].
]

In first-order coordinates $(u, v) = (u, u_t)$, Core's mode evolution and conserved energy yield a strongly continuous isometric group on $X_w$ for all $t in RR$---globally defined and reversible in time, unlike the forward-only heat semigroup---preserving the equivalent energy norm $sqrt(c^2 norm(u_x)_2^2 + norm(v)_2^2)$. Because its modes oscillate with unit modulus rather than decaying, the group does not smooth rough initial data; for the energy-space extension and regularity, see [6, Ch. 8; 7, Ch. 2; 20, Ch. 6].

For either evolution, an inhomogeneous equation $U_t=A U+F(t)$ has the variation-of-constants formula when the Bochner integral is defined (for example, $F in L^1(0,T;X)$):

$ U(t)=T(t)U_0+integral_0^t T(t-s)F(s)d s. $

It defines a mild solution $U in C([0,T];X)$. If $norm(T(t))<=M e^(omega t)$, the solution is bounded in $norm(dot.op)_X$ by

$
  norm(U(t))_X &<= M e^(omega t)norm(U_0)_X \
  &quad + integral_0^t M e^(omega(t-s))norm(F(s))_X d s.
$

For the wave equation a scalar source enters as $F=(0,f)$; differentiating the formula for regular data verifies the forced equation, and energy-space approximation gives the weak formulation. This is the operator version of the Duhamel integrals for heat and waves.

#remark("Scope and hypotheses")[
A semigroup is a family of bounded maps, not a claim that $A$ is bounded or that $A u$ is pointwise defined for every state. The generator domain specifies where the differential equation holds strongly; outside it, solutions are mild or weak. The resolvent formula above requires exponential growth control and $Re(lambda)>omega$. For a bounded domain, boundary conditions are built into the operator domain; using the free-space differential expression without its domain does not determine a PDE problem.]

== Exercises <de-extB-exercises>

#exercise("Generator of a scalar decay")[For $T(t)x=e^(-a t)x$ ($a in RR$) on $CC$ (the complexification of the real decay semigroup on $RR$), compute its generator, its resolvent set and resolvent operator (both over $CC$ and over $RR$), and then verify the Laplace-transform formula on its convergence domain ($Re(lambda)>-a$ over $CC$, or real $lambda>-a$ over $RR$).] <de-extB-ex-scalar-resolvent>

#exercise("Heat resolvent in modes")[Use the sine expansion to solve $lambda v-kappa v''=g$ on $(0,L)$ with zero endpoint values. State the norm bound for the resolvent when $lambda>0$ and explain what happens as $lambda$ approaches a negative eigenvalue.] <de-extB-ex-heat-resolvent>

#exercise("Forced wave propagator")[For a single wave mode with forcing $F_(n)(t)$, derive the variation-of-constants formula using the $2 times 2$ oscillator system. Compare its sine kernel with the space-time wave kernel in note A.] <de-extB-ex-wave-forcing>

#import "/notes/common/template.typ": definition, theorem, proposition, example, exercise, proof, proof-sketch, remark, reference-note, key-idea
#import "/notes/common/references.typ": part-ref

= Computational Physics: Sampling, Structure, and Scales <na-extA-computational-physics>

Three limitations of the core deterministic methods motivate the extensions in these notes. First, tensor-product quadrature rules from Core Chapter 5 (*Numerical Quadrature and Differentiation*) require $m^d$ evaluations for $m$ nodes per axis, degrading order-$p$ accuracy to $O(N^(-p/d))$ in $N$ total evaluations and motivating Monte Carlo and MCMC. Second, standard ODE integrators from Core Chapter 8 (*Numerical Integration of ODEs*) allow secular drift in geometric invariants over long times, motivating symplectic schemes. Third, resolving microscales $epsilon << 1$ in ODEs or PDEs (Core Chapter 9, *Discretization of PDEs: Finite Differences and Finite Elements*) forces $O(epsilon)$ meshes or steps, motivating averaging and homogenization. These methods build on the core stability and error-accounting framework rather than replacing it.

== Three kinds of error

Adapting the compatible error budget of @na-def-error-budget from a deterministic iterate to a random simulation estimate $hat(Q)_h$ (for physical truth $Q_*$, model quantity $Q$, and discrete target $Q_h$ in a common norm or scalars) replaces the algebraic-and-rounding remainder with *sampling uncertainty* $|Q_h - hat(Q)_h|$:
$ |Q_* - hat(Q)_h| <= |Q_* - Q| + |Q - Q_h| + |Q_h - hat(Q)_h|. $
Here $|Q_* - Q|$ is *model error* and $|Q - Q_h|$ is *discretization bias*; algebraic and rounding errors split similarly if kept separate. Increasing sample size can reduce the sampling standard error without changing discretization bias $|Q - Q_h|$ or model error $|Q_* - Q|$. The realized sampling error need not decrease monotonically, and a small standard error certifies neither discretization accuracy nor model fidelity.

== Monte Carlo integration and importance sampling

For a measurable $f:D -> RR$ and finite-volume domain $D subset RR^d$, the integral is
$
  I &= integral_D f(x) dif x.
$
If $X_1,...,X_N$ are independent samples from a density $p$ with $p(x)>0$ wherever $f(x) != 0$ (up to sets of measure zero), then
$ hat(I)_N = 1/N sum_(i=1)^N f(X_i)/p(X_i) $
is an unbiased estimator provided
$
  integral_D |f(x)| dif x < infinity.
$
If the second moment is finite, its variance is
 $
   op("Var")(hat(I)_N) &= 1/N (integral_D f(x)^2/p(x) dif x-I^2).
 $
Thus the root-mean-square ($L^2$) sampling error scales as $O(N^(-1/2))$ as $N -> infinity$, independent of dimension $d$---in contrast to $d$-dimensional product quadrature rules of order $p$, whose error scales as $O(N^(-p/d))$ in $N$ evaluations. Dimension independence holds only for the exponent: the variance prefactor is
$
  sigma^2 = integral_D f(x)^2/p(x) dif x - I^2.
$
It can grow exponentially in $d$ or diverge if $p$ is poorly matched to $f$.

#theorem("Monte Carlo mean and error")[
  Let $Y_i=f(X_i)/p(X_i)$ be i.i.d. with $E(Y_i)=I$ and finite variance $sigma^2$. Then $E(hat(I)_N)=I$ and $op("Var")(hat(I)_N)=sigma^2/N$. If $sigma^2>0$, then by #part-ref(<ps-u1-thm-clt>, [Part XI, Chapter 1's classical i.i.d. central limit theorem]),
  $ sqrt(N)(hat(I)_N-I)/sigma ->^d N(0,1) $
  as $N -> infinity$.
]

#proof[
  Linearity of expectation gives
$
  E(hat(I)_N) &= N^(-1)sum_i E(Y_i) \
  &= I.
$
Independence makes all cross-covariances vanish, so
  $
    op("Var")(N^(-1)sum_i Y_i) &= N^(-2)sum_i op("Var")(Y_i) \
    &= sigma^2/N.
  $
  The normal limit follows by applying #part-ref(<ps-u1-thm-clt>, [Part XI, Chapter 1's classical i.i.d. central limit theorem]) to the $Y_i$; its finite-variance hypothesis is essential. It is an asymptotic statement, not a finite-sample guarantee.
]

The sample variance is
$
  S_N^2 = (N-1)^(-1)sum_i (Y_i-hat(I)_N)^2.
$
Then $S_N/sqrt(N)$ estimates the standard error. The interval $hat(I)_N +/- 1.96 S_N/sqrt(N)$ is an approximate 95% confidence interval only in the asymptotic normal regime for independent, identically distributed draws. With known finite variance, Chebyshev's inequality gives the distribution-free bound $op("Pr")(|hat(I)_N-I|>=r)<=sigma^2/(N r^2)$, which ceases to be guaranteed if $sigma^2$ is replaced by the random estimate $S_N^2$. Heavy-tailed ratios $f/p$ can have infinite variance, invalidating both the CLT and the $S_N/sqrt(N)$ standard-error scaling.

#definition("Importance sampling")[
  For a proposal density $q$ satisfying $q(x)>0$ wherever $f(x) != 0$ almost everywhere, sample $X_i ~ q$ and use:
$
  hat(I)_N = 1/N sum_i f(X_i)/q(X_i).
$
The estimator targets the same integral; its variance is finite only if
$
  integral_D f(x)^2/q(x) dif x < infinity.
$
]

Reducing $op("Var")(hat(I)_N)$ requires minimizing the second moment $integral_D f^2/q dif x$. By Cauchy--Schwarz,
 $
   (integral_D |f| dif x)^2 &<= (integral_D f^2/q dif x)(integral_D q dif x) \
   &= integral_D f^2/q dif x.
 $
Equality holds for the following density, when it is well-defined:
$
  q(x)=abs(f(x)) / (integral_D abs(f)).
$
For nonnegative $f$ with nonzero integral, the ideal proposal $q=f/I$ sets every weight $f(X)/q(X)$ equal to $I$ (zero variance), but requires knowing the target integral $I$ in advance. Conversely, a proposal satisfying $q > 0$ on the support of $f$ still yields infinite variance whenever $q$ decays faster than $f^2$ in the tails or near singularities so that
$
  integral_D f^2/q dif x = infinity.
$

#example("A complete importance-sampling calculation")[
  Evaluate:
$
  I &= integral_0^1 x dif x \
  &= 1/2.
$
Uniform sampling gives $Y=X$, with $E(Y)=1/2$ and $op("Var")(Y)=1/3-1/4=1/12$. At $N=1200$, the standard error is $sqrt(1/(12 dot 1200))=1/120 approx 0.00833$; a normal-approximation 95% half-width is about $1.96/120 approx 0.0163$. Choosing instead $q(x)=2x$ on $[0,1]$ (sampled as $X=sqrt(U)$ for uniform $U$ on $(0,1)$) makes every importance weight $X/(2X)=1/2$ almost surely, reducing the sampling variance to zero. Zero variance occurs here only because $q(x)=2x$ already incorporates the exact normalizing constant $I=1/2$, which is unknown in general problems.
] <na-extA-ex-mc-calc>

#remark("Random numbers and reproducibility")[
  The probability bounds idealize draws as independent samples from the stated law, whereas a computer executes a deterministic pseudorandom generator. Reproducing a run requires recording the generator algorithm, seed, stream-splitting rule, and sample count; a fixed seed ensures repeatability, not statistical independence. Parallel runs require a generator's independent-stream or substream mechanism rather than duplicated states.
]

== Markov chain Monte Carlo

In MCMC, samples $X_0,X_1,...$ are dependent and are generated by a Markov transition kernel $K$. A probability measure $pi$ is invariant if $pi K=pi$. A sufficient route to invariance is detailed balance:
$ pi(dif x) K(x,dif y)=pi(dif y) K(y,dif x). $
Integrating over $x$ shows
$
  integral pi(dif x)K(x, A) &= integral_A pi(dif y)K(y, X) \
  &= pi(A),
$
for every measurable set $A$. Detailed balance is sufficient, not necessary, for invariance.

For a target density $pi$ known up to a normalizing constant and a proposal density $r(y|x)$, the Metropolis--Hastings step proposes $y$ and accepts it with probability
$ alpha(x,y)=min(1, (pi(y)r(x|y))/(pi(x)r(y|x))). $
Otherwise it stays at $x$. The ratio cancels the unknown normalizing constant. The accepted off-diagonal flow is
$ pi(x)r(y|x)alpha(x,y)=min(pi(x)r(y|x), pi(y)r(x|y)), $
which is symmetric in $x,y$; the rejection mass stays on the diagonal. Hence the full transition satisfies detailed balance. This derivation assumes the proposal and target densities are evaluated on their common support; proposals that cannot reach part of the target support need separate treatment and generally cannot yield the intended target as a unique limit.

#example("A two-state chain and its dependence")[
  Taking $a=0.1$ and $b=0.2$ in #part-ref(<ps-u2-ex-twostate>, [Part XI, Chapter 2's two-state chain]) gives transition matrix $K=mat(0.9,0.1; 0.2,0.8)$ on states $0,1$, stationary law $pi=(2/3,1/3)$, and nontrivial eigenvalue $rho=1-a-b=0.7$. Detailed balance holds because $(2/3)(0.1)=(1/3)(0.2)=1/15$. For $g(x)=1$ when $x=1$ and $0$ otherwise, the stationary variance is $2/9$ and $op("Cov")(g(X_0),g(X_k))=(2/9)(0.7)^k$. The integrated autocorrelation factor is:
$
  tau &= 1+2 sum_(k=1)^infinity rho^k \
  &= (1+rho)/(1-rho) \
  &= 17/3.
$
Thus $N$ transitions have asymptotic effective sample size $N/tau=3N/17$ rather than $N$: applying the i.i.d. variance formula underestimates the asymptotic variance by the factor $tau=17/3$ and the standard error by $sqrt(tau)$.
] <na-extA-ex-mcmc-two-state>

#definition("Asymptotic variance for a stationary chain")[
  For a stationary chain $(X_k)_(k >= 0)$ with invariant law $pi$ and a square-integrable observable $g$ with mean $pi(g)$, write $gamma_k = op("Cov")(g(X_0), g(X_k))$ and let $W_N = sum_(k=0)^(N-1) (g(X_k) - pi(g))$ be the centered partial sum. When the covariance series converges, the normalized variance $op("Var")(W_N) slash N$ converges to the *asymptotic variance*
  $ sigma^2_M = lim_(N -> infinity) (op("Var")(W_N))/N = gamma_0 + 2 sum_(k=1)^infinity gamma_k. $
  If, in addition, $W_N slash sqrt(N)$ converges in distribution to a centered normal law (a Markov-chain CLT) and the sequence $((W_N slash sqrt(N))^2)_(N >= 1)$ is uniformly integrable (#part-ref(<ps-u2-def-ui>, [Part XI, Chapter 2])), then $sigma^2_M$ equals the variance of that limiting normal law; in that regime, when $sigma^2_M > 0$, the *asymptotic effective sample size* for estimating $pi(g)$ is $N gamma_0 slash sigma^2_M$.
]

Almost-sure convergence of time averages to $pi(g)$ as $N -> infinity$ for every $pi$-integrable $g$ holds from admissible starting states under ergodic conditions---for example, when the chain is $pi$-irreducible, aperiodic, and positive Harris recurrent on the target support. Invariance and detailed balance alone do not supply these conditions (for instance, the identity kernel satisfies detailed balance while failing irreducibility, @na-extA-ex-mcmc). Mere integrability does not in general guarantee a Markov-chain CLT. For a stationary chain with square-integrable $g$, convergence of the covariance series gives $lim_(N -> infinity) op("Var")(W_N) slash N = sigma^2_M$, but even when $W_N slash sqrt(N)$ also satisfies a CLT, the limiting normal variance can be strictly smaller than $sigma^2_M$ if second-moment mass escapes into rare tails; uniform integrability of $((W_N slash sqrt(N))^2)_(N >= 1)$ rules this out and ensures that the limiting normal variance equals $sigma^2_M$ (replacing the i.i.d. variance $gamma_0$). One widely used *sufficient* criterion for a Markov-chain CLT with limiting variance $sigma^2_M$ combines geometric ergodicity with the moment condition
$
  integral abs(g)^(2+delta) pi(dif x) < infinity
$
for some $delta > 0$. Neither condition is universally necessary: for the independent resampling kernel $K(x, dot) = pi$, taking $g >= 0$ with tail $op("Pr")(g(X) > t) = t^(-2) (log t)^(-2)$ for large $t$ yields finite second moment (so the classical i.i.d. CLT still holds) even though every $(2 + delta)$-moment diverges; likewise, a stationary chain whose first coordinate alternates deterministically between $0$ and $1$ while its second coordinate draws i.i.d. fair $plus.minus 1$ values has period $2$ and fails to mix, yet observing the second coordinate still satisfies the ordinary CLT.

Trace plots, estimated autocorrelation, batch means, multiple-chain $hat(R)$, and estimated effective sample size can detect failure to mix but cannot prove finite-run convergence: a single chain or multiple chains with similar starts can appear stationary while omitting a separated mode, and long-lag correlation estimates carry high variance. Documenting a chain therefore requires specifying the target, proposal, tuning, initial states, burn-in or adaptation rule, and diagnostic limits.

== Structure-preserving time integration

General ODE integrators (Core Chapter 8) bound global error over a fixed interval $[t_0, T]$ as $h -> 0$, but over long horizons they typically permit secular drift in conserved invariants. For separable Hamiltonian mechanics $H(q,p)=1/2 p^T M^(-1)p+V(q)$ with symmetric positive-definite mass matrix $M$, Hamilton's equations are $q'=M^(-1)p$, $p'=-gradient V(q)$. A map $Phi$ is symplectic when its Jacobian satisfies $D Phi^T J D Phi=J$, where $J=mat(0,I; -I,0)$; symplecticity preserves the canonical two-form rather than the exact Hamiltonian $H$.

The kick $K_s (q,p)=(q,p-s gradient V(q))$ and drift $D_s (q,p)=(q+s M^(-1)p,p)$ are symplectic shears. Their Jacobians are block triangular with identity diagonal blocks and symmetric off-diagonal blocks ($gradient^2V$ and $M^(-1)$), which satisfy the symplectic matrix identity. Therefore their composition, the velocity-Verlet or leapfrog map, is given by
$
  p_(n+1/2) &= p_n-(h/2)gradient V(q_n) \
  q_(n+1) &= q_n+h M^(-1)p_(n+1/2) \
  p_(n+1) &= p_(n+1/2)-(h/2)gradient V(q_(n+1)).
$
It is symplectic and time-reversible, and requires one new force evaluation $gradient V$ per step (reusing $gradient V(q_(n+1))$ at the start of the next step). For a smooth force with bounded derivatives along the trajectory, velocity-Verlet has local defect $O(h^3)$ and global error $O(h^2)$ on a fixed interval as $h -> 0$. Symplecticity does not confer unconditional stability at finite $h$ or control error at an arbitrary step size.

#example("A harmonic-oscillator step")[
  For $q'=p$, $p'=-q$, start at $(q_0,p_0)=(1,0)$ and take $h=0.1$. One Verlet step gives $p_(1/2)=-0.05$, $q_1=0.995$, and $p_1=-0.09975$. The exact values are $(cos(0.1),-sin(0.1)) approx (0.99500417,-0.09983342)$. The initial energy is $H_0=0.5$; the computed energy is $H_1=(q_1^2+p_1^2)/2=0.49998753125$, not exactly $H_0$. The recurrence $q_(n+1)=(2-h^2)q_n-q_(n-1)$ has oscillatory bounded solutions for $0<h<2$; at $h=2$ its repeated root $-1$ permits linear growth under perturbations. Thus symplecticity neither conserves $H$ exactly nor removes the finite-$h$ stability bound $h < 2$.
] <na-extA-ex-verlet>

For nonseparable Hamiltonian systems where explicit kick-drift splitting does not apply, implicit midpoint remains symplectic and second-order ($O(h^2)$ as $h -> 0$) at the cost of solving a nonlinear system each step. On the scalar test equation its stability function $(1+z/2)/(1-z/2)$ is A-stable but not L-stable (its modulus approaches $1$ rather than $0$ as $Re(z) -> -infinity$), so stiff decaying modes oscillate rather than damp rapidly. Energy-preserving discrete-gradient methods conserve $H$ directly but are not in general symplectic. When $H$ is analytic on a neighborhood of a compact region containing the trajectory and the fixed step $h$ is sufficiently small, backward-error analysis constructs a nearby modified Hamiltonian whose value stays nearly constant over long finite times while the trajectory remains in that region. This result establishes neither exact energy conservation nor unconditional stability. Moreover, naive adaptive step selection, nonsymmetric force approximations, or noncanonical constraints destroy symplecticity unless designed to preserve it.

== Multiscale numerical methods

Resolving a microscopic scale $epsilon << 1$ directly can require step sizes or grid spacings of size $O(epsilon)$, which costs at least $Omega(epsilon^(-1))$ points or steps in one resolved dimension of fixed length. Multiscale methods replace full resolution by effective slow or macroscopic models, whose accuracy is a mathematical theorem under explicit attraction, ergodicity, or ellipticity hypotheses rather than an automatic consequence of small $epsilon$.

For $x'=F(x,y)$, $epsilon y'=G(x,y)$ with $0<epsilon<<1$, an equilibrium closure $y approx phi(x)$ requires $G(x,phi(x))=0$ and is justified when, for each relevant $x$, the fast system $dif Y/dif s=G(x,Y)$ has a unique attracting equilibrium $phi(x)$, attraction is uniform with a spectral gap, and $F,G,phi$ are sufficiently smooth on the region visited. With well-prepared initial data, or after the fast initial layer, the reduced system $x'=F(x,phi(x))$ approximates the slow variable on fixed $O(1)$ time intervals with $O(epsilon)$ closure error as $epsilon -> 0$. If the fast subsystem oscillates or has multiple attractors, equilibrium closure fails; averaging then requires its own invariant-measure, ergodicity, and scale-separation hypotheses. Micro-macro or heterogeneous multiscale methods estimate the effective slow law via short micro-solves, adding micro-discretization and finite-window errors to the closure error.

For a one-dimensional periodic conductivity $a(x/epsilon)$ on a bounded interval $Omega=(0,L)$, assume $a$ is measurable, periodic with period one, and uniformly elliptic: $0<a_"min"<=a(y)<=a_"max"<infinity$. For $f in H^(-1)(Omega)$ impose homogeneous Dirichlet data and consider $-(a(x/epsilon)u'_epsilon)'=f$. As $epsilon -> 0$, the weak solutions in $H_0^1(Omega)$ converge weakly in $H^1$ to a homogenized solution with effective conductivity
$ a_"eff"=(integral_0^1 1/a(y) dif y)^(-1). $
This is the harmonic mean, not the arithmetic mean. The formula follows from the cell problem: for imposed unit macroscopic gradient, the one-dimensional flux $a(y)(1+chi'(y))$ is constant, and imposing periodicity gives
$
  integral_0^1 chi'(y) dif y=0,
$
forcing that constant to be $a_"eff"$. General homogenization results require their stated coercivity, geometry, and boundary hypotheses; weak convergence of $u_epsilon$ does not imply strong convergence of its rapidly varying gradient.

#example("A two-material periodic cell")[
  Let $a=1$ on half of each period and $a=4$ on the other half. Then the effective coefficient is
  $
    a_"eff" &= (1/2 dot 1 + 1/2 dot 1/4)^(-1) \
    &= (5/8)^(-1) \
    &= 8/5 \
    &= 1.6.
  $
  The arithmetic average is $2.5$ and would overpredict the conductivity for layers in series. A coarse model can use $a_"eff"$ instead of resolving each period only when the scale-separated periodic model is appropriate; boundary layers, nonperiodic structure, or unresolved macroscopic variation may require a different treatment.
] <na-extA-ex-homog>

Homogenization bias (the distance between $u_epsilon$ and its effective limit at finite $epsilon$) is distinct from coarse-grid discretization error ($h -> 0$), cell-problem discretization error, and model error in the assumed microstructure. Validating a homogenized calculation requires separating these terms---for example against a resolved representative cell---and restricting any claimed convergence rate in $epsilon$ and $h$ to the regularity and boundary-layer hypotheses that support it.

== Representative simulations

=== Particle dynamics: softened gravitational $N$-body model

For particles with positions $q_i in RR^3$ and momenta $p_i in RR^3$, masses $m_i>0$, and gravitational constant $G>0$, choose the softened potential
 $
   V_epsilon (q) = -G sum_(i<j) (m_i m_j) / sqrt(abs(q_i - q_j)^2 + epsilon^2), quad epsilon > 0,
 $
and kinetic energy $T=sum_i abs(p_i)^2 / (2 m_i)$. For fixed softening $epsilon$, this is a smooth separable Hamiltonian, so kick-drift-kick Verlet applies. Its pair force is equal and opposite and points along the line joining particles. Consequently the exact-force kicks preserve total momentum $P=sum_i p_i$ and angular momentum $L=sum_i q_i times p_i$; the drifts also preserve these quantities. The update is symplectic for fixed step and fixed softened model. It does not preserve the physical unsoftened gravitational energy exactly, and the softening itself changes close-encounter dynamics.

The error budget separates four contributions: softening bias from $epsilon$, time-discretization error governed by the shortest orbital or close-encounter time scale, force-approximation error, and floating-point accumulation. Under the small-step and bounded-trajectory hypotheses of backward-error analysis, bounded energy oscillations can coexist with inaccurate orbital phases. Energy behavior does not certify trajectory accuracy, and the backward-error guarantee need not apply when a close encounter is under-resolved. Direct pairwise summation costs $O(N^2)$ operations per force evaluation and preserves $P$ and $L$ up to roundoff when pair forces are accumulated symmetrically. Subquadratic tree or mesh approximations reduce per-step cost at the expense of force-approximation error and potential loss of exact momentum conservation or symplecticity, as do variable individual time steps.

=== Field dynamics: periodic wave equation

For the periodic wave equation $u_"tt"=c^2 u_"xx"$ with $c > 0$, use a uniform grid of spacing $Delta x$ and the centered discrete Laplacian $D_"xx"$. With $A_h=-c^2D_"xx"$, the field vector satisfies the semidiscrete system $u''+A_h u=0$, where $A_h$ is symmetric positive semidefinite in the grid inner product $lr(chevron.l  v,w  chevron.r)_h=Delta x sum_j v_j w_j$. Leapfrog time stepping is
$ u^(n+1)-2u^n+u^(n-1)=-k^2 A_h u^n. $
On a periodic one-dimensional grid, $lambda_"max" (A_h)<=4c^2/(Delta x)^2$. For uniform stability in the energy estimate below, impose a mesh-independent CFL margin $abs(c) k / Delta x <= 1 - eta$ for some fixed $eta in (0, 1)$. At equality $abs(c) k / Delta x = 1$, an even grid has a highest-frequency mode with a repeated root $-1$, which admits linear growth. Leapfrog preserves the discrete energy
$ E_h^(n+1/2)=1/2 norm((u^(n+1)-u^n)/k)_h^2+1/2 lr(chevron.l  u^n,A_h u^(n+1) chevron.r)_h. $

#proof-sketch[
  Subtract consecutive energy expressions. The kinetic difference is
  $1/(2k^2) lr(chevron.l (u^(n+1)-2u^n+u^(n-1)), u^(n+1)-u^(n-1) chevron.r)_h$. By the
  update, this is $-1/2 lr(chevron.l A_h u^n, u^(n+1)-u^(n-1) chevron.r)_h$. Symmetry of
  $A_h$ makes the potential-energy difference the opposite quantity, so $E_h^(n+1/2)$ is
  constant. Positivity follows from the equivalent form with midpoint
  $overline(u) = (u^(n+1) + u^n)/2$:
  $
    E_h^(n+1/2) = 1/2 lr(chevron.l v, (I - k^2 A_h / 4) v chevron.r)_h + 1/2 lr(chevron.l overline(u), A_h overline(u) chevron.r)_h,
  $
  where $v = (u^(n+1) - u^n)/k$. The stated CFL margin bounds $I - k^2 A_h / 4$ below by
  $(1 - (1 - eta)^2) I$ uniformly. The energy controls the discrete velocity and the
  spatial seminorm of the midpoint; it does not control a constant displacement.
]

For smooth periodic data, with starting errors of order $O((Delta x)^2+k^2)$ in the discrete energy and mean displacement and velocity (using the square root of energy as a norm on the nonconstant modes), the forced error recurrence and the uniform energy bound give global error $O((Delta x)^2+k^2)$ in $norm(dot)_h$ on a fixed time interval. The constant mode is controlled separately by its velocity and initial mean; on nonconstant modes the periodic discrete Poincar#("\u{00E9}") inequality controls displacement. Checking the discrete invariant is useful for finding implementation errors, but not as a stability certificate: outside the CFL range the energy can be indefinite and constant even on a growing mode. Even inside the range it cannot detect numerical dispersion (phase-speed error) or rule out continuum discretization error. Verification also requires checking grid and time refinement, the CFL ratio, the initial-data projection, and phase error against a known or refined reference solution.

#reference-note[
  The i.i.d. Monte Carlo central limit theorem and importance-sampling methods
  are developed in Robert and Casella, *Monte Carlo Statistical Methods*, 2nd
  ed. For general-state-space Markov-chain ergodic theorems and central limit
  conditions, see Meyn, Tweedie, and Glynn, *Markov Chains and Stochastic
  Stability*, 2nd ed.; detailed balance is only an invariance criterion, not a
  mixing guarantee. The modified-Hamiltonian result for small-step symplectic
  schemes is a backward-error theorem; see Hairer, Lubich, and Wanner,
  *Geometric Numerical Integration*. For averaging and periodic homogenization,
  see Pavliotis and Stuart, *Multiscale Methods: Averaging and Homogenization*.
  These monographs supply the full proofs and technical hypotheses for the
  ergodicity, backward-error, and homogenization limits summarized here.
]

#key-idea[
  Computational-physics error control separates three distinct limits---sampling variance ($N -> infinity$), discretization error ($h, k -> 0$), and model or multiscale-closure bias ($epsilon -> 0$)---each governed by its own hypotheses; empirical mixing diagnostics and discrete invariant conservation check necessary consistency conditions rather than proving convergence of all three terms.
]

#pagebreak(weak: true)

== Exercises

#exercise("A.1 \u{2014} Importance sampling and variance")[
  For $I=integral_0^1 x^2 dif x$, compare uniform sampling with the proposal $q(x)=3x^2$. Compute the importance weight under $q$, its variance, and the uniform-sampling estimator variance for $N$ independent samples. State the support and finite-variance conditions used.
] <na-extA-ex-importance>

#exercise("A.2 \u{2014} Detailed balance is not convergence")[
  Verify detailed balance for a two-state chain with transition matrix $mat(0.8,0.2; 0.4,0.6)$ and find its invariant distribution. Then give a transition matrix that satisfies detailed balance for a target on two states but cannot move between them; explain which convergence assumption fails.
] <na-extA-ex-mcmc>

#exercise("A.3 \u{2014} Step-size and energy checks")[
  For $q''=-omega^2q$, derive the Verlet recurrence and its characteristic roots. Find the strict stability condition and explain why symplecticity does not imply exact preservation of $H=(p^2+omega^2q^2)/2$ for an arbitrary step.
] <na-extA-ex-symplectic>

#exercise("A.4 \u{2014} Homogenized coefficient")[
  A periodic one-dimensional cell has conductivities $a=2$ on one third of the period and $a=5$ on the remaining two thirds. Compute the effective conductivity for layers in series and compare it with the arithmetic average. State two assumptions needed before using this coefficient in a coarse model.
] <na-extA-ex-multiscale>

#exercise("A.5 \u{2014} Simulation error budget")[
  In the softened $N$-body model, classify softening bias, finite-step trajectory error, Monte Carlo uncertainty in an ensemble average, and measurement-model error. For the periodic wave scheme, list two meaningful discrete checks and one continuum error that those checks cannot rule out.
] <na-extA-ex-simulation>

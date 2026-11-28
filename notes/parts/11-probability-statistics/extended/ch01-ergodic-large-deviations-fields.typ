#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, recall, proof, proof-sketch, reference-note, pdf-math-break
#import "/notes/common/references.typ": note-ref, part-ref

= Ergodic Theory, Large Deviations, and Stochastic Fields <ps-noteA>

Replacing independence with a measure-preserving map turns i.i.d. laws of large numbers into ergodic projections onto invariant functions. Quantifying exponentially rare deviations from typical averages introduces large-deviation rate functions, which in Gibbs ensembles determine thermodynamic pressure and macroscopic cost. On uncountable index sets, positive-semidefinite covariance kernels determine finite-dimensional Gaussian laws via Kolmogorov extension without settling path regularity. A Hilbert-space-valued Wiener driver has trace-class covariance, but a stochastic convolution can be square-integrable even for cylindrical noise if the integrand after semigroup smoothing satisfies the Hilbert--Schmidt criterion.

*Proof-status convention.* A `#proof` block is complete under its stated hypotheses; results marked *cited* are stated with assumptions but not proved, and partial derivations (such as Chernoff upper bounds or derivative-point tilting lower bounds below the full Cram#("\u{00E9}")r theorem) state their scope explicitly.

== Invariant measures and long-run averages <ps-xa-sec-ergodic>

#definition("Measure-preserving system and ergodicity")[
  Let $(X, cal(A), mu)$ be a probability space and let $T:X->X$ be measurable. The map $T$ is *measure-preserving* if $mu(T^(-1)(A))=mu(A)$ for every $A in cal(A)$. A measure with this property is an *invariant probability measure* for $T$. The system is *ergodic* if every $A in cal(A)$ satisfying $mu(A Delta T^(-1)(A))=0$ has $mu(A)in{0,1}$. Thus ergodicity rules out nontrivial invariant events modulo null sets; it does not mean that every orbit is dense or that the system is mixing.
] <ps-xa-def-ergodic>

For a Markov transition kernel $P$ on a measurable state space, invariance means $mu(B)=integral P(x,B) mu(d x)$ for every measurable $B$; for a stationary process, the left shift on sequence space preserves its path law. The first invariance acts on a transition operator and the second on a deterministic shift, and neither implies ergodicity without an indecomposability condition.

#example("The doubling map preserves Lebesgue measure")[
  On $[0,1)$ with Lebesgue probability measure, set $T(x)=2x mod 1$. For measurable $A$, its preimage is the disjoint union of the two half-scaled copies of $A$, so $mu(T^(-1)(A))=mu(A)$. This verifies invariance directly. It does not prove ergodicity; that is a separate dynamical property.
] <ps-xa-ex-doubling>

#theorem("Mean ergodic theorem for an invertible system")[
  Suppose $T$ is invertible modulo null sets and measure-preserving. On the Hilbert space $H=L^2(X,cal(A),mu)$ define $U f=f compose T$ and
  $ A_n f=1/n sum_(k=0)^(n-1) U^k f. $
  Then $A_n f$ converges in $L^2$ for every $f in H$ to the orthogonal projection of $f$ onto $op("Fix")(U)={g in H: U g=g}$. If the system is also ergodic, then
  $ A_n f -> integral_X f d mu quad "in" L^2. $
] <ps-xa-thm-mean-ergodic>

#proof[
  Measure preservation and invertibility make $U$ unitary: $lr(chevron.l  U f,U g  chevron.r)=lr(chevron.l  f,g  chevron.r)$ and $U^* = U^(-1)$. Hence
  $ H=op("ker")(I-U) plus.o overline({(I-U)g:g in H}). $
  Indeed, the orthogonal complement of $op("ran")(I-U)$ is $op("ker")(I-U^*)=op("ker")(I-U)$, since $U$ is unitary. For $f_0 in op("ker")(I-U)$, $A_n f_0=f_0$. For a vector of the form $(I-U)g$, telescoping gives
  $ A_(n)(I-U)g=1/n (g-U^n g), quad norm(A_(n)(I-U)g)<=2 norm(g)/n->0. $
  Also $norm(A_n)<=1$, so the same convergence to zero holds on the closure of $op("ran")(I-U)$ by approximation. Apply this orthogonal decomposition to an arbitrary $f$: its fixed component remains unchanged and its orthogonal component averages to zero. This proves convergence to the orthogonal projection. In an ergodic system every invariant $L^2$ function is constant almost everywhere (its level sets are invariant modulo null sets); the constant projection is its integral.
]

#remark("Pointwise ergodic theorem is cited")[
  Birkhoff's pointwise ergodic theorem is stronger in a different direction. For a measure-preserving map, not necessarily invertible, and $f in L^1$, the averages $1/n sum_(k=0)^(n-1) f compose T^k$ converge almost everywhere to a $T$-invariant integrable function. If the system is ergodic, that limit equals $integral f d mu$ almost everywhere. In particular, taking $T$ to be the left shift on sequence space for an i.i.d. $L^1$ sample with coordinate observable $f(x) = x_1$ (whose product law is shift-invariant and ergodic) recovers the i.i.d. strong law of large numbers (@ps-u1-thm-slln), while Birkhoff's theorem extends almost-sure convergence to dependent stationary and arbitrary measure-preserving systems. This is a *cited* theorem, not a consequence of the $L^2$ convergence proof above: almost-everywhere convergence and $L^2$ convergence are distinct conclusions, and Birkhoff permits only $L^1$ integrability.
] <ps-xa-rem-birkhoff>

== Large deviations and Cram#("\u{00E9}")r's theorem <ps-xa-sec-ldp>

#definition("Large-deviation principle")[
  Let $X_n$ take values in a Polish space $E$, and write $nu_n$ for its law. A function $I:E->[0,infinity]$ is a *rate function* if it is lower semicontinuous; it is *good* if each set ${x:I(x)<=a}$ is compact. The laws satisfy a *large-deviation principle* (LDP) with speed $a_n-> infinity$ and rate $I$ if for every closed $F subset.eq E$ and open $G subset.eq E$,
  $ limsup_(n-> infinity) 1/a_n ln nu_(n)(F) <= -inf_(x in F) I(x), quad liminf_(n-> infinity) 1/a_n ln nu_(n)(G) >= -inf_(x in G) I(x). $
  We use $ln 0=-infinity$ and $inf emptyset=infinity$. An LDP records probabilities on the logarithmic scale $a_n$, not an ordinary mode of convergence: positive $I(x)$ measures an exponential decay cost at speed $a_n$, whereas $I(x)=0$ means only that neighborhoods of $x$ incur zero exponential cost at speed $a_n$, not that $x$ is a typical value of $X_n$.
] <ps-xa-def-ldp>

For example, on the discrete space $E={0,1}$ with $PP(X_n=1)=e^(-sqrt(n))$ and $PP(X_n=0)=1-e^(-sqrt(n))$, the laws satisfy an LDP at speed $a_n=n$ with good rate $I(0)=I(1)=0$, yet $X_n -> 0$ in probability and $PP(X_n=1) -> 0$ subexponentially. Conversely, if a *good* rate function $I$ has a unique zero $x_0$, then for every open neighborhood $U$ of $x_0$ the closed complement $F = E without U$ satisfies $inf_(x in F) I(x) > 0$ (otherwise a sequence $x_k in F$ with $I(x_k) -> 0$ eventually lies in the compact sublevel set ${x : I(x) <= 1}$, so a limit point $x^* in F$ would satisfy $I(x^*) <= liminf_(k -> infinity) I(x_k) = 0$ by lower semicontinuity, contradicting $x_0 in.not F$). Choosing any *finite* $0 < b < inf_(x in F) I(x)$ (covering both $inf_F I < infinity$ and $inf_F I = infinity$, e.g. $PP(X_n = 1) = exp(-n^2)$ at speed $n$ where $I(1) = infinity$), the closed-set LDP upper bound gives $nu_(n)(F) <= exp(-b a_n)$ for all large $n$, forcing $X_n -> x_0$ in probability. When $I$ has multiple zeros---as in the ferromagnetic Curie--Weiss model (@ps-xa-ex-curie-weiss)---the LDP suppresses every open neighborhood whose closure is disjoint from the zero set (in particular, every non-zero point has a sufficiently small neighborhood whose probability decays exponentially at speed $a_n$) without resolving how probability splits subexponentially among the zeros.

#theorem("LDP contraction principle")[
  Let $X_n$ satisfy an LDP on a Polish space $E$ with good rate function $I$, and let $f:E->F$ be continuous for a Polish space $F$. Then $f(X_n)$ satisfies an LDP with good rate function
  $ J(y)=inf_(x in E, f(x)=y) I(x), quad inf emptyset=infinity. $
  The upper and lower bounds follow by applying the original LDP to inverse images of closed and open sets.
] <ps-xa-thm-contraction>

For i.i.d. real variables $X_1,X_2,dots$, define the log moment-generating function $Lambda(theta)=ln EE[e^(theta X_1)]$ wherever finite, and its convex dual $I(x)=sup_(theta in RR){theta x-Lambda(theta)}$.

#theorem("Cram\u{00E9}r's theorem (cited full LDP)")[
  Suppose $X_i$ are i.i.d. real-valued and $EE[e^(theta X_1)]<infinity$ for every $theta$ in some open interval containing $0$. The empirical mean is:
$
  overline(X)_n=1/n sum_(i=1)^n X_i
$
It satisfies an LDP on $RR$ with speed $n$ and good rate function
  $ I(x)=sup_(theta in RR){theta x-Lambda(theta)}. $
  The moment-generating-function hypothesis is essential to this version: without exponential moments near zero, the same rate formula and exponential scale need not describe the tails. This full theorem, including its global lower bound and goodness assertion, is *cited*; the next two results prove useful bounds and a local lower estimate under stronger pointwise conditions.
] <ps-xa-thm-cramer>

#proposition("Chernoff tail and local upper bounds")[
  Under the moment-generating-function hypothesis above, for any $a in RR$ and $theta >=0$ with $Lambda(theta)<infinity$,
  $ PP(overline(X)_n>=a)<=exp(-n(theta a-Lambda(theta))). $
  For $theta <=0$, the same bound holds for $PP(overline(X)_n<=a)$. More generally, for any $x in RR$, $delta>0$, and finite $Lambda(theta)$,
  $ PP(abs(overline(X)_n-x)<delta)<=exp(-n(theta x-abs(theta)delta-Lambda(theta))). $
] <ps-xa-prop-chernoff>

#proof[
  Put:
$
  S_n=sum_(i=1)^n X_i
$
If $theta >=0$, then on ${S_n>=n a}$ we have $e^(theta S_n)>=e^(theta n a)$, and Markov's inequality gives
  $ PP(S_n>=n a)<=e^(-theta n a)EE[e^(theta S_n)]=exp(-n(theta a-Lambda(theta))), $
  using independence for the last equality. When $theta <=0$, the same argument on ${S_n<=n a}$ reverses the comparison of $S_n$ and $n a$ after multiplication by $theta$. On ${abs(overline(X)_n-x)<delta}$, the inequality $theta overline(X)_n>= theta x-abs(theta)delta$ holds for either sign of $theta$. Applying Markov's inequality to $e^(n theta overline(X)_n)$ gives the stated local bound. Optimizing in $theta$ yields the local exponential upper rate; finite covers plus exponential tightness give the LDP upper bound in Cram#("\u{00E9}")r's theorem, but are not a proof of its full lower bound.
]

#proposition("Exponential tilting lower bound at a derivative point")[
  Suppose $theta$ lies in the interior of the domain of $Lambda$, $Lambda$ is differentiable at $theta$, and $x=Lambda'(theta)$. Then, for every $epsilon>0$,
  $ liminf_(n-> infinity) 1/n ln PP(abs(overline(X)_n-x)<epsilon) >= -(theta x-Lambda(theta))-abs(theta)epsilon. $
  In particular, after letting $epsilon arrow.b 0$, the local lower exponent is at least $-I(x)$, since convexity gives $I(x)=theta x-Lambda(theta)$.
] <ps-xa-prop-tilting>

#proof[
  Define the exponentially tilted one-observation law by $d PP_theta / d PP=e^(theta X_1-Lambda(theta))$. Since $theta$ is interior to the finite-mgf domain, this law has finite variance, mean $Lambda'(theta)=x$, and its i.i.d. sample mean converges in probability to $x$ by the weak law. For the event $B_n={abs(overline(X)_n-x)<epsilon}$, the product change of measure gives
  $ PP(B_n)=EE_(theta)[1_(B_n)e^(-theta S_n+n Lambda(theta))]>=e^(-n(theta x+abs(theta)epsilon-Lambda(theta)))PP_(theta)(B_n). $
  The last factor tends to $1$, so its logarithm divided by $n$ tends to zero. Taking the lower limit proves the claim. The argument is a complete local estimate at derivative points; it does not establish the full Cram#("\u{00E9}")r lower bound at every boundary or non-exposed point.
]

#example("A Bernoulli empirical-mean rate and a rare-event exponent")[
  Let $X_i$ be i.i.d. Bernoulli$(p)$ with $0<p<1$. Then $Lambda(theta)=ln(1-p+p e^theta)$. Solving $Lambda'(theta)=q$ for $0<q<1$ and substituting into the Legendre transform yields
  $ I(q)=q ln(q/p)+(1-q)ln((1-q)/(1-p)), quad 0<=q<=1, $
  with $0 ln 0:=0$ at the endpoints and $I(q)=infinity$ outside $[0,1]$. Thus the cost of an empirical success fraction $q$ is the binary relative entropy $D(q parallel p)$, not a Gaussian quadratic except near $q=p$.

  For $p=1/2$ and $q=3/4$, the Cram#("\u{00E9}")r LDP applied to the upper-tail event gives
  $ lim_(n-> infinity) 1/n ln PP(overline(X)_n>=3/4)=-I(3/4)=-(3/4 ln 3-ln 2). $
  Numerically $I(3/4)approx 0.1308$. To see why the closed-tail upper bound is sharp, the open tail $(3/4,1)$ has the same infimum of $I$ by continuity from the right; the LDP lower and upper bounds therefore match. The full equality uses Cram#("\u{00E9}")r's cited theorem, while the Chernoff and tilting propositions show its two exponential mechanisms at this interior point.
] <ps-xa-ex-bernoulli-ldp>

== Stochastic fields and Gaussian processes <ps-xa-sec-fields>

#definition("Random field and Gaussian field")[
  A real random field indexed by a set $T$ is a family $(X_t)_(t in T)$ of real random variables on one probability space. It is a *Gaussian field* if every finite vector $(X_(t_1),dots,X_(t_n))$ has a multivariate Gaussian law; covariance matrices may be singular. Its mean function is $m(t)=EE[X_t]$ and covariance kernel is $K(s,t)=EE[(X_s-m(s))(X_t-m(t))]$. A kernel $K:T times T-> RR$ is positive semidefinite if it is symmetric and
  $ sum_(i,j=1)^n c_i c_j K(t_i,t_j)>=0 $
  for every finite set $t_1,dots,t_n$ and real coefficients $c_i$.
] <ps-xa-def-gaussian-field>

#theorem("Finite-dimensional Gaussian realization from a covariance kernel")[
  If $m:T-> RR$ and $K$ is a positive-semidefinite kernel, then for every finite list $t_1,dots,t_n$ there exists a Gaussian vector with mean $(m(t_i))_(i=1)^n$ and covariance matrix $(K(t_i,t_j))_(i,j=1)^n$. These finite-dimensional laws are consistent under coordinate deletion and permutation. By the Kolmogorov extension theorem (cited), they therefore define a Gaussian field on the product space $RR^T$ with its cylinder sigma-algebra.
] <ps-xa-thm-gaussian-construction>

#proof[
  The matrix $K_n=(K(t_i,t_j))$ is symmetric positive semidefinite, so it has a symmetric square root $A_n=K_n^(1/2)$. If $Z$ is a standard Gaussian vector in $RR^n$, then $Y=m_n+A_n Z$ is Gaussian, $EE[Y]=m_n$, and
  $ op("Cov")(Y)=A_n I A_n^T=K_n. $
  This also covers singular $K_n$; no inverse is needed. A marginal of a multivariate Gaussian is Gaussian with the corresponding mean subvector and covariance submatrix, so these laws agree on overlaps and are consistent. The finite-dimensional construction and consistency are proved here. The existence of one probability measure realizing the entire consistent family is the cited Kolmogorov extension theorem, not a consequence of finite-dimensional linear algebra alone.
]

#remark("Kolmogorov extension theorem used here (cited)")[
  Let $T$ be any index set and $E$ a standard Borel space (here $E=RR$). Suppose a probability measure $mu_(t_1,dots,t_n)$ on $E^n$ is specified for every finite ordered list of indices, consistently under coordinate deletion, permutation, and identification of repeated indices. Then there is a unique probability measure on $E^T$, equipped with the sigma-algebra generated by cylinder sets, whose finite-coordinate marginals are those measures. This theorem provides a law on the product space only; it does not assert continuity or other sample-path regularity. The Gaussian vectors and their consistency required by this theorem are the finite-dimensional facts proved above.
] <ps-xa-rem-kolmogorov>

#example("A stationary sinusoidal Gaussian field")[

  Let $Z_1,Z_2$ be independent standard normal variables and put $X_t=Z_1 cos(t)+Z_2 sin(t)$ for $t in RR$. Then $EE[X_t]=0$ and
  $ K(s,t)=EE[X_s X_t]=cos(s)cos(t)+sin(s)sin(t)=cos(s-t). $
  The covariance depends only on the lag $s-t$, and the Gaussian finite-dimensional laws are invariant under a common shift of all indices; this is strict stationarity. In general, covariance stationarity (constant mean and lag-dependent covariance) implies strict stationarity for a Gaussian field, but not for arbitrary non-Gaussian fields.
] <ps-xa-ex-gaussian-field>

Continuity of $K$ controls second-order increments rather than almost-sure path regularity; pathwise continuity, differentiability, or boundedness require additional hypotheses beyond continuity of the covariance kernel.

#theorem("Kolmogorov continuity criterion")[
  Let $(X_t)_(t in K)$ be a random field on a compact set $K subset.eq RR^d$. If for some $p,beta>0$ and $C<infinity$,
  $ forall s,t in K, E[norm(X_t-X_s)^p]<=C norm(t-s)^(d+beta). $
  Then the field has a modification whose paths are locally Holder continuous of every order $gamma$ with $0<gamma<beta/p$.
] <ps-xa-thm-kolmogorov-continuity>

#proof-sketch[
  Cover $K$ by $O(2^(m*d))$ neighboring pairs at mesh $2^(-m)$. Markov's inequality and a union bound make the probability of an increment exceeding $2^(-m*gamma)$ at most $C' 2^(-m*(beta-p*gamma))$, which is summable when $gamma<beta/p$. Borel-Cantelli and chaining across nested meshes yield the Holder modification. The criterion uses the increment-moment bound, not covariance continuity alone.
]

== A first stochastic heat equation <ps-xa-sec-spde>

A stochastic partial differential equation (SPDE) evolves a random function or distribution rather than a finite-dimensional vector. In the Hilbert-space mild formulation, the deterministic heat semigroup propagates the initial state and a stochastic convolution accumulates the forcing. Trace-class spatial noise is required so that the Wiener process takes values in the Hilbert space, and the resulting solution lives in the function space without automatically defining pointwise evaluations.

#definition("Cylindrical and trace-class Wiener processes")[
  Let $U$ be a separable real Hilbert space with orthonormal basis $(e_j)_(j>=1)$, and let $(beta_j)$ be independent standard real Brownian motions relative to a filtration satisfying the usual conditions. The *cylindrical Wiener process* on $U$ is the family of scalar random variables given by:
$
  W_(t)(u)=sum_j lr(chevron.l  u,e_j  chevron.r) beta_(j)(t)
$
It is defined by convergence in $L^2(Omega)$ for each $u in U$. It has covariance $EE[W_(t)(u)W_(s)(v)]=(t and s)lr(chevron.l  u,v  chevron.r)$ and increments after time $s$ independent of $FF_s$, but in infinite dimension it is generally not a $U$-valued random variable. For a given $Q$, choose an orthonormal eigenbasis $(e_j)$ and use independent Brownian coordinates in that basis. If $Q:U->U$ is nonnegative and self-adjoint, with eigenpairs $(q_j,e_j)$ satisfying the trace-class condition:
$
  sum_j q_j=op("Tr")(Q)<infinity
$
then
  $ W_t^Q=sum_j sqrt(q_j)beta_(j)(t)e_j $
  converges in $L^2(Omega;U)$ and is a $U$-valued $Q$-Wiener process: its increments are independent and $EE[lr(chevron.l  W_t^Q-W_s^Q,u  chevron.r) lr(chevron.l  W_t^Q-W_s^Q,v  chevron.r)]=(t-s)lr(chevron.l  Q u,v  chevron.r)$. In finite dimension every covariance operator is trace-class; in infinite dimension, $Q=I$ is not trace-class and gives only cylindrical, not $U$-valued, noise.
] <ps-xa-def-cylindrical-wiener>

#definition("Hilbert-space It\u{00F4} integral convention")[
  Let $U,H$ be separable real Hilbert spaces on a filtered probability space satisfying the usual conditions, let $W$ be a cylindrical Wiener process on $U$ relative to that filtration, and let $Phi$ be a predictable process with values in the Hilbert--Schmidt operators $L_2(U,H)$ such that $EE integral_0^T norm(Phi_s)_("HS")^2 d s<infinity$. The Hilbert-space It#("\u{00F4}") integral is the $L^2(Omega;H)$ completion of integrals of simple predictable operator-valued processes, and satisfies
  $ EE[norm(integral_0^T Phi_s d W_s)_H^2]=EE integral_0^T norm(Phi_s)_("HS")^2 d s. $
  For a $Q$-Wiener process and a predictable bounded-operator-valued $B_s:U->H$, the convention is $integral B_s d W_s^Q:=integral B_s Q^(1/2)d W_s$, whenever $EE integral_0^T norm(B_s Q^(1/2))_("HS")^2 d s<infinity$. The isometry then has integrand norm $norm(B_s Q^(1/2))_("HS")^2$; if $B_s$ is bounded, this is at most $norm(B_s)_("op")^2 op("Tr")(Q)$.
] <ps-xa-def-hilbert-ito>

#recall("Finite-dimensional It\u{00F4} isometry and Hilbert\u{2013}Schmidt bridge")[
  When $U$ and $H$ are finite-dimensional, choosing orthonormal bases identifies $Phi_s in L_2(U, H)$ with a matrix whose Hilbert--Schmidt norm $norm(Phi_s)_("HS")$ equals the Frobenius norm, and a standard $U$-valued Brownian motion (equivalently, $W^Q$ with $Q = I_U$, which is automatically trace-class) with a finite-dimensional Brownian motion; thus the componentwise It#("\u{00F4}") integral and isometry follow directly from @ps-u2-thm-ito-integral. Passing to infinite-dimensional $U$ and $H$ replaces the Frobenius norm by the Hilbert--Schmidt norm on $L_2(U, H)$ and requires a nonnegative, self-adjoint, trace-class covariance $Q$ ($op("Tr")(Q) < infinity$) so that $W^Q$ is $U$-valued (or $H$-valued when $U = H$) and $EE integral_0^T norm(B_s Q^(1/2))_("HS")^2 d s < infinity$.
]

#definition("Mild stochastic heat equation")[
  Let $H=L^2(TT^d)$, where $TT^d$ is the $d$-dimensional torus, and let $S(t)=e^(t Delta)$ be the deterministic heat semigroup developed in #note-ref(<de-extB-semigroups>, [Part VIII Extended, strongly continuous semigroup framework]) and #note-ref(<de-extB-heat>, [Part VIII Extended, heat semigroup]). Let $Q:H->H$ be nonnegative, self-adjoint, and trace-class, and let $W^Q$ be an $H$-valued $Q$-Wiener process: its increments are centered Gaussian with covariance $(t-s)Q$ over an interval $[s,t]$ and are independent of the past. For deterministic $u_0 in H$, the equation
  $ d U_t=Delta U_t d t+d W_t^Q, quad U_0=u_0 $
  is understood in *mild* form,
  $ U_t=S(t)u_0+integral_0^t S(t-r)d W_r^Q. $
  The differential display is shorthand, not a pathwise derivative identity.
] <ps-xa-def-mild-spde>

#theorem("Linear stochastic heat equation: cited mild-solution theorem")[
  Under the preceding assumptions, for every finite $T>0$ there is a unique adapted mild solution $U_t$ with finite second moment in $H$ for $0<=t<=T$. The stochastic convolution is well-defined because $S(t)$ is a contraction and
  $ integral_0^t norm(S(t-r) Q^(1/2))_("HS")^2 d r<=t op("Tr")(Q)<infinity. $
  If $u_0$ is deterministic, $U_t$ is Gaussian with mean $S(t)u_0$ and covariance operator
  $ C_t=integral_0^t S(r)Q S(r)^* d r. $
  This is the standard Hilbert-space mild-solution result for a linear stochastic evolution equation, cited to Da Prato and Zabczyk; the theorem is not reproved here. Its assumptions are stated explicitly: the heat semigroup is strongly continuous and contractive, and the spatial noise covariance is trace-class.
] <ps-xa-thm-spde>

#reference-note[
  The finite-dimensional Hilbert-space isometry follows componentwise from @ps-u2-thm-ito-integral in Core Chapter 2. The cylindrical and Hilbert--Schmidt stochastic-integral constructions in infinite dimension, and the mild-solution theorem, are cited to Da Prato and Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed.; their exact integrability condition here is $EE integral_0^T norm(B_s Q^(1/2))_("HS")^2 d s<infinity$. Trace-class $Q$ ensures that bounded semigroup operators satisfy this condition, since:
$
  norm(S(t) Q^(1/2))_("HS")^2<=norm(S(t))_("op")^2 op("Tr")(Q)
$
In particular, $Q=I$ on infinite-dimensional $L^2(TT^d)$ is not trace-class, so it does not define an $H$-valued Wiener process of the type assumed above. Instead, space-time white noise ($Q = I$) must be treated as cylindrical or distribution-valued noise: on the one-dimensional torus $TT^1$ the mild convolution $integral_0^t S(t-r) d W_r$ still converges in $L^2(Omega; L^2(TT^1))$ under cylindrical noise (@ps-xa-def-hilbert-ito), whereas in dimension $d >= 2$ even $integral_0^t norm(S(t-r))_("HS")^2 d r$ diverges and distribution-valued solutions or spatial smoothing are needed; neither regime is covered by @ps-xa-thm-spde. Nor does $U_t in L^2(TT^d)$ by itself give pointwise values $U_(t)(x)$; spatial regularity must be established separately.
]

== Statistical mechanics: Gibbs weights and pressure <ps-xa-sec-statmech>

For a finite configuration space $Omega_N$, Hamiltonian $H_N:Omega_N-> RR$, inverse temperature $beta >=0$, and field parameter $h$, a Gibbs measure assigns weights proportional to $exp(-beta H_N+h A_N)$, where $A_N$ is the observable coupled to the field. The normalizing partition function sums these weights over configurations, and its normalized logarithm defines the pressure (the negative dimensionless free-energy density; divide by $-beta$ for the free-energy density when $beta > 0$ and the exponent is written as minus $beta$ times the full energy). In the large-volume limit, exponential competition between configuration multiplicity and Gibbs weight makes the partition function pick out the supremum of entropy plus energy reward, while the deficit from that supremum becomes the large-deviation rate function of the macroscopic observable.

#example("Curie\u{2013}Weiss magnetization: a Gibbs LDP and pressure")[
  Let $sigma_i in{-1,+1}$ and define the magnetization:
$
  m_N=N^(-1)sum_(i=1)^N sigma_i
$
The Curie--Weiss Gibbs law
  $
    mu_(N,beta,h)(sigma)=Z_N^(-1) exp(N(beta m_N^2/2+h m_N)), quad #pdf-math-break
    Z_N=sum_(sigma in{-1,+1}^N) exp(N(beta m_N^2/2+h m_N)).
  $
  Group configurations by the number $k$ of plus spins. With $m_k=2k/N-1$,
  $ Z_N=sum_(k=0)^N binom(N,k) exp(N(beta m_k^2/2+h m_k)). $
  Write $q=(1+m)/2$ and $H(q)=-q ln q-(1-q)ln(1-q)$, with $0 ln 0:=0$. The elementary entropy bounds
  $ (N+1)^(-1)exp(N H(k/N))<=binom(N,k)<=exp(N H(k/N)) $
  follow by considering the $k$th probability in a Binomial$(N,k/N)$ law: it is a mode, hence at least $1/(N+1)$, and at most $1$. The sum has only $N+1$ terms and the mesh $m_k$ becomes dense in $[-1,1]$. Consequently,
  $ lim_(N-> infinity)1/N ln Z_N=p(beta,h)=sup_(m in[-1,1]){H((1+m)/2)+beta m^2/2+h m}. $
  The same bounds, applied to sums over magnetization sets, prove that $m_N$ under $mu_(N,beta,h)$ satisfies an LDP on $[-1,1]$ with speed $N$ and rate
  $ J_(beta,h)(m)=p(beta,h)-H((1+m)/2)-beta m^2/2-h m quad (|m|<=1), $
  and $J_(beta,h)(m)=infinity$ outside $[-1,1]$. For a closed set, its numerator is at most $(N+1)$ times the largest type weight; for an open set, choose a lattice magnetization approaching a point in that set and use the lower entropy bound. Dividing by $Z_N$ yields both the LDP upper and lower bounds.

  At an interior maximizer of the pressure variational formula, differentiation gives $-1/2 ln((1+m)/(1-m))+beta m+h=0$, or $m=op("tanh")(beta m+h)$. Thus the mean-field self-consistency equation is the stationarity condition of the same function that governs pressure and magnetization costs. For $beta=h=0$, $p=ln 2$ and the rate reduces to $ln 2-H((1+m)/2)$, the fair-spin empirical-mean cost. Stationarity alone does not distinguish global maximizers from local extrema when multiple solutions exist; classifying phase-transition regimes requires comparing values of the objective.
] <ps-xa-ex-curie-weiss>

In finite volume, the partition function is a finite sum of exponentials, so finite-volume pressure is smooth and convex in $h$, with derivatives $partial_(h)(N^(-1)ln Z_N)=EE_(mu_(N,beta,h))[m_N]$ and $partial_h^2(N^(-1)ln Z_N)=N op("Var")_(mu_(N,beta,h))(m_N)>=0$. Convexity passes to the limiting pressure, whereas smoothness can fail in the thermodynamic limit when distinct maximizing magnetizations coexist---a behavior impossible at any finite volume.

== Exercises <ps-xa-sec-exercises>

#exercise("A two-cycle and its invariant projection")[
  Let $X={0,1}$ with uniform measure and let $T$ interchange the two points. For $f(0)=a$ and $f(1)=b$, compute $A_n f$ separately for even and odd $n$, identify $op("Fix")(U)$, and verify the mean-ergodic limit in $L^2$.
] <ps-xa-ex-1>

#exercise("Tilt a Bernoulli law")[
  Let $X_i$ be i.i.d. Bernoulli$(1/3)$. Compute $Lambda(theta)$, find the tilt parameter satisfying $Lambda'(theta)=1/2$, and evaluate $I(1/2)$. Use the Chernoff bound to give an exponential upper bound on $PP(overline(X)_n>=1/2)$.
] <ps-xa-ex-2>

#exercise("Check a covariance kernel")[
  For $K(s,t)=cos(s-t)$ on $RR$, prove positive semidefiniteness directly from a two-dimensional feature map. Construct a Gaussian field with this covariance and show that its finite-dimensional laws are stationary.
] <ps-xa-ex-3>

#exercise("A diagonal stochastic heat equation")[
  Suppose $-Delta e_j=lambda_j e_j$ is an orthonormal eigenbasis on $TT^d$ and $Q e_j=q_j e_j$, where $q_j>=0$ and the trace is finite:
$
  sum_j q_j<infinity
$
Starting from the covariance formula for the mild solution with $u_0=0$, compute $EE[norm(U_t)_H^2]$ as a series. What condition on the $q_j$ guarantees finiteness for every finite $t$?
] <ps-xa-ex-4>

#exercise("Curie\u{2013}Weiss types and rate")[
  For the Curie--Weiss model above with $beta=0$ and arbitrary $h$, derive the pressure $p(0,h)$ and the unique minimizing magnetization of $J_(0,h)$. Verify that it equals $op("tanh")(h)$ and interpret the rate-function minimum.
] <ps-xa-ex-5>

== Source pointers <ps-xa-sec-reading>

- *Ergodic theory:* Peter Walters, *An Introduction to Ergodic Theory*, Graduate Texts in Mathematics 79, Springer, 1982 (invariant systems and Birkhoff); Ulrich Krengel, *Ergodic Theorems*, de Gruyter Studies in Mathematics 6, Walter de Gruyter, 1985 (mean and pointwise ergodic theorems).
- *Large deviations:* Amir Dembo and Ofer Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Applications of Mathematics 38, Springer, 1998, Chapter 2 (Cram#("\u{00E9}")r theorem). The Chernoff/tilting proofs here are derived directly.
- *Gaussian processes and fields:* Carl Edward Rasmussen and Christopher K. I. Williams, *Gaussian Processes for Machine Learning*, MIT Press, 2006, Chapter 2; Robert J. Adler and Jonathan E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics, Springer, 2007 (advanced field and sample-path theory).
- *SPDEs:* Giuseppe Da Prato and Jerzy Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge Studies in Advanced Mathematics 152, Cambridge University Press, 2014, for Hilbert-space stochastic integrals and mild stochastic evolution equations. The heat-equation theorem above is a cited application; no page or theorem number is asserted.
- *Statistical mechanics:* Richard S. Ellis, *Entropy, Large Deviations, and Statistical Mechanics*, Grundlehren der mathematischen Wissenschaften 271, Springer, 1985, for mean-field models and thermodynamic limits. The Curie--Weiss calculation here is derived by type counting.

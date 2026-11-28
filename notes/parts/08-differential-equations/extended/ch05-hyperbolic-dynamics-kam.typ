#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Hyperbolic Dynamics, Chaos, and KAM Theory <de-extE-title>

Core Chapters 1 and 2 analyze local equilibria, linearization, planar limit cycles, and integrable Hamiltonian flows (@de-ode, @de-dynamics). This note contrasts two global mechanisms: *hyperbolic chaos*, where stable and unstable directions coexist and an invariant set can carry shift dynamics, and *KAM persistence*, where many quasi-periodic invariant tori survive small perturbations under non-degeneracy and Diophantine non-resonance conditions. These mechanisms link @de-dynamics to ergodic theory (#note-ref(<ps-noteA>, [Part XI Extended Note 1])) and perturbation theory (#part-ref(<am15-u5-chapter>, [Part XV Chapter 5])).

== Topological Conjugacy and Symbolic Dynamics <p8-hd-sec-symbolic>

Discrete-time maps $f : X -> X$ arise both intrinsically and as Poincar#("\u{00E9}") first-return maps to transverse sections of continuous flows (@de-dynamics). Long-term orbit structure is classified up to topological conjugacy.

#definition("Topological conjugacy, transitivity, and Devaney chaos")[
  Let $(X, d)$ and $(Y, d')$ be metric spaces and $f : X -> X$, $g : Y -> Y$ continuous maps.
  + $f$ and $g$ are *topologically conjugate* if there is a homeomorphism $h : X -> Y$ with $h compose f = g compose h$ (so $h(f^n (x)) = g^n (h(x))$ for all $n in NN$).
  + $f$ is *topologically transitive* if for every pair of nonempty open sets $U, V subset.eq X$, there exists $n >= 1$ such that $f^n (U) inter V != emptyset$.
  + $f$ has *sensitive dependence on initial conditions* if there exists $delta > 0$ such that for every $x in X$ and every $epsilon > 0$, there exist $y in B(x, epsilon)$ and $n >= 0$ with $d(f^n (x), f^n (y)) >= delta$.
  + $f$ is *Devaney chaotic* on an infinite metric space $X$ if it is topologically transitive and its periodic points $op("Per")(f) := {x in X : exists n >= 1, f^n (x) = x}$ are dense in $X$ (Banks--Brooks--Cairns--Davis--Stacey proved that these two conditions automatically imply sensitive dependence).
] <p8-hd-def-chaos>

#definition("Full two-sided shift space")[
  Let $Sigma_2 := {0, 1}^ZZ$ equipped with the product metric
  $
    d_Sigma (omega, eta) := sum_(k in ZZ) 2^(-|k|) |omega_k - eta_k|.
  $
  By Tychonoff's theorem, $(Sigma_2, d_Sigma)$ is a compact Cantor space. The *left shift* $sigma : Sigma_2 -> Sigma_2$ is defined by $(sigma(omega))_k := omega_(k + 1)$.
] <p8-hd-def-shift>

#theorem("Dynamical richness of the Bernoulli shift")[
  The shift map $sigma : Sigma_2 -> Sigma_2$ is a homeomorphism satisfying:
  + *(Periodic points and fixed-point growth)* For every $n >= 1$, $sigma^n$ has exactly $2^n$ fixed points, and $op("Per")(sigma)$ is dense in $Sigma_2$.
  + *(Topological mixing and transitivity)* For any nonempty open sets $U, V subset.eq Sigma_2$, there exists $N >= 0$ such that $sigma^n (U) inter V != emptyset$ for all $n >= N$.
  + *(Two-sided expansivity and forward sensitivity)* For every $omega != eta$, there is $j in ZZ$ with $d_Sigma (sigma^j (omega), sigma^j (eta)) >= 1$. Moreover, for every $omega in Sigma_2$ and $epsilon > 0$ there exist $eta in B(omega, epsilon)$ and $n >= 0$ with $d_Sigma (sigma^n (omega), sigma^n (eta)) >= 1$.
  + *(Dense orbit)* There exists $omega^* in Sigma_2$ whose forward orbit ${sigma^n (omega^*) : n >= 0}$ is dense in $Sigma_2$.
] <p8-hd-thm-shift-chaos>

#proof[
  Continuity of $sigma$ and $sigma^(-1)$ follows from $d_Sigma (sigma(omega), sigma(eta)) <= 2 d_Sigma (omega, eta)$ and similarly for $sigma^(-1)$.
  + A sequence $omega in Sigma_2$ satisfies $sigma^n (omega) = omega$ iff $omega_(k + n) = omega_k$ for all $k in ZZ$, determined freely by the block $(omega_0, dots, omega_(n - 1)) in {0, 1}^n$, giving $2^n$ points. Given any $omega in Sigma_2$ and $M >= 1$, repeating the finite block $(omega_(-M), dots, omega_M)$ periodically produces a periodic point $eta$ agreeing with $omega$ on $[-M, M]$, so $d_Sigma (omega, eta) <= 2 sum_(k > M) 2^(-k) = 2^(1 - M) -> 0$.
  + Any nonempty open sets $U, V$ contain cylinder sets fixing coordinates in $[-M, M]$. For every $n > 2 M$, the indices $[-M, M]$ and $[n - M, n + M]$ are disjoint, so choosing a sequence that matches $U$ on $[-M, M]$ and $V$ shifted by $n$ on $[n - M, n + M]$ gives a point in $U inter sigma^(-n)(V)$.
  + For $omega != eta$, a differing coordinate $j in ZZ$ moves to the origin under $sigma^j$, so the distance is at least $1$. Negative iterates are needed: two points differing only at coordinate $-1$ are at distance $2^(-1-n)$ after $n >= 0$ forward iterates. For forward sensitivity, flip a single coordinate $M>0$ with $2^(-M)<epsilon$; after $M$ steps the altered coordinate reaches the origin.
  + Concatenate all finite binary words into the nonnegative indices of $omega^*$, ordering first by length and then lexicographically within each length; fill the negative indices arbitrarily. Every block specifying a cylinder centered on $[-M, M]$ occurs in the concatenation, so a nonnegative shift puts it at the center and the forward orbit is dense.
] <p8-hd-proof-shift-chaos>

== Hyperbolic Sets, Smale's Horseshoe, and Lyapunov Exponents <p8-hd-sec-hyperbolic>

Why does symbolic shift dynamics appear inside smooth systems? Smale's geometric mechanism is *uniform hyperbolicity*: at every point of an invariant compact set $Lambda$, the tangent bundle splits into an exponentially contracting stable subspace and an exponentially expanding unstable subspace.

#definition("Uniformly hyperbolic invariant set")[
  Let $f : M -> M$ be a $C^1$ diffeomorphism of a Riemannian manifold $M$. A compact $f$-invariant set $Lambda subset.eq M$ is *uniformly hyperbolic* if there exist a continuous $dif f$-invariant splitting $T_x M = E^s (x) plus.o E^u (x)$ ($x in Lambda$) and constants $C >= 1$, $0 < lambda < 1$ such that for all $x in Lambda$ and $n >= 0$:
  $
    ||dif f^n (x) v|| <= C lambda^n ||v|| quad (v in E^s (x)), #h(2em) ||dif f^(-n) (x) w|| <= C lambda^n ||w|| quad (w in E^u (x)).
  $
] <p8-hd-def-hyperbolic>

#example("Smale's linear horseshoe and the logistic map")[
  + *Smale horseshoe:* Take the unit square $Q = [0, 1]^2$, compress horizontally by $0 < alpha < 1 slash 2$, stretch vertically by $beta > 2$, and fold the resulting strip back across $Q$ with the bend outside $Q$. The two passages give vertical strips $V_0, V_1$ in $f(Q) inter Q$ and horizontal strips $H_0, H_1$ in $f^(-1)(Q) inter Q$. The invariant Cantor set $Lambda := inter.big_(n in ZZ) f^n (Q)$ is uniformly hyperbolic (with horizontal $E^s$ and vertical $E^u$), and the itinerary map $h(x)_k := i$ iff $f^k (x) in H_i$ is a topological conjugacy from $(Lambda, f)$ to $(Sigma_2, sigma)$.
  + *Logistic map at $mu = 4$:* The homeomorphism $h(theta) = sin^2(pi theta slash 2)$ on $[0, 1]$ conjugates the tent map $T(theta) = 1 - |2 theta - 1|$ to $f_4(x)=4x(1-x)$: $h compose T=f_4 compose h$. Coding by the inverse branches $theta |-> theta/2$ and $theta |-> 1-theta/2$ gives a semiconjugacy from the one-sided shift onto the tent map, hence also onto $f_4$. The logistic Lyapunov exponent is $log 2$ for almost every point with respect to the invariant probability obtained by pushing Lebesgue measure forward by $h$, not at all points. For example, the fixed point $0$ has exponent $log 4$, while the critical point $1/2$ has exponent $-infinity$.

    In fact, away from the preimages of the turning point and endpoints, differentiating the conjugacy gives $|(f_4^n)'(h(theta))|=2^n |h'(T^n(theta))|/|h'(theta)|$. The tent map preserves Lebesgue measure, and the set where $|h'|<e^(-n epsilon)$ has measure $O(e^(-n epsilon))$ for $epsilon>0$, since $h'$ has only simple zeros at the endpoints. Borel--Cantelli gives $log |h'(T^n(theta))|/n -> 0$ for almost every $theta$.
] <p8-hd-ex-horseshoe>

#definition("Lyapunov exponents")[
  For a $C^1$ map $f : M -> M$, a point $x in M$, and a nonzero tangent vector $v in T_x M without {0}$, the *(upper) Lyapunov exponent* is
  $
    chi(x, v) := limsup_(n -> infinity) 1 / n log ||dif f^n (x) v||.
  $
  Here $log 0=-infinity$ when an iterate kills the tangent vector.
  For a $C^1$ flow $phi_t$ generated by a $C^1$ vector field $X$, the variational equation is $dot(v)=D X(phi_t(x))v$. The upper exponent is defined by the analogous $limsup$ with $t$ in place of $n$.
] <p8-hd-def-lyapunov>

#proposition("Lyapunov invariance, uniform bounds, and the Oseledets splitting")[
  Let $f$ be a $C^1$ diffeomorphism with compact invariant set $Lambda$.
  + *(Invariance and uniform bounds)* For every $x in Lambda$ and $v != 0$, $chi(f(x), dif f(x) v) = chi(x, v)$, and if $Lambda$ is uniformly hyperbolic with contraction rate $lambda < 1$, then $chi(x, v) <= log lambda < 0$ for $v in E^s (x) without {0}$ and $chi(x, w) >= -log lambda > 0$ for $w in E^u (x) without {0}$.
  + *(Oseledets multiplicative ergodic theorem, cited)* If $M$ is compact and $mu$ is an $f$-invariant Borel probability measure, then for $mu$-almost every $x$ the limit $lim_(n -> infinity) (dif f^n (x)^top dif f^n (x))^(1 slash (2 n))$ exists; the logarithms of its distinct eigenvalues are the Lyapunov exponents $chi_1 (x) > dots > chi_r (x)$, constant on ergodic components. On a full-measure invariant set there is a measurable $dif f$-invariant splitting into subspaces on which the forward growth rates are the corresponding $chi_i(x)$.
] <p8-hd-prop-lyapunov>

#proof[
  For part (1), $dif f^(n + 1)(x) v = dif f^n (f(x)) (dif f(x) v)$, so $1 slash (n + 1) log ||dif f^(n + 1)(x) v|| = (n slash (n + 1)) (1 slash n) log ||dif f^n (f(x))(dif f(x) v)||$, which has the same $limsup$ as $n -> infinity$. Under uniform hyperbolicity, $||dif f^n (x) v|| <= C lambda^n ||v||$ gives $chi(x, v) <= lim_(n -> infinity) (log(C ||v||) slash n + log lambda) = log lambda < 0$. For $w in E^u (x) without {0}$, applying $||dif f^(-n)(f^n (x)) u|| <= C lambda^n ||u||$ to $u = dif f^n (x) w$ yields $||w|| <= C lambda^n ||dif f^n (x) w||$, whence $||dif f^n (x) w|| >= C^(-1) lambda^(-n) ||w||$ and $chi(x, w) >= -log lambda > 0$. Part (2) cites the multiplicative ergodic theorem, an extension of scalar ergodic theory (#note-ref(<ps-noteA>, [Part XI Extended Note 1])). Compactness and invertibility make the logarithmic derivative and inverse derivative bounds needed for that theorem integrable.
] <p8-hd-proof-lyapunov>

== Integrable Hamiltonian Systems, Small Denominators, and KAM Theory <p8-hd-sec-kam>

Near a compact connected regular invariant torus of an integrable Hamiltonian system with $n$ degrees of freedom, action-angle coordinates give a local foliation by $n$-tori with linear motion (@de-dynamics). That motion is quasi-periodic on a nonresonant torus, but can be periodic or confined to a smaller subtorus at resonant frequencies. Perturbing the Hamiltonian by $epsilon H_1$ raises a central problem: which invariant tori persist?

#definition("Action-angle coordinates and Diophantine frequency vectors")[
  Consider a near-integrable real-analytic Hamiltonian on $B times TT^n subset.eq RR^n times (RR slash 2 pi ZZ)^n$:
  $
    H_epsilon (I, theta) = H_0 (I) + epsilon H_1 (I, theta),
  $
  with unperturbed frequency map $omega(I) := nabla H_0 (I)$. The unperturbed flow is $I(t) = I(0)$, $theta(t) = theta(0) + omega(I(0)) t$.
  A frequency vector $omega in RR^n$ is *(gamma, tau)-Diophantine* (with $gamma > 0$, $tau >= 0$) if
  $
    |lr(chevron.l k, omega chevron.r)| >= gamma / (|k|_1^tau) quad forall k in ZZ^n without {0},
  $
  where $|k|_1 = sum_(j=1)^n |k_j|$. Denote the set of $(gamma, tau)$-Diophantine frequencies in a bounded measurable set $Omega subset.eq RR^n$ by $cal(D)_(gamma, tau) (Omega)$. The measure and KAM results below require the stricter range $tau > n - 1$.
] <p8-hd-def-diophantine>

#lemma("Diophantine frequencies have asymptotically full Lebesgue measure")[
  Let $Omega subset.eq RR^n$ be bounded and measurable, and let $tau > n - 1$. Then there exists a constant $C(Omega, n, tau) > 0$ such that for all $gamma > 0$,
  $
    op("meas")(Omega without cal(D)_(gamma, tau) (Omega)) <= C(Omega, n, tau) dot gamma.
  $
  In particular, almost every $omega in RR^n$ satisfies the Diophantine bound for each $tau>n-1$, with $gamma>0$ allowed to depend on $omega$ and $tau$.
] <p8-hd-lem-diophantine-measure>

#proof[
  Let $R = sup_(omega in Omega) ||omega||_2$. For each nonzero $k in ZZ^n$, the resonant slab $S_k := {omega in Omega : |lr(chevron.l k, omega chevron.r)| < gamma |k|_1^(-tau)}$ has width $2 gamma |k|_1^(-tau) ||k||_2^(-1)$ perpendicular to $k$ and cross-sectional diameter at most $2 R$, so $op("meas")(S_k) <= C_1 (R, n) gamma |k|_1^(-tau - 1)$ (using $||k||_2 >= |k|_1 slash sqrt(n)$). The number of integer vectors $k in ZZ^n$ with $|k|_1 = m$ grows as $O(m^(n - 1))$. Summing over $m >= 1$ yields
  $
    op("meas")(Omega without cal(D)_(gamma, tau) (Omega)) <= sum_(k != 0) op("meas")(S_k) <= C_2 gamma sum_(m = 1)^infinity m^(n - 1) m^(-tau - 1) = C_2 gamma sum_(m = 1)^infinity m^(n - 2 - tau) < infinity
  $
  because $tau > n - 1$ implies $tau + 2 - n > 1$. For a fixed $tau$, take $gamma$ down to zero on an exhaustion of $RR^n$ by bounded cubes. Taking a countable sequence of exponents decreasing to $n-1$ then gives the almost-everywhere claim simultaneously for all $tau>n-1$, since a bound at a smaller exponent implies it at every larger one.
] <p8-hd-proof-diophantine-measure>

#proposition("The homological equation and small denominators")[
  To eliminate the $O(epsilon)$ perturbation $H_1 (I, theta) = sum_(k in ZZ^n) hat(H)_k (I) e^(i lr(chevron.l k, theta chevron.r))$ via a near-identity canonical transformation generated by $S(I', theta) = lr(chevron.l I', theta chevron.r) + epsilon chi(I', theta)$, the generating function $chi$ must solve the *homological equation*
  $
    lr(chevron.l omega(I), nabla_theta chi(I, theta) chevron.r) = overline(H)_1 (I) - H_1 (I, theta),
  $
  whose formal Fourier solution is $hat(chi)_k (I) = -hat(H)_k (I) slash (i lr(chevron.l k, omega(I) chevron.r))$ for $k != 0$.
  Fix an action $I$ for which $omega(I)$ satisfies the $(gamma, tau)$ bound, and assume $H_1(I,dot.op)$ is holomorphic and bounded by $M$ on the strip $norm(op("Im") theta)_infinity<s$. Normalize $hat(chi)_0=0$. Then $chi(I,dot.op)$ is analytic on that strip. On $norm(op("Im") theta)_infinity<=s-delta$ with $0<delta<min(s,1)$ its supremum norm is $O(M gamma^(-1) delta^(-tau-n))$, while each first angular derivative has bound $O(M gamma^(-1) delta^(-tau-n-1))$. These are fixed-action estimates, not bounds for action derivatives or joint analyticity in an action neighborhood.
] <p8-hd-prop-homological>

#proof[
  Shifting the Fourier contour within the strip and letting the shift approach its width gives $|hat(H)_k(I)|<=M e^(-s |k|_1)$. For $norm(op("Im") theta)_infinity<=s-delta$, the Diophantine bound gives
  $
    sum_(k != 0) |hat(chi)_k e^(i lr(chevron.l k, theta chevron.r))| <= M / gamma sum_(k != 0) |k|_1^tau e^(-delta |k|_1).
  $
  There are $O(m^(n-1))$ vectors with $|k|_1=m$, so the sum is $O(delta^(-tau-n))$ by comparison of $sum_(m>=1) m^(tau+n-1)e^(-delta m)$ with an integral. A first angular derivative inserts a factor $|k_j|<=|k|_1$, yielding one additional power of $1/delta$. Uniform absolute convergence on every narrower strip gives holomorphy; for real $theta$ the solution is real by conjugate symmetry of the Fourier coefficients.
] <p8-hd-proof-homological>

#theorem("Kolmogorov\u{2013}Arnold\u{2013}Moser (KAM) persistence of invariant tori")[
  Let $B subset.eq RR^n$ be bounded, nonempty, and open. Suppose $H_epsilon (I, theta) = H_0 (I) + epsilon H_1 (I, theta)$ is real-analytic on $B times TT^n$ and satisfies the *Kolmogorov non-degeneracy condition*
  $
    det (partial^2 H_0 / (partial I^2) (I)) != 0 quad (I in B).
  $
  Then for every $tau > n - 1$ and every $0<delta<1$, there exists $epsilon_0 > 0$ such that for all $|epsilon| < epsilon_0$, $H_epsilon$ admits a family of real-analytic invariant $n$-tori in $B times TT^n$ carrying quasi-periodic flows with $(gamma,tau)$-Diophantine frequencies for some $gamma>0$. Their union occupies at least a fraction $1-delta$ of that phase-space volume.
] <p8-hd-thm-kam>

#reference-note[
  This is a finite-volume consequence of the local analytic KAM theorem: first exhaust all but an arbitrarily small volume of $B$ by compact interior action regions, then apply local estimates on a finite cover with uniform bounds on those regions. No uniform global conclusion on an unbounded action domain is claimed. To overcome the strip loss in @p8-hd-prop-homological, the analytic proof uses a Newton scheme: each step is quadratically small in the previous error, up to powers of inverse strip loss and the Diophantine constant. Quadratic reduction can dominate the growth of these powers as the strips shrink. See Arnold, *Mathematical Methods of Classical Mechanics*, Appendix 8, and P#("\u{00F6}")schel, "A Lecture on the Classical KAM Theorem".
] <p8-hd-ref-kam>

#key-idea[
  *Coexistence of order and chaos.* In a near-integrable system under KAM hypotheses, persistent tori have positive measure. For two degrees of freedom such tori can block transport on a fixed energy surface. Some resonant regions may instead contain transverse homoclinic intersections and horseshoes. With three or more degrees of freedom the tori need not separate the energy surface, and Arnold diffusion can occur under further dynamical hypotheses. Neither a horseshoe nor diffusion follows from the KAM theorem alone.
] <p8-hd-key-coexistence>

== Exercises <p8-hd-sec-exercises>

#exercise("Conjugacy of the tent map and logistic map")[
  Verify explicitly that $h(theta) = sin^2 (pi theta slash 2)$ conjugates the tent map $T(theta) = 2 min(theta, 1 - theta)$ on $[0, 1]$ to the logistic map $f_4 (x) = 4 x (1 - x)$, and deduce that $f_4$ is Devaney chaotic on $[0, 1]$ with periodic points dense in $[0, 1]$.
] <p8-hd-ex-logistic>

#exercise("Subshifts of finite type")[
  Let $A = mat(1, 1; 1, 0)$ be indexed by $0,1$, and let $Sigma_A = {omega in Sigma_2 : A_(omega_k, omega_(k+1)) = 1 forall k}$ (no consecutive $1$s). Show that the number of fixed points of $sigma^n$ in $Sigma_A$ is $op("tr")(A^n)$. Count admissible words using the entries of powers of $A$ to show that the topological entropy is $log((1 + sqrt(5)) slash 2)$, which also equals $lim_(n -> infinity) (1 slash n) log op("tr")(A^n)$ in this example.
] <p8-hd-ex-sft>

#exercise("Liouville numbers fail the Diophantine condition")[
  Show that the Liouville number $alpha = sum_(m = 1)^infinity 10^(-m!)$ fails to satisfy $|q alpha - p| >= gamma |q|^(-tau)$ for every $gamma > 0$ and $tau > 0$. Deduce that the frequency vector $(1, alpha) in RR^2$ is irrational yet non-Diophantine.
] <p8-hd-ex-liouville>

#exercise("Small denominators on the 2-torus")[
  Write $phi=(1+sqrt(5))/2$ and $phi.alt=(1-sqrt(5))/2$. For $(p,q) in ZZ^2 without {(0,0)}$, use $(q phi-p)(q phi.alt-p)=p^2-p q-q^2$ and $|phi.alt|<1$ to prove that $omega=(1,phi)$ is $(gamma,1)$-Diophantine for an explicit $gamma>0$. Use this estimate to verify angular analyticity of the homological solution on the strip in @p8-hd-prop-homological. Why does the bound at the endpoint $tau=1$ also imply the bound for the exponents $tau>1$ used in the KAM theorem?
] <p8-hd-ex-golden>

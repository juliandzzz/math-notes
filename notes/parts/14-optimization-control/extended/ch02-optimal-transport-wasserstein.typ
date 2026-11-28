#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/common/tables.typ": data-table

= Optimal Transport, Kantorovich Duality, and Wasserstein Gradient Flows <p14-note-optimal-transport>

Core Chapters 3 and 5--6 develop convex duality, linear programming, and network flows on finite graphs (@oc-unit-duality-kkt, @oc-unit-linear-programming, @oc-unit-integer-networks). Lifting network transport from finite graphs to general probability measures produces *optimal transport*---one of the great unifying bridges of modern mathematics. Kantorovich's linear relaxation turns Monge's nonlinear transport problem into an infinite-dimensional linear program whose dual defines the *Wasserstein metric* $W_p$ on probability spaces (#part-ref(<ra-u05>, [Part VI Chapter 5]), #part-ref(<ps-u1-unit>, [Part XI Chapter 1])), while Otto's Riemannian calculus on $(cal(P)_2 (RR^d), W_2)$ reveals that the classical heat and Fokker--Planck PDEs (#part-ref(<de-pde-title>, [Part VIII Chapter 4])) are literally *gradient flows of entropy and free energy*.

== Monge vs. Kantorovich Problems and Kantorovich Duality <p14-ot-sec-kantorovich>

#definition("Pushforward, couplings, Monge and Kantorovich problems")[
  Let $(X, d_X)$ and $(Y, d_Y)$ be Polish spaces, let $mu in cal(P)(X)$ and $nu in cal(P)(Y)$ be Borel probability measures, and let $c : X times Y -> [0, infinity)$ be a lower semicontinuous cost function.
  + A Borel map $T : X -> Y$ *pushes $mu$ forward to $nu$*, written $T_sharp mu = nu$, if $nu(B) = mu(T^(-1)(B))$ for every Borel set $B subset.eq Y$. *Monge's problem* seeks $inf_(T_sharp mu = nu) integral_X c(x, T(x)) dif mu(x)$.
  + The set of *couplings* (transport plans) between $mu$ and $nu$ is
    $
      Pi(mu, nu) := {pi in cal(P)(X times Y) : (p_1)_sharp pi = mu "and" (p_2)_sharp pi = nu}.
    $
    *Kantorovich's problem* is the infinite-dimensional linear program
    $
      cal(T)_c (mu, nu) := inf_(pi in Pi(mu, nu)) integral_(X times Y) c(x, y) dif pi(x, y).
    $
  Every Monge map $T$ induces a deterministic coupling $pi_T := (op("id") times T)_sharp mu in Pi(mu, nu)$ with the same cost, whereas Kantorovich plans allow splitting mass (e.g. transporting a Dirac mass $delta_0$ to $(1 slash 2) delta_(-1) + (1 slash 2) delta_1$, where no Monge map exists).
] <p14-ot-def-kantorovich>

#theorem("Existence of optimal couplings and Kantorovich duality")[
  Let $X, Y$ be compact metric spaces and $c$ lower semicontinuous, or let $X, Y$ be Polish spaces and $c$
  continuous. In either case assume $c$ is bounded below, $mu in cal(P)(X)$, and $nu in cal(P)(Y)$.
  + *(Existence)* $Pi(mu, nu)$ is nonempty ($mu times.o nu in Pi(mu, nu)$) and weakly compact, so the infimum
    $cal(T)_c (mu, nu)$ is attained by an optimal coupling $pi^* in Pi(mu, nu)$.
  + *(Kantorovich duality)* Defining the *$c$-transform* $phi^c (y) := inf_(x in X) (c(x, y) - phi(x))$,
    $
      #pdf-math-align inf_(pi in Pi(mu, nu)) integral_(X times Y) c(x, y) dif pi(x, y) #pdf-math-break
      #pdf-math-align = sup_(phi in C_b (X), psi in C_b (Y)  phi(x) + psi(y) <= c(x, y)) (integral_X phi dif mu + integral_Y psi dif nu) #pdf-math-break
      #pdf-math-align = sup_(phi in C_b (X)) (integral_X phi dif mu + integral_Y phi^c dif nu).
    $
] <p14-ot-thm-duality>

#proof[
   *Existence:* The fixed marginals make the set of couplings uniformly tight: compact sets capturing all but
   $epsilon / 2$ under each marginal yield a compact rectangle capturing all but $epsilon$ under every coupling.
   Marginal constraints are preserved under weak limits, so Prokhorov's theorem gives weak compactness.
   Integration against $c$ is weakly lower semicontinuous by the Portmanteau theorem.

   *Weak duality:* For every coupling $pi in Pi(mu, nu)$ and every admissible pair $(phi, psi)$ satisfying $phi(x) + psi(y) <= c(x, y)$,
  $
    integral_X phi dif mu + integral_Y psi dif nu = integral_(X times Y) (phi(x) + psi(y)) dif pi(x, y) <= integral_(X times Y) c(x, y) dif pi(x, y).
  $
   *Strong duality* (the first equality) is the Kantorovich duality theorem for lower-semicontinuous costs
   bounded below on Polish spaces; see C. Villani, _Optimal Transport: Old and New_ (2009), Theorem 5.10.
   For the second equality, any feasible continuous pair satisfies $psi <= phi^c$, so the transform supremum
   is at least the continuous-pair supremum. The transform $phi^c$ is measurable: it is lower semicontinuous
   in the compact case and upper semicontinuous in the continuous-cost case. It is bounded below but need not
   belong to $C_b (Y)$. Integrating $phi(x) + phi^c(y) <= c(x, y)$ against a coupling bounds the transform
   supremum by the primal value, proving equality.
] <p14-ot-proof-duality>

== Wasserstein Metrics, Kantorovich--Rubinstein, and Brenier's Theorem <p14-ot-sec-wasserstein>

#definition([The $p$-Wasserstein distance])[
  On a Polish metric space $(X, d)$ and $p in [1, infinity)$, let $cal(P)_p (X) := {mu in cal(P)(X) : integral_X d(x, x_0)^p dif mu(x) < infinity}$. The *$p$-Wasserstein distance* is
  $
    W_p (mu, nu) := (inf_(pi in Pi(mu, nu)) integral_(X times X) d(x, y)^p dif pi(x, y))^(1 slash p).
  $
] <p14-ot-def-wasserstein>

#theorem([Metric axioms for $W_p$ and Kantorovich--Rubinstein duality for $W_1$])[
  + *($W_p$ is a metric)* For every $p in [1, infinity)$, $W_p$ defines a metric on $cal(P)_p (X)$.
  + *(Kantorovich--Rubinstein theorem)* For $p = 1$ (cost $c(x, y) = d(x, y)$),
    $
      W_1 (mu, nu) = sup_(op("Lip")(phi) <= 1) (integral_X phi dif mu - integral_X phi dif nu).
    $
  + *(1D exact quantile formula)* On $X = RR$ with $d(x, y) = |x - y|$ and cumulative distribution functions $F_mu, F_nu$ with generalized inverses (quantiles) $F_mu^(-1), F_nu^(-1) : (0, 1) -> RR$,
    $
      W_p (mu, nu)^p = integral_0^1 |F_mu^(-1)(t) - F_nu^(-1)(t)|^p dif t, #h(1.5em) "and" #h(1em) W_1 (mu, nu) = integral_RR |F_mu (x) - F_nu (x)| dif x.
    $
] <p14-ot-thm-wasserstein-kr>

#proof[
  + Nonnegativity and symmetry are immediate; $W_p (mu, nu) = 0$ implies an optimal coupling $pi^*$ concentrates on the diagonal ${x = y}$, forcing $mu = nu$. For the triangle inequality $W_p (mu, rho) <= W_p (mu, nu) + W_p (nu, rho)$, take optimal couplings $pi_(1 2) in Pi(mu, nu)$ and $pi_(2 3) in Pi(nu, rho)$ and glue them along the common marginal $nu$ via the *gluing lemma* (disintegration of kernels, #note-ref(<p11-note-cat-prob>, [Part XI Extended Note 2])) to obtain a triple law $gamma in cal(P)(X^3)$ with $(1, 2)$-marginal $pi_(1 2)$ and $(2, 3)$-marginal $pi_(2 3)$. Its $(1, 3)$-marginal $pi_(1 3)$ lies in $Pi(mu, rho)$, and Minkowski's inequality on $L^p (gamma)$ gives
    $
      W_p (mu, rho) #pdf-math-align <= (integral d(x, z)^p dif gamma)^(1 slash p) #pdf-math-break
      #pdf-math-align <= (integral (d(x, y) + d(y, z))^p dif gamma)^(1 slash p) #pdf-math-break
      #pdf-math-align <= W_p (mu, nu) + W_p (nu, rho).
    $
  + For $c(x, y) = d(x, y)$, a function $phi$ is $1$-Lipschitz iff $phi(x) - phi(y) <= d(x, y)$ for all $x, y$, which holds iff $phi^c = -phi$. Indeed, any $c$-concave potential $psi = phi^c (y) = inf_x (d(x, y) - phi(x))$ is automatically $1$-Lipschitz (being an infimum of $1$-Lipschitz functions), so replacing $(phi, phi^c)$ by $(-phi^c, phi^c)$ never decreases the dual objective in @p14-ot-thm-duality and restricts the supremum to $1$-Lipschitz functions.
  + On $RR$, monotone rearrangement couples $x = F_mu^(-1)(U)$ and $y = F_nu^(-1)(U)$ ($U ~ op("Unif")(0, 1)$), whose optimality follows from $c$-cyclical monotonicity of $|x - y|^p$ ($p >= 1$).
] <p14-ot-proof-wasserstein-kr>

#theorem([Brenier's theorem for quadratic cost on $RR^d$])[
  Let $mu, nu in cal(P)_2 (RR^d)$ and assume $mu$ is absolutely continuous with respect to Lebesgue measure.
  For the quadratic cost $c(x, y) = (1 slash 2) |x - y|^2$, there exists a unique optimal coupling
  $pi^* in Pi(mu, nu)$, induced by a map $T^* = nabla phi.alt$ for some proper lower-semicontinuous convex
  $phi.alt : RR^d -> (-infinity, +infinity]$. The map is uniquely determined $mu$-almost everywhere;
  the potential need not be unique up to a single additive constant on the support of $mu$.
] <p14-ot-thm-brenier>

#proof-sketch[
  The support of an optimal plan is cyclically monotone for the cost $c$. Expanding the quadratic cost
  cancels the marginal terms in each cyclic inequality, leaving cyclic monotonicity for the pairing
  $lr(chevron.l x, y chevron.r)$. Rockafellar's cyclic-monotonicity theorem places that support in the graph of
  $partial phi.alt$ for a proper lower-semicontinuous convex function $phi.alt$. Its effective domain has full
  $mu$-measure, hence has nonempty interior. The boundary of this convex domain is Lebesgue-null, and
  $phi.alt$ is differentiable Lebesgue-almost everywhere in the interior. Thus $y = nabla phi.alt(x)$ for
  almost every pair under the plan. Every optimal coupling is therefore induced by a map. If there were
  two distinct optimal couplings, their average would also be optimal, but could not be supported on one
  graph unless their maps agreed $mu$-almost everywhere.
] <p14-ot-proof-brenier>

== Benamou--Brenier Dynamics and Wasserstein Gradient Flows <p14-ot-sec-jko>

The $W_2$ metric is not merely a static distance: it arises as the minimal kinetic action of a fluid transporting one probability measure to another, giving $cal(P)_2 (RR^d)$ a formal infinite-dimensional Riemannian structure (*Otto calculus*).

#theorem("Benamou\u{2013}Brenier fluid-dynamic formula and the JKO scheme")[
  + *(Benamou--Brenier formula)* For $mu_0, mu_1 in cal(P)_2 (RR^d)$,
    $
      #pdf-math-align W_2 (mu_0, mu_1)^2 #pdf-math-break
      #pdf-math-align = inf_(rho_t, v_t) {integral_0^1 integral_(RR^d) |v_t (x)|^2 dif rho_t (x) dif t : partial_t rho_t + op("div")(rho_t v_t) = 0, rho_0 = mu_0, rho_1 = mu_1}.
    $
     The infimum is over narrowly continuous curves of probability measures and Borel velocity fields,
     with the continuity equation in the sense of distributions. For any optimal coupling $pi^*$, the
     pushforward of $pi^*$ by $(x, y) |-> (1 - t) x + t y$ is a $W_2$-geodesic. It reduces to
     $rho_t = ((1 - t) op("id") + t nabla phi.alt)_sharp mu_0$ under the hypotheses of @p14-ot-thm-brenier.
   + *(Jordan--Kinderlehrer--Otto (JKO) minimizing-movement theorem)* One version assumes a $C^2$ potential
     $V$ bounded below with globally Lipschitz gradient. Set $cal(F)(rho) = integral_(RR^d) rho log rho dif x
     + integral_(RR^d) V rho dif x$ when the probability measure has density $rho$, and $cal(F) = +infinity$
     on singular measures or measures with a singular part. Start from a fixed $rho_0^tau = rho_0 in cal(P)_2 (RR^d)$
     with $cal(F)(rho_0) < +infinity$. For step size $tau > 0$, define the implicit Wasserstein proximal iteration
    $
      rho_(k + 1)^tau in arg min_(rho in cal(P)_2 (RR^d)) (cal(F)(rho) + 1 / (2 tau) W_2 (rho, rho_k^tau)^2).
    $
     As $tau -> 0^+$, the piecewise-constant interpolation converges in $W_2$, uniformly on bounded time intervals,
     to the unique probability solution with initial law $rho_0$ of the *Fokker--Planck equation*
    $
      partial_t rho = Delta rho + op("div")(rho nabla V) = op("div")(rho nabla (delta cal(F) / (delta rho))).
    $
    In particular, for $V = 0$, the *heat equation* $partial_t rho = Delta rho$ is the $W_2$-gradient flow of Boltzmann entropy $integral rho log rho dif x$.
     For the minimizing-movement and convergence theorem, see Ambrosio--Gigli--Savar#("\u{00E9}"),
     _Gradient Flows in Metric Spaces and in the Space of Probability Measures_.
] <p14-ot-thm-jko>

#key-idea[
   *Geometry governs PDE dissipation.* In Otto calculus, the $W_2$-gradient of a functional $cal(F)(rho)$ is $-op("div")(rho nabla (delta cal(F) slash delta rho))$. Thus the heat equation dissipates Boltzmann entropy along steepest descent in $W_2$, the porous medium equation $partial_t rho = Delta(rho^m)$ ($m > 1$) is the $W_2$-gradient flow of $(m - 1)^(-1) integral rho^m$, and when $V$ is $lambda$-strongly convex ($lambda > 0$), $cal(F)$ is $lambda$-geodesically convex along $W_2$-geodesics, yielding $D_"KL"(rho_t || rho_infinity) <= e^(-2 lambda t) D_"KL"(rho_0 || rho_infinity)$ for the Gibbs equilibrium and the logarithmic Sobolev inequality.
] <p14-ot-key-otto>

== Exercises <p14-ot-sec-exercises>

#exercise("Wasserstein distance between Dirac masses and Gaussians")[
  Prove that $W_p (delta_x, delta_y) = d(x, y)$ for all $p >= 1$, and compute $W_2 (cal(N)(m_1, sigma_1^2), cal(N)(m_2, sigma_2^2)) = sqrt((m_1 - m_2)^2 + (sigma_1 - sigma_2)^2)$ using @p14-ot-thm-wasserstein-kr or @p14-ot-thm-brenier.
] <p14-ot-ex-gaussians>

#exercise([Total variation as $W_1$ for the discrete metric])[
   Equip a countable set $X$ with the discrete metric $d_0 (x, y) = bold(1)_(x != y)$. Show that $W_1 (mu, nu) = op("TV")(mu, nu) = inf_(pi in Pi(mu, nu)) PP_pi (X != Y)$ (the coupling characterization of total variation).
] <p14-ot-ex-tv-coupling>

#exercise("Discrete optimal transport as a linear program")[
   For finitely supported measures $mu = sum_(i = 1)^m a_i delta_(x_i)$ and $nu = sum_(j = 1)^n b_j delta_(y_j)$,
   write Kantorovich's problem and its dual as finite-dimensional linear programs (@oc-unit-linear-programming).
   When $m = n$ and $a_i = b_j = 1 slash n$, rescale the coupling matrices by $n$ to obtain the Birkhoff
   polytope. Show its extreme points are permutation matrices (the Birkhoff--von Neumann theorem), so the
   extreme couplings are scaled permutation matrices and Monge and Kantorovich optima coincide.
] <p14-ot-ex-birkhoff>

#exercise("Dissipation of KL divergence along the Fokker\u{2013}Planck equation")[
  Let $rho_infinity (x) = Z^(-1) e^(-V(x))$ be the Gibbs equilibrium of $partial_t rho = op("div")(rho nabla(log(rho slash rho_infinity)))$. Differentiate $D_"KL"(rho_t || rho_infinity) = integral rho_t log(rho_t slash rho_infinity) dif x$ formally in time and integrate by parts to obtain the *de Bruijn / Fisher information dissipation identity* $dif slash dif t D_"KL"(rho_t || rho_infinity) = - integral rho_t |nabla log(rho_t slash rho_infinity)|^2 dif x <= 0$.
] <p14-ot-ex-debruijn>

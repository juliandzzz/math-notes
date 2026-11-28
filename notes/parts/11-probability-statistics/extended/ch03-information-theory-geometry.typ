#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/template.typ": pdf-math-break, pdf-math-align
#import "/notes/common/tables.typ": data-table

= Information Theory, $f$-Divergences, and Information Geometry <p11-note-info-geom>

Core Chapter 3 introduces likelihood, Fisher information, sufficiency, and Cram#("\u{00E9}")r--Rao bounds (@ps-u3-unit), while Extended Note 1 encounters relative entropy inside Cram#("\u{00E9}")r's rate function and statistical mechanics (@ps-noteA). *Information theory* and *information geometry* reveal that Shannon entropy, Kullback--Leibler divergence, Fisher information, and exponential families are all manifestations of one convex-geometric structure: every $f$-divergence obeys a contraction law under Markov kernels (@p11-note-cat-prob), Pinsker's inequality turns relative entropy into a tight control on total variation, and exponential families form *dually flat Riemannian manifolds* whose Fisher--Rao metric is the Hessian of the log-partition function (#part-ref(<dg-ch04>, [Part IX Chapter 4]), #note-ref(<p14-note-cat-geom-opt>, [Part XIV Extended Note 1])).

== Shannon Entropy, KL Divergence, and $f$-Divergences <p11-ig-sec-divergences>

#definition([Shannon entropy, mutual information, and $f$-divergence])[
  Let $cal(X)$ be a finite alphabet and let $P, Q in Delta(cal(X))$ be probability mass functions on $cal(X)$ (using natural logarithms, with $0 log 0 = 0$ and $0 log(0 slash 0) = 0$).
  + The *Shannon entropy* of $P$ is $H(P) := - sum_(x in cal(X)) P(x) log P(x) >= 0$.
  + For a joint law $P_(X, Y)$ with marginals $P_X, P_Y$, the *conditional entropy* is $H(Y | X) := H(P_(X, Y)) - H(P_X)$ and the *mutual information* is $I(X ; Y) := H(P_X) + H(P_Y) - H(P_(X, Y)) = D_"KL" (P_(X, Y) || P_X times.o P_Y)$.
  + Let $f : (0, infinity) -> RR$ be a convex function with $f(1) = 0$ (extended by its one-sided limit in the extended reals to $0$ by $f(0) := lim_(t -> 0^+) f(t)$). Whenever $P << Q$ (i.e. $Q(x) = 0 ==> P(x) = 0$), the *$f$-divergence* is
    $
      D_f (P || Q) := sum_(x : Q(x) > 0) Q(x) f(P(x) / Q(x)).
    $
    Key instances include *KL divergence* ($f(t) = t log t$, giving $D_"KL" (P || Q) = sum_x P(x) log(P(x) slash Q(x))$), *total variation* ($f(t) = |t - 1| slash 2$, giving $op("TV")(P, Q) = (1 slash 2) sum_x |P(x) - Q(x)|$), *squared Hellinger distance* ($f(t) = (sqrt(t) - 1)^2$), and *Pearson $chi^2$-divergence* ($f(t) = (t - 1)^2$).
] <p11-ig-def-f-div>

#theorem("Gibbs' inequality, joint convexity, and the Data Processing Inequality")[
  Let $f : (0, infinity) -> RR$ be convex with $f(1) = 0$.
  + *(Nonnegativity / Gibbs' inequality)* For all $P << Q$ in $Delta(cal(X))$, $D_f (P || Q) >= 0$. If $f$ is strictly convex at $1$ (in particular for $D_"KL"$), then $D_f (P || Q) = 0 <==> P = Q$.
  + *(Joint convexity)* The map $(P, Q) |-> D_f (P || Q)$ is jointly convex on pairs with $P << Q$.
  + *(Data Processing Inequality)* For any Markov kernel $K : cal(X) ~> cal(Y)$ (@p11-note-cat-prob) with pushforwards $(K P)(y) = sum_x K(y | x) P(x)$ and $(K Q)(y) = sum_x K(y | x) Q(x)$,
    $
      D_f (K P || K Q) <= D_f (P || Q).
    $
    In particular, for any Markov chain $X -> Y -> Z$, $I(X ; Z) <= I(X ; Y)$.
] <p11-ig-thm-dpi>

#proof[
  + By Jensen's inequality for the probability distribution $Q$,
    $
      D_f (P || Q) #pdf-math-align = sum_(x : Q(x) > 0) Q(x) f(P(x) / Q(x)) #pdf-math-break
      #pdf-math-align >= f(sum_(x : Q(x) > 0) Q(x) P(x) / Q(x)) #pdf-math-break
      #pdf-math-align = f(sum_x P(x)) = f(1) = 0.
    $
    Strict convexity at $1$ forces $P(x) slash Q(x) = 1$ for all $x$ with $Q(x) > 0$ whenever equality holds.
  + The perspective function $phi(p, q) := q f(p slash q)$ ($q > 0$) is jointly convex: for $lambda in [0, 1]$ and $q = lambda q_1 + (1 - lambda) q_2 > 0$, setting $alpha = lambda q_1 slash q$ gives $phi(lambda p_1 + (1 - lambda) p_2, q) = q f(alpha (p_1 slash q_1) + (1 - alpha)(p_2 slash q_2)) <= q (alpha f(p_1 slash q_1) + (1 - alpha) f(p_2 slash q_2)) = lambda phi(p_1, q_1) + (1 - lambda) phi(p_2, q_2)$. For a pair with $q_i=0$, absolute continuity forces $p_i=0$ and its contribution is zero; omit that term instead of forming its ratio. The cases $lambda=0,1$ are immediate. Summing over $x$ yields joint convexity of $D_f$.
  + For each $y$ with $(K Q)(y) > 0$, define the posterior weights $w_y (x) := K(y | x) Q(x) slash (K Q)(y)$, which sum to $1$ over $x$. By Jensen's inequality,
    $
      (K Q)(y) f(frac((K P)(y), (K Q)(y))) #pdf-math-align = (K Q)(y) f(sum_(x : Q(x) > 0) w_y (x) P(x) / Q(x)) #pdf-math-break
      #pdf-math-align <= (K Q)(y) sum_(x : Q(x) > 0, w_y(x) > 0) w_y (x) f(P(x) / Q(x)) #pdf-math-break
      #pdf-math-align = sum_(x : Q(x) > 0, K(y | x) > 0) K(y | x) Q(x) f(P(x) / Q(x)).
    $
    Summing over $y in cal(Y)$ and using $sum_y K(y | x) = 1$ gives $D_f (K P || K Q) <= D_f (P || Q)$.
] <p11-ig-proof-dpi>

== Pinsker's Inequality and Fano's Minimax Lower Bound <p11-ig-sec-pinsker-fano>

Relative entropy is not a metric (it is asymmetric and fails the triangle inequality), yet it dominates the total variation metric quadratically---the cornerstone of statistical testing and concentration.

#theorem("Pinsker's inequality")[
  For any two probability distributions $P, Q$ on $cal(X)$ with $P << Q$,
  $
    op("TV")(P, Q)^2 <= 1 / 2 D_"KL" (P || Q), #h(2em) "i.e." #h(1em) ||P - Q||_1 <= sqrt(2 D_"KL" (P || Q)).
  $
] <p11-ig-thm-pinsker>

#proof[
  Let $A := {x in cal(X) : P(x) >= Q(x)}$, so $op("TV")(P, Q) = P(A) - Q(A) = p - q$ where $p = P(A), q = Q(A) in [0, 1]$ with $p >= q$. Applying the Data Processing Inequality (@p11-ig-thm-dpi) to the binary indicator map $bold(1)_A : cal(X) -> {0, 1}$ gives
  $
    D_"KL" (P || Q) >= d_"KL" (p || q) := p log(p / q) + (1 - p) log((1 - p) / (1 - q)).
  $
  Fix $q in (0, 1)$ and set $g(p) := d_"KL" (p || q) - 2 (p - q)^2$ on $[q, 1)$. Then $g(q) = 0$, $g'(p) = log(p slash q) - log((1 - p) slash (1 - q)) - 4 (p - q)$ satisfies $g'(q) = 0$, and
  $
    g''(p) = 1 / (p (1 - p)) - 4 = (1 - 2 p)^2 / (p (1 - p)) >= 0
  $
  since $p (1 - p) <= 1 slash 4$ for all $p in (0, 1)$. The endpoint $p=1$ follows by continuity, and $q=0$ or $q=1$ gives $p=q$ by $P << Q$ and $p >= q$. For the interior case, integrating twice from $q$ to $p$ gives $g(p) >= 0$, i.e. $d_"KL" (p || q) >= 2 (p - q)^2 = 2 op("TV")(P, Q)^2$.
] <p11-ig-proof-pinsker>

#theorem("Fano's inequality and minimax lower bound")[
  Let $V$ be uniformly distributed on ${1, dots, M}$ ($M >= 2$), let $V -> X -> hat(V)$ be a Markov chain (an estimator $hat(V) = hat(V)(X)$ taking values in ${1, dots, M}$), and let $p_e := PP(hat(V) != V)$ be the error probability. Then
  $
    H_2 (p_e) + p_e log(M - 1) >= H(V | X) = log M - I(V ; X),
  $
  where $H_2 (p) := -p log p - (1 - p) log(1 - p) <= log 2$. In particular,
  $
    p_e >= 1 - (I(V ; X) + log 2) / (log M).
  $
] <p11-ig-thm-fano>

#proof[
  Let $E := bold(1)_(hat(V) != V) in {0, 1}$. Expanding $H(E, V | hat(V))$ by the chain rule in two ways gives $H(V | hat(V)) + H(E | V, hat(V)) = H(E | hat(V)) + H(V | E, hat(V))$. Here $H(E | V, hat(V)) = 0$ (since $E$ is determined by $(V, hat(V))$), $H(E | hat(V)) <= H(E) = H_2 (p_e)$, and conditioning on $E$ gives $H(V | E, hat(V)) = (1 - p_e) dot 0 + p_e H(V | E = 1, hat(V)) <= p_e log(M - 1)$ (when $hat(V) != V$, $V$ takes at most $M - 1$ values). Combining with the Data Processing Inequality $H(V | hat(V)) >= H(V | X) = log M - I(V ; X)$ yields the bound.
] <p11-ig-proof-fano>

== Exponential Families and Dually Flat Information Geometry <p11-ig-sec-geometry>

The classical statistical models of #ref(<ps-u3-unit>)---Gaussian, Bernoulli, Poisson, exponential, and multinomial---all live inside one geometric class: *exponential families*.

#definition("Natural exponential family and log-partition function")[
   On a nonzero measure space $(cal(X), nu)$ with measurable statistic $T : cal(X) -> RR^d$, the *natural exponential family* is the parametric family of densities
  $
    p_theta (x) := exp(lr(chevron.l theta, T(x) chevron.r) - psi(theta)), #h(2em) psi(theta) := log integral_cal(X) exp(lr(chevron.l theta, T(x) chevron.r)) dif nu(x),
  $
  defined on the open *natural parameter space* $Theta := {theta in RR^d : psi(theta) < infinity}^degree$. The function $psi : Theta -> RR$ is the *log-partition* (cumulant-generating) function.
] <p11-ig-def-exp-family>

#theorem("Cumulant derivatives, Fisher\u{2013}Rao metric, and Legendre duality")[
  For a minimal natural exponential family on open $Theta subset.eq RR^d$:
  + *(Cumulants and convexity)* $psi$ is smooth and strictly convex on $Theta$, with gradient equal to the *expectation parameter* $eta(theta) := nabla psi(theta) = EE_theta [T(X)]$ and Hessian equal to both the covariance matrix and the *Fisher information matrix* (@ps-u3-unit):
    $
      nabla^2 psi(theta) = op("Cov")_theta (T(X)) = I(theta) := EE_theta [nabla_theta log p_theta (X) (nabla_theta log p_theta (X))^top] succ 0.
    $
  + *(KL divergence is a Bregman divergence)* For any $theta_1, theta_2 in Theta$ with dual parameters $eta_i = nabla psi(theta_i)$ and convex conjugate $psi^* (eta) := sup_(theta in Theta) (lr(chevron.l theta, eta chevron.r) - psi(theta))$ (#note-ref(<p14-note-cat-geom-opt>, [Part XIV Extended Note 1])),
    $
      D_"KL" (p_(theta_1) || p_(theta_2)) #pdf-math-align = B_psi (theta_2 || theta_1) #pdf-math-break
      #pdf-math-align := psi(theta_2) - psi(theta_1) - lr(chevron.l nabla psi(theta_1), theta_2 - theta_1 chevron.r) #pdf-math-break
      #pdf-math-align = psi(theta_2) + psi^* (eta_1) - lr(chevron.l theta_2, eta_1 chevron.r).
    $
  + *(Generalized Pythagorean theorem)* For any three distributions $p_(theta_1), p_(theta_2), p_(theta_3)$ in the family,
    $
      D_"KL" (p_(theta_1) || p_(theta_3)) = D_"KL" (p_(theta_1) || p_(theta_2)) + D_"KL" (p_(theta_2) || p_(theta_3)) - lr(chevron.l eta_1 - eta_2, theta_3 - theta_2 chevron.r).
    $
     Hence the two KL terms add exactly when the mixture-coordinate direction $eta_2 - eta_1$ and exponential-coordinate direction $theta_3 - theta_2$ represent Fisher-orthogonal tangent vectors at $p_(theta_2)$. When the straight segment from $eta_1$ to $eta_2$ stays in the expectation-parameter image, this is orthogonality of the corresponding $m$- and $e$-geodesics. A general open natural family need not have a convex expectation-parameter image.
] <p11-ig-thm-dually-flat>

#proof[
  Differentiating $integral exp(lr(chevron.l theta, T(x) chevron.r) - psi(theta)) dif nu(x) = 1$ twice under the integral sign gives $nabla psi(theta) = EE_theta [T(X)]$ and $nabla^2 psi(theta) = EE_theta [(T(X) - eta(theta))(T(X) - eta(theta))^top] = op("Cov")_theta (T(X))$. Since $nabla_theta log p_theta (x) = T(x) - nabla psi(theta)$, this coincides identically with the Fisher information matrix $I(theta)$; minimality implies no nonzero affine combination of $T$ is constant, so $I(theta) succ 0$.
  For part (2), direct substitution into $D_"KL"$ gives
  $
    D_"KL" (p_(theta_1) || p_(theta_2)) #pdf-math-align = EE_(theta_1) [lr(chevron.l theta_1 - theta_2, T(X) chevron.r) - psi(theta_1) + psi(theta_2)] #pdf-math-break
    #pdf-math-align = psi(theta_2) - psi(theta_1) - lr(chevron.l eta_1, theta_2 - theta_1 chevron.r) #pdf-math-break
    #pdf-math-align = B_psi (theta_2 || theta_1),
  $
  and $psi^*(eta_1) = lr(chevron.l theta_1, eta_1 chevron.r) - psi(theta_1)$ yields the canonical Fenchel form.
  For part (3), subtracting the three-point identity for $B_psi$ immediately gives
  $
    B_psi (theta_3 || theta_1) - B_psi (theta_2 || theta_1) - B_psi (theta_3 || theta_2) = lr(chevron.l eta_2 - eta_1, theta_3 - theta_2 chevron.r) = - lr(chevron.l eta_1 - eta_2, theta_3 - theta_2 chevron.r).
  $
] <p11-ig-proof-dually-flat>

#key-idea[
  *Amari's dualistic geometry.* Equipping an exponential family with the Fisher--Rao Riemannian metric $g = nabla^2 psi$ reveals *two* flat affine connections: the *exponential connection* $nabla^((e))$ (flat in natural coordinates $theta$) and the *mixture connection* $nabla^((m))$ (flat in expectation coordinates $eta$), dual to each other with respect to $g$ ($X g(Y, Z) = g(nabla^((e))_X Y, Z) + g(Y, nabla^((m))_X Z)$). Maximum likelihood estimation is an $m$-projection onto an $e$-flat submanifold, while minimizing reverse KL over an $m$-flat constraint set (such as a linear moment constraint in the full probability simplex) gives an $e$-projection when the solution is interior. General variational families and Sanov constraint sets need not be $m$-flat.
] <p11-ig-key-amari>

== Exercises <p11-ig-sec-exercises>

#exercise("Log-sum inequality and convexity of KL")[
  Prove the *log-sum inequality*: for positive reals $a_1, dots, a_n$ and $b_1, dots, b_n$ with $A = sum_i a_i$, $B = sum_i b_i$, $sum_i a_i log(a_i slash b_i) >= A log(A slash B)$, and deduce both Gibbs' inequality and the Data Processing Inequality for $D_"KL"$ directly from it.
] <p11-ig-ex-log-sum>

#exercise("Hellinger\u{2013}TV\u{2013}KL chain of inequalities")[
  Prove that for all distributions $P << Q$, $H^2 (P, Q) slash 2 <= op("TV")(P, Q) <= sqrt(H^2 (P, Q))$ (where $H^2 (P, Q) = sum_x (sqrt(P(x)) - sqrt(Q(x)))^2$) and $H^2 (P, Q) <= D_"KL" (P || Q)$.
] <p11-ig-ex-hellinger>

#exercise("Dually flat geometry of the Bernoulli and Gaussian families")[
  Compute $theta$, $psi(theta)$, $eta = nabla psi(theta)$, $psi^*(eta)$, the Fisher metric $I(theta)$, and $B_psi (theta_2 || theta_1)$ explicitly for: (a) the Bernoulli family $op("Ber")(p)$ on ${0, 1}$; (b) the univariate Gaussian family $cal(N)(mu, sigma^2)$ with known $sigma^2$.
] <p11-ig-ex-bernoulli-gaussian>

#exercise([Maximum entropy as an $I$-projection])[
   Let $cal(X)$ be a nonempty finite set, $T : cal(X) -> RR^d$, and $c$ in the relative interior of the convex hull of $T(cal(X))$. Show that the unique maximizer of $H(P)$ over laws with $EE_P[T(X)] = c$ is $p_(theta^*) (x) prop exp(lr(chevron.l theta^*, T(x) chevron.r))$, where $eta(theta^*) = c$. For existence, minimize $psi(theta) - lr(chevron.l theta, c chevron.r)$ over the linear span of the feature differences and use the relative-interior condition to show coercivity. For optimality, express the entropy deficit of an arbitrary feasible $P$ as $D_"KL" (P || p_(theta^*))$.
] <p11-ig-ex-maxent>

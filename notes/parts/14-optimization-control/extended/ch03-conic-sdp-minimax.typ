#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/tables.typ": data-table

= Conic Optimization, Semidefinite Programming, and Minimax Splitting <p14-note-conic-sdp>

Core Chapters 1--5 build convex geometry, KKT duality, first-order methods, and linear programming over the nonnegative orthant $RR_+^n$ (@oc-unit-convex-geometry, @oc-unit-duality-kkt, @oc-unit-algorithms, @oc-unit-linear-programming). Replacing $RR_+^n$ by non-polyhedral *proper cones*---above all the cone of positive semidefinite matrices $SS_+^n$---unlocks *semidefinite programming (SDP)*, which unifies eigenvalue optimization, control Lyapunov design, sum-of-squares polynomial certificates, and tight relaxations of combinatorial problems. In parallel, extending gradient descent to non-Euclidean *Bregman geometry* and *saddle-point / monotone operator splitting* unifies minimax game theory, mirror descent, and ADMM.

== Proper Cones, Semidefinite Programming, and Conic Duality <p14-cs-sec-conic>

#definition("Proper cone, dual cone, and conic linear program")[
  Let $(E, lr(chevron.l dot, dot chevron.r))$ be a finite-dimensional real inner-product space.
  + A cone $cal(K) subset.eq E$ is *proper* if it is closed, convex, pointed ($cal(K) inter (-cal(K)) = {0}$), and solid ($op("int")(cal(K)) != emptyset$). Its *dual cone* is $cal(K)^* := {y in E : lr(chevron.l x, y chevron.r) >= 0 forall x in cal(K)}$, and $cal(K)$ is *self-dual* if $cal(K)^* = cal(K)$.
  + Three canonical self-dual cones are the *nonnegative orthant* $RR_+^n$, the *second-order (Lorentz) cone* $cal(Q)^n := {(t, x) in RR times RR^(n - 1) : t >= ||x||_2}$, and the *positive semidefinite (PSD) cone* $SS_+^n := {X in SS^n : X succ.eq 0}$ under the Frobenius inner product $lr(chevron.l A, B chevron.r) := op("tr")(A B)$.
  + A *conic linear program* (and in particular an *SDP* when $cal(K) = SS_+^n$) has the primal--dual pair
    $
      (P) #h(0.8em) inf_(X in cal(K)) {lr(chevron.l C, X chevron.r) : cal(A)(X) = b}, #h(2em) (D) #h(0.8em) sup_(y in RR^m) {lr(chevron.l b, y chevron.r) : C - cal(A)^*(y) in cal(K)^*},
    $
    where $cal(A) : E -> RR^m$ is linear with adjoint $cal(A)^* : RR^m -> E$.
] <p14-cs-def-conic>

#proposition([Self-duality of $SS_+^n$, Schur complement, and conic duality])[
  + *(Self-duality of the PSD cone)* For $Y in SS^n$, $Y succ.eq 0 <==> op("tr")(X Y) >= 0$ for all $X in SS_+^n$.
  + *(Schur complement LMI)* For symmetric $A succ 0$, $C in SS^m$, and $B in RR^(n times m)$,
    $
      mat(A, B; B^top, C) succ.eq 0 <==> C - B^top A^(-1) B succ.eq 0.
    $
  + *(Weak and strong conic duality)* For every primal-feasible $X$ and dual-feasible $y$, $lr(chevron.l C, X chevron.r) - lr(chevron.l b, y chevron.r) = lr(chevron.l X, C - cal(A)^*(y) chevron.r) >= 0$. If $(P)$ is bounded below and strictly feasible (*Slater's condition*: $exists X_0 in op("int")(cal(K))$ with $cal(A)(X_0) = b$), then strong duality holds ($p^* = d^*$) and the dual optimum is attained.
] <p14-cs-prop-sdp-duality>

#proof[
  + If $Y succ.eq 0$ and $X succ.eq 0$, writing $X = sum_i lambda_i u_i u_i^top$ ($lambda_i >= 0$) gives $op("tr")(X Y) = sum_i lambda_i u_i^top Y u_i >= 0$. Conversely, if $op("tr")(X Y) >= 0$ for all $X succ.eq 0$, testing rank-$1$ matrices $X = v v^top$ gives $v^top Y v = op("tr")(v v^top Y) >= 0$ for all $v in RR^n$, so $Y succ.eq 0$.
  + Block congruence with the invertible matrix $M = mat(I, -A^(-1) B; 0, I)$ transforms $mat(A, B; B^top, C)$ into $M^top mat(A, B; B^top, C) M = mat(A, 0; 0, C - B^top A^(-1) B)$, which is PSD iff both diagonal blocks are PSD; since $A succ 0$, this holds iff $C - B^top A^(-1) B succ.eq 0$.
   + Weak duality follows from the displayed identity and the definition of $cal(K)^*$. For strong duality,
     use the convex set $S = {(cal(A)(X) - b, lr(chevron.l C, X chevron.r) - p^* + t) : X in cal(K), t > 0}$
     in $op("im") cal(A) times RR$. The origin is a boundary point by the definition of $p^*$, so
     @oc-u1-thm-supporting-hyperplane gives a nonzero normal $(a, alpha)$ with
     $lr(chevron.l a, cal(A)(X) - b chevron.r) + alpha (lr(chevron.l C, X chevron.r) - p^* + t) >= 0$ over $S$.
     Increasing $t$ gives $alpha >= 0$. If $alpha = 0$, testing $X_0 plus.minus epsilon W$ for every $W in E$
     and small $epsilon > 0$ makes $a$ orthogonal to $op("im") cal(A)$; since $a$ belongs to that image, this
     would give a zero normal. Thus $alpha > 0$. With $y = -a / alpha$ and $t arrow.b 0$ the inequality reads
     $lr(chevron.l C - cal(A)^*(y), X chevron.r) >= p^* - lr(chevron.l b, y chevron.r)$ for all $X in cal(K)$.
     Scaling $X$ shows $C - cal(A)^*(y) in cal(K)^*$, and $X = 0$ shows $lr(chevron.l b, y chevron.r) >= p^*$.
     Weak duality now gives equality and dual attainment.
] <p14-cs-proof-sdp-duality>

#example("Goemans\u{2013}Williamson SDP relaxation of MAX-CUT and log-det barrier")[
   + *MAX-CUT SDP:* Given an undirected graph $G = ([n], E)$ with nonnegative edge weights $w_(i j)$, maximize
     $(1 slash 2) sum_({i,j} in E) w_(i j) (1 - x_i x_j)$ over $x in {-1, +1}^n$, counting each edge once.
     This is equivalent to optimizing over rank-$1$ PSD matrices $X = x x^top$ with $X_(i i) = 1$. Dropping
     the rank constraint yields the SDP maximizing $(1 slash 2) sum_({i,j} in E) w_(i j) (1 - X_(i j))$
     over $X in SS_+^n$ with unit diagonal. Factor an optimal $X = V^top V$ and round using a Gaussian normal
     $r ~ cal(N)(0, I_n)$, taking $x_i = op("sgn")(lr(chevron.l v_i, r chevron.r))$. The expected cut weight
     is at least $alpha_"GW" := min_(theta in (0, pi]) (2 theta) slash (pi (1 - cos theta)) approx 0.87856$
     times the optimum cut weight (see #part-ref(<tcs-u7-thm-gw>, [Part XVI, Chapter 7])).
   + *Central path and self-concordant barrier:* On $op("int")(SS_+^n)$, $Phi(X) := -log det X$ is strictly
     convex with gradient $-X^(-1)$, Hessian $H |-> X^(-1) H X^(-1)$, and self-concordance bound
     $|D^3 Phi(X)[H, H, H]| <= 2 (D^2 Phi(X)[H, H])^(3 slash 2)$. For a strictly feasible SDP with bounded feasible set,
     the central point $X(mu)$ minimizes $lr(chevron.l C, X chevron.r) - mu log det X$ over positive definite
     $X$ satisfying $cal(A)(X) = b$. From a suitable central neighborhood at $mu_0$, short-step path following
     reaches duality gap $epsilon$ in $O(sqrt(n) log(n mu_0 slash epsilon))$ Newton iterations for
     $0 < epsilon < n mu_0$.
] <p14-cs-ex-maxcut>

== Minimax Duality, Bregman Geometry, and Mirror Descent <p14-cs-sec-minimax>

Zero-sum games, robust optimization, and Lagrangian saddle problems seek a point $(x^*, y^*)$ satisfying $L(x^*, y) <= L(x^*, y^*) <= L(x, y^*)$ for all $(x, y) in cal(X) times cal(Y)$.

#theorem("Sion's minimax theorem")[
  Let $cal(X)$ and $cal(Y)$ be nonempty convex subsets of topological vector spaces, with $cal(X)$ compact. Let $f : cal(X) times cal(Y) -> RR$ be such that:
  + $x |-> f(x, y)$ is lower semicontinuous and quasiconvex on $cal(X)$ for every $y in cal(Y)$;
  + $y |-> f(x, y)$ is upper semicontinuous and quasiconcave on $cal(Y)$ for every $x in cal(X)$.
  Then strong minimax duality holds:
  $
    min_(x in cal(X)) sup_(y in cal(Y)) f(x, y) = sup_(y in cal(Y)) min_(x in cal(X)) f(x, y).
  $
  In particular, for any matrix $A in RR^(m times n)$ over the simplices $Delta_m, Delta_n$, this recovers *von Neumann's minimax theorem* $min_(x in Delta_m) max_(y in Delta_n) x^top A y = max_(y in Delta_n) min_(x in Delta_m) x^top A y$.
] <p14-cs-thm-sion>

#definition("Bregman divergence and Mirror Descent")[
  Let $psi : cal(D) -> RR$ be a differentiable strictly convex *mirror map* on a convex set $cal(D) subset.eq RR^d$. Its *Bregman divergence* is
  $
    D_psi (x || y) := psi(x) - psi(y) - lr(chevron.l nabla psi(y), x - y chevron.r) >= 0.
  $
  For minimizing a convex function $f$ over a closed convex set $cal(X) subset.eq cal(D)$ with step size $eta > 0$ and subgradient $g_t in partial f(x_t)$, *Mirror Descent* iterates
  $
    x_(t + 1) := arg min_(x in cal(X)) (eta lr(chevron.l g_t, x chevron.r) + D_psi (x || x_t)).
  $
   For $psi(x) = (1 slash 2) ||x||_2^2$, this is projected gradient descent (@oc-unit-algorithms). With
   negative entropy $psi(x) = sum_i x_i log x_i$ on $Delta_d$, evaluate gradients only at full-support iterates
   and extend $D_psi (x || y) = D_"KL"(x || y)$ to boundary comparators $x$ by continuity
   (#note-ref(<p11-note-info-geom>, [Part XI Extended Note 3])). From a full-support start, the entropic
   update $x_(t + 1, i) prop x_(t, i) e^(-eta g_(t, i))$ preserves full support.
] <p14-cs-def-mirror>

#theorem("Regret and convergence bound for Mirror Descent")[
  Suppose $psi$ is $1$-strongly convex with respect to a norm $||dot||$ (so $D_psi (x || y) >= (1 slash 2) ||x - y||^2$), and $||g_t||_* <= G$ in the dual norm for all $t = 0, dots, T - 1$. Then for every $u in cal(X)$, Mirror Descent with constant step size $eta > 0$ satisfies
  $
    sum_(t = 0)^(T - 1) (f(x_t) - f(u)) <= (D_psi (u || x_0)) / eta + (eta G^2 T) / 2.
  $
   When $D_psi (u || x_0) > 0$ and $G > 0$, the choice
   $eta = sqrt(2 D_psi (u || x_0)) slash (G sqrt(T))$ gives
   $f(overline(x)_T) - f(u) <= G sqrt(2 D_psi (u || x_0) slash T)$, where
   $overline(x)_T = (1 slash T) sum_(t = 0)^(T - 1) x_t$. On the simplex with negative entropy
   ($1$-strongly convex in $ell_1$ by Pinsker's inequality, #note-ref(<p11-note-info-geom>, [Part XI Extended Note 3])),
   *uniform initialization* gives $D_"KL"(u || x_0) <= log d$. For $d >= 2$ and $G_infinity > 0$, choose
   $eta = sqrt(2 log(d)) slash (G_infinity sqrt(T))$ to obtain the rate $O(G_infinity sqrt((log d) slash T))$.
] <p14-cs-thm-mirror-regret>

#proof[
  First-order optimality for $x_(t + 1) = arg min_(x in cal(X)) (eta lr(chevron.l g_t, x chevron.r) + D_psi (x || x_t))$ states that for all $u in cal(X)$,
  $
    lr(chevron.l eta g_t + nabla psi(x_(t + 1)) - nabla psi(x_t), u - x_(t + 1) chevron.r) >= 0.
  $
  Applying the *Bregman three-point identity* $lr(chevron.l nabla psi(x_t) - nabla psi(x_(t + 1)), u - x_(t + 1) chevron.r) = D_psi (u || x_(t + 1)) + D_psi (x_(t + 1) || x_t) - D_psi (u || x_t)$ yields
  $
    eta lr(chevron.l g_t, x_t - u chevron.r) <= D_psi (u || x_t) - D_psi (u || x_(t + 1)) - D_psi (x_(t + 1) || x_t) + eta lr(chevron.l g_t, x_t - x_(t + 1) chevron.r).
  $
  By $1$-strong convexity of $psi$ and Fenchel--Young on dual norms, $eta lr(chevron.l g_t, x_t - x_(t + 1) chevron.r) - D_psi (x_(t + 1) || x_t) <= eta ||g_t||_* ||x_t - x_(t + 1)|| - (1 slash 2) ||x_t - x_(t + 1)||^2 <= (1 slash 2) eta^2 G^2$. Combining with convexity $f(x_t) - f(u) <= lr(chevron.l g_t, x_t - u chevron.r)$ and telescoping from $t = 0$ to $T - 1$ (dropping $-D_psi (u || x_T) <= 0$) gives the regret bound.
] <p14-cs-proof-mirror-regret>

== Monotone Operators, Resolvents, and Douglas--Rachford Splitting <p14-cs-sec-monotone>

Convex minimization ($0 in partial f(x)$) and convex-concave saddle problems ($0 in (partial_x L(x, y), -partial_y L(x, y))$) are both special cases of finding a zero $0 in T(x)$ of a *monotone operator*.

#definition("Monotone operator, resolvent, and firmly nonexpansive map")[
  On a Hilbert space $cal(H)$, a set-valued operator $T : cal(H) -> 2^(cal(H))$ is *monotone* if $lr(chevron.l u - v, x - y chevron.r) >= 0$ for all $u in T(x)$ and $v in T(y)$, and *maximal monotone* if its graph cannot be strictly enlarged while preserving monotonicity. Its *resolvent* (with $gamma > 0$) is $J_(gamma T) := (I + gamma T)^(-1)$, and its *reflected resolvent* (Cayley operator) is $R_(gamma T) := 2 J_(gamma T) - I$.
  A map $N : cal(H) -> cal(H)$ is *firmly nonexpansive* if $||N(x) - N(y)||^2 + ||(I - N)(x) - (I - N)(y)||^2 <= ||x - y||^2$ for all $x, y in cal(H)$.
] <p14-cs-def-monotone>

#proposition("Minty's resolvent properties and Douglas\u{2013}Rachford splitting")[
  Let $A, B$ be maximal monotone operators on $cal(H)$ and $gamma > 0$.
  + *(Minty / firm nonexpansiveness)* $J_(gamma A)$ is single-valued, defined everywhere on $cal(H)$, and firmly nonexpansive; equivalently, its reflection $R_(gamma A) = 2 J_(gamma A) - I$ is *nonexpansive* ($||R_(gamma A)(x) - R_(gamma A)(y)|| <= ||x - y||$).
   + *(Douglas--Rachford fixed-point characterization)* Define $T_"DR" := (1 slash 2)(I + R_(gamma A) R_(gamma B))$.
     Then $T_"DR"$ is firmly nonexpansive. For $z in cal(H)$ and $x := J_(gamma B)(z)$,
     $z in op("Fix")(T_"DR") <==> (x - z) slash gamma in A(x)$. In particular
     $op("zer")(A + B) = J_(gamma B)(op("Fix")(T_"DR"))$. If $op("zer")(A + B) != emptyset$,
     the iteration $z_(k + 1) = T_"DR"(z_k)$ converges weakly to a fixed point; in finite dimensions
     convergence is in norm. Applying this splitting to suitable Fenchel dual problems yields ADMM.
] <p14-cs-prop-dr>

#proof[
  + Minty's theorem ensures $I + gamma A$ is onto. To see the norm properties,
    If $x_1 = J_(gamma A)(z_1)$ and $x_2 = J_(gamma A)(z_2)$, then $(z_i - x_i) slash gamma in A(x_i)$, so monotonicity gives $lr(chevron.l (z_1 - x_1) - (z_2 - x_2), x_1 - x_2 chevron.r) >= 0$, which rearranges immediately to $||x_1 - x_2||^2 <= lr(chevron.l z_1 - z_2, x_1 - x_2 chevron.r)$---equivalent by expanding $||(z_1 - x_1) - (z_2 - x_2)||^2$ to firm nonexpansiveness! Moreover, $||R_(gamma A)(z_1) - R_(gamma A)(z_2)||^2 = ||2(x_1 - x_2) - (z_1 - z_2)||^2 = ||z_1 - z_2||^2 + 4 ||x_1 - x_2||^2 - 4 lr(chevron.l z_1 - z_2, x_1 - x_2 chevron.r) <= ||z_1 - z_2||^2$.
  + Since $R_(gamma A)$ and $R_(gamma B)$ are nonexpansive, their composition $R := R_(gamma A) R_(gamma B)$ is nonexpansive, so its average $T_"DR" = (1 slash 2)(I + R)$ is firmly nonexpansive. Now $T_"DR"(z) = z <==> R_(gamma A)(R_(gamma B)(z)) = z$. Setting $x := J_(gamma B)(z)$ gives $z - x in gamma B(x)$ and $R_(gamma B)(z) = 2 x - z$. Then $R_(gamma A)(2 x - z) = z <==> 2 J_(gamma A)(2 x - z) - (2 x - z) = z <==> J_(gamma A)(2 x - z) = x <==> (2 x - z) - x = x - z in gamma A(x)$. Adding $z - x in gamma B(x)$ and $x - z in gamma A(x)$ gives $0 in gamma (A + B)(x)$, i.e. $x in op("zer")(A + B)$. Conversely, if $0 = a + b$ with $a in A(x)$ and $b in B(x)$, setting $z := x + gamma b$ gives $x = J_(gamma B)(z)$ and $(x - z) slash gamma = -b = a in A(x)$, hence $z in op("Fix")(T_"DR")$.
   + For any fixed point $z^*$, firm nonexpansiveness gives
     $||z_(k + 1) - z^*||^2 + ||z_(k + 1) - z_k||^2 <= ||z_k - z^*||^2$. Thus distances to every fixed
     point converge and $z_(k + 1) - z_k -> 0$ in norm. If a subsequence $z_(k_j)$ converges weakly to $w$,
     nonexpansiveness gives $||z_(k_j + 1) - T_"DR" w|| <= ||z_(k_j) - w||$. Squaring, replacing
     $z_(k_j + 1)$ by $z_(k_j)$ up to a vanishing error, and taking the limit of the difference of squares
     yields $||w - T_"DR" w||^2 <= 0$. Two distinct weak cluster points cannot both be fixed points: the
     difference of squared distances to them has one limit, but taking the two weakly convergent subsequences
     would give opposite nonzero limits. Bounded sequences in a Hilbert space have weakly convergent
     subsequences, so the entire sequence converges weakly to the unique cluster point.
] <p14-cs-proof-dr>

== Exercises <p14-cs-sec-exercises>

#exercise("Self-duality of the second-order cone")[
  Prove using Cauchy--Schwarz that the Lorentz cone $cal(Q)^n = {(t, x) in RR times RR^(n - 1) : t >= ||x||_2}$ is self-dual: $(cal(Q)^n)^* = cal(Q)^n$.
] <p14-cs-ex-socp>

#exercise("Maximum eigenvalue as an SDP")[
  Express $lambda_max (A)$ for a symmetric matrix $A in SS^n$ as a semidefinite program $min {t : t I - A succ.eq 0}$, derive its conic dual using @p14-cs-prop-sdp-duality, and verify strong duality directly via the spectral theorem.
] <p14-cs-ex-max-eig>

#exercise("Failure of SDP strong duality without Slater's condition")[
  Consider minimizing $X_(1 1)$ subject to $X in SS_+^2$ and $X_(2 2) = 0$, $X_(1 1) + 2 X_(1 2) = 1$ (or modify $C, cal(A)$ to produce a positive duality gap or unattained infimum). Construct an explicit $3 times 3$ SDP where Slater's condition fails and $p^* > d^*$.
] <p14-cs-ex-slater-fail>

#exercise("Proximal operator as a resolvent")[
  Verify that for a proper closed convex function $f : RR^d -> (-infinity, +infinity]$, the subdifferential $partial f$ is monotone and its resolvent $J_(gamma partial f)(z) = (I + gamma partial f)^(-1)(z)$ coincides identically with the proximal operator $op("prox")_(gamma f)(z) = arg min_x (f(x) + (2 gamma)^(-1) ||x - z||_2^2)$ (@oc-unit-algorithms).
] <p14-cs-ex-prox-resolvent>

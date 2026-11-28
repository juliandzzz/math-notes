#import "/notes/common/template.typ": definition, theorem, lemma, proposition, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/common/references.typ": part-ref
#import "/notes/parts/09-differential-geometry/lib.typ": reading-guide

= Flows, Lie derivatives and group actions <dg-ch06>

Differentiating sections in Chapter 4 required choosing a connection, and differentiating tangent fields in Chapters 5--6 relied on the Levi-Civita connection of a Riemannian metric. Is there a directional derivative of arbitrary tensor fields along a vector field $X$ that uses *nothing* beyond the smooth manifold structure itself---and when a symmetry leaves a Riemannian metric unchanged, how does it generate conserved quantities along every geodesic?

Because every smooth vector field integrates locally to a one-parameter family of diffeomorphisms---its *flow*---pulling tensors back along that flow places all values inside the *same* tangent or tensor fiber at a point, allowing canonical differentiation without a metric or connection.

#prerequisites[
  - *Formal Part IX Chapters 1--3 & 5:* Smooth manifolds, differentials, Lie brackets, and tensor fields (@dg-def-tangent, @dg-def-lie-bracket, @dg-prop-lie-bracket, @dg-def-tensor-field); Lie groups, Lie algebras, the exponential map, and the adjoint bracket formula (@co4-unit-lie, @co4-u6-thm-exp-core, @co4-u6-prop-adjoint-bracket); differential forms, pullbacks, and exterior calculus (@dg-def-form, @dg-def-pullback, @dg-thm-exterior-calculus); Riemannian metrics, Levi-Civita connection, and geodesics (@dg-def-riemannian-metric, @dg-thm-levi-civita, @dg-def-geodesic).
  - *Formal ODEs (Part VIII):* Local ODE existence and uniqueness, smooth dependence on initial conditions, and the variational equation (#part-ref(<de-ode-picard-lindelof>, [Picard--Lindel#("\u{00F6}")f]), #part-ref(<de-ode-thm-smooth-dependence>, [smooth dependence]), #part-ref(<de-ode-thm-variational-equation>, [variational equation])).
  - *Informal intuition (for motivation only):* Steady fluid velocity fields and rigid rotations of $S^2$ in $RR^3$ motivate flows and Killing symmetries without entering Core proofs.
]

#reading-guide((
  (
    [Integral curves, local flows, and completeness on compact manifolds],
    [Lee, *Introduction to Smooth Manifolds*, 2nd ed., Ch. 9, pp. 205--224],
    [@dg-ch06-sec-flows],
  ),
  (
    [Lie derivatives, Cartan's homotopy formula, and Killing fields],
    [Lee, *Introduction to Smooth Manifolds*, Ch. 9 & 14, pp. 225--240; MIT OCW 18.965, L29],
    [@dg-ch06-sec-lie],
  ),
  (
    [Smooth Lie-group actions and invariant metrics],
    [Lee, *Introduction to Smooth Manifolds*, Ch. 7, 20--21, pp. 161--173, 520--550],
    [@dg-ch06-sec-actions],
  ),
))

== Flows <dg-ch06-sec-flows>

#recall("ODE existence, smooth dependence, and variation")[
  By Part VIII's #part-ref(<de-ode-picard-lindelof>, [Picard--Lindel#("\u{00F6}")f]), #part-ref(<de-ode-thm-smooth-dependence>, [smooth-dependence]), and #part-ref(<de-ode-thm-variational-equation>, [variational-equation]) theorems, an autonomous smooth ODE $dot(x) = F(x)$ on an open set $V subset.eq RR^n$ admits unique local solutions depending smoothly on $(t, x_0)$, whose spatial Jacobian $J = D_(x_0) Phi_t$ solves the linear variational equation $dot(J) = D F(Phi_t) J$ with $J(0) = I$.
]

#definition("Integral curve and maximal flow")[
  Let $X in frak(X)(M)$ be a smooth vector field. An *integral curve* of $X$ starting at $p in M$ is a smooth curve $gamma : I -> M$ on an open interval $0 in I subset.eq RR$ with $gamma(0) = p$ and $dot(gamma)(t) = X_(gamma(t))$ for all $t in I$. A *local flow* about $p$ is a smooth map $Phi : (-epsilon, epsilon) times U -> M$ on an open neighborhood $U$ of $p$ such that each $t |-> Phi_t (q) := Phi(t, q)$ is an integral curve starting at $q$. Writing $I_max (p)$ for the maximal existence interval starting at $p$, $X$ is *complete* if every maximal integral curve exists on all of $RR$:
  $
    gamma "integral curve from" p &<=> 0 in I, quad gamma(0) = p, \
      &quad "and" forall t in I, quad dot(gamma)(t) = X_(gamma(t)), \
    Phi "local flow on" (-epsilon, epsilon) times U &<=> forall q in U, forall t in (-epsilon, epsilon), \
      &quad Phi(0, q) = q "and" partial_t Phi(t, q) = X_(Phi(t, q)), \
    X "complete" &<=> forall p in M, quad I_max (p) = RR.
  $
  When $X$ is complete, its global flow defines a smooth one-parameter group of diffeomorphisms $Phi_t : M -> M$.
] <dg-def-flow>

#theorem("Local flow theorem")[
  Let $X$ be a smooth vector field on a finite-dimensional smooth manifold $M$:
  $
    &forall p in M, exists U "open with" p in U, exists epsilon > 0, forall q in U, \
    &quad exists! gamma_q : (-epsilon, epsilon) -> M "with" gamma_q (0) = q and dot(gamma)_q = X compose gamma_q.
  $
  The solution depends smoothly on $(t, q)$ and defines local diffeomorphisms $Phi_t (q) = gamma_q (t)$ satisfying the local group law
  $
    forall q in U, forall t, s "with" |t|, |s|, |t + s| < epsilon "and" Phi_s (q) in U,
    Phi_0 (q) = q quad "and" quad Phi_(t+s) (q) = (Phi_t compose Phi_s)(q).
  $
] <dg-thm-local-flow>

*Proof strategy.* Translate $dot(gamma)(t) = X_(gamma(t))$ into a coordinate chart around $p$ and apply Part VIII's local ODE existence and smooth-dependence theorems; uniqueness on overlapping time intervals forces both the group law $Phi_(t+s) = Phi_t compose Phi_s$ and smooth gluing across charts.

#proof-sketch[
  In a coordinate chart $(V, phi)$ around $p$, the equation is a smooth autonomous ODE $dot(x) = F(x)$ on $phi(V) subset.eq RR^n$. Picard--Lindel#("\u{00F6}")f gives a unique local solution on a neighborhood of $phi(p)$ for $|t| < epsilon$, and #part-ref(<de-ode-thm-smooth-dependence>, [Part VIII's smooth-dependence theorem]) makes $(t, q) |-> Phi_t (q)$ smooth. In coordinates, its spatial derivative $J(t) = D_q Phi_t (q)$ solves $dot(J) = D X_(Phi_t (q)) J$, $J(0) = I$, by #part-ref(<de-ode-thm-variational-equation>, [the ODE variational-equation theorem]), so $det J != 0$ and each $Phi_t$ is a local diffeomorphism (whose inverse is obtained by following the integral curve backward). For fixed $s$, both $t |-> Phi_(t+s)(q)$ and $t |-> Phi_t (Phi_s (q))$ solve the same autonomous ODE wherever both are defined, with value $Phi_s (q)$ at $t = 0$, so uniqueness forces $Phi_(t+s) = Phi_t compose Phi_s$ on common domains. Chart invariance follows from the chain rule; full details on maximal flow domains are in Lee, *Introduction to Smooth Manifolds*, Ch. 9.
]

#example("Flow of the planar rotation field")[
  On $RR^2$, let $X = -y partial_x + x partial_y$. The autonomous ODE system $dot(x) = -y$, $dot(y) = x$ with initial point $(x_0, y_0)$ has unique global solution
  $
    Phi_t (x_0, y_0) = (x_0 cos t - y_0 sin t, x_0 sin t + y_0 cos t),
  $
  which is smooth on $RR times RR^2$ and satisfies $Phi_0 = op("id")$ and $Phi_(t+s) = Phi_t compose Phi_s$ by the angle-addition identities.
] <dg-ex-rotation-flow>

Completeness is a *global* property: smooth vector fields on noncompact manifolds can blow up or exit the manifold in finite time. On compact manifolds, however, a finite subcover prevents finite-time escape.

#proposition("Compactness implies completeness")[
  Every smooth vector field $X$ on a compact smooth manifold $M$ (without boundary) is complete.
] <dg-prop-compact-complete>

#proof[
  By @dg-thm-local-flow, each $p in M$ has an open neighborhood $U_p$ and $epsilon_p > 0$ such that every integral curve starting in $U_p$ exists on $(-epsilon_p, epsilon_p)$. Because $M$ is compact, finitely many neighborhoods $U_(p_1), ..., U_(p_m)$ cover $M$; put $epsilon = min(epsilon_(p_1), ..., epsilon_(p_m)) > 0$. For any maximal integral curve $gamma : (a, b) -> M$, if $b < oo$ we may pick $t_0 in (b - epsilon / 2, b)$; since $gamma(t_0) in U_(p_j)$ for some $j$, the local flow extends $gamma$ uniquely onto $(t_0 - epsilon, t_0 + epsilon)$ which exceeds $b$, contradicting maximality. Similarly $a = -oo$.
]

#example("Complete and incomplete vector fields")[
  + On $RR$, $X = partial_x$ has global flow $Phi_t (x) = x + t$ for all $t in RR$, so $X$ is complete.
  + On $RR$, $Y = x^2 partial_x$ solves $dot(x) = x^2$ with solution $x(t) = x_0 / (1 - t x_0)$; for $x_0 > 0$ it escapes to $+oo$ at $t = 1 / x_0$, so $Y$ is incomplete despite being smooth everywhere.
  + Even a bounded, constant-speed vector field can be incomplete on a noncompact manifold: on the open interval $(0, 1)$, $Z = partial_x$ has flow $Phi_t (x_0) = x_0 + t$, which exits $(0, 1)$ at $t = 1 - x_0$.
] <dg-ex-flows>

== Lie derivatives and Cartan's formula <dg-ch06-sec-lie>

Along a local flow $Phi_t$ of $X$, each map $Phi_t$ is a diffeomorphism from a neighborhood of $p$ onto a neighborhood of $Phi_t (p)$. Consequently, $Phi_t$ pulls back *covariant* tensors via $(Phi_t^* alpha)_p$ and pushes *contravariant* vectors back via $(d Phi_(-t))_(Phi_t (p))$---so for every tensor field $T$, $(Phi_t^* T)_p$ lies in the *fixed* fiber $(T^r_s M)_p$, allowing differentiation in $t$ with zero extra structure.

#definition("Lie derivative")[
  For a smooth tensor field $T$ and a local flow $Phi_t$ of $X in frak(X)(M)$, the *Lie derivative* of $T$ along $X$ is
  $
    cal(L)_X T = (dif / (dif t))|_(t=0) (Phi_t^* T).
  $
  On a $k$-form $omega in Omega^k (M)$, define the *interior product* (or *contraction*) $i_X omega in Omega^(k-1)(M)$ by
  $
    (i_X omega)(Y_1, ..., Y_(k-1)) = omega(X, Y_1, ..., Y_(k-1)) quad (k >= 1),
  $
  with $i_X f = 0$ on $0$-forms.
] <dg-def-lie-derivative>

On a $0$-form $f$, $(Phi_t^* f)(p) = f(Phi_t (p))$, so $cal(L)_X f = X(f)$. On a vector field $Y$, $(Phi_t^* Y)_p = (dif Phi_(-t))_(Phi_t (p))(Y_(Phi_t (p)))$, and differentiating at $t = 0$ recovers the Lie bracket from @dg-def-lie-bracket!

#proposition("Lie derivative of a vector field equals the Lie bracket")[
  For any smooth vector fields $X, Y in frak(X)(M)$, $cal(L)_X Y = [X, Y]$.
] <dg-prop-lie-deriv-bracket>

*Proof strategy.* Apply Hadamard's lemma $f(Phi_t (q)) = f(q) + t g_t (q)$ (with $g_0 = X f$) inside $(Phi_t^* Y)_p (f) = Y_(Phi_t (p)) (f compose Phi_(-t))$ and differentiate at $t = 0$.

#proof[
  Let $f in C^oo (M)$ and fix $p in M$. Define $h(t, q) = f(Phi_t (q))$; by the fundamental theorem of calculus on $[0, 1]$, $f(Phi_t (q)) = f(q) + t g_t (q)$ where $g_t (q) = integral_0^1 (X f)(Phi_(s t)(q)) dif s$ is smooth and satisfies $g_0 (q) = (X f)(q)$. Now evaluate $(Phi_t^* Y)_p (f)$:
  $
    (Phi_t^* Y)_p (f) &= Y_(Phi_t (p)) (f compose Phi_(-t)) = Y_(Phi_t (p)) (f - t g_(-t)) \
      &= (Y f)(Phi_t (p)) - t (Y g_(-t))(Phi_t (p)).
  $
  Differentiating in $t$ at $t = 0$ gives $X_p (Y f) - (Y g_0)(p) = X_p (Y f) - Y_p (X f) = [X, Y]_p (f)$.
]

#example("Non-commuting flows and the Lie bracket")[
  On $RR^2$, take $X = partial_x$ (with flow $Phi_t (x, y) = (x + t, y)$) and $Y = x partial_y$ (a shear). Since $dif Phi_(-t) = I$, pulling $Y$ back from $(x + t, y)$ to $(x, y)$ gives
  $
    (Phi_t^* Y)_((x, y)) = (x + t) partial_y,
  $
  whose $t$-derivative at $t = 0$ is $cal(L)_X Y = partial_y$, matching $[partial_x, x partial_y] = partial_y != 0$ from @dg-ex-lie-bracket.
] <dg-ex-lie-deriv-bracket>

On differential forms, the Lie derivative satisfies *Cartan's magic formula*, relating flow differentiation to $dif$ and contraction $i_X$.

#theorem("Cartan's homotopy formula")[
  For every smooth vector field $X in frak(X)(M)$ and every smooth differential form $omega in Omega^k (M)$,
  $
    cal(L)_X omega = dif(i_X omega) + i_X (dif omega).
  $
] <dg-thm-cartan>

*Proof strategy.* Verify directly that both $cal(L)_X$ and $dif compose i_X + i_X compose dif$ are degree-$0$ derivations on the graded algebra $Omega^bullet (M)$ (using graded Leibniz rules for $dif$ and $i_X$). Since forms are locally built from smooth functions and coordinate differentials $dif x^j$, checking agreement on $f$ and $dif x^j$ proves the formula globally.

#proof[
  For $alpha in Omega^p (M)$ and $beta in Omega^q (M)$, differentiating $Phi_t^* (alpha and beta) = Phi_t^* alpha and Phi_t^* beta$ at $t = 0$ gives the product rule
  $
    cal(L)_X (alpha and beta) = (cal(L)_X alpha) and beta + alpha and (cal(L)_X beta).
  $
  On the right-hand side, $i_X$ is an antiderivation ($i_X (alpha and beta) = (i_X alpha) and beta + (-1)^p alpha and (i_X beta)$) and $dif$ is an antiderivation (@dg-thm-exterior-calculus), so their anticommutator $D = dif compose i_X + i_X compose dif$ is a degree-$0$ derivation:
  $
    D(alpha and beta) = D(alpha) and beta + alpha and D(beta),
  $
  with all $(-1)^p$ cross terms cancelling. On a function $f in C^oo (M)$, $i_X f = 0$, so $D(f) = i_X (dif f) = dif f(X) = X(f) = cal(L)_X f$. On a coordinate $1$-form $dif x^j$, $dif(dif x^j) = 0$, so $D(dif x^j) = dif(i_X dif x^j) = dif(X^j)$, while commuting $dif$ with $(dif / (dif t))|_(t=0)$ in $Phi_t^* dif x^j = dif(x^j compose Phi_t)$ gives $cal(L)_X dif x^j = dif((dif / (dif t))|_(t=0) (x^j compose Phi_t)) = dif(X^j)$. Because every form is locally a sum of wedge products of functions and $dif x^j$, the two derivations coincide everywhere.
]

#corollary("Closed forms are invariant up to exact terms")[
  If $dif omega = 0$, then $cal(L)_X omega = dif(i_X omega)$. In particular, the infinitesimal change of a closed form along any flow is exact.
] <dg-cor-cartan-closed>

#proof[
  Substitute $dif omega = 0$ into @dg-thm-cartan.
]

#example("Lie derivative of a volume form and divergence")[
  On $RR^2$ with standard area form $mu = dif x and dif y$ and smooth vector field $X = P partial_x + Q partial_y$, Cartan's homotopy formula (@dg-thm-cartan) computes $cal(L)_X mu$ effortlessly without solving the flow. Because $dif mu = 0$ and $i_X mu = P dif y - Q dif x$,
  $
    cal(L)_X mu = dif(i_X mu) = dif(P dif y - Q dif x) = (partial_x P + partial_y Q) dif x and dif y = (op("div") X) mu.
  $
  In particular, a flow preserves Euclidean area ($cal(L)_X mu = 0$) if and only if $op("div") X = 0$, explaining Liouville's theorem geometrically.
] <dg-ex-lie-deriv-divergence>

When the local flow of $X$ consists of *isometries* of a Riemannian manifold $(M, g)$---meaning $Phi_t^* g = g$ wherever defined---the infinitesimal condition is $cal(L)_X g = 0$.

#definition("Killing vector field")[
  A smooth vector field $X$ on a Riemannian manifold $(M, g)$ is a *Killing field* if $cal(L)_X g = 0$, equivalently if its local flow consists of isometries:
  $
    X "is Killing" &<=> cal(L)_X g = 0 \
      &<=> forall p in M, forall t "in the flow domain at" p, quad (Phi_t^* g)_p = g_p.
  $
  In local coordinates, differentiating $Phi_t^* g$ yields
  $
    (cal(L)_X g)_(i j) = sum_k X^k partial_k g_(i j) + sum_k (g_(k j) partial_i X^k + g_(i k) partial_j X^k) = 0.
  $
] <dg-def-killing>

Using the Levi-Civita connection $nabla$ (@dg-thm-levi-civita), differentiating $Phi_t^* (g(Y, Z)) = (Phi_t^* g)(Phi_t^* Y, Phi_t^* Z)$ at $t = 0$ together with @dg-prop-lie-deriv-bracket gives
$ X(g(Y, Z)) = (cal(L)_X g)(Y, Z) + g([X, Y], Z) + g(Y, [X, Z]). $
Substituting metric compatibility $X(g(Y, Z)) = g(nabla_X Y, Z) + g(Y, nabla_X Z)$ and torsion-freeness $nabla_X Y - [X, Y] = nabla_Y X$ cancels the $nabla_X$ terms and yields the Killing identity
$ (cal(L)_X g)(Y, Z) = g(nabla_Y X, Z) + g(Y, nabla_Z X). $
Thus $X$ is Killing if and only if $Y |-> nabla_Y X$ is skew-symmetric with respect to $g$---which immediately produces a conserved quantity along every geodesic.

#proposition("Killing-field first integral")[
  Let $X$ be a Killing field on $(M, g)$ and let $gamma$ be an affinely parametrized geodesic with velocity $T = dot(gamma)$. Then $g(X, T)$ is constant along $gamma$:
  $
    (dif / (dif t)) g(X, T) = 0.
  $
] <dg-prop-killing-first-integral>

#proof[
  Using metric compatibility of the Levi-Civita connection and the geodesic equation $nabla_T T = 0$,
  $
    (dif / (dif t)) g(X, T) = g(nabla_T X, T) + g(X, nabla_T T) = 1 / 2 (cal(L)_X g)(T, T) = 0,
  $
  because $cal(L)_X g = 0$. Thus each infinitesimal isometry (a Killing field) yields a conserved momentum along geodesics.
]

#example("Killing fields on R^2 and the hyperbolic plane")[
  + On $(RR^2, dif x^2 + dif y^2)$, translations $partial_x, partial_y$ and the rotation field $X = -y partial_x + x partial_y$ satisfy $cal(L)_X g = 0$; along any straight-line geodesic $gamma(t) = p_0 + t v$, $g(X, dot(gamma)) = x_0 v_y - y_0 v_x$ is the conserved angular momentum.
  + On the upper half-plane $(HH^2, (dif x^2 + dif y^2) / y^2)$, both $X_1 = partial_x$ (horizontal translation) and $X_2 = x partial_x + y partial_y$ (scaling $(x, y) |-> (e^t x, e^t y)$) preserve $g$: $(e^t dif x)^2 + (e^t dif y)^2$ divided by $(e^t y)^2$ equals $(dif x^2 + dif y^2) / y^2$. Hence along every hyperbolic semicircle geodesic (@dg-ex-hyperbolic-geodesics), $dot(x) / y^2$ is constant.
] <dg-ex-killing-fields>

== Smooth actions <dg-ch06-sec-actions>

#recall("Lie-group exponential and adjoint action")[
  From Chapter 2 (@co4-u6-thm-exp-core and @co4-u6-prop-adjoint-bracket), each element $xi in op("Lie")(G) = T_e G$ generates a one-parameter subgroup $t |-> exp(t xi)$, and conjugation satisfies $exp(t xi) exp(s eta) exp(-t xi) = exp(s op("Ad")_(exp(t xi)) eta)$ with $(dif / (dif t))|_(t=0) op("Ad")_(exp(t xi)) eta = [xi, eta]$.
]

#definition("Smooth group action and fundamental vector fields")[
  A smooth *left action* of a Lie group $G$ on a manifold $M$ is a smooth map $G times M -> M$, $(g, p) |-> g dot p$, satisfying the identity and associativity laws:
  $
    forall p in M, &quad e dot p = p, \
    forall g, h in G, forall p in M, &quad (g h) dot p = g dot (h dot p).
  $
  For each $xi in op("Lie")(G)$, the *fundamental vector field* $xi_M in frak(X)(M)$ is the infinitesimal generator of the flow $Phi_t (p) = exp(t xi) dot p$:
  $
    xi_M (p) = (dif / (dif t))|_(t=0) (exp(t xi) dot p).
  $
] <dg-def-smooth-action>

Watch the sign of the Lie bracket of fundamental vector fields: because the flow $Phi_t$ of $xi_M$ acts on the *left*, pushing forward $eta_M$ by $Phi_t$ conjugates in reverse relative to right-action conventions and produces a Lie-algebra *anti-homomorphism*.

#proposition("Bracket of fundamental vector fields")[
  For a smooth left action of $G$ on $M$ and any $xi, eta in op("Lie")(G)$,
  $
    [xi_M, eta_M] = -[xi, eta]_M.
  $
] <dg-prop-action-bracket>

*Proof strategy.* Compute the pushforward $(Phi_t)_* eta_M (p)$ along the flow $Phi_t (q) = exp(t xi) dot q$ using the group action law and naturality of $exp$ under conjugation (@co4-u6-thm-exp-core), then differentiate at $t = 0$ via @dg-prop-lie-deriv-bracket and @co4-u6-prop-adjoint-bracket.

#proof[
  Let $Phi_t (p) = exp(t xi) dot p$ be the global flow of $xi_M$. Because $(Phi_t)_* eta_M = (Phi_(-t))^* eta_M$, @dg-prop-lie-deriv-bracket gives
  $
    (dif / (dif t))|_(t=0) (Phi_t)_* eta_M = -cal(L)_(xi_M) eta_M = -[xi_M, eta_M].
  $
  On the other hand, writing $q = exp(-t xi) dot p$ (so $Phi_t (q) = p$), the left-action composition law gives
  $
    ((Phi_t)_* eta_M)(p) &= (dif Phi_t)_q (eta_M (q)) = (dif / (dif s))|_(s=0) exp(t xi) exp(s eta) exp(-t xi) dot p \
      &= (dif / (dif s))|_(s=0) exp(s op("Ad")_(exp(t xi)) eta) dot p = (op("Ad")_(exp(t xi)) eta)_M (p).
  $
  Differentiating at $t = 0$ using @co4-u6-prop-adjoint-bracket yields $(op("ad")_xi eta)_M = [xi, eta]_M$. Equating both derivatives gives $-[xi_M, eta_M] = [xi, eta]_M$, hence $[xi_M, eta_M] = -[xi, eta]_M$. In particular, for a matrix Lie group acting linearly on $RR^n$ (or on an invariant submanifold such as $S^2 subset.eq RR^3$), each fundamental field $X_A (p) = A p$ has constant Jacobian $(D X_A)_p = A$, so the coordinate Lie bracket computes directly as
  $
    [X_A, X_B](p) &= (D X_B)_p (X_A (p)) - (D X_A)_p (X_B (p)) \
      &= B A p - A B p = -[A, B] p = -X_([A, B]) (p),
  $
  reconciling the left-action convention, matrix Lie bracket $[A, B] = A B - B A$, and vector-field bracket.
]

#example("Rotations of the sphere")[
  The rotation group $op("SO")(3)$ acts smoothly on $S^2$ by matrix multiplication.
  For the infinitesimal rotation about the $z$-axis ($A = L_3$),
  $
    X_(x, y, z) = (-y, x, 0).
  $
  Its flow is $Phi_t (x, y, z) = (x cos t - y sin t, x sin t + y cos t, z)$.
  Together with the $x$- and $y$-rotation generators $X_(L_1) (x, y, z) = (0, -z, y)$ and $X_(L_2) (x, y, z) = (z, 0, -x)$ from @co4-u6-prop-su2-so3 (where $[L_1, L_2] = L_3$), we verify the sign in @dg-prop-action-bracket directly on $S^2$:
  $
    [X_(L_1), X_(L_2)](p) = (L_2 L_1 - L_1 L_2) p = -L_3 p = (y, -x, 0) = -X_([L_1, L_2]) (p).
  $
  The round metric is rotation-invariant, so $X$ is a Killing field; every orbit is a latitude circle (with the north and south poles fixed). Along any great-circle geodesic, @dg-prop-killing-first-integral makes $g(X, dot(gamma))$ the conserved angular momentum about the $z$-axis.
] <dg-ex-rotations>

When a *compact* Lie group acts smoothly on $M$, we can average any Riemannian metric over $G$ to manufacture a $G$-invariant metric---showing that compact symmetry groups always preserve a compatible geometry.

#proposition("Averaging an invariant metric")[
  If a compact Lie group $G$ acts smoothly on $M$, then $M$ admits a
  $G$-invariant Riemannian metric.
] <dg-prop-average-metric>

*Proof strategy.* Choose any base Riemannian metric via @dg-ch01-prop-global-metric, average its pullbacks by group elements against normalized Haar measure on compact $G$, and check smoothness, positivity, and left-invariance from the change-of-variables invariance of Haar integration.

#proof-sketch[
  By @dg-ch01-prop-global-metric, choose any Riemannian metric $g$ on $M$, and average its pullbacks over $G$ with respect to normalized bi-invariant Haar measure $dif a$ ($integral_G dif a = 1$):
  $
    macron(g)_p (v, w) = integral_G g_(a dot p)((dif a)_p v, (dif a)_p w) dif a.
  $
  Smoothness of $(a, p) |-> a dot p$ and compactness of $G$ allow differentiation under the integral sign in $p$, positive definiteness holds because every integrand is strictly positive definite for nonzero $v$, and right-invariance of Haar measure makes $macron(g)$ $G$-invariant: pulling back the integrand $a^* g$ by $b$ gives $(a b)^* g$, and the change of variables $a |-> a b$ preserves Haar measure. Existence and bi-invariance of Haar measure on compact Lie groups via a bi-invariant volume form are proved in Lee, *Introduction to Smooth Manifolds*, Ch. 21.
]

#example("Why compactness of G is necessary for invariant metrics")[
  Let the noncompact Lie group $G = (RR, +)$ act smoothly on $M = RR$ by dilations $t dot x = e^t x$. Any $G$-invariant metric $macron(g)$ at $p = 0$ would satisfy $macron(g)_0 (e^t v, e^t v) = macron(g)_0 (v, v)$ for all $t in RR$, forcing $e^(2 t) macron(g)_0 (v, v) = macron(g)_0 (v, v)$ and hence $macron(g)_0 (v, v) = 0$ for all $v$, contradicting positive definiteness.
] <dg-ex-noncompact-action>

Flows, Lie derivatives, and group actions bring geometry back to the differential structure alone: vector fields integrate to local diffeomorphisms (globally when $M$ is compact), $cal(L)_X$ differentiates arbitrary tensor fields without a connection, Cartan's formula links Lie derivatives of forms to $dif$ and contraction, and Killing fields turn continuous symmetries into geodesic conservation laws.

#key-idea[
  The *Lie derivative* $cal(L)_X T = (dif / (dif t))|_(t=0) (Phi_t^* T)$ differentiates any tensor field along the local flow of $X$ without needing a metric or connection, satisfying $cal(L)_X Y = [X, Y]$ and *Cartan's homotopy formula* $cal(L)_X omega = dif(i_X omega) + i_X (dif omega)$ on forms. For Killing fields ($cal(L)_X g = 0$), $g(X, dot(gamma))$ is conserved along geodesics; compact group actions always admit invariant metrics by averaging. Next, Chapter 8 applies Cartan's homotopy idea globally to build *de Rham cohomology*.
]

== Exercises <dg-ch06-sec-exercises>

#exercise("A Lie derivative computation")[
  On $RR^2$, let $X = x partial_x - y partial_y$ and $omega = dif x and dif y$. Compute $cal(L)_X omega$ in two ways:
  from the local flow and from Cartan's formula. Is the area form invariant?
] <dg-exer-lie>

#exercise("Flow of a radial field")[
  Solve the flow equation for $X = r partial_r$ on $RR^2 without {0}$ in polar coordinates.
  Determine its maximal time domain, decide whether $X$ is complete, and compute
  $cal(L)_X (dif r and dif theta)$.
] <dg-exer-radial-flow>

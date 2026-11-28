#import "/notes/common/template.typ": (
  definition, example, exercise, key-idea, lemma, prerequisites, proof,
  proof-sketch, recall, reference-note, remark, theorem,
)
#import "/notes/common/references.typ": part-ref
#import "/notes/common/tables.typ": data-table, guide-table

#let make-guide = guide-table
#let reading-guide(rows) = make-guide(
  rows,
  columns: (1.1fr, 1.95fr, 1.25fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Regular and Singular Perturbations <am15-u3-chapter>

Suppose we try to approximate the roots of the quadratic equation $epsilon x^2 + x - 1 = 0$ for tiny $epsilon > 0$ by setting $epsilon = 0$ first and expanding $x(epsilon) = x_0 + epsilon x_1 + dots.c$. Setting $epsilon = 0$ collapses the quadratic to $x_0 - 1 = 0$, predicting a single root $x_0 = 1$, even though for every $epsilon > 0$ a quadratic polynomial has *two* distinct roots. Where did the second root vanish, and why can no integer power series in $epsilon$ around $x_0$ ever capture it?

The exact same two-faced behavior strikes differential equations. Setting $epsilon = 0$ in $epsilon y'(t) + y(t) = 0$ ($y(0) = 1$) drops the derivative entirely, making it impossible to satisfy $y(0) = 1$. Even when $epsilon$ does not multiply the highest derivative---as in the weakly nonlinear oscillator $u'' + u + epsilon u^3 = 0$---a naive power series generates a growing term $-(3/8) epsilon t sin t$ that wrecks the approximation as soon as $t$ reaches $O(epsilon^(-1))$. Diagnosing when a regular expansion succeeds, finding hidden scales when it fails, and turning small equation defects into rigorous error bounds are the three pillars of perturbation theory.

#prerequisites[
  - *Formal Part XV Core:* Asymptotic scales, Poincar#("\u{00E9}") expansions, and uniform $O_K$ remainders (@am15-u1-def-scale, @am15-u1-def-poincare, @am15-u1-def-uniform-order, @am15-u1-lem-error-bound).
  - *Formal Part VI Core:* Multivariable Fr#("\u{00E9}")chet derivatives and the Implicit Function Theorem (#part-ref(<ra-u03-def-frechet>, [Part VI, Chapter 3]), #part-ref(<ra-u03-thm-ift>, [Implicit Function Theorem])); Hilbert spaces, orthogonal complements, and adjoints (#part-ref(<co4-u4-sec-hilbert>, [Part VI, Chapter 8]), #part-ref(<co4-u4-thm-projection>, [orthogonal projection]), #part-ref(<co4-u4-def-adjoint>, [Hilbert-space adjoint])).
  - *Formal Part VIII Core:* ODE local well-posedness, Gr#("\u{00F6}")nwall's inequality, and smooth parameter dependence (#part-ref(<de-ode-wellposed>, [Part VIII, Chapter 1]), #part-ref(<de-ode-gronwall>, [Gr#("\u{00F6}")nwall's inequality]), #part-ref(<de-ode-thm-smooth-dependence>, [smooth parameter dependence])), plus weak PDE spaces noted for PDE residuals (#part-ref(<de-pde-weak>, [Part VIII, Chapter 4])).
  - *Informal intuition (for motivation only):* Informal root-tracking and spring-oscillation intuition motivate scaling choices and never substitute for stability estimates.
]

#reading-guide((
  ([Regular perturbation and coefficient recursion], [Bender--Orszag [1, Ch. 7]; Holmes [2]], [@am15-u3-sec-regular]),
  ([Singular limits and dominant balance], [Bender--Orszag [1, Ch. 7]; Kevorkian--Cole [3]], [@am15-u3-sec-singular]),
  ([Resonance and Fredholm solvability], [Holmes [2]; Kevorkian--Cole [3]], [@am15-u3-sec-solvability]),
  ([Residuals, Gr#("\u{00F6}")nwall stability, and error bounds], [Kevorkian--Cole [3]; Part VIII ODEs], [@am15-u3-sec-residual]),
))

== Regular perturbations and algebraic failure <am15-u3-sec-regular>

Before developing general differential-equation expansions, resolve the opening quadratic puzzle completely. The exact quadratic formula exposes why one root is regular at $epsilon = 0$ while the second escapes to infinity like $-1/epsilon$.

#example("A quadratic root escaping to infinity")[
  For $epsilon > 0$, solve $epsilon x^2 + x - 1 = 0$. Setting $epsilon = 0$ yields $x - 1 = 0$, so $x_0 = 1$. Trying a power-series ansatz $x(epsilon) = 1 + epsilon x_1 + epsilon^2 x_2 + dots.c$ gives
  $
    epsilon(1 + 2 epsilon x_1 + dots.c) + (1 + epsilon x_1 + epsilon^2 x_2 + dots.c) - 1 = 0.
  $
  Equating coefficients of $epsilon^1$ and $epsilon^2$ gives $1 + x_1 = 0$ and $2 x_1 + x_2 = 0$, hence $x_+(epsilon) = 1 - epsilon + 2 epsilon^2 + O(epsilon^3)$. Indeed, expanding the positive branch of the quadratic formula $(-1 + sqrt(1 + 4 epsilon))/(2 epsilon)$ confirms this series.

  To recover the *second* root, rescale $x = epsilon^(-alpha) X$ ($alpha > 0$) so the leading $epsilon x^2$ term grows enough to balance $x$:
  $ epsilon^(1 - 2 alpha) X^2 + epsilon^(-alpha) X - 1 = 0. $
  Balancing the two dominant exponents $1 - 2 alpha = -alpha$ forces $alpha = 1$ (notice the constant $-1$ is then subdominant of size $O(1)$ compared to $O(epsilon^(-1))$). Multiplying through by $epsilon$ gives $X^2 + X - epsilon = 0$. Setting $X = X_0 + epsilon X_1 + epsilon^2 X_2 + dots.c$ gives $X_0(X_0 + 1) = 0$: the root $X_0 = 0$ returns to the $O(1)$ regular scale, while $X_0 = -1$ produces $(2 X_0 + 1) X_1 - 1 = 0 => X_1 = -1$ and $-X_2 + X_1^2 = 0 => X_2 = 1$, hence
  $
    x_-(epsilon) = -epsilon^(-1) - 1 + epsilon + O(epsilon^2),
  $
  which agrees with $(-1 - sqrt(1 + 4 epsilon))/(2 epsilon)$.
] <am15-u3-ex-quadratic-root>

A similar surprise occurs in $epsilon x^2 - 1 = 0$: no integer power of $epsilon$ recovers either root $plus.minus epsilon^(-1/2)$, because dominant balance selects the fractional exponent $alpha = 1/2$. These finite-dimensional examples clarify exactly what distinguishes a *regular* perturbation from a *singular* one.

#definition("Regular perturbation problem and expansion")[
  Consider a family of equations $F[y, epsilon] = 0$ (algebraic or differential with side conditions) depending on a small parameter $epsilon -> 0^+$ on a specified domain $D$. The problem is a *regular perturbation* on $D$ if the unperturbed problem $F[y_0, 0] = 0$ retains the full differential order and all boundary or initial conditions, possesses a unique solution $y_0$, and the exact solution $y(dot, epsilon)$ converges uniformly to $y_0$ on $D$ and admits a uniform Poincar#("\u{00E9}") expansion
  $
    y(t, epsilon) tilde.op sum_(n=0)^infinity phi_n (epsilon) y_n (t) quad "uniformly on" D
  $
  (with $phi_0 = 1$, most commonly in the integer power scale $phi_n (epsilon) = epsilon^n$):
  $
    &lim_(epsilon -> 0^+) sup_(t in D) |y(t, epsilon) - y_0 (t)| = 0, \
    &"and" quad forall N >= 0, forall delta > 0, exists epsilon_0 > 0, forall epsilon in (0, epsilon_0), \
    &quad forall t in D, quad lr(|y(t, epsilon) - sum_(n=0)^N phi_n (epsilon) y_n (t)|) <= delta |phi_N (epsilon)|.
  $
] <am15-u3-def-regular>

Notice the two distinct halves of @am15-u3-def-regular: formally matching powers of $epsilon$ yields candidate coefficient equations, while calling the expansion valid on $D$ requires a *remainder or stability theorem* controlling $y - sum_(n=0)^N epsilon^n y_n$ uniformly on $D$.

#remark("Regular coefficient recursion")[
  For a smooth operator equation $F[y, epsilon] = 0$ with $F[y_0, 0] = 0$, differentiating along a candidate expansion $y = y_0 + epsilon y_1 + dots.c$ invokes the Fr#("\u{00E9}")chet derivative $L = D_y F[y_0, 0]$ (#part-ref(<ra-u03-def-frechet>, [Part VI, Chapter 3])). At each order $n >= 1$, matching powers of $epsilon$ produces a linear inhomogeneous equation with the *same* linearized operator $L$:
  $ L y_n = -R_(n)(y_0, dots, y_(n-1)), $
  with side conditions included in the operator or its domain. For a smooth map between Banach spaces, if $L$ is a bounded isomorphism from the solution space to the residual space, the implicit function theorem yields a smooth local solution branch, whose Taylor coefficients obey this recursion. Failure of invertibility only removes this sufficient argument: for instance, $F(y, epsilon) = (y - epsilon)^3$ has $D_y F(0, 0) = 0$ and the exact branch $y = epsilon$.
] <am15-u3-rem-coefficient-recursion>

On an ODE initial-value problem over a fixed bounded interval, smooth parameter dependence (#part-ref(<de-ode-thm-smooth-dependence>, [Part VIII, Chapter 1])) guarantees a regular expansion; occasionally an exact formula proves uniform validity even on the entire half-line $[0, infinity)$.

#example("A regular Riccati perturbation with an exact remainder")[
  Consider the initial-value problem
  $
    y' = -y + epsilon y^2, quad y(0) = 1, quad t in [0, infinity), quad 0 <= epsilon <= 1/2.
  $
  Inserting $y = y_0 + epsilon y_1 + dots.c$ yields at $O(1)$ the unperturbed problem $y'_0 = -y_0$, $y_0(0) = 1$, so $y_0(t) = e^(-t)$. At $O(epsilon)$, matching coefficients gives the forced linear equation
  $ y'_1 + y_1 = y_0^2 = e^(-2 t), quad y_1(0) = 0. $
  Multiplying by the integrating factor $e^t$ gives $(e^t y_1)' = e^(-t)$, so $y_1(t) = e^(-t)(1 - e^(-t))$.

  Because the Riccati equation is Bernoulli, substituting $z = 1/y$ transforms it into the linear ODE $z' = z - epsilon$ with $z(0) = 1$, whose exact solution is $z(t) = (1 - epsilon) e^t + epsilon$. Inverting back gives
  $
    y(t, epsilon) = frac(e^(-t), 1 - epsilon(1 - e^(-t))).
  $
  Using the finite geometric identity $(1 - r)^(-1) = 1 + r + r^2/(1 - r)$ with $r = epsilon(1 - e^(-t))$ yields $y = y_0 + epsilon y_1 + R_1$, where
  $
    R_1(t, epsilon) = frac(epsilon^2 e^(-t) (1 - e^(-t))^2, 1 - epsilon(1 - e^(-t))).
  $
  For all $t >= 0$ and $0 <= epsilon <= 1/2$, we have $0 <= 1 - e^(-t) < 1$ and $e^(-t) <= 1$, so the denominator stays at least $1/2$ and
  $ sup_(t >= 0) |R_1(t, epsilon)| <= 2 epsilon^2. $
  Thus $y_0 + epsilon y_1$ achieves an explicit uniform $O(epsilon^2)$ error across the entire unbounded interval $[0, infinity)$.
] <am15-u3-ex-riccati>

In @am15-u3-ex-riccati, substituting the truncation $y_"app" = y_0 + epsilon y_1$ directly into the differential equation produces the equation defect
$ r = y'_("app") - (-y_"app" + epsilon y_"app"^2) = -2 epsilon^2 y_0 y_1 - epsilon^3 y_1^2, $
which is also $O(epsilon^2)$ uniformly on $[0, infinity)$. Unlike the exact formula above, however, computing a small defect $r$ for a general nonlinear ODE never by itself bounds $y - y_"app"$ without a stability theorem such as @am15-u3-thm-residual.

== Singular limits and dominant balance <am15-u3-sec-singular>

When setting $epsilon = 0$ changes the algebraic degree, lowers the differential order, or eliminates a side condition, the problem is structurally *singular*. This may rule out a uniform power series for a particular branch, but not for every branch or all choices of data. For example, $epsilon y' + y = 1$ with $y(0) = 1$ loses its derivative at $epsilon = 0$ yet has the exact solution $y equiv 1$; the initial datum is already compatible with the reduced equation.

#definition("Singular perturbation and distinguished limit")[
  A perturbation problem $F[y, epsilon] = 0$ is *singular* on a domain $D$ if the unperturbed equation $F[y_0, 0] = 0$ drops an algebraic degree, differential order, or side condition, or if the true solution fails to converge uniformly on $D$ to a specified reduced solution $y_0$. The latter condition means
  $
    exists delta_0 > 0, forall epsilon_0 > 0, exists epsilon in (0, epsilon_0), \
    exists t in D, quad |y(t, epsilon) - y_0 (t)| >= delta_0.
  $
] <am15-u3-def-singular>

How do we discover the missing scale when a singular perturbation breaks down? Just as we rescaled $x = epsilon^(-alpha) X$ in @am15-u3-ex-quadratic-root, we introduce a stretched coordinate $t = epsilon^alpha tau$ (or $x = epsilon^alpha X$) and search for *distinguished limits* where the dropped term returns at the same asymptotic order as at least one surviving term.

#definition("Distinguished limit")[
  A *distinguished limit* of a parameterized equation is a joint power-law rescaling of dependent and independent variables in $epsilon$ under which the equation becomes $T_1 (epsilon) + dots.c + T_m (epsilon) = 0$. For each retained nonzero term, write $T_k (epsilon) = epsilon^(gamma_k) (T_(k,0) + o(1))$ at fixed rescaled variables, with a leading profile $T_(k,0)$ not identically zero. A dominant balance occurs when two or more terms share the smallest exponent $gamma_0$:
  $
    exists gamma_0 in RR, quad &(exists i, j in {1, dots, m}, thin i != j and gamma_i = gamma_j = gamma_0) \
    &and (forall k in {1, dots, m}, quad gamma_k >= gamma_0),
  $
  equivalently, $gamma_0 = min_(1 <= k <= m) gamma_k$ is attained by at least two distinct terms and every term satisfies $T_k (epsilon) = O(epsilon^(gamma_0))$.
] <am15-u3-def-distinguished>

Testing all candidate exponents $alpha$ in a differential equation shows how sharply a distinguished limit singles out the unique boundary-layer width.

#example("A first-order boundary layer")[
  For $epsilon > 0$, solve the initial-value problem
  $
    epsilon y'(t) + y(t) = 0, quad y(0) = 1, quad t >= 0.
  $
  The exact solution is $y(t, epsilon) = e^(-t/epsilon)$. At every fixed $t > 0$, $y(t, epsilon) -> 0$ as $epsilon -> 0^+$, yet at $t = 0$ we always have $y(0, epsilon) = 1$. Setting $epsilon = 0$ gives the outer equation $y_0 = 0$, which satisfies the differential equation away from $t = 0$ but cannot satisfy $y(0) = 1$: convergence is pointwise on $(0, infinity)$ and fails uniformly on $[0, infinity)$ because $sup_(t >= 0) |e^(-t/epsilon) - 0| = 1$.

  To restore the dropped derivative, rescale $t = epsilon^alpha tau$ and write $Y(tau) = y(epsilon^alpha tau)$, giving
  $ epsilon^(1 - alpha) Y'(tau) + Y(tau) = 0. $
  Three regimes appear as $epsilon -> 0^+$:
  + If $alpha < 1$, then $epsilon^(1 - alpha) -> 0$, so the derivative still disappears at leading order ($Y_0 = 0$) and $Y(0) = 1$ stays lost.
  + If $alpha > 1$, then multiplying by $epsilon^(alpha - 1)$ leaves $Y'_0(tau) = 0$, producing a constant $Y_0 equiv 1$ that never decays toward the outer value $0$.
  + Only the distinguished limit $alpha = 1$ ($tau = t/epsilon$) retains both $Y'(tau)$ and $Y(tau)$ at $O(1)$: $Y' + Y = 0$ with $Y(0) = 1$ gives $Y(tau) = e^(-tau)$, matching the outer limit $0$ as $tau -> +infinity$.
] <am15-u3-ex-boundary-layer>

Let us also check an equation with *two* distinct small-parameter scales, showing how dominant balance uncovers multiple asymptotic regimes systematically.

#example("Dominant balance in a cubic equation")[
  Consider $epsilon x^3 + x^2 - 1 = 0$ as $epsilon -> 0^+$. Test each pair of terms by setting $x = epsilon^alpha X$ and looking for a nonzero finite limit of $X$:
  + *Balance $x^2$ and $-1$ ($alpha = 0$):* The neglected term $epsilon x^3 = O(epsilon)$ is strictly smaller than $O(1)$. Solving $X^2 - 1 = 0$ and expanding regularly yields $x_1 = 1 - epsilon/2 + O(epsilon^2)$ and $x_2 = -1 - epsilon/2 + O(epsilon^2)$.
  + *Balance $epsilon x^3$ and $x^2$ ($alpha = -1$):* Setting $x = epsilon^(-1) X$ gives $epsilon^(-2)(X^3 + X^2 - epsilon^2) = 0$, so the constant term contributes only $O(epsilon^2)$ relative to $O(1)$. Solving $X^3 + X^2 = epsilon^2$ with $X = -1 + c epsilon^2 + dots.c$ yields $x_3 = -epsilon^(-1) + epsilon + O(epsilon^3)$.
  + *Inconsistent balance $epsilon x^3$ and $-1$ ($alpha = -1/3$):* Trying $x = epsilon^(-1/3) X$ balances $epsilon x^3$ and $-1$ at $O(1)$, yet the discarded middle term $x^2 = epsilon^(-2/3) X^2$ is strictly *larger* than $O(1)$, violating @am15-u3-def-distinguished. Only the first two balances are valid distinguished limits, accounting for all three roots.
] <am15-u3-ex-cubic-balance>

== Resonance, solvability, and secular breakdown <am15-u3-sec-solvability>

Even when $epsilon$ does *not* multiply the highest derivative and no boundary condition is lost, a regular expansion can still collapse over growing intervals when the forcing in a correction equation has a resonant component in the kernel of the adjoint linearized operator.

#recall("Hilbert-space inner product and adjoint")[
  In Part VI (#part-ref(<co4-u4-sec-hilbert>, [Chapter 8])), a Hilbert space $H$ carries an inner product $lr(chevron.l u, v chevron.r)$, a bounded operator $L : H_1 -> H_2$ has a unique adjoint $L^* : H_2 -> H_1$ satisfying $lr(chevron.l L u, w chevron.r) = lr(chevron.l u, L^* w chevron.r)$ (#part-ref(<co4-u4-def-adjoint>, [Hilbert-space adjoint])), and every closed subspace $M subset.eq H_2$ splits each vector uniquely as $x = y + z$ with $y in M$ and $z in M^perp$ (#part-ref(<co4-u4-thm-projection>, [orthogonal projection])).
]

On the $2 pi$-periodic oscillator operator $L v = v'' + v$, integration by parts immediately produces an exact algebraic obstruction to periodic solvability.

#lemma("Periodic solvability condition for the oscillator operator")[
  If a twice continuously differentiable $2 pi$-periodic function $v$ solves
  $ v'' + v = F(t) $
  for a continuous $2 pi$-periodic forcing $F$, then
  $
    integral_0^(2 pi) F(t) cos(t) dif t = 0 quad "and" quad integral_0^(2 pi) F(t) sin(t) dif t = 0.
  $
] <am15-u3-lem-periodic-solvability>

#proof[
  Multiply $v'' + v = F(t)$ by $cos(t)$ and integrate over $[0, 2 pi]$. Integrating by parts twice (#part-ref(<ra-u04-thm-integration-by-parts>, [Part VI, Chapter 4])) gives
  $
    integral_0^(2 pi) v''(t) cos(t) dif t = [v'(t) cos(t) + v(t) sin(t)]_0^(2 pi) - integral_0^(2 pi) v(t) cos(t) dif t.
  $
  Because $v, v', cos(t), sin(t)$ are $2 pi$-periodic, the boundary bracket vanishes identically, leaving $integral_0^(2 pi) (v'' + v) cos(t) dif t = 0$. Replacing $cos(t)$ by $sin(t)$ yields the second orthogonality condition.
]

More generally, in Hilbert spaces the obstruction in @am15-u3-lem-periodic-solvability is an instance of the closed-range Fredholm alternative.

#theorem("Fredholm solvability condition")[
  Let $L : H_1 -> H_2$ be a bounded Fredholm operator between Hilbert spaces (in particular, $op("im") L$ is closed). Then $op("im") L = (op("ker") L^*)^perp$, so $L u = f$ is solvable in $H_1$ if and only if $f$ is orthogonal to $op("ker") L^*$:
  $
    op("im") L &= (op("ker") L^*)^perp, \
    (exists u in H_1, quad L u = f) &<=> (forall w in op("ker") L^*, quad lr(chevron.l f, w chevron.r) = 0).
  $
  In the periodic oscillator example, use $L = d^2/(d t^2) + 1$ as an unbounded operator on $L^2([0, 2 pi])$ with domain $H^2_"per"([0, 2 pi])$, meaning $v$ and $v'$ have matching endpoint traces. Fourier modes diagonalize it with real eigenvalues $1 - k^2$ ($k in ZZ$), so it is self-adjoint and its range is closed, with orthogonal complement $op("span"){cos t, sin t}$. Equivalently, the bounded map from $H^2_"per"$ to $L^2$ has adjoint kernel equal to that same orthogonal complement. This recovers the two moments in @am15-u3-lem-periodic-solvability.
] <am15-u3-thm-fredholm-solvability>

#proof-sketch[
  For any bounded operator $L : H_1 -> H_2$, $(op("im") L)^perp = op("ker") L^*$ directly from $lr(chevron.l L u, w chevron.r) = lr(chevron.l u, L^* w chevron.r)$: $w$ is orthogonal to every $L u$ iff $L^* w = 0$. Taking orthogonal complements and using closedness of $op("im") L$ together with #part-ref(<co4-u4-thm-projection>, [the Hilbert-space projection decomposition]) gives
  $
    op("im") L = overline(op("im") L) = ((op("im") L)^perp)^perp = (op("ker") L^*)^perp.
  $
  Closedness of the range is part of the Fredholm hypothesis; the orthogonal-complement identity needs only this closedness, not finite-dimensional kernel or cokernel.
]

#example("Periodic forcing: solvable versus obstructed")[
  Test @am15-u3-lem-periodic-solvability on $v'' + v = F(t)$ with $2 pi$-periodic boundary conditions. For $F(t) = cos(2 t)$, both $cos(t)$ and $sin(t)$ moments vanish by orthogonality, and $v(t) = -(1/3) cos(2 t)$ gives a smooth $2 pi$-periodic solution (unique up to adding any kernel element $c_1 cos t + c_2 sin t$). For $F(t) = cos(t)$, however,
  $
    integral_0^(2 pi) cos^2(t) dif t = pi != 0,
  $
  so no $2 pi$-periodic solution exists; the general solution $(t/2) sin(t) + c_1 cos t + c_2 sin t$ grows unboundedly with $t$.
] <am15-u3-ex-solvability-check>

If we ignore the orthogonality condition of @am15-u3-lem-periodic-solvability and solve an initial-value problem on $[0, infinity)$ instead of requiring periodicity, the resonant forcing generates a linearly growing term---a *secular term*---that destroys uniformity on long time intervals.

#example("A resonant correction develops a secular term")[
  Consider the weakly nonlinear Duffing oscillator
  $ u'' + u + epsilon u^3 = 0, quad u(0) = 1, quad u'(0) = 0. $
  Expanding formally as $u = u_0 + epsilon u_1 + O(epsilon^2)$ on a fixed bounded interval gives at $O(1)$
  $ u''_0 + u_0 = 0, quad u_0(0) = 1, quad u'_0(0) = 0, $
  so $u_0(t) = cos(t)$. Substituting into the $O(epsilon)$ equation and using $cos^3(t) = (3 cos(t) + cos(3 t))/4$ gives
  $
    u''_1 + u_1 = -u_0^3 = -3/4 cos(t) - 1/4 cos(3 t), quad u_1(0) = u'_1(0) = 0.
  $
  The forcing has $cos(t)$-moment $-3 pi/4 != 0$, violating @am15-u3-lem-periodic-solvability: no $2 pi$-periodic solution $u_1$ exists. Solving the initial-value problem instead (via variation of parameters or undetermined coefficients $A t sin(t) + B cos(3 t) + C cos(t)$) gives
  $
    u_1(t) = -3/8 t sin(t) + 1/32 (cos(3 t) - cos(t)).
  $
  On any fixed compact interval $[0, T]$, smooth dependence (#part-ref(<de-ode-thm-smooth-dependence>, [Part VIII, Chapter 1])) justifies $u = u_0 + epsilon u_1 + O_(T)(epsilon^2)$. Yet the secular term $-(3/8) epsilon t sin(t)$ has an order-one envelope on times of order $epsilon^(-1)$, so the fixed-time series loses its ordering there.
] <am15-u3-ex-resonance>

Why does $u_1$ grow when the true Duffing solution stays bounded forever by conservation of energy ($u'^2/2 + u^2/2 + epsilon u^4/4 = 1/2 + epsilon/4$)? Because the nonlinear term shifts the *frequency* to $omega(epsilon) = 1 + epsilon omega_1 + dots.c$, and Taylor-expanding $cos((1 + epsilon omega_1) t)$ around $epsilon = 0$ produces $-epsilon omega_1 t sin(t)$. Introducing a strained time $tau = omega t$ with $omega = 1 + epsilon omega_1$ and $u = U_0(tau) + epsilon U_1(tau) + dots.c$ turns the $O(epsilon)$ equation into
$ U''_1 + U_1 = (2 omega_1 - 3/4) cos(tau) - 1/4 cos(3 tau). $
Choosing $omega_1 = 3/8$ satisfies @am15-u3-lem-periodic-solvability and leaves the bounded correction $U_1(tau) = (cos(3 tau) - cos(tau))/32$; this *Poincar#("\u{00E9}")--Lindstedt* reorganization is developed systematically in Chapter 5.

#remark("What the frequency correction does not prove")[
  Choosing $omega_1 = 3/8$ removes the explicit $t sin(t)$ term at order $epsilon$, yet matching formal coefficients does not by itself prove an $O(epsilon^2)$ error estimate on times $t = O(epsilon^(-1))$ or longer. An omitted $O(epsilon^2)$ frequency shift accumulates an $O(epsilon^2 t) = O(epsilon)$ phase error over $t = O(epsilon^(-1))$, so rigorous long-time bounds require an independent stability or averaging theorem (Chapter 5).
] <am15-u3-rem-frequency>

== Residuals, stability, and rigorous error <am15-u3-sec-residual>

Whenever we insert a candidate approximation $y_"app"$ into a differential equation, we can measure how well it satisfies the equation itself. Crucially, the size of the equation defect---the *residual*---does not equal the true error $y - y_"app"$ until a stability estimate bounds how the equation amplifies defects.

#definition("Equation residual")[
  For an initial-value problem $y' = f(t, y, epsilon)$ on $[0, T]$ and a $C^1$ candidate approximation $y_"app" : [0, T] -> RR^d$, the *residual* is the function
  $ r(t) := y'_("app")(t) - f(t, y_("app")(t), epsilon). $
  The approximation has *initial mismatch* $|y(0) - y_("app")(0)|$ and *residual defect* $r$.
] <am15-u3-def-residual>

#recall("Gr\u{00F6}nwall's inequality")[
  By Part VIII (#part-ref(<de-ode-gronwall>, [Gr#("\u{00F6}")nwall's inequality])), if a continuous nonnegative function $u(t)$ on $[0, T]$ satisfies $u(t) <= alpha + L integral_0^t u(s) dif s$ with $alpha >= 0$ and $L >= 0$, then $u(t) <= alpha e^(L t)$ for all $t in [0, T]$.
]

*Proof strategy.* Subtract the differential equation for $y_"app"$ (including its residual $r$) from the exact equation for $y$ to obtain an ODE for the error $e = y - y_"app"$. Integrating from $0$ to $t$, applying the Lipschitz bound on $f$, and bounding $integral_0^t |r(s)| dif s <= integral_0^T |r(s)| dif s$ puts $|e(t)|$ directly into the Gr#("\u{00F6}")nwall hypothesis.

#theorem("Residual-to-error estimate for an ODE")[
  Let $y$ be a $C^1$ solution of $y' = f(t, y, epsilon)$ on $[0, T]$, and let $y_"app"$ be continuously differentiable on $[0, T]$. Assume $f$ is continuous in $t$ for each fixed state and $epsilon$, and that there exist $epsilon_0 > 0$, $L >= 0$, and a set $Omega subset.eq RR^d$ containing both trajectories for all $t in [0, T]$ and $epsilon in (0, epsilon_0)$ on which $f$ is uniformly $L$-Lipschitz in $y$:
  $
    forall epsilon in (0, epsilon_0), forall t in [0, T], forall u, v in Omega, \
    |f(t, u, epsilon) - f(t, v, epsilon)| <= L |u - v|.
  $
  With the residual $r(t) = y'_("app")(t) - f(t, y_("app")(t), epsilon)$, for every $epsilon in (0, epsilon_0)$,
  $
    sup_(0 <= t <= T) |y(t) - y_("app")(t)| <= e^(L T) (|y(0) - y_("app")(0)| + integral_0^T |r(s)| dif s).
  $
] <am15-u3-thm-residual>

#proof[
  Put $e(t) = y(t) - y_("app")(t)$. Subtracting $y'_("app") = f(t, y_"app", epsilon) + r$ from $y' = f(t, y, epsilon)$ gives
  $ e'(t) = f(t, y(t), epsilon) - f(t, y_("app")(t), epsilon) - r(t). $
  Integrating from $0$ to $t in [0, T]$ via the Fundamental Theorem of Calculus (#part-ref(<ra-u04-thm-ftc2>, [Part VI, Chapter 4])) and applying the triangle inequality gives
  $
    |e(t)| <= |e(0)| + integral_0^t |f(s, y(s), epsilon) - f(s, y_("app")(s), epsilon)| dif s + integral_0^t |r(s)| dif s.
  $
  Because both trajectories stay in the set where the pairwise Lipschitz bound holds, the middle integral is bounded by $L integral_0^t |e(s)| dif s$, while $integral_0^t |r(s)| dif s <= integral_0^T |r(s)| dif s$. Setting $alpha = |e(0)| + integral_0^T |r(s)| dif s$, Gr#("\u{00F6}")nwall's inequality yields $|e(t)| <= alpha e^(L t) <= alpha e^(L T)$ for every $t in [0, T]$. Taking the supremum over $t in [0, T]$ proves the bound.
] <am15-u3-proof-residual>

On a fixed interval $[0, T]$, whenever the Lipschitz constant stays bounded as $epsilon -> 0^+$, an $O_(T)(epsilon^(N+1))$ residual and $O(epsilon^(N+1))$ initial error imply an $O_(T)(epsilon^(N+1))$ uniform solution error.

#example("Applying Gr\u{00F6}nwall to the Riccati residual")[
  Return to @am15-u3-ex-riccati ($y' = -y + epsilon y^2$, $y(0) = 1$, $0 <= epsilon <= 1/2$) on a fixed interval $[0, T]$, without appealing to the closed-form solution. The vector field is zero at $0$ and points inward at $1$, so the exact trajectory stays in $[0, 1]$. Also $y_("app")(t) = e^(-t)(1 + epsilon(1 - e^(-t)))$ lies in $[0, 1]$: with $v = e^(-t)$, $1 - v (1 + epsilon(1 - v)) = (1 - v)(1 - epsilon v) >= 0$. Thus any $y, tilde(y) in [0, 1]$ satisfy
  $
    |(-y + epsilon y^2) - (-tilde(y) + epsilon tilde(y)^2)| = |y - tilde(y)| dot |-1 + epsilon(y + tilde(y))| <= |y - tilde(y)|,
  $
  giving Lipschitz constant $L = 1$ independent of $epsilon$. Since $|y_0| <= 1$, $|y_1| <= 1/4$, and the residual satisfies $|r(t)| <= 2 epsilon^2 |y_0 y_1| + epsilon^3 y_1^2 <= epsilon^2$, @am15-u3-thm-residual proves directly that
  $
    sup_(0 <= t <= T) |y(t) - y_("app")(t)| <= e^T integral_0^T epsilon^2 dif s = T e^T epsilon^2.
  $
  Notice how Gr#("\u{00F6}")nwall succeeds on fixed $[0, T]$, yet the prefactor $T e^T$ breaks uniformity as $T -> infinity$ (unlike the exact global bound $2 epsilon^2$).
] <am15-u3-ex-riccati-gronwall>

Conversely, @am15-u3-thm-residual reveals two ways a small residual can fail to deliver a small error:
- *Growing time horizon:* On $T = T_0/epsilon$ with fixed $T_0 > 0$ and $L > 0$, the factor $e^(L T) = e^(L T_0 / epsilon)$ grows exponentially in $1/epsilon$ and makes the generic bound useless for a polynomial residual $O(epsilon^(N+1))$.
- *Singular Lipschitz constant:* When $epsilon$ sits in front of $y'$, rewriting the ODE in normal form divides by $epsilon$ and inflates $L$ to $O(epsilon^(-1))$, ruining the generic Gr#("\u{00F6}")nwall factor even on a fixed $O(1)$ interval.

#example("A small residual without a useful bound")[
  In $epsilon y' + y = 0$ on $[0, 1]$ (@am15-u3-ex-boundary-layer), putting the equation in standard form $y' = -y/epsilon$ yields Lipschitz constant $L = 1/epsilon$ and, by @am15-u3-def-residual, the standard-form residual $r(t) = y'_("app")(t) + (y_("app")(t))/epsilon$. Applying @am15-u3-thm-residual gives prefactor $e^(1/epsilon)$: even an $O(epsilon^5)$ residual $r$ would multiply into a useless $O(epsilon^5 e^(1/epsilon)) -> infinity$ bound. Yet for $e = y - y_("app")$, subtracting $y'_("app") + y_("app")/epsilon = r$ from $y' + y/epsilon = 0$ gives
  $ e' + e/epsilon = -r. $
  Because the operator $d/(d t) + 1/epsilon$ is *dissipative*, multiplying by $e^(t/epsilon)$ and integrating over $[0, t] subset.eq [0, 1]$ (using $integral_0^t e^(-(t - s)/epsilon) dif s = epsilon (1 - e^(-t/epsilon)) <= epsilon$) gives the sharp bound
  $
    |e(t)| <= e^(-t/epsilon) |e(0)| + integral_0^t e^(-(t - s)/epsilon) |r(s)| dif s <= |e(0)| + epsilon norm(r)_infinity,
  $
  where $norm(u)_infinity := sup_(0 <= s <= 1) |u(s)|$. Equivalently, in terms of the unscaled singular-equation residual $rho(t) := epsilon y'_("app")(t) + y_("app")(t) = epsilon r(t)$, the error equation reads $e' + e/epsilon = -rho/epsilon$ and the same integrating-factor estimate becomes
  $
    |e(t)| <= e^(-t/epsilon) |e(0)| + 1/epsilon integral_0^t e^(-(t - s)/epsilon) |rho(s)| dif s <= |e(0)| + norm(rho)_infinity.
  $
  Generic Gr#("\u{00F6}")nwall fails; exploiting the dissipative structure replaces the $e^(1/epsilon)$ factor on $r$ by $epsilon$ (and yields an $O(1)$ stability constant for $rho$).
] <am15-u3-ex-residual-limit>

For boundary-value problems and PDEs (#part-ref(<de-pde-weak>, [Part VIII, Chapter 4])), converting residuals into errors similarly demands problem-specific inverse bounds, maximum principles, or energy estimates in the chosen norm rather than formal coefficient matching.

Returning to the opening questions, we can now diagnose every perturbation regime systematically:

#data-table(
  (
    ([Standard regular case], [Full order and side data survive; smoothness and invertibility of $L$ suffice locally], [Power series $y_0 + epsilon y_1 + dots.c$ and fixed-time stability]),
    ([Algebraic degree drop ($epsilon x^2 + x - 1 = 0$)], [Root escapes to $infinity$ as $epsilon -> 0^+$], [Rescale $x = epsilon^alpha X$ via dominant balance]),
    ([Boundary layer ($epsilon y' + y = 0$)], [Order drops; initial or boundary data lost], [Stretched inner variable $tau = t/epsilon$ (Ch. 4)]),
    ([Resonant long-time ($u'' + u + epsilon u^3 = 0$)], [Secular term $epsilon t sin t$ at $t = O(epsilon^(-1))$], [Slow time $T = epsilon t$ and averaging (Ch. 5)]),
  ),
  columns: (1.35fr, 1.4fr, 1.55fr),
  header: ([Regime], [Diagnostic signature], [Resolution]),
)

#key-idea[
  Separate four distinct tasks in perturbation analysis: locate every distinguished scale by dominant balance; compute candidate coefficients by formal matching; measure the residual of a finite truncation; and prove a stability estimate that converts residual into solution error. Formal matching completes only the second step.
]

== Exercises <am15-u3-sec-exercises>

#exercise("A second regular coefficient")[
  Continue the Riccati example through $epsilon^2$. Derive the equation and initial condition for $y_2$, solve it, and compare the coefficient with the exact geometric expansion. State a uniform bound for the remainder after this term for $0<=epsilon<=1/2$.
] <am15-u3-exer-riccati>

#exercise("Match the boundary layer")[
  For $epsilon y'+y=t$ on $0<=t<=1$ with $y(0)=0$, compute the outer expansion through $epsilon$ and the first nonzero inner term using $tau=t/epsilon$. Match the two expressions and construct a composite approximation. Determine whether the approximation is exact or merely formal.
] <am15-u3-exer-boundary>

#exercise("Resonance and long times")[
  For $u''+u+epsilon u^3=0$ with the same initial data, verify the $O(epsilon)$ solvability condition and frequency correction. Explain why the resulting coefficient calculation does not by itself prove a uniform error bound for $t=O(epsilon^(-1))$.
] <am15-u3-exer-resonance>

#reference-note[
  Regular and singular perturbation theory, dominant balance, resonance, and expansion reorganization are treated in Bender and Orszag [1, Chapter 7, "Perturbation Series"], Holmes [2], and Kevorkian and Cole [3]. The examples here keep formal coefficient matching strictly separate from proved claims: the Riccati and boundary-layer formulas are exact, regular fixed-interval bounds follow from @am15-u3-thm-residual and #part-ref(<de-ode-thm-smooth-dependence>, [smooth ODE dependence]), and long-time frequency matching awaits Chapter 5's averaging theorem.
]

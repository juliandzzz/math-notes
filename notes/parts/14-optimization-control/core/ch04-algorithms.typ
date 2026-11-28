#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note, prerequisites, recall
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "@preview/physica:0.9.8": grad
#import "/notes/common/references.typ": part-ref
#import "/notes/common/tables.typ": guide-table, data-table

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.25fr, 1.9fr, 1.05fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= First-Order, Proximal, Newton, and Stochastic Methods <oc-unit-algorithms>

Chapters 2 and 3 tell us what an optimal point looks like---namely $grad f(x^*) = 0$ or $0 in partial F(x^*)$---but
solving those equations in closed form is rarely possible beyond quadratics. Stepping iteratively downhill along
$-grad f(x_k)$ is the natural alternative, yet four immediate hazards arise: too large a step size oscillates and
diverges even on $f(x) = x^2 / 2$; elongated valleys force steepest descent to zigzag slowly across steep walls;
nonsmooth penalties such as $lambda norm(x)_1$ have no gradient at zero; and large sums $F(x) = E[f(x; xi)]$ make
exact gradients expensive or noisy.

Each iterative method matches an assumption about objective structure and oracle access---gradient Lipschitz
smoothness, strong convexity, composite splitting, local Hessian curvature, or unbiased stochastic sampling---to a
precise convergence guarantee and failure mode.

#prerequisites[
  - *Part XIV Chs. 1--2:* Convexity, Jensen's inequality (@oc-u1-prop-jensen), first-order characterization
    (@oc-u1-thm-first-order), subgradients (@oc-u1-prop-subgradient), strong convexity (@oc-u1-def-strong-convexity),
    and existence/uniqueness (@oc-u2-prop-strong-existence).
  - *Analysis and linear algebra (Parts IV, VI):* Real spectral theorem (#part-ref(<co3-thm-spectral-real>, [Part IV,
    Chapter 5])), multivariable derivatives and Taylor's theorem (#part-ref(<ra-u03-sec-multivariable>, [Part VI,
    Chapter 3])), and fundamental theorem of calculus.
  - *Probability and numerical root finding (Parts XI, XIII):* Expectation and conditional expectation
    (#part-ref(<ps-u1-def-expectation>, [Part XI, Chapter 1 expectation]) and #part-ref(<ps-u1-def-condexp>, [conditional expectation])),
    and root-finding Newton convergence (#part-ref(<na-thm-newton>, [Part XIII, Chapter 3]), for contrast).
  - *Informal intuition (for motivation only):* Rolling downhill across narrow valleys or bouncing across canyon
    walls motivates momentum and Hessian preconditioning; all convergence rates are proved analytically.
]

#reading-guide((
  ([Smoothness and gradient descent], [Boyd--Vandenberghe #link(<oc-ref-1>)[[1, Ch. 9]]; EE364b #link(<oc-ref-2>)[[2, slides 1--9]]], [@oc-u4-thm-gd-rate]),
  ([Nesterov acceleration], [EE364b #link(<oc-ref-2>)[[2, slides 1--9]]], [@oc-u4-thm-acc-rate]),
  ([Proximal and subgradient methods], [Parikh--Boyd #link(<oc-ref-3>)[[3, slides 2--22]]; Boyd et al. #link(<oc-ref-4>)[[4, #("\u{00A7}")#("\u{00A7}")1--3]]], [@oc-u4-thm-prox-gradient-rate]),
  ([Newton's method and stochastic gradient], [Boyd--Vandenberghe #link(<oc-ref-1>)[[1, #("\u{00A7}")9.5]]; Boyd et al. #link(<oc-ref-4>)[[4, #("\u{00A7}")#("\u{00A7}")1--3]]], [@oc-u4-thm-sgd-floor]),
))

== Smoothness and the Descent Lemma <oc-u4-sec-smoothness>

Why can a gradient step $x_(k+1) = x_k - eta grad f(x_k)$ overshoot and *increase* $f$? Only if the slope
$grad f(x)$ changes too rapidly along the step. Bounding how fast the gradient can vary yields a global quadratic
upper model at every point.

#definition("Lipschitz gradient and smoothness")[
  Let $C subset.eq RR^n$ be convex and open (or all of $RR^n$) and $L > 0$. A differentiable function $f : C -> RR$
  has an _$L$-Lipschitz gradient_ if
  $
    forall x, y in C, quad norm(grad f(x) - grad f(y)) <= L norm(x - y).
  $
  If $f$ is convex as well, it is called _$L$-smooth convex_.
] <oc-u4-def-smooth>

#lemma("Descent lemma")[
  If $f$ is differentiable with $L$-Lipschitz gradient on a convex set $C subset.eq RR^n$, then
  $
    forall x, y in C, quad f(y) <= f(x) + grad f(x)^T (y - x) + (L / 2) norm(y - x)^2.
  $
] <oc-u4-lem-descent>

#proof[
  Set $d = y - x$ and $phi(t) = f(x + t d)$ for $t in [0, 1]$. By the chain rule and fundamental theorem of calculus,
  $
    f(y) - f(x) - grad f(x)^T d = integral_0^1 (grad f(x + t d) - grad f(x))^T d dif t.
  $
  Applying Cauchy--Schwarz (#part-ref(<co3-thm-cauchy-schwarz>, [Part IV])) and $L$-Lipschitzness gives
  $
    abs(f(y) - f(x) - grad f(x)^T d) #pdf-math-align <= integral_0^1 norm(grad f(x + t d) - grad f(x)) norm(d) dif t #pdf-math-break
    #pdf-math-align <= integral_0^1 L t norm(d)^2 dif t #pdf-math-break
    #pdf-math-align = (L / 2) norm(d)^2,
  $
  which rearranges to the desired upper bound.
]

#example("Sharpness of the quadratic bound and step-size divergence")[
  For $f(x) = (L/2) x^2$ on $RR$, $f'(x) = L x$ has exact Lipschitz constant $L$, and the descent lemma holds with
  equality everywhere. Taking a gradient step $x_(k+1) = x_k - eta f'(x_k) = (1 - eta L) x_k$ shows $f(x_(k+1))$
  decreases iff $0 < eta < 2/L$; at $eta = 1/L$, $x_1 = 0$ hits the minimum in one step, whereas for $eta > 2/L$
  we get $abs(1 - eta L) > 1$ and the iterates diverge exponentially. By contrast, $f(x) = x^4$ is $C^infinity$ yet
  has *no* global $L$-Lipschitz gradient on $RR$ because $f''(x) = 12 x^2$ is unbounded.
] <oc-u4-ex-descent-sharp>

== Gradient Descent <oc-u4-sec-gd>

Minimizing the quadratic upper model $y |-> f(x_k) + grad f(x_k)^T (y - x_k) + (L/2) norm(y - x_k)^2$ from
@oc-u4-lem-descent yields the canonical constant-step gradient update.

#definition("Gradient descent algorithm")[
  Given a differentiable function $f : RR^n -> RR$, an initial point $x_0 in RR^n$, and step sizes $eta_k > 0$,
  _gradient descent_ iterates
  $
    x_(k+1) = x_k - eta_k grad f(x_k) quad (k >= 0).
  $
] <oc-u4-def-gd>

Notice first that @oc-u4-lem-descent does not require convexity: with $eta_k = 1/L$, substituting
$y = x_(k+1) = x_k - (1/L) grad f(x_k)$ immediately yields the one-step decrease
$
  f(x_(k+1)) <= f(x_k) - (1 / (2 L)) norm(grad f(x_k))^2.
$

#proposition("Nonconvex gradient-norm decay under smoothness")[
  Suppose $f : RR^n -> RR$ has $L$-Lipschitz gradient and is bounded below by $f_("inf") > -infinity$. With step size
  $eta_k = 1/L$, gradient descent satisfies
  $
    min_(0 <= j < k) norm(grad f(x_j))^2 <= (2 L (f(x_0) - f_("inf"))) / k quad (k >= 1).
  $
] <oc-u4-prop-gd-nonconvex>

#proof[
  Summing $norm(grad f(x_j))^2 <= 2 L (f(x_j) - f(x_(j+1)))$ from $j = 0$ to $k - 1$ telescopes to
  $
    k min_(0 <= j < k) norm(grad f(x_j))^2 <= sum_(j=0)^(k-1) norm(grad f(x_j))^2 <= 2 L (f(x_0) - f(x_k)) <= 2 L (f(x_0) - f_("inf")).
  $
  Dividing by $k$ proves the bound.
]

Even without convexity, smoothness guarantees an $O(1/k)$ rate in squared gradient norm toward approximate
stationarity---though it cannot prevent stopping near a saddle or suboptimal local minimum. Adding convexity turns
that same descent step into a global $O(1/k)$ objective-gap rate.

#theorem("Sublinear rate for smooth convex gradient descent")[
  Suppose $f : RR^n -> RR$ is convex, differentiable, has $L$-Lipschitz gradient, and attains its minimum at $x^*$.
  With $x_(k+1) = x_k - (1/L) grad f(x_k)$,
  $
    f(x_k) - f(x^*) <= (L norm(x_0 - x^*)^2) / (2 k) quad (k >= 1).
  $
] <oc-u4-thm-gd-rate>

*Proof strategy.* Use the identity $x_(k+1) - x^* = (x_k - x^*) - (1/L) grad f(x_k)$ to express
$norm(x_k - x^*)^2 - norm(x_(k+1) - x^*)^2$, bound $grad f(x_k)^T (x_k - x^*)$ below by $f(x_k) - f(x^*)$ via
convexity, and apply the one-step descent decrease to telescope the objective gaps.

#proof[
  Expanding $norm(x_(k+1) - x^*)^2 = norm(x_k - x^* - (1/L) grad f(x_k))^2$ and multiplying by $L/2$ gives
  $
    (L / 2)(norm(x_k - x^*)^2 - norm(x_(k+1) - x^*)^2) = grad f(x_k)^T (x_k - x^*) - (1 / (2 L)) norm(grad f(x_k))^2.
  $
  By convexity (@oc-u1-thm-first-order), $grad f(x_k)^T (x_k - x^*) >= f(x_k) - f(x^*)$, while the descent lemma at
  $x_(k+1)$ gives $-(1 / (2 L)) norm(grad f(x_k))^2 >= f(x_(k+1)) - f(x_k)$. Adding these two bounds yields
  $
    f(x_(k+1)) - f(x^*) <= (L / 2)(norm(x_k - x^*)^2 - norm(x_(k+1) - x^*)^2).
  $
  Summing from $j = 0$ to $k - 1$ gives
  $
    sum_(j=0)^(k-1) (f(x_(j+1)) - f(x^*)) <= (L / 2) norm(x_0 - x^*)^2.
  $
  Because $f(x_(j+1)) <= f(x_j)$ at every step, each summand is at least $f(x_k) - f(x^*)$, yielding the stated bound.
]

Adding $mu$-strong convexity accelerates convergence exponentially from $O(1/k)$ to a linear (geometric) rate
governed by the condition number $kappa = L / mu$.

#theorem("Linear convergence under strong convexity")[
  Suppose $f : RR^n -> RR$ ($n >= 1$) is $L$-smooth and $mu$-strongly convex ($mu > 0$) with unique minimizer $x^*$. Then
  $mu <= L$, and gradient descent with $eta = 1/L$ satisfies
  $
    f(x_k) - f(x^*) <= (1 - mu / L)^k (f(x_0) - f(x^*)) quad (k >= 0).
  $
] <oc-u4-thm-gd-strong>

#proof[
  Comparing @oc-u1-prop-strong-convexity(1) with @oc-u4-lem-descent at any distinct $x != y$ in $RR^n$ (which exist
  since $n >= 1$) shows $(mu/2) norm(y - x)^2 <= (L/2) norm(y - x)^2$, so $mu <= L$. Minimizing the right-hand side of @oc-u1-prop-strong-convexity(1) over $y in RR^n$ occurs at
  $y = x - (1/mu) grad f(x)$ with minimum value $f(x) - norm(grad f(x))^2 / (2 mu)$, while the left-hand side is
  bounded below by $f(x^*)$. Rearranging yields the Polyak--#("\u{0141}")ojasiewicz inequality
  $
    norm(grad f(x))^2 >= 2 mu (f(x) - f(x^*)) quad (x in RR^n).
  $
  Combining this with the one-step descent decrease $f(x_(j+1)) <= f(x_j) - (1 / (2 L)) norm(grad f(x_j))^2$ gives
  $f(x_(j+1)) - f(x^*) <= (1 - mu / L)(f(x_j) - f(x^*))$. Iterating from $j = 0$ to $k - 1$ finishes the proof.
]

Notice the dependence on the _condition number_ $kappa = L / mu$: since $1 - 1/kappa <= exp(-1/kappa)$, reaching
$f(x_k) - f(x^*) <= epsilon$ scales as $O(kappa log(1/epsilon))$. When $kappa$ is large, steepest descent slows down
dramatically.

#example("Zigzagging on an ill-conditioned quadratic")[
  Consider $f(x_1, x_2) = (x_1^2 + kappa x_2^2) / 2$ with $kappa = 100$. Here $mu = 1$ and $L = kappa = 100$, so
  $eta = 1/L = 1/100$ updates $(x_1, x_2)$ to $(0.99 x_1, 0)$---killing $x_2$ immediately while shrinking $x_1$ by
  only $1$ percent per step. Even with exact line search from $x_0 = (kappa, 1)$, the optimal step is $eta = 2 / (kappa + 1)$
  and $x_k = ((kappa - 1)/(kappa + 1))^k (kappa, (-1)^k)$, which bounces across the narrow valley and decays at rate
  $((kappa - 1)/(kappa + 1))^(2k) approx (0.9802)^(2k)$---whereas Newton's method hits $(0, 0)$ in a single step.
] <oc-u4-ex-zigzag>

== Acceleration <oc-u4-sec-acceleration>

Can we break the $O(1/k)$ barrier for general $L$-smooth convex functions *without* computing Hessians? Nesterov's
accelerated gradient method evaluates the gradient once per iteration at an extrapolated point $y_k$ that adds
carefully tuned momentum from $x_k - x_(k-1)$.

#definition("Nesterov accelerated gradient method")[
  For an $L$-smooth convex function $f : RR^n -> RR$, initialize $x_0 = y_0 in RR^n$ and $t_0 = 1$, and for
  $k >= 0$ iterate
  $
    x_(k+1) &= y_k - (1 / L) grad f(y_k), \
    t_(k+1) &= (1 + sqrt(1 + 4 t_k^2)) / 2, \
    y_(k+1) &= x_(k+1) + ((t_k - 1) / t_(k+1)) (x_(k+1) - x_k).
  $
] <oc-u4-def-acc>

#theorem("Accelerated rate")[
  Under the same global convexity, $L$-smoothness, and attainment assumptions as @oc-u4-thm-gd-rate, Nesterov's
  accelerated sequence satisfies
  $
    f(x_k) - f(x^*) <= (2 L norm(x_0 - x^*)^2) / (k + 1)^2 quad (k >= 1).
  $
] <oc-u4-thm-acc-rate>

*Proof strategy.* Track the auxiliary point $v_(k+1) = x_k + t_k (x_(k+1) - x_k)$ (with $v_0 = x_0$). The momentum
coefficients satisfy $t_(k+1)^2 - t_(k+1) = t_k^2$ and $v_(k+1) - v_k = -(t_k / L) grad f(y_k)$, turning the descent
lemma at $y_k$ plus convexity at $x_k$ and $x^*$ into a monotone Lyapunov potential
$t_(k-1)^2 (f(x_k) - f(x^*)) + (L/2) norm(v_k - x^*)^2$.

#proof[
  Set $v_0 = x_0$ and $v_(k+1) = x_k + t_k (x_(k+1) - x_k)$ for $k >= 0$. By algebra on the momentum formula,
  $y_k = (1 - 1/t_k) x_k + (1/t_k) v_k$ for every $k >= 0$ (check $k = 0$ via $t_0 = 1$, and for $k >= 1$ expand
  $x_k + ((t_(k-1) - 1)/t_k)(x_k - x_(k-1))$). Hence $t_k y_k - (t_k - 1) x_k = v_k$, while
  $v_(k+1) = t_k x_(k+1) - (t_k - 1) x_k$, so
  $
    v_(k+1) - v_k = t_k (x_(k+1) - y_k) = -(t_k / L) grad f(y_k).
  $
  Next, convexity of $f$ (@oc-u1-thm-first-order) at $y_k$ evaluated at $x_k$ and $x^*$ gives
  $f(x_k) - f(y_k) >= grad f(y_k)^T (x_k - y_k)$ and $f(x^*) - f(y_k) >= grad f(y_k)^T (x^* - y_k)$. Multiplying the
  first by $t_k - 1 >= 0$, adding the second, and substituting $(t_k - 1) x_k - t_k y_k = -v_k$ yields
  $
    t_k (f(y_k) - f(x^*)) <= (t_k - 1)(f(x_k) - f(x^*)) + grad f(y_k)^T (v_k - x^*).
  $
  Combining this with @oc-u4-lem-descent at $x_(k+1) = y_k - (1/L) grad f(y_k)$, namely
  $f(x_(k+1)) - f(x^*) <= f(y_k) - f(x^*) - (1 / (2 L)) norm(grad f(y_k))^2$, and multiplying by $t_k^2$ gives
  $
    t_k^2 (f(x_(k+1)) - f(x^*)) &<= t_k (t_k - 1)(f(x_k) - f(x^*)) \
      &+ t_k grad f(y_k)^T (v_k - x^*) - (t_k^2 / (2 L)) norm(grad f(y_k))^2.
  $
  Replacing $t_k grad f(y_k)$ by $-L(v_(k+1) - v_k)$ turns the last two terms into
  $
    #pdf-math-align -L(v_(k+1) - v_k)^T (v_k - x^*) - (L / 2) norm(v_(k+1) - v_k)^2 #pdf-math-break
    #pdf-math-align = (L / 2)(norm(v_k - x^*)^2 - norm(v_(k+1) - x^*)^2).
  $
  Squaring $2 t_(k+1) - 1 = sqrt(1 + 4 t_k^2)$ gives $t_(k+1)^2 - t_(k+1) = t_k^2$ for all $k >= 0$ (and
  $t_0 (t_0 - 1) = 0$). Writing $delta_k = f(x_k) - f(x^*)$, we obtain $t_0^2 delta_1 + (L/2) norm(v_1 - x^*)^2 <=
  (L/2) norm(x_0 - x^*)^2$, and for every $j >= 1$,
  $
    t_j^2 delta_(j+1) + (L / 2) norm(v_(j+1) - x^*)^2 <= t_(j-1)^2 delta_j + (L / 2) norm(v_j - x^*)^2.
  $
  By induction, $t_(k-1)^2 delta_k <= (L/2) norm(x_0 - x^*)^2$ for all $k >= 1$. Since $t_0 = 1$ and
  $t_(j+1) > (1 + 2 t_j)/2 = t_j + 1/2$, induction gives $t_(k-1) >= (k + 1)/2$, yielding the $2 L / (k + 1)^2$
  bound.
]

Unlike plain gradient descent, accelerated iterates can temporarily increase the objective when momentum carries
$y_k$ past the valley floor.

#example("Non-monotonicity of accelerated iterates")[
  Apply @oc-u4-def-acc to $f(x) = x^2 / 2$ with Lipschitz constant $L = 5/4 >= 1$ and $x_0 = y_0 = 1$. At each
  gradient step $x_(k+1) = (1 - 4/5) y_k = 0.2 y_k$. Starting from $x_0 = 1$, we obtain $x_1 = 0.2$,
  $x_2 = 0.04$, and $y_2 approx -0.0051$, leading to $x_3 approx -0.0010$ ($f(x_3) approx 5.2 times 10^(-7)$).
  At the next step, momentum pushes $y_3 approx -0.0188$ and $x_4 approx -0.0038$ ($f(x_4) approx 7.1 times 10^(-6)$),
  so $f(x_4) > 13 f(x_3)$ even while the Lyapunov energy decreases monotonically. Moreover, the $O(1/k^2)$ guarantee
  does not transfer unconditionally to noisy stochastic gradients or nonconvex objectives.
] <oc-u4-ex-nonmonotone>

== Proximal Methods for Nonsmooth Objectives <oc-u4-sec-prox>

Many practical problems split as $F(x) = f(x) + g(x)$, where $f$ is smooth and convex while $g$ is convex but
nonsmooth (such as $lambda norm(x)_1$) or takes $+infinity$ outside a closed convex constraint set $C$ ($g = delta_C$).
Instead of smoothing away the kink, proximal methods keep $g$ exact via a quadratic subproblem.

#definition("Proximal operator and proximal-gradient method")[
  Let $g : RR^n -> (-infinity, +infinity]$ be proper, lower-semicontinuous, and convex, and let $tau > 0$. The
  _proximal operator_ of $tau g$ at $z in RR^n$ is
  $
    op("prox")_(tau g)(z) = arg min_(x in RR^n) (g(x) + (1 / (2 tau)) norm(x - z)^2).
  $
  For $F = f + g$ with $L$-smooth convex $f$ and step size $0 < eta <= 1/L$, the _proximal-gradient method_ iterates
  $
    x_(k+1) = op("prox")_(eta g)(x_k - eta grad f(x_k)) quad (k >= 0).
  $
] <oc-u4-def-prox>

A proper lower-semicontinuous convex function $g$ has an affine minorant: support its epigraph at a point over
$op("relint") op("dom") g$, working in the affine hull of its domain so the supporting hyperplane cannot be vertical.
Adding $(1/(2 tau)) norm(x - z)^2$ to that minorant gives a coercive lower bound. The proximal objective is
lower-semicontinuous, so it attains its infimum on a nonempty compact sublevel set, and $(1/tau)$-strong convexity
makes the minimizer $p = op("prox")_(tau g)(z)$ unique. Comparing the objective at $p + t(x - p)$ to its value at $p$,
using convexity of $g$, dividing by $t > 0$, and letting $t arrow.b 0$ gives the proximal optimality condition
$
  (z - op("prox")_(tau g)(z)) / tau in partial g(op("prox")_(tau g)(z)),
$
equivalently $g(x) >= g(p) + ((z - p) / tau)^T (x - p)$ for every $x in RR^n$.

#example("Soft thresholding")[
  For $g(x) = lambda abs(x)$ on $RR$ with $lambda > 0$, minimizing $lambda abs(x) + (x - z)^2 / (2 tau)$ separately on
  $x > 0$, $x < 0$, and $x = 0$ (or checking $(z - p)/tau in lambda partial abs(p)$ from @oc-u1-ex-abs-subgrad) gives
  $
    op("prox")_(tau g)(z) = cases(
      z - tau lambda &"if" z > tau lambda,
      0 &"if" abs(z) <= tau lambda,
      z + tau lambda &"if" z < -tau lambda.
    )
  $
  The dead zone $[-tau lambda, tau lambda]$ shrinking small coordinates directly to $0$ comes from the subgradient
  interval $[-1, 1]$ at $0$. For $g(x) = lambda norm(x)_1$ in $RR^n$, the objective separates across coordinates, so
  soft thresholding acts componentwise.
] <oc-u4-ex-soft-threshold>

#remark("Projection is a proximal step")[
  For $g = delta_C$, the indicator of a nonempty closed convex set $C$, $op("prox")_(tau g)(z)$ minimizes
  $(1/(2 tau)) norm(x - z)^2$ over $x in C$, which is the Euclidean projection of $z$ onto $C$. Thus projected
  gradient descent is a special case of proximal gradient, and @oc-u1-thm-separation's variational inequality
  appears directly as its optimality condition.
] <oc-u4-rem-projection>

#theorem("Proximal-gradient rate")[
  Let $f : RR^n -> RR$ be convex and differentiable with $L$-Lipschitz gradient, and let $g : RR^n -> (-infinity, +infinity]$
  be proper, lower-semicontinuous, and convex. Suppose $F = f + g$ attains its minimum at $x^*$ and $0 < eta <= 1/L$.
  Then the proximal-gradient iterates $x_(k+1) = op("prox")_(eta g)(x_k - eta grad f(x_k))$ satisfy
  $
    F(x_k) - F(x^*) <= norm(x_0 - x^*)^2 / (2 eta k) quad (k >= 1).
  $
] <oc-u4-thm-prox-gradient-rate>

*Proof strategy.* Combine @oc-u4-lem-descent (using $L <= 1/eta$), convexity of $f$, and the proximal optimality
inequality for $g$ so that all $grad f(x_k)$ inner products cancel, leaving a telescoping bound identical to
@oc-u4-thm-gd-rate.

#proof[
  Fix any $x in op("dom") g$ and write $x^+ = x_(k+1) = op("prox")_(eta g)(x_k - eta grad f(x_k))$. The proximal
  optimality inequality gives
  $
    g(x^+) <= g(x) + grad f(x_k)^T (x - x^+) - (1 / eta)(x_k - x^+)^T (x - x^+).
  $
  By @oc-u4-lem-descent with $L <= 1/eta$ and convexity of $f$ (@oc-u1-thm-first-order),
  $
    f(x^+)
      &<= f(x_k) + grad f(x_k)^T (x^+ - x_k) + (1 / (2 eta)) norm(x^+ - x_k)^2 \
      &<= f(x) + grad f(x_k)^T (x^+ - x) + (1 / (2 eta)) norm(x^+ - x_k)^2.
  $
  Adding the two bounds cancels $grad f(x_k)^T (x - x^+)$ and gives
  $
    F(x^+)
      &<= F(x) + (1 / (2 eta))(norm(x^+ - x_k)^2 - 2(x_k - x^+)^T (x - x^+)) \
      &= F(x) + (norm(x - x_k)^2 - norm(x - x^+)^2) / (2 eta).
  $
  For $x_k in op("dom") g$, setting $x = x_k$ yields $F(x_(k+1)) <= F(x_k) - norm(x_(k+1) - x_k)^2 / (2 eta)$,
  so the objective values are nonincreasing (also for the first step if $F(x_0) = +infinity$).
  Setting $x = x^*$ and summing over $j = 0, dots, k - 1$ gives
  $
    k (F(x_k) - F(x^*)) <= sum_(j=0)^(k-1) (F(x_(j+1)) - F(x^*)) <= norm(x_0 - x^*)^2 / (2 eta),
  $
  proving the $O(1/k)$ rate.
]

When the nonsmooth function $f$ cannot be split into a smooth part plus a simple proximal map, one can still
follow an arbitrary subgradient $g_k in partial f(x_k)$, at the price of losing per-step descent and dropping from
$O(1/k)$ to $O(1/sqrt(k))$.

#definition("Subgradient method")[
  For a convex function $f : RR^n -> RR$, step sizes $eta_k > 0$, and initial point $x_0$, the _subgradient method_
  iterates
  $
    forall k >= 0, quad g_k in partial f(x_k), quad x_(k+1) = x_k - eta_k g_k.
  $
] <oc-u4-def-subgradient>

#theorem("Subgradient method for convex Lipschitz functions")[
  Let $f : RR^n -> RR$ be convex with minimizer $x^*$ and $G$-Lipschitz for some $G > 0$ ($forall x, y in RR^n,
  abs(f(x) - f(y)) <= G norm(x - y)$). For a constant step $eta > 0$ and $g_k in partial f(x_k)$ (so $norm(g_k) <= G$),
  define $x_(k+1) = x_k - eta g_k$ and the ergodic average $overline(x)_k = (1/k) sum_(i=0)^(k-1) x_i$. Then
  $
    forall k >= 1, quad f(overline(x)_k) - f(x^*) <= norm(x_0 - x^*)^2 / (2 eta k) + (eta G^2) / 2.
  $
  With $D = norm(x_0 - x^*) > 0$ and horizon $k$ fixed, choosing $eta = D / (G sqrt(k))$ gives
  $f(overline(x)_k) - f(x^*) <= D G / sqrt(k)$.
] <oc-u4-thm-subgradient-rate>

#proof[
  First, every $g in partial f(x)$ satisfies $norm(g) <= G$: if $g != 0$, testing $y = x + g$ in the subgradient
  inequality gives $norm(g)^2 <= f(x + g) - f(x) <= G norm(g)$. Next, expanding $norm(x_(i+1) - x^*)^2$ gives
  $
    norm(x_(i+1) - x^*)^2 = norm(x_i - x^*)^2 - 2 eta g_i^T (x_i - x^*) + eta^2 norm(g_i)^2.
  $
  Using $f(x_i) - f(x^*) <= g_i^T (x_i - x^*)$ (@oc-u1-prop-subgradient) and $norm(g_i) <= G$ yields
  $2 eta (f(x_i) - f(x^*)) <= norm(x_i - x^*)^2 - norm(x_(i+1) - x^*)^2 + eta^2 G^2$. Summing $i = 0, dots, k - 1$
  and dividing by $2 eta k$ bounds $(1/k) sum_(i=0)^(k-1) f(x_i) - f(x^*)$ by the displayed right-hand side;
  Jensen's inequality (@oc-u1-prop-jensen) gives $f(overline(x)_k) <= (1/k) sum_(i=0)^(k-1) f(x_i)$.
]

For $f(x) = abs(x)$ with constant step $eta = 1$ starting at $x_0 = 1/2$, the iterates alternate between
$1/2$ and $-1/2$ forever, while $overline(x)_k$ converges to $0$ with error at most $1/(2k)$. In general
@oc-u4-thm-subgradient-rate bounds the limiting superior of the objective gap by $eta G^2 / 2$ for fixed $eta$;
it does not guarantee convergence of the iterates or of their averages.

== Newton's Method <oc-u4-sec-newton>

First-order methods suffer when the condition number $L / mu$ is large because they ignore curvature directions.
Solving a local quadratic Taylor model of $f$ at each iterate rescales directions by the inverse Hessian.

#definition("Pure Newton method for minimization")[
  For a twice differentiable objective $f : RR^n -> RR$, whenever $nabla^2 f(x_k)$ is positive definite, the
  _Newton direction_ $d_k$ and pure Newton update satisfy
  $
    nabla^2 f(x_k) > 0 quad ==> quad (nabla^2 f(x_k) d_k = -grad f(x_k) and x_(k+1) = x_k + d_k).
  $
] <oc-u4-def-newton>

When $grad f(x_k) != 0$ and $nabla^2 f(x_k) > 0$, $d_k$ is strictly a descent direction because
$grad f(x_k)^T d_k = -grad f(x_k)^T (nabla^2 f(x_k))^(-1) grad f(x_k) < 0$. Far from a minimizer, however, two
things can break: $nabla^2 f(x_k)$ may be singular or indefinite (sending $d_k$ uphill toward a maximum), or a full
unit step may overshoot and diverge---as occurs for the convex objective $f(x) = log(cosh x)$, which
has $f'(x) = tanh x$ and $f''(x) = op("sech")^2 x > 0$, giving Newton step $d(x) = -sinh x cosh x$; starting
at $x_0 = 2$ yields $x_1 = 2 - sinh(2) cosh(2) approx -11.64$, causing rapid divergence unless damped by a line
search. Contrast optimization Newton with scalar root-finding Newton (#part-ref(<na-thm-newton>, [Part XIII,
Chapter 3])): here positive definiteness of $nabla^2 f(x^*)$ supplies both nondegeneracy and local descent.

#theorem("Local quadratic convergence of Newton's method")[
  Suppose $f$ is twice continuously differentiable near a minimizer $x^*$, $grad f(x^*) = 0$, $H^* = nabla^2 f(x^*)$
  is positive definite, and $nabla^2 f$ is $M$-Lipschitz ($M > 0$) in the induced Euclidean operator norm on $B(x^*, r)$
  ($forall x, y in B(x^*, r), thin norm(nabla^2 f(x) - nabla^2 f(y)) <= M norm(x - y)$). Let $m > 0$ be the smallest
  eigenvalue of $H^*$. Then every pure Newton sequence started within $min(r, m / (2 M))$ of $x^*$ is well-defined,
  remains in $B(x^*, r)$, and converges quadratically:
  $
    #pdf-math-align norm(x_0 - x^*) < min(r, m / (2 M)) #pdf-math-break
    quad ==> quad &forall k >= 0, \
      &(x_k in B(x^*, r) and norm(x_(k+1) - x^*) <= (M / m) norm(x_k - x^*)^2).
  $
] <oc-u4-thm-newton-local>

*Proof strategy.* Use the smallest eigenvalue $m > 0$ of $H^*$ and the Lipschitz Hessian bound to guarantee
$norm(nabla^2 f(x_k) v) >= (m/2) norm(v)$ near $x^*$, ensuring invertibility. Then express
$nabla^2 f(x_k)(x_(k+1) - x^*)$ as an integral of $(nabla^2 f(x_k) - nabla^2 f(x^* + t(x_k - x^*)))(x_k - x^*)$,
which cancels the linear error and leaves $(M/2) norm(x_k - x^*)^2$.

#proof[
  Set $rho = min(r, m / (2 M))$ and write $e_k = x_k - x^*$. Because $H^* > 0$ has smallest eigenvalue $m > 0$,
  $v^T H^* v >= m norm(v)^2$ (#part-ref(<co3-thm-spectral-real>, [Part IV, Chapter 5])), so Cauchy--Schwarz gives $norm(H^* v) >= m norm(v)$ for all
  $v in RR^n$. Whenever $norm(e_k) < rho$, $M$-Lipschitzness of $nabla^2 f$ gives
  $
    norm(nabla^2 f(x_k) v) >= norm(H^* v) - norm((nabla^2 f(x_k) - H^*) v) >= (m - M norm(e_k)) norm(v) >= (m / 2) norm(v).
  $
  Hence $nabla^2 f(x_k)$ is invertible (and positive definite, as $v^T nabla^2 f(x_k) v >= (m - M norm(e_k)) norm(v)^2 > 0$)
  with $norm(nabla^2 f(x_k)^(-1) w) <= (2 / m) norm(w)$. Since $grad f(x^*) = 0$, the fundamental theorem of calculus
  along $x^* + t e_k$ gives
  $
    grad f(x_k) = integral_0^1 nabla^2 f(x^* + t e_k) e_k dif t.
  $
  Multiplying $e_(k+1) = e_k - nabla^2 f(x_k)^(-1) grad f(x_k)$ by $nabla^2 f(x_k)$ yields
  $
    nabla^2 f(x_k) e_(k+1) = integral_0^1 (nabla^2 f(x_k) - nabla^2 f(x^* + t e_k)) e_k dif t.
  $
  Taking norms gives
  $
    norm(nabla^2 f(x_k) e_(k+1)) <= integral_0^1 M (1 - t) norm(e_k)^2 dif t = (M / 2) norm(e_k)^2,
  $
  and multiplying by $2 / m$ yields $norm(e_(k+1)) <= (M / m) norm(e_k)^2$. Because $(M / m) norm(e_k) < 1/2$,
  $norm(e_(k+1)) <= norm(e_k) / 2 < rho$, so induction keeps all iterates inside $B(x^*, rho)$.
]

== Stochastic Gradient <oc-u4-sec-sgd>

In statistical estimation and large-scale empirical risk minimization, $F(x) = E[f(x; xi)]$ is an expectation over
data samples $xi$, so computing $grad F(x_k)$ requires summing over huge datasets. Instead, stochastic gradient
methods draw a fresh noisy gradient estimate $g_k$ at each step.

#recall("Conditional expectation")[
  By #part-ref(<ps-u1-def-condexp>, [Part XI, Chapter 1]), given a sigma-algebra $cal(F)_k$ representing history up
  to iteration $k$, the conditional expectation $E[g_k | cal(F)_k]$ satisfies the tower law
  $E[E[g_k | cal(F)_k]] = E[g_k]$.
]

#definition("Stochastic gradient method and oracle assumptions")[
  Let $F : RR^n -> RR$ be differentiable and let $(cal(F)_k)_(k>=0)$ be an increasing filtration of histories with
  $x_k$ $cal(F)_k$-measurable. The _stochastic gradient method_ updates using a conditionally unbiased oracle $g_k$
  with conditional variance bounded by $sigma^2$:
  $
    forall k >= 0, quad E[g_k | cal(F)_k] &= grad F(x_k), \
    E[norm(g_k - grad F(x_k))^2 | cal(F)_k] &<= sigma^2, \
    x_(k+1) &= x_k - eta_k g_k.
  $
] <oc-u4-def-sgd>

Because individual samples $g_k$ contain zero-mean noise, single sample paths need not decrease $F(x_k)$ at every
step, and a constant step size $eta$ generally guarantees only an asymptotic error upper bound proportional to
$eta sigma^2$. That bound alone does *not* imply a strictly positive limit even when gradient noise is nonzero at
$x^*$: on $F(x) = x^2 / 2$ with $g(x) = x$ for $x != 0$ and $g(0) = plus.minus 1$ with equal probability, all
assumptions of @oc-u4-def-sgd hold with $sigma^2 = 1$, yet starting from $x_0 = 1$ with $eta = 1/2$ yields
$x_k = 2^(-k)$ deterministically and $F(x_k) -> 0$. Proving a strictly positive asymptotic floor requires a
separate lower-bound recursion, such as the persistent additive-noise model of @oc-u4-ex-sgd-quadratic.

#theorem("Noise floor for strongly convex stochastic gradient")[
  Suppose $F$ is $L$-smooth and $mu$-strongly convex with minimizer $x^*$, the stochastic gradient oracle satisfies
  the unbiasedness and variance-$sigma^2$ conditions of @oc-u4-def-sgd, and $0 < eta <= 1/L$. Then
  $
    E[F(x_k) - F(x^*)] <= (1 - mu eta)^k (F(x_0) - F(x^*)) + (L eta sigma^2) / (2 mu) quad (k >= 0).
  $
] <oc-u4-thm-sgd-floor>

*Proof strategy.* Apply @oc-u4-lem-descent to one stochastic step, take conditional expectation given $cal(F)_k$ to
decompose $E[norm(g_k)^2 | cal(F)_k] = norm(grad F(x_k))^2 + E[norm(g_k - grad F(x_k))^2 | cal(F)_k]$, bound
$norm(grad F(x_k))^2$ below by $2 mu (F(x_k) - F(x^*))$, and unroll the resulting linear scalar inequality.

#proof[
  By @oc-u4-lem-descent applied to $x_(k+1) = x_k - eta g_k$,
  $
    F(x_(k+1)) <= F(x_k) - eta grad F(x_k)^T g_k + (L eta^2 / 2) norm(g_k)^2.
  $
  Since $x_k$ is $cal(F)_k$-measurable and $E[g_k | cal(F)_k] = grad F(x_k)$,
  $
    E[norm(g_k)^2 | cal(F)_k]
      &= norm(grad F(x_k))^2 + E[norm(g_k - grad F(x_k))^2 | cal(F)_k] \
      &<= norm(grad F(x_k))^2 + sigma^2.
  $
  Taking conditional expectation and using $eta <= 1/L$ (so $eta(1 - L eta / 2) >= eta / 2$) gives
  $
    E[F(x_(k+1)) | cal(F)_k] <= F(x_k) - (eta / 2) norm(grad F(x_k))^2 + (L eta^2 sigma^2) / 2.
  $
  By the Polyak--#("\u{0141}")ojasiewicz bound $norm(grad F(x))^2 >= 2 mu (F(x) - F(x^*))$ proved in @oc-u4-thm-gd-strong,
  taking total expectations and writing $a_k = E[F(x_k) - F(x^*)]$ gives
  $
    a_(k+1) <= (1 - mu eta) a_k + (L eta^2 sigma^2) / 2.
  $
  Inducting on $k$ and summing the geometric series $sum_(j=0)^(k-1) (1 - mu eta)^j <= 1 / (mu eta)$ yields
  $a_k <= (1 - mu eta)^k a_0 + (L eta sigma^2) / (2 mu)$.
]

#example("Constant-step noise floor on a scalar noisy quadratic")[
  Let $F(x) = (1/2) x^2$ ($L = mu = 1$, $x^* = 0$) with $g_k = x_k + xi_k$, where $xi_k$ are i.i.d. with mean $0$
  and variance $sigma^2 > 0$. For constant step $0 < eta < 2$, $x_(k+1) = (1 - eta) x_k - eta xi_k$, so taking
  expectations of $x_(k+1)^2$ gives $E[x_(k+1)^2] = (1 - eta)^2 E[x_k^2] + eta^2 sigma^2$. Because $(1 - eta)^2 < 1$,
  $E[F(x_k)] -> (eta sigma^2) / (2(2 - eta)) > 0$ as $k -> infinity$. Unlike the upper bound in
  @oc-u4-thm-sgd-floor alone---which can still allow convergence to $0$, even with noise supported at $x^*$ as in
  the remark above---this persistent additive-noise recursion proves a strictly positive asymptotic floor of order
  $eta sigma^2$ unless $eta$ shrinks.
] <oc-u4-ex-sgd-quadratic>

A classical *sufficient* condition for eliminating the constant-step floor (yielding, for example, $L^2$ and
almost-sure convergence under standard regularity) is the Robbins--Monro schedule $sum_k eta_k = infinity$ (so
iterates can travel arbitrarily far) and $sum_k eta_k^2 < infinity$ (so accumulated noise variance stays finite).
Square-summability is *not* necessary for convergence in expectation: on the additive-noise quadratic of
@oc-u4-ex-sgd-quadratic with $eta_k = 1 / sqrt(k + 1)$ (where $sum_k eta_k^2 = infinity$), setting $v_k = E[x_k^2]$
gives $v_(k+1) = (1 - eta_k)^2 v_k + eta_k^2 sigma^2 <= (1 - eta_k) v_k + eta_k epsilon sigma^2$ once
$eta_k <= epsilon$; since $sum_k eta_k = infinity$, iterating yields $limsup_(k -> infinity) v_k <= epsilon sigma^2$
for every $epsilon > 0$, hence $E[F(x_k)] = v_k / 2 -> 0$. Beware, moreover, that
an upper bound $eta_k = O(1/(mu k))$ together with both series conditions is *not* enough to achieve $O(1/k)$:
on the noiseless quadratic $F(x) = x^2 / 2$ ($mu = L = 1$, $x^* = 0$) with $eta_k = 1/(4k)$ ($k >= 1$), we have
$x_(k+1) = product_(j=1)^k (1 - 1/(4j)) x_1$. Since $log(1 - t) >= -t - t^2$ for $0 < t <= 1/4$ and
$sum_(j=1)^k 1/(4j) <= (1 + log k)/4$, the product decays only as $k^(-1/4)$, leaving
$F(x_k) - F(0) = x_k^2 / 2 = Theta(k^(-1/2))$ instead of $O(1/k)$. Obtaining $O(1/k)$ requires a sufficiently large
constant in the $1/(mu k)$ schedule.

#proposition("Diminishing-step convergence for strongly convex SGD")[
  Under the hypotheses of @oc-u4-thm-sgd-floor on $RR^n$ with $n >= 1$ (so $0 < mu <= L$), put
  $k_0 = ceil(2 L / mu) >= 2$ and choose $eta_k = 2 / (mu (k + k_0))$ for all $k >= 0$ (so
  $0 < eta_k <= 1/L$, $sum_k eta_k = infinity$, and $sum_k eta_k^2 < infinity$). With
  $nu = max(k_0 (F(x_0) - F(x^*)), thin (2 L sigma^2) / mu^2)$,
  $
    E[F(x_k) - F(x^*)] <= nu / (k + k_0) quad (k >= 0).
  $
] <oc-u4-prop-sgd-diminishing>

#proof[
  Because $mu <= L$ (@oc-u4-thm-gd-strong), $k_0 = ceil(2 L / mu) >= 2$, and for every $k >= 0$ we have
  $eta_k = 2 / (mu (k + k_0)) <= 2 / (mu (2 L / mu)) = 1/L$. Substituting $eta_k$ into the one-step recursion
  $a_(k+1) <= (1 - mu eta_k) a_k + (L eta_k^2 sigma^2) / 2$ established in @oc-u4-thm-sgd-floor (for
  $a_k = E[F(x_k) - F(x^*)]$) gives, with $m = k + k_0 >= 2$,
  $
    a_(k+1) <= (1 - 2 / m) a_k + (2 L sigma^2) / (mu^2 m^2).
  $
  We induct on $k >= 0$. At $k = 0$, $a_0 <= nu / k_0$ by definition of $nu$. Assuming $a_k <= nu / m$ and noting
  that $1 - 2/m >= 0$ and $(2 L sigma^2) / mu^2 <= nu$, we obtain
  $
    a_(k+1) <= ((m - 2) / m) (nu / m) + nu / m^2 = ((m - 1) / m^2) nu < nu / (m + 1),
  $
  since $(m - 1)(m + 1) = m^2 - 1 < m^2$. Hence $a_(k+1) <= nu / (k + 1 + k_0)$, completing the induction.
]

Without strong convexity, an arbitrary diminishing schedule satisfying $sum_k eta_k = infinity$ and
$sum_k eta_k^2 < infinity$ still does not automatically achieve $O(1/sqrt(k))$: taking
$eta_k = 1 - (k / (k + 1))^(1/8) tilde.op 1/(8 k)$ ($k >= 1$) on the convex objective $F(x, y) = x^2 / 2$ or
the smooth nonconvex objective $F(x, y) = x^2 / 2 + 1 - cos y$ from $(1, 0)$ with zero noise gives
$x_k = k^(-1/8)$ and $y_k = 0$, leaving both $F(x_k, y_k) - F^*$ and $norm(grad F(x_k, y_k))^2$ of order
$Theta(k^(-1/4))$. Achieving $O(1/sqrt(K))$ over a horizon of $K$ steps uses an explicit $Theta(1/sqrt(K))$ step
size paired with boundedness and iterate averaging or randomization:
- *Convex with bounded stochastic gradients ($E[norm(g_k)^2 | cal(F)_k] <= G^2$) and $norm(x_0 - x^*) <= D$:*
  taking $eta = D / (G sqrt(K))$ gives $E[F(overline(x)_K) - F(x^*)] <= (D G) / sqrt(K)$ at the Polyak--Ruppert
  average $overline(x)_K = (1/K) sum_(k=0)^(K-1) x_k$ (and similarly with projected updates
  $x_(k+1) = op("proj")_C (x_k - eta_k g_k)$ and $eta_k = D / (G sqrt(k + 1))$ on a closed convex domain $C$
  of diameter $D$, see #link(<oc-ref-4>)[[4, #("\u{00A7}")#("\u{00A7}")2--3]]).
- *Smooth nonconvex ($L$-smooth $F$ bounded below by $F_*$ with variance bound $sigma^2 > 0$):* taking
  $eta = min(1/L, thin sqrt((2 (F(x_0) - F_*)) / (L sigma^2 K)))$ (or $eta = 1/L$ if $sigma = 0$) yields
  $(1/K) sum_(k=0)^(K-1) E[norm(grad F(x_k))^2] = O(1/sqrt(K))$---equivalently, $E[norm(grad F(x_R))^2] = O(1/sqrt(K))$
  for an index $R$ drawn uniformly from ${0, dots, K - 1}$ (and hence $min_(0 <= k < K) E[norm(grad F(x_k))^2] = O(1/sqrt(K))$).

== Methods Compared <oc-u4-sec-compared>

Each iterative method trades per-step oracle cost and Hessian information against curvature assumptions and
worst-case convergence scope.

#data-table(
  (
    ([Gradient descent], [$L$-smooth convex], [1 gradient], [$O(1/k)$], [Drops to stationarity if nonconvex]),
    ([Gradient descent], [$L$-smooth, $mu$-strongly convex], [1 gradient], [$(1 - mu/L)^k$], [Slows when $L/mu$ is large]),
    ([Nesterov acceleration], [$L$-smooth convex], [1 gradient], [$O(1/k^2)$], [Nonmonotone; fragile to noise]),
    ([Proximal gradient], [$L$-smooth $f$ + convex $g$], [1 grad + $op("prox")_(eta g)$], [$O(1/k)$], [Requires tractable $op("prox")$]),
    ([Subgradient], [$G$-Lipschitz convex], [1 subgradient], [$O(1/sqrt(k))$], [Nonmonotone; uses averaging]),
    ([Newton's method], [$C^2$, $nabla^2 f(x^*) > 0$, Lip. $nabla^2 f$], [Grad + Hessian solve], [Local quadratic], [Needs globalization far from $x^*$]),
    ([Stochastic gradient], [$L$-smooth, $mu$-SC, unbiased $sigma^2$], [1 noisy gradient], [Bound $O(eta sigma^2)$], [$eta_k = 2/(mu(k + k_0))$ gives $O(1/k)$]),
  ),
  columns: (1.15fr, 1.35fr, 1.05fr, 0.95fr, 1.4fr),
  header: ([Method], [Key hypotheses], [Oracle / step], [Rate], [Primary caveat]),
  size: 8.5pt,
  inset: 4pt,
)

#key-idea[
  Optimization algorithms convert objective regularity into exact convergence guarantees: gradient Lipschitz
  smoothness supplies the descent lemma ($O(1/k)$ convex, $(1 - mu/L)^k$ strongly convex); momentum achieves
  $O(1/k^2)$; proximal maps preserve $O(1/k)$ on composite nonsmooth objectives; local positive-definite curvature
  yields quadratic Newton steps; and stochastic gradients trade per-iteration cost for a step-size-controlled
  variance floor.
]

#reference-note[
  Gradient descent and Newton's method follow Boyd and Vandenberghe #link(<oc-ref-1>)[[1, Ch. 9]] and Stanford EE364b #link(<oc-ref-2>)[[2, slides 1--9]].
  Nesterov's accelerated method follows #link(<oc-ref-2>)[[2, slides 1--9]]; proximal gradient and soft thresholding follow Parikh and
  Boyd #link(<oc-ref-3>)[[3, slides 2--22]]; stochastic gradient follows Boyd, Mutapcic, and Duchi #link(<oc-ref-4>)[[4, #("\u{00A7}")#("\u{00A7}")1--3]]. All theorems in this
  chapter are proved in full above.
]

== Exercises

#exercise("Descent lemma and step size (foundational)")[
  For $f(x) = x^2 / 2$, determine its smallest global gradient Lipschitz constant and verify the descent inequality
  with equality for some pairs. What happens to a gradient step if $eta > 2$?
] <oc-u4-exer-descent>

#exercise("Strongly convex rate")[
  For $f(x) = mu x^2 / 2$, compute gradient descent exactly with step $1/L$ for $L >= mu > 0$. Compare the
  function-value ratio with $(1 - mu / L)^k$.
] <oc-u4-exer-strong-rate>

#exercise("Proximal operator of a half-line")[
  Compute $op("prox")_(tau delta_[0, infinity))(z)$ and show it is projection onto the half-line. State its
  optimality condition.
] <oc-u4-exer-prox>

#exercise("Newton step and globalization")[
  Apply Newton's method to $f(x) = x^4 / 4$ from $x_0 != 0$. Find the recurrence and discuss local versus global
  convergence. Why is the Hessian condition at the minimizer degenerate?
] <oc-u4-exer-newton>

#exercise("Stochastic noise floor")[
  In the strongly convex SGD theorem, explain what happens to the stated error bound as $eta arrow.b 0$ and as
  $k -> infinity$. Why does taking $eta = 0$ invalidate the convergence interpretation?
] <oc-u4-exer-sgd>

#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/parts/06-real-analysis/lib.typ": reading-guide

= Differentiation and Taylor's Theorem <ra-u03>

Continuity tells us that nearby inputs produce nearby outputs, not *how fast* a function
changes or which linear map best approximates it near a point. In one variable, informal
calculus computes tangent slopes and higher Taylor polynomials by mechanical rules, yet
extracting global consequences---proving that a function with zero derivative is constant,
bounding increments by derivative maxima, or controlling polynomial remainder errors---requires
connecting local derivatives back to extreme values on compact intervals.

In several variables, a second failure emerges. One might expect a map $f : RR^n -> RR^m$ to
be well approximated near $a$ whenever all its one-variable partial derivatives exist at $a$,
yet partial derivatives alone fail to guarantee even continuity along diagonal lines. What
replaces the difference quotient on $RR^n$, when do partial derivatives assemble into a true
linear approximation, and when can a nonlinear system $f(x) = y$ be solved locally by
inverting its Jacobian matrix?

#prerequisites[
  - *Formal Part VI Core:* Real completeness, sequences, and series (@ra-u01-def-complete,
    @ra-u01-thm-cauchy-criterion, @ra-u01-ex-geometric); metric limits, sequential
    continuity, extreme values on compact sets, and Banach's contraction mapping theorem
    (@ra-u02-def-limit, @ra-u02-prop-sequential, @ra-u02-thm-extreme,
    @ra-u02-thm-banach-contraction).
  - *Formal linear algebra:* Finite-dimensional vector spaces, linear maps, matrices, and
    invertibility from Part IV (#part-ref(<co3-unit-modules>, [Part IV, Chapter 3]) and
    #part-ref(<co3-unit-operators>, [Part IV, Chapter 5])).
  - *Informal intuition (for motivation only):* Tangent lines, directional slopes, and Taylor
    series from undergraduate calculus motivate definitions and are never used inside Core
    proofs.
]

#reading-guide((
  ([Derivative and differentiability], [Rock, *Arbitrarily Close*, Ch. 5, *Limits and Derivatives*], [Taylor and mean-value arguments here], [#("\u{00A7}")3.1]),
  ([Rolle and mean-value theorems], [Rock, Ch. 5, Mean Value Theorem sections], [Complete proofs in this chapter], [#("\u{00A7}")3.2]),
  ([Taylor expansion and remainder], [Rock, Ch. 5], [Axler, Ch. 4 for Lebesgue differentiation], [#("\u{00A7}")3.3]),
  ([Multivariable differentiation, Jacobians, and IFT], [Core self-contained construction], [Supports Parts VII, VIII, IX, XIII, and XIV], [#("\u{00A7}")3.4]),
))

== Derivative and local approximation <ra-u03-sec-derivative>

In one variable, the derivative measures the limiting slope of secant chords through $(a, f(a))$.
Equivalently, it singles out the unique linear function $h |-> f'(a) h$ whose error shrinks
strictly faster than $|h|$ as $h -> 0$---a reformulation that will generalize directly to
$RR^n$.

#definition("Derivative")[
  Let $f : I -> RR$ be defined on an open neighborhood of $a in RR$. Its _derivative_ at $a$
  is
  $
    f'(a) = lim_(h -> 0) (f(a + h) - f(a))/h,
  $
  when this limit exists in $RR$. The function is _differentiable_ on an open set if this
  limit exists at every point of the set (and differentiable on $[a, b]$ when it exists on
  $(a, b)$, with one-sided limits at the endpoints when needed).
] <ra-u03-def-derivative>

To express remainder bounds cleanly, write $r(h) = o(h)$ as $h -> 0$ when $r(h)/h -> 0$ (for
$h != 0$, with $r(0) = 0$), and write $r(h) = O(h)$ when there exist $C >= 0$ and $delta > 0$
such that $|r(h)| <= C |h|$ for all $|h| < delta$ (similarly $O(h^2)$ means bounded by
$C |h|^2$ near $0$). Setting $r(h) = f(a + h) - f(a) - f'(a) h$, the definition of $f'(a)$
says precisely that
$
  f(a + h) = f(a) + f'(a) h + o(h) quad (h -> 0).
$

#example("Polynomial approximation versus wild oscillation")[
  + For $f(x) = x^2$, $f(a + h) - f(a) - 2 a h = h^2$. Since $h^2 / abs(h) = abs(h) -> 0$, we have
    $f(a + h) = a^2 + 2 a h + o(h)$ and $f'(a) = 2 a$.
  + For $g(x) = x^2 sin(1/x)$ ($x != 0$) and $g(0) = 0$ (assuming standard boundedness of
    $sin$), $abs(g(h)/h) <= abs(h) -> 0$ gives $g'(0) = 0$, whereas for $x != 0$,
    $g'(x) = 2 x sin(1/x) - cos(1/x)$ has no limit as $x -> 0$. Thus a derivative $g'$ need
    not be continuous.
] <ra-u03-ex-oscillating-deriv>

*Proof strategy.* To establish the sum, product, chain, and quotient rules in one unified
step, rewrite each differentiability hypothesis in first-order expansion form
$f(a + h) = f(a) + f'(a) h + o(h)$. Expanding algebraic combinations isolates the linear
term from $O(h^2)$ and $o(h)$ errors, and for the chain rule writing $g(f(a) + k) - g(f(a))$
directly avoids dividing by $k = f(a + h) - f(a)$ when $k$ vanishes near $a$.

#theorem("Elementary differentiation rules")[
  If $f$ and $g$ are differentiable at $a$, then
  $
    (f + g)'(a) &= f'(a) + g'(a), \
    (f g)'(a) &= f'(a) g(a) + f(a) g'(a).
  $
  If $f$ is differentiable at $a$ and $g$ at $f(a)$, then
  $
    (g compose f)'(a) = g'(f(a)) f'(a).
  $
  If $f$ and $g$ are differentiable at $a$ and $g(a) != 0$, then
  $
    (f / g)'(a) = (f'(a) g(a) - f(a) g'(a)) / g(a)^2.
  $
] <ra-u03-thm-derivative-rules>

#proof[
  Multiplying the difference-quotient limits by $h$ gives
  $
    f(a + h) - f(a) &= f'(a) h + o(h), \
    g(a + h) - g(a) &= g'(a) h + o(h).
  $
  Adding proves the sum rule. Expanding the product difference gives
  $
    f(a + h) g(a + h) - f(a) g(a) &= g(a)(f(a + h) - f(a)) \
      &+ f(a)(g(a + h) - g(a)) \
      &+ (f(a + h) - f(a))(g(a + h) - g(a)).
  $
  Because $(f(a + h) - f(a))/h -> f'(a)$ and $(g(a + h) - g(a))/h -> g'(a)$, the final
  product divided by $h$ equals $h dot ((f(a+h)-f(a))/h) ((g(a+h)-g(a))/h) -> 0$; dividing by
  $h$ and passing to the limit proves the product rule.

  For the chain rule put $k(h) = f(a + h) - f(a) = f'(a) h + o(h)$, so $k(h) = O(h)$ and
  $k(h) -> 0$ as $h -> 0$. Define the auxiliary function $epsilon_g (k) = (g(f(a) + k) -
  g(f(a)))/k - g'(f(a))$ for $k != 0$ and $epsilon_g (0) = 0$; differentiability of $g$ at
  $f(a)$ says $epsilon_g (k) -> 0$ as $k -> 0$, and for every $k$ near $0$,
  $
    g(f(a) + k) - g(f(a)) = g'(f(a)) k + epsilon_g (k) k.
  $
  Substituting $k = k(h)$ and dividing by $h != 0$ yields
  $
    (g(f(a + h)) - g(f(a)))/h = g'(f(a)) k(h)/h + epsilon_g (k(h)) k(h)/h -> g'(f(a)) f'(a),
  $
  because $k(h) -> 0$ forces $epsilon_g (k(h)) -> 0$ while $k(h)/h -> f'(a)$ stays bounded.

  Finally, if $g(a) != 0$, differentiability of $g$ implies $g$ is continuous at $a$ (by
  @ra-u03-prop-diff-cont below, which relies only on @ra-u03-def-derivative), so $g(a + h)$
  is nonzero near $0$ and
  $
    ((1/g)(a + h) - (1/g)(a))/h &= -(g(a + h) - g(a)) / (h g(a + h) g(a)) \
      &-> -g'(a) / g(a)^2.
  $
  Applying the product rule to $f dot (1/g)$ proves the quotient rule.
]

#proposition("Differentiability implies continuity")[
  If $f'(a)$ exists, then $f$ is continuous at $a$.
] <ra-u03-prop-diff-cont>

#proof[
  For $h != 0$, write $f(a + h) - f(a) = h dot ((f(a + h) - f(a))/h)$. As $h -> 0$, the
  difference quotient tends to $f'(a)$ while $h -> 0$, so $f(a + h) - f(a) -> 0 dot f'(a) = 0$.
]

The implication in @ra-u03-prop-diff-cont is strictly one-way (@ra-u03-ex-absolute):
continuity asks only that $f(a + h) - f(a) -> 0$, whereas differentiability demands the
stronger linear expansion $f(a + h) = f(a) + f'(a) h + o(h)$.

#example("A continuous function need not be differentiable")[
  The function $f(x) = |x|$ is continuous at $0$, because $|f(h) - f(0)| = |h| -> 0$, but the
  right and left difference quotients are $+1$ and $-1$, so $f'(0)$ does not exist. The two
  one-sided slopes disagree; continuity alone does not impose a linear local approximation.
] <ra-u03-ex-absolute>

== Rolle's theorem and the mean-value theorem <ra-u03-sec-mvt>

The derivative at one point gives only local behavior. Bridging from pointwise slopes to
global monotonicity and increment bounds rests on compactness of $[a, b]$ via the extreme
value theorem (@ra-u02-thm-extreme).

#theorem("Rolle's theorem")[
  Let $a < b$. If $f : [a, b] -> RR$ is continuous, differentiable on $(a, b)$, and
  $f(a) = f(b)$, then there is $c in (a, b)$ with $f'(c) = 0$.
] <ra-u03-thm-rolle>

#proof[
  By the extreme value theorem (@ra-u02-thm-extreme), $f$ attains a maximum and a minimum on
  the compact interval $[a, b]$. If both equal $f(a) = f(b)$, then $f$ is constant and every
  $c in (a, b)$ satisfies $f'(c) = 0$. Otherwise at least one extremum differs from
  $f(a) = f(b)$ and is therefore attained at an interior point $c in (a, b)$. Suppose $f$
  attains a maximum at $c$ (the minimum case is identical). For small $h > 0$,
  $(f(c + h) - f(c))/h <= 0$, whereas for small $h < 0$, $(f(c + h) - f(c))/h >= 0$. Since
  $f'(c)$ exists, both one-sided limits equal $f'(c)$, forcing $0 <= f'(c) <= 0$ and thus
  $f'(c) = 0$.
]

Subtracting the secant chord joining $(a, f(a))$ to $(b, f(b))$ turns any differentiable
function into one with equal endpoint values, reducing the mean-value theorem to Rolle.

#theorem("Mean-value theorem")[
  Let $a < b$. If $f : [a, b] -> RR$ is continuous and differentiable on $(a, b)$, then some
  $c in (a, b)$ satisfies
  $
    f'(c) = (f(b) - f(a)) / (b - a).
  $
] <ra-u03-thm-mvt>

#proof[
  Define $g(x) = f(x) - f(a) - (x - a)(f(b) - f(a))/(b - a)$ on $[a, b]$. Then $g$ is
  continuous on $[a, b]$, differentiable on $(a, b)$, and satisfies $g(a) = 0 = g(b)$. By
  @ra-u03-thm-rolle, there exists $c in (a, b)$ with $0 = g'(c) = f'(c) - (f(b) - f(a))/(b - a)$.
]

#corollary("Derivative bounds control increments")[
  If $|f'(x)| <= M$ on $(a, b)$ and $f$ is continuous on $[a, b]$, then
  $|f(b) - f(a)| <= M (b - a)$. If $f'(x) >= 0$ throughout an interval, then $f$ is
  nondecreasing there.
] <ra-u03-cor-mvt>

#proof[
  For any $x < y$ in the interval, @ra-u03-thm-mvt supplies $c in (x, y)$ with
  $f(y) - f(x) = f'(c)(y - x)$. Taking absolute values gives $|f(b) - f(a)| <= M(b - a)$,
  and $f'(c) >= 0$ gives $f(x) <= f(y)$.
]

#example("A Lipschitz estimate for the exponential")[
  On $[-R, R]$, the mean-value theorem gives $|e^x - e^y| <= e^R |x - y|$, establishing
  Lipschitz (and hence uniform) continuity with a constant that depends on $R$. No single
  global Lipschitz constant exists on $RR$, because the derivative $e^x$ is unbounded there.
] <ra-u03-ex-exp>

== Taylor's theorem <ra-u03-sec-taylor>

When $f$ has $n + 1$ derivatives, matching derivatives up to order $n$ at a center $c in [a, b]$ produces the
Taylor polynomial of order $n$, $P_n (t) = sum_(k=0)^n (f^((k))(c)/k!)(t - c)^k$. Repeatedly
applying Rolle's theorem measures the exact error.

*Proof strategy.* Given $c, x in [a, b]$ with $c != x$, match the error $f(x) - P_n (x)$ at $t = x$ using a scalar
multiple $A (t - c)^(n+1)$ so that the residual $F(t) = f(t) - P_n (t) - A (t - c)^(n+1)$
vanishes at both $c$ and $x$. Since $F, F', dots, F^((n))$ all vanish at $c$, $n + 1$
successive applications of Rolle's theorem on the closed interval between $c$ and $x$ produce
an interior point $xi$ strictly between $c$ and $x$ where $F^((n+1))(xi) = 0$, pinning down
$A = f^((n+1))(xi) / (n + 1)!$.

#theorem("Taylor's theorem with Lagrange remainder")[
  Suppose $f$ has continuous derivatives through order $n$ on $[a, b]$ (with one-sided
  derivatives at the endpoints as in @ra-u03-def-derivative) and an $(n + 1)$st
  derivative on $(a, b)$. For any $c, x in [a, b]$ with $c != x$, there exists $xi$
  strictly between $c$ and $x$ (hence $xi in (a, b)$) such that
  $
    f(x) = sum_(k=0)^n f^((k))(c) (x - c)^k / k! + f^((n+1))(xi) (x - c)^(n+1) / (n + 1)!.
  $
] <ra-u03-thm-taylor>

#proof[
  Let $P_n (t) = sum_(k=0)^n f^((k))(c) (t - c)^k / k!$, and fix $c, x in [a, b]$ with
  $c != x$. Choose $A in RR$ so that
  $
    F(t) = f(t) - P_n (t) - A (t - c)^(n+1)
  $
  satisfies $F(x) = 0$. By construction, $P_n^((k))(c) = f^((k))(c)$ for $0 <= k <= n$, and
  every derivative of $(t - c)^(n+1)$ of order $k <= n$ vanishes at $t = c$; thus
  $F(c) = F'(c) = dots = F^((n))(c) = 0$.

  Set $xi_0 = x$. For each $j = 0, dots, n$, the function $F^((j))$ is continuous on the closed
  interval with endpoints $c$ and $xi_j$ and differentiable in its interior. It vanishes at
  $c$ by construction and at $xi_j$ by the choice of $A$ for $j = 0$ or by the preceding
  Rolle step for $j >= 1$. Thus @ra-u03-thm-rolle gives $xi_(j+1)$ strictly between $c$ and
  $xi_j$ with $F^((j+1))(xi_(j+1)) = 0$. In particular, $xi = xi_(n+1)$ lies strictly
  between $c$ and $x$ and satisfies $F^((n+1))(xi) = 0$.

  Because $P_n$ has degree at most $n$, $P_n^((n+1)) equiv 0$, while the $(n + 1)$st
  derivative of $A (t - c)^(n+1)$ is $A (n + 1)!$. Thus
  $0 = f^((n+1))(xi) - A (n + 1)!$, so $A = f^((n+1))(xi)/(n + 1)!$, and $F(x) = 0$ gives
  the stated expansion.
]

#example("The exponential series with an explicit error")[
  Applying @ra-u03-thm-taylor on $[-R, R]$ with center $c = 0$ gives
  $
    e^x = sum_(k=0)^n x^k / k! + e^xi x^(n+1) / (n + 1)!
  $
  for every $x in [-R, R]$ (trivial at $x = 0$, and with some $xi$ strictly between $0$ and
  $x$ when $x != 0$, covering both $x > 0$ and $x < 0$). On $|x| <= R$, the remainder is
  bounded by $e^R R^(n+1) / (n + 1)!$, independently of $x$, and tends to zero as
  $n -> infinity$ (by the ratio test, since consecutive terms shrink by $R / (n + 2) -> 0$).
  Thus the power series $sum_(k=0)^infinity x^k / k!$ equals $e^x$ and converges uniformly
  on every bounded interval (though not uniformly on all of $RR$, since the partial sums
  are polynomials).
] <ra-u03-ex-taylor-exp>

#remark("What the mean-value theorem does not say")[
  A derivative $f'$ need not be continuous (@ra-u03-ex-oscillating-deriv), and the
  mean-value theorem assumes only differentiability on the open interval and continuity at
  its endpoints. It does not justify differentiating a pointwise limit: a general interchange
  theorem needs further hypotheses, such as uniform convergence of the derivatives. Although
  the mean-value theorem does not assert that $f'$ has the intermediate-value property, every
  derivative has that property by a separate theorem (Darboux's theorem: if $f'(a) < c < f'(b)$,
  minimizing $f(t) - c t$ on $[a, b]$ locates an interior minimum $xi$ with $f'(xi) = c$).
]

== Multivariable Differentiation, Jacobians, and the Inverse Function Theorem <ra-u03-sec-multivariable>

We now move from $RR -> RR$ to maps $f : U -> RR^m$ on an open set $U subset.eq RR^n$. Here
the difference quotient $(f(a + h) - f(a)) / h$ makes no sense because $h$ is a vector in
$RR^n$. Differentiating one coordinate at a time yields partial derivatives, yet as we will
immediately see, existence of all partial derivatives does not even imply continuity. Instead,
the right multivariable concept generalizes the *first-order linear approximation* form
$f(a + h) = f(a) + L(h) + o(norm(h))$, where $L : RR^n -> RR^m$ is a linear map.

First we fix norms on $RR^n$ and on matrices $M_(m times n)(RR)$. For $x, y in RR^n$, let
$lr(chevron.l x, y chevron.r) = sum_(i=1)^n x_i y_i$ and $norm(x)_2 = sqrt(lr(chevron.l x, x chevron.r))$.
Lagrange's identity
$
  norm(x)_2^2 norm(y)_2^2 - lr(chevron.l x, y chevron.r)^2 = sum_(1 <= i < j <= n) (x_i y_j - x_j y_i)^2 >= 0
$
yields the Euclidean Cauchy--Schwarz inequality $abs(lr(chevron.l x, y chevron.r)) <= norm(x)_2 norm(y)_2$
and hence the triangle inequality $norm(x + y)_2 <= norm(x)_2 + norm(y)_2$. For any linear
map $A : RR^n -> RR^m$ with standard matrix $(a_(i j))$, its _operator norm_ is
$
  norm(A) = sup_(norm(v)_2 <= 1) norm(A v)_2.
$
By Cauchy--Schwarz applied to each row of $A$,
$
  norm(A v)_2^2 = sum_(i=1)^m (sum_(j=1)^n a_(i j) v_j)^2 <= (sum_(i=1)^m sum_(j=1)^n a_(i j)^2) norm(v)_2^2,
$
so $max_(i, j) |a_(i j)| <= norm(A) <= (sum_(i, j) a_(i j)^2)^(1/2) <= sqrt(m n) max_(i, j) |a_(i j)|$.
Consequently $norm(A v)_2 <= norm(A) norm(v)_2$, $norm(A B) <= norm(A) norm(B)$ whenever the
composite is defined, convergence in operator norm is equivalent to entrywise convergence,
and $M_(m times n)(RR)$ is complete under $norm(dot)$ by @ra-u01-thm-cauchy-criterion.

#definition("Fr\u{00E9}chet derivative, partial derivatives, and Jacobian matrix")[
  Let $U subset.eq RR^n$ be open, $a in U$, and $f : U -> RR^m$.
  + The map $f$ is _(Fr#("\u{00E9}")chet) differentiable at $a$_ if there exists a linear map
    $L : RR^n -> RR^m$ such that
    $
      lim_(h -> 0) norm(f(a + h) - f(a) - L h)_2 / norm(h)_2 = 0.
    $
    When such an $L$ exists it is unique (if $L_1, L_2$ both satisfy the limit, testing
    $h = t v$ as $t -> 0$ gives $(L_1 - L_2) v = 0$ for every $v in RR^n$), and we denote it by
    $D f(a)$, the _Fr#("\u{00E9}")chet derivative_ (or _differential_) of $f$ at $a$.
  + Writing $f = (f_1, dots, f_m)$ and denoting the standard basis of $RR^n$ by
    $e_1, dots, e_n$, the _$j$-th partial derivative_ of $f_i$ at $a$ is
    $
      partial_j f_i (a) = (partial f_i)/(partial x_j)(a) = lim_(t -> 0) (f_i (a + t e_j) - f_i (a))/t,
    $
    when this one-variable limit exists. When all partials exist at $a$, the _Jacobian matrix_
    of $f$ at $a$ is the $m times n$ matrix $J f(a) = (partial_j f_i (a))_(1 <= i <= m, 1 <= j <= n)$.
    For $m = 1$, the column vector $nabla f(a) = (partial_1 f(a), dots, partial_n f(a))^T$ is
    the _gradient_ of $f$ at $a$.
  + We write $f in C^1(U, RR^m)$ if $D f(x)$ exists at every $x in U$ and the map
    $x |-> D f(x)$ from $U$ to $M_(m times n)(RR)$ is continuous. Inductively, for $k >= 2$,
    $f in C^k (U, RR^m)$ if $f in C^1(U, RR^m)$ and every partial derivative $partial_j f_i$
    belongs to $C^(k-1)(U, RR)$ (and $C^infinity$ if $C^k$ for all $k >= 1$).
] <ra-u03-def-frechet>

Unpacking @ra-u03-def-frechet reveals two immediate properties. First, if $f$ is Fr#("\u{00E9}")chet
differentiable at $a$, then $norm(f(a + h) - f(a))_2 <= norm(D f(a)) norm(h)_2 + o(norm(h)_2) -> 0$,
so $f$ is continuous at $a$. Second, testing $h = t e_j$ ($t -> 0$) shows that every partial
derivative $partial_j f_i (a)$ exists and equals the $(i, j)$-entry of $D f(a)$ in the
standard bases: whenever $D f(a)$ exists, its standard matrix *must* be the Jacobian $J f(a)$.

#example("Computing a Jacobian and why partial derivatives alone are not enough")[
  + Let $f : RR^2 -> RR^2$ be $f(x, y) = (x^2 - y^2, 2 x y)$. At $(x, y) in RR^2$, its
    Jacobian matrix is
    $
      J f(x, y) = mat(2 x, -2 y; 2 y, 2 x).
    $
    For $h = (h_1, h_2)$, expanding $f(x + h_1, y + h_2) - f(x, y) - J f(x, y) h$ yields
    $(h_1^2 - h_2^2, 2 h_1 h_2)$, whose Euclidean norm is exactly $h_1^2 + h_2^2 = norm(h)_2^2$.
    Dividing by $norm(h)_2$ gives $norm(h)_2 -> 0$, verifying $D f(x, y) = J f(x, y)$.
  + Conversely, define $g : RR^2 -> RR$ by $g(x, y) = x y / (x^2 + y^2)$ for $(x, y) != (0, 0)$
    and $g(0, 0) = 0$. Because $g(t, 0) = 0 = g(0, t)$ for all $t in RR$, both partial
    derivatives exist at the origin and satisfy $partial_1 g(0, 0) = partial_2 g(0, 0) = 0$.
    Yet along the line $y = x != 0$, $g(x, x) = 1/2$, so $g$ is discontinuous at $(0, 0)$ and
    cannot be Fr#("\u{00E9}")chet differentiable there. Even continuity does not rescue bare partials:
    $phi(x, y) = (x y) / sqrt(x^2 + y^2)$ ($phi(0, 0) = 0$) is continuous at $(0, 0)$ with
    $partial_1 phi(0, 0) = partial_2 phi(0, 0) = 0$, yet $phi(t, t)/t = op("sgn")(t)/sqrt(2)$
    has no linear approximation.
] <ra-u03-ex-partials-fail>

The first major theorem of multivariable calculus is the chain rule, whose proof mirrors the
one-variable $o(h)$ argument with operator norms replacing scalars.

#theorem("Multivariable chain rule")[
  Let $U subset.eq RR^n$ and $V subset.eq RR^m$ be open, let $f : U -> V$ be Fr#("\u{00E9}")chet
  differentiable at $a in U$, and let $g : V -> RR^p$ be Fr#("\u{00E9}")chet differentiable at
  $b = f(a) in V$. Then $g compose f : U -> RR^p$ is Fr#("\u{00E9}")chet differentiable at $a$, with
  $
    D(g compose f)(a) = D g(f(a)) compose D f(a),
    quad text("equivalently") quad J(g compose f)(a) = J g(f(a)) J f(a).
  $
] <ra-u03-thm-chain-rule>

#proof[
  Put $A = D f(a)$ and $B = D g(b)$. Define remainder maps $r_f (h) = f(a + h) - f(a) - A h$
  and $r_g (k) = g(b + k) - g(b) - B k$, with $r_f (0) = 0$ and $r_g (0) = 0$. By
  differentiability, $norm(r_f (h))_2 / norm(h)_2 -> 0$ as $h -> 0$, and there is $delta > 0$
  such that $norm(r_f (h))_2 <= norm(h)_2$ whenever $norm(h)_2 < delta$. Putting
  $k(h) := f(a + h) - f(a) = A h + r_f (h)$ therefore gives
  $
    norm(k(h))_2 <= (norm(A) + 1) norm(h)_2 -> 0 quad (h -> 0).
  $
  Expanding the composite increment gives
  $
    g(f(a + h)) - g(f(a)) - B A h \
    &= g(b + k(h)) - g(b) - B k(h) + B(k(h) - A h) \
    &= r_g (k(h)) + B r_f (h).
  $
  For the second term, $norm(B r_f (h))_2 / norm(h)_2 <= norm(B) norm(r_f (h))_2 / norm(h)_2 -> 0$.
  For the first term, given $epsilon > 0$, choose $eta > 0$ so that $norm(r_g (k))_2 <=
  epsilon norm(k)_2 / (norm(A) + 1)$ whenever $norm(k)_2 < eta$. Choosing $h != 0$ small
  enough that $norm(h)_2 < delta$ and $norm(k(h))_2 < eta$ yields
  $
    norm(r_g (k(h)))_2 / norm(h)_2 <= epsilon norm(k(h))_2 / ((norm(A) + 1) norm(h)_2) <= epsilon.
  $
  Therefore $norm(g(f(a + h)) - g(f(a)) - B A h)_2 / norm(h)_2 -> 0$, proving
  $D(g compose f)(a) = B A$.
]

@ra-u03-ex-partials-fail showed that mere existence of partial derivatives does not force
Fr#("\u{00E9}")chet differentiability. However, *continuity* of the partial derivatives near $a$ rules
out singular diagonal behavior by allowing us to telescope across coordinate steps using
the one-variable mean-value theorem.

#proposition([$C^1$ criterion for Fr#("\u{00E9}")chet differentiability])[
  Let $U subset.eq RR^n$ be open and $f : U -> RR^m$. If every partial derivative
  $partial_j f_i$ ($1 <= i <= m$, $1 <= j <= n$) exists on an open ball $B(a, r) subset.eq U$
  and is continuous at $a$, then $f$ is Fr#("\u{00E9}")chet differentiable at $a$. In particular,
  $f in C^1(U, RR^m)$ if and only if all partial derivatives $partial_j f_i$ exist and are
  continuous on $U$.
] <ra-u03-prop-c1-diff>

#proof[
  Working componentwise, it suffices to prove the case $m = 1$ (since
  $norm(u)_2 <= sum_(i=1)^m |u_i|$). Fix $h = (h_1, dots, h_n) in RR^n$ with
  $0 < norm(h)_2 < r$, and set $p_0 = a$ and $p_k = a + sum_(j=1)^k h_j e_j$ for
  $1 <= k <= n$. Since $norm(p_k - a)_2 <= norm(h)_2 < r$, the line segment from $p_(k-1)$
  to $p_k$ lies inside $B(a, r)$ for each $k$. If $h_k != 0$, apply @ra-u03-thm-mvt to the
  one-variable function $t |-> f(p_(k-1) + t e_k)$ on the interval between $0$ and $h_k$ to
  find $theta_k$ strictly between the endpoints. If $h_k = 0$, set $theta_k = 0$. In both
  cases,
  $
    f(p_k) - f(p_(k-1)) = partial_k f(p_(k-1) + theta_k e_k) h_k.
  $
  Summing from $k = 1$ to $n$ telescopes to
  $
    f(a + h) - f(a) - sum_(k=1)^n partial_k f(a) h_k
    = sum_(k=1)^n (partial_k f(p_(k-1) + theta_k e_k) - partial_k f(a)) h_k.
  $
  Because $|h_k| <= norm(h)_2$ and $norm(p_(k-1) + theta_k e_k - a)_2 <= norm(h)_2 -> 0$ as
  $h -> 0$, continuity of each $partial_k f$ at $a$ implies that every coefficient
  $|partial_k f(p_(k-1) + theta_k e_k) - partial_k f(a)| -> 0$. Dividing by $norm(h)_2$
  gives Fr#("\u{00E9}")chet differentiability at $a$ with $D f(a) = J f(a)$. Equivalence for $C^1$
  follows because operator-norm continuity of $x |-> J f(x)$ is equivalent to continuity of
  every entry $partial_j f_i$.
]

In several variables, exact equality $f(b) - f(a) = D f(c)(b - a)$ at a single intermediate
point $c$ generally fails for vector-valued maps (for instance, $f(t) = (cos t, sin t)$ has
$f(2 pi) - f(0) = 0$ while $norm(f'(t))_2 = 1$ everywhere). What survives---and suffices for
Lipschitz bounds and contraction estimates---is the mean-value *inequality*.

#theorem("Multivariable mean-value inequality")[
  Let $U subset.eq RR^n$ be open, $f : U -> RR^m$ Fr#("\u{00E9}")chet differentiable on $U$, and suppose
  the closed line segment $[a, b] = {(1 - t) a + t b : t in [0, 1]}$ lies inside $U$. If
  $norm(D f(x)) <= M$ for all $x in [a, b]$, then
  $
    norm(f(b) - f(a))_2 <= M norm(b - a)_2.
  $
  In particular, if $D f(x) = 0$ on a connected open set $U$, then $f$ is constant on $U$.
] <ra-u03-thm-mv-ineq>

#proof[
  If $f(b) = f(a)$ the inequality is trivial. Otherwise put $u = (f(b) - f(a)) /
  norm(f(b) - f(a))_2$, so $norm(u)_2 = 1$, and define $phi : [0, 1] -> RR$ by
  $phi(t) = lr(chevron.l u, f(a + t(b - a)) chevron.r)$. By the chain rule
  (@ra-u03-thm-chain-rule) applied to $t |-> a + t(b - a)$, $f$, and $v |-> lr(chevron.l u, v chevron.r)$,
  $phi$ is differentiable on an open interval containing $[0, 1]$ with
  $phi'(t) = lr(chevron.l u, D f(a + t(b - a))(b - a) chevron.r)$. By @ra-u03-thm-mvt there
  exists $tau in (0, 1)$ such that $phi(1) - phi(0) = phi'(tau)$. Cauchy--Schwarz gives
  $
    norm(f(b) - f(a))_2 = phi(1) - phi(0)
    &= lr(chevron.l u, D f(a + tau(b - a))(b - a) chevron.r) \
    &<= norm(u)_2 norm(D f(a + tau(b - a))(b - a))_2 <= M norm(b - a)_2.
  $
  If $D f equiv 0$ on an open set $U$, the inequality shows $f$ is constant on every open
  ball inside $U$, hence locally constant; when $U$ is connected, any fiber $f^(-1)({y})$ is
  clopen, so $f$ is constant on $U$.
]

When $f$ has continuous second partial derivatives, the order of partial differentiation
commutes---a symmetry fundamental to smooth forms, PDEs, and Hessians in optimization.

*Proof strategy.* Fixing all coordinates except $x_i$ and $x_j$ reduces to two variables.
Measure the rectangular second difference $Delta(h, k) = f(a_1 + h, a_2 + k) - f(a_1 + h, a_2)
- f(a_1, a_2 + k) + f(a_1, a_2)$ first as a $y$-increment of $x$-differences and then as an
$x$-increment of $y$-differences; two applications of the one-variable mean-value theorem
express $Delta(h, k) / (h k)$ as values of $partial_2 partial_1 f$ and $partial_1 partial_2 f$
at points converging to $(a_1, a_2)$.

#theorem("Schwarz's theorem (symmetry of mixed partials)")[
  Let $U subset.eq RR^n$ be open and $f : U -> RR$. If the partial derivatives $partial_i f$,
  $partial_j f$, $partial_i partial_j f$, and $partial_j partial_i f$ exist on an open ball
  around $a in U$ and both mixed second partials $partial_i partial_j f$ and
  $partial_j partial_i f$ are continuous at $a$, then
  $
    partial_i partial_j f(a) = partial_j partial_i f(a).
  $
  In particular, if $f in C^2(U, RR)$, then $partial_i partial_j f = partial_j partial_i f$ on $U$.
] <ra-u03-thm-schwarz>

#proof[
  If $i = j$ the claim is trivial; for $i != j$, freeze all coordinates other than $i$ and $j$
  at those of $a$, reducing to a function $g(x, y)$ defined on a disk around $(a_1, a_2)$
  with $partial_x g$, $partial_y g$, $partial_x partial_y g$, $partial_y partial_x g$ existing
  there and the mixed partials continuous at $(a_1, a_2)$. For small nonzero $h, k$, set
  $
    Delta(h, k) = g(a_1 + h, a_2 + k) - g(a_1 + h, a_2) - g(a_1, a_2 + k) + g(a_1, a_2).
  $
  Define $u(x) = g(x, a_2 + k) - g(x, a_2)$. Then $Delta(h, k) = u(a_1 + h) - u(a_1)$, so
  @ra-u03-thm-mvt gives $xi$ between $a_1$ and $a_1 + h$ with
  $
    Delta(h, k) = u'(xi) h = (partial_x g(xi, a_2 + k) - partial_x g(xi, a_2)) h.
  $
  Applying @ra-u03-thm-mvt again to $y |-> partial_x g(xi, y)$ gives $eta$ between $a_2$ and
  $a_2 + k$ such that $Delta(h, k) = partial_y partial_x g(xi, eta) h k$. Reversing the order
  via $v(y) = g(a_1 + h, y) - g(a_1, y)$ yields $tilde(xi)$ between $a_1$ and $a_1 + h$ and
  $tilde(eta)$ between $a_2$ and $a_2 + k$ with
  $Delta(h, k) = partial_x partial_y g(tilde(xi), tilde(eta)) h k$. Canceling $h k != 0$
  gives $partial_y partial_x g(xi, eta) = partial_x partial_y g(tilde(xi), tilde(eta))$. As
  $(h, k) -> (0, 0)$, both $(xi, eta)$ and $(tilde(xi), tilde(eta))$ tend to $(a_1, a_2)$.
  Continuity of the mixed partials at that point gives equality there, as required.
]

Continuity of the mixed partials in @ra-u03-thm-schwarz cannot be dropped: for
$f(x, y) = x y (x^2 - y^2) / (x^2 + y^2)$ away from $(0, 0)$ with $f(0, 0) = 0$, one
computes $partial_1 f(0, y) = -y$ and $partial_2 f(x, 0) = x$, so
$partial_2 partial_1 f(0, 0) = -1 != 1 = partial_1 partial_2 f(0, 0)$.

We now prepare the two ingredients needed for the Inverse Function Theorem: Banach's fixed-point
theorem and the fact that invertible matrices form an open set on which inversion is continuous.

#recall("Banach Contraction Mapping Theorem")[
  By @ra-u02-thm-banach-contraction, every map $T : X -> X$ on a nonempty complete metric
  space satisfying $d(T(x), T(y)) <= q d(x, y)$ with $0 <= q < 1$ possesses a unique fixed
  point $x^* in X$. In particular, any closed ball $overline(B)(a, r) subset.eq RR^n$ is a
  complete metric space under the Euclidean distance.
]

#lemma("Openness of invertible matrices and continuity of inversion")[
  Let $A_0 in M_n (RR)$ be invertible. If $A in M_n (RR)$ satisfies
  $norm(A - A_0) < 1 / (2 norm(A_0^(-1)))$ (or more generally $norm(A - A_0) < 1/norm(A_0^(-1))$),
  then $A$ is invertible; when $norm(A - A_0) <= 1 / (2 norm(A_0^(-1)))$, we have
  $
    norm(A^(-1)) <= 2 norm(A_0^(-1))
    quad text("and") quad
    norm(A^(-1) - A_0^(-1)) <= 2 norm(A_0^(-1))^2 norm(A - A_0).
  $
  In particular, the set $op("GL")_n (RR)$ of invertible $n times n$ matrices is open in
  $M_n (RR)$ and the map $A |-> A^(-1)$ is continuous on $op("GL")_n (RR)$.
] <ra-u03-lem-gl-open>

#proof[
  Write $A = A_0 (I - B)$ where $B = A_0^(-1) (A_0 - A)$ satisfies
  $norm(B) <= norm(A_0^(-1)) norm(A - A_0) =: theta < 1$. Because $norm(B^k) <= theta^k$ and
  $sum_(k=0)^infinity theta^k$ converges, the partial sums $S_N = sum_(k=0)^N B^k$ form a
  Cauchy sequence in the complete space $M_n (RR)$ and converge to a matrix $S in M_n (RR)$.
  Since $(I - B) S_N = S_N (I - B) = I - B^(N+1) -> I$, continuity of matrix multiplication
  gives $(I - B) S = S (I - B) = I$, so $I - B$ is invertible with $(I - B)^(-1) = S$. Hence
  $A$ is invertible with $A^(-1) = S A_0^(-1)$ and
  $norm(A^(-1)) <= norm(S) norm(A_0^(-1)) <= norm(A_0^(-1)) / (1 - theta)$. When
  $theta <= 1/2$, this yields $norm(A^(-1)) <= 2 norm(A_0^(-1))$, and the resolvent identity
  $A^(-1) - A_0^(-1) = A^(-1) (A_0 - A) A_0^(-1)$ gives
  $norm(A^(-1) - A_0^(-1)) <= 2 norm(A_0^(-1))^2 norm(A - A_0)$, proving continuity.
]

We can now state and prove the central local invertibility theorem of multivariable analysis.

*Proof strategy.* To solve $f(x) = y$ near $a$ when $A = D f(a)$ is invertible, turn the
equation into a fixed-point problem $Phi_y (x) = x$, where $Phi_y (x) = x + A^(-1)(y - f(x))$.
Because $D Phi_y (x) = I - A^(-1) D f(x)$ vanishes at $x = a$, continuity of $D f$ keeps
$norm(D Phi_y (x)) <= 1/2$ on a small closed ball $overline(B)(a, r)$. By the mean-value
inequality (@ra-u03-thm-mv-ineq), $Phi_y$ is a $1/2$-contraction mapping $overline(B)(a, r)$
into itself whenever $y$ stays near $f(a)$, so Banach's fixed-point theorem produces a
unique local inverse $g(y)$; the linear approximation to $f$ then directly inverts to give
Fr#("\u{00E9}")chet differentiability of $g$ with $D g(y) = (D f(g(y)))^(-1)$.

#theorem("Inverse Function Theorem")[
  Let $U subset.eq RR^n$ be open, let $f in C^1(U, RR^n)$, and suppose $a in U$ satisfies
  that $D f(a)$ is invertible (equivalently $det J f(a) != 0$). Then there exist open
  neighborhoods $V subset.eq U$ of $a$ and $W subset.eq RR^n$ of $f(a)$ such that
  $f|_V : V -> W$ is a bijection whose inverse $g = (f|_V)^(-1) : W -> V$ belongs to
  $C^1(W, RR^n)$ and satisfies
  $
    D g(y) = (D f(g(y)))^(-1) quad text("for all") y in W.
  $
] <ra-u03-thm-ift>

#proof[
  Put $A = D f(a)$ and $M = norm(A^(-1)) > 0$. Since $f in C^1(U, RR^n)$,
  $x |-> D f(x)$ is continuous on $U$, so there exists $r > 0$ such that the closed ball
  $overline(B)(a, r) subset.eq U$ and for every $x in overline(B)(a, r)$,
  $
    norm(D f(x) - A) <= 1 / (2 M).
  $
  By @ra-u03-lem-gl-open, $D f(x)$ is invertible for every $x in overline(B)(a, r)$ with
  $norm((D f(x))^(-1)) <= 2 M$.

  For each $y in RR^n$, define $Phi_y : U -> RR^n$ by
  $
    Phi_y (x) = x + A^(-1)(y - f(x)).
  $
  Clearly $Phi_y (x) = x$ if and only if $f(x) = y$. On $U$, $Phi_y$ is Fr#("\u{00E9}")chet differentiable
  with $D Phi_y (x) = I - A^(-1) D f(x) = A^(-1)(A - D f(x))$. Thus for all
  $x in overline(B)(a, r)$,
  $
    norm(D Phi_y (x)) <= norm(A^(-1)) norm(A - D f(x)) <= M dot 1/(2 M) = 1/2.
  $
  Since $overline(B)(a, r)$ is convex, @ra-u03-thm-mv-ineq gives for all
  $x_1, x_2 in overline(B)(a, r)$,
  $
    norm(Phi_y (x_1) - Phi_y (x_2))_2 <= 1/2 norm(x_1 - x_2)_2.
  $

  Now set $delta = r / (2 M)$ and $W = B(f(a), delta)$. Fix any $y in W$. For every
  $x in overline(B)(a, r)$, the triangle inequality gives
  $
    norm(Phi_y (x) - a)_2
    &<= norm(Phi_y (x) - Phi_y (a))_2 + norm(Phi_y (a) - a)_2 \
    &<= 1/2 norm(x - a)_2 + norm(A^(-1)(y - f(a)))_2 < r/2 + M delta = r.
  $
  Thus $Phi_y$ maps the nonempty complete metric space $overline(B)(a, r)$ into its open
  interior $B(a, r) subset.eq overline(B)(a, r)$ as a $1/2$-contraction. By
  @ra-u02-thm-banach-contraction, $Phi_y$ has a unique fixed point $x = g(y) in
  overline(B)(a, r)$, and the strict inequality above shows $g(y) in B(a, r)$.

  Set $V = B(a, r) inter f^(-1)(W)$. Since $f$ is continuous, $V$ is an open neighborhood of
  $a$, and by the unique fixed point in $B(a, r)$ for each $y in W$, $f|_V : V -> W$ is a
  bijection with inverse $g : W -> V$. Moreover, for any $y_1, y_2 in W$, writing
  $x_i = g(y_i)$ and using $Phi_0(x_1) - Phi_0(x_2) = (x_1 - x_2) - A^(-1)(y_1 - y_2)$ gives
  $
    norm(x_1 - x_2)_2 <= norm(Phi_0(x_1) - Phi_0(x_2))_2 + norm(A^(-1)(y_1 - y_2))_2 <= 1/2 norm(x_1 - x_2)_2 + M norm(y_1 - y_2)_2,
  $
  whence $norm(g(y_1) - g(y_2))_2 <= 2 M norm(y_1 - y_2)_2$; in particular $g$ is Lipschitz
  continuous.

  Finally, fix $y in W$, put $x = g(y) in V$, and let $B = D f(x)$. For $y + k in W$ with
  $k != 0$, put $h = g(y + k) - g(y)$, so $h != 0$, $norm(h)_2 <= 2 M norm(k)_2$, and
  $k = f(x + h) - f(x) = B h + r_f (h)$ where $norm(r_f (h))_2 / norm(h)_2 -> 0$ as $h -> 0$.
  Applying $B^(-1)$ gives $h - B^(-1) k = -B^(-1) r_f (h)$, so
  $
    norm(g(y + k) - g(y) - B^(-1) k)_2 / norm(k)_2
    <= norm(B^(-1)) (norm(r_f (h))_2 / norm(h)_2) dot (norm(h)_2 / norm(k)_2)
    <= 4 M^2 norm(r_f (h))_2 / norm(h)_2 -> 0
  $
  as $k -> 0$ (since $h -> 0$). Therefore $g$ is Fr#("\u{00E9}")chet differentiable at $y$ with
  $D g(y) = (D f(g(y)))^(-1)$. Since $g$, $D f$, and matrix inversion (@ra-u03-lem-gl-open)
  are continuous, $y |-> D g(y)$ is continuous on $W$, so $g in C^1(W, RR^n)$.
]

A direct corollary of @ra-u03-thm-ift solves nonlinear equations $F(x, y) = 0$ for $y$ as a
$C^1$ function of $x$ whenever the $y$-block of the Jacobian is invertible.

#theorem("Implicit Function Theorem")[
  Let $U subset.eq RR^n times RR^m$ be open and $F in C^1(U, RR^m)$, writing points as
  $(x, y)$ with $x in RR^n, y in RR^m$ and the Jacobian in blocks $D F(x, y) =
  mat(D_x F(x, y), D_y F(x, y))$. Suppose $(a, b) in U$ satisfies $F(a, b) = 0$ and
  $D_y F(a, b) in M_m (RR)$ is invertible. Then there exist open neighborhoods
  $U_0 subset.eq RR^n$ of $a$ and $V_0 subset.eq RR^m$ of $b$ with $U_0 times V_0 subset.eq U$,
  and a unique map $g in C^1(U_0, V_0)$ such that for all $(x, y) in U_0 times V_0$,
  $
    F(x, y) = 0 <==> y = g(x),
  $
  with $g(a) = b$ and
  $
    D g(x) = -(D_y F(x, g(x)))^(-1) D_x F(x, g(x)) quad text("for all") x in U_0.
  $
] <ra-u03-thm-implicit>

#proof[
  Define $H : U -> RR^n times RR^m$ by $H(x, y) = (x, F(x, y))$. Then $H in C^1(U, RR^(n+m))$,
  $H(a, b) = (a, 0)$, and its block Jacobian at $(a, b)$ is
  $
    D H(a, b) = mat(I_n, 0; D_x F(a, b), D_y F(a, b)).
  $
  This matrix is invertible with explicit inverse
  $
    (D H(a, b))^(-1) = mat(I_n, 0; -D_y F(a, b)^(-1) D_x F(a, b), D_y F(a, b)^(-1)).
  $
  By the Inverse Function Theorem (@ra-u03-thm-ift), there exist open neighborhoods
  $Omega subset.eq U$ of $(a, b)$ and $W subset.eq RR^n times RR^m$ of $(a, 0)$ such that
  $H|_Omega : Omega -> W$ is a $C^1$ bijection with $C^1$ inverse $H^(-1) : W -> Omega$.
  Since $H$ preserves the first coordinate, $H^(-1)(x, z)$ has the form $(x, psi(x, z))$ for
  some $psi in C^1(W, RR^m)$. Choose open balls $U_0$ around $a$ and $V_0$ around $b$ so
  that $U_0 times V_0 subset.eq Omega$ and $U_0 times {0} subset.eq W$ (shrinking $U_0$ if
  needed so $psi(x, 0) in V_0$ for all $x in U_0$ by continuity of $psi$ at $(a, 0)$).
  Setting $g(x) = psi(x, 0)$ gives $g in C^1(U_0, V_0)$ with $g(a) = b$, and for
  $(x, y) in U_0 times V_0$, $F(x, y) = 0 <==> H(x, y) = (x, 0) <==> (x, y) = (x, g(x))$.
  Differentiating $F(x, g(x)) = 0$ by the chain rule (@ra-u03-thm-chain-rule) yields
  $D_x F(x, g(x)) + D_y F(x, g(x)) D g(x) = 0$, and multiplying on the left by
  $(D_y F(x, g(x)))^(-1)$ gives the formula for $D g(x)$.
]

#example("Local versus global invertibility: polar coordinates and x^3")[
  + For $f(r, theta) = (r cos theta, r sin theta)$, $det J f(r, theta) = r (cos^2 theta +
    sin^2 theta) = r$. Whenever $r != 0$, @ra-u03-thm-ift guarantees a local $C^1$ inverse,
    even though $f$ is not globally injective on $(0, infinity) times RR$ (because
    $theta |-> theta + 2 pi$ repeats values). Thus @ra-u03-thm-ift is strictly local.
  + Conversely, $h(x) = x^3$ is a bijection $RR -> RR$ with continuous inverse
    $h^(-1)(y) = y^(1/3)$, yet $h^(-1)$ is not differentiable at $0$ because $h'(0) = 0$
    fails the invertibility hypothesis of @ra-u03-thm-ift.
] <ra-u03-ex-ift-polar>

Across both one and several variables, differentiation turns nonlinear maps into local
linear approximations $f(a + h) = f(a) + D f(a) h + o(norm(h))$. In one dimension, Rolle's
theorem connects local slopes to global increment bounds and Taylor polynomials; in
$RR^n$, continuous partial derivatives supply the Fr#("\u{00E9}")chet derivative, the mean-value
inequality bounds increments along segments, and mixed $C^2$ partials commute. A $C^1$ map with
an invertible derivative at a point has a local $C^1$ inverse there; applying this to a block
map gives the implicit function theorem.

#key-idea[
  In one variable, Rolle's theorem extracts global increment and polynomial remainder bounds
  from extrema on compact intervals. In $RR^n$, the Fr#("\u{00E9}")chet derivative $D f(a)$ is the
  unique linear map approximating $f$ up to $o(norm(h)_2)$, represented by the Jacobian matrix
  $J f(a)$; when $D f$ is continuous near $a$ and $D f(a)$ is invertible, contraction mapping
  turns linear invertibility into a local $C^1$ inverse.
]

== Exercises <ra-u03-sec-exercises>

#exercise("A derivative-zero criterion")[
  Let $f$ be continuous on $[a,b]$ and differentiable on $(a,b)$. Prove that
  $f'(x)=0$ for all $x in (a,b)$ implies that $f$ is constant.
] <ra-u03-ex-constant>

#exercise("Taylor remainder for a quadratic approximation")[
  Assume $f$ has three continuous derivatives on $[a,b]$. Write the Taylor
  expansion of $f$ at $a$ through degree two with Lagrange remainder and state
  a uniform bound for that remainder in terms of
  $M=sup_(t in [a,b])|f'''(t)|$.
] <ra-u03-ex-remainder>

#exercise("A limit from the derivative definition")[
  If $f$ is differentiable at $a$, prove
  $ lim_(x->a) (f(x)-f(a))/(x-a)=f'(a) $
  and explain why the value at $x=a$ is not part of the quotient's domain.
] <ra-u03-ex-limit>

#exercise("Directional derivatives without Fr\u{00E9}chet differentiability")[
  Let $f : RR^2 -> RR$ be defined by $f(x, y) = x^2 y / (x^4 + y^2)$ for $(x, y) != (0, 0)$
  and $f(0, 0) = 0$. For each direction $v = (v_1, v_2)$, show that the directional limit
  $lim_(t -> 0) f(t v) / t$ exists and equals $v_1^2 / v_2$ when $v_2 != 0$, and $0$ when
  $v_2 = 0$. These directional derivatives do not form a linear map (the coordinate directions
  have derivative $0$, while $(1, 1)$ has derivative $1$). Moreover, $f(x, x^2) = 1/2$ for
  every $x != 0$, so $f$ is discontinuous (and therefore not Fr#("\u{00E9}")chet differentiable) at $(0, 0)$.
] <ra-u03-ex-multivar-diff>

#exercise("Implicit solution on the unit circle")[
  Apply @ra-u03-thm-implicit to $F(x, y) = x^2 + y^2 - 1$ near $(0, 1)$ and near $(1, 0)$,
  determining which coordinate can be expressed locally as a $C^1$ function of the other
  and computing its derivative from the implicit formula.
] <ra-u03-ex-ift-circle>

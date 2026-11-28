#import "/notes/common/template.typ": (
  definition, example, exercise, key-idea, lemma, prerequisites, proof,
  proposition, recall, reference-note, remark, theorem,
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

= Boundary Layers and Matching <am15-u4-chapter>

Consider the two-point boundary-value problem $epsilon y''(x) + y'(x) = 0$ on $0 < x < 1$ with prescribed
endpoint values $y(0) = 0$ and $y(1) = 1$. Setting $epsilon = 0$ collapses the second-order
differential equation to the first-order equation $y'_0(x) = 0$, whose solutions are constants.
A constant function cannot equal $0$ at $x = 0$ and $1$ at $x = 1$ simultaneously: one boundary
condition is forced out of the reduced problem.

In reality, the missing boundary condition is recovered inside a narrow transition zone---a
*boundary layer*---where $y''$ becomes large enough to rival $y'$. Yet three structural questions
immediately confront us: how do we know which endpoint ($x = 0$ or $x = 1$, or even both) hosts a
layer and how thick it is; how do we join the flat interior solution to the steep boundary
transition without double-counting their overlap; and when does a composite curve built from
formal matching genuinely approximate the exact solution uniformly on $[0, 1]$?

#prerequisites[
  - *Formal Part XV Core:* Uniform $O_K$ remainders and pointwise versus uniform limits
    (@am15-u1-def-uniform-order, @am15-u1-ex-nonuniform); singular perturbations, distinguished
    limits, and first-order boundary layers (@am15-u3-def-singular, @am15-u3-def-distinguished,
    @am15-u3-ex-boundary-layer, @am15-u3-thm-residual).
  - *Formal Part VI Core:* Uniform convergence on compact intervals
    (#part-ref(<ra-u02-def-uniform-conv>, [Part VI, Chapter 2])) and Taylor's theorem
    (#part-ref(<ra-u03-thm-taylor>, [Part VI, Chapter 3])).
  - *Formal Part VIII Core:* Linear ODE solutions and boundary-value uniqueness
    (#part-ref(<de-ode-wellposed>, [Part VIII, Chapter 1]),
    #part-ref(<de-ode-linear>, [linear ODEs])).
  - *Informal intuition (for motivation only):* Informal advection-versus-diffusion transport
    intuition helps picture why downstream flow carries interior values while upstream boundaries
    trap thin layers, and never replaces sign analysis or exact error bounds.
]

#reading-guide((
  ([Outer/inner scales and layer location], [Bender--Orszag [1]; Holmes [2]; Hinch [7, Ch. 5]], [@am15-u4-sec-scales]),
  ([Overlap matching and composite approximations], [Holmes [2]; Kevorkian--Cole [3]; Hinch [7, Ch. 5]], [@am15-u4-sec-matching]),
  ([Controlled convection--diffusion layer model], [Hinch [7, Ch. 5]; Bender--Orszag [1]], [@am15-u4-sec-model]),
))

== Outer and inner descriptions <am15-u4-sec-scales>

Examine a linear second-order boundary-value problem on $[0, 1]$ with $0 < epsilon lt.double 1$:
$
  epsilon y'' + a(x) y' + b(x) y = f(x) quad (0 < x < 1), \
  y(0) = alpha_0, quad y(1) = beta_1,
$
where $a, b, f$ are smooth functions independent of $epsilon$. When $a(x)$ never vanishes on $[0, 1]$,
setting $epsilon = 0$ leaves the reduced first-order equation $a(x) y'_0 + b(x) y_0 = f(x)$, which
has only one integration constant, so one boundary condition determines it. The other condition
may also hold if the data are compatible (for example, equal endpoint data for $epsilon y'' + y' = 0$).
If there is a mismatch, a boundary layer can enforce the remaining condition; away from it the
solution has an *outer expansion*, while the layer is resolved in a stretched *inner variable*.

#definition("Outer and inner expansions")[
  Fix a singular boundary-value problem on $[0, 1]$ as $epsilon -> 0^+$.
  + An *outer expansion* is a formal asymptotic expansion in $epsilon$ taken in the outer limit ($epsilon -> 0^+$ with the unscaled coordinate $x$ held fixed away from any boundary layer):
    $
      y_("out")(x; epsilon) tilde.op sum_(j=0)^infinity epsilon^j y_j (x).
    $
    When validated on a domain $K$ away from the layer, its finite truncations satisfy the uniform remainder bound as $epsilon -> 0^+$:
    $
      forall N >= 0, quad sup_(x in K) lr(|y(x; epsilon) - sum_(j=0)^N epsilon^j y_j (x)|) = o(epsilon^N).
    $
  + Near a left boundary layer at $x = 0$ of thickness $epsilon^alpha$ ($alpha > 0$), the stretched
    coordinate is $X = x/epsilon^alpha$, and an *inner expansion* is a formal asymptotic expansion
    taken in the inner limit ($epsilon -> 0^+$ with $X >= 0$ held fixed, so $x = epsilon^alpha X -> 0^+$):
    $
      Y(X; epsilon) tilde.op sum_(j=0)^infinity phi_j (epsilon) Y_j (X),
    $
    where $(phi_j)$ is an asymptotic scale (often $phi_j (epsilon) = epsilon^j$). Near $x = 1$,
    the corresponding stretched coordinate is $tilde(X) = (1 - x)/epsilon^alpha$.
  Both expressions are formal asymptotic descriptions in distinct limits; neither symbol asserts convergence of the infinite series.
] <am15-u4-def-expansions>

How does dominant balance select the layer thickness exponent $alpha$ and reveal which endpoint
hosts the layer? Substitute $x = epsilon^alpha X$ and $Y(X) = y(epsilon^alpha X)$ into
$epsilon y'' + a(x) y' + b(x) y = f(x)$. By the chain rule,
$
  epsilon^(1 - 2 alpha) Y''(X) + epsilon^(-alpha) a(epsilon^alpha X) Y'(X)
    + b(epsilon^alpha X) Y(X) = f(epsilon^alpha X).
$
When $a(0) != 0$, balancing the highest-derivative term $O(epsilon^(1 - 2 alpha))$ against the
first-derivative term $O(epsilon^(-alpha))$ forces $1 - 2 alpha = -alpha$, so $alpha = 1$ and the
layer thickness is $O(epsilon)$. Dividing through by $epsilon^(-1)$ pushes $b$ and $f$ into the
$O(epsilon)$ correction and leaves the leading inner equation $Y''_0 + a(0) Y'_0 = 0$.

When $a(x)$ never vanishes on $[0, 1]$, its sign identifies the only endpoint that can
support a nonconstant $O(epsilon)$ leading layer.

#proposition("Sign test for boundary-layer location")[
  Consider $epsilon y'' + a(x) y' + b(x) y = f(x)$ on $(0, 1)$ with $a, b, f$ continuous on $[0, 1]$ and $a$ nowhere zero.
  Assume the outer solution $y_0$ approaches a finite limit at the endpoint under consideration.
  + If $a(x) > 0$ on $[0, 1]$, only the left endpoint $x = 0$ admits a nonconstant bounded inner
    profile $Y_0(X)$ ($X = x/epsilon$) converging to a finite limit as $X -> +infinity$.
  + If $a(x) < 0$ on $[0, 1]$, only the right endpoint $x = 1$ admits a nonconstant bounded inner
    profile $tilde(Y)_0(tilde(X))$ ($tilde(X) = (1 - x)/epsilon$) converging to a finite limit as
    $tilde(X) -> +infinity$.
] <am15-u4-prop-sign-test>

#proof[
  Near $x = 0$, setting $X = x/epsilon$ yields the leading inner ODE $Y''_0(X) + a(0) Y'_0(X) = 0$,
  whose general solution is
  $ Y_0(X) = A + B e^(-a(0) X). $
  If $a(0) > 0$, then $e^(-a(0) X) -> 0$ as $X -> +infinity$, so $Y_0(X) -> A$ for every
  $B in RR$, leaving $B$ free to satisfy $Y_0(0) = A + B = alpha_0$. If $a(0) < 0$, then
  $e^(-a(0) X) -> +infinity$, so boundedness as $X -> +infinity$ forces $B = 0$ and $Y_0$
  collapses to a constant.

  Near $x = 1$, setting $tilde(X) = (1 - x)/epsilon$ introduces a minus sign from
  $d/(d x) = -epsilon^(-1) d/(d tilde(X))$, transforming the leading inner ODE into
  $ tilde(Y)''_0(tilde(X)) - a(1) tilde(Y)'_0(tilde(X)) = 0, $
  whose general solution is $tilde(Y)_0(tilde(X)) = tilde(A) + tilde(B) e^(a(1) tilde(X))$.
  This decays to a finite limit with $tilde(B) != 0$ as $tilde(X) -> +infinity$ if and only if
  $a(1) < 0$.
]

#example("Placing a layer at the wrong endpoint fails")[
  Return to $epsilon y'' + y' = 0$ with $y(0) = 0$ and $y(1) = 1$, where $a(x) = 1 > 0$. Suppose
  we mistakenly look for a layer at $x = 1$ using $tilde(X) = (1 - x)/epsilon$, while enforcing
  $y_0(0) = 0$ in the outer constant $y'_0 = 0 => y_0 equiv 0$. The inner problem at $x = 1$ is
  $tilde(Y)''_0 - tilde(Y)'_0 = 0$ with $tilde(Y)_0(0) = 1$, giving
  $tilde(Y)_0(tilde(X)) = 1 + tilde(B)(e^(tilde(X)) - 1)$. No choice of $tilde(B)$ makes
  $tilde(Y)_0(tilde(X))$ tend to $y_0(1) = 0$ as $tilde(X) -> +infinity$: if $tilde(B) != 0$ the
  profile blows up exponentially, while if $tilde(B) = 0$ it stays locked at $1 != 0$. The sign
  test @am15-u4-prop-sign-test rules out a right-hand layer immediately.
] <am15-u4-ex-wrong-endpoint>

When the first-derivative coefficient vanishes ($a equiv 0$), the dominant balance changes
completely: both endpoints can develop layers of thicker width $epsilon^(1/2)$.

#example("A reaction\u{2013}diffusion parabolic layer when convection is absent")[
  Consider $epsilon y'' - y = 0$ on $(0, 1)$ with $y(0) = 1$ and $y(1) = 1$. Setting $epsilon = 0$
  forces the outer solution $y_0(x) equiv 0$, violating *both* boundary conditions. Under
  $x = epsilon^alpha X$, the scaled ODE is $epsilon^(1 - 2 alpha) Y'' - Y = 0$, so dominant
  balance requires $1 - 2 alpha = 0 => alpha = 1/2$. Both $X = x/epsilon^(1/2)$ at $x = 0$ and
  $tilde(X) = (1 - x)/epsilon^(1/2)$ at $x = 1$ satisfy $Y''_0 - Y_0 = 0$ with decaying modes
  $Y_0(X) = e^(-X)$ and $tilde(Y)_0(tilde(X)) = e^(-tilde(X))$. Adding both layers and subtracting
  the shared outer limit $0$ yields $y_("comp")(x; epsilon) = e^(-x/sqrt(epsilon)) + e^(-(1 - x)/sqrt(epsilon))$.
  Comparing with the exact solution
  $
    y(x; epsilon) = frac(e^(-x/sqrt(epsilon)) + e^(-(1 - x)/sqrt(epsilon)), 1 + e^(-1/sqrt(epsilon)))
  $
  establishes the uniform bound
  $
    |y(x; epsilon) - y_("comp")(x; epsilon)| <= 2 e^(-1/sqrt(epsilon)) quad (0 <= x <= 1).
  $
] <am15-u4-ex-reaction-diffusion>

If instead $a(x)$ changes sign inside $(0, 1)$---say $a(x_*) = 0$---then characteristics point
inward toward or outward from $x_*$, and an *interior transition layer* or turning point can
arise at $x_*$ (compare Chapter 6).

== Matching and composite approximations <am15-u4-sec-matching>

Having placed a layer at $x = 0$ with inner variable $X = x/epsilon$, we still must determine the
integration constants of $Y_j$ and $y_j$ and assemble a single expression valid across all of
$[0, 1]$. The key insight is that the inner description (valid for $X = O(1)$, i.e.,
$x = O(epsilon)$) and the outer description (valid for $x = O(1)$, i.e., $X = O(epsilon^(-1))$) share
an intermediate *overlap zone* where $x -> 0^+$ and $X -> +infinity$ simultaneously.

#recall("Uniform versus pointwise limits")[
  By @am15-u1-def-uniform-order and #part-ref(<ra-u02-def-uniform-conv>, [Part VI, Chapter 2]),
  an approximation $y_("app")(x; epsilon)$ is uniform on $[0, 1]$ only when
  $sup_(0 <= x <= 1) |y(x; epsilon) - y_("app")(x; epsilon)| -> 0$; matching pointwise limits at
  fixed $x > 0$ and fixed $X > 0$ is necessary but not sufficient.
]

#definition("Intermediate overlap variable and asymptotic matching")[
  For a left boundary layer with $X = x/epsilon$, an *intermediate variable* has the form $eta = x/epsilon^gamma$ with $gamma in (0, 1)$, so that as $epsilon -> 0^+$ with $eta > 0$ fixed, simultaneously
  $
    x = epsilon^gamma eta -> 0^+ quad "and" quad X = epsilon^(gamma - 1) eta -> +infinity.
  $
  Let $y_("out")^((N))(x; epsilon)$ and $Y^((K))(X; epsilon)$ denote finite truncations of the outer and inner expansions retaining all terms through order $epsilon^M$ in the overlap. They *match through order $M$* for a nonempty interval $J subset (0, 1)$ of overlap exponents if, after substituting $x = epsilon^gamma eta$ and $X = epsilon^(gamma - 1) eta$ at fixed $eta > 0$, their difference is $o(epsilon^M)$ as $epsilon -> 0^+$:
  $
    forall gamma in J, forall eta > 0, \
    y_("out")^((N))(epsilon^gamma eta; epsilon) - Y^((K))(epsilon^(gamma - 1) eta; epsilon) = o(epsilon^M),
  $
  equivalently, re-expanding both truncations in powers of $epsilon$ at fixed $eta > 0$ yields identical coefficients up through order $epsilon^M$.
] <am15-u4-def-overlap>

Look at how @am15-u4-def-overlap acts in practice. When the outer terms $y_j$ are smooth at
$x = 0$, #part-ref(<ra-u03-thm-taylor>, [Taylor's theorem]) expands
$
  y_0(x) + epsilon y_1(x) + dots.c &= y_0(epsilon X) + epsilon y_1(epsilon X) + dots.c \
  &= y_0(0) + epsilon (X y'_0(0) + y_1(0)) + O(epsilon^2 (X^2 + 1)).
$
In the intermediate regime $x = epsilon^gamma eta$, the omitted error
$O(epsilon^2 (X^2 + 1)) = O(epsilon^(2 gamma) eta^2 + epsilon^2)$ stays strictly smaller than
$O(epsilon)$ whenever $gamma in (1/2, 1)$. The leading matching condition is $Y_0(X) -> y_0(0)$.
For matching through order $epsilon$ the full difference must be $o(epsilon)$ along the overlap:
$ Y_0(X) - y_0(0) + epsilon (Y_1(X) - X y'_0(0) - y_1(0)) = o(epsilon) $
there. Term-by-term matching achieves this if $Y_0(epsilon^(gamma - 1) eta) - y_0(0) = o(epsilon)$
on the chosen overlap and $Y_1(X) - X y'_0(0) -> y_1(0)$ as $X -> +infinity$. The leading
limit $Y_0(X) -> y_0(0)$ alone does not ensure the required rate. For the first correction, $o(1)$
asserts only convergence to zero as $X -> +infinity$, which formal overlap matching does not by
itself upgrade to super-algebraic or exponential decay (for example, $Y_1(X) = X + 1 + (1 + X)^(-1)$
satisfies $Y_1(X) - (X + 1) -> 0$ and yields overlap difference
$epsilon (1 + epsilon^(gamma - 1) eta)^(-1) = o(epsilon)$ for every $gamma in (0, 1)$, despite
having only algebraic decay). Exponentially decaying tails such as $O(e^(-X))$ or $O(X e^(-X))$
come from the specific solved inner differential equation in concrete problems like
@am15-u4-ex-two-order-matching below, never from the symbol $o(1)$ or formal matching alone.
Rather than enforcing a boundary condition at a finite point, @am15-u4-def-overlap matches
*asymptotic behavior across an overlapping scale*---the systematic form of Van Dyke's matching
principle.

Let us execute a complete two-order matching calculation on a constant-coefficient ODE with a
nonconstant outer solution, to watch the linear $X y'_0(0)$ term align automatically.

#example("Two-order matching with a nonconstant outer solution")[
  Consider $epsilon y'' + y' + y = 0$ on $[0, 1]$ with $y(0) = 0$ and $y(1) = 1$. Since
  $a(x) = 1 > 0$, @am15-u4-prop-sign-test places the layer at $x = 0$.
  + *Outer expansion ($y_"out" = y_0 + epsilon y_1 + dots.c$):* At $O(1)$, $y'_0 + y_0 = 0$ with
    $y_0(1) = 1$ gives $y_0(x) = e^(1 - x)$. At $O(epsilon)$, $y'_1 + y_1 = -y''_0 = -e^(1 - x)$
    with $y_1(1) = 0$. Multiplying by the integrating factor $e^x$ gives $(e^x y_1)' = -e$, so
    $y_1(x) = e(1 - x) e^(-x)$. Evaluating at $x = 0$ gives $y_0(0) = e$, $y'_0(0) = -e$, and
    $y_1(0) = e$, so the two-term inner expansion of the outer solution is
    $ e + epsilon (-e X + e) + O(epsilon^2 (X^2 + 1)). $
  + *Inner expansion ($X = x/epsilon$, $Y = Y_0 + epsilon Y_1 + dots.c$):* The ODE becomes
    $Y'' + Y' + epsilon Y = 0$ with $Y(0) = 0$. At $O(1)$, $Y''_0 + Y'_0 = 0$ and $Y_0(0) = 0$
    give $Y_0(X) = A_0 (1 - e^(-X))$. Matching $lim_(X -> +infinity) Y_0(X) = y_0(0) = e$ fixes
    $A_0 = e$, so $Y_0(X) = e(1 - e^(-X))$.

    At $O(epsilon)$, $Y''_1 + Y'_1 = -Y_0 = -e + e e^(-X)$ with $Y_1(0) = 0$. Integrating gives
    the homogeneous solution $A_1(1 - e^(-X))$ plus the particular solution $-e X - e X e^(-X)$
    (check: $(-e X)' = -e$ and $(-e X e^(-X))'' + (-e X e^(-X))' = e e^(-X)$), which already
    vanishes at $X = 0$:
    $
      Y_1(X) = A_1(1 - e^(-X)) - e X - e X e^(-X).
    $
    As $X -> +infinity$, $Y_1(X) - (-e X) = A_1 + O(X e^(-X)) -> A_1$. Comparing with $-e X + e$
    from the outer re-expansion, the linear $-e X$ slope matches automatically with zero free
    parameter, and requiring the difference $Y_1(X) - (-e X + e)$ to tend to $0$ (rather than
    only a ratio equivalence) determines $A_1 = e$.
] <am15-u4-ex-two-order-matching>

Notice that in @am15-u4-ex-two-order-matching neither $y_"out"$ nor $Y$ alone works across all of
$[0, 1]$: $y_"out"$ misses $y(0) = 0$, while extending the truncated inner expression to fixed
$x > 0$ retains only the first Taylor terms of the outer profile. Adding them counts the overlap twice.
Subtracting that shared overlap piece yields a single *composite approximation*.

#definition("Common part and composite approximation")[
  Suppose an outer expansion $y_("out")(x; epsilon)$ and an inner expansion $Y(X; epsilon)$ match
  in an overlap region with common asymptotic part $C(x; epsilon)$ (obtained by expressing the
  matched terms of the overlap re-expansion in the original coordinate $x$). Their *composite
  approximation* is
  $ y_("comp")(x; epsilon) := y_("out")(x; epsilon) + Y(x/epsilon; epsilon) - C(x; epsilon). $
  Subtracting $C$ prevents counting the overlap region twice. Finding a formal common part
  organizes the local formulas; it does not by itself prove a uniform remainder bound.
] <am15-u4-def-composite>

Check what @am15-u4-def-composite produces on @am15-u4-ex-two-order-matching. At leading order,
$C_0 = y_0(0) = e$, so $y_("comp,0")(x) = e^(1 - x) - e^(1 - x/epsilon)$. Through $O(epsilon)$, the
common part is $C_1(x; epsilon) = e + epsilon(e - e x/epsilon) = e(1 - x) + epsilon e$, so
subtracting $C_1$ from $(y_0 + epsilon y_1) + (Y_0 + epsilon Y_1)$ cancels the polynomial overlap
terms completely and leaves
$
  y_("comp,1")(x; epsilon) = e^(1 - x) + epsilon e (1 - x) e^(-x) - e (1 + epsilon (1 + x/epsilon)) e^(-x/epsilon).
$
Unlike a naive piecewise switch at $x = epsilon^(1/2)$---which creates an artificial corner jump and
spoils smoothness---the additive composite $y_"comp,1"$ stays $C^infinity$ on $[0, 1]$ and satisfies
$y_("comp,1")(0; epsilon) = 0$ identically. Evaluating numerically against the exact solution of
$epsilon y'' + y' + y = 0$ at $epsilon = 0.01$ gives maximum error $2.42 times 10^(-2)$
($approx 2.4 epsilon$) for $y_"comp,0"$, dropping to $5.90 times 10^(-4)$ ($approx 5.9 epsilon^2$)
for $y_"comp,1"$.

== Worked model: an explicitly controlled layer <am15-u4-sec-model>

Formal matching gives candidate composites, yet as stressed in Chapter 3 (@am15-u3-thm-residual),
only an independent stability bound or an exact solution upgrades a matched composite into a
uniform error theorem. For the constant-coefficient convection--diffusion problem from the chapter
opening, we can solve the boundary-value problem in closed form and prove uniform convergence
explicitly.

#example("A convection\u{2013}diffusion boundary layer")[
  Let $epsilon > 0$ and consider
  $ epsilon y'' + y' = 0, quad y(0) = 0, quad y(1) = 1. $
  Setting $epsilon = 0$ yields the outer equation $y'_0 = 0$. Because @am15-u4-prop-sign-test
  locates the boundary layer at $x = 0$, the outer solution retains the right boundary condition
  $y_0(1) = 1$, giving $y_0(x) equiv 1$. With stretched coordinate $X = x/epsilon$, the leading
  inner problem is $Y''_0 + Y'_0 = 0$ with $Y_0(0) = 0$, whose general solution is
  $Y_0(X) = A (1 - e^(-X))$. Matching $lim_(X -> +infinity) Y_0(X) = y_0(0) = 1$ sets $A = 1$,
  so $Y_0(X) = 1 - e^(-X)$ with common part $C_0 = 1$. Subtracting $C_0$ yields the composite
  approximation
  $ y_("comp")(x; epsilon) = 1 + (1 - e^(-x/epsilon)) - 1 = 1 - e^(-x/epsilon). $
] <am15-u4-ex-model>

*Proof strategy.* Solve the constant-coefficient ODE $epsilon y'' + y' = 0$ explicitly by
integrating once, fix the two integration constants from $y(0) = 0$ and $y(1) = 1$, and factor
$y - y_"comp"$ into the bounded factor $1 - e^(-x/epsilon) in [0, 1]$ times
$e^(-1/epsilon)/(1 - e^(-1/epsilon))$.

#theorem("Uniform error for the solvable model")[
  The exact solution and composite of @am15-u4-ex-model satisfy, for every $0 <= x <= 1$ and
  $epsilon > 0$,
  $
    y(x; epsilon) = frac(1 - e^(-x/epsilon), 1 - e^(-1/epsilon)), \
    |y(x; epsilon) - y_("comp")(x; epsilon)| <= frac(e^(-1/epsilon), 1 - e^(-1/epsilon)).
  $
  In particular, the composite error is exponentially small as $epsilon -> 0^+$, uniformly on the
  closed interval $[0, 1]$.
] <am15-u4-thm-uniform-model>

#proof[
  Multiplying $epsilon y'' + y' = 0$ by $e^(x/epsilon)/epsilon$ gives $(e^(x/epsilon) y')' = 0$,
  so integrating twice yields $y(x) = A + B e^(-x/epsilon)$. Enforcing $y(0) = 0$ gives $B = -A$,
  and enforcing $y(1) = 1$ gives $A(1 - e^(-1/epsilon)) = 1$, producing the displayed exact
  solution. Subtracting $y_("comp")(x; epsilon) = 1 - e^(-x/epsilon)$ yields
  $
    y(x; epsilon) - y_("comp")(x; epsilon) = (1 - e^(-x/epsilon)) frac(e^(-1/epsilon), 1 - e^(-1/epsilon)).
  $
  On $0 <= x <= 1$, the factor $1 - e^(-x/epsilon)$ lies in $[0, 1 - e^(-1/epsilon)] subset [0, 1]$,
  proving the stated bound (indeed the supremum over $[0, 1]$ is even slightly sharper, namely
  $e^(-1/epsilon)$ attained at $x = 1$). Because $e^(-1/epsilon) = o(epsilon^N)$ for every fixed
  $N >= 0$, the uniform error on $[0, 1]$ vanishes beyond all algebraic orders.
] <am15-u4-proof-uniform-model>

The exact solution of @am15-u4-thm-uniform-model also makes the failure of the outer approximation
completely transparent: $y(x; epsilon)$ tends to $y_0(x)$ for every fixed $x > 0$, yet the error
at $x = 0$ remains one and the missing boundary slope is of order $epsilon^(-1)$.

#proposition("Failure of uniform convergence for the outer approximation")[
  For the exact solution $y(x; epsilon)$ of @am15-u4-ex-model and its leading outer approximation
  $y_0(x) equiv 1$:
  + For every fixed $x in (0, 1]$, $lim_(epsilon -> 0^+) y(x; epsilon) = 1 = y_0(x)$;
  + Yet $sup_(0 <= x <= 1) |y(x; epsilon) - y_0(x)| = 1$ for every $epsilon > 0$, and
    $y'(0; epsilon) = (epsilon(1 - e^(-1/epsilon)))^(-1) -> +infinity$.
] <am15-u4-prop-outer-failure>

#proof[
  Fix $x in (0, 1]$. Then $e^(-x/epsilon) -> 0$ and $e^(-1/epsilon) -> 0$ as $epsilon -> 0^+$, so
  $(1 - e^(-x/epsilon))/(1 - e^(-1/epsilon)) -> 1$. On the other hand, since $0 <= y(x; epsilon) <= 1$
  everywhere on $[0, 1]$ and $y(0; epsilon) = 0$, the difference $|y(x; epsilon) - 1| = 1 - y(x; epsilon)$
  attains its maximum $1$ at $x = 0$. Differentiating the exact formula at $x = 0$ gives
  $y'(0; epsilon) = epsilon^(-1) (1 - e^(-1/epsilon))^(-1)$, exhibiting the $O(epsilon^(-1))$
  boundary gradient.
]

#remark("What turns formal matching into a theorem for general equations")[
  In @am15-u4-thm-uniform-model, both the outer constant and the inner exponential solve the
  differential equation exactly; the residual boundary mismatch is exponentially small. In more
  general problems, including @am15-u4-ex-two-order-matching, the sizes of the ODE and boundary
  residuals must be checked by substitution. Derivatives in a layer can cost powers of $epsilon$,
  so the overlap matching order by itself does not give their sizes. An independent stability
  estimate is then needed to convert the residuals into a uniform error bound---for instance,
  a maximum-principle barrier estimate or a bound on the inverse of the linearized operator
  in suitable norms.
] <am15-u4-rem-rigor>

Returning to the chapter-opening boundary-value problem, the table below summarizes the structural
scales encountered across two-point singular layers: the sign of $a(x)$ in @am15-u4-prop-sign-test
selects the layer endpoint ($x = 0$ when $a > 0$), overlap matching @am15-u4-def-overlap fixes
all free constants without artificial boundary conditions, and composite subtraction removes
double-counting.

#data-table(
  (
    ([Convection--diffusion ($a(x) > 0$)], [Left endpoint $x = 0$ if needed], [$epsilon$], [Right condition $y(1) = beta_1$]),
    ([Convection--diffusion ($a(x) < 0$)], [Right endpoint $x = 1$ if needed], [$epsilon$], [Left condition $y(0) = alpha_0$]),
    ([Reaction--diffusion ($a equiv 0, b < 0$)], [Either endpoint with mismatched data], [$epsilon^(1/2)$], [Neither independent; outer is $f/b$]),
  ),
  columns: (1.5fr, 1.1fr, 0.7fr, 1.2fr),
  header: ([Model class], [Layer location], [Width], [Outer condition kept]),
)

#key-idea[
  A mismatch between the reduced solution and a boundary datum signals a possible boundary layer.
  For nonvanishing convection, the sign test selects the endpoint that supports a decaying
  inner mode. Overlap matching fixes compatible coefficients and composite subtraction removes
  double-counting; a uniform error bound still requires an exact solution or independent stability.
]

== Exercises <am15-u4-sec-exercises>

#exercise("Locate the layer")[
  For $epsilon y''+2y'=0$ on $[0,1]$ with $y(0)=1$ and $y(1)=0$, find the reduced outer solution,
  the stretched coordinate, and the leading composite approximation. Which endpoint contains the
  layer?
] <am15-u4-exer-locate>

#exercise("First matching correction")[
  Suppose $y_"out"=y_0(x)+epsilon y_1(x)+dots.c$ and $Y=Y_0(X)+epsilon Y_1(X)+dots.c$, with
  $X=x/epsilon$. Re-expand the outer series in the overlap through order $epsilon$. State the
  matching conditions on $Y_0$ and $Y_1$ and explain why $X$ must be large while $epsilon X$
  remains small.
] <am15-u4-exer-match>

#exercise("Composite from a supplied inner profile")[
  Let the outer leading term be $y_0(x)=1+x$ and suppose an inner profile is $Y_0(X)=1+X e^(-X)$.
  Determine its common part as $X-> infinity$ and form the leading composite. Compare its
  fixed-$X$ and fixed-$x>0$ limits with the two local descriptions.
] <am15-u4-exer-composite>

#exercise("Uniform versus pointwise")[
  For the exact model in the theorem, show that $y(x; epsilon)$ tends to the outer approximation
  $y_0 = 1$ for every fixed $x > 0$ but not at $x = 0$. Use the error formula to distinguish this
  statement from the uniform estimate for $y_"comp"$.
] <am15-u4-exer-uniform>

#reference-note[
  Boundary-layer balances, intermediate overlap matching, and matched asymptotic expansions are
  treated in Bender and Orszag [1], Holmes [2], Kevorkian and Cole [3], and Hinch [7, Ch. 5,
  "Matched Asymptotic Expansions"]. The sign test, reaction--diffusion check, two-order matched
  example, and constant-coefficient uniform error theorem are derived directly here; matched
  expansions for general variable-coefficient equations are explicitly marked formal without a
  separate stability or barrier theorem.
]

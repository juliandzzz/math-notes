#import "/notes/common/template.typ": (
  corollary, definition, example, exercise, key-idea, lemma, prerequisites,
  proof, proof-sketch, proposition, recall, reference-note, remark, theorem,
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

= Scales and Uniform Asymptotics <am15-u1-chapter>

In undergraduate calculus, approximating a function means forming a convergent infinite series whose partial sums approach the exact value as more terms are added at a fixed point. Many functions in analysis and differential equations behave quite differently as a parameter $epsilon > 0$ becomes small. For the integral
$ F(epsilon) = integral_0^infinity e^(-t)/(1 + epsilon t) dif t, $
expanding $(1 + epsilon t)^(-1)$ formally in powers of $epsilon t$ and integrating term by term produces the infinite series $sum_(k=0)^infinity (-1)^k k! epsilon^k$. By the ratio test, this series diverges for every $epsilon > 0$; yet at $epsilon = 0.05$, adding just four terms ($N = 3$) already gives $0.95425$ against the true value $0.9543709099...$, and keeping nineteen or twenty terms ($N = 18$ or $N = 19$) reaches an absolute error of about $1.2 times 10^(-8)$ before the terms eventually blow up.

Conversely, a familiar convergent Taylor expansion can mislead when a second variable is present. For fixed $x >= 0$, the geometric approximation $(1 + epsilon x)^(-1) approx 1$ appears impeccable as $epsilon -> 0^+$, yet along the moving curve $x = 1/epsilon$ the error stays locked at $1/2$ no matter how small $epsilon$ gets. Why can a divergent series give extraordinary accuracy while a convergent pointwise limit fails globally? Resolving both puzzles requires replacing series convergence with finite-order remainder bounds measured against an explicit comparison scale and domain.

#prerequisites[
  - *Formal Part VI Core:* Real completeness, sequences, and infinite series (#part-ref(<ra-u01-def-complete>, [Part VI, Chapter 1]), #part-ref(<ra-u01-def-series>, [series convergence])); compact sets and the extreme-value theorem (#part-ref(<ra-u02-thm-heine-borel>, [Part VI, Chapter 2]), #part-ref(<ra-u02-thm-extreme>, [Extreme-Value Theorem])); uniform convergence (#part-ref(<ra-u02-def-uniform-conv>, [uniform convergence])); Taylor's theorem with Lagrange remainder (#part-ref(<ra-u03-thm-taylor>, [Part VI, Chapter 3])); and integration by substitution and uniform limits of integrals (#part-ref(<ra-u04-thm-substitution>, [Part VI, Chapter 4]), #part-ref(<ra-u04-thm-uniform-integral>, [uniform integration])).
  - *Formal Part XIII bridge:* Conditioning versus truncation error (#part-ref(<na-def-condition>, [Part XIII, Chapter 2])).
  - *Informal intuition (for motivation only):* Informal decimal accuracy comparisons and curve-sketching intuition motivate finite truncations and moving-scale failures, and are never used inside Core proofs.
]

#reading-guide((
  ([Order symbols and asymptotic scales], [Bender--Orszag [1, Ch. 3, #("\u{00A7}")3.8]; Olver [4]], [@am15-u1-sec-scales]),
  ([Poincar#("\u{00E9}") expansions, uniqueness, and divergence], [Bender--Orszag [1, Ch. 3, #("\u{00A7}")3.8]; Holmes [2]], [@am15-u1-sec-poincare]),
  ([Uniformity on compact parameter sets], [Olver [4]; DLMF [6, Ch. 2]], [@am15-u1-sec-uniform]),
  ([Relative vs. absolute errors and integration], [Olver [4]; Holmes [2]], [@am15-u1-sec-errors]),
))

== Orders of magnitude and asymptotic scales <am15-u1-sec-scales>

Calling a quantity "small" carries no mathematical content until we name the limit being taken and a reference function against which size is measured. Unless stated otherwise, the small parameter is $epsilon > 0$ tending to zero ($epsilon -> 0^+$); the same definitions apply as $x -> +infinity$ after setting $epsilon = 1/x$. Functions may be real- or complex-valued, and quotients below require the comparison function to stay nonzero on a punctured neighborhood $(0, epsilon_1)$ of the limit.

Before writing a general theory, compare the three concrete functions $epsilon^(3/2)$, $epsilon^2 log(1/epsilon)$, and $e^(-1/epsilon)$ against $epsilon$ and $epsilon^2$ as $epsilon -> 0^+$. Dividing by $epsilon$ gives $epsilon^(1/2) -> 0$ and $epsilon log(1/epsilon) -> 0$, so both vanish faster than $epsilon$; dividing $epsilon^2 log(1/epsilon)$ by $epsilon^2$ gives $log(1/epsilon) -> +infinity$, so $epsilon^2 log(1/epsilon)$ is strictly larger than $epsilon^2$; and for every integer $N >= 0$, writing $t = 1/epsilon -> +infinity$ shows $e^(-1/epsilon)/epsilon^N = t^N e^(-t) -> 0$, so $e^(-1/epsilon)$ shrinks faster than every power of $epsilon$. The order symbols isolate exactly these ratio comparisons.

#definition([Little-$o$ and big-$O$])[
  Let $f, g : (0, epsilon_1) -> CC$ with $g(epsilon) != 0$ for all sufficiently small $epsilon > 0$. As $epsilon -> 0^+$, $f$ is *little-$o$* of $g$ ($f = o(g)$) if $f(epsilon)/g(epsilon) -> 0$, $f$ is *big-$O$* of $g$ ($f = O(g)$) if $|f|/|g|$ stays bounded near $0^+$, and $f tilde.op c g$ ($c in CC without {0}$) if $f(epsilon)/g(epsilon) -> c$ (in particular, $f tilde.op g$ when $c = 1$):
  $
    f = o(g) &<=> lim_(epsilon -> 0^+) f(epsilon)/g(epsilon) = 0 \
    &<=> forall delta > 0, exists epsilon_0 in (0, epsilon_1), \
    &quad forall epsilon in (0, epsilon_0), thin (g(epsilon) != 0 and |f(epsilon)| <= delta |g(epsilon)|), \
    f = O(g) &<=> exists C > 0, exists epsilon_0 in (0, epsilon_1), \
    &quad forall epsilon in (0, epsilon_0), thin |f(epsilon)| <= C |g(epsilon)|, \
    f tilde.op c g &<=> lim_(epsilon -> 0^+) f(epsilon)/g(epsilon) = c quad (c in CC without {0}).
  $
] <am15-u1-def-order>

Two subtle features in @am15-u1-def-order deserve attention. First, neither $f = O(g)$ nor $f = o(g)$ forbids $f$ from oscillating, changing sign, or vanishing identically ($0 = o(g)$ holds for every admissible $g$). Second, the asymptotic equivalence $f tilde.op g$ is strictly stronger than $f = O(g)$: it fixes both the magnitude and the leading constant.

#example("Comparing order symbols on concrete functions")[
  As $epsilon -> 0^+$:
  + *Bounded oscillation without equivalence:* Set $f(epsilon) = epsilon sin(1/epsilon)$ and $g(epsilon) = epsilon$. Because $|f(epsilon)| <= epsilon$ for all $epsilon > 0$, we have $f = O(epsilon)$ with $C = 1$. However, $f(epsilon)/epsilon = sin(1/epsilon)$ oscillates between $-1$ and $1$ and has no limit, so neither $f = o(epsilon)$ nor $f tilde.op c epsilon$ holds for any constant $c != 0$.
  + *Why $g(epsilon) != 0$ near the limit matters:* If $g(epsilon) = epsilon sin(1/epsilon)$, then $g$ vanishes along the sequence $epsilon_k = 1/(k pi) -> 0^+$. The ratio $f(epsilon)/g(epsilon)$ is undefined infinitely often arbitrarily close to zero, so $g$ cannot serve as a little-$o$ or equivalence denominator.
  + *Exponentially small compared to every power:* For $h(epsilon) = e^(-1/epsilon)$ and any fixed integer $N >= 0$, the substitution $t = 1/epsilon$ gives
    $ h(epsilon)/epsilon^N = t^N e^(-t) -> 0 quad (t -> +infinity), $
    hence $e^(-1/epsilon) = o(epsilon^N)$ for every fixed $N >= 0$.
] <am15-u1-ex-order-basics>

Because asymptotic equivalence $f tilde.op g$ characterizes ratios tending to $1$, it behaves cleanly under multiplication, division, and addition of smaller terms---yet it fails dangerously under subtraction of nearly equal quantities.

#lemma("Algebra of asymptotic equivalence")[
  For functions with comparison terms nonzero for sufficiently small $epsilon > 0$:
  + $f tilde.op g <=> f - g = o(g)$;
  + if $f tilde.op g$ and $u tilde.op v$, then $f u tilde.op g v$, and also $f/u tilde.op g/v$ whenever $u, v$ are eventually nonzero;
  + if $f tilde.op g$ and $h = o(g)$, then $f + h tilde.op g$.
  However, addition and subtraction do not generally preserve asymptotic equivalence: $1 + epsilon tilde.op 1$ and $-1 + 2 epsilon tilde.op -1 + epsilon$, yet their sums satisfy $(1 + epsilon) + (-1 + 2 epsilon) = 3 epsilon$ while $1 + (-1 + epsilon) = epsilon$, and $3 epsilon tilde.op epsilon$ is false.
] <am15-u1-lem-equivalence-algebra>

#proof[
  For the first claim, dividing $f - g$ by $g$ gives $(f - g)/g = f/g - 1$, which tends to $0$ if and only if $f/g -> 1$. For products and quotients, if $f/g -> 1$ and $u/v -> 1$, the algebraic limit laws give $(f u)/(g v) = (f/g)(u/v) -> 1$ and $(f/u)/(g/v) = (f/g)/(u/v) -> 1$ (once $u, v != 0$ eventually). For addition of a smaller term, $(f + h)/g = f/g + h/g -> 1 + 0 = 1$. Finally, the counterexample shows directly that canceling leading terms exposes the next scale, where distinct lower-order terms produce a wrong ratio $3 != 1$.
]

To build multi-term approximations in which each successive term adds genuinely finer information than every earlier term, we arrange basis functions in a strictly decreasing hierarchy called an *asymptotic scale* (or *gauge sequence*).

#definition("Asymptotic scale")[
  A sequence $(phi_n)_(n>=0)$ of functions on $(0, epsilon_1)$ is an *asymptotic scale* (as $epsilon -> 0^+$) if each $phi_n$ is nonzero for all sufficiently small $epsilon > 0$ and strictly dominates the next:
  $
    forall n >= 0, quad &exists epsilon_0 in (0, epsilon_1), forall epsilon in (0, epsilon_0), thin phi_n (epsilon) != 0, \
    &"and" quad phi_(n+1) (epsilon) = o(phi_n (epsilon)).
  $
] <am15-u1-def-scale>

Strict dominance in @am15-u1-def-scale makes the basis genuinely hierarchical: adding any fixed number of later terms changes a truncation only by $o(phi_n)$ at its last retained order $n$. Merely comparable terms do not give this property. For instance, if $phi_0 = 1$ and $phi_1 = 2$, the order-zero condition already fixes $a_0$, and the order-one condition then fixes $a_1$ if the expansion exists; comparability destroys the hierarchy, not uniqueness under the every-truncation definition below. Standard power scales $1, epsilon, epsilon^2, dots$ are far from the only ones encountered in applications: singular perturbations routinely generate half-powers ($1, epsilon^(1/2), epsilon, dots$) and logarithms ($1, epsilon, epsilon^2 log(1/epsilon), epsilon^2, dots$).

#example("Reading an error against a scale")[
  Compare $epsilon^2 log(1/epsilon)$ against the power scale $1, epsilon, epsilon^2, dots$ as $epsilon -> 0^+$. Because
  $ (epsilon^2 log(1/epsilon))/epsilon = epsilon log(1/epsilon) -> 0, $
  the term is $o(epsilon)$. On the other hand,
  $ (epsilon^2 log(1/epsilon))/epsilon^2 = log(1/epsilon) -> +infinity, $
  so it is not $O(epsilon^2)$. Thus calling an error "second order" is ambiguous unless the scale is named. Against the half-power scale, however, $epsilon^2 log(1/epsilon) = O(epsilon^(3/2))$ holds because $epsilon^(1/2) log(1/epsilon) -> 0$ is bounded near zero. Inserting $epsilon^2 log(1/epsilon)$ explicitly yields the refined scale $1, epsilon, epsilon^(3/2), epsilon^2 log(1/epsilon), epsilon^2, dots$, since $epsilon^2 / (epsilon^2 log(1/epsilon)) = 1/log(1/epsilon) -> 0$.
] <am15-u1-ex-reading-scale>

At $x -> +infinity$, an asymptotic scale may begin with growing functions---for example $x^2, x, 1, x^(-1), x^(-2), dots$---because $(phi_(n+1) (x)) / (phi_n (x)) = x^(-1) -> 0$ still satisfies @am15-u1-def-scale.

== Poincar#("\u{00E9}") expansions and their uniqueness <am15-u1-sec-poincare>

A convergent power series determines a function by letting the truncation order $N$ go to infinity at fixed $epsilon$. An asymptotic expansion reverses the quantifier order: we fix a finite truncation order $N$ first and let $epsilon -> 0^+$.

#definition("Poincar\u{00E9} asymptotic expansion")[
  Let $(phi_n)_(n>=0)$ be an asymptotic scale as $epsilon -> 0^+$, and let $a_0, a_1, dots in CC$ be constants. A function $f$ has a *Poincar#("\u{00E9}") asymptotic expansion* in $(phi_n)$ with coefficients $(a_n)$ as $epsilon -> 0^+$ if for every fixed integer $N >= 0$, the remainder after $N + 1$ terms is $o(phi_N (epsilon))$:
  $
    &f(epsilon) tilde.op sum_(n=0)^infinity a_n phi_n (epsilon) \
    &quad <=> forall N >= 0, quad f(epsilon) - sum_(n=0)^N a_n phi_n (epsilon) = o(phi_N (epsilon)) \
    &quad <=> forall N >= 0, forall delta > 0, exists epsilon_0 in (0, epsilon_1), \
    &quad quad forall epsilon in (0, epsilon_0), quad lr(|f(epsilon) - sum_(n=0)^N a_n phi_n (epsilon)|) <= delta |phi_N (epsilon)|.
  $
  Here $N$ ranges over integers $N >= 0$; the symbol $tilde.op$ asserts only these finite-$N$ remainder bounds and makes no claim that the infinite series converges for any $epsilon > 0$.
] <am15-u1-def-poincare>

Read the quantifiers in @am15-u1-def-poincare carefully. First, if an expansion has only been verified through a particular order $N$, the condition $f - S_N = o(phi_N)$ does *not* imply $f - S_N = O(phi_(N+1))$: as @am15-u1-ex-reading-scale showed, $epsilon^2 log(1/epsilon) = o(epsilon)$ is strictly larger than $O(epsilon^2)$. Obtaining $O(phi_(N+1))$ requires verifying the expansion through order $N + 1$ (since $a_(N+1) phi_(N+1) + o(phi_(N+1)) = O(phi_(N+1))$) or proving a separate remainder bound. Second, knowing that a remainder is small tells us nothing about its derivative without an independent smoothness bound.

#example("Differentiating an asymptotic remainder")[
  Consider the remainder function $r(epsilon) = epsilon^2 sin(epsilon^(-2))$ for $epsilon > 0$. Since $|r(epsilon)| <= epsilon^2$, we have $r(epsilon) = o(epsilon)$ and even $r(epsilon) = O(epsilon^2)$ as $epsilon -> 0^+$. Yet differentiating gives
  $
    r'(epsilon) = 2 epsilon sin(epsilon^(-2)) - 2 epsilon^(-1) cos(epsilon^(-2)),
  $
  which oscillates with amplitude $2 epsilon^(-1) -> +infinity$. Termwise differentiation of a Poincar#("\u{00E9}") expansion is therefore invalid unless a separate hypothesis controls the derivatives of the remainder.
] <am15-u1-ex-differentiate-remainder>

Despite the divergence of many asymptotic series, the coefficients of a Poincar#("\u{00E9}") expansion in a fixed scale are completely rigid: there is at most one coefficient sequence representing a given function.

*Proof strategy.* Assume two sequences $(a_n)$ and $(b_n)$ satisfy @am15-u1-def-poincare for the same function $f$, and write $c_n = a_n - b_n$. Subtracting the two expansions through order $m$ eliminates $f$ and leaves a linear combination of $phi_0, dots, phi_m$ that is $o(phi_m)$; strong induction on $m$ then kills $c_m$ step by step after dividing by $phi_m$.

#theorem("Uniqueness of Poincar\u{00E9} coefficients")[
  If a function $f$ has a Poincar#("\u{00E9}") asymptotic expansion in a fixed asymptotic scale $(phi_n)_(n>=0)$, then its coefficients $a_0, a_1, dots$ are uniquely determined by
  $
    a_m = lim_(epsilon -> 0^+) frac(f(epsilon) - sum_(n=0)^(m-1) a_n phi_(n)(epsilon), phi_(m)(epsilon)) quad (m >= 0),
  $
  where the empty sum for $m = 0$ is zero.
] <am15-u1-thm-uniqueness>

#proof[
  Suppose $f$ satisfies @am15-u1-def-poincare with two coefficient sequences $(a_n)$ and $(b_n)$, and set $c_n = a_n - b_n$. For $m = 0$, subtracting the two order-zero relations gives $c_0 phi_0(epsilon) = o(phi_0(epsilon))$; dividing by $phi_0(epsilon) != 0$ yields $c_0 = o(1)$, forcing $c_0 = 0$. Inductively, suppose $c_0 = dots.c = c_(m-1) = 0$ for some $m >= 1$. Subtracting the two expansions at order $N = m$ leaves
  $
    c_m phi_(m)(epsilon) = (f(epsilon) - sum_(n=0)^m b_n phi_(n)(epsilon)) - (f(epsilon) - sum_(n=0)^m a_n phi_(n)(epsilon)) = o(phi_(m)(epsilon)).
  $
  Dividing by $phi_(m)(epsilon) != 0$ gives $c_m -> 0$, so $c_m = 0$. The recursive limit formula follows directly by dividing the order-$(m)$ condition
  $
    f(epsilon) - sum_(n=0)^(m-1) a_n phi_(n)(epsilon) - a_m phi_(m)(epsilon) = o(phi_(m)(epsilon))
  $
  by $phi_(m)(epsilon)$.
] <am15-u1-proof-uniqueness>

Do not misread @am15-u1-thm-uniqueness as saying that the *function* $f$ is uniquely determined by its coefficients! In the power scale $1, epsilon, epsilon^2, dots$, the functions $f(epsilon)$ and $f(epsilon) + e^(-1/epsilon)$ have the *exact same* Poincar#("\u{00E9}") expansion because $e^(-1/epsilon) = o(epsilon^N)$ for every fixed $N >= 0$ (@am15-u1-ex-order-basics). Distinct functions can share the same asymptotic series, and changing the scale $(phi_n)$ changes the coefficient sequence altogether.

#corollary("Truncation is a theorem only with a remainder")[
  Suppose $f$ admits a Poincar#("\u{00E9}") expansion in $(phi_n)$ valid through order $N$, and define the truncated partial sum
  $
    S_(N)(epsilon) = sum_(n=0)^N a_n phi_(n)(epsilon).
  $
  Then $S_N$ approximates $f$ with the rigorous remainder $f - S_N = o(phi_N)$ as $epsilon -> 0^+$. If, in addition, an explicit estimate $|f(epsilon) - S_(N)(epsilon)| <= C_N |phi_(N+1)(epsilon)|$ is proved for $0 < epsilon < epsilon_N$, then $f - S_N = O(phi_(N+1))$ with an explicit constant $C_N$.
] <am15-u1-cor-truncation>

#proof[
  The $o(phi_N)$ statement is @am15-u1-def-poincare restated for $S_N$, and the sharper $O(phi_(N+1))$ bound follows directly from @am15-u1-def-order once $|f - S_N| <= C_N |phi_(N+1)|$ is established.
]

We can now resolve the opening puzzle of the integral $F(epsilon)$ completely. Repeatedly replacing $(1 + x)^(-1)$ by a finite geometric sum plus its exact rational remainder turns a divergent formal series into a rigorous fixed-$N$ error bound.

#example("A divergent series that is a valid asymptotic expansion")[
  For $epsilon >= 0$, define the exponential-type integral
  $ F(epsilon) = integral_0^infinity e^(-t)/(1 + epsilon t) dif t. $
  Because $0 < (1 + epsilon t)^(-1) <= 1$ for all $t >= 0$ and $epsilon >= 0$, the integral converges absolutely for every $epsilon >= 0$, with $F(0) = 1$. For any $x >= 0$ and integer $N >= 0$, the exact finite geometric identity gives
  $ 1/(1 + x) = sum_(k=0)^N (-x)^k + (-x)^(N+1)/(1 + x). $
  Substituting $x = epsilon t$ and integrating against $e^(-t)$ on $[0, infinity)$ (using $integral_0^infinity t^k e^(-t) dif t = k!$) yields
  $ F(epsilon) = sum_(k=0)^N (-1)^k k! epsilon^k + R_(N)(epsilon), $
  where the exact remainder is
  $
    R_(N)(epsilon) = (-1)^(N+1) epsilon^(N+1) integral_0^infinity (t^(N+1) e^(-t))/(1 + epsilon t) dif t.
  $
  Since $1 + epsilon t >= 1$ for $t >= 0$ and $epsilon >= 0$, bounding the denominator below by $1$ gives
  $
    |R_(N)(epsilon)| <= epsilon^(N+1) integral_0^infinity t^(N+1) e^(-t) dif t = (N + 1)! epsilon^(N+1).
  $
  For every fixed $N >= 0$, this bound is $O(epsilon^(N+1)) = o(epsilon^N)$ as $epsilon -> 0^+$, establishing the Poincar#("\u{00E9}") expansion
  $
    F(epsilon) tilde.op sum_(k=0)^infinity (-1)^k k! epsilon^k.
  $
  Yet for any fixed $epsilon > 0$, consecutive terms have ratio
  $
    frac(|a_(k+1) epsilon^(k+1)|, |a_k epsilon^k|) = (k + 1) epsilon -> +infinity quad (k -> infinity),
  $
  so the infinite series has radius of convergence zero.
] <am15-u1-ex-factorial>

Inspecting @am15-u1-ex-factorial numerically at $epsilon = 0.05$ clarifies the practical contrast between convergent and asymptotic expansions. Direct quadrature gives $F(0.05) approx 0.9543709099$. As shown below, $S_N$ sums the $N + 1$ terms $k = 0, dots, N$. The ratio of successive bounds $B_m = m! epsilon^m$ is $B_m / B_(m-1) = 0.05 m$, so the bound decreases until it ties at $m = 19, 20$ ($N = 18, 19$), then grows back above $1$. The actual errors at those two truncations are about $1.17 times 10^(-8)$ and $1.15 times 10^(-8)$, respectively.

#data-table(
  (
    ([$0$], [$1.000000000$], [$4.56 times 10^(-2)$], [$5.00 times 10^(-2)$]),
    ([$1$], [$0.950000000$], [$4.37 times 10^(-3)$], [$5.00 times 10^(-3)$]),
    ([$3$], [$0.954250000$], [$1.21 times 10^(-4)$], [$1.50 times 10^(-4)$]),
    ([$5$], [$0.954362500$], [$8.41 times 10^(-6)$], [$1.13 times 10^(-5)$]),
    ([$19$], [$0.954370898$], [$1.15 times 10^(-8)$], [$2.32 times 10^(-8)$]),
    ([$40$], [$0.954420519$], [$4.96 times 10^(-5)$], [$1.52 times 10^(-4)$]),
    ([$50$], [$1.147637543$], [$1.93 times 10^(-1)$], [$6.89 times 10^(-1)$]),
  ),
  columns: (0.55fr, 1.25fr, 1.25fr, 1.45fr),
  header: ([Order $N$], [Partial sum $S_(N)(0.05)$], [Actual error $|F - S_N|$], [Bound $(N+1)! epsilon^(N+1)$]),
  align: center,
)

#remark("Optimal truncation is a heuristic unless bounded")[
  In @am15-u1-ex-factorial, minimizing the proved remainder bound $(N+1)! epsilon^(N+1)$ selects $N approx 1/epsilon - 1$, say $m := N + 1 = floor(1/epsilon)$ for $0 < epsilon <= 1$. By Stirling's formula---proved in Chapter 2 (@am15-u2-ex-stirling)---$m! epsilon^m tilde.op sqrt((2 pi)/epsilon) e^(-1/epsilon)$ as $epsilon -> 0^+$, so the remainder bound yields an exponentially small error $O(epsilon^(-1/2) e^(-1/epsilon))$ (retaining the algebraic prefactor $epsilon^(-1/2)$ rather than writing $O(e^(-1/epsilon))$). Moreover, this $epsilon^(-1/2)$ factor enters the remainder $|R_(N)(epsilon)|$ itself: dividing $|R_(N)(epsilon)|$ from @am15-u1-ex-factorial by $m! epsilon^m$ writes
  $
    frac(|R_(N)(epsilon)|, m! epsilon^m) = integral_0^infinity frac(1, 1 + epsilon t) frac(t^m e^(-t), m!) dif t
  $
  as the average of $(1 + epsilon t)^(-1)$ against the normalized weight $w_m (t) = (t^m e^(-t))/m!$ (which has total integral $1$ and mean $integral_0^infinity t w_m (t) dif t = m + 1$). Since $t |-> (1 + epsilon t)^(-1)$ is convex on $[0, infinity)$ and bounded above by $1$, its tangent line at $t = m + 1$ lies below the graph, giving
  $
    frac(1, 1 + epsilon (m + 1)) <= frac(|R_(N)(epsilon)|, m! epsilon^m) <= 1.
  $
  When $m = floor(1/epsilon)$, the lower factor stays at least $(2 + epsilon)^(-1)$, confirming that $|R_(N)(epsilon)|$ has the exact order $epsilon^(-1/2) e^(-1/epsilon)$ and the $epsilon^(-1/2)$ prefactor cannot be dropped. Crucially, the rule of thumb "truncate right before the smallest term"---known as *superasymptotic* or *optimal truncation*---remains only a heuristic unless an explicit $N$-dependent bound on $|R_(N)(epsilon)|$ has been proved; the Poincar#("\u{00E9}") condition @am15-u1-def-poincare at fixed $N$ gives no control over $N$ growing with $1/epsilon$.
] <am15-u1-rem-optimal-truncation>

== Uniformity in auxiliary parameters <am15-u1-sec-uniform>

Most problems in differential equations and integrals carry an auxiliary variable $x$---such as position, time, or frequency---in addition to the small parameter $epsilon$. If $f(epsilon, x)$ has a Poincar#("\u{00E9}") expansion at each fixed $x in K$, the threshold $epsilon_0$ or constant $C$ in @am15-u1-def-order may deteriorate as $x$ varies across $K$, causing the approximation to break down precisely where $x$ enters a boundary layer or long-time regime.

#recall("Compactness and uniform convergence")[
  In Part VI, #part-ref(<ra-u02-thm-heine-borel>, [Heine--Borel]) identifies compact subsets of $RR^d$ as closed and bounded, and #part-ref(<ra-u02-thm-extreme>, [Extreme-Value Theorem]) guarantees that a continuous real function on a nonempty compact set attains a finite maximum. Under #part-ref(<ra-u02-def-uniform-conv>, [uniform convergence]), $sup_(x in K) |f_(n)(x) - f(x)| -> 0$ controls all $x in K$ with a single threshold independent of $x$.
]

We carry this exact supremum discipline over to asymptotic orders and Poincar#("\u{00E9}") expansions.

#definition([Uniform little-$o$ and big-$O$])[
  Let $K$ be a nonempty set of auxiliary parameters and let $r, g : (0, epsilon_1) times K -> CC$ with $g(epsilon, x) != 0$ for all $x in K$ and sufficiently small $epsilon > 0$ (with a single threshold independent of $x$). As $epsilon -> 0^+$, $r$ is *uniformly little-$o$* of $g$ on $K$ ($r = o_K (g)$) if the supremum ratio tends to $0$, and *uniformly big-$O$* of $g$ on $K$ ($r = O_K (g)$) if that supremum stays bounded:
  $
    r = o_K (g) &<=> lim_(epsilon -> 0^+) sup_(x in K) frac(|r(epsilon, x)|, |g(epsilon, x)|) = 0 \
    &<=> forall delta > 0, exists epsilon_0 in (0, epsilon_1), forall epsilon in (0, epsilon_0), \
    &quad forall x in K, thin (g(epsilon, x) != 0 and |r(epsilon, x)| <= delta |g(epsilon, x)|), \
    r = O_K (g) &<=> exists C > 0, exists epsilon_0 in (0, epsilon_1), \
    &quad forall epsilon in (0, epsilon_0), quad sup_(x in K) frac(|r(epsilon, x)|, |g(epsilon, x)|) <= C \
    &<=> exists C > 0, exists epsilon_0 in (0, epsilon_1), forall epsilon in (0, epsilon_0), \
    &quad forall x in K, thin (g(epsilon, x) != 0 and |r(epsilon, x)| <= C |g(epsilon, x)|).
  $
  In the common case $g(epsilon, x) = phi(epsilon)$ independent of $x$, these simplify to $sup_(x in K) |r(epsilon, x)| = o(|phi(epsilon)|)$ and $sup_(x in K) |r(epsilon, x)| = O(|phi(epsilon)|)$.
] <am15-u1-def-uniform-order>

Unlike a pointwise relation, @am15-u1-def-uniform-order places $epsilon_0$ and $C$ before $forall x in K$, prohibiting them from depending on $x in K$. A *uniform Poincar#("\u{00E9}") expansion on $K$* against a scale $(phi_n (epsilon))$ requires that for every integer $N >= 0$ as $epsilon -> 0^+$,
$
  &f(epsilon, x) - sum_(n=0)^N a_n (x) phi_n (epsilon) = o_K (phi_N (epsilon)) \
  &quad <=> sup_(x in K) lr(|f(epsilon, x) - sum_(n=0)^N a_n (x) phi_n (epsilon)|) = o(|phi_N (epsilon)|).
$
Let us test this definition on a pair of concrete geometric examples---one where boundedness enforces uniformity, and one where an unbounded domain destroys it.

#example("A uniform geometric expansion on a bounded set")[
  Fix $M > 0$ and take $K = [0, M]$ and $epsilon >= 0$. By the finite geometric identity with $x epsilon >= 0$,
  $
    1/(1 + epsilon x) = sum_(k=0)^N (-epsilon x)^k + R_(N)(epsilon, x), \
    R_(N)(epsilon, x) = (-epsilon x)^(N+1)/(1 + epsilon x).
  $
  Since $1 + epsilon x >= 1$ and $0 <= x <= M$ on $K$, every $x in [0, M]$ satisfies $|R_(N)(epsilon, x)| <= (M epsilon)^(N+1)$. Taking the supremum gives
  $ sup_(0 <= x <= M) |R_(N)(epsilon, x)| <= M^(N+1) epsilon^(N+1), $
  so $R_N = O_(K)(epsilon^(N+1))$ and the geometric expansion is a uniform Poincar#("\u{00E9}") expansion on every fixed bounded interval $[0, M]$.
] <am15-u1-ex-uniform-geometric>

#example("Pointwise expansion need not be uniform")[
  Consider the exact same function $f(epsilon, x) = (1 + epsilon x)^(-1)$ on the unbounded half-line $K = [0, infinity)$. For every fixed $x >= 0$, as $epsilon -> 0^+$ we still have $f(epsilon, x) -> 1$. However, testing the supremum at $x(epsilon) = 1/epsilon in [0, infinity)$ gives
  $
    sup_(x >= 0) |1/(1 + epsilon x) - 1| >= |1/(1 + epsilon (1/epsilon)) - 1| = |1/2 - 1| = 1/2
  $
  for every $epsilon > 0$. Thus $f(epsilon, x) - 1$ is *not* $o_(K)(1)$ on $[0, infinity)$: uniformity fails because the effective scale of $x$ grows like $epsilon^(-1)$ as $epsilon -> 0^+$.
] <am15-u1-ex-nonuniform>

Even on a bounded interval, uniformity fails if a singularity approaches the boundary of $K$ or if derivatives blow up near an endpoint. When $K$ is *compact* and $f$ stays jointly smooth up to $epsilon = 0$, Taylor's theorem yields a clean sufficient condition for uniform asymptotic expansions.

#recall("Taylor's theorem with Lagrange remainder")[
  By #part-ref(<ra-u03-thm-taylor>, [Part VI, Chapter 3]), if $h in C^(N+1)([0, epsilon_0])$, then for each $epsilon in (0, epsilon_0]$ there exists $xi in (0, epsilon)$ such that
  $ h(epsilon) = sum_(k=0)^N h^(k)(0) epsilon^k/k! + h^(N+1)(xi) epsilon^(N+1)/(N + 1)!. $
]

*Proof strategy.* Apply the one-variable Taylor formula in $epsilon$ at each frozen $x in K$. Compactness of $[0, epsilon_0] times K$ paired with continuity of $partial_epsilon^(N+1) f$ bounds the remainder derivative by a single finite constant $M$, which survives taking the supremum over $x in K$.

#theorem("Uniform Taylor remainder on a compact parameter set")[
  Let $K subset.eq RR^d$ be compact and nonempty, let $epsilon_0 > 0$, and suppose $f : [0, epsilon_0] times K -> RR$ has continuous $epsilon$-derivatives $partial_epsilon^k f$ through order $N + 1$ on $[0, epsilon_0] times K$. Then
  $
    f(epsilon, x) = sum_(k=0)^N (partial_epsilon^k f)(0, x)/k! epsilon^k + R_(N)(epsilon, x)
  $
  with
  $ sup_(x in K) |R_(N)(epsilon, x)| <= (M epsilon^(N+1))/(N + 1)! quad (0 <= epsilon <= epsilon_0), $
  where $M = sup_([0, epsilon_0] times K) |partial_epsilon^(N+1) f| < infinity$. In particular, $R_N = O_(K)(epsilon^(N+1))$.
] <am15-u1-thm-uniform-taylor>

#proof[
  Fix any $x in K$ and set $h_(x)(epsilon) = f(epsilon, x)$ for $epsilon in [0, epsilon_0]$. The remainder is zero at $epsilon = 0$. For $epsilon > 0$, the hypothesis $h_x in C^(N+1)([0, epsilon_0])$ allows #part-ref(<ra-u03-thm-taylor>, [Taylor's theorem in Part VI]) to produce $xi(epsilon, x) in (0, epsilon)$ such that
  $ R_(N)(epsilon, x) = (partial_epsilon^(N+1) f)(xi(epsilon, x), x) epsilon^(N+1)/(N + 1)!. $
  Because $[0, epsilon_0]$ and $K$ are compact, their product $[0, epsilon_0] times K$ is compact (#part-ref(<ra-u02-thm-heine-borel>, [Heine--Borel])). Since $(epsilon, x) |-> |partial_epsilon^(N+1) f(epsilon, x)|$ is continuous on this compact product, #part-ref(<ra-u02-thm-extreme>, [the Extreme-Value Theorem]) implies that it attains a finite maximum $M < infinity$. Hence $|R_(N)(epsilon, x)| <= M epsilon^(N+1)/(N + 1)!$ for every $x in K$ and $epsilon in [0, epsilon_0]$. Taking the supremum over $x in K$ yields the asserted uniform bound.
] <am15-u1-proof-uniform-taylor>

Inspecting the hypotheses of @am15-u1-thm-uniform-taylor reveals two distinct ways uniformity can fail even when $K$ is bounded:
- *Dropping compactness of $K$:* On the bounded open-ended interval $K = (0, 1]$, the function $f(epsilon, x) = epsilon/(epsilon + x)$ satisfies $f(0, x) = 0$ and $f(epsilon, x) -> 0$ pointwise for every $x in (0, 1]$. Yet at $x = epsilon in K$ we get $f(epsilon, epsilon) = 1/2$, so $f$ does not converge uniformly on $(0, 1]$: $partial_epsilon f(0, x) = 1/x$ blows up as $x -> 0^+$, breaking continuity at $x = 0$.
- *Dropping joint continuity at $epsilon = 0$:* Even on the compact set $K = [0, 1]$, the function $f(epsilon, x) = e^(-x/epsilon)$ is smooth for each fixed $epsilon > 0$ but discontinuous at $(0, 0)$ when extended by its pointwise limit $f(0, x) = 0$ for $x > 0$ and $f(0, 0) = 1$. The uniform error is $sup_(x in [0, 1]) |f(epsilon, x) - f(0, x)| = sup_(0 < x <= 1) e^(-x/epsilon) = 1$ for every $epsilon > 0$. This exact discontinuity mechanism governs boundary layers in Chapters 3 and 4.

== Error estimates, integration, and use of formal algebra <am15-u1-sec-errors>

Matching formal coefficients only produces candidate approximations; turning those candidates into error estimates requires controlling absolute and relative remainders separately, and checking whether operations such as integration preserve asymptotic validity.

#lemma("A finite geometric estimate")[
  Suppose $f(epsilon, x) = S_(N)(epsilon, x) + R_(N)(epsilon, x)$ on $(0, epsilon_0) times K$ with $|R_(N)(epsilon, x)| <= C epsilon^(N+1)$ uniformly on $K$. Then the uniform absolute truncation error obeys
  $ sup_(x in K) |f(epsilon, x) - S_(N)(epsilon, x)| <= C epsilon^(N+1). $
  If, in addition, $|f(epsilon, x)| >= c > 0$ holds for all $(epsilon, x) in (0, epsilon_0) times K$, then the uniform relative error obeys
  $
    sup_(x in K) frac(|f(epsilon, x) - S_(N)(epsilon, x)|, |f(epsilon, x)|) <= (C/c) epsilon^(N+1).
  $
] <am15-u1-lem-error-bound>

#proof[
  The absolute bound is immediate from $f - S_N = R_N$. Under the lower bound $|f(epsilon, x)| >= c > 0$, dividing $|R_(N)(epsilon, x)| <= C epsilon^(N+1)$ by $|f(epsilon, x)|$ gives
  $
    frac(|R_(N)(epsilon, x)|, |f(epsilon, x)|) <= (C/c) epsilon^(N+1)
  $
  for every $x in K$; taking the supremum over $K$ completes the proof.
]

The uniform lower bound $|f| >= c > 0$ in @am15-u1-lem-error-bound is essential. For $f(epsilon, x) = x + epsilon$ approximated by $S_0(x) = x$ on $K = [0, 1]$, the absolute error is uniformly $epsilon$, yet at $x = 0$ the relative error $frac(|f - S_0|, |f|) = epsilon/epsilon = 1$ never shrinks as $epsilon -> 0^+$. Moreover, as emphasized in Part XIII's discussion of #part-ref(<na-def-condition>, [problem conditioning]), a small truncation error does not guarantee accurate computed solutions when the underlying equation amplifies small residuals.

Whereas @am15-u1-ex-differentiate-remainder showed that differentiating an asymptotic remainder can destroy its order, integrating a uniform asymptotic expansion of integrable functions over a fixed bounded interval preserves the remainder order.

#proposition("Termwise integration of a uniform expansion")[
  Let $(phi_n)_(n>=0)$ be an asymptotic scale as $epsilon -> 0^+$. Suppose $f(epsilon, x)$ has a uniform Poincar#("\u{00E9}") expansion
  $
    f(epsilon, x) = sum_(n=0)^N a_(n)(x) phi_(n)(epsilon) + R_(N)(epsilon, x)
  $
  on $K = [a, b]$, where each $a_n$ and $R_(N)(epsilon, dot)$ is Riemann integrable on $[a, b]$ and $sup_(x in [a, b]) |R_(N)(epsilon, x)| = o(|phi_(N)(epsilon)|)$. Then
  $
    integral_a^b f(epsilon, x) dif x = sum_(n=0)^N (integral_a^b a_(n)(x) dif x) phi_(n)(epsilon) + o(phi_(N)(epsilon)) quad (epsilon -> 0^+).
  $
] <am15-u1-prop-termwise-integration>

#proof[
  By linearity of the Riemann integral (#part-ref(<ra-u04-thm-uniform-integral>, [Part VI, Chapter 4])),
  $
    integral_a^b f(epsilon, x) dif x - sum_(n=0)^N (integral_a^b a_(n)(x) dif x) phi_(n)(epsilon) = integral_a^b R_(N)(epsilon, x) dif x.
  $
  Bounding the integral by length times supremum gives
  $
    lr(| integral_a^b R_(N)(epsilon, x) dif x |) <= (b - a) sup_(x in [a, b]) |R_(N)(epsilon, x)| = o(|phi_(N)(epsilon)|),
  $
  since $(b - a)$ is fixed and independent of $epsilon$.
]

If the integration interval grows with $1/epsilon$---say $[0, T_0/epsilon]$---then the length factor $(b - a) = T_0/epsilon$ cancels one power of $epsilon$ from the remainder; tracking moving domains of integration is precisely the subject of Chapters 4 and 5.

Returning to the two opening puzzles, both now have clear, rigorous explanations. A divergent series like the factorial expansion in @am15-u1-ex-factorial works at small $epsilon$ because Poincar#("\u{00E9}") expansions govern fixed-$N$ remainders as $epsilon -> 0^+$ rather than $N -> infinity$ convergence; and pointwise expansions break down across $[0, infinity)$ when the parameter-dependent scale $x = O(epsilon^(-1))$ escapes compact parameter sets.

#key-idea[
  Record every asymptotic claim as a quadruple: the limit (for example, $epsilon -> 0^+$), the comparison scale $(phi_n)$, the domain $K$ of uniformity, and whether the remainder is pointwise, uniform, absolute, or relative. Uniqueness fixes formal coefficients in a given scale, never convergence of the infinite series or smallness of derivatives.
]

== Exercises <am15-u1-sec-exercises>

#exercise("Identify the scale")[
  Order the functions $epsilon$, $epsilon^2 log(1/epsilon)$, $epsilon^2$, and $epsilon^(3/2)$ from largest to smallest as $epsilon -> 0$. For each adjacent pair, state the little-$o$ relation.
] <am15-u1-exer-scale>

#exercise("Prove an asymptotic expansion")[
  For $F(epsilon)$ in the factorial-integral example, use the exact finite geometric identity to show that the error after terms through $k=N$ is $O(epsilon^(N+1))$. Explain why this does not imply convergence of the infinite series.
] <am15-u1-exer-factorial>

#exercise("Uniformity and moving domains")[
  For $f(epsilon,x)=e^(-epsilon x)$, show convergence to $1$ uniformly on every fixed interval $0<=x<=M$. Then find a choice $x=x(epsilon)$ for which the convergence is not uniform on $[0,infinity)$.
] <am15-u1-exer-uniform>

#reference-note[
  The scale, Poincar#("\u{00E9}") remainder, and asymptotic-algebra conventions used here follow Bender and Orszag [1, Chapter 3, #("\u{00A7}")3.8, "Asymptotic Series"], Holmes [2], and Olver [4]; see also NIST DLMF [6, Chapter 2]. The uniform Taylor estimate above is the ordinary Taylor theorem from Part VI with a parameter-independent derivative bound on a compact product; its proof is included rather than attributed to asymptotic formalism.
]

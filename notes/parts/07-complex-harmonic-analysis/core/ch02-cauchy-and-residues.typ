#import "/notes/common/references.typ": part-ref
#import "/notes/common/tables.typ": guide-table
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "@preview/cetz:0.5.3"

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.05fr, 2.05fr, 1.2fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Cauchy's Theorem, Series, and Residues <cha-c02>

In real multivariable calculus, integrating a vector field around a closed loop need not
yield zero unless the field comes from a global potential, and even infinitely smooth real
functions such as $e^(-1/x^2)$ can have vanishing Taylor series without vanishing away from
the origin. On the complex plane, integrating $1 / z$ counterclockwise once around the unit
circle gives $2 pi i != 0$, while integrating $z^n$ for any other integer $n != -1$ gives
zero. Why does a single interior puncture change the loop integral, while every function
holomorphic across an entire disk integrates to zero around every closed loop?

This chapter builds the global machinery of complex integration from scratch. Starting from
Goursat's triangle argument---which uses only complex differentiability, with no continuity
assumed for $f'$---we construct primitives on disks, prove Cauchy's integral formula, and
watch one boundary integral force local Taylor series, $C^infinity$ regularity, uniqueness
from accumulation points, boundedness rigidity, Laurent expansions, and zero-counting.

#prerequisites[
  - *Formal Part VII Core:* Complex differentiability, holomorphicity, exponential maps,
    logarithm branches, and @cha-c01-prop-zero-deriv from @cha-c01.
  - *Formal Part VI Core:* Fundamental Theorem of Calculus and integration bounds from
    #part-ref(<ra-u04-thm-ftc1>, [Part VI, Chapter 4]), uniform convergence and the
    interchange of limits with integrals (#part-ref(<ra-u02-thm-uniform-limit>,
    [Part VI, Chapter 2]) and #part-ref(<ra-u04-thm-uniform-integral>, [Part VI, Chapter 4])),
    and infinite series convergence from #part-ref(<ra-u01-def-series>, [Part VI, Chapter 1]).
  - *Formal Part V Core:* Connectedness and open/closed set arguments from
    #part-ref(<co3-def-connected>, [Part V, Chapter 1]).
  - *Informal intuition (for motivation only):* Winding around a puncture and boundary
    orientation ("interior to the left") motivate contours without replacing formal
    parametrizations.
]

#reading-guide((
  ([Contour integrals, Goursat, and disk primitives], [Taylor, *Introduction to Complex Analysis*, Ch. 2; Orloff, MIT 18.04 lectures 8--9], [@cha-c02-sec-goursat]),
  ([Cauchy integral formula, power series, and identity theorem], [Taylor, Ch. 2; Orloff, lectures 10--12, 17], [@cha-c02-sec-cif]),
  ([Maximum modulus and Liouville's theorem], [Taylor, Ch. 2], [@cha-c02-sec-liouville]),
  ([Laurent series, isolated singularities, and residues], [Taylor, Chs. 2, 4; Orloff, lectures 18--22], [@cha-c02-sec-laurent]),
  ([Argument principle and Rouch#("\u{00E9}")'s theorem], [Taylor, Ch. 4; Orloff, lectures 30--33, Topic 11], [@cha-c02-sec-zeros]),
))

== Contours, Primitives, and Goursat's Triangle Lemma <cha-c02-sec-goursat>

To integrate complex-valued functions along curves in $CC$, we parametrize paths over real
intervals and apply real Riemann integration to their real and imaginary parts.

#definition([Piecewise $C^1$ contour and complex line integral])[
  A *piecewise $C^1$ path* (or *contour*) in $U subset CC$ is a continuous map
  $gamma : [a, b] -> U$ for which there is a partition $a = t_0 < t_1 < dots < t_m = b$ such
  that the restriction of $gamma$ to each $[t_(j-1), t_j]$ is continuously differentiable.
  Its *length* is $L(gamma) = sum_(j=1)^m integral_(t_(j-1))^(t_j) |gamma'(t)| dif t$. For
  continuous $f : U -> CC$, the *complex line integral* along $gamma$ is
  $ integral_gamma f(z) dif z = sum_(j=1)^m integral_(t_(j-1))^(t_j) f(gamma(t)) gamma'(t) dif t, $
  where the integral of $g = g_1 + i g_2 : [c, d] -> CC$ is
  $integral_c^d g_1 (t) dif t + i integral_c^d g_2 (t) dif t$. The contour is *closed* if
  $gamma(a) = gamma(b)$, and *simple* if $gamma$ is injective on $[a, b)$ with no interior
  self-intersections:
  $
    forall s, t in [a, b], quad (gamma(s) = gamma(t) ==> s = t or {s, t} = {a, b}).
  $
] <cha-c02-def-contour-integral>

Complex line integrals are linear in $f$, reverse sign when the orientation of $gamma$ is
reversed ($integral_(-gamma) f = -integral_gamma f$), add under concatenation of paths, and
are unchanged under orientation-preserving $C^1$ reparametrization. Two fundamental tools
govern them immediately: the $M L$-bound and the Fundamental Theorem of Calculus.

#lemma("ML-estimate and primitives on contours")[
  Let $gamma : [a, b] -> U$ be a piecewise $C^1$ contour and $f : U -> CC$ be continuous.
  + *($M L$-estimate)* If $|f(z)| <= M$ for all $z$ on the image of $gamma$, then
    $ |integral_gamma f(z) dif z| <= M dot L(gamma). $
  + *(Fundamental Theorem for contours)* If $F : U -> CC$ is holomorphic on $U$ with
    $F' = f$, then
    $ integral_gamma f(z) dif z = F(gamma(b)) - F(gamma(a)). $
    In particular, $integral_gamma f(z) dif z = 0$ whenever $gamma$ is closed.
] <cha-c02-lem-ml-ftc>

#proof[
  For (1), write $I = integral_gamma f(z) dif z$. If $I = 0$, the bound is trivial; otherwise
  choose $theta in RR$ with $|I| = e^(-i theta) I = Re(e^(-i theta) I)$. On each smooth
  subinterval $[t_(j-1), t_j]$,
  $ Re(e^(-i theta) f(gamma(t)) gamma'(t)) <= |f(gamma(t))| |gamma'(t)| <= M |gamma'(t)|. $
  Integrating and summing over $j = 1, dots, m$ gives $|I| <= M L(gamma)$.

  For (2), applying the chain rule on each smooth piece gives
  $dif / (dif t) F(gamma(t)) = F'(gamma(t)) gamma'(t) = f(gamma(t)) gamma'(t)$ (verified on
  real and imaginary parts). By #part-ref(<ra-u04-thm-ftc2>, [the Fundamental Theorem of
  Calculus]), the integral over $[t_(j-1), t_j]$ equals $F(gamma(t_j)) - F(gamma(t_(j-1)))$.
  Telescoping over $j = 1, dots, m$ gives $F(gamma(b)) - F(gamma(a))$, which is $0$ when
  $gamma(a) = gamma(b)$.
]

Evaluate three elementary integrals around the unit circle right away to see how primitives
and holomorphicity control loop integrals.

#example("A closed contour integral that vanishes versus two that do not")[
  Parametrize the counterclockwise unit circle by $gamma(t) = e^(i t)$, $0 <= t <= 2 pi$, so
  $gamma'(t) = i e^(i t)$.
  + For any integer $n != -1$, $f(z) = z^n$ has the holomorphic primitive $z^(n+1) / (n + 1)$
    on $CC without {0}$, so @cha-c02-lem-ml-ftc gives $integral_(|z|=1) z^n dif z = 0$.
  + For $n = -1$, $f(z) = 1 / z$ gives
    $ integral_(|z|=1) (dif z) / z = integral_0^(2 pi) (i e^(i t)) / (e^(i t)) dif t = 2 pi i != 0, $
    so $1 / z$ has no global holomorphic primitive on $CC without {0}$.
  + For the non-holomorphic function $f(z) = overline(z)$, we have $overline(z) = 1 / z$ on
    $|z| = 1$, hence $integral_(|z|=1) overline(z) dif z = 2 pi i != 0$ even though
    $overline(z)$ is smooth everywhere on $CC$.
] <cha-c02-ex-first-integrals>

Why did $z^n$ ($n >= 0$) integrate to zero while $overline(z)$ did not? Because $z^n$ is
holomorphic across the enclosed disk. Remarkably, proving that a holomorphic function has
zero integral around any triangle needs *only* complex differentiability---we do not even
assume $f'$ is continuous.

#lemma("Goursat's triangle lemma")[
  If $f$ is holomorphic on an open neighborhood $U$ of a closed solid triangle $T subset U$,
  then
  $ integral_(partial T) f(z) dif z = 0, $
  where the boundary $partial T$ is positively oriented.
] <cha-c02-lem-goursat>

*Proof strategy.* Subdividing $T$ into four congruent subtriangles cancels all interior
edge integrals, forcing at least one subtriangle to retain at least one-quarter of
$|integral_(partial T) f|$. Iterating produces nested triangles shrinking to a single point
$a in T$, where the linear approximation $f(z) = f(a) + f'(a)(z - a) + r(z)(z - a)$ kills
the constant and linear terms via @cha-c02-lem-ml-ftc while the $4^n$ scaling exactly
cancels the $2^(-n) dot 2^(-n)$ product of diameter and perimeter.

#proof[
  Connect the midpoints of the three sides of $T$ to divide $T$ into four congruent
  subtriangles $T^((1)), T^((2)), T^((3)), T^((4))$, each oriented counterclockwise. Every
  interior midpoint segment is traversed once in each direction by adjacent subtriangles,
  so their integrals cancel and
  $ integral_(partial T) f(z) dif z = sum_(k=1)^4 integral_(partial T^((k))) f(z) dif z. $
  By the triangle inequality, at least one subtriangle $T_1 = T^((k))$ satisfies
  $|integral_(partial T) f| <= 4 |integral_(partial T_1) f|$. Repeating this subdivision
  inductively yields nested closed triangles $T = T_0 supset T_1 supset T_2 supset dots$
  with perimeter $L(partial T_n) = 2^(-n) L(partial T)$, diameter
  $op("diam")(T_n) = 2^(-n) op("diam")(T)$, and
  $ |integral_(partial T) f(z) dif z| <= 4^n |integral_(partial T_n) f(z) dif z|. $
  Since each $T_n$ is compact and nonempty with $op("diam")(T_n) -> 0$, their intersection
  is a single point $a in T$. Complex differentiability of $f$ at $a$ gives
  $ f(z) = f(a) + f'(a)(z - a) + r(z)(z - a), $
  where $lim_(z -> a) r(z) = 0$. The polynomial $f(a) + f'(a)(z - a)$ has a global
  primitive on $CC$, so by @cha-c02-lem-ml-ftc its integral over the closed contour
  $partial T_n$ vanishes. For every $z in partial T_n$, $|z - a| <= op("diam")(T_n)$, so
  the $M L$-estimate (@cha-c02-lem-ml-ftc) gives
  $
    |integral_(partial T) f(z) dif z|
    &<= 4^n |integral_(partial T_n) r(z)(z - a) dif z| \
    &<= 4^n dot (sup_(z in partial T_n) |r(z)|) dot op("diam")(T_n) dot L(partial T_n) \
    &= op("diam")(T) dot L(partial T) dot sup_(z in partial T_n) |r(z)|.
  $
  As $n -> infinity$, $T_n$ shrinks to $a$ and $sup_(partial T_n) |r| -> 0$. Therefore
  $integral_(partial T) f(z) dif z = 0$.
]

A mild relaxation of @cha-c02-lem-goursat will make Cauchy's integral formula immediate
without any curve-excision hand-waving: allowing *one* point where $f$ is continuous
rather than known to be complex differentiable does not alter the triangle integral.

#corollary("Goursat's lemma with one continuous exceptional point")[
  Let $U subset CC$ be an open neighborhood of a closed triangle $T$, let $z_0 in U$, and
  suppose $f : U -> CC$ is continuous on $U$ and holomorphic on $U without {z_0}$. Then
  $integral_(partial T) f(z) dif z = 0$.
] <cha-c02-cor-goursat-point>

#proof[
  If $z_0 in.not T$, @cha-c02-lem-goursat applies directly. First assume $z_0$ is a vertex
  of $T$. Fix $epsilon > 0$. By continuity of $f$ on the compact set $T$, $M = sup_T |f| < infinity$.
  Pick points $p, q$ on the two sides of $T$ adjacent to $z_0$ so that the subtriangle
  $T_epsilon = [z_0, p, q]$ has perimeter $L(partial T_epsilon) < epsilon$. Removing $T_epsilon$
  splits $T$ into $T_epsilon$ and one or two triangles avoiding $z_0$, on each of which
  @cha-c02-lem-goursat gives zero integral. Adding the boundary integrals cancels the
  shared interior segments, leaving
  $ |integral_(partial T) f(z) dif z| = |integral_(partial T_epsilon) f(z) dif z| <= M dot L(partial T_epsilon) <= M epsilon. $
  Letting $epsilon -> 0$ gives $0$. If $z_0 in T$ is an edge or interior point, joining $z_0$
  to the vertices splits $T$ into two or three subtriangles each having $z_0$ as a vertex,
  and summing gives $0$.
]

From @cha-c02-cor-goursat-point, constructing holomorphic primitives on any convex open
set (in particular, any open disk) is completely elementary: simply integrate along straight
line segments from a fixed center.

#theorem("Primitives and Cauchy's theorem on a disk")[
  Let $D subset CC$ be a convex open set (such as an open disk $B(a, R)$), fix $a in D$ and
  $z_0 in D$, and let $f : D -> CC$ be continuous on $D$ and holomorphic on
  $D without {z_0}$. Then the straight-segment integral
  $ F(z) = integral_([a, z]) f(w) dif w $
  is a holomorphic primitive of $f$ on $D$, i.e., $F'(z) = f(z)$ for all $z in D$.
  Consequently, $integral_gamma f(w) dif w = 0$ for every piecewise $C^1$ closed contour
  $gamma subset D$.
] <cha-c02-thm-cauchy-disk>

#proof[
  Fix $z in D$. For all sufficiently small $h in CC without {0}$, convexity puts the
  triangle with vertices $a, z, z + h$ inside $D$. If the vertices are noncollinear,
  @cha-c02-cor-goursat-point shows that the sum of the three oriented side integrals is
  zero. If they are collinear, the same identity follows by additivity and reversal of
  segment integrals, with any constant segment contributing zero. Thus in both cases
  $ F(z + h) - F(z) = integral_([a, z + h]) f(w) dif w - integral_([a, z]) f(w) dif w = integral_([z, z + h]) f(w) dif w. $
  Since $integral_([z, z + h]) f(z) dif w = f(z) h$ and $L([z, z + h]) = |h|$, the
  $M L$-estimate (@cha-c02-lem-ml-ftc) gives
  $ |(F(z + h) - F(z)) / h - f(z)| = 1 / abs(h) abs(integral_([z, z + h]) (f(w) - f(z)) dif w) <= sup_(w in [z, z + h]) |f(w) - f(z)|. $
  By continuity of $f$ at $z$, this bound tends to $0$ as $h -> 0$. Hence $F$ is holomorphic
  on $D$ with $F' = f$. Applying @cha-c02-lem-ml-ftc to $F$ yields
  $integral_gamma f(w) dif w = 0$ for every closed contour $gamma subset D$.
]

== Cauchy's Integral Formula, Power Series, and the Identity Theorem <cha-c02-sec-cif>

Cauchy's integral formula shows that the values of a holomorphic function inside a disk are
completely determined by a weighted boundary average around the circle.

#recall("Uniform convergence and termwise integration")[
  By #part-ref(<ra-u04-thm-uniform-integral>, [Part VI, Chapter 4]), if the partial sums
  $S_N = sum_(n=0)^N g_n$ of continuous functions on $[c, d]$ converge uniformly to $g$, then
  $ integral_c^d g(t) dif t = lim_(N -> infinity) sum_(n=0)^N integral_c^d g_n (t) dif t. $
  When $sum_(n=0)^infinity sup_([c,d]) |g_n| < infinity$, the Weierstrass $M$-test gives
  uniform convergence of the partial sums.
]

#theorem("Cauchy's integral formula")[
  If $f$ is holomorphic on an open neighborhood of the closed disk $|w - a| <= R$, then for
  every $z$ with $|z - a| < R$,
  $ f(z) = 1 / (2 pi i) integral_(|w - a| = R) f(w) / (w - z) dif w, $
  where the circle $|w - a| = R$ is oriented counterclockwise.
] <cha-c02-thm-cauchy-formula>

*Proof strategy.* Fix $z$ inside the disk and consider the difference-quotient function
$g(w) = (f(w) - f(z)) / (w - z)$ ($g(z) = f'(z)$). It is continuous on the entire
ambient disk and holomorphic away from $z$, so @cha-c02-thm-cauchy-disk forces its integral
around $|w - a| = R$ to vanish. This leaves only the explicit Cauchy kernel integral
$integral_(|w-a|=R) (w - z)^(-1) dif w$, which we evaluate by a uniformly convergent
geometric series.

#proof[
  Choose $R' > R$ so that $f$ is holomorphic on $D = B(a, R')$, and fix $z$ with
  $|z - a| < R$. Define $g : D -> CC$ by
  $ g(w) = (f(w) - f(z)) / (w - z) quad (w != z), quad g(z) = f'(z). $
  Since $f$ is complex differentiable at $z$, $g$ is continuous at $z$, and by the quotient
  rule $g$ is holomorphic on $D without {z}$. Applying @cha-c02-thm-cauchy-disk to $g$ on
  the convex disk $D$ gives $integral_(|w-a|=R) g(w) dif w = 0$, so
  $ integral_(|w - a| = R) f(w) / (w - z) dif w = f(z) integral_(|w - a| = R) (dif w) / (w - z). $
  To evaluate the remaining integral, set $r = |z - a| < R$. For $|w - a| = R$,
  $abs(z - a) / abs(w - a) = r / R < 1$, so the geometric series
  $ 1 / (w - z) = 1 / ((w - a) - (z - a)) = sum_(n = 0)^infinity (z - a)^n / (w - a)^(n + 1) $
  converges uniformly on $|w - a| = R$ (dominated by $R^(-1) (r / R)^n$). Integrating
  termwise along $w = a + R e^(i t)$ ($0 <= t <= 2 pi$) kills every term with $n >= 1$
  (as in @cha-c02-ex-first-integrals) and leaves $2 pi i$ for $n = 0$. Dividing by
  $2 pi i$ gives the formula.
]

Remarkably, expanding $1 / (w - z)$ in the exact same geometric series inside
@cha-c02-thm-cauchy-formula converts *every* holomorphic function into a convergent power
series on its disk of holomorphicity---proving $C^infinity$ smoothness and Cauchy's
derivative bounds in one stroke.

#theorem("Local power-series representation and Cauchy estimates")[
  Let $f$ be holomorphic on an open neighborhood of the closed disk $|w - a| <= R$ with
  $|f(w)| <= M$ on $|w - a| = R$. Then:
  + $f$ is infinitely complex differentiable on $B(a, R)$, and for every $n >= 0$ and
    $|z - a| < R$,
    $ f^((n))(z) = n! / (2 pi i) integral_(|w - a| = R) f(w) / (w - z)^(n + 1) dif w. $
  + $f$ equals its Taylor series on $B(a, R)$:
    $ f(z) = sum_(n = 0)^infinity a_n (z - a)^n quad (|z - a| < R), $
    where
    $ a_n = (f^((n))(a)) / n! = 1 / (2 pi i) integral_(|w - a| = R) f(w) / (w - a)^(n + 1) dif w. $
  + *(Cauchy estimates)* For every $n >= 0$, $|f^((n))(a)| <= n! M / R^n$.
] <cha-c02-thm-power-series>

*Proof strategy.* Fix $|z - a| <= r < R$, expand $1 / (w - z)$ uniformly in powers of
$(z - a) / (w - a)$, and integrate against $f(w)$ to obtain the power series
$sum_(n >= 0) a_n (z - a)^n$. Since the coefficients satisfy $|a_n| <= M / R^n$, the series
may be differentiated termwise inside $|z - a| < R$, identifying $a_n = (f^((n))(a)) / n!$;
recentering at any $z in B(a, R)$ yields the integral formula for $f^((n))(z)$.

#proof[
  For any $z$ with $|z - a| < R$, write $r = |z - a| < R$. On $|w - a| = R$,
  $ |f(w) (z - a)^n / (w - a)^(n + 1)| <= M / R (r / R)^n, $
  whose sum over $n >= 0$ converges. By the Weierstrass $M$-test and uniform termwise
  integration inside @cha-c02-thm-cauchy-formula,
  $ f(z) = sum_(n = 0)^infinity a_n (z - a)^n, quad a_n := 1 / (2 pi i) integral_(|w - a| = R) f(w) / (w - a)^(n + 1) dif w. $
  Taking the $M L$-estimate on $|w - a| = R$ (length $2 pi R$) yields $|a_n| <= M / R^n$.

  Any power series $sum_(n >= 0) a_n (z - a)^n$ with $|a_n| <= M / R^n$ can be
  differentiated term-by-term on $B(a, R)$. Fix $|z - a| < rho < R$ and take small
  $h != 0$ with $|z + h - a| < rho$. The constant and linear terms have zero
  difference-quotient error; for $n >= 2$ the identity
  $ ((z + h - a)^n - (z - a)^n) / h - n (z - a)^(n - 1) = h sum_(j = 0)^(n - 2) (j + 1) (z - a)^j (z + h - a)^(n - 2 - j) $
  bounds the error for the $n$th power by $|h| dot n(n - 1) rho^(n - 2) / 2$. Multiplying
  by $|a_n| <= M / R^n$ and summing gives a total error bounded by a constant times $|h|$,
  since $sum_(n >= 2) n^2 (rho / R)^n < infinity$. Thus
  $f'(z) = sum_(n >= 1) n a_n (z - a)^(n - 1)$ on $B(a, R)$. The differentiated
  coefficients satisfy a bound of the same form on each smaller radius, so the argument
  iterates and gives $f^((k))(a) = k! a_k$, hence $|f^((k))(a)| <= k! M / R^k$.

  Finally, for any fixed $z in B(a, R)$, the $n$th Taylor coefficient of $f$ about $z$ on
  a smaller disk $B(z, R - |z - a|)$ can be written using the integral representation,
  or directly by noting that for any $n >= 0$ the identity above applied to $z |-> f^((n))(z)$
  and differentiating $1 / (w - z)$ $n$ times under the contour integral gives
  $ f^((n))(z) = n! / (2 pi i) integral_(|w - a| = R) f(w) (w - z)^(-n - 1) dif w. $
  Indeed,
  replacing $z$ by $z + h$ and expanding $(w - z - h)^(-k) - (w - z)^(-k)$ uniformly on
  $|w - a| = R$ via $(w - z - h)^(-k) = (w - z)^(-k) (1 - h / (w - z))^(-k)$ justifies each
  derivative step inductively.
]

Notice what @cha-c02-thm-power-series gives immediately: on any open set $U$, if $f$ is
holomorphic on $U$, then $f'$ is holomorphic on $U$ (being locally a convergent power
series!), and the power series about $a in U$ converges on the largest open disk
$B(a, R) subset U$. Power-series rigidity now forces zeros to be isolated and turns a
tiny agreement set into global equality.

#corollary("Identity theorem")[
  Let $U subset CC$ be a connected open set and let $f, g : U -> CC$ be holomorphic. If the
  agreement set ${z in U : f(z) = g(z)}$ has an accumulation point in $U$, then
  $f(z) = g(z)$ for every $z in U$:
  $
    (exists a in U, forall r > 0, &exists z in U, (0 < |z - a| < r and f(z) = g(z))) \
    &==> forall z in U, f(z) = g(z).
  $
  In particular, if $f$ is nonconstant on $U$, its zeros have no accumulation point in $U$
  (every zero is isolated):
  $
    forall a in U, exists r > 0, &forall z in U, \
    &(0 < |z - a| < r ==> f(z) != 0).
  $
] <cha-c02-cor-identity>

#proof[
  Set $h = f - g$ and let $Z = {z in U : h(z) = 0}$. Let $S$ be the set of points $a in U$
  at which $h^((n))(a) = 0$ for all $n >= 0$. By continuity of all derivatives $h^((n))$, $S$
  is closed in $U$. Moreover, if $a in S$, then by @cha-c02-thm-power-series the Taylor
  series of $h$ around $a$ vanishes identically on any open disk $B(a, r) subset U$, so
  $B(a, r) subset S$; hence $S$ is also open in $U$.

  Now let $a in U$ be an accumulation point of $Z$, so there is a sequence $z_k -> a$ with
  $z_k != a$ and $h(z_k) = 0$. If $a in.not S$, let $m >= 0$ be the smallest index with
$a_m = (h^((m))(a)) / m! != 0$. Factoring the local Taylor series gives
  $ h(z) = (z - a)^m (a_m + (z - a) phi(z)), $
  where $phi(z) = sum_(j >= 1) a_(m + j) (z - a)^(j - 1)$ is continuous near $a$. For $z$
  sufficiently close to $a$ with $z != a$, $|(z - a) phi(z)| < abs(a_m) / 2$, so $h(z) != 0$,
  contradicting $z_k -> a$. Thus $a in S$, making $S$ nonempty. Since $S$ is nonempty, open,
  and closed in the connected set $U$, #part-ref(<co3-def-connected>, [connectedness])
  gives $S = U$, hence $h equiv 0$ on $U$.
]

#example("Analytic continuation from the real axis")[
  By real trigonometry, $f(z) = sin^2 z + cos^2 z - 1$ vanishes on $RR subset CC$, which has
  an accumulation point at $0 in CC$. Since $f$ is entire (@cha-c01-ex-exp-trig),
  @cha-c02-cor-identity forces $sin^2 z + cos^2 z = 1$ for *every* $z in CC$.
  Notice why the accumulation point must lie *inside* $U$: the function $sin(pi / z)$ is
  holomorphic on $U = CC without {0}$ and vanishes at $z_k = 1 / k$ ($k >= 1$), which
  accumulates at $0 in.not U$, without vanishing identically.
] <cha-c02-ex-identity-counter>

== Maximum Modulus and Liouville's Theorem <cha-c02-sec-liouville>

Evaluating Cauchy's formula at the center $z = a$ expresses $f(a)$ as the average of $f$
around any enclosed circle. No interior value can exceed the surrounding boundary average.

#theorem("Maximum modulus principle")[
  A nonconstant holomorphic function $f$ on a connected open set $U subset CC$ attains no
  interior local maximum of $|f|$.
] <cha-c02-thm-max-modulus>

#proof[
  Suppose $|f|$ attains a local maximum $M = |f(a)|$ at $a in U$. Then there exists
  $delta > 0$ such that $overline(B(a, delta)) subset U$ and $|f(z)| <= M$ for all
  $|z - a| <= delta$. If $M = 0$, $f equiv 0$ on $B(a, delta)$, so $f equiv 0$ on $U$ by
  @cha-c02-cor-identity. Otherwise write $f(a) = M e^(i alpha)$ and replace $f$ by
  $e^(-i alpha) f$ so that $f(a) = M > 0$. For every $0 < r <= delta$,
  @cha-c02-thm-cauchy-formula at $z = a$ with $w = a + r e^(i t)$ gives
  $ M = f(a) = 1 / (2 pi) integral_0^(2 pi) f(a + r e^(i t)) dif t. $
  Taking real parts gives
  $ 1 / (2 pi) integral_0^(2 pi) (M - Re f(a + r e^(i t))) dif t = 0. $
  Since $Re f(a + r e^(i t)) <= |f(a + r e^(i t))| <= M$, the integrand is continuous and
  nonnegative with integral zero, forcing $Re f(a + r e^(i t)) = M$ for all $t$. Combined
  with $|f| <= M$, this forces $Im f(a + r e^(i t)) = 0$, so $f(z) = M$ throughout
  $B(a, delta)$. By @cha-c02-cor-identity, $f$ is constant on $U$.
]

Globalizing Cauchy's first-derivative estimate over arbitrarily large disks shows that an
entire function cannot remain bounded unless it is constant.

#corollary("Liouville's theorem")[
  Every bounded entire function is constant.
] <cha-c02-cor-liouville>

#proof[
  Suppose $|f(z)| <= M$ for all $z in CC$. For any $a in CC$ and any radius $R > 0$, the
  Cauchy estimate (@cha-c02-thm-power-series) with $n = 1$ gives $|f'(a)| <= M / R$.
  Letting $R -> infinity$ forces $f'(a) = 0$ for all $a in CC$. Since $CC$ is connected,
  @cha-c01-prop-zero-deriv implies $f$ is constant.
]

#example("Fundamental theorem of algebra and boundedness on R")[
  + *Every nonconstant polynomial has a root in $CC$:* Suppose $P(z) = a_n z^n + dots + a_0$
    ($n >= 1$, $a_n != 0$) has no zero in $CC$. Then $f(z) = 1 / P(z)$ is entire. Since
    $|P(z)| -> infinity$ as $|z| -> infinity$, $|f(z)| -> 0$ at infinity; combined with
    continuity on a compact disk, $f$ is bounded on $CC$. By @cha-c02-cor-liouville, $f$ is
    constant, contradicting $n >= 1$.
  + *Boundedness on $RR$ is not enough:* The entire function $sin z$ satisfies
    $|sin x| <= 1$ for all $x in RR$, yet grows exponentially along the imaginary axis
    ($sin(i y) = i sinh y$) and is nonconstant.
] <cha-c02-ex-liouville>

== Laurent Series, Isolated Singularities, and Residues <cha-c02-sec-laurent>

When $f$ fails to be holomorphic at $a$---for example $1 / z$ or $e^(1 / z)$ at $0$---Taylor
expansion on a disk centered at $a$ is unavailable. Instead, $f$ is holomorphic on an
annulus $r_1 < |z - a| < r_2$. First we show that circle integrals inside an annulus are
independent of the radius.

#lemma("Radius independence and polar-box vanishing on an annulus")[
  + Let $0 < rho_1 < rho_2$ and $0 < theta_2 - theta_1 < 2 pi$. If $f$ is holomorphic
    on a neighborhood of the closed polar box
    $Q = {a + r e^(i theta) : rho_1 <= r <= rho_2, theta_1 <= theta <= theta_2}$,
    then $integral_(partial Q) f(w) dif w = 0$ for the positively oriented boundary.
  + If $f$ is holomorphic on the open annulus $A = {z in CC : r_1 < |z - a| < r_2}$,
    with $0 <= r_1 < r_2 <= infinity$, the counterclockwise integral
    $integral_(|w - a| = rho) f(w) dif w$ is independent of $rho in (r_1, r_2)$.
] <cha-c02-lem-annulus>

#proof[
  For (1), $f$ is $C^1$ near $Q$ by @cha-c02-thm-power-series. Writing $w = a + r e^(i theta)$,
  the chain rule gives
  $
    partial / (partial r) (f(a + r e^(i theta)) i r e^(i theta))
    &= f'(a + r e^(i theta)) i r e^(2 i theta) + f(a + r e^(i theta)) i e^(i theta) \
    &= partial / (partial theta) (f(a + r e^(i theta)) e^(i theta)).
  $
  The polar chart preserves orientation since its Jacobian determinant is $r > 0$.
  Integrating the displayed identity over the parameter rectangle and applying
  #part-ref(<ra-u06-thm-fubini>, [Fubini's theorem]) and the Fundamental Theorem of
  Calculus gives the zero boundary integral in (1). For (2), take $r_1 < rho_1 < rho_2 < r_2$
  and apply (1) to the two boxes with radii between $rho_1$ and $rho_2$ and angles
  in $[0, pi]$ and $[pi, 2 pi]$, respectively. Their radial edges cancel in pairs, leaving
  $integral_(|w-a|=rho_2) f(w) dif w = integral_(|w-a|=rho_1) f(w) dif w$.
]

Pairing @cha-c02-lem-annulus with the two-sided geometric series produces Laurent
expansions on annuli.

#theorem("Laurent series expansion")[
  Let $f$ be holomorphic on the annulus $A = {z in CC : r_1 < |z - a| < r_2}$. Then for
  every $z in A$,
  $ f(z) = sum_(n = -infinity)^infinity c_n (z - a)^n, $
  where the coefficients are given for any $rho in (r_1, r_2)$ by
  $ c_n = 1 / (2 pi i) integral_(|w - a| = rho) f(w) / (w - a)^(n + 1) dif w. $
  Both the nonnegative series ($n >= 0$) and negative-index series ($n < 0$) converge
  uniformly on every compact subannulus $s_1 <= |z - a| <= s_2$ ($r_1 < s_1 <= s_2 < r_2$).
] <cha-c02-thm-laurent>

*Proof strategy.* Fix $z in A$ and choose $r_1 < rho_1 < |z - a| < rho_2 < r_2$. Splitting
the annulus into polar boxes around $z$ relates $f(z)$ to the difference of outer and inner
Cauchy integrals. Expanding $(w - z)^(-1)$ in powers of $(z - a) / (w - a)$ on $|w - a| = rho_2$
and in powers of $(w - a) / (z - a)$ on $|w - a| = rho_1$ produces the positive and
negative parts, whose contour integrals agree across radii by @cha-c02-lem-annulus.

#proof[
  Fix $z in A$ and pick $r_1 < rho_1 < |z - a| < rho_2 < r_2$. Choose an angular seam
  at $theta_0$ distinct from the ray from $a$ through $z$. Partition
  $[rho_1, rho_2] times [theta_0, theta_0 + 2 pi]$ into rectangles of angular width less
  than $2 pi$, with the parameters of $z$ in the interior of a cell whose closed polar
  image $Q_0$ lies in a disk $B(z, eta) subset A$. The function $w |-> f(w) / (w - z)$
  is holomorphic near the closed image of every other cell. Apply @cha-c02-lem-annulus (1)
  to these cells and cancel the shared edges, including the seam. The resulting outer
  circle integral minus inner circle integral equals $integral_(partial Q_0) f(w) / (w - z) dif w$.
  On $B(z, eta)$, @cha-c02-thm-cauchy-disk applied to the continuous extension of
  $(f(w) - f(z)) / (w - z)$ gives zero integral of that quotient along $partial Q_0$.
  Choose $tau > 0$ so that $overline(B(z, tau))$ lies in the interior of $Q_0$. Splitting
  $Q_0 without B(z, tau)$ along the horizontal line through $z$ places its two halves in
  the slit domains of the logarithms $op("Log")(plus.minus i (w - z))$ (@cha-c01-ex-exp-trig).
  Integrating their derivative $(w - z)^(-1)$ over the half-region boundaries and
  cancelling the shared straight segments gives
  $ integral_(partial Q_0) (w - z)^(-1) dif w = integral_(|w - z| = tau) (w - z)^(-1) dif w = 2 pi i. $
  Hence
  $ f(z) = 1 / (2 pi i) integral_(|w - a| = rho_2) f(w) / (w - z) dif w - 1 / (2 pi i) integral_(|w - a| = rho_1) f(w) / (w - z) dif w. $

  On $|w - a| = rho_2$, $|z - a| < rho_2$, so
  $1 / (w - z) = sum_(n >= 0) (z - a)^n / (w - a)^(n + 1)$ converges uniformly in $w$;
  integrating termwise produces $sum_(n = 0)^infinity c_n (z - a)^n$ with $c_n$ evaluated on
  $|w - a| = rho_2$. On $|w - a| = rho_1$, $|w - a| < |z - a|$, so
  $ -1 / (w - z) = 1 / ((z - a) - (w - a)) = sum_(m = 1)^infinity (w - a)^(m - 1) / (z - a)^m $
  converges uniformly in $w$; integrating termwise yields
  $sum_(m = 1)^infinity c_(-m) (z - a)^(-m)$ with $c_(-m)$ evaluated on $|w - a| = rho_1$.
  By @cha-c02-lem-annulus (2), every $c_n$ is independent of $rho in (r_1, r_2)$. On any
  compact subannulus $s_1 <= |z - a| <= s_2$, choose $rho_2 in (s_2, r_2)$ and
  $rho_1 in (r_1, s_1)$. With $M_j = max_(|w - a| = rho_j) |f(w)|$, the $M L$-estimate
  gives the summable majorants $M_2 (s_2 / rho_2)^n$ and $M_1 (rho_1 / s_1)^m$
  for the nonnegative and negative powers, respectively.
]

Notice that a Laurent series depends on the *annulus*, not only on the formula for $f$:
expanding the same rational function inside vs. outside a pole gives completely different
expansions.

#example("Laurent series on two concentric annuli")[
  Consider $f(z) = 1 / (z (1 - z))$.
  + On $0 < |z| < 1$, expanding $(1 - z)^(-1) = sum_(n >= 0) z^n$ gives
    $ f(z) = z^(-1) + 1 + z + z^2 + dots, $
    so $integral_(|z|=r) f(z) dif z = 2 pi i$ for every $0 < r < 1$.
  + On $1 < |z| < infinity$, factoring out $-z$ gives
    $1 / (1 - z) = -z^(-1) (1 - z^(-1))^(-1) = -sum_(k >= 1) z^(-k)$, hence
    $ f(z) = -z^(-2) - z^(-3) - z^(-4) - dots, $
    so $integral_(|z|=R) f(z) dif z = 0$ for every $R > 1$ because both poles $0$ and $1$
    now lie inside the circle with cancelling residues $+1$ and $-1$.
] <cha-c02-ex-laurent>

Now specialize to a *punctured disk* $0 < |z - a| < R$, where $a$ is an *isolated
singularity* of $f$. The negative-index terms $sum_(n < 0) c_n (z - a)^n$ (the *principal
part*) partition isolated singularities into three mutually exclusive types.

#theorem("Classification of an isolated singularity")[
  Let $f$ be holomorphic on a punctured disk $0 < |z - a| < R$, with Laurent expansion
  $f(z) = sum_(n in ZZ) c_n (z - a)^n$. Exactly one of the following holds:
  + *(Removable singularity)* $c_n = 0$ for all $n < 0$; equivalently, $f$ is bounded on
    some punctured disk $0 < |z - a| < r$, and setting $f(a) = c_0$ extends $f$
    holomorphically across $a$.
  + *(Pole of order $m >= 1$)* $c_(-m) != 0$ while $c_n = 0$ for all $n < -m$; equivalently,
    $(z - a)^m f(z)$ extends holomorphically across $a$ with nonzero value $c_(-m)$ at $a$,
    and $|f(z)| -> infinity$ as $z -> a$.
  + *(Essential singularity)* $c_n != 0$ for infinitely many $n < 0$; in this case, $f$
    neither stays bounded near $a$ nor tends to $infinity$ as $z -> a$.
] <cha-c02-thm-singularity-class>

#proof[
  The three trichotomy conditions on the indices ${n < 0 : c_n != 0}$---empty, finite
  nonempty, or infinite---are mutually exclusive and exhaustive by @cha-c02-thm-laurent.

  In case (1), the Laurent series reduces to $sum_(n >= 0) c_n (z - a)^n$, which defines
  a holomorphic function on $B(a, R)$ agreeing with $f$ away from $a$; in particular, $f$
  is bounded near $a$. Conversely, if $|f(z)| <= M$ on $0 < |z - a| < r$, then for any
  $0 < rho < r$ and $n < 0$, the $M L$-estimate on @cha-c02-thm-laurent gives
  $ |c_n| <= 1 / (2 pi) dot M / rho^(n + 1) dot 2 pi rho = M rho^(-n). $
  Since $-n >= 1$, letting $rho -> 0^+$ forces $c_n = 0$ for all $n < 0$.

  In case (2), let $m = max{k >= 1 : c_(-k) != 0}$. Then
  $(z - a)^m f(z) = c_(-m) + c_(-m + 1)(z - a) + dots$ has no negative powers, so it
  extends holomorphically to $B(a, R)$ with value $c_(-m) != 0$ at $a$, forcing
  $|f(z)| = abs((z - a)^m f(z)) / abs(z - a)^m -> infinity$ as $z -> a$. Conversely, if
  $g(z) = (z - a)^m f(z)$ extends holomorphically with $g(a) != 0$, its Taylor series
  about $a$ divided by $(z - a)^m$ gives $c_(-m) = g(a) != 0$ and $c_n = 0$ for $n < -m$.

  In case (3), boundedness near $a$ would force case (1), while $|f(z)| -> infinity$ near
  $a$ would make $1 / f$ bounded and holomorphic near $a$ with $1 / f(z) -> 0$, giving
  $1 / f(z) = (z - a)^m h(z)$ with $h(a) != 0$ and forcing case (2).
]

#example("Three singularities at the origin")[
  At $z = 0$: $(sin z) / z = 1 - z^2 / 3! + dots$ is bounded near $0$ and has a *removable
  singularity*; $1 / z^3$ has a *pole of order $3$*; and $e^(1 / z) = sum_(k >= 0) z^(-k) / k!$
  has infinitely many negative powers, hence an *essential singularity* (diverging to
  $+infinity$ along $x -> 0^+$ and tending to $0$ along $x -> 0^-$).
] <cha-c02-ex-three-singularities>

Because every term $(z - a)^n$ with $n != -1$ integrates to $0$ around $|z - a| = r$,
only the coefficient of $(z - a)^(-1)$ survives loop integration.

#definition("Residue")[
  If $a$ is an isolated singularity of $f$, the *residue* of $f$ at $a$, written
  $upright("Res")_(z = a) f$, is the coefficient $c_(-1)$ of $(z - a)^(-1)$ in the Laurent
  series of $f$ about $a$. Equivalently, for any sufficiently small $r > 0$,
  $ upright("Res")_(z = a) f = 1 / (2 pi i) integral_(|z - a| = r) f(z) dif z. $
] <cha-c02-def-residue>

Computing residues at poles requires only taking limits or derivatives rather than finding
the full Laurent series.

#theorem("Residue extraction formulas")[
  If $f$ has a simple pole at $a$ (order $1$), then
  $ upright("Res")_(z = a) f = lim_(z -> a) (z - a) f(z). $
  More generally, if $f$ has a pole of order at most $m >= 1$ at $a$, then
  $ upright("Res")_(z = a) f = 1 / (m - 1)! (dif^(m - 1) / (dif z^(m - 1)) ((z - a)^m f(z)))|_(z = a). $
] <cha-c02-thm-residue-extraction>

#proof[
  By @cha-c02-thm-singularity-class, $g(z) := (z - a)^m f(z)$ extends holomorphically
  across $a$ with Taylor expansion $g(z) = sum_(j >= 0) c_(j - m) (z - a)^j$. The
  coefficient of $(z - a)^(m - 1)$ in $g$ is $c_(-1) = upright("Res")_(z = a) f$, which
equals $(g^((m - 1))(a)) / (m - 1)!$ by @cha-c02-thm-power-series. Setting $m = 1$ gives
  $g(a) = lim_(z -> a) (z - a) f(z)$.
]

A function holomorphic on an open set except for isolated poles is called *meromorphic*.
To integrate a meromorphic function around a general positively oriented simple closed
contour $Gamma = partial Omega$, we first make precise how $(z - a)^(-1)$ counts how many
times a closed contour winds around $a$.

#definition("Winding number (index)")[
  Let $gamma : [c, d] -> CC$ be a closed piecewise $C^1$ contour and let
  $a in CC without gamma([c, d])$. The *winding number* (or *index*) of $gamma$ around
  $a$ is
  $ op("Ind")_gamma (a) = 1 / (2 pi i) integral_gamma (dif z) / (z - a). $
] <cha-c02-def-winding>

For the counterclockwise circle $gamma(t) = a + r e^(i t)$ ($0 <= t <= 2 pi$),
@cha-c02-ex-first-integrals gives $op("Ind")_gamma (a) = 1$. Solely from the contour
integral definition, the winding number is always an integer and cannot jump inside any
connected component of $CC without gamma([c, d])$.

#lemma("Integrality and local constancy of the winding number")[
  Let $gamma : [c, d] -> CC$ be a closed piecewise $C^1$ contour. Then
  $op("Ind")_gamma (a) in ZZ$ for every $a in CC without gamma([c, d])$, and
  $a |-> op("Ind")_gamma (a)$ is constant on each connected component of
  $CC without gamma([c, d])$. Moreover, $op("Ind")_gamma (a) = 0$ on the unbounded
  component.
] <cha-c02-lem-winding>

#proof[
  Fix $a in CC without gamma([c, d])$ and define
  $ Phi(t) = integral_c^t (gamma'(s)) / (gamma(s) - a) dif s quad (t in [c, d]), $
  summing over the smooth subintervals of $gamma$. Then $Phi$ is continuous on $[c, d]$
  and $C^1$ on each smooth subinterval with $Phi'(t) = (gamma'(t)) / (gamma(t) - a)$.
  Setting $g(t) = (gamma(t) - a) e^(-Phi(t))$, the product and chain rules
  (@cha-c01-ex-exp-trig) give
  $ g'(t) = gamma'(t) e^(-Phi(t)) - (gamma(t) - a) Phi'(t) e^(-Phi(t)) = 0 $
  on each smooth subinterval. By #part-ref(<ra-u04-thm-ftc2>, [the Fundamental Theorem
  of Calculus]) and continuity of $g$, $g$ is constant on $[c, d]$, so
  $(gamma(d) - a) e^(-Phi(d)) = (gamma(c) - a) e^0$. Since $gamma(d) = gamma(c) != a$,
  $e^(Phi(d)) = 1$, forcing $Phi(d) = 2 pi i k$ for some $k in ZZ$ and hence
  $op("Ind")_gamma (a) = k in ZZ$.

  Because $gamma([c, d])$ is compact, $delta := op("dist")(a, gamma([c, d])) > 0$. For
  $|b - a| < delta / 2$, every point $z$ on $gamma$ satisfies $|z - b| >= delta / 2$, so
  the $M L$-estimate (@cha-c02-lem-ml-ftc) gives
  $
    |op("Ind")_gamma (b) - op("Ind")_gamma (a)|
    &= abs(b - a) / (2 pi) abs(integral_gamma (dif z) / ((z - b)(z - a))) \
    &<= (L(gamma) |b - a|) / (pi delta^2) -> 0 quad (b -> a).
  $
  Since $op("Ind")_gamma$ maps $CC without gamma([c, d])$ continuously into the discrete
  set $ZZ$, it is constant on each connected component by
  #part-ref(<co3-def-connected>, [connectedness]). Finally, for
  $|a| > sup |gamma| + L(gamma) / (2 pi)$,
  $ |op("Ind")_gamma (a)| <= L(gamma) / (2 pi (|a| - sup |gamma|)) < 1 $
  forces the integer $op("Ind")_gamma (a)$ to be $0$, and constancy on connected
  components extends $op("Ind")_gamma (a) = 0$ to the entire unbounded component of
  $CC without gamma([c, d])$.
]

#reference-note[
  Beyond disks (@cha-c02-thm-cauchy-disk) and concentric annuli (@cha-c02-lem-annulus),
  proving Cauchy's theorem and the exact interior index for an arbitrary piecewise $C^1$
  simple closed contour requires Jordan-curve topology and polygonal or homological
  approximation. We cite two standard global theorems (see Taylor, *Introduction to
  Complex Analysis*, Chapters 2 and 4):
  + *General closed-contour Cauchy theorem (homological version):* If $U subset CC$ is
    open, $h : U -> CC$ is holomorphic, and $gamma$ is a closed piecewise $C^1$ contour in
    $U$ with $op("Ind")_gamma (w) = 0$ for every $w in CC without U$, then
    $integral_gamma h(z) dif z = 0$. In particular, if $Omega$ is a bounded domain with
    piecewise $C^1$ simple closed boundary $Gamma = partial Omega$ and $h$ is holomorphic
    on an open neighborhood of $overline(Omega)$, then $integral_Gamma h(z) dif z = 0$.
  + *Interior winding number of a positively oriented Jordan boundary:* For a bounded
    domain $Omega$ with positively oriented piecewise $C^1$ simple closed boundary
    $Gamma = partial Omega$, $op("Ind")_Gamma (a) = 1$ for every $a in Omega$.
  For circular contours (such as $|z| = 2$ in @cha-c02-fig-residue-contour), both facts
  follow elementarily from @cha-c02-thm-cauchy-disk, @cha-c02-lem-annulus, and
  @cha-c02-ex-first-integrals without invoking Jordan-curve topology.
]

#theorem("Residue theorem")[
  Let $Omega subset CC$ be a bounded domain with positively oriented piecewise $C^1$ simple
  closed boundary $Gamma = partial Omega$, and let $f$ be meromorphic on an open
  neighborhood of $overline(Omega)$ with no poles on $Gamma$. Let $A = {a_1, dots, a_k}$
  be the finite set of poles of $f$ in $Omega$. Then
  $ integral_Gamma f(z) dif z = 2 pi i sum_(a in A) upright("Res")_(z = a) f(z). $
] <cha-c02-thm-residue-theorem>

#proof[
  If $A$ were infinite, compactness of $overline(Omega)$ would force an accumulation
  point of poles, contradicting isolation; hence $A$ is finite. At each $a_j in A$,
  subtract from $f$ its principal part
  $P_j (z) = sum_(n = 1)^(m_j) c_(j, -n) (z - a_j)^(-n)$. Then
  $h(z) := f(z) - sum_(j = 1)^k P_j (z)$ has only removable singularities at
  $a_1, dots, a_k$, so by @cha-c02-thm-singularity-class $h$ extends holomorphically to an
  open neighborhood of $overline(Omega)$.

  By the general closed-contour Cauchy theorem cited in the preceding reference note,
  $integral_Gamma h(z) dif z = 0$. Meanwhile, on $Gamma$, each negative power
  $(z - a_j)^(-n)$ ($n >= 2$) has the global holomorphic primitive
  $(z - a_j)^(1 - n) / (1 - n)$ on $CC without {a_j}$ and therefore integrates to $0$
  along the closed contour $Gamma$ by @cha-c02-lem-ml-ftc. For $n = 1$, the Jordan
  winding-number theorem cited above gives
  $ integral_Gamma (z - a_j)^(-1) dif z = 2 pi i dot op("Ind")_Gamma (a_j) = 2 pi i $
  for each $a_j in Omega$ (with $c_(j, -1) = upright("Res")_(z = a_j) f$). Therefore
  $
    integral_Gamma f(z) dif z
    &= sum_(j = 1)^k c_(j, -1) integral_Gamma (z - a_j)^(-1) dif z \
    &= 2 pi i sum_(a in A) upright("Res")_(z = a) f(z).
  $
]

#remark("Boundary excision vs. principal-part subtraction")[
  Notice how subtracting the principal parts $P_j$ reduces the general contour integral
  immediately to Cauchy vanishing for $h$ and the elementary winding integral
  $integral_Gamma (z - a_j)^(-1) dif z = 2 pi i$. Equivalently, excising small clockwise
  circles $|z - a_j| = r_j$ leaves $f$ holomorphic on the punctured region
  (@cha-c02-fig-residue-contour), showing that $integral_Gamma f$ equals the sum of the
  counterclockwise integrals around the individual excised circles.
] <cha-c02-rem-excision>

#figure(
  cetz.canvas({
    import cetz.draw: *

    let outer-color = rgb("#2468a2")
    let hole-color = rgb("#c76532")
    let axes-color = luma(175)

    content((0, 2.52), text(size: 9pt, weight: "bold")[Excision around the two poles], anchor: "south")
    line((-2.25, 0), (2.25, 0), stroke: 0.6pt + axes-color)
    line((0, -2.25), (0, 2.25), stroke: 0.6pt + axes-color)
    circle((0, 0), radius: 2, fill: none, stroke: 1.25pt + outer-color)
    circle((0, 1), radius: 0.36, fill: rgb("#fff1e5"), stroke: 1.05pt + hole-color)
    circle((0, -1), radius: 0.36, fill: rgb("#fff1e5"), stroke: 1.05pt + hole-color)

    // At the right edge, the outer arrow points up (counterclockwise).
    line((2, 0), (1.85, -0.23), stroke: 1.2pt + outer-color)
    line((2, 0), (2.15, -0.23), stroke: 1.2pt + outer-color)
    // At the right edge, both hole arrows point down (clockwise).
    line((0.36, 1), (0.22, 1.17), stroke: 1.0pt + hole-color)
    line((0.36, 1), (0.50, 1.17), stroke: 1.0pt + hole-color)
    line((0.36, -1), (0.22, -0.83), stroke: 1.0pt + hole-color)
    line((0.36, -1), (0.50, -0.83), stroke: 1.0pt + hole-color)

    circle((0, 1), radius: 0.055, fill: outer-color, stroke: none)
    circle((0, -1), radius: 0.055, fill: outer-color, stroke: none)
    content((-1.75, 0.8), text(size: 9pt, weight: "bold")[$Gamma$], anchor: "west")
    content((0.55, 1.04), text(size: 8pt)[$z=i$], anchor: "west")
    content((0.55, 0.82), text(size: 7pt)[$upright("Res")_(z=i) f=1/2$], anchor: "west")
    content((0.55, -0.96), text(size: 8pt)[$z=-i$], anchor: "west")
    content((0.55, -1.18), text(size: 7pt)[$upright("Res")_(z=-i) f=1/2$], anchor: "west")
    content((1.05, 1.45), text(size: 8pt)[$Omega$], anchor: "west")
    content((2.27, -0.18), text(size: 8pt)[Re $z$], anchor: "west")
    content((0.12, 2.27), text(size: 8pt)[Im $z$], anchor: "south")
  }),
  caption: [
    The outer contour $Gamma: |z|=2$ is counterclockwise; the boundaries of the excised disks around $i$ and $-i$ are clockwise. These are exactly the boundary components of the punctured domain, with no connecting or branch cuts. For $f(z)=z/(z^2+1)$, each pole has residue $1/2$.
  ],
  kind: "diagram",
  supplement: [Diagram],
  placement: none,
) <cha-c02-fig-residue-contour>

#example("A residue calculation with two poles and a real improper integral")[
  + *Closed contour:* For $Gamma : |z| = 2$ and $f(z) = z / (z^2 + 1) = z / ((z - i)(z + i))$,
    both simple poles $i$ and $-i$ lie inside $Gamma$. By @cha-c02-thm-residue-extraction,
    $upright("Res")_(z = i) f = i / (2 i) = 1 / 2$ and
    $upright("Res")_(z = -i) f = (-i) / (-2 i) = 1 / 2$. Hence @cha-c02-thm-residue-theorem
    gives $integral_Gamma z / (z^2 + 1) dif z = 2 pi i (1 / 2 + 1 / 2) = 2 pi i$.
  + *Real improper integral:* For $R > 1$, let $Gamma_R$ consist of $[-R, R]$ on $RR$ closed
    by the upper semicircle $C_R = {R e^(i t) : 0 <= t <= pi}$. Inside $Gamma_R$, $1 / (z^2 + 1)$
    has only the simple pole $z = i$ with residue $1 / (2 i)$. Thus
    $integral_(Gamma_R) (z^2 + 1)^(-1) dif z = pi$. Since $|z^2 + 1| >= R^2 - 1$ on $C_R$,
    the $M L$-estimate bounds $|integral_(C_R) (z^2 + 1)^(-1) dif z| <= pi R / (R^2 - 1) -> 0$
    as $R -> infinity$, recovering $integral_(-infinity)^infinity (x^2 + 1)^(-1) dif x = pi$.
] <cha-c02-ex-residue-calc>

== Counting Zeros: Argument Principle and Rouch#("\u{00E9}") <cha-c02-sec-zeros>

The residue theorem also counts zeros and poles inside a contour without solving any
algebraic equations: passing to the logarithmic derivative $f' / f$ turns zero orders and
pole orders into simple-pole residues.

#theorem("Argument principle")[
  Let $f$ be meromorphic on a neighborhood of the closure $overline(Omega)$ of a bounded
  domain with positively oriented piecewise $C^1$ simple boundary $Gamma = partial Omega$,
  and assume $f$ has no zero or pole on $Gamma$. If $N$ and $P$ denote the total number of
  zeros and poles of $f$ in $Omega$, each counted with multiplicity, then
  $ 1 / (2 pi i) integral_Gamma (f'(z)) / f(z) dif z = N - P. $
] <cha-c02-thm-argument-principle>

#proof[
  Near a zero $a in Omega$ of order $m >= 1$, the Taylor series gives
  $f(z) = (z - a)^m g(z)$ with $g$ holomorphic near $a$ and $g(a) != 0$. Taking the
  logarithmic derivative yields
  $ (f'(z)) / f(z) = m / (z - a) + (g'(z)) / g(z), $
  where $g' / g$ is holomorphic at $a$; thus $f' / f$ has a simple pole at $a$ with residue
  $m$. Similarly, near a pole $b in Omega$ of order $k >= 1$, writing
  $f(z) = (z - b)^(-k) h(z)$ with $h(b) != 0$ gives
  $(f'(z)) / f(z) = -k / (z - b) + (h'(z)) / h(z)$, so $f' / f$ has a simple pole at $b$ with
  residue $-k$. At all other points of $overline(Omega)$, $f$ is holomorphic and nonzero,
  so $f' / f$ is holomorphic. Applying @cha-c02-thm-residue-theorem to $f' / f$ gives
  $N - P$.
]

Geometrically, $integral_Gamma ((f'(z)) / f(z)) dif z = integral_(f compose Gamma) w^(-1) dif w$
measures $2 pi i$ times the integer winding number of the image curve $f compose Gamma$
around $0$. A small perturbation of $f$ on $Gamma$ cannot alter that integer.

#theorem("Rouch\u{00E9}'s theorem")[
  Let $Omega subset CC$ be a bounded domain with positively oriented piecewise $C^1$ simple
  boundary $Gamma = partial Omega$, and let $f$ and $g$ be holomorphic on an open
  neighborhood of $overline(Omega)$. If $|g(z)| < |f(z)|$ for every $z in Gamma$, then
  $f$ and $f + g$ have the same number of zeros in $Omega$, counted with multiplicity.
] <cha-c02-thm-rouche>

*Proof strategy.* Deform $f$ continuously into $f + g$ via $f_t = f + t g$ ($0 <= t <= 1$).
The strict inequality $|g| < |f|$ keeps $f_t$ zero-free on $Gamma$ throughout the
homotopy, so the zero-counting integral $N(t)$ varies continuously in $t$ while taking
only integer values---forcing $N(0) = N(1)$.

#proof[
  For every $t in [0, 1]$ and $z in Gamma$, the triangle inequality and $|g(z)| < |f(z)|$
  give
  $ |f(z) + t g(z)| >= |f(z)| - t |g(z)| >= |f(z)| - |g(z)| > 0. $
  Thus $f_t = f + t g$ has no zeros on $Gamma$ (and no poles in $overline(Omega)$). By
  @cha-c02-thm-argument-principle, the number of zeros $N(t)$ of $f_t$ in $Omega$ equals
  $ N(t) = 1 / (2 pi i) integral_Gamma (f'(z) + t g'(z)) / (f(z) + t g(z)) dif z. $
  Because $Gamma times [0, 1]$ is compact and the continuous function
  $(z, t) |-> |f(z) + t g(z)|$ is strictly positive there, it attains a positive minimum;
  hence the integrand is uniformly continuous on each smooth subinterval of $Gamma$ times
  $[0, 1]$, making $N : [0, 1] -> ZZ$ continuous. Since $[0, 1]$ is connected and
  $ZZ$ is discrete, $N(t)$ is constant, giving $N(1) = N(0)$.
]

Notice why the strict inequality $|g| < |f|$ on $Gamma$ cannot be relaxed to $|g| <= |f|$:
on $|z| = 1$, $f(z) = z$ has one zero inside $|z| < 1$ and $g(z) = -z$ satisfies
$|g(z)| = |f(z)| = 1$, yet $f + g equiv 0$ vanishes everywhere (while $f(z) = z - 1/2$ and
$g(z) = 1/2 - z$ also break the boundary zero-free condition).
Boundedness of $Omega$ is equally essential: on the unbounded exterior domain
$Omega = {z in CC : |z| > 1}$, the holomorphic functions $f(z) = 1$ and $g(z) = z / 2$
satisfy $|g(z)| = 1 / 2 < 1 = |f(z)|$ everywhere on $partial Omega$, yet $f$ has no
zeros in $Omega$ while $f(z) + g(z) = 1 + z / 2$ has a zero at $z = -2 in Omega$.

#example("Rouch\u{00E9} proves a root count without solving the equation")[
  On $|z| = 2$, compare $f(z) = z^3$ and $g(z) = 2 z + 1$. Along $|z| = 2$,
  $ |g(z)| <= 2 |z| + 1 = 5 < 8 = |f(z)|. $
  By @cha-c02-thm-rouche, $z^3 + 2 z + 1$ has the same number of zeros in $|z| < 2$ as
  $z^3$, namely three counted with multiplicity. Repeating the comparison on $|z| = 3 / 4$
  with dominant term $f_1 (z) = 2 z$ and perturbation $g_1 (z) = z^3 + 1$ gives
  $ |g_1 (z)| <= (3 / 4)^3 + 1 = 91 / 64 < 3 / 2 = |f_1 (z)|. $
  Hence $z^3 + 2 z + 1$ has exactly *one* zero in $|z| < 3 / 4$ and the remaining two
  zeros in the annulus $3 / 4 < |z| < 2$ (none can lie on $|z| = 3 / 4$ by the strict bound).
] <cha-c02-ex-rouche-annulus>

#key-idea[
  Goursat's triangle subdivision establishes Cauchy vanishing without assuming continuity of
  $f'$, unlocking disk primitives and Cauchy's integral formula. That single boundary
  integral forces every holomorphic function to be locally a convergent power series, fixing
  uniqueness from interior accumulation points, the maximum modulus and Liouville rigidity
  theorems, and Laurent classification of isolated singularities. Excising poles converts
  meromorphic loop integrals into finite sums of $c_(-1)$ residues, turning $f' / f$ into
  a topological zero-counter stabilized by Rouch#("\u{00E9}")'s boundary dominance $|g| < |f|$.
]

== Exercises <cha-c02-sec-exercises>

#exercise("Removable or not?")[Classify the singularity at $0$ of $(e^z-1)/z^2$. Find its residue.] <cha-ex-removable>

#exercise("A residue at infinity is unnecessary")[Compute
$
  integral_(|z|=3) (z+1)/(z(z-1)) dif z
$
by residues and verify the result by partial fractions.] <cha-ex-residue>

#exercise("Use Rouch\u{00E9}'s theorem")[Show that $z^5+4z+1$ has exactly five zeros in $|z|<2$.] <cha-ex-rouche>

#exercise("Cauchy estimate for an entire function")[Suppose $f$ is entire and $|f(z)| <= C (1 + |z|)^(5/2)$ for all $z in CC$. Use Cauchy's estimates (@cha-c02-thm-power-series) to prove that $f$ is a polynomial of degree at most $2$.] <cha-ex-entire-poly>

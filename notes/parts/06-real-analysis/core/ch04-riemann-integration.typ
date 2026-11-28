#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/parts/06-real-analysis/lib.typ": reading-guide

= Riemann Integration and Convergence of Functions <ra-u04>

Undergraduate calculus computes integrals $integral_a^b f(x) dif x$ by guessing an
antiderivative $F$ and evaluating $F(b) - F(a)$. Yet two foundational questions remain open:
why should an arbitrary continuous function possess an antiderivative or a well-defined area
at all, and which discontinuous functions can still be integrated? Moreover, even simple
sequences of continuous functions $f_n -> 0$ pointwise on $[0, 1]$ can satisfy
$integral_0^1 f_n (x) dif x = 1$ for every $n$, showing that pointwise limits need not
commute with integration.

To answer both questions rigorously, we construct the integral directly from interval
partitions via upper and lower Darboux sums, pinpoint exactly how large a discontinuity set
Darboux sums can tolerate, prove both halves of the fundamental theorem of calculus, and
identify uniform convergence as the mode that stabilizes Riemann integrals under limits.

#prerequisites[
  - *Formal Part VI Core:* Real completeness, suprema, and the Archimedean property
    (@ra-u01-def-complete, @ra-u01-lem-archimedean); compactness, Heine--Borel, sequential
    compactness (including the Lebesgue number step), Heine--Cantor uniform continuity, and
    uniform convergence (@co3-thm-heine-borel, @ra-u02-prop-compact-equivalence,
    @ra-u02-thm-heine-cantor, @ra-u02-def-uniform-conv); and differentiation rules,
    mean-value theorem, and zero-derivative constancy (@ra-u03-thm-derivative-rules,
    @ra-u03-thm-mvt, @ra-u03-cor-mvt).
  - *Informal intuition (for motivation only):* Signed area under a curve and antiderivative
    calculations from elementary calculus motivate definitions and are never relied upon inside
    Core proofs.
]

#reading-guide((
  ([Darboux sums and Riemann integrability], [Rock, *Arbitrarily Close*, Ch. 6, *Integration*; Axler, Ch. 1], [Darboux criterion proved here], [#("\u{00A7}")4.1]),
  ([Fundamental theorem of calculus], [Rock, Ch. 6], [Rock, Ch. 5 for differentiation], [#("\u{00A7}")4.2]),
  ([Uniform convergence and integrals], [Rock, Ch. 7], [Axler, Ch. 3 for Lebesgue convergence], [#("\u{00A7}")4.3]),
))

== Partitions and Darboux sums <ra-u04-sec-darboux>

Instead of sampling $f$ at arbitrary intermediate points immediately, Darboux's approach
traps the area between guaranteed rectangular underestimates and overestimates built on
finite partitions of the domain $[a, b]$.

#definition("Partitions and upper/lower sums")[
  For $a < b$, a _partition_ of $[a, b]$ is a finite strictly increasing tuple
  $P = (a = x_0 < x_1 < dots < x_n = b)$. Its _mesh_ is $op("mesh")(P) = max_(1 <= i <= n) (x_i - x_(i-1))$.
  On $[a, a]$ use the partition $(a)$ with no cells and mesh $0$.
  For bounded $f : [a, b] -> RR$ with $a <= b$, define
  $
    M_i = sup_(x in [x_(i-1), x_i]) f(x) quad text("and") quad m_i = inf_(x in [x_(i-1), x_i]) f(x).
  $
  Its _upper_ and _lower Darboux sums_ are
  $
    U(f, P) = sum_(i=1)^n M_i (x_i - x_(i-1))
    quad text("and") quad
    L(f, P) = sum_(i=1)^n m_i (x_i - x_(i-1)).
  $
  On the partition $(a)$, both sums are empty and equal to $0$.
] <ra-u04-def-darboux>

Boundedness of $f$ guarantees that every $m_i$ and $M_i$ is finite, with $m_i <= M_i$ and
hence $L(f, P) <= U(f, P)$. A partition $Q$ _refines_ $P$ if every grid point of $P$ belongs
to $Q$. Adding one point $c in (x_(i-1), x_i)$ splits $[x_(i-1), x_i]$ into two pieces on
which the supremum can only drop and the infimum can only rise, so inductively
$L(f, P) <= L(f, Q) <= U(f, Q) <= U(f, P)$. Taking a common refinement $P union Q$ of any two
partitions $P$ and $Q$ therefore yields $L(f, P) <= L(f, P union Q) <= U(f, P union Q) <=
U(f, Q)$, so $sup_P L(f, P) <= inf_P U(f, P)$ always holds. Integrability asks that this gap
vanish.

#definition("Riemann integrability")[
  A bounded function $f : [a, b] -> RR$ is _Riemann integrable_ if
  $sup_P L(f, P) = inf_P U(f, P)$, where the supremum and infimum range over all partitions
  $P$ of $[a, b]$. The common value is written
  $
    integral_a^b f(x) dif x
  $
  (and we set $integral_a^a f = 0$ and $integral_b^a f = -integral_a^b f$ when $a < b$).
] <ra-u04-def-riemann>

#example("Upper and lower sums for a linear function and a step function")[
  + Let $f(x) = x$ on $[0, 1]$ and take the uniform partition $P_n = (0, 1/n, 2/n, dots, 1)$.
    On $[ (i-1)/n, i/n ]$, $m_i = (i-1)/n$ and $M_i = i/n$, so
    $
      L(f, P_n) = sum_(i=1)^n (i-1)/n^2 = (n - 1)/(2 n)
      quad text("and") quad
      U(f, P_n) = sum_(i=1)^n i/n^2 = (n + 1)/(2 n).
    $
    As $n -> infinity$, both approach $1/2$, so $f$ is Riemann integrable with
    $integral_0^1 x dif x = 1/2$.
  + Let $g(x) = 1$ for $x >= 1/2$ and $g(x) = 0$ for $x < 1/2$ on $[0, 1]$. For
    $0 < delta < 1/2$, use the partition $(0, 1/2 - delta, 1/2 + delta, 1)$. The middle cell
    contributes $2 delta$ to the Darboux gap, while the other cells have zero oscillation.
    The lower and upper sums are $1/2 - delta$ and $1/2 + delta$, so
    $integral_0^1 g(x) dif x = 1/2$ despite the jump discontinuity.
] <ra-u04-ex-step-and-linear>

#theorem("Darboux criterion")[
  A bounded function $f : [a, b] -> RR$ is Riemann integrable iff upper and lower Darboux
  sums can be brought arbitrarily close:
  $
    f text("is Riemann integrable") quad <=> quad &forall epsilon > 0, exists P text("partition of") [a, b], \
      &U(f, P) - L(f, P) < epsilon.
  $
] <ra-u04-thm-darboux>

#proof[
  Write $underline(I) = sup_P L(f, P)$ and $overline(I) = inf_P U(f, P)$; as shown above,
  $underline(I) <= overline(I)$. If $underline(I) = overline(I) = I$, given $epsilon > 0$
  choose partitions $P_1, P_2$ with $L(f, P_1) > I - epsilon/2$ and $U(f, P_2) < I + epsilon/2$.
  For the common refinement $P = P_1 union P_2$,
  $
    U(f, P) - L(f, P) <= U(f, P_2) - L(f, P_1) < (I + epsilon/2) - (I - epsilon/2) = epsilon.
  $
  Conversely, if for every $epsilon > 0$ there is $P$ with $U(f, P) - L(f, P) < epsilon$,
  then $0 <= overline(I) - underline(I) <= U(f, P) - L(f, P) < epsilon$ for every
  $epsilon > 0$, forcing $underline(I) = overline(I)$.
]

Next we connect Darboux sums to Riemann's original definition using arbitrary sample points
$xi_(k, i) in [x_(k, i-1), x_(k, i)]$, which is essential for proving linearity of the
integral cleanly.

*Proof strategy.* Fix a single partition $Q$ with Darboux gap below $epsilon/2$. Any
sufficiently fine partition $P$ has most of its subintervals lying cleanly inside cells of
$Q$---whose gaps sum to at most $U(f, Q) - L(f, Q) < epsilon/2$---while the finitely many
subintervals of $P$ that straddle interior grid points of $Q$ have total length controlled by
$op("mesh")(P)$.

#theorem("Convergence of tagged Riemann sums")[
  Let $f : [a, b] -> RR$ be bounded and Riemann integrable. If a sequence of partitions
  $P_k = (x_(k, 0) < dots < x_(k, n_k))$ has $op("mesh")(P_k) -> 0$ and
  $xi_(k, i) in [x_(k, i-1), x_(k, i)]$, then
  $
    sum_(i=1)^(n_k) f(xi_(k, i))(x_(k, i) - x_(k, i-1)) -> integral_a^b f(x) dif x.
  $
] <ra-u04-thm-tagged-sums>

#proof[
  If $a = b$, every tagged sum and the integral equal $0$. For $a < b$, put
  $I = integral_a^b f(x) dif x$ and $M = sup_(x in [a, b]) abs(f(x)) + 1$. Given
  $epsilon > 0$, choose by @ra-u04-thm-darboux a partition $Q = (a = y_0 < y_1 < dots < y_r = b)$
  with $U(f, Q) - L(f, Q) < epsilon/2$. Set $delta = epsilon / (4 (r + 1) M)$ and choose $K$
  so that $op("mesh")(P_k) < delta$ for all $k >= K$.

  Fix $k >= K$. Notice first that for every partition $P$,
  $L(f, P) <= sum_i f(xi_i)(x_i - x_(i-1)) <= U(f, P)$ and $L(f, P) <= I <= U(f, P)$, so it
  suffices to show $U(f, P_k) - L(f, P_k) < epsilon$. Form the common refinement
  $R_k = P_k union Q$. Every subinterval $J$ of $P_k$ either has no grid point of $Q$ in its
  interior (so $J$ is already a subinterval of $R_k$ lying inside a single cell of $Q$),
  or contains one or more $y_j$ in its interior. There are at most $r - 1$ interior
  points $y_1, dots, y_(r-1)$, so at most $r - 1$ subintervals of $P_k$ straddle points of
  $Q$; on each such subinterval $[x_(k, i-1), x_(k, i)]$, we have $M_i - m_i <= 2 M$ and
  $x_(k, i) - x_(k, i-1) < delta$. Summing separately over non-straddling and straddling
  subintervals gives
  $
    U(f, P_k) - L(f, P_k) <= (U(f, Q) - L(f, Q)) + (r - 1) dot 2 M delta < epsilon/2 + epsilon/2 = epsilon,
  $
  since the non-straddling terms form part of $U(f, R_k) - L(f, R_k) <= U(f, Q) - L(f, Q)$.
  Thus $abs(sum_(i=1)^(n_k) f(xi_(k, i))(x_(k, i) - x_(k, i-1)) - I) < epsilon$ for $k >= K$.
]

#proposition("Basic Riemann-integral laws")[
  Let $f, g : [a, b] -> RR$ be Riemann integrable and $alpha, beta in RR$. Then
  $alpha f + beta g$ and $|f|$ are Riemann integrable. For $a <= c <= b$,
  $
    integral_a^b (alpha f + beta g) dif x
      &= alpha integral_a^b f dif x + beta integral_a^b g dif x, \
    f <= g &=> integral_a^b f dif x <= integral_a^b g dif x, \
    integral_a^c f dif x + integral_c^b f dif x &= integral_a^b f dif x, \
    abs(integral_a^b f dif x) &<= integral_a^b abs(f) dif x \
      &<= (b - a) sup_(x in [a, b]) abs(f(x)).
  $
] <ra-u04-prop-integral-laws>

#proof[
  For any subinterval $I_i = [x_(i-1), x_i]$ and any $x, y in I_i$,
  $
    (alpha f + beta g)(x) - (alpha f + beta g)(y)
    &<= |alpha| (M_i (f) - m_i (f)) \
    &quad + |beta| (M_i (g) - m_i (g)).
  $
  For any partition $P$, taking suprema of these differences on each cell gives
  $
    U(alpha f + beta g, P) - L(alpha f + beta g, P)
    &<= |alpha|(U(f, P) - L(f, P)) \
    &quad + |beta|(U(g, P) - L(g, P)).
  $
  A common refinement of partitions with arbitrarily small gaps for $f$ and $g$ makes the
  right-hand side arbitrarily small. Thus $alpha f + beta g$ is integrable by the Darboux
  criterion. Apply @ra-u04-thm-tagged-sums to all three functions on the same partitions
  with mesh tending to zero, using the same tags. Linearity of each finite sum then gives
  linearity of the integral.

  Similarly, $abs(abs(f(x)) - abs(f(y))) <= abs(f(x) - f(y))$ forces
  $U(|f|, P) - L(|f|, P) <= U(f, P) - L(f, P)$, proving $|f|$ is integrable. Monotonicity
  $f <= g => L(f, P) <= L(g, P)$ gives the integral inequality. For domain additivity,
  restricting any partition $P$ refined to include $c$ into $P_1$ on $[a, c]$ and $P_2$ on
  $[c, b]$ gives
  $
    U(f, P) - L(f, P) &= (U(f, P_1) - L(f, P_1)) + (U(f, P_2) - L(f, P_2)), \
    L(f, P) &= L(f, P_1) + L(f, P_2),
  $
  showing integrability on $[a, c]$ and $[c, b]$ and additivity of the integrals. Finally,
  $-|f| <= f <= |f|$ and monotonicity give $|integral_a^b f| <= integral_a^b |f|$, and
  $|f| <= sup_([a, b]) |f|$ yields the second estimate.
]

#recall("Uniform Continuity on Compact Intervals")[
  By Heine--Cantor (@ra-u02-thm-heine-cantor), every continuous function $f : [a, b] -> RR$
  is uniformly continuous: for any $eta > 0$ there is $delta > 0$ such that
  $|x - y| < delta => |f(x) - f(y)| < eta$ uniformly across $[a, b]$.
]

#theorem("Continuous functions are Riemann integrable")[
  Every continuous real-valued function on a compact interval $[a, b]$ is Riemann integrable.
] <ra-u04-thm-cont-integrable>

#proof[
  If $a = b$, the function is integrable by the singleton convention. Otherwise, $f$ is
  uniformly continuous on $[a, b]$ by Heine--Cantor (@ra-u02-thm-heine-cantor). Given
  $epsilon > 0$, choose $delta > 0$ so that $|f(x) - f(y)| < epsilon / (b - a)$ whenever
  $|x - y| < delta$. Take a partition $P$ of mesh less than $delta$. On each subinterval
  $[x_(i-1), x_i]$, $f$ attains its maximum and minimum (@ra-u02-thm-extreme), so
  $M_i - m_i < epsilon / (b - a)$ and therefore $U(f, P) - L(f, P) < epsilon$. By
  @ra-u04-thm-darboux, $f$ is Riemann integrable.
]

Continuity is not necessary for Riemann integrability: bounded monotone functions---which may
have infinitely many jump discontinuities---also satisfy the Darboux criterion by telescoping.

#proposition("Monotone functions are Riemann integrable")[
  Every bounded monotone function on a compact interval $[a, b]$ is Riemann integrable.
] <ra-u04-prop-monotone>

#proof[
  If $a = b$, the singleton convention applies. Otherwise, suppose $f$ is nondecreasing on
  $[a, b]$ and partition $[a, b]$ into $n$ equal subintervals
  of length $h = (b - a)/n$. On $[x_(i-1), x_i]$, monotonicity gives $m_i = f(x_(i-1))$ and
  $M_i = f(x_i)$, so
  $
    U(f, P_n) - L(f, P_n) = h sum_(i=1)^n (f(x_i) - f(x_(i-1))) = (b - a)(f(b) - f(a)) / n -> 0.
  $
  By @ra-u04-thm-darboux, $f$ is Riemann integrable. For a nonincreasing function apply this
  argument to $-f$.
]

Yet boundedness alone does *not* ensure Riemann integrability: a positive lower bound on
the oscillation of $f$ on every nondegenerate subinterval prevents the Darboux gap from
becoming arbitrarily small.

#example("A bounded function that is not Riemann integrable")[
  Let $f = 1$ on $QQ inter [0, 1]$ and $f = 0$ on $[0, 1] without QQ$ (the Dirichlet
  function). By density of both the rationals and the irrationals (@ra-u01-lem-archimedean),
  every nondegenerate subinterval $[x_(i-1), x_i]$ satisfies $M_i = 1$ and $m_i = 0$, so
  $U(f, P) = 1$ and $L(f, P) = 0$ for every partition $P$. Hence $f$ is not Riemann
  integrable. Its discontinuity set is all of $[0, 1]$; quantifying when a discontinuity set
  is small enough to permit Riemann integrability motivates the null-set condition below and
  the systematic measure theory of Chapters 5--6.
] <ra-u04-ex-dirichlet>

To make "smallness" of the discontinuity set precise without yet constructing Lebesgue
measure, we define null sets directly via open-interval covers and characterize
discontinuity points via oscillation.

#definition("Null sets and oscillation for the Lebesgue criterion")[
  A set $E subset.eq [a, b]$ is _null_ if for every $epsilon > 0$ there is a countable
  family of open intervals $(I_k)_(k >= 1)$ covering $E$ with total length under $epsilon$
  (where $|(c, d)| = d - c$):
  $
    E text("is null") quad <=> quad &forall epsilon > 0, exists (I_k)_(k >= 1) text("open intervals"), \
      &(E subset.eq union.big_(k=1)^infinity I_k and sum_(k=1)^infinity |I_k| < epsilon).
  $
  (As an optional forward signpost, this is the condition that $E$ has outer measure zero in
  @ra-extB-def-outer of Chapter 6; no measure theory is assumed here.)

  For bounded $f : [a, b] -> RR$, the _oscillation_ of $f$ on a nonempty $S subset.eq [a, b]$
  is $op("osc")(f, S) = sup_S f - inf_S f$, and the _oscillation at $x in [a, b]$_ is
  $
    op("osc")(f, x) = inf_(r > 0) op("osc")(f, B(x, r) inter [a, b]).
  $
  Thus $f text("is continuous at") x <=> op("osc")(f, x) = 0$.
] <ra-u04-def-null>

*Proof strategy.* Decompose the discontinuity set $D_f$ into the closed sets
$D_(1/m) = {x in [a, b] : op("osc")(f, x) >= 1/m}$. If $f$ is integrable, Darboux gaps
below $eta delta$ force subintervals of oscillation $>= eta$ to have total length $< delta$.
Conversely, if $D_f$ is null, each compact set $D_eta$ can be covered by *finitely* many open
intervals of tiny total length; the complement is a finite union of compact intervals inside
which every point has $op("osc")(f, x) < eta$, allowing us to refine the complement to
subintervals of oscillation $< eta$ via a Lebesgue number.

#theorem("Lebesgue criterion for Riemann integrability")[
  Let $f : [a, b] -> RR$ be bounded and let $D_f subset.eq [a, b]$ be its set of
  discontinuity points. Then $f$ is Riemann integrable on $[a, b]$ if and only if $D_f$ is
  null in the sense of @ra-u04-def-null.
] <ra-u04-thm-lebesgue-criterion>

#proof[
  If $a = b$, the function is continuous on the singleton and its integral is $0$, so the
  criterion holds. Assume $a < b$ below.

  Put $D_eta = {x in [a, b] : op("osc")(f, x) >= eta}$ for $eta > 0$; then
  $D_f = union.big_(m=1)^infinity D_(1/m)$. Notice each $D_eta$ is closed: if
  $x in [a, b] without D_eta$, some open interval $B(x, r)$ has
  $op("osc")(f, B(x, r) inter [a, b]) < eta$, so every $y in B(x, r) inter [a, b]$ also has
  $op("osc")(f, y) < eta$ and lies outside $D_eta$.

  *Only if.* Assume $f$ is Riemann integrable and fix $eta > 0$ and $epsilon > 0$. Choose a
  partition $P = (a = x_0 < dots < x_n = b)$ with $U(f, P) - L(f, P) < eta epsilon / 2$. Any
  point $x in D_eta$ either belongs to the finite grid ${x_0, dots, x_n}$---which we cover by
  $n + 1$ open intervals of total length $< epsilon / 2$---or lies in an open subinterval
  $(x_(i-1), x_i)$, forcing $M_i - m_i >= op("osc")(f, x) >= eta$. Letting $cal(I)$ be the
  set of indices $i$ for which $(x_(i-1), x_i)$ meets $D_eta$, we have
  $
    eta sum_(i in cal(I)) (x_i - x_(i-1)) <= sum_(i in cal(I)) (M_i - m_i)(x_i - x_(i-1)) <= U(f, P) - L(f, P) < (eta epsilon) / 2,
  $
  so $sum_(i in cal(I)) (x_i - x_(i-1)) < epsilon / 2$. Together with the endpoint intervals,
  $D_eta$ is covered by finitely many open intervals of total length $< epsilon$. Thus each
  $D_(1/m)$ is null; covering $D_(1/m)$ with total length $< epsilon / 2^m$ and uniting the
  covers shows $D_f$ is null.

  *If.* Assume $D_f$ is null and fix $epsilon > 0$. Set $M = sup_(x in [a, b]) abs(f(x)) + 1$
  and $eta = epsilon / (2 (b - a) + 1)$. Since $D_eta subset.eq D_f$ is closed and bounded,
  it is compact (@co3-thm-heine-borel), and because $D_eta$ is null, any countable
  open-interval cover of $D_eta$ of total length $< epsilon / (4 M)$ reduces to finitely
  many open intervals $I_1, dots, I_N$ covering $D_eta$ with $sum_(k=1)^N |I_k| < epsilon / (4 M)$.
  The complement $K = [a, b] without union.big_(k=1)^N I_k$ is a finite union of pairwise
  disjoint closed intervals (possibly degenerate singletons) inside $[a, b] without D_eta$.
  For every $x in K$, $op("osc")(f, x) < eta$, so there is $r_x > 0$ with
  $op("osc")(f, B(x, r_x) inter [a, b]) < eta$. Covering the compact set $K$ by finitely
  many $B(x_j, r_(x_j))$ and taking a Lebesgue number $delta > 0$ for this open cover of $K$
  (@ra-u02-prop-compact-equivalence), refine each nondegenerate closed interval of $K$ to
  have mesh $< delta$. Combining those partition points with the endpoints of $I_k inter [a, b]$
  gives a partition $P$ of $[a, b]$ whose subintervals fall into two types: those inside $K$
  (each contained in some $B(x_j, r_(x_j))$, hence having $M_i - m_i < eta$) and those
  contained in $union.big_(k=1)^N overline(I_k)$ (whose total length is at most
  $sum_(k=1)^N |I_k| < epsilon / (4 M)$ and on which $M_i - m_i <= 2 M$). Therefore
  $
    U(f, P) - L(f, P) < eta (b - a) + 2 M dot epsilon/(4 M) <= epsilon/2 + epsilon/2 = epsilon,
  $
  and @ra-u04-thm-darboux shows $f$ is Riemann integrable.
]

By this theorem, the Dirichlet function in @ra-u04-ex-dirichlet has $D_f = [0, 1]$, which is
not null (any cover of $[0, 1]$ by open intervals has a finite subcover whose lengths sum to
at least $1$), confirming it is not Riemann integrable. Conversely, every countable set is
null (enumerate it as $(q_k)$ and cover $q_k$ by an interval of length $epsilon / 2^(k+1)$),
matching @ra-u04-ex-jumps.

== The fundamental theorem of calculus <ra-u04-sec-ftc>

Having built the integral from Darboux partitions, we now prove that differentiation and
Riemann integration invert one another.

#theorem("Fundamental theorem, Part I")[
  Let $a < b$. If $f : [a, b] -> RR$ is continuous, then $F$ defined by
  $
    F(x) = integral_a^x f(t) dif t
  $
  is differentiable on $(a, b)$ and $F'(x) = f(x)$ (with one-sided derivatives at $a$ and $b$).
] <ra-u04-thm-ftc1>

#proof[
  Because $f$ is continuous on $[a, b]$, @ra-u04-thm-cont-integrable ensures $F(x)$ is well
  defined. Fix $x in (a, b)$ and $h != 0$ with $x + h in [a, b]$. Domain additivity and
  linearity (@ra-u04-prop-integral-laws) give
  $
    (F(x + h) - F(x))/h - f(x) = 1/h integral_x^(x+h) (f(t) - f(x)) dif t.
  $
  By the triangle bound in @ra-u04-prop-integral-laws,
  $
    abs((F(x + h) - F(x))/h - f(x)) <= sup_(t "between" x "and" x+h) abs(f(t) - f(x)).
  $
  Given $epsilon > 0$, continuity of $f$ at $x$ provides $delta > 0$ such that
  $|t - x| < delta => |f(t) - f(x)| < epsilon$. For $0 < |h| < delta$, every $t$ between
  $x$ and $x + h$ satisfies $|t - x| <= |h| < delta$, so the supremum is at most $epsilon$.
  Thus $F'(x) = f(x)$. The same estimate with $h > 0$ at $a$ and $h < 0$ at $b$ gives the
  corresponding one-sided derivatives.
]

#theorem("Fundamental theorem, Part II")[
  If $F in C^1([a, b])$, then
  $
    integral_a^b F'(x) dif x = F(b) - F(a).
  $
] <ra-u04-thm-ftc2>

#proof[
  If $a = b$, both sides are $0$. Otherwise, since $F'$ is continuous on $[a, b]$,
  @ra-u04-thm-cont-integrable guarantees $F'$ is
  Riemann integrable. For any partition $P = (a = x_0 < x_1 < dots < x_n = b)$, the
  mean-value theorem (@ra-u03-thm-mvt) supplies tags $xi_i in (x_(i-1), x_i)$ with
  $
    F(x_i) - F(x_(i-1)) = F'(xi_i)(x_i - x_(i-1)).
  $
  Summing over $i = 1, dots, n$ telescopes to $F(b) - F(a) = sum_(i=1)^n F'(xi_i)(x_i - x_(i-1))$.
  Taking a sequence of partitions $P_k$ with $op("mesh")(P_k) -> 0$,
  @ra-u04-thm-tagged-sums forces the right-hand side to converge to $integral_a^b F'(x) dif x$.
]

#example("A change in accumulation point")[
  If $f$ is continuous on $[a, b]$, the map $x |-> integral_a^x f(t) dif t$ is the unique
  antiderivative of $f$ that vanishes at $a$. Any other antiderivative $G$ satisfies
  $(G - F)' = 0$ on $(a, b)$, so $G - F$ is constant by @ra-u03-cor-mvt.
] <ra-u04-ex-antiderivative>

== Rules for integration <ra-u04-sec-integration-rules>

Pairing the differentiation rules from Chapter 3 (@ra-u03-thm-derivative-rules) with both
parts of the fundamental theorem yields the two workhorse computational identities of
single-variable integration.

#theorem("Integration by parts")[
  For $f, g in C^1([a, b])$:
  $
    integral_a^b f(x) g'(x) dif x =
    f(b) g(b) - f(a) g(a) - integral_a^b f'(x) g(x) dif x.
  $
] <ra-u04-thm-integration-by-parts>

#proof[
  By @ra-u03-thm-derivative-rules, $(f g)' = f' g + f g'$ is continuous on $[a, b]$.
  Applying @ra-u04-thm-ftc2 to $f g$ and using linearity (@ra-u04-prop-integral-laws) gives
  $f(b) g(b) - f(a) g(a) = integral_a^b f' g dif x + integral_a^b f g' dif x$; rearranging
  proves the identity.
]

#theorem("Integration by substitution")[
  Let $phi : [a, b] -> RR$ be continuously differentiable and $f$ continuous on an interval
  containing $phi([a, b])$. Then
  $
    integral_(phi(a))^(phi(b)) f(x) dif x = integral_a^b f(phi(t)) phi'(t) dif t.
  $
] <ra-u04-thm-substitution>

#proof[
  Let $m$ and $M$ be the minimum and maximum of $phi$ on $[a, b]$. Extend the restriction of
  $f$ to $[m, M]$ continuously to $[m-1, M+1]$ by the constants $f(m)$ to the left and $f(M)$
  to the right. By @ra-u04-thm-ftc1 the extension has a $C^1$ primitive $F$ on $(m-1, M+1)$
  with $F' = f$ on $[m, M]$. The chain rule (@ra-u03-thm-derivative-rules) now gives
  $(F compose phi)'(t) = f(phi(t)) phi'(t)$, continuous on $[a, b]$. Applying
  @ra-u04-thm-ftc2 to $F compose phi$ on $[a, b]$ and to $F$ between $phi(a)$ and $phi(b)$
  gives
  $
    integral_a^b f(phi(t)) phi'(t) dif t = F(phi(b)) - F(phi(a)) = integral_(phi(a))^(phi(b)) f(x) dif x.
  $
]

#corollary("Inverse change of variable")[
  Let $phi : [a, b] -> [c, d]$ (with $a < b$ and $c < d$) be $C^1$ and strictly
  monotone onto $[c, d]$, and put $s = phi^(-1)(c)$ and $t = phi^(-1)(d)$. Then for
  every continuous $f : [c, d] -> RR$,
  $
    integral_c^d f(x) dif x = integral_s^t f(phi(u)) phi'(u) dif u.
  $
  For strictly decreasing $phi$, one has $s = b > a = t$, so the inverse reverses the
  endpoint order; the oriented-integral convention ($integral_b^a = -integral_a^b$) keeps
  the identity as written, with no absolute value.
] <ra-u04-cor-inverse-substitution>

#proof[
  If $phi$ is strictly increasing, then $phi(a) = c$ and $phi(b) = d$, so $s = a$ and
  $t = b$, and @ra-u04-thm-substitution gives $integral_c^d f(x) dif x = integral_a^b
  f(phi(u)) phi'(u) dif u = integral_s^t f(phi(u)) phi'(u) dif u$. If $phi$ is strictly
  decreasing, then $phi(a) = d$ and $phi(b) = c$, so $s = b$ and $t = a$; applying
  @ra-u04-thm-substitution on $[a, b]$ and reversing both oriented integrals
  (@ra-u04-def-riemann) yields
  $
    integral_c^d f(x) dif x &= -integral_d^c f(x) dif x = -integral_(phi(a))^(phi(b)) f(x) dif x \
    &= -integral_a^b f(phi(u)) phi'(u) dif u = integral_b^a f(phi(u)) phi'(u) dif u = integral_s^t f(phi(u)) phi'(u) dif u.
  $
  For example, on $[a, b] = [0, 1]$ with $phi(u) = 1 - u$, the image is $[c, d] = [0, 1]$
  with $s = phi^(-1)(0) = 1$ and $t = phi^(-1)(1) = 0$, and indeed
  $integral_0^1 f(x) dif x = integral_1^0 f(1 - u)(-1) dif u = integral_0^1 f(1 - u) dif u$.
]

== Convergence of integrable functions <ra-u04-sec-convergence>

Finally, we return to the problem of exchanging limits and integrals. Because Darboux sums
measure the supremum error across the entire interval $[a, b]$, uniform convergence passes
through the Riemann integral automatically.

#theorem("Uniform limits and Riemann integrals")[
  If Riemann-integrable functions $f_n : [a, b] -> RR$ converge uniformly to $f$ on $[a, b]$,
  then $f$ is Riemann integrable and
  $
    integral_a^b f_n (x) dif x -> integral_a^b f(x) dif x.
  $
] <ra-u04-thm-uniform-integral>

#proof[
  If $a = b$, the functions are integrable on the singleton and all integrals equal $0$.
  For $a < b$, given $epsilon > 0$, choose $N$ such that $sup_(x in [a, b]) abs(f_n (x) - f(x)) <
  epsilon / (3 (b - a))$ for all $n >= N$. Fix $n >= N$; since $f_n$ is bounded and
  $abs(f) <= abs(f_n) + epsilon / (3 (b - a))$, $f$ is bounded. Choose a partition $P$ with
  $U(f_n, P) - L(f_n, P) < epsilon / 3$. Because $f_n (x) - epsilon / (3(b-a)) <= f(x) <=
  f_n (x) + epsilon / (3(b-a))$ everywhere, we have $U(f, P) <= U(f_n, P) + epsilon / 3$ and
  $L(f, P) >= L(f_n, P) - epsilon / 3$, whence $U(f, P) - L(f, P) < epsilon$. By
  @ra-u04-thm-darboux, $f$ is Riemann integrable. Moreover, by @ra-u04-prop-integral-laws,
  $
    abs(integral_a^b f_n (x) dif x - integral_a^b f(x) dif x)
    <= (b - a) sup_(x in [a, b]) abs(f_n (x) - f(x)) -> 0.
  $
]

Pointwise convergence alone fails dramatically---not only can the integral jump across a limit,
the pointwise limit of Riemann-integrable functions need not even remain Riemann integrable
(for example, let $f_n$ equal $1$ on the first $n$ rationals in $[0, 1]$ and $0$ elsewhere:
each $f_n$ is integrable with integral $0$, yet $f_n$ increases pointwise to the
non-integrable Dirichlet function of @ra-u04-ex-dirichlet).

#example("Pointwise convergence does not commute with integration")[
  On $[0, 1]$, set $f_n (x) = n(n+1)x^(n-1)(1-x)$ for $n >= 2$. Each $f_n$ is continuous
  and vanishes at $0$ and $1$. For each fixed $0 < x < 1$, the geometric decay of $x^(n-1)$
  dominates the factor $n(n+1)$, so $f_n (x) -> 0$. Yet @ra-u04-thm-ftc2 gives
  $
    integral_0^1 f_n (x) dif x = n(n+1) (1/n - 1/(n+1)) = 1.
  $
  Thus pointwise convergence alone does not justify interchanging limit and integral.
  Uniform convergence is sufficient here; Chapter 7 gives other sufficient conditions.
] <ra-u04-ex-spike>

Riemann integration cleanly integrates continuous and monotone functions via domain
partitions and ties differentiation to integration via the fundamental theorem, yet it hits
a hard structural ceiling on highly discontinuous functions (@ra-u04-ex-dirichlet) and
pointwise limits (@ra-u04-ex-spike). Overcoming that ceiling requires measuring sets on the
target side rather than partitioning the domain into intervals---the subject of Chapters 5--7.

#key-idea[
  Darboux sums control oscillation by partitioning the domain $[a, b]$, which captures
  bounded functions with a null discontinuity set. Uniform convergence is sufficient to pass
  limits through the integral. Measure theory gives other ways to control the sets where
  convergence fails to be uniform.
]

== Exercises <ra-u04-sec-exercises>

#exercise("Continuous functions on a compact interval")[
  Prove directly from uniform continuity that $f(x)=sqrt(x)$ is Riemann
  integrable on $[0,1]$, without computing its integral.
] <ra-u04-ex-sqrt>

#exercise("A monotone function's jump set")[
  Let $f$ be increasing and bounded on $[a,b]$. Show that it has at most
  countably many discontinuities. (Hint: for each positive integer $m$, there
  can be only finitely many jumps larger than $1/m$.)
] <ra-u04-ex-jumps>

#exercise("Uniform convergence estimate")[
  If $f_n,f$ are bounded and integrable on $[a,b]$, prove
  $ |integral_a^b f_n-integral_a^b f| <= (b-a)sup_x|f_n (x)-f(x)|. $
] <ra-u04-ex-estimate>

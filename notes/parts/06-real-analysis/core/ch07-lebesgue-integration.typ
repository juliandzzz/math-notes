#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/parts/06-real-analysis/lib.typ": reading-guide
#import "@preview/cetz:0.5.3"

= Lebesgue Integration and Convergence Theorems <ra-u06>

In Chapter 4, the Darboux integral stalled on two concrete problems: it could not integrate
the Dirichlet indicator $bold(1)_(QQ inter [0, 1])$ (@ra-u04-ex-dirichlet), and pointwise
limits $f_n -> f$ failed to preserve integrability or commute with integration
(@ra-u04-ex-spike). Both obstructions arose because Riemann's construction slices the
domain $[a, b]$ into intervals without regard to how violently $f$ oscillates.

Chapters 5 and 6 supplied the missing machinery: measurable sets, Lebesgue measure
$lambda$, product measures $mu times nu$, and dyadic simple approximations from below.
Slicing the *range* rather than the domain now defines $integral f dif mu$ on any measure
space, and opens three central questions: when can limits pass inside the integral, when
does $integral f dif lambda$ agree with the Riemann integral on $[a, b]$, and when can
iterated integrals over $X times Y$ be exchanged?

#prerequisites[
  - *Formal Part VI Core:* Real completeness and series (@ra-u01-def-complete,
    @ra-u01-thm-monotone, @ra-u01-thm-absolute); Riemann integrability and Darboux sums
    (@ra-u04-def-riemann, @ra-u04-ex-dirichlet, @ra-u04-ex-spike); measures, continuity of
    measure, measurable functions, and simple approximation (@ra-u05-def-measure,
    @ra-u05-thm-continuity-measure, @ra-u05-def-measurable, @ra-u05-prop-limits,
    @ra-u05-def-simple, @ra-u05-thm-simple-approx); and Lebesgue measure, pi-lambda
    uniqueness, push-forwards, and product measures (@ra-extB-thm-caratheodory,
    @ra-extB-lem-pilambda, @ra-extB-def-pushforward, and the product algebra, sections,
    and uniqueness in @ra-extB-thm-product, whose countable-additivity existence step is
    completed in #("\u{00A7}")7.4 below).
  - *Informal intuition (for motivation only):* Signed area and iterated double integrals from
    undergraduate calculus motivate definitions and are never relied upon inside Core proofs.
]

#reading-guide((
  ([Integral of simple and nonnegative functions], [Axler, *Measure, Integration & Real Analysis*, Ch. 3], [Tao, #("\u{00A7}")1.3 (linked only)], [#("\u{00A7}")7.1]),
  ([Monotone, Fatou and dominated convergence], [Axler, Ch. 3], [Tao, #("\u{00A7}")1.5 (linked only)], [#("\u{00A7}")7.2--7.3]),
  ([Tonelli and Fubini], [Axler, Ch. 5], [Tao, #("\u{00A7}")1.7 (linked only)], [#("\u{00A7}")7.4]),
))

== Constructing the integral <ra-u06-sec-definition>

#recall("Simple Functions and Monotone Simple Approximation")[
  By @ra-u05-def-simple, a nonnegative simple function is a finite sum
  $phi = sum_(i=1)^m a_i bold(1)_(E_i)$ with $a_i >= 0$ and measurable sets $E_i in Sigma$.
  By @ra-u05-thm-simple-approx, every nonnegative measurable function $f : Omega ->
  [0, infinity]$ is the pointwise limit of an increasing sequence of nonnegative simple
  functions $0 <= phi_1 <= phi_2 <= dots <= f$.
]

We first integrate nonnegative simple functions by weighting each output value $a_i$ by the
measure of its domain piece $E_i$ (using the standard measure-theoretic convention
$0 dot infinity = 0$). Because a simple function can be written in multiple ways by splitting
sets, we first verify well-definedness and linearity on simple functions.

#lemma("Integral of nonnegative simple functions")[
  For a nonnegative simple function $phi : Omega -> [0, infinity)$ written with pairwise
  disjoint measurable sets $E_1, dots, E_m in Sigma$ and $a_i >= 0$ as
  $phi = sum_(i=1)^m a_i bold(1)_(E_i)$, the quantity
  $
    integral phi dif mu := sum_(i=1)^m a_i mu(E_i) in [0, infinity]
  $
  depends only on the function $phi$ and not on its representation. Moreover, for
  nonnegative simple $phi, psi$ and $c >= 0$, we have $integral (c phi) dif mu = c integral
  phi dif mu$, $integral (phi + psi) dif mu = integral phi dif mu + integral psi dif mu$,
  and $phi <= psi => integral phi dif mu <= integral psi dif mu$.
] <ra-u06-lem-simple-integral>

#proof[
  Suppose $phi = sum_(i=1)^m a_i bold(1)_(E_i) = sum_(j=1)^r b_j bold(1)_(F_j)$ are two
  disjoint measurable representations partitioning $Omega$ (include $E_0 = (union.big E_i)^c$
  with $a_0 = 0$ if needed). On each nonempty intersection $E_i inter F_j$, $phi$ takes the
  constant value $a_i = b_j$. Finite additivity of $mu$ gives $mu(E_i) = sum_(j=1)^r
  mu(E_i inter F_j)$ and $mu(F_j) = sum_(i=1)^m mu(E_i inter F_j)$, whence
  $
    sum_(i=1)^m a_i mu(E_i) = sum_(i=1)^m sum_(j=1)^r a_i mu(E_i inter F_j) = sum_(j=1)^r sum_(i=1)^m b_j mu(E_i inter F_j) = sum_(j=1)^r b_j mu(F_j).
  $
  Positive homogeneity is immediate from $c phi = sum_i (c a_i) bold(1)_(E_i)$. For
  additivity and monotonicity, refine both $phi$ and $psi$ onto the common disjoint
  measurable partition ${E_i inter F_j}$: there $phi + psi = sum_(i, j) (a_i + b_j)
  bold(1)_(E_i inter F_j)$ integrates to $sum_(i, j) a_i mu(E_i inter F_j) + sum_(i, j)
  b_j mu(E_i inter F_j) = integral phi dif mu + integral psi dif mu$, and $phi <= psi$
  implies $a_i <= b_j$ whenever $E_i inter F_j != emptyset$, giving
  $integral phi dif mu <= integral psi dif mu$.
]

@ra-u06-fig-partitions illustrates the contrast between Riemann's domain partition and
Lebesgue's range-slice approximation.

#let lebesgue-curve(x) = 0.5 + 0.3 * calc.sin(4 * calc.pi * x)
#let lebesgue-height(y) = 3 * y

#figure(
  cetz.canvas({
    import cetz.draw: *

    let curve-color = rgb("#17324d")
    let lower-fill = rgb("#cfe4f7")
    let upper-color = rgb("#c65b43")
    let left-x = 0.35
    let plot-width = 4.9
    let right-x = 7.0

    content((left-x + plot-width / 2, 3.35), text(size: 9pt, weight: "bold")[Domain partition: Darboux], anchor: "south")
    content((right-x + plot-width / 2, 3.35), text(size: 9pt, weight: "bold")[Range partition: Lebesgue], anchor: "south")

    // Lower rectangles are filled; upper rectangles are outlines. The eight
    // subintervals end at every extremum of this particular curve.
    for i in range(0, 8) {
      let a = i / 8
      let b = (i + 1) / 8
      let xa = left-x + plot-width * a
      let xb = left-x + plot-width * b
      let ya = lebesgue-height(lebesgue-curve(a))
      let yb = lebesgue-height(lebesgue-curve(b))
      let low = if ya < yb { ya } else { yb }
      let high = if ya > yb { ya } else { yb }
      rect((xa, 0), (xb, low), fill: lower-fill, stroke: none)
      rect((xa, 0), (xb, high), fill: none, stroke: 0.65pt + upper-color)
    }

    // The range partition uses four horizontal bands over the same graph.
    rect((right-x, lebesgue-height(0.2)), (right-x + plot-width, lebesgue-height(0.35)), fill: rgb("#e7efff"), stroke: none)
    rect((right-x, lebesgue-height(0.35)), (right-x + plot-width, lebesgue-height(0.5)), fill: rgb("#fff0dc"), stroke: none)
    rect((right-x, lebesgue-height(0.5)), (right-x + plot-width, lebesgue-height(0.65)), fill: rgb("#e3f3e8"), stroke: none)
    rect((right-x, lebesgue-height(0.65)), (right-x + plot-width, lebesgue-height(0.8)), fill: rgb("#f8e6ef"), stroke: none)
    for value in (0.2, 0.35, 0.5, 0.65, 0.8) {
      line((right-x, lebesgue-height(value)), (right-x + plot-width, lebesgue-height(value)), stroke: 0.35pt + luma(205))
    }

    // Both panels show the same curve f(x) = 0.5 + 0.3 sin(4 pi x).
    line(
      ..range(0, 65).map(i => {
        let x = i / 64
        (left-x + plot-width * x, lebesgue-height(lebesgue-curve(x)))
      }),
      stroke: 1.35pt + curve-color,
    )
    line(
      ..range(0, 65).map(i => {
        let x = i / 64
        (right-x + plot-width * x, lebesgue-height(lebesgue-curve(x)))
      }),
      stroke: 1.35pt + curve-color,
    )

    // Axes and ticks for the Darboux panel.
    line((left-x, 0), (left-x + plot-width, 0), stroke: 0.75pt + luma(70))
    line((left-x, 0), (left-x, 2.55), stroke: 0.75pt + luma(70))
    for value in (0.2, 0.5, 0.8) {
      let y = lebesgue-height(value)
      line((left-x - 0.06, y), (left-x + 0.06, y), stroke: 0.55pt + luma(70))
      content((left-x - 0.12, y), text(size: 7pt)[$#value$], anchor: "east")
    }
    for value in (0, 0.5, 1) {
      let x = left-x + plot-width * value
      line((x, -0.04), (x, 0.04), stroke: 0.55pt + luma(70))
      content((x, -0.1), text(size: 7pt)[$#value$], anchor: "north")
    }
    content((left-x + 0.28, 2.88), text(size: 7pt)[lower rectangle], anchor: "west")
    rect((left-x, 2.82), (left-x + 0.2, 2.96), fill: lower-fill, stroke: none)
    content((left-x + 2.55, 2.88), text(size: 7pt)[upper rectangle], anchor: "west")
    rect((left-x + 2.28, 2.82), (left-x + 2.48, 2.96), fill: none, stroke: 0.65pt + upper-color)

    // The lower rows show preimage intervals up to endpoint membership.
    line((right-x, 0), (right-x + plot-width, 0), stroke: 0.75pt + luma(70))
    line((right-x, 0), (right-x, 2.55), stroke: 0.75pt + luma(70))
    for value in (0.2, 0.35, 0.5, 0.65, 0.8) {
      let y = lebesgue-height(value)
      line((right-x - 0.06, y), (right-x + 0.06, y), stroke: 0.55pt + luma(70))
      content((right-x - 0.12, y), text(size: 6.5pt)[$#value$], anchor: "east")
    }
    for value in (0, 0.5, 1) {
      let x = right-x + plot-width * value
      line((x, -0.04), (x, 0.04), stroke: 0.55pt + luma(70))
      content((x, -1.13), text(size: 7pt)[$#value$], anchor: "north")
    }

    let e1 = rgb("#3159a6")
    let e2 = rgb("#c87524")
    let e3 = rgb("#347c55")
    let e4 = rgb("#a44978")
    let e1-y = -0.18
    let e2-y = -0.43
    let e3-y = -0.68
    let e4-y = -0.93
    for row in (e1-y, e2-y, e3-y, e4-y) {
      line((right-x, row), (right-x + plot-width, row), stroke: 0.45pt + luma(210))
    }
    content((right-x - 0.12, e1-y), text(size: 7pt)[$E_1$], anchor: "east")
    content((right-x - 0.12, e2-y), text(size: 7pt)[$E_2$], anchor: "east")
    content((right-x - 0.12, e3-y), text(size: 7pt)[$E_3$], anchor: "east")
    content((right-x - 0.12, e4-y), text(size: 7pt)[$E_4$], anchor: "east")
    content((right-x + plot-width + 0.08, lebesgue-height(0.275)), text(size: 7pt)[$I_1$], anchor: "west")
    content((right-x + plot-width + 0.08, lebesgue-height(0.425)), text(size: 7pt)[$I_2$], anchor: "west")
    content((right-x + plot-width + 0.08, lebesgue-height(0.575)), text(size: 7pt)[$I_3$], anchor: "west")
    content((right-x + plot-width + 0.08, lebesgue-height(0.725)), text(size: 7pt)[$I_4$], anchor: "west")

    // Interval endpoints for the preimages; isolated points are not drawn.
    line((right-x + plot-width * (7 / 24), e1-y), (right-x + plot-width * (11 / 24), e1-y), stroke: 3pt + e1)
    line((right-x + plot-width * (19 / 24), e1-y), (right-x + plot-width * (23 / 24), e1-y), stroke: 3pt + e1)
    line((right-x + plot-width * (1 / 4), e2-y), (right-x + plot-width * (7 / 24), e2-y), stroke: 3pt + e2)
    line((right-x + plot-width * (11 / 24), e2-y), (right-x + plot-width * (1 / 2), e2-y), stroke: 3pt + e2)
    line((right-x + plot-width * (3 / 4), e2-y), (right-x + plot-width * (19 / 24), e2-y), stroke: 3pt + e2)
    line((right-x + plot-width * (23 / 24), e2-y), (right-x + plot-width, e2-y), stroke: 3pt + e2)
    line((right-x, e3-y), (right-x + plot-width * (1 / 24), e3-y), stroke: 3pt + e3)
    line((right-x + plot-width * (5 / 24), e3-y), (right-x + plot-width * (1 / 4), e3-y), stroke: 3pt + e3)
    line((right-x + plot-width * (1 / 2), e3-y), (right-x + plot-width * (13 / 24), e3-y), stroke: 3pt + e3)
    line((right-x + plot-width * (17 / 24), e3-y), (right-x + plot-width * (3 / 4), e3-y), stroke: 3pt + e3)
    line((right-x + plot-width * (1 / 24), e4-y), (right-x + plot-width * (5 / 24), e4-y), stroke: 3pt + e4)
    line((right-x + plot-width * (13 / 24), e4-y), (right-x + plot-width * (17 / 24), e4-y), stroke: 3pt + e4)
  }),
  caption: [
    For $f(x)=0.5+0.3 sin(4 pi x)$ on $[0,1]$, the left panel partitions the domain into eight intervals; the filled lower and outlined upper rectangles use the exact endpoint minima and maxima because each interval is monotone. The right panel partitions the range into $I_1=[0.2,0.35)$, $I_2=[0.35,0.5)$, $I_3=[0.5,0.65)$, and $I_4=[0.65,0.8]$ and shows the preimages $E_i=f^(-1)(I_i)$ up to finitely many endpoints. The Darboux rectangles have geometric areas, summed as $sum_j m_j Delta x_j$ or $sum_j M_j Delta x_j$; the simple-function integral instead weights each range level $a_i$ by the measure of its preimage, $sum_i a_i mu(E_i)$.
  ],
  kind: "diagram",
  supplement: [Diagram],
  placement: none,
) <ra-u06-fig-partitions>

To pass from simple functions to arbitrary nonnegative measurable functions, we take the
supremum over all simple lower bounds; for signed functions we split into positive and
negative parts.

#definition("Lebesgue integral for nonnegative and integrable functions")[
  If $f : Omega -> [0, infinity]$ is measurable, define its _Lebesgue integral_ by
  $
    integral f dif mu = sup {integral phi dif mu : phi text("simple measurable"), 0 <= phi <= f} in [0, infinity].
  $
  For a real-valued measurable function $f : Omega -> RR$, write $f^+ = max(f, 0)$ and
  $f^- = max(-f, 0)$, so $f = f^+ - f^-$ and $|f| = f^+ + f^-$. Whenever at least one of
  $integral f^+ dif mu$ and $integral f^- dif mu$ is finite, define
  $
    integral f dif mu = integral f^+ dif mu - integral f^- dif mu.
  $
  We call $f$ _integrable_ (or $mu$-integrable) when $integral |f| dif mu < infinity$
  (equivalently both $integral f^+ dif mu < infinity$ and $integral f^- dif mu < infinity$).
  For a measurable subset $E in Sigma$, write $integral_E f dif mu := integral (f bold(1)_E) dif mu$.
  For complex-valued measurable $f = u + i v$, $f$ is integrable if $|f|$ has finite
  integral (equivalently $u, v$ are integrable), with $integral f dif mu := integral u dif mu
  + i integral v dif mu$.
] <ra-u06-def-integral>

Notice two immediate consistency checks in @ra-u06-def-integral. First, if $phi >= 0$ is
already a simple measurable function, then @ra-u06-lem-simple-integral ensures every simple
$psi <= phi$ has $integral psi <= integral phi$, while $psi = phi$ is itself admissible; so
the supremum definition reproduces the simple-function integral. Second, for signed $f$,
requiring $integral |f| dif mu < infinity$ prevents indeterminate expressions
$infinity - infinity$ (@ra-u06-ex-integrability-algebra).

The nonnegative integral is unchanged by measurable modifications on measurable null
sets, even when it is infinite. If $f = g$ off a measurable null set $N$, every
nonnegative simple $phi <= f$ can be replaced by $phi bold(1)_(Omega without N) <= g$
without changing its simple integral. Taking suprema gives $integral f <= integral g$;
interchanging $f$ and $g$ gives equality. In particular, order inequalities holding
almost everywhere yield integral inequalities by the same cutoff argument.

#example("Integrating Dirichlet, Dirac, and counting measures")[
  + *Dirichlet indicator:* On $([0, 1], cal(M), lambda)$, $f = bold(1)_(QQ inter [0, 1])$ is
    simple measurable with $lambda(QQ inter [0, 1]) = 0$ (@ra-extB-ex-outer-calc), so
    $integral_([0, 1]) bold(1)_(QQ) dif lambda = 1 dot lambda(QQ inter [0, 1]) = 0$---succeeding
    where @ra-u04-ex-dirichlet failed.
  + *Dirac measure:* For $delta_(x_0)$ on $(Omega, Sigma)$ and any measurable
    $f : Omega -> [0, infinity]$, every simple $phi <= f$ has value
    $integral phi dif delta_(x_0) = phi(x_0) <= f(x_0)$, while the measurable level-set
    simple functions $c_n bold(1)_({f >= c_n})$ (taking $c_n = min(f(x_0), n)$) satisfy
    $c_n bold(1)_({f >= c_n}) <= f$ and evaluate under $delta_(x_0)$ to $c_n -> f(x_0)$,
    giving $integral f dif delta_(x_0) = f(x_0)$.
    $f : NN -> [0, infinity)$ has simple lower approximations $phi_N = sum_(n=0)^N f(n)
    bold(1)_({n})$, so $integral_NN f dif mu_"count" = sum_(n=0)^infinity f(n)$.
] <ra-u06-ex-dirichlet-and-dirac>

Monotonicity, positive homogeneity, and indicator evaluations follow straight from
@ra-u06-def-integral, while additivity $integral (f + g) = integral f + integral g$ uses
the monotone convergence theorem (@ra-u06-thm-mct) proved just below (whose own proof relies
only on simple-function linearity @ra-u06-lem-simple-integral, avoiding any circularity).

#proposition("Basic integral properties")[
  For nonnegative measurable $f, g : Omega -> [0, infinity]$ and $c >= 0$, the integral is
  monotone, positively homogeneous, and additive:
  $
    f <= g &=> integral f dif mu <= integral g dif mu, \
    integral (c f) dif mu &= c integral f dif mu, \
    integral (f + g) dif mu &= integral f dif mu + integral g dif mu, \
    integral bold(1)_E dif mu &= mu(E) quad (E in Sigma).
  $
] <ra-u06-prop-basic>

#proof[
  If $f <= g$, every simple $0 <= phi <= f$ also satisfies $phi <= g$, so taking suprema
  gives $integral f <= integral g$. For $c = 0$, $0 dot f equiv 0$ has integral $0$; for
  $c > 0$, $phi <= f <==> c phi <= c f$ sets up a bijection between admissible simple
  functions with $integral (c phi) = c integral phi$ (@ra-u06-lem-simple-integral), yielding
  $integral (c f) = c integral f$. Taking $phi = bold(1)_E$ gives
  $integral bold(1)_E dif mu = mu(E)$.

  For additivity, choose sequences of nonnegative simple measurable functions
$phi_n arrow.t f$ and $psi_n arrow.t g$ pointwise via @ra-u05-thm-simple-approx. Then
$phi_n + psi_n$ are nonnegative simple measurable functions increasing pointwise to $f + g$.
By @ra-u06-lem-simple-integral and @ra-u06-thm-mct (whose proof uses only
@ra-u06-lem-simple-integral),
  $
    integral (f + g) dif mu #pdf-math-align = lim_(n -> infinity) integral (phi_n + psi_n) dif mu #pdf-math-break
    #pdf-math-align = lim_(n -> infinity) (integral phi_n dif mu + integral psi_n dif mu) = integral f dif mu + integral g dif mu.
  $
]

#proposition("Linearity, null invariance, and the absolute-value bound")[
  Let $f, g$ be integrable real- or complex-valued functions and $alpha, beta$ scalars
  in the same field.
  $alpha f + beta g$ is integrable, and
  $
    integral (alpha f + beta g) dif mu
      &= alpha integral f dif mu + beta integral g dif mu, \
    abs(integral f dif mu) &<= integral abs(f) dif mu.
  $
  If $f = g$ almost everywhere, then $integral f dif mu = integral g dif mu$.
] <ra-u06-prop-signed-integral>

#proof[
  The pointwise bound $|alpha f + beta g| <= |alpha| |f| + |beta| |g|$ and
@ra-u06-prop-basic show $integral |alpha f + beta g| <= |alpha| integral |f| + |beta|
  integral |g| < infinity$, so $alpha f + beta g$ is integrable. In the real case, first check scaling:
if $alpha >= 0$ then $(alpha f)^plus.minus = alpha f^plus.minus$, whereas if $alpha < 0$
then $(alpha f)^+ = (-alpha) f^-$ and $(alpha f)^- = (-alpha) f^+$; in either case
$integral (alpha f) = alpha integral f$. For addition, whenever an integrable function
$h$ is written $h = u - v$ with nonnegative integrable $u, v$, rearranging
$h^+ + v = h^- + u$ and applying nonnegative additivity (@ra-u06-prop-basic) gives
$integral h^+ + integral v = integral h^- + integral u$, hence
$integral h = integral u - integral v$. Applying this identity to $h = f + g = (f^+ + g^+)
- (f^- + g^-)$ yields $integral (f + g) = integral f + integral g$.

  Next, $abs(integral f) = abs(integral f^+ - integral f^-) <= integral f^+ + integral f^-
  = integral |f|$. In the complex case, linearity follows by expanding real and imaginary
  parts and applying real linearity. Choose $u in CC$ with $abs(u) = 1$ such that
  $u integral f = abs(integral f)$. Then
  $abs(integral f) = Re (integral (u f)) = integral Re(u f) <= integral |f|$.
  The inequality follows by integrating the nonnegative difference $|f| - Re(u f)$.
  In either field, if $f = g$ almost everywhere then $integral |f - g| = 0$ by null
  invariance for nonnegative functions. Hence $abs(integral f - integral g) <= integral |f - g| = 0$.
]

#example("Why integrability is needed for signed algebra")[
  On $RR$ with Lebesgue measure, let $f = 1$ and $g = -1$. Then
  $
    integral f dif lambda &= infinity, \
    integral g dif lambda &= -infinity, \
    integral (f + g) dif lambda &= 0.
  $
  Thus $integral f + integral g$ is undefined although the integral of the sum is zero;
  without integrability the signed linearity formula need not make sense.
] <ra-u06-ex-integrability-algebra>

== Monotone convergence and Fatou <ra-u06-sec-mct>

We now establish the fundamental convergence theorems of Lebesgue integration. Notice that
monotone convergence requires no dominating function and no finite-measure assumption---only
nonnegativity and pointwise monotonicity.

*Proof strategy.* Monotonicity gives $lim_n integral f_n <= integral f$ immediately. For
the reverse inequality, test against any nonnegative simple $phi <= f$ and damping factor
$0 < c < 1$: the sets $E_n = {f_n >= c phi}$ increase to cover ${phi > 0}$ because
$f_n -> f >= phi > c phi$ strictly wherever $phi > 0$. Continuity from below of $mu$ on
the finitely many level pieces of $phi$ passes the limit through $c integral phi bold(1)_(E_n)$,
after which taking $c arrow.t 1$ and taking the supremum over $phi <= f$ completes the proof.

#theorem("Monotone convergence theorem")[
  Let $0 <= f_1 <= f_2 <= dots$ be measurable functions $Omega -> [0, infinity]$, with
  $f_n (x) -> f(x)$ pointwise on $Omega$ (or almost everywhere on $Omega$ when the
  measure space is complete). Then $f$ is measurable and
  $
    integral f dif mu = lim_(n -> infinity) integral f_n dif mu,
  $
  with $+infinity$ allowed.
] <ra-u06-thm-mct>

#proof[
  By replacing $f_n$ and $f$ by $0$ on a measurable null set if necessary (leaving all
  integrals unchanged), assume $f_n (x) -> f(x)$ everywhere. The modified limit is
  measurable by @ra-u05-prop-limits; in the almost-everywhere case, completeness also makes
  the original $f$ measurable because it differs from this limit only on a null set. Since
  $f_n <= f_(n+1) <= f$, monotonicity (@ra-u06-prop-basic) shows
  $(integral f_n)$ is nondecreasing and bounded above by $integral f$, so
  $L := lim_(n -> infinity) integral f_n dif mu <= integral f dif mu$.

  For the reverse inequality, let $phi = sum_(i=1)^m a_i bold(1)_(A_i)$ be any nonnegative
  simple measurable function with $0 <= phi <= f$, and fix $0 < c < 1$. Define the
  measurable sets $E_n = {x in Omega : f_n (x) >= c phi(x)}$. Since $(f_n)$ is nondecreasing,
  $E_1 subset.eq E_2 subset.eq dots$. Moreover, $union.big_(n=1)^infinity E_n = Omega$: if
  $phi(x) = 0$ then $x in E_1$ since $f_1(x) >= 0$; if $phi(x) > 0$ then $f(x) >= phi(x) >
  c phi(x)$, so $f_n (x) -> f(x)$ forces $f_n (x) >= c phi(x)$ for large $n$.

  For each $n$, $f_n >= c phi bold(1)_(E_n)$, so @ra-u06-lem-simple-integral and
  @ra-u06-prop-basic give
  $
    integral f_n dif mu >= c integral (phi bold(1)_(E_n)) dif mu = c sum_(i=1)^m a_i mu(A_i inter E_n).
  $
  For each $i$, $A_i inter E_n$ increases to $A_i$, so @ra-u05-thm-continuity-measure gives
  $mu(A_i inter E_n) -> mu(A_i)$, and letting $n -> infinity$ yields
  $L >= c sum_(i=1)^m a_i mu(A_i) = c integral phi dif mu$ (check: if $a_i = 0$ the term is
  $0$; if $a_i > 0$ and $mu(A_i) = infinity$ then $mu(A_i inter E_n) -> infinity$ so
  $L = infinity$). Letting $c arrow.t 1$ gives $L >= integral phi dif mu$, and taking the
  supremum over all simple $0 <= phi <= f$ gives $L >= integral f dif mu$.
]

Two immediate consequences of @ra-u06-thm-mct are term-by-term integration of nonnegative
series and Fatou's lemma for non-monotone sequences.

#corollary("Term-by-term integration of nonnegative series (Beppo Levi)")[
  If $u_n : Omega -> [0, infinity]$ are measurable for $n >= 1$, then
  $
    integral (sum_(n=1)^infinity u_n) dif mu = sum_(n=1)^infinity integral u_n dif mu.
  $
] <ra-u06-cor-beppo-levi>

#proof[
  Apply @ra-u06-thm-mct to the increasing partial sums $s_N = sum_(n=1)^N u_n$ together
  with finite additivity (@ra-u06-prop-basic) $integral s_N = sum_(n=1)^N integral u_n$.
]

#theorem("Fatou's lemma")[
  For any sequence of nonnegative measurable functions $f_n : Omega -> [0, infinity]$,
  $
    integral (liminf_(n -> infinity) f_n) dif mu <= liminf_(n -> infinity) integral f_n dif mu.
  $
] <ra-u06-thm-fatou>

#proof[
  For each $N >= 1$, define $g_N = inf_(n >= N) f_n$. Measurability of $g_N$ follows
  because ${g_N >= a} = inter.big_(n >= N) {f_n >= a} in Sigma$ for every $a in RR$.
  Clearly $0 <= g_1 <= g_2 <= dots$ increases pointwise to $liminf_(n -> infinity) f_n$,
  so @ra-u06-thm-mct gives $integral (liminf_n f_n) dif mu = lim_(N -> infinity) integral g_N dif mu$.
  Since $g_N <= f_n$ for every $n >= N$, we have $integral g_N <= inf_(n >= N) integral f_n$;
  letting $N -> infinity$ yields the inequality.
]

#example("Strict inequality in Fatou's lemma")[
  On $(RR, cal(B)(RR), lambda)$, let $f_n = bold(1)_([n, n+1))$ (mass escaping to infinity),
  or on $[0, 1]$ let $g_n = n bold(1)_((0, 1/n))$ (mass concentrating in a narrow spike).
  In both cases $f_n (x) -> 0$ and $g_n (x) -> 0$ pointwise everywhere, so the integral of
  the limit is $0$, while $integral f_n dif lambda = integral g_n dif lambda = 1$ for every
  $n$. Thus $0 < 1$ is strict in @ra-u06-thm-fatou in both examples.
] <ra-u06-ex-fatou-strict>

== Dominated convergence <ra-u06-sec-dct>

For signed functions that need not increase monotonically, Fatou's lemma can drop mass at
the limit unless an *integrable envelope* $g >= |f_n|$ locks out both escaping mass and
growing spikes.

*Proof strategy.* Use the triangle bound $|f_n| <= g$ to form two nonnegative sequences
$g + f_n >= 0$ and $g - f_n >= 0$. Applying Fatou's lemma to each and subtracting the
finite integral $integral g dif mu$ pins $integral f$ between $liminf_n integral f_n$ and
$limsup_n integral f_n$.

#theorem("Dominated convergence theorem")[
  Let $f_n : Omega -> RR$ (or $CC$) and $f : Omega -> RR$ (or $CC$) be measurable, with
  $f_n -> f$ almost everywhere, and suppose an integrable function $g >= 0$ satisfies
  $|f_n| <= g$ almost everywhere for every $n$. Then $f$ is integrable and
  $
    integral f_n dif mu -> integral f dif mu
    quad (text("in fact,") quad integral |f_n - f| dif mu -> 0).
  $
] <ra-u06-thm-dct>

#proof[
  Redefine $f_n, f, g$ to equal $0$ on a measurable null set covering convergence or
  domination failures (@ra-u05-cor-null-union). We can transfer integrability back to the
  original functions by null invariance for nonnegative integrals applied to their moduli,
  and their signed or complex integrals then agree by @ra-u06-prop-signed-integral.
  Thus assume $f_n -> f$ and $|f_n| <= g$ everywhere. Then $|f| <= g$, so $f$ is
  integrable, and $|f_n - f| <= 2 g$ is integrable. Apply Fatou's lemma (@ra-u06-thm-fatou)
  to the nonnegative sequence $2 g - |f_n - f| >= 0$:
  $
    integral 2 g dif mu
    &= integral liminf_(n -> infinity) (2 g - |f_n - f|) dif mu \
    &<= liminf_(n -> infinity) integral (2 g - |f_n - f|) dif mu \
    &= integral 2 g dif mu - limsup_(n -> infinity) integral |f_n - f| dif mu.
  $
  Because $integral 2 g dif mu < infinity$, subtracting it from both sides yields
  $limsup_(n -> infinity) integral |f_n - f| dif mu <= 0$, forcing
  $integral |f_n - f| dif mu -> 0$. By @ra-u06-prop-signed-integral,
  $abs(integral f_n - integral f) <= integral |f_n - f| -> 0$. (In the real case, applying
  Fatou to $g + f_n >= 0$ and $g - f_n >= 0$ gives the same conclusion directly.)
]

#corollary("Bounded convergence on a finite measure space")[
  Let $f_n$ and $f$ be measurable real- or complex-valued functions. If $mu(Omega) < infinity$,
  $f_n -> f$ almost everywhere, and $|f_n| <= M$ for a fixed constant $0 <= M < infinity$,
  then $integral f_n dif mu -> integral f dif mu$.
] <ra-u06-cor-bounded>

#proof[
  The constant function $g = M$ is integrable because $integral M dif mu = M mu(Omega) < infinity$;
  apply @ra-u06-thm-dct.
]

#example("Dominated convergence for a power sequence")[
  On $[0, 1]$ with Lebesgue measure, $x^n -> 0$ for every $x in [0, 1)$ (hence almost
  everywhere) and $|x^n| <= 1$, an integrable dominator on $[0, 1]$. Thus
  $
    integral_0^1 x^n dif x = 1/(n+1) -> 0,
  $
  which equals the integral of the limit. This contrasts with both the spike example
$n x^(n-1)$ in Chapter 4 (@ra-u04-ex-spike), where $sup_n n x^(n-1)$ has infinite integral
  over $[0, 1]$, and $f_n = bold(1)_([n, n+1))$ on $RR$ (@ra-u06-ex-fatou-strict), where
  $|f_n| <= 1$ but the constant $1$ is not integrable. Any common dominator is at least $1$
  almost everywhere on $[1, infinity)$ and thus cannot be integrable.
] <ra-u06-ex-dominated>

We can now justify using the same integral notation on $[a, b]$: every Riemann-integrable
function is Lebesgue integrable with the exact same value, while Lebesgue's theorem
integrates vastly more functions and handles pointwise limits cleanly.

#proposition("Riemann integrability implies Lebesgue integrability")[
  If $f : [a, b] -> RR$ is bounded and Riemann integrable (@ra-u04-def-riemann), then $f$ is
  Lebesgue measurable and integrable on $[a, b]$, and its Lebesgue integral agrees with its
  Riemann integral.
] <ra-u06-prop-riemann-lebesgue>

#proof[
  For each $k >= 1$, choose by @ra-u04-thm-darboux a partition $P_k$ of $[a, b]$ with
  $U(f, P_k) - L(f, P_k) < 1/k$; replacing $P_k$ by $P_1 union dots union P_k$, we may
  assume the partitions are nested refinements. For each subinterval $[x_(i-1), x_i]$ of
  $P_k$, let $m_i = inf_(x in [x_(i-1), x_i]) f(x)$ and
  $M_i = sup_(x in [x_(i-1), x_i]) f(x)$ be the closed-subinterval bounds from
  @ra-u04-def-darboux, and define Borel step functions $ell_k$ and $u_k$ on $[a, b]$ by
  setting $ell_k (x) = m_i$ and $u_k (x) = M_i$ on each open subinterval $(x_(i-1), x_i)$,
  and $ell_k (x_i) = u_k (x_i) = f(x_i)$ at the partition points $x_i$. Because $P_(k+1)$
  refines $P_k$ (and at any newly added partition point $x in (x_(i-1), x_i)$ one has
  $m_i <= f(x) <= M_i$), $ell_1 <= ell_2 <= dots <= f <= dots <= u_2 <= u_1$ everywhere
  on $[a, b]$; since the finite set of partition points has Lebesgue measure zero,
  $integral_([a, b]) ell_k dif lambda = L(f, P_k)$ and
  $integral_([a, b]) u_k dif lambda = U(f, P_k)$. Putting $ell = lim_k ell_k$ and
  $u = lim_k u_k$ (Borel measurable by @ra-u05-prop-limits), bounded convergence
  (@ra-u06-cor-bounded) gives $integral_([a, b]) (u - ell) dif lambda = lim_k (U(f, P_k) -
  L(f, P_k)) = 0$. Since $u - ell >= 0$, @ra-u06-ex-zero (proved via ${u - ell >= 1/m}$)
  forces $u = ell$ $lambda$-a.e., hence $f = ell$ $lambda$-a.e. Because Lebesgue measure
  $lambda$ is complete (@ra-extB-thm-caratheodory), $f$ is Lebesgue measurable and
  $
    integral_([a, b]) f dif lambda = integral_([a, b]) ell dif lambda = lim_(k -> infinity) L(f, P_k) = integral_a^b f(x) dif x.
  $
]

As promised in Chapter 6 (@ra-extB-def-pushforward), we also verify the change-of-variables
formula for push-forward measures via simple approximation and monotone convergence.

#proposition("Push-forward change-of-variables formula")[
  Let $T : (Omega, Sigma, mu) -> (Y, Tau)$ be measurable with push-forward measure $T_* mu$.
  For every nonnegative measurable function $g : Y -> [0, infinity]$,
  $
    integral_Y g dif (T_* mu) = integral_Omega (g compose T) dif mu.
  $
  A real-valued measurable $g : Y -> RR$ is $(T_* mu)$-integrable iff $g compose T$ is
  $mu$-integrable, in which case the same equality holds.
] <ra-u06-prop-pushforward>

#proof[
  For any $B in Tau$, $(bold(1)_B compose T) = bold(1)_(T^(-1)(B))$, so
  $integral_Y bold(1)_B dif (T_* mu) = (T_* mu)(B) = mu(T^(-1)(B)) = integral_Omega
  (bold(1)_B compose T) dif mu$. Linearity (@ra-u06-lem-simple-integral) extends the
  identity to all nonnegative simple measurable functions $phi$ on $(Y, Tau)$. For general
  $g >= 0$, pick nonnegative simple measurable $phi_n arrow.t g$ via @ra-u05-thm-simple-approx;
  then $phi_n compose T arrow.t g compose T$ and @ra-u06-thm-mct proves the identity for $g$.
  Applying this to $|g|$, $g^+$, and $g^-$ establishes the integrable real case.
]

== Product measures, Tonelli, and Fubini <ra-u06-sec-fubini>

#recall("Product Algebra, Sections, and Uniqueness")[
  For sigma-finite measure spaces $(X, Sigma, mu)$ and $(Y, Tau, nu)$, Core Chapter 6
  (@ra-extB-sec-product, @ra-extB-thm-product) establishes that every set
  $E in Sigma times.o Tau$ has measurable sections $E_x in Tau$ and $E^y in Sigma$,
  verifies that finite disjoint unions of measurable rectangles form an algebra $cal(A)$
  with a well-defined finitely additive set function
  $m_0(union.big_(i=1)^k (A_i times B_i)) = sum_(i=1)^k mu(A_i) nu(B_i)$, and proves
  uniqueness of any measure on $Sigma times.o Tau$ extending $m_0$.
]

To complete the existence proof deferred from Chapter 6 without circularity, we use
single-space monotone convergence (@ra-u06-cor-beppo-levi, proved from @ra-u06-thm-mct
alone) to verify that $m_0$ is countably additive on $cal(A)$.

#proposition("Countable additivity of the rectangle premeasure")[
  Let $(X, Sigma, mu)$ and $(Y, Tau, nu)$ be measure spaces, and let $cal(A)$ and $m_0$ be
  the algebra of finite disjoint unions of measurable rectangles and the finitely additive
  set function defined in @ra-extB-thm-product. Then $m_0$ is countably additive on
  $cal(A)$ (hence a premeasure). When $mu$ and $nu$ are sigma-finite, @ra-extB-thm-premeasure-extension
  and @ra-extB-thm-product therefore produce a unique product measure $mu times nu$ on
  $Sigma times.o Tau$ satisfying $(mu times nu)(A times B) = mu(A) nu(B)$.
] <ra-u06-prop-product-premeasure>

#proof[
  Let $E in cal(A)$ be a countable disjoint union $E = union.big_(n=1)^infinity E_n$ with
  each $E_n in cal(A)$. Write $E = union.big_(j=1)^m (C_j times D_j)$ and each
  $E_n = union.big_(k=1)^(r_n) (A_(n, k) times B_(n, k))$ as finite disjoint unions of
  measurable rectangles. For each fixed $j$, the rectangle $C_j times D_j$ is the disjoint
  union over $n >= 1$ and $1 <= k <= r_n$ of the measurable rectangles
  $(C_j inter A_(n, k)) times (D_j inter B_(n, k))$, while finite additivity of $m_0$ gives
  $m_0(E) = sum_(j=1)^m m_0(C_j times D_j)$ and
  $m_0(A_(n, k) times B_(n, k)) = sum_(j=1)^m m_0((C_j inter A_(n, k)) times (D_j inter B_(n, k)))$.
  Summing over $j$, $n$, and $k$ reduces the claim to a single measurable rectangle
  $A times B = union.big_(n=1)^infinity (A_n times B_n)$ decomposed disjointly into
  measurable rectangles.

  For every $(x, y) in X times Y$, disjointness gives
  $
    bold(1)_A (x) bold(1)_B (y) = sum_(n=1)^infinity bold(1)_(A_n)(x) bold(1)_(B_n)(y).
  $
  Fix $x in X$. Applying Beppo Levi (@ra-u06-cor-beppo-levi) on the single measure space
  $(Y, Tau, nu)$ to the measurable functions $y |-> bold(1)_(A_n)(x) bold(1)_(B_n)(y)$ yields
  $
    nu(B) bold(1)_A (x) = sum_(n=1)^infinity nu(B_n) bold(1)_(A_n)(x) quad (x in X),
  $
  under the convention $0 dot infinity = 0$. Each term $u_n (x) := nu(B_n) bold(1)_(A_n)(x)$
  is $Sigma$-measurable into $[0, infinity]$ with $integral_X u_n dif mu = mu(A_n) nu(B_n)$
  (directly when $nu(B_n) < infinity$, and by testing $M bold(1)_(A_n)$ for $M > 0$ when
  $nu(B_n) = infinity$). Applying @ra-u06-cor-beppo-levi once more on $(X, Sigma, mu)$ gives
  $
    mu(A) nu(B) &= integral_X nu(B) bold(1)_A (x) dif mu(x) \
    &= sum_(n=1)^infinity integral_X nu(B_n) bold(1)_(A_n)(x) dif mu(x) = sum_(n=1)^infinity mu(A_n) nu(B_n),
  $
  so $m_0(A times B) = sum_(n=1)^infinity m_0(A_n times B_n)$. For sigma-finite $mu$ and
  $nu$, @ra-extB-thm-premeasure-extension extends $m_0$ to a measure $mu times nu$ on
  $Sigma times.o Tau$, and @ra-extB-thm-product gives uniqueness.
]

With existence and uniqueness of $mu times nu$ established, we now prove that computing a double integral over $X times Y$ agrees with iterated
integration---provided either the integrand is nonnegative (Tonelli) or its absolute value
has finite product integral (Fubini).

*Proof strategy.* For Tonelli, first verify the iterated-integral identity for indicator
functions $bold(1)_E$ ($E in Sigma times.o Tau$) on finite-measure boxes $X_k times Y_j$ by
showing the collection of good sets $E$ is a lambda-system containing all measurable
rectangles, then invoking Dynkin's pi-lambda lemma (@ra-extB-lem-pilambda). Summing over
$(k, j)$ via @ra-u06-cor-beppo-levi extends indicator Tonelli to sigma-finite spaces,
linearity handles simple functions, and @ra-u05-thm-simple-approx plus @ra-u06-thm-mct
yield general $f >= 0$. Fubini then follows by applying Tonelli to $|f|$, $f^+$, and $f^-$.

#theorem("Tonelli's theorem")[
  Let $(X, Sigma, mu)$ and $(Y, Tau, nu)$ be sigma-finite measure spaces. If
  $f : X times Y -> [0, infinity]$ is $(Sigma times.o Tau)$-measurable, then for every
  $x in X$ the section $y |-> f(x, y)$ is $Tau$-measurable, for every $y in Y$ the section
  $x |-> f(x, y)$ is $Sigma$-measurable, the functions
  $x |-> integral_Y f(x, y) dif nu(y)$ and $y |-> integral_X f(x, y) dif mu(x)$ are
  measurable, and
  $
    integral_(X times Y) f dif (mu times nu)
    = integral_X (integral_Y f(x, y) dif nu(y)) dif mu(x)
    = integral_Y (integral_X f(x, y) dif mu(x)) dif nu(y),
  $
  with values in $[0, infinity]$.
] <ra-u06-thm-tonelli>

#proof[
  Every strict superlevel set ${y in Y : f(x, y) > a} = ({(u, v) : f(u, v) > a})_x$ is a section
and therefore lies in $Tau$ (@ra-extB-sec-product); hence all sections of
  $f$ are measurable.

  *Step 1 (Indicators).* Suppose first that $mu(X) < infinity$ and $nu(Y) < infinity$. Let
  $cal(L)$ be the family of sets $E in Sigma times.o Tau$ such that $x |-> nu(E_x)$ is
  $Sigma$-measurable, $y |-> mu(E^y)$ is $Tau$-measurable, and
  $
    (mu times nu)(E) = integral_X nu(E_x) dif mu(x) = integral_Y mu(E^y) dif nu(y).
  $
  Every measurable rectangle $A times B$ belongs to $cal(L)$ because
  $nu((A times B)_x) = nu(B) bold(1)_A (x)$ integrates to $mu(A) nu(B) = (mu times nu)(A times B)$,
  and similarly for $y |-> mu((A times B)^y)$. In particular $X times Y in cal(L)$. If
  $E in cal(L)$, finiteness gives $nu((E^c)_x) = nu(Y) - nu(E_x)$, which is measurable and
  integrates to $mu(X) nu(Y) - (mu times nu)(E) = (mu times nu)(E^c)$, so $E^c in cal(L)$.
  If $(E_n)$ are pairwise disjoint in $cal(L)$ with union $E$, then $nu(E_x) = sum_n nu((E_n)_x)$
  is measurable by @ra-u05-prop-limits and integrates to $(mu times nu)(E)$ by
  @ra-u06-cor-beppo-levi; thus $cal(L)$ is a lambda-system containing the pi-system of
  measurable rectangles. By @ra-extB-lem-pilambda, $cal(L) = Sigma times.o Tau$.

  For sigma-finite $X = union.big_(k=1)^infinity X_k$ and $Y = union.big_(j=1)^infinity Y_j$
  with pairwise disjoint finite-measure pieces, applying the finite-measure step to
$E inter (X_k times Y_j)$ and summing over $(k, j)$ via @ra-u06-cor-beppo-levi gives
  $E in cal(L)$ for all $E in Sigma times.o Tau$.

  *Step 2 (Simple and general nonnegative functions).* By linearity
  (@ra-u06-lem-simple-integral), Step 1 extends immediately to all nonnegative simple
  $(Sigma times.o Tau)$-measurable functions. For general $f >= 0$, choose nonnegative simple
  measurable $phi_n arrow.t f$ via @ra-u05-thm-simple-approx. For each fixed $x in X$,
  $phi_n (x, dot) arrow.t f(x, dot)$, so @ra-u06-thm-mct gives $Phi_n (x) := integral_Y
  phi_n (x, y) dif nu(y) arrow.t integral_Y f(x, y) dif nu(y) =: Phi(x)$. Hence $Phi$ is
  $Sigma$-measurable (@ra-u05-prop-limits), and applying @ra-u06-thm-mct both to $Phi_n arrow.t Phi$
  on $X$ and to $phi_n arrow.t f$ on $X times Y$ gives
  $
    integral_X (integral_Y f(x, y) dif nu(y)) dif mu(x)
    #pdf-math-align = lim_(n -> infinity) integral_X Phi_n (x) dif mu(x) #pdf-math-break
    #pdf-math-align = lim_(n -> infinity) integral_(X times Y) phi_n dif (mu times nu)
    = integral_(X times Y) f dif (mu times nu).
  $
  Exchanging the roles of $X$ and $Y$ gives the second equality.
]

#theorem("Fubini's theorem")[
  Let $(X, Sigma, mu)$ and $(Y, Tau, nu)$ be sigma-finite measure spaces. If
  $f : X times Y -> RR$ (or $CC$) is $(Sigma times.o Tau)$-measurable and
  $
    integral_(X times Y) |f| dif (mu times nu) < infinity,
  $
  then for $mu$-almost every $x in X$ the section $y |-> f(x, y)$ is $nu$-integrable,
  the almost-everywhere defined function $x |-> integral_Y f(x, y) dif nu(y)$ is
  $mu$-integrable, and
  $
    integral_(X times Y) f dif (mu times nu)
    = integral_X (integral_Y f(x, y) dif nu(y)) dif mu(x),
  $
  with the reversed order holding symmetrically and giving the same value.
] <ra-u06-thm-fubini>

#proof[
  In the real case (the complex case applies this to $Re f$ and $Im f$), apply
  @ra-u06-thm-tonelli to $|f| >= 0$:
  $
    integral_X (integral_Y |f(x, y)| dif nu(y)) dif mu(x) = integral_(X times Y) |f| dif (mu times nu) < infinity.
  $
  Hence the measurable function $G(x) := integral_Y |f(x, y)| dif nu(y)$ is finite on $X$ outside
  a $mu$-null set $N in Sigma$ (if $mu({G = infinity}) > 0$ then $integral G = infinity$).
  For every $x in X without N$, $y |-> f(x, y)$ is $nu$-integrable, and both
  $F_+(x) = integral_Y f^+(x, y) dif nu(y)$ and $F_-(x) = integral_Y f^-(x, y) dif nu(y)$
  are finite with
  $
    integral_X F_+ dif mu &<= integral_(X times Y) f^+ dif (mu times nu) < infinity, \
    integral_X F_- dif mu &<= integral_(X times Y) f^- dif (mu times nu) < infinity.
  $
  Set $F_+$ and $F_-$ to $0$ on $N$, leaving their integrals unchanged. Then
  $F = F_+ - F_-$ is $mu$-integrable and equals $integral_Y f(x, y) dif nu(y)$ off $N$.
  Tonelli applied to $f^+$ and $f^-$ gives
  $
    integral_X F dif mu #pdf-math-align = integral_X F_+ dif mu - integral_X F_- dif mu #pdf-math-break
    #pdf-math-align = integral_(X times Y) f^+ dif (mu times nu) - integral_(X times Y) f^- dif (mu times nu) #pdf-math-break
    #pdf-math-align = integral_(X times Y) f dif (mu times nu).
  $
  The reversed order holds by symmetry.
]

#example("Area by iterated integration")[
  Write $lambda_1$ for Lebesgue measure and $lambda_2 = lambda_1 times lambda_1$ on the
  product sigma-algebra. For a region $A subset.eq RR^2$ measurable there, Tonelli says
  $
    lambda_2(A) = integral_RR lambda_1({y : (x, y) in A}) dif x.
  $
  Thus planar area is the integral of vertical section lengths, even when the value is
  infinite. For integrable signed functions, Fubini permits exchanging the order of
  integration; absolute integrability $integral |f| < infinity$ is essential so that
  Tonelli applies to $f^+$ and $f^-$ with finite integrals before subtracting.
] <ra-u06-ex-area>

#example("Failure of Fubini without absolute integrability")[
  On $NN times NN$ with counting measure, define $a_(m, n) = 1$ if $m = n$, $a_(m, n) = -1$
  if $m = n + 1$, and $a_(m, n) = 0$ otherwise. Summing over $n$ first gives $sum_(n=0)^infinity
  a_(0, n) = 1$ and $sum_(n=0)^infinity a_(m, n) = 1 - 1 = 0$ for $m >= 1$, so
  $sum_m sum_n a_(m, n) = 1$. Summing over $m$ first gives $sum_(m=0)^infinity a_(m, n) = 1 - 1 = 0$
  for every $n >= 0$, so $sum_n sum_m a_(m, n) = 0$. The two iterated sums disagree because
  $sum_(m, n) |a_(m, n)| = infinity$.
] <ra-u06-ex-fubini-fail>

By building the integral from simple functions on measurable level sets, Lebesgue integration
simultaneously resolves the Dirichlet discontinuity barrier (@ra-u06-ex-dirichlet-and-dirac),
agrees with Riemann integration whenever the latter exists (@ra-u06-prop-riemann-lebesgue),
exchanges limits and integrals under monotone or dominated hypotheses, and validates
iterated integration on sigma-finite products. Chapter 8 next turns spaces of functions
such as $C[0, 1]$ and $L^2$ into abstract normed and Hilbert spaces.

#key-idea[
  Monotone convergence is the exact continuity property of the integral's
  simple-function definition. Fatou is the inequality version, and dominated
  convergence is the principal test for exchanging a pointwise limit with an
  integral. Tonelli needs nonnegativity; Fubini replaces it with absolute
  integrability.
]

== Exercises <ra-u06-sec-exercises>

#exercise("A null integral criterion")[
  Prove that for measurable $f>=0$:
  $
    integral f = 0
  $
  iff $f=0$ almost everywhere.
] <ra-u06-ex-zero>

#exercise("A use of Fatou's lemma")[
  Let $f_n, f : Omega -> [0, infinity]$ be measurable with $f_n -> f$ almost everywhere. If
  $
    sup_n integral f_n < infinity
  $
  prove that
  $
    integral f < infinity
  $
] <ra-u06-ex-fatou>

#exercise("Fubini on a triangle")[
  Compute
  $
    integral_0^1 integral_0^x (x+y) dif y dif x
  $
  and the same integral with
  the order reversed, describing the integration region.
] <ra-u06-ex-fubini>

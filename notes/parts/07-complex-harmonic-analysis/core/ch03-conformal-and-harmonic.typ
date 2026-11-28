#import "/notes/common/references.typ": part-ref
#import "/notes/common/tables.typ": guide-table
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "@preview/cetz:0.5.3" as cetz

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.05fr, 2.05fr, 1.2fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

#let cha-cayley-image(x, y) = {
  let denominator = x * x + (y + 1) * (y + 1)
  ((x * x + y * y - 1) / denominator, -2 * x / denominator)
}

= Conformal Maps, Harmonic Functions, and Normal Families <cha-c03>

In @cha-c01, we saw that the differential of a holomorphic function $f$ at a point $z_0$
with $f'(z_0) != 0$ acts as rotation paired with uniform scaling---preserving oriented
angles and having positive Jacobian determinant $|f'(z_0)|^2$. Meanwhile, separating
$f = u + i v$ ties the real and imaginary parts together through the Cauchy--Riemann
system $u_x = v_y$, $u_y = -v_x$, whose second derivatives immediately satisfy Laplace's
equilibrium equation $u_(x x) + u_(y y) = 0$.

Three natural questions bridge this local calculus to geometry, boundary-value problems,
and function-space compactness. First, when does $f'(z_0) != 0$ guarantee a genuine
holomorphic inverse, and what geometric maps flatten half-planes onto disks? Second, can
every real solution to $Delta u = 0$ be realized as the real part of a holomorphic map
and reconstructed in a disk directly from its boundary circle values? Third, why do
bounded sequences of holomorphic functions enjoy compactness properties that real
continuous functions lack?

#prerequisites[
  - *Formal Part VII Core:* Holomorphicity and Cauchy--Riemann (@cha-c01); Cauchy's integral
    formula, power-series expansion, Cauchy estimates, the Identity Theorem, and Rouch#("\u{00E9}")'s
    theorem (@cha-c02).
  - *Formal Part VI Core:* Symmetry of mixed partial derivatives for $C^2$ functions and
    multivariable calculus (#part-ref(<ra-u03-sec-multivariable>, [Part VI, Chapter 3])),
    compactness, uniform convergence, and continuous limits from
    #part-ref(<ra-u02-def-compact>, [Part VI, Chapter 2]) and
    #part-ref(<ra-u02-thm-uniform-limit>, [the uniform-limit theorem]).
  - *Formal Part V Core:* Connectedness from #part-ref(<co3-def-connected>, [Part V,
    Chapter 1]) and simple connectivity (nullhomotopy of loops) from
    #part-ref(<co4-unit-topology>, [Part V, Chapter 3]).
  - *Informal intuition (for motivation only):* Steady-state heat distributions and
    electrostatic potentials motivate harmonic functions and the Poisson boundary kernel
    without entering Core proofs.
]

#reading-guide((
  ([Complex inverse function theorem and conformal maps], [Taylor, *Introduction to Complex Analysis*, Ch. 2], [@cha-c03-sec-conformal]),
  ([Harmonic conjugates, Poisson formula, and maximum principle], [Taylor, Ch. 2], [@cha-c03-sec-harmonic]),
  ([Equicontinuity, Montel's theorem, and Hurwitz's theorem], [Taylor, Ch. 5], [@cha-c03-sec-normal]),
))

== Local Geometry, Conformal Maps, and M#("\u{00F6}")bius Transformations <cha-c03-sec-conformal>

Suppose $gamma_1, gamma_2 : (-epsilon, epsilon) -> U$ are two smooth curves passing through
$z_0 = gamma_1 (0) = gamma_2 (0)$ with nonzero tangent vectors $gamma'_1 (0), gamma'_2 (0) != 0$.
Under a holomorphic map $f : U -> CC$, the chain rule gives
$(f compose gamma_j)'(0) = f'(z_0) gamma'_j (0)$. Whenever $f'(z_0) != 0$, both image
tangent vectors are rotated by the *same* angle $arg f'(z_0)$ and scaled by $|f'(z_0)|$,
  preserving the oriented angle between the curves. If $f'(z_0) = 0$, both image
  tangent vectors in this calculation vanish. For an integer $k >= 2$, the map
  $z |-> z^k$ sends a ray of angle $theta$ to one of angle $k theta$ modulo $2 pi$.
  For any $r > 0$, each target $w$ with $0 < |w| < r^k$ has exactly $k$ preimages
  in $B(0, r)$.

Using Rouch#("\u{00E9}")'s theorem (@cha-c02-thm-rouche), we can prove directly inside complex
analysis that $f'(z_0) != 0$ gives a local biholomorphic inverse.

#theorem("Complex inverse function theorem")[
  Let $f$ be holomorphic on an open neighborhood of $z_0$ with $f'(z_0) != 0$. Then there
  exist open neighborhoods $U_0$ of $z_0$ and $V_0$ of $f(z_0)$ such that $f : U_0 -> V_0$
  is bijective, its inverse $f^(-1) : V_0 -> U_0$ is holomorphic, and for every $w in V_0$,
  $ (f^(-1))'(w) = 1 / f'(f^(-1)(w)). $
] <cha-c03-thm-complex-inverse-function>

*Proof strategy.* Because $f'(z_0) != 0$, $z_0$ is a simple zero of $f(z) - f(z_0)$, so
the Identity Theorem isolates $z_0$ inside a small closed disk where $|f(z) - f(z_0)|$ has
a positive minimum $m$ on the boundary. Applying Rouch#("\u{00E9}")'s theorem on that boundary shows
that every $w in B(f(z_0), m)$ is attained *uniquely* inside the disk. Shrinking the
construction around any $z_1$ proves continuity of $f^(-1)$, and inverting the difference
quotient of $f$ yields complex differentiability of $f^(-1)$.

#proof[
  Since $f'(z_0) != 0$, $f$ is nonconstant on the connected component of its domain
  containing $z_0$, and $z_0$ is a simple zero of $z |-> f(z) - f(z_0)$. By
  @cha-c02-cor-identity and continuity of $f'$, choose $r > 0$ so that
  $overline(B(z_0, r))$ lies in the domain of $f$, $f'(z) != 0$ on $overline(B(z_0, r))$,
  and $f(z) != f(z_0)$ for all $0 < |z - z_0| <= r$. Because the circle $|z - z_0| = r$
  is compact and $|f(z) - f(z_0)|$ is continuous and positive there, its minimum
  $m := min_(|z - z_0| = r) |f(z) - f(z_0)|$ is strictly positive.

  Set $V_0 = B(f(z_0), m)$. For every $w in V_0$ and every $z$ on $|z - z_0| = r$,
  $ |f(z_0) - w| < m <= |f(z) - f(z_0)|. $
  By @cha-c02-thm-rouche applied to $(f(z) - f(z_0))$ and $(f(z_0) - w)$, the function
  $f(z) - w$ has the same number of zeros in $B(z_0, r)$ as $f(z) - f(z_0)$, namely
  exactly *one*. Put $U_0 = B(z_0, r) inter f^(-1)(V_0)$. By continuity of $f$, $U_0$ is
  an open neighborhood of $z_0$, and $f : U_0 -> V_0$ is a bijection with inverse
  $g = f^(-1) : V_0 -> U_0$.

  To see that $g$ is continuous at any $w_1 in V_0$, let $z_1 = g(w_1) in U_0$ and let
  $epsilon > 0$ be small enough that $overline(B(z_1, epsilon)) subset U_0$. Since
  $f(z) != w_1$ on $|z - z_1| = epsilon$, $m_epsilon := min_(|z - z_1| = epsilon) |f(z) - w_1| > 0$.
  For every $w in B(w_1, m_epsilon) inter V_0$, Rouch#("\u{00E9}")'s theorem on $B(z_1, epsilon)$
  guarantees a zero of $f(z) - w$ inside $B(z_1, epsilon)$; by uniqueness in $U_0$, that
  zero must be $g(w)$, so $|g(w) - g(w_1)| < epsilon$.

  Finally, fix $w_1 in V_0$ and put $z_1 = g(w_1)$. For $w in V_0 without {w_1}$, set
  $z = g(w) != z_1$. Continuity of $g$ ensures $z -> z_1$ as $w -> w_1$, and $f'(z_1) != 0$
  yields
  $ (g(w) - g(w_1)) / (w - w_1) = (z - z_1) / (f(z) - f(z_1)) -> 1 / f'(z_1) quad (w -> w_1). $
  Thus $f^(-1)$ is holomorphic on $V_0$ with $(f^(-1))'(w) = 1 / f'(f^(-1)(w))$.
]

#definition("Conformal map and biholomorphism")[
  Let $U, V subset CC$ be domains and let $f : U -> V$ be holomorphic on $U$.
  - $f$ is *conformal* if its complex derivative never vanishes on $U$:
    $ forall z in U, quad f'(z) != 0. $
  - $f$ is a *biholomorphism* if it is a conformal bijection from $U$ onto $V$
    (equivalently, a bijection whose inverse $f^(-1) : V -> U$ is also holomorphic):
    $ (forall z in U, f'(z) != 0) quad "and" quad (forall w in V, exists! z in U, f(z) = w). $
    By @cha-c03-thm-complex-inverse-function, its inverse $f^(-1) : V -> U$ is
    automatically holomorphic (and hence also conformal).
] <cha-c03-def-conformal>

One fundamental class of global conformal maps consists of fractional linear
transformations.

#definition("M\u{00F6}bius transformation")[
  A *M#("\u{00F6}")bius transformation* is a rational map
  $ T(z) = (a z + b) / (c z + d), quad a, b, c, d in CC, quad a d - b c != 0, $
  defined on $CC without {-d / c}$ (or on all of $CC$ when $c = 0$).
] <cha-c03-def-mobius>

By the quotient rule, $T'(z) = (a d - b c) / (c z + d)^2 != 0$ everywhere $T$ is
defined, and solving $w = (a z + b) / (c z + d)$ gives the inverse M#("\u{00F6}")bius transformation
$T^(-1)(w) = (d w - b) / (-c w + a)$. Hence every M#("\u{00F6}")bius map is a biholomorphism between
its open domain and image. A famous instance identifies the upper half-plane with the
open unit disk $DD = {w in CC : |w| < 1}$.

#example("The upper half-plane and the unit disk (Cayley transform)")[
  The M#("\u{00F6}")bius map
  $ phi(z) = (z - i) / (z + i) $
  maps the upper half-plane $HH = {z in CC : Im z > 0}$ biholomorphically onto the unit
  disk $DD = {w in CC : |w| < 1}$. Indeed, for $z = x + i y$ with $y > 0$,
  $ |z - i|^2 = x^2 + (y - 1)^2 < x^2 + (y + 1)^2 = |z + i|^2, $
  so $|phi(z)| < 1$. Solving $w = (z - i) / (z + i)$ yields $phi^(-1)(w) = i (1 + w) / (1 - w)$,
  which has imaginary part
  $ Im(i (1 + w) / (1 - w)) = Re((1 + w)(1 - overline(w))) / abs(1 - w)^2 = (1 - |w|^2) / abs(1 - w)^2 > 0 $
  whenever $|w| < 1$. Thus $phi : HH -> DD$ is a biholomorphism. Moreover, $phi$ maps the
  real boundary $RR$ onto the unit circle without $1$, sending $0 |-> -1$, $1 |-> -i$,
  $-1 |-> i$, and $i |-> 0$. The images of the vertical and horizontal grid lines lie on
  circles or straight lines and meet orthogonally at the images of the grid intersections.
] <cha-c03-ex-cayley>

#figure(
  cetz.canvas(length: 2.3cm, padding: 0.18, {
    import cetz.draw: *

    let vertical-color = rgb("#3676a3")
    let horizontal-color = rgb("#c17b32")
    let boundary-color = rgb("#526a78")
    let disk-fill = rgb("#fbfcfd")
    circle((0, 0), radius: 1, fill: disk-fill, stroke: 1pt + boundary-color)
    line((-1, 0), (1, 0), stroke: 0.45pt + luma(205))
    line((0, -1), (0, 1), stroke: 0.45pt + luma(205))

    // Vertical lines x = -1, 0, 1 end at the boundary point w = 1.
    for x in (-1.0, 0.0, 1.0) {
      let points = range(61).map(i => cha-cayley-image(x, 12 * i / 60)) + ((1.0, 0.0),)
      line(..points, stroke: 1pt + vertical-color)
    }

    // Horizontal lines have both ends at w = 1 and are tangent there.
    for y in (0.5, 1.0, 2.0) {
      let points = ((1.0, 0.0),) + range(81).map(i => cha-cayley-image(-12 + 24 * i / 80, y)) + ((1.0, 0.0),)
      line(..points, stroke: 1pt + horizontal-color)
    }

    for point in ((-1.0, 0.0), (1.0, 0.0), (0.0, -1.0), (0.0, 1.0), (0.0, 0.0)) {
      circle(point, radius: 0.025, fill: boundary-color, stroke: none)
    }
    content((-1.04, 0.05), text(size: 7pt)[$0 |-> -1$], anchor: "east")
    content((1.04, 0.08), text(size: 7pt)[$infinity |-> 1$], anchor: "west")
    content((0.04, 1.04), text(size: 7pt)[$-1 |-> i$], anchor: "south")
    content((0.04, -1.04), text(size: 7pt)[$1 |-> -i$], anchor: "north")
    content((0.05, -0.12), text(size: 7pt)[$i |-> 0$], anchor: "west")
  }),
  caption: [The blue images of vertical lines meet the unit circle orthogonally; the orange images of horizontal lines are tangent at $w=1$. The grid lines through $z=i$ meet at right angles, as do their images at $w=0$. Boundary correspondence: $0|->-1$, $1|->-i$, $-1|->i$, and $infinity |->1$.],
  kind: "diagram",
  supplement: [Diagram],
  placement: none,
) <cha-c03-fig-cayley>

Local invertibility does not imply global invertibility: $e^z$ has nonzero derivative
$e^z != 0$ everywhere on $CC$, so it is locally biholomorphic near every point, yet it
is $2 pi i$-periodic and therefore non-injective globally. Even on $CC without {0}$, no
single-valued holomorphic inverse of $e^z$ can exist.

#example("A branch cut is topological, not algebraic")[
  On the slit plane $CC without (-infinity, 0]$, the principal logarithm
  $op("Log")(z) = ln |z| + i arg(z)$ ($-pi < arg z < pi$) is holomorphic with derivative
  $1 / z$ (@cha-c01-ex-exp-trig). Yet no single-valued holomorphic logarithm $L$ can exist
  on the entire punctured plane $CC without {0}$: if $e^(L(z)) = z$, differentiating gives
  $L'(z) = 1 / z$, making $L$ a global holomorphic primitive of $1 / z$ on
  $CC without {0}$. By @cha-c02-lem-ml-ftc, its integral around $|z| = 1$ would have to
  vanish, contradicting $integral_(|z| = 1) z^(-1) dif z = 2 pi i$ (@cha-c02-ex-first-integrals).
] <cha-c03-ex-branch-cut>

== Harmonic Functions, Conjugates, and the Poisson Formula <cha-c03-sec-harmonic>

When $f = u + i v$ is holomorphic on a domain $U$, @cha-c02-thm-power-series ensures $u$
and $v$ are $C^infinity$. Differentiating the Cauchy--Riemann equations decouples $u$ from
$v$ and forces both to solve Laplace's equation.

#definition("Harmonic function")[
  Let $U subset CC$ be an open set. A twice continuously differentiable ($C^2$) real-valued
  function $u : U -> RR$ is *harmonic* on $U$ if it satisfies Laplace's equation
  $ Delta u := u_(x x) + u_(y y) = 0 $
  everywhere on $U$. If $u$ and $v$ are real-valued functions on $U$ such that $f = u + i v$
  is holomorphic on $U$, then $v$ is called a *harmonic conjugate* of $u$ on $U$.
] <cha-c03-def-harmonic>

#example("Harmonic versus non-harmonic polynomials")[
  The quadratic polynomials $u_1 (x, y) = x^2 - y^2$ and $u_2 (x, y) = 2 x y$ satisfy
  $Delta u_1 = 2 - 2 = 0$ and $Delta u_2 = 0 + 0 = 0$; they are the real and imaginary
  parts of $z^2$. By contrast, $w(x, y) = x^2 + y^2 = |z|^2$ satisfies
  $Delta w = 2 + 2 = 4 != 0$, so $|z|^2$ is not harmonic on any open set.
] <cha-c03-ex-harmonic-poly>

#recall("Symmetry of mixed partial derivatives")[
  By #part-ref(<ra-u03-sec-multivariable>, [Part VI, Chapter 3]), if $u : U -> RR$ is
  twice continuously differentiable ($C^2$) on an open set $U subset RR^2$, then its mixed
  second partial derivatives agree everywhere on $U$: $u_(x y) = u_(y x)$.
]

Not every harmonic function on an arbitrary domain has a global harmonic conjugate (as
$ln |z|$ on $CC without {0}$ shows in @cha-ex-log), because the obstruction is topological.
Locally on disks---and globally on any *simply connected* domain, where every closed loop
contracts continuously to a point (#part-ref(<co4-unit-topology>, [Part V, Chapter 3]))---a
harmonic conjugate always exists.

#theorem("Holomorphic functions and harmonic conjugates")[
  If $f = u + i v : U -> CC$ is holomorphic on an open set $U$, then $u$ and $v$ are
  harmonic on $U$. Conversely, if $u : U -> RR$ is harmonic, then $u$ admits a harmonic
  conjugate on every open disk inside $U$, and admits a global harmonic conjugate on $U$
  whenever $U$ is simply connected.
] <cha-c03-thm-harmonic-conjugate>

*Proof strategy.* Differentiating $u_x = v_y$ and $u_y = -v_x$ using $u_(x y) = u_(y x)$
and $v_(x y) = v_(y x)$ gives $Delta u = Delta v = 0$. For the converse on a disk
$B((x_0, y_0), r)$, construct $v$ explicitly by integrating $-u_y dif x + u_x dif y$ along
axis-aligned segments and differentiating under the integral sign using $Delta u = 0$. On
a simply connected domain, local vanishing of closed loop integrals implies path
independence along homotopies.

#proof[
  Suppose $f = u + i v$ is holomorphic on $U$. By @cha-c02-thm-power-series, $f$ is
  $C^infinity$, so $u$ and $v$ are $C^infinity$. Differentiating the Cauchy--Riemann
  equations gives
  $ u_(x x) + u_(y y) = (v_y)_x + (-v_x)_y = v_(y x) - v_(x y) = 0, $
  and similarly $v_(x x) + v_(y y) = (-u_y)_x + (u_x)_y = u_(x y) - u_(y x) = 0$.

  Conversely, let $u$ be harmonic on an open disk $B(z_0, r)$ with $z_0 = x_0 + i y_0$.
  For any $(x, y) in B(z_0, r)$, the point $(x_0, y)$ also lies in $B(z_0, r)$, so we may
  define
  $ v(x, y) = integral_(y_0)^y u_x (x_0, s) dif s - integral_(x_0)^x u_y (t, y) dif t. $
  By the Fundamental Theorem of Calculus, $v_x (x, y) = -u_y (x, y)$. Because $u$ is $C^2$,
  $u_(y y)$ is continuous on compact rectangles in $B(z_0, r)$, permitting differentiation
  under the second integral sign:
  $
    v_y (x, y)
    &= u_x (x_0, y) - integral_(x_0)^x u_(y y) (t, y) dif t \
    &= u_x (x_0, y) + integral_(x_0)^x u_(x x) (t, y) dif t \
    &= u_x (x_0, y) + (u_x (x, y) - u_x (x_0, y)) = u_x (x, y).
  $
  Since $v_x = -u_y$ and $v_y = u_x$ are continuous, @cha-c01-prop-c1-cr proves that
  $u + i v$ is holomorphic on $B(z_0, r)$.

  Finally, if $U$ is simply connected, observe that $g := u_x - i u_y$ satisfies
  $g_x = u_(x x) - i u_(y x)$ and $g_y = u_(x y) - i u_(y y) = i g_x$ (using
  $u_(x x) = -u_(y y)$ and $u_(x y) = u_(y x)$), so $g$ is holomorphic on $U$ by
  @cha-c01-prop-c1-cr. For any piecewise $C^1$ closed contour $gamma$ in $U$, choose a
  continuous nullhomotopy $H : [0, 1]^2 -> U$ with $H(s, 0) = gamma(s)$ (after
  reparametrizing $gamma$ to $[0, 1]$), $H(s, 1)$ constant, and $H(0, t) = H(1, t)$.
  Compactness of the image and uniform continuity let us choose a fine grid so that the
  image of each cell lies in an open disk inside $U$. Represent each grid edge by the
  straight chord joining its endpoint images, except along the bottom, where we retain
  the actual subarcs of $gamma$. Every resulting cell contour lies in its disk: the
  endpoints of each chord lie there, and the disk is convex. Since $g$ has a primitive
  $u + i v$ on each such disk, each cell integral is zero. Summing cancels the interior
  chords and the identical opposite side paths, while the top is constant. Thus
  $integral_gamma g(z) dif z = 0$. Fixing $z_0 in U$, define
  $ F(z) = u(z_0) + integral_(z_0)^z g(w) dif w. $
  The integral is path-independent, so on each disk $F$ differs from a local primitive
  of $g$ by a constant. Hence $F' = g = u_x - i u_y$, which gives $(Re F)_x = u_x$
  and $(Re F)_y = u_y$. By connectedness and $Re F(z_0) = u(z_0)$, we have $Re F = u$,
  and $v = Im F$ is a global harmonic conjugate.
]

Because a disk is convex (hence simply connected), every harmonic function on a
neighborhood of the closed unit disk extends to the real part of a holomorphic function
$F$ there. Combining Cauchy's integral formula at $z$ with a second cancelling holomorphic
integral at the reflected point $1 / overline(z)$ expresses $u$ inside the disk purely as a
weighted average of its boundary values on $|w| = 1$.

#theorem("Poisson formula for the disk")[
  Let $u$ be harmonic on an open neighborhood of the closed unit disk $|z| <= 1$. Then for
  every $z = r e^(i theta)$ with $0 <= r < 1$,
  $ u(r e^(i theta)) = 1 / (2 pi) integral_(-pi)^pi P_r (theta - phi) u(e^(i phi)) dif phi, $
  where the *Poisson kernel* $P_r (t)$ satisfies
  $ P_r (t) = (1 - r^2) / (1 - 2 r cos t + r^2) = sum_(k in ZZ) r^(|k|) e^(i k t). $
] <cha-c03-thm-poisson>

*Proof strategy.* Find a harmonic conjugate $v$ on a disk $B(0, 1 + delta)$ so that
$F = u + i v$ is holomorphic near $|w| <= 1$. Apply Cauchy's integral formula to $F$ at
$z$, and add the zero integral of $w |-> overline(z) F(w) / (1 - overline(z) w)$
(which is holomorphic inside $|w| <= 1$). Simplifying the combined kernel on $w = e^(i phi)$
yields the real kernel $P_r (theta - phi)$, whose Fourier expansion follows from the
geometric series of $(1 + r e^(i t)) / (1 - r e^(i t))$.

#proof[
  Choose $delta > 0$ so that $u$ is harmonic on $B(0, 1 + delta)$. By
  @cha-c03-thm-harmonic-conjugate, there is a harmonic conjugate $v$ on $B(0, 1 + delta)$
  such that $F = u + i v$ is holomorphic on $B(0, 1 + delta)$. Fix $z = r e^(i theta)$ with
  $0 <= r < 1$. Parametrizing $|w| = 1$ by $w = e^(i phi)$ ($dif w = i w dif phi$),
  @cha-c02-thm-cauchy-formula gives
  $ F(z) = 1 / (2 pi i) integral_(|w| = 1) F(w) / (w - z) dif w = 1 / (2 pi) integral_(-pi)^pi F(e^(i phi)) w / (w - z) dif phi. $
  Meanwhile, because $|overline(z) w| <= |z| = r < 1$ on $|w| <= 1$, the function
  $w |-> overline(z) F(w) / (1 - overline(z) w)$ is holomorphic on $B(0, 1 + delta_0)$ for
  some $delta_0 > 0$. By @cha-c02-thm-cauchy-disk, its integral around $|w| = 1$ vanishes:
  $ 0 = 1 / (2 pi i) integral_(|w| = 1) (overline(z) F(w)) / (1 - overline(z) w) dif w = 1 / (2 pi) integral_(-pi)^pi F(e^(i phi)) (overline(z) w) / (1 - overline(z) w) dif phi. $
  Adding the two equations and using $overline(w) = w^(-1)$ on $|w| = 1$, the kernel is
  $
    w / (w - z) + (overline(z) w) / (1 - overline(z) w)
    &= (w (1 - overline(z) w) + overline(z) w (w - z)) / ((w - z)(1 - overline(z) w)) \
    &= (w (1 - |z|^2)) / ((w - z)(1 - overline(z) w))
    = (1 - |z|^2) / ((1 - z overline(w))(1 - overline(z) w))
    = (1 - r^2) / (|w - z|^2).
  $
  With $w = e^(i phi)$ and $z = r e^(i theta)$, $|w - z|^2 = 1 - 2 r cos(theta - phi) + r^2$
  is real-valued and equals $(1 - r^2) / (P_r (theta - phi))$. Taking real parts of
  $F(z) = (2 pi)^(-1) integral_(-pi)^pi F(e^(i phi)) P_r (theta - phi) dif phi$ yields the
  Poisson integral formula for $u$.

  Finally, for $0 <= r < 1$ and $t in RR$, expanding $(1 - r e^(i t))^(-1) = sum_(k = 0)^infinity r^k e^(i k t)$ gives
  $
    Re((1 + r e^(i t)) / (1 - r e^(i t)))
    &= Re(1 + 2 sum_(k = 1)^infinity r^k e^(i k t)) \
    &= 1 + sum_(k = 1)^infinity r^k (e^(i k t) + e^(-i k t))
    = sum_(k in ZZ) r^(|k|) e^(i k t),
  $
  while multiplying numerator and denominator of $(1 + r e^(i t)) / (1 - r e^(i t))$ by
  $1 - r e^(-i t)$ shows its real part is $(1 - r^2) / (1 - 2 r cos t + r^2) = P_r (t)$.
]

Notice two immediate structural properties of $P_r (t)$ from @cha-c03-thm-poisson:
$P_r (t) > 0$ everywhere (since $1 - r^2 > 0$ and $(1 - r)^2 <= 1 - 2 r cos t + r^2$), and
integrating the series term-by-term shows $(2 pi)^(-1) integral_(-pi)^pi P_r (t) dif t = 1$.
Setting $r = 0$ (where $P_0 (t) = 1$) after translating and rescaling gives the harmonic
mean-value and maximum principles.

#theorem("Mean-value and maximum principles for harmonic functions")[
  If $u$ is harmonic on an open neighborhood of the closed disk $|z - a| <= R$, then
  $ u(a) = 1 / (2 pi) integral_0^(2 pi) u(a + R e^(i t)) dif t. $
  If $u$ is harmonic on a connected domain $U subset CC$ and attains an interior local
  maximum or minimum in $U$, then $u$ is constant on $U$.
] <cha-c03-thm-harmonic-mean-value>

#proof[
  Applying @cha-c03-thm-poisson to $w |-> u(a + R w)$ at $r = 0$ gives the mean-value
  identity immediately since $P_0 (t) = 1$.

  Suppose $u$ attains a local maximum $M = u(a)$ at some $a in U$. Choose $delta > 0$ so
  that $overline(B(a, delta)) subset U$ and $u(z) <= M$ for all $z in overline(B(a, delta))$.
  For every $0 < r <= delta$, the mean-value formula gives
  $ 1 / (2 pi) integral_0^(2 pi) (M - u(a + r e^(i t))) dif t = 0. $
  Since $M - u >= 0$ and continuous on $overline(B(a, delta))$, we must have
  $u(a + r e^(i t)) = M$ for all $t$ and all $0 < r <= delta$, so $u equiv M$ on the open
  disk $B(a, delta)$.

  As verified in the proof of @cha-c03-thm-harmonic-conjugate, the function
  $g := u_x - i u_y$ is holomorphic on $U$ (because $u$ is $C^2$, $u_(x x) = -u_(y y)$,
  and $u_(x y) = u_(y x)$, so @cha-c01-prop-c1-cr applies). Since $u$ is constant on
  $B(a, delta)$, $g equiv 0$ on $B(a, delta)$. Because $U$ is connected and $B(a, delta)$
  contains interior accumulation points in $U$, @cha-c02-cor-identity forces $g equiv 0$
  everywhere on $U$, meaning $u_x = u_y = 0$ on $U$. Viewing $u = u + i dot 0$ as a $C^1$
  complex-valued function on $U$ with vanishing partial derivatives, @cha-c01-prop-c1-cr
  and @cha-c01-prop-zero-deriv imply that $u$ is constant on $U$. To handle a local
  minimum, apply the same argument to $-u$.
]

  Unlike a harmonic function, the modulus of a nonconstant holomorphic function can have
  an interior local minimum: $|z|$ has one at $0$. Such a minimum must occur at a zero.
  Indeed, at a point where $f$ is nonzero, $1 / f$ is holomorphic on a small disk, and a
  local minimum of $|f|$ would be a local maximum of $|1 / f|$.
  By @cha-c02-thm-max-modulus, $1 / f$ would be constant on this disk, and
  @cha-c02-cor-identity would make $f$ constant on the domain.

#remark("Fourier-series preview")[
  The series $P_r (t) = sum_(k in ZZ) r^(|k|) e^(i k t)$ shows that Poisson convolution
  multiplies the $k$th boundary Fourier mode by $r^(|k|)$. The general Fourier-series
  framework is developed independently in @cha-c04, and no proof in this chapter depends on it.
] <cha-c03-rem-fourier-preview>

#example("A boundary mode decays radially")[
  For boundary data $u(e^(i phi)) = cos(k phi) = Re(e^(i k phi))$ with integer $k >= 0$, substituting
  into @cha-c03-thm-poisson (or matching $Re(z^k)$) gives
  $ u(r e^(i theta)) = r^k cos(k theta). $
  Rapidly oscillating boundary modes ($k$ large) are damped inside the disk by $r^k$,
  explaining the instantaneous smoothing of harmonic functions in the interior.
] <cha-c03-ex-poisson-mode>

== Equicontinuity and Normal Families <cha-c03-sec-normal>

On a compact interval $[0, 1]$, a uniformly bounded sequence of real continuous functions
need not have a uniformly convergent subsequence: $f_n (x) = sin(n x)$ satisfies
$|f_n (x)| <= 1$ everywhere, yet oscillates increasingly fast so no subsequence can
converge uniformly. For holomorphic functions on a domain $U$, Cauchy's derivative
estimate forbids rapid oscillation whenever values are locally bounded.

#definition("Locally uniform convergence, equicontinuity, and normal families")[
  Let $U subset CC$ be an open set and $cal(F)$ a family of holomorphic functions on $U$.
  - A sequence $(f_n)$ converges *locally uniformly* on $U$ (or uniformly on compact
    subsets of $U$) to $f : U -> CC$ if for every compact $K subset U$,
    $ lim_(n -> infinity) sup_(z in K) |f_n (z) - f(z)| = 0. $
  - The family $cal(F)$ is *locally bounded* on $U$ if for every compact $K subset U$,
    $ exists M_K < infinity, forall f in cal(F), forall z in K, quad |f(z)| <= M_K. $
  - The family $cal(F)$ is *equicontinuous* on a compact set $K subset U$ if
    $
      forall epsilon > 0, exists delta > 0, &forall f in cal(F), forall z_1, z_2 in K, \
      &(|z_1 - z_2| < delta ==> |f(z_1) - f(z_2)| < epsilon).
    $
  - The family $cal(F)$ is *normal* on $U$ if every sequence $(f_n)$ in $cal(F)$ has a
    subsequence $(f_(n_j))$ and a limit $f : U -> CC$ such that for every compact
    $K subset U$,
    $ lim_(j -> infinity) sup_(z in K) |f_(n_j) (z) - f(z)| = 0. $
] <cha-c03-def-normal>

Cauchy's first-derivative estimate (@cha-c02-thm-power-series) converts a uniform bound on
a slightly larger compact set directly into a uniform Lipschitz bound---and hence
equicontinuity---on $K$.

#lemma("Local boundedness forces equicontinuity")[
  Let $cal(F)$ be a locally bounded family of holomorphic functions on an open set
  $U subset CC$, and let $K subset U$ be compact. Then $cal(F)$ is equicontinuous on $K$.
] <cha-c03-lem-equicontinuity>

#proof[
  Since $K$ is compact and $U$ is open (with $K$ bounded away from $CC without U$, or taking
  $r = 1$ if $U = CC$), there exists $r > 0$ such that the closed $2 r$-neighborhood
  $K' := {w in CC : op("dist")(w, K) <= 2 r}$ is a compact subset of $U$. By local
  boundedness, there exists $M < infinity$ with $|f(w)| <= M$ for all $w in K'$ and all
  $f in cal(F)$.

  For any $z in B(a, r)$ with $a in K$, the closed disk $overline(B(z, r))$ lies inside
  $K'$, so Cauchy's derivative estimate (@cha-c02-thm-power-series) with $n = 1$ gives
  $|f'(z)| <= M / r$ for all $z in union.big_(a in K) B(a, r)$ and all $f in cal(F)$.
  Now fix $epsilon > 0$ and put $delta = min(r, epsilon r / (M + 1))$. Whenever
  $z_1, z_2 in K$ satisfy $|z_1 - z_2| < delta$, the line segment $[z_1, z_2]$ lies in
  $B(z_1, r)$, so @cha-c02-lem-ml-ftc gives
  $ |f(z_1) - f(z_2)| = |integral_([z_1, z_2]) f'(w) dif w| <= M / r |z_1 - z_2| < epsilon $
  for every $f in cal(F)$ uniformly.
]

#theorem("Montel's theorem: locally bounded families")[
  Let $U subset CC$ be an open set and let $cal(F)$ be a locally bounded family of
  holomorphic functions on $U$. Then $cal(F)$ is a normal family: every sequence in
  $cal(F)$ has a subsequence converging locally uniformly on $U$ to a holomorphic function.
] <cha-c03-thm-montel>

#proof-sketch[
  Cover $U$ by an increasing compact exhaustion $K_1 subset K_2 subset dots$ (for example,
  $K_m = {z in U : |z| <= m "and" op("dist")(z, CC without U) >= 1 / m}$), so that every
  compact $K subset U$ lies inside some $K_m$. By @cha-c03-lem-equicontinuity, the
  sequence $(f_n)$ is uniformly bounded and equicontinuous on each $K_m$. Applying the
  Arzel#("\u{00E0}")--Ascoli compactness theorem successively on $K_1, K_2, dots$ and extracting a
  diagonal subsequence $(f_(n_j))$ yields uniform convergence on every compact $K subset U$
  to a continuous limit $f : U -> CC$.

  To verify that $f$ is holomorphic, fix any closed disk $overline(B(a, R)) subset U$.
  For each $|z - a| < R$, uniform convergence on the boundary circle and the $M L$-estimate
  pass Cauchy's integral formula to the limit:
  $ f(z) = 1 / (2 pi i) integral_(|w - a| = R) f(w) / (w - z) dif w. $
  For these continuous boundary values, the geometric expansion of $(w - z)^(-1)$
  used in the proof of @cha-c02-thm-power-series converges uniformly on the contour
  for $z$ in each smaller closed disk. Termwise integration therefore gives a convergent
  power series for $f$ on $B(a, R)$, proving holomorphy throughout $U$. The omitted
  compactness step is the Arzel#("\u{00E0}")--Ascoli subsequence theorem and diagonal extraction across
  $(K_m)$; see Taylor, *Introduction to Complex Analysis*, Chapter 5.
]

Local uniform convergence interacts strongly with Rouch#("\u{00E9}")'s theorem to prevent isolated
zeros from spontaneously appearing in a limit of zero-free holomorphic functions.

#theorem("Hurwitz's theorem")[
  Let $U subset CC$ be a connected open set and suppose holomorphic functions $f_n : U -> CC$
  converge locally uniformly on $U$ to a holomorphic function $f$. If every $f_n$ is
  nowhere vanishing on $U$, then either $f$ is nowhere vanishing on $U$ or $f$ vanishes
  identically on $U$.
] <cha-c03-thm-hurwitz>

#proof[
  Assume $f$ is not identically zero on $U$, and suppose for contradiction that $f(z_0) = 0$
  at some $z_0 in U$. By @cha-c02-cor-identity, the zeros of $f$ are isolated, so there
  exists $r > 0$ such that $overline(B(z_0, r)) subset U$ and $f(z) != 0$ for all
  $0 < |z - z_0| <= r$. By compactness of $|z - z_0| = r$,
  $delta := min_(|z - z_0| = r) |f(z)| > 0$. Since $f_n -> f$ uniformly on the compact
  circle $|z - z_0| = r$, choose $N$ so that $|f_N (z) - f(z)| < delta <= |f(z)|$ for all
  $|z - z_0| = r$. By @cha-c02-thm-rouche applied to $f$ and $g = f_N - f$, $f_N$ and $f$
  have the same number of zeros in $B(z_0, r)$. Because $f(z_0) = 0$, $f_N$ must vanish at
  least once inside $B(z_0, r)$, contradicting the assumption that $f_N$ is zero-free.
]

#example("Why the identically-zero alternative occurs in Hurwitz's theorem")[
  On $CC$, the functions $f_n (z) = e^z / n$ never vanish anywhere, yet converge locally
  uniformly to $f equiv 0$. Likewise, on the open unit disk $DD$, $f_n (z) = (z - 2) / n$
  are zero-free and converge uniformly to $0$. By contrast, a sequence of zero-free
  holomorphic functions on a connected open set can never converge locally uniformly to a
  nonconstant function with an interior zero such as $z$.
] <cha-c03-ex-hurwitz>

#reference-note[
  The *Riemann mapping theorem* states that every nonempty simply connected proper domain
  $U subset.neq CC$ is biholomorphic to the open unit disk $DD$. Its proof---constructing a
  maximal injective holomorphic map $U -> DD$ via @cha-c03-thm-montel and
  #ref(<cha-c03-thm-hurwitz>)---is cited rather than reproduced here; see Taylor, *Introduction to
  Complex Analysis*, Chapter 5. Both domain hypotheses are sharp: $CC$ is simply connected
  but admits no biholomorphism onto $DD$ by @cha-c02-cor-liouville, and a punctured disk
  $DD without {0}$ fails simple connectivity (where $1 / z$ has no global primitive).
]

#key-idea[
  Nonvanishing $f'$ turns local holomorphic maps into conformal biholomorphisms via
  Rouch#("\u{00E9}")'s theorem, while splitting $f = u + i v$ reduces Laplace's equation to the real
  part of local holomorphic functions whose interior values are weighted boundary averages
  under the Poisson kernel $P_r (theta - phi) = sum_(k in ZZ) r^(|k|) e^(i k (theta - phi))$.
  Across families of holomorphic maps, Cauchy's estimates convert local uniform bounds
  into equicontinuity, delivering Montel compactness and Hurwitz stability of zero-free
  limits.
]

== Exercises <cha-c03-sec-exercises>

#exercise("Harmonic conjugate")[Find a harmonic conjugate of $u(x,y)=x^2-y^2$ on $CC$.] <cha-ex-conjugate>

#exercise("Why simple connectivity appears")[Show that $u(z)=log|z|$ is harmonic on $CC without {0}$ but has no single-valued global harmonic conjugate there.] <cha-ex-log>

#exercise("A disk automorphism")[For $a in CC$ with $|a|<1$, verify that $phi_a (z)=(z-a)/(1-overline(a)z)$ maps the unit disk bijectively to itself and has nonzero derivative there.] <cha-ex-disk-map>

#exercise("Dirichlet uniqueness on a disk")[Suppose $u_1, u_2$ are harmonic on an open neighborhood of $overline(DD)$ and satisfy $u_1 (e^(i phi)) = u_2 (e^(i phi))$ for all $phi in [-pi, pi]$. Prove via @cha-c03-thm-harmonic-mean-value (or @cha-c03-thm-poisson) that $u_1 equiv u_2$ on $overline(DD)$.] <cha-ex-dirichlet-unique>

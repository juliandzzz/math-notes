#import "/notes/common/references.typ": part-ref
#import "/notes/common/tables.typ": guide-table
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note, lean-source
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/common/lean.typ": lean-snippet

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.05fr, 2.05fr, 1.2fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Holomorphic Functions <cha-c01>

In multivariable calculus, a differentiable map $F : RR^2 -> RR^2$ is approximated near a
point $(x_0, y_0)$ by an arbitrary $2 times 2$ real Jacobian matrix, whose four entries vary
independently. Such a map can stretch horizontally while shrinking vertically, shear
parallel lines, reverse orientation, or collapse an open disk onto a curve. Even when all
first partial derivatives are continuous ($C^1$), a real map need not possess second
derivatives or match a convergent Taylor series.

Identifying $RR^2$ with the complex plane $CC$ via $(x, y) <-> x + i y$ and asking for a
single complex difference-quotient limit $(f(z_0 + h) - f(z_0)) / h$ as $h -> 0$ in *every*
plane direction simultaneously transforms this flexibility into rigidity. That single
complex limit forces the $2 times 2$ Jacobian to act as multiplication by one complex
number---a uniform scaling combined with a rotation---slashing four real degrees of freedom
down to two and launching a chain of consequences that real calculus never sees.

#prerequisites[
  - *Formal Part VI Core:* Multivariable differentiation (Fr#("\u{00E9}")chet derivatives, Jacobian
    matrices, partial derivatives, and the multivariable chain rule) from
    #part-ref(<ra-u03-sec-multivariable>, [Part VI, Chapter 3 (multivariable differentiation)]),
    specifically #part-ref(<ra-u03-def-frechet>, [the Fr#("\u{00E9}")chet derivative]) and
    #part-ref(<ra-u03-prop-c1-diff>, [the $C^1$ Fr#("\u{00E9}")chet criterion])), together with
    single-variable limits, derivatives (#part-ref(<ra-u03-def-derivative>, [Part VI,
    Chapter 3])), and #part-ref(<ra-u03-thm-mvt>, [the mean-value theorem]).
  - *Formal Part V Core:* Open sets, connected sets, and path-connectedness of open subsets
    of $RR^2$ from #part-ref(<co3-def-connected>, [Part V, Chapter 1 (connectedness)]) and
    #part-ref(<co3-def-path-connected>, [path-connectedness]).
  - *Informal intuition (for motivation only):* Elementary complex arithmetic $z = x + i y$,
    modulus $|z| = sqrt(x^2 + y^2)$, and geometric rotation-scaling by $2 times 2$ matrices
    motivate examples and never substitute for Core proofs.
]

#reading-guide((
  ([Complex derivative and holomorphicity], [Taylor, *Introduction to Complex Analysis*, Ch. 2; Orloff, MIT 18.04 lectures 3--4], [@cha-c01-sec-complex-diff]),
  ([Cauchy--Riemann equations and $C^1$ sufficiency], [Taylor, Ch. 2; Orloff, lectures 4--5], [@cha-c01-sec-cr]),
  ([Differentiation rules and exponential maps], [Orloff, lectures 3, 5--6], [@cha-c01-sec-rules]),
  ([Rigidity and local power-series preview], [Taylor, Ch. 2; Orloff, lecture 6], [@cha-c01-sec-rigidity]),
))

== Complex Differentiation and Open Domains <cha-c01-sec-complex-diff>

On the real line, a limit $h -> 0$ approaches from only two directions: left and right. In
the complex plane, $h$ can spiral into $0$ along any ray $r e^(i theta)$, curved arc, or
arbitrary sequence in $CC without {0}$. Demanding that $(f(z_0 + h) - f(z_0)) / h$ converge
to one complex number independent of the mode of approach is therefore far more restrictive
than real differentiability.

To permit approaches from every direction around $z_0$, $f$ must be defined on an open
disk $B(z_0, r) = {z in CC : |z - z_0| < r}$ centered at $z_0$. Moreover, as we will see
immediately, differentiability at one isolated point behaves very differently from
differentiability throughout an open set.

#definition("Complex derivative, holomorphicity, and entire functions")[
  Let $U subset CC$ be an open set and let $f : U -> CC$. The *complex derivative* of $f$
  at $z_0 in U$ is
  $ f'(z_0) = lim_(h -> 0) (f(z_0 + h) - f(z_0)) / h, $
  where $h in CC without {0}$ varies over all sufficiently small nonzero complex numbers
  such that $z_0 + h in U$, provided this limit exists in $CC$.
  - The function $f$ is *holomorphic* on $U$ if $f'(z_0)$ exists at every $z_0 in U$:
    $ forall z_0 in U, exists L in CC, quad lim_(h -> 0) (f(z_0 + h) - f(z_0)) / h = L. $
  - A function is *holomorphic at $z_0$* if it is holomorphic on some open neighborhood
    of $z_0$: $exists r > 0$ such that $B(z_0, r) subset U$ and $f'(z)$ exists in $CC$ for
    all $z in B(z_0, r)$.
  - A function holomorphic on all of $CC$ is called *entire*.
  - A connected open subset $U subset CC$ is called a *domain*.
] <cha-c01-def-holomorphic>

Before translating @cha-c01-def-holomorphic into real partial derivatives, test the
definition directly on three elementary functions. The first mimics real calculus; the
second fails along orthogonal directions; the third demonstrates why complex
differentiability at a single point is strictly weaker than holomorphicity on an open set.

#example("First holomorphic and non-holomorphic maps")[
  + *Affine and quadratic maps:* For $f(z) = z^2$ at any $z_0 in CC$, expanding
    $(z_0 + h)^2 - z_0^2 = 2 z_0 h + h^2$ gives
    $ (f(z_0 + h) - f(z_0)) / h = 2 z_0 + h -> 2 z_0 quad (h -> 0), $
    so $f$ is entire with $f'(z) = 2 z$. Likewise, every affine map $a z + b$
    ($a, b in CC$) is entire with derivative $a$.
  + *Complex conjugation fails everywhere:* Let $f(z) = overline(z)$ and test at $z_0 = 0$.
    Along nonzero real increments $h = t in RR$, $overline(h) / h = t / t = 1$, whereas
    along purely imaginary increments $h = i t$ ($t in RR without {0}$),
    $overline(h) / h = (-i t) / (i t) = -1$. Since $1 != -1$, no limit exists at $0$---nor at
    any $z_0 in CC$, since $overline(z_0 + h) - overline(z_0) = overline(h)$.
  + *Pointwise differentiability without holomorphicity:* Let $g(z) = |z|^2 = z overline(z)$.
    At $z_0 = 0$, the quotient is $abs(h)^2 / h = overline(h) -> 0$, so $g'(0) = 0$. At any
    $z_0 != 0$, however,
    $ (|z_0 + h|^2 - |z_0|^2) / h = overline(z_0) + z_0 overline(h) / h + overline(h), $
    whose middle term equals $z_0$ for real $h$ and $-z_0$ for purely imaginary $h$. Thus
    $g$ is complex differentiable at the single point $0$ and nowhere else, so $g$ is not
    holomorphic at $0$ or on any open set.
] <cha-c01-ex-first-maps>

Just as in single-variable calculus, complex differentiability at a point guarantees
continuity at that point.

#proposition("Complex differentiability implies continuity")[
  If $f : U -> CC$ is complex differentiable at $z_0 in U$, then $f$ is continuous at $z_0$.
] <cha-c01-prop-diff-cont>

#proof[
  For $h in CC without {0}$ small enough that $z_0 + h in U$, rewrite the increment as
  $ f(z_0 + h) - f(z_0) = ((f(z_0 + h) - f(z_0)) / h) dot h. $
  As $h -> 0$, the first factor converges to $f'(z_0)$ and the second tends to $0$, so the
  product converges to $0$. Therefore $lim_(z -> z_0) f(z) = f(z_0)$.
]

== Real Fr#("\u{00E9}")chet Derivatives and the Cauchy--Riemann Criterion <cha-c01-sec-cr>

Viewing $CC$ as $RR^2$ via $z = x + i y$, any function $f : U -> CC$ splits into real and
imaginary components $f(x + i y) = u(x, y) + i v(x, y)$, or $F(x, y) = (u(x, y), v(x, y))$.
To identify which real-differentiable maps are complex differentiable, we recall the
multivariable Fr#("\u{00E9}")chet derivative from Part VI.

#recall("Real Fr\u{00E9}chet differentiability")[
  By #part-ref(<ra-u03-def-frechet>, [Part VI, Chapter 3]), a map $F : U -> RR^2$ is
  real Fr#("\u{00E9}")chet differentiable at $(x_0, y_0) in U$ if there exists an $RR$-linear map
  $A : RR^2 -> RR^2$ such that
  $ lim_(h -> 0) norm(F(x_0 + h_1, y_0 + h_2) - F(x_0, y_0) - A(h_1, h_2)) / norm(h) = 0, $
  where $h = (h_1, h_2)$. In standard coordinates on $RR^2$, $A$ is represented by the
  $2 times 2$ Jacobian matrix $J_F (x_0, y_0) = mat(u_x, u_y; v_x, v_y)$ evaluated at
  $(x_0, y_0)$.
]

This comparison exposes the algebraic difference between real and complex calculus. A
real Fr#("\u{00E9}")chet derivative $A$ satisfies only $A(c h) = c A(h)$ for real scalars $c in RR$.
Complex differentiability requires $f(z_0 + h) - f(z_0) = f'(z_0) h + o(|h|)$, so the
approximating linear map must be *multiplication by $c = f'(z_0) = a + i b$*. For
$h = h_1 + i h_2$, complex multiplication reads
$ (a + i b)(h_1 + i h_2) = (a h_1 - b h_2) + i (b h_1 + a h_2), $
whose real matrix in the basis $(1, i)$ is $mat(a, -b; b, a)$. The next lemma pins down
this linear-algebraic condition.

#lemma("Real-linear versus complex-linear maps on C")[
  Let $A : CC -> CC$ be an $RR$-linear map. The following are equivalent:
  + $A$ is $CC$-linear, meaning $A(w h) = w A(h)$ for all $w, h in CC$.
  + $A(i) = i A(1)$.
  + There exists $c = a + i b in CC$ such that $A(h) = c h$ for all $h in CC$; equivalently,
    the matrix of $A$ in the $RR$-basis $(1, i)$ has the form $mat(a, -b; b, a)$.
] <cha-c01-lem-c-linear>

#proof[
  Condition (3) implies (1) by associativity of complex multiplication, and taking $w = i$
  and $h = 1$ shows (1) implies (2). Assume (2) and set $c = A(1) = a + i b$. For any
  $h = h_1 + i h_2 in CC$ ($h_1, h_2 in RR$), $RR$-linearity of $A$ gives
  $ A(h) = h_1 A(1) + h_2 A(i) = h_1 c + h_2 (i c) = (h_1 + i h_2) c = c h. $
  Evaluating on the basis vectors $1$ and $i$ gives columns $(a, b)^T$ and $(-b, a)^T$,
  producing the matrix $mat(a, -b; b, a)$.
]

Pairing @cha-c01-lem-c-linear with the Fr#("\u{00E9}")chet remainder expansion yields the
Cauchy--Riemann characterization of complex differentiability at a point.

#theorem("The Cauchy\u{2013}Riemann criterion at a point")[
  Let $U subset CC$ be open and $f = u + i v : U -> CC$. Then $f$ is complex
  differentiable at $z_0 = x_0 + i y_0 in U$ if and only if $f$ (viewed as a map
  $U -> RR^2$) is real Fr#("\u{00E9}")chet differentiable at $(x_0, y_0)$ and its partial derivatives
  at $(x_0, y_0)$ satisfy the *Cauchy--Riemann equations*
  $ u_x (z_0) = v_y (z_0) quad "and" quad u_y (z_0) = -v_x (z_0). $
  In that case, $f'(z_0) = u_x (z_0) + i v_x (z_0) = v_y (z_0) - i u_y (z_0)$.
] <cha-c01-thm-cr>

*Proof strategy.* Complex differentiability at $z_0$ means $f(z_0 + h) - f(z_0) = c h + o(|h|)$
with a complex-linear first-order term $A(h) = c h$. By @cha-c01-lem-c-linear, a real
Fr#("\u{00E9}")chet derivative $A$ has this form if and only if its Jacobian matrix $mat(u_x, u_y; v_x, v_y)$
matches $mat(a, -b; b, a)$, which is precisely the Cauchy--Riemann system.

#proof[
  ($==>$) Suppose $f$ is complex differentiable at $z_0$ with $c = f'(z_0) = a + i b$.
  Define $A : CC -> CC$ by $A(h) = c h$; this map is $CC$-linear and hence $RR$-linear.
  By definition of $f'(z_0)$,
  $ lim_(h -> 0) abs(f(z_0 + h) - f(z_0) - A(h)) / abs(h) = lim_(h -> 0) |(f(z_0 + h) - f(z_0)) / h - c| = 0, $
  so $f$ is real Fr#("\u{00E9}")chet differentiable at $(x_0, y_0)$ with derivative $A$. Since $A$
  acts on $(1, i)$ with matrix $mat(a, -b; b, a)$ while the Fr#("\u{00E9}")chet derivative has
  Jacobian matrix $mat(u_x, u_y; v_x, v_y)$ at $(x_0, y_0)$, equating entries yields
  $u_x (z_0) = a = v_y (z_0)$ and $v_x (z_0) = b = -u_y (z_0)$, and hence
  $f'(z_0) = a + i b = u_x (z_0) + i v_x (z_0) = v_y (z_0) - i u_y (z_0)$.

  ($<==$) Conversely, assume $f$ is real Fr#("\u{00E9}")chet differentiable at $(x_0, y_0)$ with
  derivative $A$, and assume $u_x (z_0) = v_y (z_0)$ and $u_y (z_0) = -v_x (z_0)$. Put
  $a = u_x (z_0)$ and $b = v_x (z_0)$. Then the matrix of $A$ is $mat(a, -b; b, a)$, so
  @cha-c01-lem-c-linear gives $A(h) = c h$ for $c = a + i b$. Real Fr#("\u{00E9}")chet
  differentiability therefore implies
  $ |(f(z_0 + h) - f(z_0)) / h - c| = abs(f(z_0 + h) - f(z_0) - A(h)) / abs(h) -> 0 quad (h -> 0), $
  proving that $f'(z_0) = c = u_x (z_0) + i v_x (z_0)$ exists.
]

To see @cha-c01-thm-cr concretely at the level of matrices, compare three smooth real-linear
maps on $RR^2$ before testing subtle boundary cases.

#example("Jacobian matrices: rotation-scaling versus reflection and shear")[
  + *Multiplication by $i$:* $f(x + i y) = -y + i x$ has Jacobian $mat(0, -1; 1, 0)$, which
    matches $mat(a, -b; b, a)$ with $a = 0, b = 1$. Thus $f$ is holomorphic with $f'(z) = i$.
  + *Reflection across the real axis:* $f(x + i y) = x - i y$ has Jacobian $mat(1, 0; 0, -1)$,
    violating $u_x = v_y$ ($1 != -1$).
  + *Anisotropic stretch and shear:* $f(x + i y) = (2 x + y) + i (x + 2 y)$ has Jacobian
    $mat(2, 1; 1, 2)$, satisfying $u_x = v_y = 2$ but violating $u_y = -v_x$ ($1 != -1$).
    Indeed, $(f(h) - f(0)) / h$ equals $2 + i$ along $h in RR$ and $2 - i$ along $h in i RR$.
] <cha-c01-ex-jacobians>

Look closely at both requirements in @cha-c01-thm-cr: (i) *real Fr#("\u{00E9}")chet differentiability*
at $(x_0, y_0)$, and (ii) *the Cauchy--Riemann equations* $u_x = v_y$ and $u_y = -v_x$.
Dropping either condition breaks the equivalence. Smoothness without the Cauchy--Riemann
equations fails in @cha-c01-ex-jacobians. Conversely, checking partial derivatives along the
coordinate axes checks only two directions and cannot control diagonal approaches when real
Fr#("\u{00E9}")chet differentiability is absent.

#example("Axis-only partial derivatives are insufficient")[
  Define $f : CC -> CC$ by $f(x + i y) = sqrt(|x y|)$, so $u(x, y) = sqrt(|x y|)$ and
  $v(x, y) = 0$.
  - On the real axis ($y = 0$), $u(x, 0) = 0$ gives $u_x (0, 0) = 0$; on the imaginary axis
    ($x = 0$), $u(0, y) = 0$ gives $u_y (0, 0) = 0$. Since $v equiv 0$, all four partials
    exist at $0$ and equal $0$, satisfying $u_x = v_y$ and $u_y = -v_x$ at $0$.
  - Along the diagonal $h = t + i t$ ($t in RR without {0}$), however,
    $ (f(t + i t) - f(0)) / (t + i t) = abs(t) / (t (1 + i)), $
    which equals $1 / (1 + i)$ for $t > 0$ and $-1 / (1 + i)$ for $t < 0$.
  Hence $f'(0)$ does not exist: $f$ is continuous at $0$ and satisfies Cauchy--Riemann
  there, yet fails to be real Fr#("\u{00E9}")chet differentiable at $(0, 0)$.
] <cha-c01-ex-axis-only>

In practice, we rarely verify the two-dimensional Fr#("\u{00E9}")chet limit directly. Whenever $u$ and
$v$ are $C^1$ on an open set---meaning all four partial derivatives exist and are continuous
on $U$---#part-ref(<ra-u03-prop-c1-diff>, [the $C^1$ criterion from Part VI, Chapter 3])
supplies real Fr#("\u{00E9}")chet differentiability immediately, reducing holomorphicity to the
Cauchy--Riemann equations.

#proposition("Continuous partial derivatives and Cauchy\u{2013}Riemann give holomorphicity")[
  Let $U subset CC$ be open and $f = u + i v : U -> CC$. If $u_x, u_y, v_x, v_y$ exist on
  $U$, are continuous on $U$, and satisfy $u_x = v_y$ and $u_y = -v_x$ everywhere on $U$,
  then $f$ is holomorphic on $U$ with $f' = u_x + i v_x$.
] <cha-c01-prop-c1-cr>

#proof[
  View $f$ as $F = (u, v) : U -> RR^2$. Because all four partial derivatives
  $u_x, u_y, v_x, v_y$ exist and are continuous on the open set $U$,
  #part-ref(<ra-u03-prop-c1-diff>, [the $C^1$ criterion for Fr#("\u{00E9}")chet differentiability])
  implies that $F$ is real Fr#("\u{00E9}")chet differentiable at every point $(x_0, y_0) in U$. Since
  $u_x = v_y$ and $u_y = -v_x$ everywhere on $U$, @cha-c01-thm-cr yields
  $f'(z_0) = u_x (z_0) + i v_x (z_0)$ at every $z_0 in U$, so $f$ is holomorphic on $U$.
]

#example("Complex differentiable at a single point, holomorphic nowhere")[
  Revisit $f(z) = |z|^2 = x^2 + y^2$ from @cha-c01-ex-first-maps through the
  Cauchy--Riemann criterion. Here $u(x, y) = x^2 + y^2$ and $v(x, y) = 0$ have continuous
  partial derivatives everywhere on $CC$:
  $ u_x = 2 x, quad u_y = 2 y, quad v_x = 0, quad v_y = 0. $
  By #part-ref(<ra-u03-prop-c1-diff>, [the $C^1$ criterion]), $f$ is real Fr#("\u{00E9}")chet
  differentiable at *every* point of $CC$. Testing the Cauchy--Riemann equations
  $u_x = v_y$ and $u_y = -v_x$ gives $2 x = 0$ and $2 y = 0$, which hold at $(0, 0)$
  and nowhere else. By @cha-c01-thm-cr, $f$ is complex differentiable at $z_0 = 0$ with
  $f'(0) = 0$, yet fails complex differentiability at every $z != 0$; hence $f$ is not
  holomorphic on any open neighborhood of $0$, showing why @cha-c01-prop-c1-cr requires
  the Cauchy--Riemann equations throughout an open set $U$ rather than at a single point.
] <cha-c01-ex-pointwise-only>

There is a compact algebraic way to package the Cauchy--Riemann system and reveal why
holomorphic functions "depend on $z$ alone and not on $overline(z)$."

#definition("Wirtinger operators")[
  For a real-differentiable function $f : U -> CC$, define the partial differential operators
  $ partial_z f = 1/2 (partial_x f - i partial_y f) quad "and" quad partial_(overline(z)) f = 1/2 (partial_x f + i partial_y f). $
] <cha-c01-def-wirtinger>

Writing $f = u + i v$ gives $partial_(overline(z)) f = 1/2 ((u_x - v_y) + i (v_x + u_y))$, so
$partial_(overline(z)) f(z_0) = 0$ is equivalent to the Cauchy--Riemann equations at $z_0$,
and in that case $partial_z f(z_0) = 1/2 ((u_x + v_y) + i (v_x - u_y)) = u_x + i v_x = f'(z_0)$.
For instance, on $g(z) = z overline(z)$, applying the product rule in $(x, y)$ gives
$partial_(overline(z)) (z overline(z)) = z$, which vanishes only at $z = 0$---matching
@cha-c01-ex-first-maps instantly.

In @cha-c02 and @cha-c03, many functions are most naturally written in polar coordinates
$z = r e^(i theta)$ ($r > 0$). Expressing the Cauchy--Riemann system in $(r, theta)$ is
an immediate consequence of the multivariable chain rule.

#proposition("Cauchy\u{2013}Riemann equations in polar coordinates")[
  Let $f = u + i v$ be real Fr#("\u{00E9}")chet differentiable at $z_0 = r_0 e^(i theta_0)$ with
  $r_0 > 0$. Then $f$ is complex differentiable at $z_0$ if and only if
  $ u_r = 1 / r_0 v_theta quad "and" quad v_r = -1 / r_0 u_theta $
  at $(r_0, theta_0)$, in which case $f'(z_0) = e^(-i theta_0) (u_r + i v_r)$.
] <cha-c01-prop-polar-cr>

#proof[
  By #part-ref(<ra-u03-sec-multivariable>, [the multivariable chain rule]) applied to
  $x = r cos theta$, $y = r sin theta$,
  $
    partial_r f &= cos theta thin partial_x f + sin theta thin partial_y f, \
    partial_theta f &= -r sin theta thin partial_x f + r cos theta thin partial_y f.
  $
  Multiply the second equation by $-i / r$:
  $ -i / r partial_theta f = i sin theta thin partial_x f - i cos theta thin partial_y f. $
  If $f'(z_0)$ exists, then $partial_y f = i partial_x f$, so both
  $partial_r f$ and $(-i / r) partial_theta f$ equal $(cos theta + i sin theta) partial_x f = e^(i theta) f'(z_0)$.
  Equating real and imaginary parts of $partial_r f = (-i / r) partial_theta f$ yields
  $u_r = v_theta / r_0$ and $v_r = -u_theta / r_0$, plus $f'(z_0) = e^(-i theta_0) (u_r + i v_r)$.
  Conversely, solving the $2 times 2$ orthogonal rotation system for $partial_x f$ and
  $partial_y f$ in terms of $partial_r f$ and $(1 / r_0) partial_theta f$ shows that
  $partial_r f = (-i / r_0) partial_theta f$ forces $partial_y f = i partial_x f$, so
  @cha-c01-thm-cr gives complex differentiability.
]

#remark("Geometric meaning: angle and area distortion")[
  When $f$ is complex differentiable at $z_0$ with $f'(z_0) = rho e^(i alpha) != 0$, its
  differential $h |-> f'(z_0) h$ scales lengths by $rho = |f'(z_0)|$ and rotates vectors
  counterclockwise by $alpha$, preserving oriented angles between curves through $z_0$.
  Moreover, the determinant of its real Jacobian is
  $ det mat(u_x, u_y; v_x, v_y) = u_x v_y - u_y v_x = u_x^2 + v_x^2 = |f'(z_0)|^2 > 0, $
  so infinitesimal area scales by $|f'(z_0)|^2$ and orientation is preserved.
] <cha-c01-rem-geometry>

== Differentiation Rules, Exponential Maps, and Connected Domains <cha-c01-sec-rules>

Because @cha-c01-def-holomorphic uses the exact same algebraic difference quotient over the
field $CC$ as the real derivative over $RR$, the standard differentiation rules hold
verbatim---taking care in the chain rule that $f(z_0 + h) - f(z_0)$ may vanish even for
$h != 0$.

#theorem("Complex differentiation rules")[
  Let $f$ and $g$ be complex differentiable at $z_0$. Then $f + g$ and $f g$ are complex
  differentiable at $z_0$, with
  $
    (f + g)'(z_0) &= f'(z_0) + g'(z_0), \
    (f g)'(z_0) &= f'(z_0) g(z_0) + f(z_0) g'(z_0).
  $
  If $g(z_0) != 0$, then $f / g$ is defined near $z_0$ and complex differentiable at $z_0$,
  with
  $ (f / g)'(z_0) = (f'(z_0) g(z_0) - f(z_0) g'(z_0)) / (g(z_0))^2. $
  If $f$ is complex differentiable at $z_0$ and $g$ is complex differentiable at $f(z_0)$,
  then $g compose f$ is complex differentiable at $z_0$, with
  $ (g compose f)'(z_0) = g'(f(z_0)) f'(z_0). $
] <cha-c01-thm-complex-differentiation-rules>

*Proof strategy.* Sum, product, and quotient rules rewrite difference quotients using
continuity (@cha-c01-prop-diff-cont) to ensure $g(z_0 + h) -> g(z_0)$ and
$g(z_0 + h) != 0$ near $z_0$. For the chain rule, avoid dividing by $f(z_0 + h) - f(z_0)$ by
packaging the outer increment $g(w) - g(w_0)$ into $(g'(w_0) + eta(w))(w - w_0)$ with
$eta(w) -> 0$.

#proof[
  The sum rule follows from linearity of limits. For the product rule, for small $h != 0$,
  $
    (f(z_0 + h) g(z_0 + h) - f(z_0) g(z_0)) / h
    &= ((f(z_0 + h) - f(z_0)) / h) g(z_0 + h) #pdf-math-break
    #pdf-math-align + f(z_0) ((g(z_0 + h) - g(z_0)) / h).
  $
  By @cha-c01-prop-diff-cont, $g(z_0 + h) -> g(z_0)$ as $h -> 0$, so taking the limit
  yields $f'(z_0) g(z_0) + f(z_0) g'(z_0)$.

  When $g(z_0) != 0$, continuity ensures $|g(z_0 + h)| >= abs(g(z_0)) / 2 > 0$ for small $h$,
  so $1 / g$ is defined on a disk around $z_0$ and
  $ ((1 / g)(z_0 + h) - (1 / g)(z_0)) / h = - (g(z_0 + h) - g(z_0)) / (h dot g(z_0 + h) g(z_0)) -> -(g'(z_0)) / (g(z_0))^2. $
  Applying the product rule to $f dot (1 / g)$ establishes the quotient rule.

  For the chain rule, put $w_0 = f(z_0)$ and define $eta$ on the domain of $g$ by
  $ eta(w) = (g(w) - g(w_0)) / (w - w_0) - g'(w_0) quad (w != w_0), quad eta(w_0) = 0. $
  Complex differentiability of $g$ at $w_0$ makes $eta$ continuous at $w_0$ with
  $eta(w_0) = 0$, and for every $w$ in the domain of $g$ (including $w = w_0$),
  $ g(w) - g(w_0) = (g'(w_0) + eta(w)) (w - w_0). $
  Since $f(z_0 + h) -> w_0$ by @cha-c01-prop-diff-cont, $eta(f(z_0 + h)) -> 0$ as $h -> 0$.
  Substituting $w = f(z_0 + h)$ and dividing by $h != 0$ gives
  $
    (g(f(z_0 + h)) - g(f(z_0))) / h
    #pdf-math-align = (g'(w_0) + eta(f(z_0 + h))) (f(z_0 + h) - f(z_0)) / h #pdf-math-break
    #pdf-math-align -> g'(f(z_0)) f'(z_0).
  $
]

Using @cha-c01-prop-c1-cr, @cha-c01-prop-polar-cr, and
@cha-c01-thm-complex-differentiation-rules, we obtain the basic transcendental
holomorphic functions needed throughout Chapters 2--6.

#example("Complex exponential, trigonometric, and logarithm maps")[
  + *Exponential and trigonometric functions:* Define $exp(z) = e^z := e^x (cos y + i sin y)$
    for $z = x + i y$. Then $u(x, y) = e^x cos y$ and $v(x, y) = e^x sin y$ are $C^1$ on
    $RR^2$ and satisfy $u_x = e^x cos y = v_y$ and $u_y = -e^x sin y = -v_x$. By
    @cha-c01-prop-c1-cr, $e^z$ is entire with $(e^z)' = e^z$, satisfies
    $e^(z + w) = e^z e^w$, and never vanishes since $|e^z| = e^x > 0$. Consequently,
    $ cos z = (e^(i z) + e^(-i z)) / 2, quad sin z = (e^(i z) - e^(-i z)) / (2 i) $
    are entire with $(sin z)' = cos z$ and $(cos z)' = -sin z$.
  + *Principal logarithm branch:* On the slit plane $U = CC without (-infinity, 0]$, write
    each point uniquely in polar coordinates $z = r e^(i theta)$ with $r > 0$ and
    $-pi < theta < pi$. Then $op("Log")(z) := ln r + i theta$ has $C^1$ components
    $u(r, theta) = ln r$ and $v(r, theta) = theta$ satisfying $u_r = 1 / r = v_theta / r$
    and $v_r = 0 = -u_theta / r$. By @cha-c01-prop-polar-cr, $op("Log")$ is holomorphic on
    $U$ with derivative $op("Log")'(z) = e^(-i theta) (1 / r) = 1 / z$.
] <cha-c01-ex-exp-trig>

On an open subset $U subset CC$, connectedness (@cha-c01-def-holomorphic's "domain"
hypothesis) ensures that local vanishing of $f'$ forces $f$ to be globally constant.

#proposition("Zero derivative on a connected open set")[
  Let $U subset CC$ be a connected open set and let $f : U -> CC$ be holomorphic. If
  $f'(z) = 0$ for every $z in U$, then $f$ is constant on $U$.
] <cha-c01-prop-zero-deriv>

#proof[
  Write $f = u + i v$. Since $f' = u_x + i v_x = v_y - i u_y = 0$, all four partial
  derivatives $u_x, u_y, v_x, v_y$ vanish identically on $U$. On any open disk
  $B(a, r) subset U$ centered at $a = a_1 + i a_2$, any point $x + i y in B(a, r)$ can be
  joined to $(a_1, a_2)$ by the horizontal segment from $(a_1, a_2)$ to $(x, a_2)$ followed
  by the vertical segment to $(x, y)$, both lying in $B(a, r)$. Applying
  #part-ref(<ra-u03-thm-mvt>, [the mean-value theorem]) along each segment gives
  $u(x, y) = u(a_1, a_2)$ and $v(x, y) = v(a_1, a_2)$, so $f$ is constant on every open disk
  inside $U$.

  Fix $z_0 in U$ and put $S = {z in U : f(z) = f(z_0)}$. For each $w in U$, choose an open
  disk $B(w, r_w) subset U$; constancy of $f$ on $B(w, r_w)$ forces either
  $B(w, r_w) subset S$ (if $w in S$) or $B(w, r_w) subset U without S$ (if $w in.not S$).
  Hence $S$ is both open and closed in $U$ and nonempty ($z_0 in S$). By
  #part-ref(<co3-def-connected>, [connectedness of $U$]), $S = U$.
]

Dropping connectedness immediately breaks @cha-c01-prop-zero-deriv: on the disconnected
open set $U = {z : Re z < 0} union {z : Re z > 0}$, setting $f = 0$ on the left half-plane
and $f = 1$ on the right half-plane yields $f' equiv 0$ without constancy.

== The Local Power-Series Principle and Synthesis <cha-c01-sec-rigidity>

Pointwise complex differentiability yields the Cauchy--Riemann equations at a point, yet
@cha-c01-def-holomorphic does not directly reveal why $f'$ must itself be continuous or
why higher derivatives $f'', f''', dots$ must exist. In real single-variable calculus, the
function $x |-> x |x|$ is $C^1$ on $RR$ with derivative $2 |x|$, which has no derivative at
$0$. On an open subset of $CC$, *no $C^1$-but-not-$C^2$ holomorphic function can exist*:
every holomorphic function is automatically $C^infinity$ and coincides locally with a
convergent power series.

Crossing from first-order complex differentiability to infinite regularity requires
integrating $f$ around closed loops---Cauchy's integral formula in #ref(<cha-c02>)---which exploits
holomorphicity throughout an open neighborhood rather than at one point. That single
integral representation delivers higher derivatives, power series, isolation of zeros,
and uniqueness from accumulation points.

#key-idea[
  Complex differentiability on an open set reduces the real Jacobian of $f = u + i v$ from
  four independent partial derivatives to the two Cauchy--Riemann relations $u_x = v_y$ and
  $u_y = -v_x$, forcing first-order linear approximations to be rotation-scalings in every
  direction. Checking those equations along coordinate axes without real Fr#("\u{00E9}")chet
  differentiability is insufficient, whereas continuous partials plus Cauchy--Riemann
  guarantee holomorphicity---the local differential interface exported to contour
  integration in @cha-c02 and conformal geometry in @cha-c03.
]

#heading(level: 2, numbering: none, outlined: false)[A checked algebraic companion]

This Lean declaration verifies the complex derivative of the quadratic polynomial
$w |-> w^2 + c$ using mathlib's `HasDerivAt` power and constant rules. It formalizes a
concrete polynomial instance of @cha-c01-ex-first-maps and
@cha-c01-thm-complex-differentiation-rules rather than the general real-Fr#("\u{00E9}")chet
Cauchy--Riemann criterion in @cha-c01-thm-cr.

#lean-source("/lean/ComplexHarmonicAnalysis/HolomorphicFunctions.lean", "cha-complex-derivative")
#lean-snippet("/lean/ComplexHarmonicAnalysis/HolomorphicFunctions.lean", "cha-complex-derivative")

== Exercises <cha-c01-sec-exercises>

#exercise("Cauchy\u{2013}Riemann and a harmonic polynomial")[Let $u(x,y)=x^2-y^2$ and $v(x,y)=2 x y$. Verify the Cauchy--Riemann equations and find the derivative of $f=u+i v$.] <cha-ex-cr>

#exercise("Real-valued holomorphic functions")[Show directly from the Cauchy--Riemann equations that a real-valued holomorphic function on a connected open set is constant.] <cha-ex-real>

#exercise("A false converse")[Find a function whose first partial derivatives at one point satisfy the Cauchy--Riemann equations, but which is not complex differentiable there. Explain which hypothesis of the pointwise criterion is missing.] <cha-ex-false-cr>

#exercise("Modulus-constant holomorphic functions")[Suppose $f : U -> CC$ is holomorphic on a connected open set $U$ and $|f(z)|$ is constant on $U$. Prove directly from the Cauchy--Riemann equations and @cha-c01-prop-zero-deriv that $f$ is constant on $U$.] <cha-ex-const-mod>

#exercise([Review: $C^1$ partials imply real Fr#("\u{00E9}")chet differentiability])[Let $U subset RR^2$ be open and suppose $u : U -> RR$ has continuous partial derivatives $u_x, u_y$ on $U$. Fix $(x_0, y_0) in U$ and choose $r > 0$ with $B((x_0, y_0), r) subset U$. For $h = (h_1, h_2)$ with $0 < |h| < r$, telescope $u(x_0 + h_1, y_0 + h_2) - u(x_0, y_0)$ along the coordinate corner $(x_0, y_0 + h_2)$, apply #part-ref(<ra-u03-thm-mvt>, [the single-variable mean-value theorem]) on each segment, and use continuity of $u_x, u_y$ at $(x_0, y_0)$ to verify directly the $n = 2$ case of #part-ref(<ra-u03-prop-c1-diff>, [Part VI, Chapter 3]).] <cha-ex-c1-frechet>
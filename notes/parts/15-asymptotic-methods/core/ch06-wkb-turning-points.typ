#import "/notes/common/template.typ": (
  definition, example, exercise, key-idea, lemma, prerequisites, proof,
  proof-sketch, recall, reference-note, remark, theorem,
)
#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/tables.typ": guide-table

#let make-guide = guide-table
#let reading-guide(rows) = make-guide(
  rows,
  columns: (1.1fr, 1.95fr, 1.25fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= WKB and Turning Points <am15-u6-chapter>

Consider the linear second-order equation $h^2 psi''(x) + q(x) psi(x) = 0$ as a small parameter
$h -> 0^+$. When $q(x) = k^2 > 0$ is constant, the general solution oscillates like
$cos(k x / h)$ and $sin(k x / h)$ on an $O(h)$ wavelength; when $q(x) = -k^2 < 0$ is constant,
it grows or decays like $e^(plus.minus k x / h)$ on an $O(h)$ decay length. A naive regular
power series $psi = psi_0 + h psi_1 + dots.c$ cannot represent either behavior: setting $h = 0$
collapses the equation to $q(x) psi_0(x) = 0$, forcing $psi_0 equiv 0$.

Instead, putting the rapid $O(h^(-1))$ phase variation inside an exponential ansatz handles
smoothly varying potentials $q(x)$ on intervals away from zeros. At a simple zero $x_t$, the
predicted amplitude $|q(x)|^(-1/4)$ diverges and the equation switches between oscillation and
exponential behavior. How do we derive the equations away from $x_t$, resolve this singularity,
and connect waves across a turning point to quantize bound states?

#prerequisites[
  - *Formal Part XV Core:* Asymptotic scales and Poincar#("\u{00E9}") expansions (@am15-u1-def-scale,
    @am15-u1-def-poincare); steepest-descent saddle asymptotics (@am15-u2-thm-steepest) for
    integral representations of Airy functions; distinguished limits and overlap matching
    (@am15-u3-def-distinguished, @am15-u4-def-expansions, @am15-u4-def-overlap).
  - *Formal Part VIII Core:* Linear second-order ODE existence/uniqueness and two-dimensional
    solution spaces (#part-ref(<de-ode-wellposed>, [Part VIII, Chapter 1]),
    #part-ref(<de-ode-linear>, [linear ODEs])).
  - *Informal intuition (for motivation only):* Informal quantum particle motion in a potential
    well ($q = E - V$, classically allowed versus forbidden regions) and geometric-optics
    short-wavelength intuition motivate the slow-variation test and never substitute for Airy
    rescaling or cited Liouville--Green theorems.
]

#reading-guide((
  ([WKB ansatz, eikonal, and transport], [Bender--Orszag [1, Ch. 10]; Olver [4]], [@am15-u6-sec-wkb]),
  ([Simple turning points and Airy scaling], [Olver [4, Ch. 11]; DLMF [6, #("\u{00A7}")#("\u{00A7}")2.8(iii), 9.7]], [@am15-u6-sec-airy]),
  ([Bound states and Bohr--Sommerfeld rule], [Bender--Orszag [1, Ch. 10]; Olver [4]], [@am15-u6-sec-quantization]),
))

== WKB away from a turning point <am15-u6-sec-wkb>

Study the one-dimensional semiclassical equation
$ h^2 psi''(x) + q(x) psi(x) = 0, quad 0 < h lt.double 1, $
where $q$ is real and smooth. Away from zeros of $q$, the local wavelength (or decay length) is
$O(h)$ while $q(x)$ varies on the $O(1)$ spatial scale. Separating these two scales inside an
exponential phase-amplitude ansatz yields the *Wentzel--Kramers--Brillouin (WKB)* equations.

#definition("WKB ansatz, eikonal, and transport equations")[
  For $h^2 psi'' + q(x) psi = 0$ on an interval where $q(x) != 0$:
  + In an oscillatory (*allowed*) region $q(x) > 0$, the *leading WKB ansatz* is
    $ psi(x) = A(x) exp(i S(x)/h), $
    (equivalently, $exp(h^(-1)(S_0(x) + h S_1(x) + dots.c))$ with $S_0 = i S$ and $e^(S_1) = A$).
    Differentiating twice gives
    $
      h^2 psi'' + q psi = e^(i S/h) ((q - (S')^2) A + i h (2 S' A' + S'' A) + h^2 A'') = 0.
    $
    Equating the formal $O(1)$ and $O(h)$ coefficients to zero produces the *eikonal equation*
    $(S')^2 = q$ and the *transport equation* $2 S' A' + S'' A = 0$ (equivalently
    $(A^2 S')' = 0$).
  + In a decaying/growing (*forbidden*) region $q(x) < 0$, replacing $i S$ by a real exponent
    $sigma(x)$ yields $(sigma')^2 = -q$ and $(A^2 sigma')' = 0$.
] <am15-u6-def-wkb>

Solving the eikonal and transport equations of @am15-u6-def-wkb is elementary. Where $q(x) > 0$,
$S'(x) = plus.minus sqrt(q(x))$, so $S(x) = plus.minus integral_(x_0)^x sqrt(q(s)) dif s$, and
$(A^2 S')' = 0$ implies $A(x) = C |S'(x)|^(-1/2) = C q(x)^(-1/4)$. Combining the two complex
conjugate branches yields the formal oscillatory WKB basis
$
  psi_plus.minus (x) approx q(x)^(-1/4) exp(plus.minus i/h integral_(x_0)^x sqrt(q(s)) dif s),
$
and real sine and cosine approximations on $q > 0$. Where $q(x) < 0$, the corresponding real
exponential pair is
$
  psi_"exp",plus.minus (x) approx |q(x)|^(-1/4) exp(plus.minus 1/h integral_(x_0)^x sqrt(-q(s)) dif s).
$
Here $approx$ indicates a formal leading-order ansatz, not a standalone uniform error bound;
moreover, because the ratio between the growing and decaying forbidden branches is exponentially
large as $h -> 0^+$, boundary conditions---never local algebra alone---select which branch enters.

#example("Constant coefficient check")[
  If $q(x) = k^2$ with constant $k > 0$, then $S' = plus.minus k$ and $q^(-1/4) = k^(-1/2)$ is
  constant, so $A'' equiv 0$. Thus the WKB ansatz gives $k^(-1/2) exp(plus.minus i k (x - x_0)/h)$,
  which solves $h^2 psi'' + k^2 psi = 0$ *exactly* for every $h > 0$.
] <am15-u6-ex-constant>

#example("A smooth variable potential away from zeros")[
  Let $q(x) = (1 + x)^2 > 0$ on $[0, 1]$. The eikonal phase from $x_0 = 0$ is
  $S(x) = integral_0^x (1 + s) dif s = x + x^2/2$, and the transport amplitude is
  $A(x) = (1 + x)^(-1/2)$. Thus $psi_("WKB")(x) = (1 + x)^(-1/2) exp(i (x + x^2/2)/h)$ cancels the
  $O(1)$ and $O(h)$ terms of $h^2 psi'' + q psi$, leaving only the $O(h^2)$ equation residual
  $
    h^2 A''(x) e^(i S(x)/h) = 3/4 h^2 (1 + x)^(-5/2) exp(i (x + x^2/2)/h).
  $
  Because $(1 + x)^(-5/2)$ stays bounded in $[2^(-5/2), 1]$ on $[0, 1]$, the residual stays
  uniformly $O(h^2)$.
] <am15-u6-ex-variable-potential>

Why did the residual in @am15-u6-ex-variable-potential stay small, and where should we expect
the WKB ansatz to lose accuracy? The phase equation suggests a dimensionless diagnostic.

#definition("Slow-variation diagnostic")[
  For $h^2 psi'' + q(x) psi = 0$ with $q in C^1$ nonzero at $x$, the *slow-variation diagnostic*
  comparing the neglected $O(h)$ phase curvature against the leading eikonal term is
  $
    delta(x; h) := frac(h |q'(x)|, |q(x)|^(3/2)).
  $
  On an ($h$-dependent) interval $I_h$ where $q != 0$, the diagnostic is small uniformly when
  $
    lim_(h -> 0^+) sup_(x in I_h) frac(h |q'(x)|, |q(x)|^(3/2)) = 0.
  $
  This measures first-order local variation on the length scale $h / |q|^(1/2)$; it is not a
  general necessary-and-sufficient test for uniform WKB accuracy. The transport residual
  also involves $A''/A = (5/16)(q'/q)^2 - (1/4) q''/q$ when $q$ is twice differentiable,
  and a uniform error estimate must control how such defects accumulate.
] <am15-u6-def-diagnostic>

Check @am15-u6-def-diagnostic near a simple zero $q(x) = x$: there $delta(x; h) = h / (|x|^(3/2))$,
which climbs from $O(h)$ at $|x| = 1$ to $O(1)$ precisely when $|x| = O(h^(2/3))$! Inside that
$O(h^(2/3))$ window around a zero of $q$, the WKB amplitude $|q|^(-1/4)$ diverges and the WKB
approximation completely breaks down.

== A simple turning point and the Airy scale <am15-u6-sec-airy>

When $q(x)$ crosses zero transversely at $x_t$, the equation changes locally from oscillatory
($q > 0$) to exponential ($q < 0$). Rescaling to match the $O(h^(2/3))$ breakdown window
discovered via @am15-u6-def-diagnostic replaces the singular WKB formula with the exact
canonical Airy equation.

#definition("Simple turning point and Airy equation")[
  For $q in C^1(I; RR)$, a point $x_t in I$ is a *simple turning point* of $h^2 psi'' + q(x) psi = 0$ if $q$ vanishes at $x_t$ with nonzero slope:
  $
    &x_t "is a simple turning point of" h^2 psi'' + q(x) psi = 0 \
    &quad <=> q(x_t) = 0 and q'(x_t) != 0.
  $
  The canonical *Airy equation* is
  $ w''(z) - z w(z) = 0 quad (z in RR), $
  whose two standard linearly independent solutions are the Airy functions $op("Ai")(z)$
  (uniquely characterized up to scale by exponential decay as $z -> +infinity$) and $op("Bi")(z)$
  (exponentially growing as $z -> +infinity$).
] <am15-u6-def-turning>

Assume for definiteness that $q'(x_t) = kappa > 0$, so $q < 0$ just left of $x_t$ (forbidden)
and $q > 0$ just right of $x_t$ (allowed). Linearizing $q(x) approx kappa (x - x_t)$ near
$x_t$ and testing a stretched coordinate $x - x_t = h^alpha zeta$ turns $h^2 psi'' + q psi = 0$
into
$ h^(2 - 2 alpha) psi''(zeta) + kappa h^alpha zeta psi(zeta) + dots.c = 0. $
Dominant balance (@am15-u3-def-distinguished) equates the two exponents $2 - 2 alpha = alpha$,
forcing $alpha = 2/3$---matching @am15-u6-def-diagnostic identically. Choosing the sign and
scale $z = -kappa^(1/3) (x - x_t)/h^(2/3)$ eliminates all parameters at leading order.

#example("Exact linear turning-point model")[
  For the linear potential $q(x) = kappa (x - x_t)$ ($kappa > 0$), substituting
  $z = -kappa^(1/3)(x - x_t)/h^(2/3)$ gives $d^2/(d x^2) = kappa^(2/3) h^(-4/3) d^2/(d z^2)$ and
  $q(x) = -kappa^(2/3) h^(2/3) z$. Dividing out the common factor $kappa^(2/3) h^(2/3)$ yields
  $ psi''(z) - z psi(z) = 0 $
  *exactly*, with no neglected terms. Its general solution is a linear combination of $op("Ai")(z)$
  and $op("Bi")(z)$, which stay smooth and finite right through $z = 0$ ($x = x_t$).

  The Airy asymptotics below follow from NIST DLMF [6, #("\u{00A7}")9.7]. The decaying $op("Ai")$
  asymptotic can be derived by steepest descent as in @am15-u2-thm-steepest; the oscillatory
  asymptotic comes from the pair of contributing saddles. For $z, s -> +infinity$,
  $
    op("Ai")(z) &= frac(1, 2 sqrt(pi)) z^(-1/4) exp(-2/3 z^(3/2)) (1 + O(z^(-3/2))), \
    op("Ai")(-s) &= frac(1, sqrt(pi)) s^(-1/4) (sin(2/3 s^(3/2) + pi/4) + O(s^(-3/2))).
  $
  Meanwhile, the companion growing solution has
  $
    op("Bi")(z) &= frac(1, sqrt(pi)) z^(-1/4) exp(2/3 z^(3/2)) (1 + O(z^(-3/2))), \
    op("Bi")(-s) &= frac(1, sqrt(pi)) s^(-1/4) (cos(2/3 s^(3/2) + pi/4) + O(s^(-3/2))).
  $
  On the oscillatory side the additive error inside each bracket remains meaningful at zeros
  of the leading sine or cosine, where ratio equivalence would not apply.
] <am15-u6-ex-airy>

#recall("Overlap matching across scales")[
  As in @am15-u4-def-overlap, matching an inner Airy solution (valid for $z = O(1)$, i.e.,
  $|x - x_t| = O(h^(2/3))$) to an outer WKB solution (valid away from the turning point) requires
  an intermediate overlap window where $|z| -> +infinity$ and $delta := |x - x_t| -> 0$ simultaneously.
  When the potential is linearized ($q(x) approx kappa(x - x_t)$), keeping the neglected quadratic phase
  error $O(delta^(5/2)/h)$ at $o(1)$ restricts the heuristic match to the narrower subinterval
  $h^(2/3) lt.double delta lt.double h^(2/5)$; retaining the full nonlinear phase via the Liouville--Green
  variable extends the uniform Airy approximation across the entire local window $h^(2/3) lt.double delta lt.double 1$.
]

Check how the variables align in the linearized overlap $h^(2/3) lt.double delta lt.double h^(2/5)$ (writing
$delta = x - x_t > 0$ on the allowed side, so $s = -z = kappa^(1/3) delta / h^(2/3) -> +infinity$ while
$delta^(5/2) / h -> 0$)! Because $q(x) = kappa delta + O(delta^2)$, approximating the WKB phase integral by the
linearized Airy phase gives
$
  1/h integral_(x_t)^x sqrt(q(u)) dif u = 1/h integral_(x_t)^x sqrt(kappa (u - x_t)) dif u + O(delta^(5/2)/h) = 2/3 s^(3/2) + o(1),
$
whereas larger $delta$ inside $h^(2/3) lt.double delta lt.double 1$---for instance $q(x) = delta + delta^2$ at
$delta = h^(1/3)$, where the phase difference is $delta^(5/2)/(5 h) + O(delta^(7/2)/h) = h^(-1/6)/5 + O(h^(1/6)) -> +infinity$---cannot
replace the full phase by its linearization inside $sin$ or $cos$. Simultaneously,
$
  s^(-1/4) = kappa^(-1/12) h^(1/6) delta^(-1/4) = kappa^(1/6) h^(1/6) q(x)^(-1/4) (1 + O(delta)),
$
with the exact same power factor $kappa^(1/6) h^(1/6) |q(x)|^(-1/4)$ multiplying $z^(-1/4)$ on
the forbidden side $x < x_t$! Comparing the prefactors $1/(2 sqrt(pi))$ on $z -> +infinity$ and
$1/sqrt(pi)$ on $s -> +infinity$ in @am15-u6-ex-airy immediately produces the famous factor of
$2$ and phase shift $pi/4$.

*Matching strategy.* Near a smooth simple zero $q(x_t) = 0$ with $q'(x_t) > 0$, the Liouville--Green
transformation maps $h^2 psi'' + q psi = 0$ onto a perturbed Airy equation whose leading solution
matches $op("Ai")(z)$ and $op("Bi")(z)$ uniformly across $x_t$. Matching the large-$|z|$ Airy
expansions in the overlap zone $h^(2/3) lt.double |x - x_t| lt.double 1$ then links each forbidden
branch to its oscillatory continuation.

#theorem("Airy connection at a simple turning point")[
  Let $q$ be real-valued and smooth on a neighborhood $[x_t - r, x_t + r]$ ($r > 0$), with a unique simple zero there ($q(x_t) = 0$, $q'(x_t) > 0$), so that $q < 0$ on $[x_t - r, x_t)$ and $q > 0$ on $(x_t, x_t + r]$:
  $
    {x in [x_t - r, x_t + r] | q(x) = 0} = {x_t} quad "and" quad q'(x_t) > 0.
  $
  Choose the Airy-type solution that is recessive (matches the decaying WKB branch) on the
  forbidden side in a fixed one-sided neighborhood. Its continuation into the allowed side
  has the following leading form in the local overlap $h^(2/3) lt.double |x - x_t| lt.double 1$:
  $
    C |q(x)|^(-1/4) exp(-1/h integral_x^(x_t) sqrt(-q(s)) dif s) <-> 2 C q(x)^(-1/4) sin(1/h integral_(x_t)^x sqrt(q(s)) dif s + pi/4).
  $
  Here $C$ is the normalization of the decaying branch, the error on the forbidden side is
  relative, and on the allowed side it is additive inside the sine bracket. The factor $2$ and
  phase shift $pi/4$ come from $op("Ai")(z)$; this formula does not treat coalescing turning points.
] <am15-u6-thm-connection>

#proof-sketch[
  In the exact linear model $q(x) = kappa(x - x_t)$ (@am15-u6-ex-airy), choosing $psi = C_0 op("Ai")(z)$
  and substituting $z = -kappa^(1/3)(x - x_t)/h^(2/3)$ gives
  $
    2/3 z^(3/2) = 1/h integral_x^(x_t) sqrt(-q(s)) dif s quad (x < x_t), \
    2/3 (-z)^(3/2) = 1/h integral_(x_t)^x sqrt(q(s)) dif s quad (x > x_t).
  $
  The ratio of Airy prefactors $1/sqrt(pi)$ and $1/(2 sqrt(pi))$ is $2$. With
  $C = C_0 kappa^(1/6) h^(1/6)/(2 sqrt(pi))$, the two Airy asymptotics give the leading
  connection shown above. For general smooth $q$ with $q'(x_t) != 0$, defining the
  $h$-independent Liouville--Green coordinate $t(x)$ directly through the *exact* phase integral
  ($2/3 (-t)^(3/2) = integral_(x_t)^x sqrt(q(s)) dif s$ for $x > x_t$ and
  $2/3 t^(3/2) = integral_x^(x_t) sqrt(-q(s)) dif s$ for $x < x_t$) avoids the
  $O(delta^(5/2)/h)$ linearization error and transforms $h^2 psi'' + q psi = 0$ (after
  eliminating the first derivative via $W = |t'(x)|^(1/2) psi$) into
  $h^2 (dif^2 W)/(dif t^2) = (t + h^2 r(t)) W$ with smooth $h$-independent $r(t)$---equivalently,
  in the rescaled Airy variable $zeta = h^(-2/3) t$, into
   $(dif^2 W)/(dif zeta^2) = (zeta + h^(4/3) r(h^(2/3) zeta)) W$. The small coefficient
  perturbation alone does not control the growing and decaying branches on the expanding
  rescaled interval. The uniform, Airy-weighted error bounds used to make the connection
  are supplied by the Liouville--Green theorem; see Olver [4, Ch. 11] and NIST DLMF
  [6, #("\u{00A7}")#("\u{00A7}")2.8(iii), 9.7].
]

#remark("The one-way trap of connection formulas")[
  The exact two-dimensional solution map is reversible, but its leading approximations are
  not equally stable in both directions. On a fixed allowed interval separated from the turning
  point, the recessive Airy branch yields $2 C q^(-1/4)(sin(dots.c + pi/4) + O(h))$.
  Do not use that $O(h)$ error throughout a moving overlap: even in the linear model the Airy
  correction has order $h / |x - x_t|^(3/2)$ inside the sine bracket.

  Going backward, an $O(h)$ uncertainty in the oscillatory data can introduce an $O(h)$
  coefficient of the growing Airy branch. At fixed forbidden $x$ it then exponentially
  overwhelms an order-one coefficient of the decaying branch. Leading allowed-side phase data
  thus cannot certify decay on the forbidden side.
] <am15-u6-rem-one-way>

The second independent Airy function $op("Bi")(z)$ governs the connection of the growing
forbidden branch (remembering from @am15-u6-ex-airy that its asymptotic coefficients satisfy
$1/sqrt(pi)$ on both sides, so no factor of $2$ appears). Unlike the decaying branch, however,
knowing only the leading growing exponential on the forbidden side never determines the
oscillatory continuation uniquely.

#theorem("Growing Airy connection")[
  Under the simple-turning-point hypotheses and overlap ranges of @am15-u6-thm-connection,
  the $op("Bi")$-type member of the Airy-normalized basis connects the growing forbidden
  exponential to the leading allowed-side cosine:
  $
    C |q(x)|^(-1/4) exp(1/h integral_x^(x_t) sqrt(-q(s)) dif s)
    quad attach(<->, t: op("Bi") " type") quad
    C q(x)^(-1/4) cos(1/h integral_(x_t)^x sqrt(q(s)) dif s + pi/4).
  $
  The growing coefficient can be read from the leading cosine coefficient on the allowed side,
  where both basis functions have comparable amplitudes. In the other direction, the leading
  forbidden growing exponential does not fix the allowed wave: an arbitrary decaying component
  is invisible to that asymptotic but contributes at the same algebraic order on the allowed side.
] <am15-u6-thm-growing-connection>

#proof-sketch[
  The Liouville--Green reduction gives the $op("Bi")$-type solution. In the Airy model, its
  large-$|z|$ prefactors on both sides equal $1/sqrt(pi)$, yielding ratio $1$ and phase
  $cos(2 s^(3/2)/3 + pi/4)$. To see why forbidden growth alone does not identify the allowed wave,
  consider in the exact linear turning-point model (@am15-u6-ex-airy) the one-parameter family
  $ psi_a (z) = C_0 (op("Bi")(z) + a op("Ai")(z)) quad (a in RR "fixed"). $
  As $z -> +infinity$, $op("Ai")(z)$ is exponentially smaller than $op("Bi")(z)$, so every member
  of this family shares the identical leading growing asymptotic
  $C |q(x)|^(-1/4) exp(h^(-1) integral_x^(x_t) sqrt(-q(s)) dif s)$. Yet on the allowed side
  $s = -z -> +infinity$, both Airy functions share the same algebraic amplitude $s^(-1/4)$, so
  setting $theta(x) := h^(-1) integral_(x_t)^x sqrt(q(s)) dif s$ yields
  $
    psi_a (x) = C q(x)^(-1/4) (cos(theta(x) + pi/4) + a sin(theta(x) + pi/4) + o(1)),
  $
  introducing an $O(1)$ visible sine term governed by the unseen subdominant parameter $a$.
]

== Bound states and Bohr--Sommerfeld quantization <am15-u6-sec-quantization>

In the one-dimensional stationary Schr#("\u{00F6}")dinger equation $-h^2 psi'' + V(x) psi = E psi$, putting
$q(x) = E - V(x)$ places the equation directly in the form $h^2 psi'' + q(x) psi = 0$. Suppose a
smooth potential well $V(x)$ traps a particle at energy $E$ between two simple turning points
$x_-(E) < x_+(E)$: the region $x_- < x < x_+$ is classically allowed ($E > V$), while
$(-infinity, x_-)$ and $(x_+, +infinity)$ are forbidden ($E < V$). Requiring $psi(x) -> 0$ as
$|x| -> +infinity$ selects the decaying exponential branch on *both* outer sides---and forcing
both connections to agree inside $(x_-, x_+)$ restricts $E$ to discrete eigenvalues.

#example("Two-turning-point phase matching")[
  On the left forbidden side $x < x_-$, decay as $x -> -infinity$ requires the decaying branch
  $C_- |q|^(-1/4) exp(-h^(-1) integral_x^(x_-) sqrt(-q) dif s)$. By @am15-u6-thm-connection,
  crossing $x_-$ produces inside $(x_-, x_+)$
  $ psi(x) approx 2 C_- q(x)^(-1/4) sin(theta_-(x) + pi/4), quad theta_-(x) := 1/h integral_(x_-)^x sqrt(q(s)) dif s. $
  On the right forbidden side $x > x_+$, decay as $x -> +infinity$ selects
  $C_+ |q|^(-1/4) exp(-h^(-1) integral_(x_+)^x sqrt(-q) dif s)$. Applying @am15-u6-thm-connection
  with orientation reversed ($tilde(x) = -x$, since $q'(x_+) < 0$) produces inside $(x_-, x_+)$
  $ psi(x) approx 2 C_+ q(x)^(-1/4) sin(theta_+(x) + pi/4), quad theta_+(x) := 1/h integral_x^(x_+) sqrt(q(s)) dif s. $
  Notice that $theta_-(x) + theta_+(x) = h^(-1) I(E)$, where $I(E) := integral_(x_-)^(x_+) sqrt(q(s)) dif s$
  is the total action integral across the well. Rewriting
  $
    sin(theta_+(x) + pi/4) = sin(I(E)/h + pi/2 - (theta_-(x) + pi/4)),
  $
  the two *leading* oscillatory waves are proportional precisely if
  $I(E)/h + pi/2 = (n + 1) pi$ for an integer $n >= 0$ (with $C_+ = (-1)^n C_-$), giving the formal rule
  $
    integral_(x_-)^(x_+) sqrt(E - V(s)) dif s = pi h (n + 1/2).
  $
] <am15-u6-ex-quantization>

Notice why applying @am15-u6-thm-connection from *both* decaying tails avoids the one-way trap of
@am15-u6-rem-one-way: neither side starts from an oscillatory guess; both start from the purely
decaying branch on the forbidden axis and meet in the oscillatory interior!

#theorem("Bohr-Sommerfeld quantization")[
  Let $V in C^infinity(RR; RR)$ be fixed, with $V(x) -> +infinity$ as $|x| -> infinity$, and
  let $E_n(h)$ be the eigenvalues of $-h^2 d^2/(d x^2) + V$ on $L^2(RR)$, numbered increasingly
  from $n = 0$. Fix a compact energy interval $J$ such that, in an open neighborhood of $J$,
  every energy $E$ has exactly two turning points, with
  $
    {x | V(x) < E} = (x_-(E), x_+(E)), quad {x | V(x) = E} = {x_-(E), x_+(E)}, \
    V'(x_-(E)) < 0 < V'(x_+(E)).
  $
  Uniformly for eigenvalues $E_n(h) in J$ as $h -> 0^+$, the regular-energy quantization law is
  $
    integral_(x_-(E_n))^(x_+(E_n)) sqrt(E_n - V(x)) dif x = pi h (n + 1/2) + O(h^2).
  $
] <am15-u6-thm-bohr-sommerfeld>

#proof-sketch[
  At a fixed point in each forbidden region, the real decaying tail can be chosen positive,
  with derivative directed toward the well. This follows from convexity and decay for
  $h^2 psi'' = (V - E) psi$ with $V - E > 0$. The local recessive Airy branch has the same
  signs there; the growing branch has the opposite derivative sign. Positivity and the
  derivative sign bound the absolute growing coefficient, relative to the recessive one,
  by a constant times the exponentially small ratio of their amplitudes at that point.
  The local connection therefore controls the decaying tail without needing WKB asymptotics at infinity.

  The uniform Liouville--Green estimates for the normalized left and right solutions and
  their derivatives give the normalized Wronskian $sin(I(E)/h + pi/2) + O(h)$, up to sign.
  Its vanishing imposes the quantization phase up to $O(h)$. Tracking the Airy phases from
  their zero-free forbidden sides and applying Sturm oscillation identifies the integer with
  the eigenfunction node count $n$. For the Wronskian argument with quantitative tail
  hypotheses, see D. R. Yafaev, #link("https://arxiv.org/abs/1009.1378")[Theorem 4.1].
]

The $1/2$ in @am15-u6-thm-bohr-sommerfeld comes from two $pi/4$ turning-point shifts. The theorem
does not apply at the well bottom, where both turning points can merge as $h -> 0^+$ for fixed $n$.
For instance, in $V(x) = x^(2 m)$, rescaling $x = h^(1/(m+1)) u$ gives
$ E_n(h) = h^(2 m/(m+1)) e_n, $
where $e_n$ is the corresponding eigenvalue for $h = 1$. The same substitution gives at $n = 0$
$ I(E_0(h))/h = 2 e_0^((m+1)/(2 m)) integral_0^1 sqrt(1 - s^(2 m)) dif s. $
This constant tends to $pi$, not $pi/2$, as $m -> infinity$. Indeed, the ground energy
$e_0$ tends to the first Dirichlet eigenvalue $pi^2/4$ on $[-1, 1]$: the normalized Dirichlet
cosine extended by zero gives the upper bound in the limit, and bounded kinetic energy
with vanishing mass outside $[-1 - d, 1 + d]$ for every $d > 0$ gives a normalized
limit supported on $[-1, 1]$ and the matching lower bound. The integral tends to $1$ by
dominated convergence. For any sufficiently large fixed $m$, this contradicts extending
the $O(h^2)$ action law to the ground state, despite the turning points being simple at each $h > 0$.

#example("Quantizing the harmonic oscillator")[
  For the quadratic potential $V(x) = x^2$ and energy $E > 0$, the turning points are
  $x_plus.minus = plus.minus sqrt(E)$. Evaluating the action integral by substituting $x = sqrt(E) sin phi$
  ($-pi/2 <= phi <= pi/2$) gives
  $
    integral_(-sqrt(E))^sqrt(E) sqrt(E - x^2) dif x = E integral_(-pi/2)^(pi/2) cos^2 phi dif phi = (pi E)/2.
  $
  Setting $(pi E_n)/2 = pi h (n + 1/2)$ predicts $E_n = h (2 n + 1)$ for $n = 0, 1, 2, dots.c$,
  which for this quadratic potential happens to reproduce the *exact* eigenvalues of the
  quantum harmonic oscillator.
] <am15-u6-ex-harmonic>

#remark("Exact model, asymptotic theorem, and formal ansatz")[
  Keep three distinct logical statuses clearly separated throughout WKB analysis. First, the
  linear-potential Airy equation (@am15-u6-ex-airy) is an *exact* change of variables. Second,
  the large-$|z|$ Airy formulas and the uniform Liouville--Green turning-point reduction are
  *cited theorems* from Olver [4, Ch. 11] and NIST DLMF [6]. Third, the variable-coefficient
  WKB eikonal and transport formulas (@am15-u6-def-wkb) are *formal coefficient matching*; away
  from zeros of $q$ they predict the local oscillation or exponential rate, while turning-point
  connection relies on the cited Liouville--Green framework rather than a proof supplied here.
] <am15-u6-rem-rigor>

Returning to the opening questions, WKB theory solves the short-wavelength collapse of regular
expansions by placing the fast $O(h^(-1))$ phase inside an exponential controlled by the
eikonal and transport equations. Wherever $h |q'| slash |q|^(3/2) lt.double 1$ fails at a simple zero,
an $O(h^(2/3))$ Airy layer smooths out the $|q|^(-1/4)$ divergence and fixes the universal
factor $2$ and phase shift $pi/4$ that quantize global bound states.

#key-idea[
  The eikonal equation $(S')^2 = q$ sets the rapid WKB phase, and transport conserves $A^2 |S'|$.
  Wherever the slow-variation diagnostic $h |q'| slash |q|^(3/2)$ reaches order one at a simple turning
  point, an Airy layer of width $h^(2/3)$ bridges the forbidden and allowed zones, fixing the
  factor $2$ and $pi/4$ phase shift behind Bohr--Sommerfeld quantization.
]

#remark("Divergent WKB series and Borel\u{2013}\u{00C9}calle resurgence")[
  WKB and singular-perturbation series can diverge factorially, independently of any chosen truncation. #note-ref(<p15-note-borel-resurgence>, [Part XV Extended Note 1]) discusses how singularities of a Borel transform can encode Stokes jumps and non-perturbative exponential terms.
]

== Exercises <am15-u6-sec-exercises>

#exercise("Derive the transport equation")[
  Substitute $psi=A e^(i S/h)$ into $h^2 psi''+q psi=0$, collect powers through order $h$, and
  derive $S'^2=q$ and $(A^2 S')'=0$. State where the real-valued oscillatory solution applies.
] <am15-u6-exer-transport>

#exercise("Turning-point scaling")[
  For $h^2 psi''+kappa (x-x_t) psi=0$ with $kappa>0$, verify the exponent $2/3$ in the stretched
  coordinate and show directly that $z=-kappa^(1/3) (x-x_t)/h^(2/3)$ gives $psi''(z)-z psi(z)=0$.
] <am15-u6-exer-scaling>

#exercise("Connection factor")[
  Use the two stated Airy asymptotics to explain why the oscillatory amplitude is twice the decaying
  exponential amplitude in the connection formula. Why would the growing forbidden branch require a
  separate connection statement?
] <am15-u6-exer-factor>

#exercise("Regime limits")[
  For $q(x)=x$ and $h lt.double 1$, estimate where $h |q'| slash |q|^(3/2)$ ceases to be small. Compare
  the scale with the Airy coordinate, and explain why the outer WKB expression cannot be used
  uniformly through $x=0$.
] <am15-u6-exer-regime>

#reference-note[
  The WKB ansatz and its phase/amplitude interpretation are treated in Bender and Orszag [1,
  Chapter 10, "WKB Theory"]. The turning-point connection and Airy asymptotics are cited from
  Olver [4, Ch. 11, "Differential Equations with a Parameter: Simple Poles and Other Transition
  Points"] and NIST DLMF [6, #("\u{00A7}")#("\u{00A7}")2.8(iii), 9.7]. The general variable-coefficient turning-point
  connection and Bohr--Sommerfeld remainder are cited results, not proofs supplied in this chapter.
]

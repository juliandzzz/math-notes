#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/tables.typ": guide-table
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note

#let reading-guide(rows) = guide-table(
  rows,
  columns: (1.05fr, 2.05fr, 1.2fr),
  header: ([*Topic*], [*Primary reference*], [*In these notes*]),
  size: 9pt,
  inset: 4.5pt,
  ragged: true,
)

= Schwartz Functions, Distributions, and Sobolev Spaces <cha-c06>

Classical calculus and @cha-c05's Fourier integral leave outside their scope many of the
most basic objects in analysis and PDE. A unit step function $H(x)$ (zero for $x < 0$,
one for $x > 0$) has classical derivative $0$ at every $x != 0$, missing the jump at $0$
completely; similarly, $u(x) = |x|$ has a corner at $0$ where no classical derivative
exists. At the same time, an idealized point mass at $0$, constant functions $1$,
polynomials, and plane waves $e^(2 pi i x dot xi_0)$ fail both $L^1 (RR^n)$ and
$L^2 (RR^n)$ integrability.

How do we differentiate functions with jumps or corners and take Fourier transforms of
point masses and polynomials while preserving algebraic laws? Instead of evaluating a
function pointwise at $x$, we test how it pairs by integration against smooth, rapidly
decaying probe functions $phi in S(RR^n)$. Because $S(RR^n)$ is closed under
differentiation, polynomial multiplication, and the Fourier transform, every one of those
operations moves onto the test function $phi$ by duality---producing tempered distributions
$S'(RR^n)$ and frequency-weighted Sobolev regularity spaces $H^s (RR^n)$.

#prerequisites[
  - *Formal Part VII Core:* Schwartz space $S(RR^n)$, seminorms $p_(alpha, beta)$,
    invariance under differentiation and the Fourier transform
    (@cha-c05-prop-schwartz-invariance), density of $S(RR^n)$ in $L^2 (RR^n)$
    (#link(<cha-c05-l2-density>, [the $L^2$ smooth-density theorem of Chapter 5])), Fourier inversion (@cha-c05-thm-inversion), and Plancherel's
    theorem on $L^2 (RR^n)$ (@cha-c05-thm-plancherel-l2) from @cha-c05.
  - *Formal Part VI Core:* Complex $L^p$ spaces and H#("\u{00F6}")lder's inequality from
    #part-ref(<ra-u07-def-lp>, [Part VI, Chapter 9]) and #part-ref(<ra-u07-thm-holder>,
    [H#("\u{00F6}")lder's inequality]); dominated convergence, Tonelli's theorem, and Fubini's
    theorem from #part-ref(<ra-u06-thm-dct>, [Part VI, Chapter 7]), and integration by
    parts from #part-ref(<ra-u04-thm-integration-by-parts>, [Part VI, Chapter 4]).
  - *Informal intuition (for motivation only):* Unit impulses, voltage steps, and
    high-frequency damping motivate distributions and Sobolev spaces without entering
    Core proofs.
]

#reading-guide((
  ([Schwartz space and tempered distributions], [Stroock, MIT RES.18-015, lectures 13--14; Melrose, MIT 18.155, #("\u{00A7}")#("\u{00A7}")6--7], [@cha-c06-sec-distributions]),
  ([Distributional derivatives and Fourier duality], [Stroock, lectures 14--16; Melrose, #("\u{00A7}")#("\u{00A7}")7, 9], [@cha-c06-sec-dist-ops]),
  ([Sobolev spaces, embedding, and Fourier multipliers], [Stroock, lecture 16; Melrose, #("\u{00A7}")#("\u{00A7}")9--11], [@cha-c06-sec-sobolev]),
))

== Test Functions, Continuity, and Tempered Distributions <cha-c06-sec-distributions>

To shift operations like differentiation and Fourier transformation off a rough object
and onto a smooth probe, the probe space must stay invariant under every operation we
plan to dualize.

#recall("Schwartz space and its seminorms")[
  By @cha-c05-def-schwartz and @cha-c05-prop-schwartz-invariance, $S(RR^n)$ consists of
  smooth functions $phi$ for which all seminorms $p_(alpha, beta)(phi) = sup_x |x^alpha partial^beta phi(x)|$
  are finite. Every $phi in S(RR^n)$ decays faster than $(1 + |x|^2)^(-m)$ for every $m$,
  and $phi |-> hat(phi)$ maps $S(RR^n)$ continuously to $S(RR^n)$.
]

Rather than probing at a point $x$, a generalized function assigns a complex number
$T(phi)$ (often written $lr(chevron.l T, phi chevron.r)$) to each test probe $phi in S(RR^n)$,
continuously with respect to the seminorms $p_(alpha, beta)$.

#definition("Tempered distribution")[
  A *tempered distribution* on $RR^n$ is a $CC$-linear functional $T : S(RR^n) -> CC$
  that is continuous in the Schwartz seminorm topology:
  $
    exists C >= 0, exists N in NN, &forall phi in S(RR^n), \
    &|T(phi)| <= C sum_(|alpha| + |beta| <= N) p_(alpha, beta) (phi).
  $
  Equivalently (sequential continuity), for every sequence $(phi_k)$ in $S(RR^n)$,
  $
    &(forall alpha, beta in NN^n, lim_(k -> infinity) p_(alpha, beta) (phi_k) = 0) \
    &quad ==> lim_(k -> infinity) T(phi_k) = 0.
  $
  The space of tempered distributions is denoted $S'(RR^n)$.
] <cha-c06-def-tempered>

#remark("Distributions as an analytic functor of points")[
  Passing from pointwise values $f(x)$ to the pairing functional $phi |-> lr(chevron.l T, phi chevron.r)$ on $S(RR^n)$ is analysis's earliest instance of Grothendieck's *functor-of-points* philosophy: an object that is too rough to evaluate at points is determined instead by how it pairs with a class of well-behaved test probes, in direct parallel with the Yoneda embedding (#part-ref(<co2-unit-yoneda>, [Part II Chapter 3])), schemes as sheaves on affine rings (#part-ref(<ag-unit-schemes>, [Part X Chapter 7])), and condensed spaces as sheaves on profinite test spaces (#note-ref(<p5-note-condensed>, [Part V's Extended Note on condensed mathematics])).
] <cha-c06-rem-functor-of-points>

Check @cha-c06-def-tempered on two broad families of examples: classical functions
(showing when ordinary integrals produce tempered distributions and when rapid growth
breaks the definition) and singular objects such as the Dirac delta.

#example([Regular tempered distributions from $L^p$ and polynomial growth])[
  + *Every $L^p$ function ($1 <= p <= infinity$):* For $f in L^p (RR^n)$, define
    $ T_f (phi) = integral_(RR^n) f(x) phi(x) dif x quad (phi in S(RR^n)). $
    Let $q$ be the conjugate exponent ($1 / p + 1 / q = 1$). By
    #part-ref(<ra-u07-thm-holder>, [H#("\u{00F6}")lder's inequality]),
    $|T_f (phi)| <= norm(f)_p norm(phi)_q$. As in @cha-c05-prop-schwartz-invariance,
    $|(1 + |x|^2)^n phi(x)|$ is bounded by a finite sum of $p_(alpha, 0) (phi)$ seminorms,
    so
    $ norm(phi)_q <= norm((1 + |x|^2)^(-n))_q dot C_n sum_(|alpha| <= 2 n) p_(alpha, 0) (phi), $
    establishing the finite seminorm bound of @cha-c06-def-tempered. In particular,
    constant functions ($p = infinity$) belong to $S'(RR^n)$.
  + *Polynomially bounded functions:* If $f$ is measurable with
    $|f(x)| <= A (1 + |x|^2)^M$ for some $M >= 0$, then $|f(x) phi(x)|$ is dominated by
    $A (1 + |x|^2)^(-n)$ times $(1 + |x|^2)^(M + n) |phi(x)|$, so $T_f (phi) = integral f phi$
    is well-defined and satisfies @cha-c06-def-tempered with, for example, $N = 2 ceil(M) + 2 n$.
] <cha-c06-ex-regular-dist>

#example("The Dirac delta and a non-tempered exponential")[
  + *Point evaluation (Dirac delta):* Fix $a in RR^n$ and define
    $ delta_a (phi) = phi(a) quad (phi in S(RR^n)). $
    Clearly $|delta_a (phi)| <= sup_x |phi(x)| = p_(0, 0) (phi)$, so $delta_a in S'(RR^n)$
    with $C = 1, N = 0$. For instance, testing $delta_0$ on $phi(x) = (|x|^2 + 3) e^(-|x|^2)$
    gives $delta_0 (phi) = 3$. Yet $delta_a$ is *not* of the form $T_f$ for any locally
    integrable function $f$: if $integral f(x) phi(x) dif x = phi(a)$ for all
    $phi in S(RR^n)$, testing against $phi in C_c^infinity (RR^n without {a})$ forces
    $f = 0$ almost everywhere on $RR^n without {a}$ (hence almost everywhere on $RR^n$),
    yielding $T_f (phi) = 0$ for all $phi$ and contradicting $delta_a (e^(-|x|^2)) = e^(-|a|^2) != 0$.
  + *An exponential that is not tempered:* Let $g(x) = e^(|x|^2)$ and choose a nonnegative
    $chi in C_c^infinity (RR^n)$ equal to $1$ near the origin. The test functions
    $phi_R (x) = chi(x / R) e^(-|x|^2)$ converge to $e^(-|x|^2)$ in $S(RR^n)$ as $R -> infinity$,
    since each seminorm of the difference is bounded by Gaussian tails times polynomials.
    But $integral_(RR^n) g(x) phi_R (x) dif x = R^n integral_(RR^n) chi(x) dif x -> infinity$.
    Thus the distribution given by $g$ on compactly supported test functions cannot extend
    continuously to $S(RR^n)$.
] <cha-c06-ex-delta-nontempered>

== Weak Derivatives and the Distributional Fourier Transform <cha-c06-sec-dist-ops>

If $f$ is $C^1$ with polynomially bounded $f$ and $partial_j f$, integrating by parts on
$[-R, R]^n$ and letting $R -> infinity$ kills all boundary terms because
$phi in S(RR^n)$ decays faster than any inverse polynomial:
$ integral_(RR^n) (partial_j f)(x) phi(x) dif x = -integral_(RR^n) f(x) (partial_j phi)(x) dif x. $
Taking this identity as a *definition* allows us to differentiate every tempered
distribution indefinitely---even functions with jumps, corners, or point singularities.

#definition("Distributional derivative and polynomial multiplication")[
  Let $T in S'(RR^n)$.
  + For each $1 <= j <= n$, the *distributional partial derivative* $partial_j T in S'(RR^n)$
    is defined by
    $ (partial_j T)(phi) = -T(partial_j phi) quad (phi in S(RR^n)). $
    For any multi-index $alpha in NN^n$, iterating gives
    $(partial^alpha T)(phi) = (-1)^(|alpha|) T(partial^alpha phi)$.
  + For any coordinate variable $x_j$ (and hence any polynomial $P(x)$), multiplication
    by $x_j$ is defined by $(x_j T)(phi) = T(x_j phi)$.
] <cha-c06-def-dist-ops>

If $|T(phi)| <= C sum_(|alpha| + |beta| <= N) p_(alpha, beta)(phi)$, then
 $
   |(partial_j T)(phi)| &= |T(partial_j phi)| <= C sum_(|alpha| + |beta| <= N + 1) p_(alpha, beta)(phi), \
   |(x_j T)(phi)| &= |T(x_j phi)| <= (N + 1) C sum_(|alpha| + |beta| <= N + 1) p_(alpha, beta)(phi),
 $
 where the second estimate follows by Leibniz's rule: the derivative of $x_j$ contributes
 a term with coefficient $beta_j <= N$. Thus both $partial_j T$ and $x_j T$ belong
 to $S'(RR^n)$. Let us evaluate concrete
test-function pairings on three benchmark distributions in $1$D.

#example([Weak derivatives of the Heaviside step, $|x|$, and $x delta'_0$])[
  + *Heaviside step function:* Let $H(x) = 1$ for $x > 0$ and $0$ for $x <= 0$. Since
    $H in L^infinity (RR)$, $T_H in S'(RR)$. For any $phi in S(RR)$, integration by parts
    uses $lim_(R -> infinity) phi(R) = 0$:
    $ (H')(phi) = -T_H (phi') = -integral_0^infinity phi'(x) dif x = -(0 - phi(0)) = phi(0) = delta_0 (phi). $
    Thus $H' = delta_0$ in $S'(RR)$: a unit jump discontinuity differentiates to a unit
    point mass.
  + *Weak derivative of $|x|$:* Let $u(x) = |x|$ on $RR$, which is continuous and
    polynomially bounded ($u in S'(RR)$) yet fails to be classically differentiable at $0$.
    Splitting at $0$ and integrating by parts on $(-infinity, 0)$ and $(0, infinity)$ gives
    $
      (u')(phi)
      &= -integral_(-infinity)^0 (-x) phi'(x) dif x - integral_0^infinity x phi'(x) dif x \
      &= [ x phi(x) ]_(-infinity)^0 - integral_(-infinity)^0 phi(x) dif x
         - [ x phi(x) ]_0^infinity + integral_0^infinity phi(x) dif x \
      &= integral_(-infinity)^infinity op("sgn")(x) phi(x) dif x,
    $
    where $op("sgn")(x) = -1$ for $x < 0$ and $+1$ for $x > 0$. Notice that the boundary
    terms at $0$ vanish ($0 dot phi(0) = 0$); thus the weak derivative of $|x|$ is
    $op("sgn") in L^infinity (RR)$, with no Dirac mass because $|x|$ is continuous at $0$.
    Differentiating once more using $op("sgn")(x) = 2 H(x) - 1$ gives $u'' = 2 delta_0$.
  + *Multiplying a distribution by $x$:* For $delta_0$ and $delta'_0$ on $RR$,
    $(x delta_0)(phi) = delta_0 (x phi) = 0 dot phi(0) = 0$, so $x delta_0 = 0$ in $S'(RR)$,
    whereas $(x delta'_0)(phi) = delta'_0 (x phi) = -delta_0 ((x phi)') = -(phi(0) + 0 dot phi'(0)) = -phi(0)$,
    giving $x delta'_0 = -delta_0$.
] <cha-c06-ex-weak-derivs>

The Fubini pairing identity (@cha-c05-lem-fubini-pairing) showed that
$integral hat(f)(x) phi(x) dif x = integral f(x) hat(phi)(x) dif x$ for all $f in L^1$
and $phi in S(RR^n)$. Taking this pairing as the definition extends the Fourier transform
to all of $S'(RR^n)$.

#definition("Fourier transform by duality")[
  For $T in S'(RR^n)$, its *distributional Fourier transform* $hat(T) in S'(RR^n)$ is
  defined by
  $ hat(T)(phi) = T(hat(phi)) quad (phi in S(RR^n)). $
] <cha-c06-def-dist-ft>

By @cha-c05-prop-schwartz-invariance (3), each seminorm of $hat(phi)$ is controlled by
finitely many seminorms of $phi$, so $T(hat(phi))$ automatically satisfies the continuity
bound of @cha-c06-def-tempered whenever $T in S'(RR^n)$. Moreover, when $T = T_f$ for
$f in L^1 (RR^n)$, @cha-c05-lem-fubini-pairing shows $hat(T_f) = T_(hat(f))$; when
$f in L^2 (RR^n)$, @cha-c05-thm-plancherel-l2 and @cha-c05-lem-fubini-pairing on $S(RR^n)$
likewise show $hat(T_f) = T_(cal(F) f)$. Using @cha-c05-thm-inversion, defining
$caron(T)(phi) = T(caron(phi))$ gives the two-sided inverse of the Fourier transform on
$S'(RR^n)$, since writing $S = hat(T)$ gives $caron(S)(phi) = hat(T)(caron(phi)) = T(cal(F)(caron(phi))) = T(phi)$.

#theorem("Differentiation and multiplication rules")[
  For every $T in S'(RR^n)$ and every $1 <= j <= n$,
  $ hat(partial_j T) = 2 pi i xi_j hat(T) quad "and" quad hat(x_j T) = -1 / (2 pi i) partial_(xi_j) hat(T). $
] <cha-c06-thm-dist-rules>

#proof[
  Let $phi in S(RR^n)$. By @cha-c06-def-dist-ft, @cha-c06-def-dist-ops, and the
  Schwartz derivative-polynomial rules (@cha-c05-prop-schwartz-invariance (2)),
  $
    hat(partial_j T)(phi)
    &= (partial_j T)(hat(phi)) = -T(partial_(x_j) hat(phi)) \
    &= -T(hat(-2 pi i xi_j phi)) = 2 pi i hat(T)(xi_j phi) = (2 pi i xi_j hat(T))(phi).
  $
  For the second identity, @cha-c05-prop-schwartz-invariance (2) gives
  $cal(F)(partial_(xi_j) phi)(x) = 2 pi i x_j hat(phi)(x)$, so
  $x_j hat(phi)(x) = (1 / (2 pi i)) cal(F)(partial_(xi_j) phi)(x)$. Applying @cha-c06-def-dist-ft
  and @cha-c06-def-dist-ops therefore gives
  $
    hat(x_j T)(phi)
    &= (x_j T)(hat(phi)) = T(x_j hat(phi)) = 1 / (2 pi i) T(cal(F)(partial_(xi_j) phi)) \
    &= 1 / (2 pi i) hat(T)(partial_(xi_j) phi) = -1 / (2 pi i) (partial_(xi_j) hat(T))(phi).
  $
]

#example([A point mass contains every frequency equally, and $hat(1) = delta_0$])[
  For every $a in RR^n$ and $phi in S(RR^n)$,
  $ hat(delta_a)(phi) = delta_a (hat(phi)) = hat(phi)(a) = integral_(RR^n) e^(-2 pi i a dot xi) phi(xi) dif xi, $
  so $hat(delta_a) = T_(e^(-2 pi i a dot (dot)))$ in $S'(RR^n)$. In particular, $hat(delta_0) = 1$
  (the constant function $1$). Because $1 in.not L^2 (RR^n)$, $delta_0$ cannot belong to
  $L^2 (RR^n)$. Conversely, for the constant distribution $1 in S'(RR^n)$,
  $ hat(1)(phi) = integral_(RR^n) hat(phi)(x) dif x = integral_(RR^n) hat(phi)(x) e^(2 pi i dot 0 dot x) dif x = phi(0) = delta_0 (phi), $
  by Schwartz Fourier inversion (@cha-c05-thm-inversion) at $0$. Thus $hat(1) = delta_0$.
] <cha-c06-ex-delta-ft>

== Sobolev Spaces and Fourier Multipliers <cha-c06-sec-sobolev>

Plancherel's theorem identifies $L^2 (RR^n)$ with square-integrable frequency data
$hat(u) in L^2 (RR^n)$, and @cha-c06-thm-dist-rules translates differentiation $partial_j$
into multiplication by $2 pi i xi_j$. Weighting the $L^2$ norm of $hat(u)$ by powers of
$(1 + 4 pi^2 |xi|^2)^(1/2)$ therefore builds a continuous scale of Hilbert spaces
measuring smoothness---positive $s$ demanding rapid frequency decay, negative $s$ admitting
rough distributions such as point masses.

#definition("Fourier Sobolev space")[
  For any real number $s in RR$, the *$L^2$-Sobolev space* $H^s (RR^n)$ consists of all
  tempered distributions $u in S'(RR^n)$ whose distributional Fourier transform $hat(u)$
  belongs to $L^1_"loc" (RR^n)$ (meaning $hat(u)$ is represented by a measurable function
  with $integral_K |hat(u)(xi)| dif xi < infinity$ for every compact $K subset RR^n$) and
  makes $(1 + 4 pi^2 |xi|^2)^(s / 2) hat(u)$ square-integrable:
  $
    H^s (RR^n) = \{ u in S'(RR^n) : &hat(u) in L^1_"loc" (RR^n) \
    &"and" (1 + 4 pi^2 |xi|^2)^(s / 2) hat(u) in L^2 (RR^n) \},
  $
  equipped with the norm
  $ norm(u)_(H^s) = (integral_(RR^n) (1 + 4 pi^2 |xi|^2)^s |hat(u)(xi)|^2 dif xi)^(1/2). $
] <cha-c06-def-sobolev>

When $s = k >= 0$ is an integer, the Fourier weight $(1 + 4 pi^2 |xi|^2)^k$ is comparable
to the sum of the squared moduli of the derivative symbols through order $k$, turning
$H^k (RR^n)$ into the space of $L^2$ functions whose distributional derivatives through
order $k$ lie in $L^2$.

#proposition("Characterization of integer Sobolev spaces")[
  + For $s = 0$, $H^0 (RR^n) = L^2 (RR^n)$ with $norm(u)_(H^0) = norm(u)_2$.
  + For $s = 1$, $u in H^1 (RR^n)$ if and only if $u in L^2 (RR^n)$ and every
    distributional derivative $partial_j u$ lies in $L^2 (RR^n)$:
    $
      u in H^1 (RR^n) &<==> u in L^2 (RR^n) \
      &quad "and" forall 1 <= j <= n, partial_j u in L^2 (RR^n),
    $
    with exact norm
    $ norm(u)_(H^1)^2 = norm(u)_2^2 + sum_(j = 1)^n norm(partial_j u)_2^2. $
  + More generally, for any integer $k >= 1$,
    $
      u in H^k (RR^n) &<==> forall alpha in NN^n, \
      &quad (|alpha| <= k ==> partial^alpha u in L^2 (RR^n)).
    $
] <cha-c06-prop-integer-sobolev>

#proof[
  By @cha-c05-thm-plancherel-l2 and @cha-c06-def-dist-ft, $u in S'(RR^n)$ lies in
  $L^2 (RR^n)$ if and only if $hat(u) in L^2 (RR^n)$, with $norm(u)_2 = norm(hat(u))_2$.
  This gives (1). For (2), $1 + 4 pi^2 |xi|^2 = 1 + sum_(j = 1)^n |2 pi i xi_j|^2$, so
  $(1 + 4 pi^2 |xi|^2)^(1/2) hat(u) in L^2$ holds if and only if $hat(u) in L^2$ and
  $2 pi i xi_j hat(u) = hat(partial_j u) in L^2$ for each $j$ (@cha-c06-thm-dist-rules);
  Plancherel equates the $L^2$ norms of the transforms to
  $norm(u)_2^2 + sum_(j=1)^n norm(partial_j u)_2^2$. For (3), the binomial inequalities
  $ c_k (1 + 4 pi^2 |xi|^2)^k <= sum_(|alpha| <= k) |(2 pi i xi)^alpha|^2 <= C_k (1 + 4 pi^2 |xi|^2)^k $
  with $c_k, C_k > 0$ yield the equivalence for arbitrary integers $k >= 1$.
]

#example([Checking $H^1$ membership: a tent function versus a step cutoff])[
  + *Tent function belongs to $H^1 (RR)$:* Let $u(x) = max(1 - |x|, 0)$. Although $u$
    has corners at $-1, 0, 1$ and is not $C^1$, integrating by parts on $(-1, 0)$ and
    $(0, 1)$ gives weak derivative $u' = bold(1)_((-1, 0)) - bold(1)_((0, 1)) in L^2 (RR)$.
    Since $norm(u)_2^2 = 2 / 3$ and $norm(u')_2^2 = 2$, $u in H^1 (RR)$ with
    $norm(u)_(H^1) = sqrt(8 / 3)$.
  + *Step cutoff fails $H^1 (RR)$:* Let $w = bold(1)_((0, 1)) in L^2 (RR)$. Just as for $H$
    in @cha-c06-ex-weak-derivs, integration by parts gives $w' = delta_0 - delta_1$, which
    is not in $L^2 (RR)$ (its Fourier transform $1 - e^(-2 pi i xi)$ is nonzero and periodic).
    Hence $w in H^0 (RR) without H^1 (RR)$.
] <cha-c06-ex-h1-tent>

In dimension $1$, every $H^1 (RR)$ element has a continuous representative, whereas for
$n >= 2$ an $H^1 (RR^n)$ function can blow up at a point. With a smooth cutoff supported
in $|x| < 1/2$ and equal to $1$ near the origin, $(log(1 / |x|))^(1/4)$ gives an example
for $n = 2$, and $|x|^(-alpha)$ does so for $n >= 3$ and $0 < alpha < (n - 2) / 2$.
Why does the Sobolev regularity
needed for continuity grow with dimension $n$? By Cauchy--Schwarz, $u in H^s (RR^n)$
guarantees $hat(u) in L^1 (RR^n)$ whenever $(1 + 4 pi^2 |xi|^2)^(-s / 2) in L^2 (RR^n)$,
i.e., whenever $(1 + 4 pi^2 |xi|^2)^(-s)$ is integrable over $RR^n$. In $n$ dimensions,
high-frequency shells at radius $r$ carry area $r^(n - 1)$, so $r^(n - 1 - 2 s)$ is
integrable at infinity precisely when $2 s > n$, or $s > n / 2$.

#theorem("Sobolev embedding for s > n/2")[
  If $s > n / 2$, then every $u in H^s (RR^n)$ agrees almost everywhere (and as a
  tempered distribution) with a bounded continuous function $tilde(u) in C_b (RR^n)$, and
  there is a constant $C_(s, n) < infinity$ depending only on $s$ and $n$ such that
  $ norm(tilde(u))_infinity <= C_(s, n) norm(u)_(H^s). $
] <cha-c06-thm-sobolev-embedding>

*Proof strategy.* Use the arithmetic--geometric mean inequality to dominate
$(1 + 4 pi^2 |xi|^2)^(-s)$ by a product of $n$ identical one-dimensional weights that
integrate finitely whenever $2 s / n > 1$. Applying Cauchy--Schwarz then puts
$hat(u) in L^1 (RR^n)$, so its inverse Fourier integral defines a bounded continuous
function $tilde(u)$ satisfying the $L^infinity$ estimate, which @cha-c06-def-dist-ft,
Fubini, and mollification identify with $u$.

#proof[
  For every $xi in RR^n$, applying AM--GM to the $n$ positive numbers $1 + 4 pi^2 n xi_j^2$
  ($1 <= j <= n$) gives
  $ 1 + 4 pi^2 |xi|^2 = 1 / n sum_(j = 1)^n (1 + 4 pi^2 n xi_j^2) >= (product_(j = 1)^n (1 + 4 pi^2 n xi_j^2))^(1 / n). $
  Since $s > n / 2 > 0$, raising both sides to $-s$ and applying Tonelli's theorem yields
  $ integral_(RR^n) (1 + 4 pi^2 |xi|^2)^(-s) dif xi <= (integral_(-infinity)^infinity (1 + 4 pi^2 n t^2)^(-s / n) dif t)^n. $
  Because $(1 + 4 pi^2 n t^2)^(-s / n) <= min(1, (4 pi^2 n)^(-s / n) |t|^(-2 s / n))$ and
  $2 s / n > 1$, the one-dimensional integral is finite; denote the $n$th power of its
  value by $C_(s, n)^2 < infinity$.

  Now let $u in H^s (RR^n)$. Applying Cauchy--Schwarz to
  $|hat(u)(xi)| = (1 + 4 pi^2 |xi|^2)^(-s / 2) dot (1 + 4 pi^2 |xi|^2)^(s / 2) |hat(u)(xi)|$
  gives
  $ norm(hat(u))_1 <= C_(s, n) norm(u)_(H^s) < infinity, $
  so $hat(u) in L^1 (RR^n)$. Define $tilde(u) : RR^n -> CC$ by
  $ tilde(u)(x) = integral_(RR^n) hat(u)(xi) e^(2 pi i x dot xi) dif xi. $
  Clearly $|tilde(u)(x)| <= norm(hat(u))_1 <= C_(s, n) norm(u)_(H^s)$, and by dominated
  convergence with dominating function $|hat(u)| in L^1 (RR^n)$, $tilde(u)$ is continuous
  (in fact in $C_0 (RR^n)$ by @cha-c05-thm-riemann-lebesgue applied to $hat(u)(-.)$).

  To verify $tilde(u) = u$, let $psi in S(RR^n)$ and set $eta = caron(psi) in S(RR^n)$, so
  $hat(eta) = psi$ (@cha-c05-thm-inversion). By @cha-c06-def-dist-ft and
  #part-ref(<ra-u06-thm-fubini>, [Fubini's theorem]) (valid since $hat(u), psi in L^1$),
  $
    u(psi) &= u(hat(eta)) = hat(u)(eta) = integral_(RR^n) hat(u)(xi) (integral_(RR^n) psi(x) e^(2 pi i x dot xi) dif x) dif xi \
    &= integral_(RR^n) tilde(u)(x) psi(x) dif x = T_(tilde(u)) (psi).
  $
  Thus $u = T_(tilde(u))$ in $S'(RR^n)$. Since $s > 0$, we also have $u in L^2 (RR^n)$
  (@cha-c06-prop-integer-sobolev), so on any ball $B_R$, $(u - tilde(u)) bold(1)_(B_R) in L^2 (RR^n)$
  integrates to $0$ against every $psi in C_c^infinity (B_R)$; by #link(<cha-c05-l2-density>, [the $L^2$ smooth-density theorem of Chapter 5]),
  $u = tilde(u)$ almost everywhere on $B_R$, and hence almost everywhere on $RR^n$.
]

Differentiating inside $tilde(u)(x) = integral hat(u)(xi) e^(2 pi i x dot xi) dif xi$ extends
@cha-c06-thm-sobolev-embedding to classical derivatives: if $s > n / 2 + k$ ($k in NN$),
then $(1 + |xi|)^k hat(u) in L^1 (RR^n)$, so $u$ has a $C^k_b (RR^n)$ representative.

Finally, because the Fourier transform turns differentiation and convolution into
multiplication on the frequency side, a vast class of constant-coefficient operators
can be studied simply by measuring the size of their frequency symbols.

#definition("Fourier multiplier")[
  Let $m : RR^n -> CC$ be measurable. Whenever $m hat(f) in S'(RR^n)$ for every
  $f in S(RR^n)$ (in particular whenever $m$ has at most polynomial growth, i.e.,
  $exists C >= 0, exists M >= 0$ with $|m(xi)| <= C (1 + |xi|^2)^M$ a.e.), the
  *Fourier multiplier operator* $T_m : S(RR^n) -> S'(RR^n)$ is defined by
  $ T_m f = cal(F)^(-1)(m hat(f)), quad "i.e.," quad hat(T_m f)(xi) = m(xi) hat(f)(xi). $
] <cha-c06-def-multiplier>

#theorem([The $L^2$ multiplier bound])[
  If $m in L^infinity (RR^n)$, then $T_m$ extends uniquely to a bounded linear operator
  on $L^2 (RR^n)$ with
  $ norm(T_m f)_2 <= norm(m)_infinity norm(f)_2. $
] <cha-c06-thm-l2-multiplier>

#proof[
  For every $f in S(RR^n)$, $hat(f) in S(RR^n) subset L^2 (RR^n)$ and $m in L^infinity$,
  so $m hat(f) in L^2 (RR^n)$ and @cha-c05-thm-plancherel-l2 gives
  $ norm(T_m f)_2 = norm(cal(F)^(-1)(m hat(f)))_2 = norm(m hat(f))_2 <= norm(m)_infinity norm(hat(f))_2 = norm(m)_infinity norm(f)_2. $
  Because $S(RR^n)$ is dense in $L^2 (RR^n)$ (#link(<cha-c05-l2-density>, [the $L^2$ smooth-density theorem of Chapter 5])) and $L^2 (RR^n)$ is
  complete, this bounded linear map extends uniquely by continuity to all of $L^2 (RR^n)$
  with operator norm at most $norm(m)_infinity$.
]

#lemma("A basic Sobolev multiplier estimate")[
  Suppose a measurable symbol $m : RR^n -> CC$ satisfies
  $|m(xi)| <= C (1 + 4 pi^2 |xi|^2)^(r / 2)$ almost everywhere for some $r in RR$ and
  $C >= 0$. Then $T_m$ defines a bounded linear operator $H^s (RR^n) -> H^(s - r) (RR^n)$
  for every $s in RR$, with
  $ norm(T_m u)_(H^(s - r)) <= C norm(u)_(H^s). $
] <cha-c06-lem-sobolev-multiplier>

#proof[
  For $u in H^s (RR^n)$, $hat(u)$ is locally integrable and the hypothesis implies
  $ (1 + 4 pi^2 |xi|^2)^((s - r) / 2) |m(xi) hat(u)(xi)| <= C (1 + 4 pi^2 |xi|^2)^(s / 2) |hat(u)(xi)|. $
  Squaring and integrating over $RR^n$ yields $norm(T_m u)_(H^(s - r))^2 <= C^2 norm(u)_(H^s)^2$.
  Moreover, $m hat(u) in S'(RR^n)$ since $(1 + 4 pi^2 |xi|^2)^(-abs(s - r)/2) m hat(u)$ lies
  in $L^2$ up to a polynomial weight, so $T_m u = cal(F)^(-1)(m hat(u)) in H^(s - r) (RR^n)$.
]

#example("How singular is a point mass?")[
  Since $hat(delta_0) = 1$ (@cha-c06-ex-delta-ft), @cha-c06-def-sobolev says $delta_0 in H^s (RR^n)$
  if and only if
  $ norm(delta_0)_(H^s)^2 = integral_(RR^n) (1 + 4 pi^2 |xi|^2)^s dif xi < infinity. $
  By the AM--GM bound in @cha-c06-thm-sobolev-embedding, this integral converges whenever
  $-s > n / 2$, i.e., $s < -n / 2$. Conversely, if $s >= 0$, the integrand is at least $1$,
  so the integral diverges. For $-n / 2 <= s < 0$, partition the region
  $|xi|_infinity >= 1$ (where $|xi|_infinity = max_j |xi_j|$) into dyadic shells
  $A_k = {xi in RR^n : 2^k <= |xi|_infinity < 2^(k + 1)}$ ($k >= 0$). Each $A_k$ has volume
  $(2^(k + 2))^n - (2^(k + 1))^n = (2^n - 1) 2^(n(k + 1))$ and satisfies
  $|xi|^2 <= n 2^(2(k + 1))$. Since $s < 0$,
  $(1 + 4 pi^2 |xi|^2)^s >= (1 + 16 pi^2 n 2^(2 k))^s >= c_(s, n) 2^(2 s k)$ on $A_k$, so
  $ integral_(A_k) (1 + 4 pi^2 |xi|^2)^s dif xi >= c'_(s, n) 2^((2 s + n) k). $
  Since $2 s + n >= 0$, the sum over $k >= 0$ diverges. Thus $delta_0 in H^s (RR^n)$
  *precisely* for $s < -n / 2$: a point source grows rougher in the $H^s$ scale as
  dimension $n$ increases.
] <cha-c06-ex-delta-hs>

#example("The Laplacian, heat flow, and elliptic regularity")[
  + *Laplacian and elliptic gain:* On $S(RR^n)$ and $S'(RR^n)$, @cha-c06-thm-dist-rules
    gives $hat(Delta u)(xi) = -4 pi^2 |xi|^2 hat(u)(xi)$, so $Delta : H^s (RR^n) -> H^(s - 2) (RR^n)$
    is bounded by @cha-c06-lem-sobolev-multiplier ($r = 2, C = 1$). Conversely, the
    equation $(1 - Delta) u = f$ becomes $(1 + 4 pi^2 |xi|^2) hat(u)(xi) = hat(f)(xi)$;
    its solution operator has symbol $m(xi) = (1 + 4 pi^2 |xi|^2)^(-1)$ ($r = -2, C = 1$),
    which maps $H^s (RR^n) -> H^(s + 2) (RR^n)$ boundedly, gaining two derivatives.
  + *Heat semigroup:* For $t >= 0$, the heat multiplier $m_t (xi) = e^(-4 pi^2 t |xi|^2)$
    satisfies $|m_t (xi)| <= 1$, so @cha-c06-thm-l2-multiplier makes $T_(m_t)$ an $L^2$
    contraction; in fact for any $t > 0$ and any $r in RR$, $(1 + 4 pi^2 |xi|^2)^(r/2) e^(-4 pi^2 t |xi|^2)$
    is bounded, mapping $H^s (RR^n) -> H^(s + r) (RR^n)$ for every $r$ (instantaneous
    smoothing).
] <cha-c06-ex-laplacian>

#reference-note[
  The Plancherel arguments above govern $L^2$-based Sobolev spaces $H^s (RR^n)$ and
  $L^2$-multiplier bounds. When $p != 2$, a bounded symbol alone does not guarantee
  an $L^p$ bound. One tool for proving such bounds under additional hypotheses is
  singular-integral theory (developed in Extended Note B).
  Melrose, MIT 18.155, #("\u{00A7}")#("\u{00A7}")9--10, proves Fourier inversion, Plancherel, and a basic Sobolev
  embedding in its stated setting; fractional endpoint embeddings and Calder#("\u{00F3}")n--Zygmund
  $L^p$ estimates lie outside those Core arguments.
]

#key-idea[
  Pairing with Schwartz test probes $phi in S(RR^n)$ extends differentiation and the
  Fourier transform by duality to tempered distributions $S'(RR^n)$, capturing jumps
  ($H' = delta_0$), corners ($|x|' = op("sgn")$), and constants ($hat(1) = delta_0$).
  Weighting $L^2$ frequency energy by $(1 + 4 pi^2 |xi|^2)^(s / 2)$ builds the Sobolev
  hierarchy $H^s (RR^n)$, turning constant-coefficient PDE operators into polynomial or
  bounded multipliers and linking $H^s$ decay ($s > n / 2$) directly to classical
  continuity.
]

== Exercises <cha-c06-sec-exercises>

#exercise("Transform of a derivative")[Use the distributional differentiation rule to compute $cal(F)(delta'_0)$ in one dimension.] <cha-ex-delta-derivative>

#exercise("Sobolev membership of a derivative of the delta distribution")[Combine @cha-c06-thm-dist-rules and @cha-c06-ex-delta-hs to determine all $s in RR$ for which the distributional partial derivative $partial_j delta_0$ ($1 <= j <= n$) belongs to $H^s (RR^n)$. For the lower bound ($s >= -n / 2 - 1$), explain why divergence can be verified by integrating over a cone $|xi_j| >= c |xi|$ ($0 < c < 1$) rather than all of $RR^n$.] <cha-ex-delta-sobolev>

#exercise("A multiplier gain")[Suppose $|m(xi)|<=C(1+|xi|)^2$. What Sobolev mapping $H^s->H^t$ follows from the basic multiplier lemma?] <cha-ex-multiplier>

#exercise("Weak derivative of a truncated ramp")[Let $v(x) = x bold(1)_((0, 1))(x)$ on $RR$. Compute the distributional derivative $v'$ by pairing directly against $phi in S(RR)$ and determine whether $v in H^1 (RR)$.] <cha-ex-ramp>

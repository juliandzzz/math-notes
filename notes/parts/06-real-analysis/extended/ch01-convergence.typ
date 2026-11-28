#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/parts/06-real-analysis/lib.typ": reading-guide
#import "@preview/cetz:0.5.3" as cetz

= Convergence beyond pointwise limits <ra-extA-convergence>

Uniform, almost-everywhere, in-measure, and $L^1$ convergence are distinct modes: uniform convergence implies both almost-everywhere convergence and convergence in measure on any measure space, whereas the reverse implications fail without additional hypotheses. On a finite measure space ($mu(X) < infinity$), Egorov's theorem upgrades almost-everywhere convergence to uniform convergence outside a set of arbitrarily small measure, which in turn implies convergence in measure. In the same finite-measure setting, Vitali's theorem upgrades convergence in measure to $L^1$ convergence under uniform integrability. Core Chapter 6 establishes monotone and dominated convergence; these notes isolate the bridges, hypotheses, and counterexamples separating these modes.

#reading-guide((
  ([Uniform and pointwise convergence], [Rock, *Arbitrarily Close*, Ch. 7], [Core Chapter 2], [#("\u{00A7}")1]),
  ([Convergence in measure and Egorov], [Axler, *Measure, Integration & Real Analysis*, Ch. 3], [Tao, #("\u{00A7}")1.5 (linked only)], [#("\u{00A7}")2]),
  ([Uniform integrability and Vitali], [Axler, Ch. 3 and Core Chapter 6], [Vitali theorem proved below], [#("\u{00A7}")3]),
))

== The modes and their basic relations <ra-extA-modes>

Throughout, $(X, Sigma, mu)$ is a measure space and all functions are real-valued and measurable unless otherwise stated. Equalities and convergence almost everywhere are understood up to a $mu$-null set.

#definition("Pointwise and almost-everywhere convergence")[
  A sequence $(f_n)$ converges _pointwise_ to $f$ on $X$ if for every $x in X$ and every $epsilon > 0$ there is an $N = N(x, epsilon)$ such that $n >= N$ implies $|f_n (x) - f(x)| < epsilon$. It converges _almost everywhere_ (a.e.) to $f$ if there is a measurable null set $N$ such that this pointwise convergence holds for every $x in X without N$.
] <ra-extA-def-pointwise>

#recall("Uniform convergence")[
  Specializing @ra-u02-def-uniform-conv to target $(RR, abs(dot))$ on a measure space $X$, $(f_n)$ converges _uniformly_ to $f$ on $X$ if for every $epsilon > 0$ there is one $N = N(epsilon)$ such that $n >= N$ implies $|f_n (x) - f(x)| < epsilon$ for every $x in X$, equivalently $sup_(x in X) |f_n (x) - f(x)| -> 0$ (allowing infinite suprema before convergence).
]

#definition("Convergence in measure")[
  The sequence $(f_n)$ converges _in measure_ to $f$ if for every $epsilon > 0$,
  $ mu({x in X : |f_n (x) - f(x)| >= epsilon}) -> 0 $
  as $n -> infinity$.
] <ra-extA-def-in-measure>

#definition("Cauchy in measure")[
  The sequence $(f_n)$ is _Cauchy in measure_ if for every $epsilon > 0$,
  $ mu({x in X : |f_n (x) - f_m (x)| >= epsilon}) -> 0 $
  as $n,m -> infinity$: given $epsilon, delta > 0$, there is $N$ such that this measure is below $delta$ whenever $n,m >= N$.
] <ra-extA-def-cauchy-measure>

#proposition("Immediate implications and the finite-measure bridge")[
  Uniform convergence implies pointwise convergence, hence a.e. convergence, and implies convergence in measure on any measure space. On a finite measure space, a.e. convergence also implies convergence in measure. Conversely, convergence in measure implies that some subsequence converges a.e. to the same limit.
] <ra-extA-prop-implications>

#proof[
  The first implication follows because the uniform choice of $N$ works at each point. If $f_n -> f$ uniformly, then for fixed $epsilon > 0$ the exceptional set is empty for all sufficiently large $n$, so its measure is zero. For a.e. convergence on $mu(X) < infinity$, apply Egorov's theorem below: outside a set of arbitrarily small measure, convergence is uniform, and hence the measure of the $epsilon$-exceptional set eventually becomes arbitrarily small.

  For the subsequence assertion, choose indices $n_k$ so that the following
  bound holds:
  $ mu({|f_(n_k)-f| >= 2^(-k)}) < 2^(-k). $
  The measure of the union of these sets for $k >= j$ is at most
  $sum_(k>=j) 2^(-k)$, which tends to zero. Thus almost every point belongs to only finitely many of these exceptional sets, and $f_(n_k)(x) -> f(x)$ there.
]

#remark("Finite measure is needed for the a.e. implication")[
  Uniform convergence implies convergence in measure on every measure space, as the preceding proposition states: for each fixed $epsilon > 0$, uniform convergence makes ${|f_n-f| >= epsilon}$ empty for all sufficiently large $n$. In particular, $f_n (x)=1/n$ on $RR$ converges in measure to zero. The threshold $1/(2n)$ varies with $n$, so the infinite-measure set obtained from it does not test the definition of convergence in measure.

  The finite-measure assumption is needed for the separate implication from a.e. convergence to convergence in measure. On $X=RR$ with Lebesgue measure, let $f_n=1_[n,n+1]$. Then $f_n (x)->0$ at every fixed $x$, while $mu({|f_n| >= 1/2})=1$ for all $n$.
]

#recall("Convergence in measure need not be almost everywhere convergence")[
  On $([0, 1], cal(B)([0, 1]), op("Leb"))$, the typewriter sequence in #part-ref(<ps-u1-ex-typewriter>, [Part XI's mode-separation counterexamples]) (indicators of the dyadic subintervals $[j 2^(-k), (j+1) 2^(-k)]$) converges to $0$ in measure---and in $L^p$ for every $p >= 1$---while oscillating between $0$ and $1$ infinitely often at every point of $[0, 1]$, failing pointwise and almost-everywhere convergence everywhere.
]

#recall("Almost everywhere convergence need not be uniform")[
  As checked in @ra-u02-ex-uniform-conv, $f_n (x) = x^n$ on $[0, 1]$ converges pointwise (to $0$ on $[0, 1)$ and $1$ at $x = 1$) while satisfying $sup_(x in [0, 1]) |f_n (x) - f(x)| = 1$, so convergence is not uniform. Measure-theoretically, $f_n -> 0$ almost everywhere (since ${1}$ is Lebesgue null) and hence in measure on the finite measure space $[0, 1]$.
]

#key-idea[
  Uniform convergence tolerates no exceptional points, almost-everywhere convergence tolerates a single fixed null set, and convergence in measure tolerates an $n$-dependent exceptional set whose measure tends to zero (forcing almost-everywhere convergence only along a subsequence).
]

== Egorov: uniformity off a small set <ra-extA-egorov>

#theorem("Egorov's theorem")[
  Let $(X, Sigma, mu)$ satisfy $mu(X) < infinity$, and let $(f_n)$ be measurable functions converging almost everywhere to a finite-valued measurable function $f$. For every $delta > 0$ there is a measurable set $E$ with $mu(E) < delta$ such that $f_n -> f$ uniformly on the complement of $E$.
] <ra-extA-thm-egorov>

#proof[
  Let $N$ be a measurable null set outside which $f_n (x) -> f(x)$. For positive integers $r,k$, define
  $
    A_(r,k) = {x in X : exists n >= k, |f_n (x)-f(x)| >= 1/r}.
  $
  For each fixed $r$, the sets $A_(r,k)$ decrease as $k$ increases, and their intersection is contained in $N$: at every point outside $N$, convergence eventually makes the error smaller than $1/r$. Since $mu(X) < infinity$, continuity of measure from above gives $mu(A_(r,k)) -> 0$ as $k -> infinity$.

  Choose $k_r$ so that $mu(A_(r,k_r)) < delta 2^(-r-1)$ and put $E = N union union.big_(r=1)^infinity A_(r,k_r)$. Then
  $ mu(E) <= sum_(r=1)^infinity delta 2^(-r-1) < delta. $
  For every $x$ outside $E$, every $r$, and every $n >= k_r$,
  $|f_n (x)-f(x)| < 1/r$. Given any $epsilon > 0$, choose $r$ with $1/r < epsilon$;
  the same index $k_r$ then works for all $x$ outside $E$. Hence convergence is
  uniform on the complement of $E$.
]

#remark("Why finite measure enters")[
  The crucial step is continuity of measure from above for the decreasing sets $A_(r,k)$, whose intersection is contained in the null set $N$. It yields vanishing measures here because $mu(A_(r,1)) <= mu(X) < infinity$. On an infinite measure space this inference is false; Egorov's conclusion as stated is not available without an additional finiteness condition.
]

== Uniform integrability and Vitali <ra-extA-vitali>

Convergence in measure does not imply $L^1$ convergence even on a finite measure space, because integral mass can concentrate on sets of shrinking measure (see @ra-extA-ex-spike). Uniform integrability rules out this escape of mass by forcing the tail integrals to vanish uniformly in $n$.

#definition("Uniform integrability on a finite measure space")[
  Suppose $mu(X) < infinity$ and each $f_n in L^1(mu)$. The family $(f_n)$ is _uniformly integrable_ if
  $ lim_(K-> infinity) sup_n integral_({|f_n|>K}) |f_n| d mu = 0. $
  On a finite measure space this condition also implies $sup_n ||f_n||_1 < infinity$ and uniform absolute continuity of the integrals: for every $epsilon > 0$ there is $delta > 0$ such that $mu(A) < delta$ implies $sup_n integral_A |f_n| d mu < epsilon$. Conversely, boundedness of the $L^1$ norms together with this uniform absolute continuity implies the stated tail condition.
] <ra-extA-def-ui>

#theorem("Vitali convergence theorem (finite-measure form)")[
  Let $(X,Sigma,mu)$ have finite measure. Suppose $f_n in L^1(mu)$ for every $n$,
  $f_n -> f$ in measure for a measurable finite-valued $f$, and $(f_n)$ is
  uniformly integrable in the tail sense above. Then $f in L^1(mu)$ and
  $ ||f_n-f||_1 = integral_X |f_n-f| d mu -> 0. $
  In particular, $integral_X f_n d mu -> integral_X f d mu$.
] <ra-extA-thm-vitali>

#proof[
  First deduce $L^1$-boundedness and uniform absolute continuity directly from
  @ra-extA-def-ui. Choosing $K_0 > 0$ with $sup_n integral_({|f_n| > K_0}) |f_n| d mu <= 1$
  gives $norm(f_n)_1 <= K_0 mu(X) + 1$ for every $n$, so $M := sup_n norm(f_n)_1 < infinity$.
  Given $epsilon > 0$, choose $K > 0$ such that
  $sup_n integral_({|f_n| > K}) |f_n| d mu < epsilon / 6$, and set
  $delta = epsilon / (6 K) > 0$. Then for every measurable set $A$ with $mu(A) < delta$
  and every $n$,
  $
    integral_A |f_n| d mu = integral_(A inter {|f_n| <= K}) |f_n| d mu + integral_(A inter {|f_n| > K}) |f_n| d mu <= K mu(A) + epsilon / 6 < epsilon / 3.
  $

  By @ra-extA-prop-implications, convergence in measure yields a subsequence $(f_(n_k))$
  converging almost everywhere to $f$. By Fatou's lemma (@ra-u06-thm-fatou),
  $
    integral_X |f| d mu <= liminf_(k -> infinity) integral_X |f_(n_k)| d mu <= M < infinity,
  $
  so $f in L^1(mu)$, and for any measurable $A$ with $mu(A) < delta$, Fatou's lemma
  applied to $|f_(n_k)| bold(1)_A$ likewise gives
  $integral_A |f| d mu <= liminf_(k -> infinity) integral_A |f_(n_k)| d mu <= epsilon / 3$.

  Put $eta = epsilon / (3(mu(X) + 1)) > 0$ (so $eta mu(X) < epsilon / 3$) and set
  $A_n = {x in X : |f_n (x) - f(x)| > eta}$. Because $f_n -> f$ in measure, there exists
  $N$ such that $mu(A_n) < delta$ for all $n >= N$. Splitting $X = (X without A_n) union A_n$
  then yields, for every $n >= N$,
  $
    integral_X |f_n - f| d mu &= integral_(X without A_n) |f_n - f| d mu + integral_(A_n) |f_n - f| d mu \
    &<= eta mu(X) + integral_(A_n) |f_n| d mu + integral_(A_n) |f| d mu < epsilon / 3 + epsilon / 3 + epsilon / 3 = epsilon.
  $
  Thus $norm(f_n - f)_1 -> 0$, and finally
  $abs(integral_X f_n d mu - integral_X f d mu) <= integral_X |f_n - f| d mu -> 0$.
]

#recall("The moving spike and uniform integrability")[
  Up to the null endpoint $1/n$, $f_n = n 1_([0, 1/n))$ on $[0, 1]$ is the moving spike in #part-ref(<ps-u1-ex-typewriter>, [Part XI's mode-separation counterexamples]): $f_n -> 0$ in measure (for each fixed $epsilon>0$, $mu({|f_n| > epsilon}) = 1/n$ once $n>epsilon$) and almost everywhere, while $norm(f_n)_1 = 1$ rules out $L^1$ convergence. Moreover, $f_n (0) = n$ prevents pointwise convergence at $0$ and $norm(f_n)_infinity = n$ prevents uniform convergence; for every fixed threshold $K$, once $n > K$ the whole support lies in the tail and $integral_({f_n > K}) f_n = n dot (1/n) = 1$, so $(f_n)$ fails uniform integrability (illustrated below).
] <ra-extA-ex-spike>

#figure(
  cetz.canvas(length: 0.82cm, padding: 0.12, {
    import cetz.draw: *

    let ink = rgb("#334b5c")
    let spike-fill = rgb("#dcecf6")
    let spike-edge = rgb("#3676a3")
    let threshold-color = rgb("#c04b43")
    let panel-width = 2.35
    let panel-gap = 3.05
    let height-scale = 0.25

    for (j, n) in (1, 2, 4, 8).enumerate() {
      let left = 0.12 + j * panel-gap
      let height = n * height-scale
      let support-width = panel-width / n
      content((left + panel-width / 2, 3.05), text(size: 8pt, weight: "bold")[n = #n], anchor: "south")
      content((left + panel-width / 2, 2.38), text(size: 7pt)[$integral_0^1 f_n = 1$], anchor: "south")
      line((left, 0), (left + panel-width, 0), stroke: 0.6pt + ink)
      line((left, 0), (left, 2.25), stroke: 0.6pt + ink)
      rect((left, 0), (left + support-width, height), fill: spike-fill, stroke: 0.9pt + spike-edge)
      line((left, 0.75), (left + panel-width, 0.75), stroke: 0.6pt + threshold-color)
      content((left, -0.13), text(size: 6.5pt)[$0$], anchor: "north")
      if n > 1 {
        content((left + support-width, -0.13), text(size: 6.5pt)[$1/n$], anchor: "north")
      }
      content((left + panel-width, -0.13), text(size: 6.5pt)[$1$], anchor: "north")
      content((left - 0.08, height), text(size: 6.5pt)[$n$], anchor: "east")
      if j == 3 {
        content((left + panel-width, 0.75), text(size: 6.5pt)[$K=3$], anchor: "west")
      }
    }
  }),
  caption: [The supports shrink from $1$ to $1/8$ as the heights grow from $1$ to $8$; all four rectangles have equal displayed area, while the labels give the common integral $integral_0^1 f_n=1$. The red guide marks the fixed threshold $K=3$: for $n=4,8$ the whole support lies in the tail, with mass $integral_({f_n>K}) f_n=1$. For any fixed $K$, this persists for all $n>K$.],
  kind: "diagram",
  supplement: [Diagram],
  placement: none,
)

#corollary("An integral-convergence test")[
  On a finite measure space, if $f_n -> f$ in measure and $(f_n)$ is uniformly integrable, then the integrals converge: $integral f_n d mu -> integral f d mu$. In particular, this conclusion follows from a.e. convergence together with uniform integrability, since a.e. convergence on a finite measure space implies convergence in measure.
] <ra-extA-cor-integrals>

#proof[
  Apply Vitali's theorem. The last assertion uses the finite-measure implication proved above; no pointwise domination is required.
]

#remark("A familiar sufficient condition")[
  If $|f_n| <= g$ a.e. for every $n$, where $g in L^1(mu)$, then $(f_n)$ is uniformly integrable, because
  $ integral_({|f_n|>K}) |f_n| d mu <= integral_({g>K}) g d mu -> 0. $
  Thus Vitali recovers the dominated-convergence conclusion in this setting, while also allowing families with no single integrable majorant.
]

== Exercises and reading route <ra-extA-guide>

#exercise("Build the subsequence explicitly")[
  Starting from convergence in measure, justify the choice of indices in the proof of the proposition, including the case where some exceptional sets have measure zero. Show that the selected subsequence converges a.e.
] <ra-extA-ex-subsequence>

#exercise("Egorov on a finite interval")[
  Let $f_n (x)=x^n$ on $[0,1]$. For a given $delta > 0$, find a set of measure less than $delta$ outside which convergence to zero is uniform. Compare your set with the general construction in Egorov's proof.
] <ra-extA-ex-egorov>

#exercise([Uniform integrability from an $L^p$ bound])[
  Let $mu(X)<infinity$, $p>1$, and suppose $sup_n ||f_n||_p < infinity$. Prove that $(f_n)$ is uniformly integrable by estimating $integral_({|f_n|>K}) |f_n|$ in terms of $K$ and $||f_n||_p$.
] <ra-extA-ex-lp>

#reference-note[
  For uniform convergence see Rock, *Arbitrarily Close*, Ch. 7. For
  convergence in measure and integration see Axler, *Measure, Integration &
  Real Analysis*, Ch. 3. Tao, *An Introduction to Measure Theory*, #("\u{00A7}")1.5 gives
  a further treatment of modes of convergence; its author-posted preliminary
  PDF is linked but not redistributed (see `textbook/part06/SOURCES.md`).
]

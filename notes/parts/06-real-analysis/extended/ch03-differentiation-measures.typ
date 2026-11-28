#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/parts/06-real-analysis/lib.typ": reading-guide

= Differentiation of Integrals and Measures <ra-extC-differentiation>

The derivative of an indefinite Lebesgue integral recovers any locally
integrable integrand almost everywhere, replacing continuity with the Vitali
covering lemma and the weak $(1,1)$ Hardy--Littlewood maximal estimate.
Conversely, recovering a function from its almost-everywhere derivative by
integration requires absolute continuity rather than mere continuity
(@ra-extC-ex-cantor). For a finite Borel measure $nu = f lambda + nu_2$,
differentiating its distribution function recovers the density $f$ almost
everywhere while the singular part $nu_2$ has derivative zero almost
everywhere.

#reading-guide((
  ([Lebesgue differentiation theorem], [Axler, *Measure, Integration & Real Analysis*, Ch. 4], [Tao, *An Introduction to Measure Theory*, #("\u{00A7}")1.6 (link-only)], [#("\u{00A7}")1--2]),
  ([Absolutely continuous functions], [Axler, Ch. 4], [Rock, *Arbitrarily Close*, Ch. 5 for classical differentiation], [#("\u{00A7}")3]),
  ([Differentiating distribution functions], [Axler, Ch. 4 and Ch. 9], [Tao, #("\u{00A7}")1.6], [#("\u{00A7}")4]),
))

== Local averages and differentiation <ra-extC-sec-averages>

#definition("Locally integrable function")[
  A measurable $f:RR->RR$ is _locally integrable_ if
  $
  integral_K |f| dif lambda < infinity,
  $
  for every compact interval $K$.
  For $r>0$ define its centered local average at $x$ by
  $
  A_r f(x) &= (1/(2r)) integral_(x-r)^(x+r) f(t) dif t,
  $
] <ra-extC-def-local>

#theorem("Lebesgue differentiation theorem")[
  If $f$ is integrable on every compact interval in $RR$, then for
  Lebesgue-almost every $x$,
  $
  lim_(r -> 0^+) (1/(2r)) integral_(x-r)^(x+r) |f(t) - f(x)| dif t \
  &= 0,
$
  Consequently, $A_r f(x)->f(x)$ for almost every $x$.
] <ra-extC-thm-differentiation>

#proof-sketch[
  The key estimate is the weak $(1,1)$ bound for the centered Hardy--Littlewood
  maximal operator
  $
  M(g)(x) &= sup_(r > 0) \
& (1/(2r)) integral_(x-r)^(x+r) |g(t)| dif t,
$
  $
lambda({x : M(g)(x) > alpha}) <= C norm(g)_1 / alpha,
$
  for $g in L^1(RR)$, $alpha>0$, and an absolute constant $C$. To bound the
  measure of a compact subset of ${M(g)>alpha}$, cover it by finitely many
  intervals on which the averages exceed $alpha$. The finite Vitali covering
  lemma selects disjoint intervals whose triple dilates cover that subset.
  Approximate $f$ in $L^1$ on a bounded interval by a continuous
  function $g$. The local oscillation of $f$ is bounded by the maximal function
  of $f-g$, the pointwise error $|f-g|$, and the oscillation of $g$, which
  tends to zero by continuity. The weak bound and Markov's inequality make the
  first two terms small outside a set of arbitrarily small measure. Exhaust
  $RR$ by bounded intervals. This proves the almost-everywhere assertion; the
  full covering and approximation details are in the references below.
]

#corollary("Fundamental theorem for Lebesgue integrals")[
  If $f in L^1([a,b])$, define $F$ by
  $
  F(x) = integral_a^x f(t) dif t,
  $
  Then $F$ is absolutely
  continuous and
  $ F'(x)=f(x) $
  for almost every $x in [a,b]$.
] <ra-extC-cor-ftc>

#proof-sketch[
  Absolute continuity follows from absolute continuity of the integral: for
  disjoint intervals $(a_i,b_i)$,
  $
  sum_i |F(b_i) - F(a_i)| \
  &<= integral_(union_i [a_i,b_i]) |f|,
$
which is small
  when the union has sufficiently small measure. Extending $f$ by $0$ outside $[a, b]$ so
  it is locally integrable on $RR$, for every $x in (a, b)$ and $h > 0$ small enough that
  $x + h <= b$,
  $
    abs((F(x + h) - F(x))/h - f(x))
    <= 1/h integral_x^(x+h) abs(f(t) - f(x)) dif t
    <= 2 dot 1/(2 h) integral_(x-h)^(x+h) abs(f(t) - f(x)) dif t,
  $
  and similarly for $h < 0$ small enough that $x + h >= a$,
  $
    abs((F(x + h) - F(x))/h - f(x))
    #pdf-math-align <= 1/abs(h) integral_(x+h)^x abs(f(t) - f(x)) dif t #pdf-math-break
    #pdf-math-align <= 2 dot 1/(2 abs(h)) integral_(x-abs(h))^(x+abs(h)) abs(f(t) - f(x)) dif t.
  $
  By the centered @ra-extC-thm-differentiation, the right-hand side converges to $0$ as
  $h -> 0$ for almost every $x in (a, b)$ (and ${a, b}$ is null), giving $F'(x) = f(x)$
  for almost every $x in [a, b]$.
]

== Absolutely continuous functions <ra-extC-sec-ac>

#definition("Absolute continuity")[
  A function $F:[a,b]->RR$ is _absolutely continuous_ if for every
  $epsilon>0$ there is $delta>0$ such that every finite family of pairwise
  disjoint intervals $(a_i,b_i)$ with
  $
  sum_i (b_i - a_i) < delta,
  $
  satisfies
  $
  sum_i |F(b_i) - F(a_i)| < epsilon,
$
] <ra-extC-def-ac>

#theorem("Integral representation of absolutely continuous functions")[
  A function $F:[a,b]->RR$ is absolutely continuous iff there is
  $f in L^1([a,b])$ such that
  $
  F(x) &= F(a) + integral_a^x f(t) dif t,
$
  for every $x$. In that case
  $ F'(x)=f(x) $
  almost everywhere.
] <ra-extC-thm-ac-representation>

#proof-sketch[
  The reverse implication is the absolute-continuity estimate in the preceding
  corollary. For the forward implication, an absolutely continuous function
  has bounded variation and defines a finite signed Lebesgue--Stieltjes measure
  $nu_F ((s,t])=F(t)-F(s)$. Absolute continuity of $F$ implies $nu_F<<lambda$;
  the Radon--Nikodym theorem gives $nu_F=f lambda$ with $f in L^1$. Hence
  $
  F(x) - F(a) &= integral_a^x f,
  $
  and the differentiation theorem identifies
  $F'=f$ almost everywhere. The bounded-variation and measure construction
  steps are advanced; see Axler, Ch. 4.
]

#example("The Cantor function and the singular part")[
  The Cantor function is continuous, nondecreasing, and constant on every
  component of the complement of the Cantor set. Its associated
  Lebesgue--Stieltjes measure is singular with respect to Lebesgue measure; its
  derivative is $0$ almost everywhere even though the function rises from $0$
  to $1$. Integrating its almost-everywhere derivative yields $0$ rather than
  $1$, so the function is continuous and monotone yet not absolutely
  continuous: continuity plus almost-everywhere differentiability is strictly
  weaker than absolute continuity.
] <ra-extC-ex-cantor>

== Differentiating a measure <ra-extC-sec-measure>

#theorem("Density is the derivative of the distribution function")[
  Let $nu$ be a finite positive Borel measure on $RR$. Write its Lebesgue
  decomposition as $nu=f lambda+nu_2$, where $f>=0$ is integrable and
  $nu_2 perp lambda$. Define $F(x)=nu((-infinity,x])$. Then $F$ is
  differentiable for almost every $x$, and
  $ F'(x)=f(x) $
  for almost every $x$.
] <ra-extC-thm-measure-derivative>

#proof-sketch[
  The absolutely continuous part has distribution function
  $
  F_1(x) &= integral_(-infinity)^x f(t) dif t,
  $
  whose derivative is $f$ almost
  everywhere by the Lebesgue differentiation theorem. The singular part has a
  nondecreasing distribution function whose derivative is zero Lebesgue-almost
  everywhere: cover a null support of $nu_2$ by intervals of arbitrarily small
  total length and apply the Vitali covering estimate outside that support.
  Thus $F'=F'_1+F'_2=f$ almost everywhere. The proof that the singular
  distribution has derivative zero is the measure-differentiation step not
  expanded here.
]

#remark("Connection with Radon\u{2013}Nikodym")[
  The Radon--Nikodym density $f=(d nu_1)/(d lambda)$ coincides almost everywhere
  with the classical derivative $F'$. By contrast, a singular measure is
  supported on a Lebesgue-null set and contributes $0$ to $F'$ at almost every
  point, so differentiation recovers only the absolutely continuous part of
  $nu$.
]

#key-idea[
  At Lebesgue points, local averages recover a function from its integral.
  Absolute continuity is the condition that makes an indefinite integral
  recover the whole function up to an additive constant. A singular measure
  can create a nontrivial distribution function while contributing derivative
  zero almost everywhere.
]

#reference-note[
  See Axler, *Measure, Integration & Real Analysis*, Ch. 4 (including the
  Lebesgue differentiation theorem) and Ch. 9 for measure decompositions. Tao,
  *An Introduction to Measure Theory*, #("\u{00A7}")1.6 is an additional linked reading;
  its preliminary PDF is not redistributed in this repository.
]

== Exercises <ra-extC-sec-exercises>

#exercise("Differentiation of a simple density")[
  Let $f=1_[0,1]$ and define $F$ by
  $
  F(x) &= integral_(-infinity)^x f(t) dif t,
  $
  Find $F$ and identify
  the points at which $F'(x)=f(x)$ fails.
] <ra-extC-ex-density>

#exercise("A measure with one atom")[
  Let $nu=2 lambda + 3 delta_0$ on $[-1,1]$. Find its distribution function,
  its derivative almost everywhere, and its Lebesgue decomposition.
] <ra-extC-ex-atom>

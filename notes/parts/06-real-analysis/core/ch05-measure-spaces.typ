#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note
#import "/notes/parts/06-real-analysis/lib.typ": reading-guide

= Sigma-Algebras, Measures, and Measurable Functions <ra-u05>

In Chapter 4, Darboux integration hit two fundamental barriers: the Dirichlet indicator
$bold(1)_(QQ inter [0, 1])$ fails Riemann integrability because every subinterval contains
both rationals and irrationals (@ra-u04-ex-dirichlet), and pointwise limits of integrable
functions can lose both their integral value and integrability itself (@ra-u04-ex-spike).
Both failures trace back to partitioning the *domain* into intervals rather than measuring
general sets and slicing the *range*.

The natural remedy---assigning a countably additive "length" $mu(E)$ to every subset
$E subset.eq RR$---runs into an immediate obstacle: as Vitali's construction below shows, no
translation-invariant, countably additive length can assign a consistent size to *all*
subsets of $[0, 1]$ simultaneously. Before defining the Lebesgue integral, we therefore
isolate the collections of sets on which sizes behave consistently (sigma-algebras), study
the axioms governing size (measures), and identify the functions compatible with them
(measurable functions).

#prerequisites[
  - *Formal foundations:* Set operations, equivalence relations, indexed unions and
    intersections, and preimage laws from Part I (#part-ref(<co2>, [Part I, Chapter 2]),
    #part-ref(<co3-def-equivalence>, [Part I, Chapter 3]), and
    #part-ref(<co4-prop-indexed-image-preimage>, [Part I, Chapter 4])).
  - *Formal Part VI Core:* Completeness of $RR$, density of $QQ$, monotone convergence, and
    $limsup$/$liminf$ (@ra-u01-lem-archimedean, @ra-u01-thm-monotone, @ra-u01-def-limsup);
    open sets and metric limits (@ra-u02-def-limit); and the Riemann failures in Chapter 4
    (@ra-u04-ex-dirichlet, @ra-u04-ex-spike).
  - *Informal intuition (for motivation only):* Interval length, geometric area, and
    step-function approximations from undergraduate calculus motivate definitions and are
    never used inside Core proofs.
]

#reading-guide((
  ([Sigma-algebras and Borel sets], [Axler, *Measure, Integration & Real Analysis*, Ch. 2], [Tao, *An Introduction to Measure Theory*, #("\u{00A7}")1.4 (linked only)], [#("\u{00A7}")5.1]),
  ([Measures and continuity properties], [Axler, Ch. 2], [Core proofs in this chapter], [#("\u{00A7}")5.2]),
  ([Measurable functions and simple approximation], [Axler, Ch. 2], [Tao, #("\u{00A7}")#("\u{00A7}")1.4--1.5 (linked only)], [#("\u{00A7}")5.3]),
))

== Sigma-algebras <ra-u05-sec-sigma>

If we wish to measure unions, complements, and limits of sets without hitting the
pathologies of arbitrary subsets, our collection of admissible sets must remain closed under
complements and *countable* unions. Requiring only finite unions (an algebra) is too weak to
preserve limits of sequences of sets.

#definition("Sigma-algebra and generated sigma-algebra")[
  A _sigma-algebra_ $Sigma subset.eq cal(P)(Omega)$ on a set $Omega$ contains $emptyset$ and is
  closed under complements and countable unions:
  $
    emptyset in Sigma, quad &forall E in Sigma, E^c = Omega without E in Sigma, \
    &forall (E_n)_(n >= 1) subset.eq Sigma, union.big_(n=1)^infinity E_n in Sigma.
  $
  The pair $(Omega, Sigma)$ is a _measurable space_, and elements of $Sigma$ are called
  _measurable sets_. For any family $cal(E) subset.eq cal(P)(Omega)$, the _generated
  sigma-algebra_ $sigma(cal(E))$ is the smallest sigma-algebra containing $cal(E)$:
  $
    sigma(cal(E)) = inter.big {Sigma' subset.eq cal(P)(Omega) : cal(E) subset.eq Sigma' text("and") Sigma' text("is a sigma-algebra")}.
  $
] <ra-u05-def-sigma>

Unpacking @ra-u05-def-sigma, finite unions $E_1 union dots union E_m$ belong to $Sigma$ by
padding with $E_k = emptyset$ for $k > m$. By De Morgan's law
$inter.big_(n=1)^infinity E_n = (union.big_(n=1)^infinity E_n^c)^c$, $Sigma$ is also closed
under countable (and finite) intersections, and hence under set differences
$E without F = E inter F^c$ and symmetric differences $E triangle.stroked.t F = (E without F) union (F without E)$.
Moreover, $sigma(cal(E))$ is always well defined: the power set $cal(P)(Omega)$ is a
sigma-algebra containing $cal(E)$, and the intersection of any nonempty collection of
sigma-algebras on $Omega$ is immediately verified to satisfy all three axioms; thus
$sigma(cal(E))$ is the intersection of all sigma-algebras containing $cal(E)$.

#example("Sigma-algebras versus an algebra that is not a sigma-algebra")[
  + On $Omega = {1, 2, 3}$, the four-set family $Sigma = {emptyset, Omega, {1}, {2, 3}}$ is
    a sigma-algebra; the full power set $cal(P)(Omega)$ is a strictly larger one.
  + Let $Omega$ be an uncountable set (such as $RR$) and let $Sigma$ be the family of subsets
    $E subset.eq Omega$ such that either $E$ is countable or $E^c$ is countable. Then
    $emptyset in Sigma$, $Sigma$ is clearly symmetric under complements, and a countable union
    of countable sets is countable while a countable union containing at least one cocountable
    set has countable complement; hence $Sigma$ is a sigma-algebra strictly smaller than
    $cal(P)(Omega)$.
  + By contrast, the family $cal(A)$ of finite unions of finite and cofinite subsets of $NN$
    is closed under complements and finite unions, yet fails countable unions: each singleton
    ${2 k}$ lies in $cal(A)$, while the infinite--coinfinite set $2 NN = union.big_(k=0)^infinity {2 k}$
    does not.
] <ra-u05-ex-sigma>

On a topological space such as $RR$, we want every open set---and every set reachable from open
sets by countable Boolean operations---to be measurable.

#definition("Borel sets")[
  For a topological space $X$, the _Borel sigma-algebra_ $cal(B)(X)$ is the sigma-algebra
  generated by its open sets. On $RR$, $cal(B)(RR)$ is generated by the open intervals
  $(a, b)$; equivalently, it is generated by the half-lines $(-infinity, a]$ for $a in RR$.
] <ra-u05-def-borel>

#proposition([Equivalent generators of $cal(B)(RR)$])[
  On $RR$, the sigma-algebras generated by (i) all open sets, (ii) all open intervals
  $(a, b)$ with $a < b$, and (iii) all closed rays $(-infinity, a]$ with $a in RR$ coincide.
] <ra-u05-prop-borel-generators>

#proof[
  Let $Sigma_1$, $Sigma_2$, and $Sigma_3$ be the sigma-algebras generated by (i), (ii), and
  (iii), respectively. Since every open interval $(a, b)$ is open, $Sigma_2 subset.eq Sigma_1$.
  Conversely, let $U subset.eq RR$ be open; for each $x in U$, openness and
  @ra-u01-lem-archimedean provide rationals $p_x < x < q_x$ with $(p_x, q_x) subset.eq U$.
  Since $QQ times QQ$ is countable, there are only countably many distinct intervals
  $(p_x, q_x)$, and their union is $U$; hence $U in Sigma_2$, giving $Sigma_1 = Sigma_2$.

  Next, every ray $(-infinity, a] = ((a, infinity))^c = (union.big_(n=1)^infinity (a, a + n))^c$
  lies in $Sigma_2$, so $Sigma_3 subset.eq Sigma_2$. Conversely, for any $a < b$, writing
  $(a, b) = union.big_(n=1)^infinity ((-infinity, a]^c inter (-infinity, b - 1/n])$ places
  every open interval in $Sigma_3$, giving $Sigma_2 subset.eq Sigma_3$.
]

== Measures and null sets <ra-u05-sec-measures>

Having fixed a sigma-algebra $Sigma$ of admissible sets, we now assign a nonnegative size to
each set in $Sigma$ compatible with countable unions.

#definition("Measure space, finiteness, and sigma-finiteness")[
  A _measure_ on $(Omega, Sigma)$ is a function $mu : Sigma -> [0, infinity]$ satisfying
  $mu(emptyset) = 0$ and _countable additivity_:
  $
    forall (E_n)_(n >= 1) subset.eq Sigma text("pairwise disjoint"), quad
    mu(union.big_(n=1)^infinity E_n) = sum_(n=1)^infinity mu(E_n).
  $
  The triple $(Omega, Sigma, mu)$ is a _measure space_. It is _finite_, a _probability
  space_, or _sigma-finite_, and a set $N in Sigma$ is _null_, according to:
  $
    mu text("finite") &<=> mu(Omega) < infinity, \
    mu text("probability") &<=> mu(Omega) = 1, \
    mu text("sigma-finite") &<=> exists (Omega_n)_(n >= 1) subset.eq Sigma, \
      &quad (Omega = union.big_(n=1)^infinity Omega_n and forall n >= 1, mu(Omega_n) < infinity), \
    N text("null") &<=> (N in Sigma and mu(N) = 0).
  $
] <ra-u05-def-measure>

Notice why each clause of @ra-u05-def-measure is present. Requiring $mu(emptyset) = 0$ rules
out the trivial map sending every set to $+infinity$ (without it, finite additivity gives
$mu(A) = mu(A union emptyset) = mu(A) + mu(emptyset)$). Setting $E_k = emptyset$ for $k > m$
recovers *finite additivity*. Three basic inequalities follow immediately from finite and
countable additivity:
- *Monotonicity:* if $A subset.eq B$ in $Sigma$, then $B = A union (B without A)$ disjointly,
  so $mu(B) = mu(A) + mu(B without A) >= mu(A)$ (and $mu(B without A) = mu(B) - mu(A)$
  whenever $mu(A) < infinity$).
- *Countable subadditivity:* for *any* sequence $(E_n)_(n >= 1)$ in $Sigma$ (not necessarily
  disjoint), define disjoint sets $F_1 = E_1$ and $F_n = E_n without union.big_(k=1)^(n-1) E_k$.
  Then $union.big_(n=1)^infinity E_n = union.big_(n=1)^infinity F_n$ with $F_n subset.eq E_n$, so
  $
    mu(union.big_(n=1)^infinity E_n) = sum_(n=1)^infinity mu(F_n) <= sum_(n=1)^infinity mu(E_n).
  $

#example("Counting, point mass, and Lebesgue measure")[
  + *Counting measure:* On $(NN, cal(P)(NN))$, define $mu(E) = abs(E)$ if $E$ is finite and
    $mu(E) = infinity$ if $E$ is infinite. Countable additivity is checked directly on
    disjoint unions; $(NN, cal(P)(NN), mu)$ is not finite ($mu(NN) = infinity$), yet it is
    sigma-finite since $NN = union.big_(n=1)^infinity {0, dots, n}$ with $mu({0, dots, n}) = n + 1 < infinity$.
  + *Dirac (point-mass) measure:* For any measurable space $(Omega, Sigma)$ and fixed
    $x_0 in Omega$, define $delta_(x_0)(E) = 1$ if $x_0 in E$ and $delta_(x_0)(E) = 0$ if
    $x_0 in.not E$. If $(E_n)$ are pairwise disjoint, $x_0$ belongs to at most one $E_n$, so
    $delta_(x_0)(union.big E_n) = sum delta_(x_0)(E_n)$. Thus $delta_(x_0)$ is a probability
    measure concentrating all mass at $x_0$.
  + *Lebesgue measure:* On $RR$, Lebesgue measure $lambda$ assigns length $b - a$ to every
    interval $(a, b)$ and is completed by adjoining all subsets of null sets; its explicit
    outer-measure construction is carried out in @ra-extB-constructions.
] <ra-u05-ex-measures>

Countable additivity on disjoint sequences automatically turns into limit continuity on
nested monotone sequences of sets---with a crucial finiteness guard in the decreasing case.

*Proof strategy.* To prove continuity from below, decompose the increasing union
$union.big E_n$ into disjoint annular rings $E_1, E_2 without E_1, E_3 without E_2, dots$ so
countable additivity converts the union into partial sums $mu(E_n)$. For the decreasing
case, complement inside $E_1$ so that $E_1 without E_n$ increases to
$E_1 without inter.big E_n$, using $mu(E_1) < infinity$ to subtract $mu(E_1 without E_n)$
legally.

#theorem("Continuity from below and above")[
  If $E_1 subset.eq E_2 subset.eq dots$ is an increasing sequence in $Sigma$, then
  $
    mu(union.big_(n=1)^infinity E_n) = lim_(n -> infinity) mu(E_n).
  $
  If $E_1 supset.eq E_2 supset.eq dots$ is a decreasing sequence in $Sigma$ and
  $mu(E_1) < infinity$, then
  $
    mu(inter.big_(n=1)^infinity E_n) = lim_(n -> infinity) mu(E_n).
  $
] <ra-u05-thm-continuity-measure>

#proof[
  For the increasing case, set $A_1 = E_1$ and $A_n = E_n without E_(n-1)$ for $n >= 2$. The
  sets $(A_n)$ are pairwise disjoint with $union.big_(k=1)^n A_k = E_n$ and
  $union.big_(n=1)^infinity A_n = union.big_(n=1)^infinity E_n$. Countable and finite
  additivity give
  $
    mu(union.big_(n=1)^infinity E_n) = sum_(n=1)^infinity mu(A_n) = lim_(N -> infinity) sum_(n=1)^N mu(A_n) = lim_(N -> infinity) mu(E_N).
  $
  For the decreasing case, put $F_n = E_1 without E_n$. Then $F_1 subset.eq F_2 subset.eq dots$
  increases to $E_1 without inter.big_(n=1)^infinity E_n$. Applying continuity from below gives
  $mu(E_1 without inter.big E_n) = lim_n mu(E_1 without E_n)$. Because $mu(E_1) < infinity$,
  monotonicity forces $mu(inter.big E_n) <= mu(E_n) <= mu(E_1) < infinity$, so subtraction
  yields $mu(E_1) - mu(inter.big E_n) = lim_n (mu(E_1) - mu(E_n))$, whence
  $mu(inter.big E_n) = lim_n mu(E_n)$.
]

The hypothesis $mu(E_1) < infinity$ in @ra-u05-thm-continuity-measure cannot be dropped: on
$(NN, cal(P)(NN))$ with counting measure, the decreasing tail sets
$E_n = {n, n + 1, dots}$ satisfy $mu(E_n) = infinity$ for every $n >= 1$, whereas
$inter.big_(n=1)^infinity E_n = emptyset$ has $mu(emptyset) = 0$.

#corollary("Countable unions of null sets are null")[
  If each $N_n in Sigma$ satisfies $mu(N_n) = 0$, then
  $
    mu(union.big_(n=1)^infinity N_n) = 0.
  $
] <ra-u05-cor-null-union>

#proof[
  By countable subadditivity,
  $0 <= mu(union.big_(n=1)^infinity N_n) <= sum_(n=1)^infinity mu(N_n) = 0$.
]

A measure space is _complete_ if every subset of a measurable null set is measurable (and
therefore null by monotonicity). Lebesgue measure is complete. By contrast, the Borel
sigma-algebra on $RR$ with interval length is not complete: there exist subsets of Borel
null sets (such as subsets of the middle-thirds Cantor set, @ra-extB-ex-cantor) that are not
Borel. Completing a measure adjoins all subsets of null sets while leaving the measure of
every originally measurable set unchanged (Chapter 6, @ra-extB-def-completion); this
hypothesis is used in the second clause of @ra-u05-prop-limits to preserve measurability
of almost-everywhere limits without altering their values on null sets.

We can now fulfill the opening promise and show concretely why *not every subset of $RR$ can
be Lebesgue measurable*.

#example("Vitali's obstruction: why not all subsets can be measured")[
  Suppose for contradiction that a measure $mu$ on $(RR, cal(P)(RR))$ satisfied both
  $mu([a, b]) = b - a$ for all intervals and translation invariance $mu(E + t) = mu(E)$ for
  all $E subset.eq RR$ and $t in RR$. Define an equivalence relation on $[0, 1)$ by
  $x tilde y <==> x - y in QQ$. Using the Axiom of Choice, pick one representative from
  each equivalence class to form a set $V subset.eq [0, 1)$.

  Consider the translates $V + q$ indexed by the countable set $Q_0 = QQ inter (-1, 1)$.
  First, these translates are pairwise disjoint: if $v_1 + q_1 = v_2 + q_2$ with
  $v_1, v_2 in V$ and $q_1, q_2 in Q_0$, then $v_1 - v_2 = q_2 - q_1 in QQ$, so
  $v_1 tilde v_2$, forcing $v_1 = v_2$ (only one representative per class) and thus
  $q_1 = q_2$. Second, $[0, 1) subset.eq union.big_(q in Q_0) (V + q) subset.eq (-1, 2)$:
  for any $x in [0, 1)$, its class has a representative $v in V$ with $q := x - v in
  QQ inter (-1, 1) = Q_0$, giving $x = v + q in V + q$; conversely $v in [0, 1)$ and
  $q in (-1, 1)$ imply $v + q in (-1, 2)$. By monotonicity, countable additivity, and
  translation invariance,
  $
    1 = mu([0, 1)) <= sum_(q in Q_0) mu(V + q) = sum_(q in Q_0) mu(V) <= mu((-1, 2)) = 3.
  $
  No value of $mu(V) in [0, infinity]$ satisfies this inequality: if $mu(V) = 0$ the middle
  sum is $0 < 1$, whereas if $mu(V) > 0$ the countably infinite sum of equal positive
  numbers is $+infinity > 3$. Thus $V$ cannot lie in any sigma-algebra carrying a
  translation-invariant extension of length.
] <ra-u05-ex-vitali>

== Measurable functions <ra-u05-sec-measurable>

In topology, continuity is defined via *preimages* $f^(-1)(U)$ rather than forward images
$f(U)$. The same design governs measurability, for the exact same structural reason.

#recall("Preimages Commute with Set Operations")[
  By #part-ref(<co4-prop-indexed-image-preimage>, [Part I, Chapter 4]), for any map
  $f : Omega -> Y$, preimages commute with complements and arbitrary unions and
  intersections: $f^(-1)(B^c) = (f^(-1)(B))^c$,
  $f^(-1)(union.big_i B_i) = union.big_i f^(-1)(B_i)$, and
  $f^(-1)(inter.big_i B_i) = inter.big_i f^(-1)(B_i)$.
]

#definition("Measurable function")[
  Let $(Omega, Sigma)$ be a measurable space. A function $f : Omega -> RR$ is
  _measurable_ (or $Sigma$-measurable) if
  $
    forall B in cal(B)(RR), quad f^(-1)(B) in Sigma.
  $
  Equivalently, as proved in @ra-u05-prop-measurable-equiv below, ${x in Omega : f(x) > a}
  in Sigma$ for every $a in RR$ (or similarly with $<$, $<=$, or $>=$). An extended
  function $f : Omega -> [0, infinity]$ is measurable if ${x : f(x) > a} in Sigma$ for all
  $a in RR$ (equivalently $f^(-1)(B) in Sigma$ for all $B in cal(B)(RR)$ and
  $f^(-1)({infinity}) = inter.big_(n=1)^infinity {f > n} in Sigma$). For a complex-valued
  function $f : Omega -> CC$, measurability means that both its real and imaginary parts are
  measurable.
] <ra-u05-def-measurable>

#proposition("Sublevel and algebraic characterizations of measurability")[
  Let $(Omega, Sigma)$ be a measurable space and $f, g : Omega -> RR$.
  + $f$ is measurable if and only if ${x in Omega : f(x) > a} in Sigma$ for every $a in RR$.
  + If $f$ and $g$ are measurable and $c in RR$, then $c f$, $f + g$, $f g$, $|f|$,
    $max(f, g)$, and $min(f, g)$ are all measurable.
] <ra-u05-prop-measurable-equiv>

#proof[
  For (1), if $f$ is measurable then $(a, infinity)$ is open in $RR$, hence Borel, so
  ${f > a} = f^(-1)((a, infinity)) in Sigma$. Conversely, assume ${f > a} in Sigma$ for
  every $a in RR$, and consider the "good sets" collection
  $cal(G) = {B subset.eq RR : f^(-1)(B) in Sigma}$. Because preimages commute with
  complements and countable unions, $cal(G)$ is a sigma-algebra on $RR$. Since every ray
  $(-infinity, a] = ((a, infinity))^c$ belongs to $cal(G)$, @ra-u05-prop-borel-generators
  implies $cal(B)(RR) subset.eq cal(G)$, so $f$ is measurable.

  For (2), if $c > 0$ then ${c f > a} = {f > a/c} in Sigma$; if $c = 0$ then ${0 > a}$ is
  either $emptyset$ or $Omega$; and if $c < 0$ then ${c f > a} = {f < a/c} =
  union.big_(n=1)^infinity ({f <= a/c - 1/n}) = union.big_(n=1)^infinity {f > a/c - 1/n}^c in Sigma$.
  For sums, @ra-u01-lem-archimedean gives
  $
    {f + g > a} = union.big_(q in QQ) ({f > q} inter {g > a - q}) in Sigma,
  $
  since $f(x) + g(x) > a <==> f(x) > a - g(x)$, which holds iff there exists $q in QQ$ with
  $a - g(x) < q < f(x)$. For $f^2$, note ${f^2 > a} = Omega$ for $a < 0$ and
  ${f^2 > a} = {f > sqrt(a)} union {f < -sqrt(a)} in Sigma$ for $a >= 0$; hence
  $f g = ((f + g)^2 - (f - g)^2)/4$ is measurable. Finally, $|f| = max(f, -f)$ is measurable, and
  $
    {max(f, g) > a} &= {f > a} union {g > a}, \
    {min(f, g) > a} &= {f > a} inter {g > a}
  $
  both remain in $Sigma$.
]

#example("Measurable versus non-measurable indicator functions")[
  + For any $E subset.eq Omega$, the indicator function $bold(1)_E$ (taking value $1$ on $E$
    and $0$ on $E^c$) has preimages ${emptyset, E, E^c, Omega}$, so $bold(1)_E$ is
    measurable iff $E in Sigma$. In particular, on $(RR, cal(B)(RR))$, the Dirichlet function
    $bold(1)_(QQ)$ is Borel measurable because $QQ = union.big_(q in QQ) {q}$ is a countable
    union of closed singletons, even though it failed Riemann integrability in
    @ra-u04-ex-dirichlet.
  + Conversely, if $Sigma = {emptyset, Omega}$ on $Omega = {0, 1}$, only constant functions
    are measurable; and if $V subset.eq [0, 1)$ is the Vitali set of @ra-u05-ex-vitali,
    $bold(1)_V$ is not Lebesgue measurable.
] <ra-u05-ex-measurable-examples>

Crucially, unlike Riemann integrability, measurability passes freely through pointwise limits.

#proposition("Measurability is stable under pointwise limits")[
  If $f_n : Omega -> RR$ (or $[0, infinity]$) are measurable and $f_n (x) -> f(x)$ for
  every $x in Omega$, then $f$ is measurable. More generally, if $f_n (x) -> f(x)$ outside a
  set $E subset.eq Z in Sigma$ with $mu(Z) = 0$:
  + redefining $f$ to vanish on $Z$ yields a measurable function $tilde(f)$ without assuming
    completeness;
  + if $(Omega, Sigma, mu)$ is complete, then $f$ itself is measurable regardless of its
    values on $E$.
] <ra-u05-prop-limits>

#proof[
  Fix $a in RR$ and suppose $f_n (x) -> f(x)$. Then $f(x) > a$ iff there is a rational
  $q > a$ and an index $N >= 1$ such that $f_n (x) > q$ for all $n >= N$. If $f(x) > a$
  is finite, choose $q in QQ$ with $a < q < f(x)$ by @ra-u01-lem-archimedean; if
  $f(x) = +infinity$, choose any rational $q > a$. In either case $f_n (x) > q$ eventually.
  Conversely, $f_n (x) > q$ for all $n >= N$ forces $f(x) >= q > a$.
  Since "eventually $f_n (x) > q$" translates into the countable union of intersections
  $union.big_(N=1)^infinity inter.big_(n >= N) {x : f_n (x) > q}$, we obtain
  $
    {x : f(x) > a} = union.big_(q in QQ, q > a) union.big_(N=1)^infinity inter.big_(n >= N) {x : f_n (x) > q}.
  $
  Because $QQ$ and $NN$ are countable and $Sigma$ is closed under countable intersections and
  unions, ${f > a} in Sigma$ for every $a in RR$, so $f$ is measurable.

  Suppose now that $f_n (x) -> f(x)$ outside a set $E subset.eq Z in Sigma$ with $mu(Z) = 0$.
  Set $g_n$ and $tilde(f)$ to equal $f_n$ and $f$, respectively, off $Z$, and zero on $Z$.
  For any real $a$, the set ${g_n > a}$ is $Z^c inter {f_n > a}$ if $a >= 0$, and is
  $(Z^c inter {f_n > a}) union Z$ if $a < 0$. Hence each $g_n$ is measurable. The sequence
  $(g_n)$ converges everywhere to $tilde(f)$, so the first part gives measurability
  without assuming completeness.
  Completeness enters only in the final step for (2): when $(Omega, Sigma, mu)$ is
  complete, every subset of $Z$ belongs to $Sigma$, and since $f$ agrees with $tilde(f)$
  outside $Z$, preimages under $f$ and $tilde(f)$ differ only by subsets of $Z$, so $f$
  itself is measurable.
]

Just as continuous functions are approximated uniformly by step functions on compact intervals,
every nonnegative measurable function is built from below as an increasing pointwise limit of
finite-valued measurable functions.

#definition("Simple function")[
  A _simple function_ on $(Omega, Sigma)$ is a measurable function taking only finitely many
  real values, equivalently a finite linear combination
  $
    phi = sum_(i=1)^m a_i bold(1)_(E_i),
  $
  with $a_i in RR$ and disjoint measurable sets $E_i in Sigma$. It is _nonnegative_ if
  $phi(x) >= 0$ for every $x in Omega$, equivalently if $a_i >= 0$ for every nonempty $E_i$.
] <ra-u05-def-simple>

#example("Step functions versus general simple functions")[
  Every step function on $[0, 1]$ is simple, whereas $phi = 3 bold(1)_(QQ inter [0, 1]) +
  bold(1)_([0, 1] without QQ)$ is a Borel simple function on $[0, 1]$ taking values $3$ on
  the rationals and $1$ on the irrationals---a function that no step function on intervals can
  represent.
] <ra-u05-ex-simple-fn>
*Proof strategy.* To build an increasing sequence of nonnegative simple functions $phi_n$
converging pointwise to $f : Omega -> [0, infinity]$, cap the height at $n$ and chop the
range $[0, n)$ into $n 2^n$ horizontal slices of thickness $2^(-n)$. Rounding $f(x)$ down to
the bottom of its dyadic slice keeps $0 <= phi_n (x) <= f(x)$, splitting each slice into two
halves at stage $n + 1$ guarantees $phi_n <= phi_(n+1)$, and $2^(-n) -> 0$ forces
convergence.

#theorem("Simple approximation")[
  Every nonnegative measurable function $f : Omega -> [0, infinity]$ is the pointwise
  increasing limit of nonnegative simple measurable functions $0 <= phi_1 <= phi_2 <= dots <= f$.
  Moreover, the convergence is uniform on any set where $f$ is bounded.
] <ra-u05-thm-simple-approx>

#proof[
  For each integer $n >= 1$ and $k in {0, 1, dots, n 2^n - 1}$, define the measurable level
  slices
  $
    E_(n, k) = {x in Omega : k 2^(-n) <= f(x) < (k + 1) 2^(-n)},
    quad
    F_n = {x in Omega : f(x) >= n},
  $
  and set
  $
    phi_n = sum_(k=0)^(n 2^n - 1) k 2^(-n) bold(1)_(E_(n, k)) + n bold(1)_(F_n).
  $
  Each $E_(n, k)$ and $F_n$ lies in $Sigma$ because $f$ is measurable, and these sets form a
  finite measurable partition of $Omega$, so $phi_n$ is a nonnegative simple measurable
  function satisfying $0 <= phi_n <= f$.

  To check monotonicity $phi_n (x) <= phi_(n+1)(x)$: if $f(x) < n$, then $x in E_(n, k)$ for
  a unique $k$. Splitting that dyadic slice into halves gives
  $
    [k 2^(-n), (k + 1) 2^(-n))
    &= [(2 k) 2^(-(n+1)), (2 k + 1) 2^(-(n+1))) \
    &quad union [(2 k + 1) 2^(-(n+1)), (2 k + 2) 2^(-(n+1))).
  $
  Hence $phi_(n+1)(x)$ equals either $(2k) 2^(-(n+1)) = phi_n (x)$ or
  $(2k+1) 2^(-(n+1)) > phi_n (x)$. If $f(x) >= n$, then
  $phi_n (x) = n$, while either $n <= f(x) < n + 1$ (so $phi_(n+1)(x)$ is a dyadic multiple
  $>= n$) or $f(x) >= n + 1$ (so $phi_(n+1)(x) = n + 1 > n$). In all cases
  $phi_n (x) <= phi_(n+1)(x)$.

  Finally, if $f(x) < infinity$, then for all $n > f(x)$ we have $0 <= f(x) - phi_n (x) < 2^(-n)$,
  so $phi_n (x) -> f(x)$ (and uniformly on ${f <= M}$ once $n > M$). If $f(x) = infinity$, then
  $phi_n (x) = n -> infinity = f(x)$.
]

Sigma-algebras isolate the subsets on which countable additivity survives Vitali's
obstruction, measures assign size to those sets with monotone limit continuity, and
measurable functions admit dyadic simple-function approximations from below. Chapter 6
actually constructs Lebesgue measure and product measures from outer coverings, and Chapter 7
turns simple approximations into the Lebesgue integral.

#key-idea[
  A sigma-algebra specifies the admissible sets; a measure assigns countably additive size
  to them. A real-valued function is measurable exactly when all its strict superlevel sets
  belong to the sigma-algebra. Measurability is stable under pointwise limits, and nonnegative
  measurable functions admit approximation from below by simple functions.
]

== Exercises <ra-u05-sec-exercises>

#exercise("Continuity from above")[
  Prove the decreasing-set part of continuity from above from continuity from
  below, and explain why finiteness of $mu(E_1)$ is needed.
] <ra-u05-ex-above>

#exercise("A measurable composition")[
  Let $f:Omega->RR$ be measurable and $g:RR->RR$ be continuous. Prove that
  $g compose f$ is measurable.
] <ra-u05-ex-composition>

#exercise("Simple approximation")[
  Write an explicit increasing sequence of simple functions converging to
  $f(x)=x$ on $[0,1]$, with Lebesgue measure.
] <ra-u05-ex-simple>

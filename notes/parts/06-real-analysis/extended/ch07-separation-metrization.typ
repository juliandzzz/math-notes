#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note, solution
#import "/notes/parts/04-algebra-representation/lib.typ": reading-guide

= Separation, Compactness and Metrization <ext3E>

Compactness upgrades Hausdorffness ($T_2$) to regularity ($T_3$) and normality ($T_4$). From normality, dyadic closure-nesting produces Urysohn's lemma, which drives Tietze extension, locally finite partitions of unity, and Urysohn's embedding of second-countable normal spaces into the Hilbert cube $[0, 1]^NN$---isolating where metrizable spaces ($op("Met")$) sit inside $op("Top")$.

Throughout, a _normal_ space is assumed $T_1$ as well as separating disjoint closed sets (so normal means $T_4$, whereas 18.901 Definition 10.3.1 omits $T_1$), and closure is written $macron(A)$. Sources are 18.901 (L7--L8 for compactness, L10 #("\u{00A7}")10.3 for Urysohn's lemma and finite partitions of unity, L11 #("\u{00A7}")#("\u{00A7}")11.1 and 11.4--11.5 for shrinking and embedding) and Morris, *Topology Without Tears* (shrinking lemma and metrization).

== Compact Hausdorff Spaces are Normal <ext3E-sec-compact-normal>

Without compactness, $T_2$ does not imply $T_3$ or $T_4$ (@ext3E-ex-k-topology, @ext3E-ex-sorgenfrey-plane). Adding compactness collapses the top of the hierarchy: finite subcovers turn pointwise Hausdorff separation into separation of closed sets.

#recall("Compact Hausdorff spaces and their closed subspaces")[
  By #part-ref(<co3-lem-compact-hausdorff-normal>, [Part V's compact-Hausdorff lemma]) (part (3)), every compact Hausdorff space is $T_3$ and $T_4$ (normal). Moreover, by @co3-thm-closed-in-compact and part (1) of that lemma, every closed subspace of a compact Hausdorff space is compact (and trivially Hausdorff in the subspace topology), hence normal.
]

Because the proof in #part-ref(<co3-lem-compact-hausdorff-normal>, [Part V]) uses only open covers and Hausdorff separation (18.901 L7 #("\u{00A7}")7.2 and Example 10.3.2), every compact Hausdorff space---metrizable or not---inherits the $T_3$ and $T_4$ separation properties proved for metric spaces in #part-ref(<co3-prop-metric-normal>, [the normality of metric spaces]).

#remark("What compactness buys")[
  Two results of the Core become available in compact Hausdorff spaces at once. The extreme value theorem (@co3-thm-extreme-value) needs only that the image of a compact space is compact and that a compact subset of the target is closed and bounded, so a continuous real-valued function on a nonempty compact Hausdorff space is bounded and attains its bounds with no metrizability assumption. The theorem that a continuous bijection from a compact space to a Hausdorff space is a homeomorphism (#part-ref(<co3-cor-compact-hausdorff-bijection>, [the compact-to-Hausdorff homeomorphism corollary])) is proved in Part V Chapter 1 through the same two facts. What compactness does *not* buy is metrizability: @ext3E-sec-metrization shows that a countable base is the missing ingredient, and the compact Hausdorff spaces with no countable base are the ones a metric cannot describe.
] <ext3E-rem-what-compactness-buys>

== Urysohn's Lemma <ext3E-sec-urysohn>

Normality separates disjoint closed sets by open neighborhoods without producing numerical values. Urysohn's lemma upgrades that separation to a continuous $[0, 1]$-valued function by iterating the shrinking lemma below---the same shrinking step used for partitions of unity in @ext3E-sec-partitions.

#key-idea[
  Rather than constructing $f$ directly and reading off its level sets, one prescribes an open set $U_q$ for each dyadic rational $q$ with nested closures and defines $f (x) = inf ({1} union {q : x in U_q})$. Closure nesting makes both ${f < s}$ and ${f > s}$ open, and indexing by the countable dense set of dyadic rationals constructs the family using countably many appeals to normality.
] <ext3E-key-dyadic>

#lemma("Shrinking a closed set inside an open set")[
  Let $X$ be normal, $A subset.eq X$ closed and $U subset.eq X$ open with $A subset.eq U$. Then there is an open $V$ with $A subset.eq V subset.eq macron(V) subset.eq U$.
] <ext3E-lem-shrink>

#proof[
  This isolates the closed-in-open interpolation step proved inline inside #part-ref(<co3-lem-urysohn>, [Part V's Urysohn lemma]). If $U = X$ take $V = X$; otherwise $A$ and $X without U$ are disjoint closed sets, so normality gives disjoint open $V, W$ with $A subset.eq V$ and $X without U subset.eq W$, yielding $V subset.eq macron(V) subset.eq X without W subset.eq U$.
]

#recall("Urysohn's lemma")[
  By #part-ref(<co3-lem-urysohn>, [Part V's Urysohn lemma]), if $X$ is a normal ($T_4$) space and $A, B subset.eq X$ are disjoint closed subsets, there exists a continuous function $f : X -> [0, 1]$ with $f (x) = 0$ on $A$ and $f (x) = 1$ on $B$, constructed by dyadic interpolation via @ext3E-lem-shrink.
]

#remark("The converse, and what it costs")[
  If $X$ is $T_1$ and every pair of disjoint closed sets in $X$ admits a Urysohn function, then $X$ is normal: the preimages of $[0, 1 slash 3)$ and $(2 slash 3, 1]$ are disjoint open neighborhoods. Thus, among $T_1$ spaces, the Urysohn separation property is equivalent to normality. The dyadic proof in #part-ref(<co3-lem-urysohn>, [Part V's Urysohn lemma]) makes a countable sequence of choices of open sets; the unions over the dyadic rationals defining the sublevel and superlevel sets are countable.
]

== The Tietze Extension Theorem <ext3E-sec-tietze>

Urysohn's lemma constructs a continuous function with prescribed constant values $0$ and $1$ on two disjoint closed sets; iterating it in a uniformly convergent series extends any continuous real-valued function from a closed subset to the whole normal space.

#theorem("Tietze extension theorem")[
  Let $X$ be normal, $A subset.eq X$ closed and $f : A -> [-1, 1]$ continuous. Then there is a continuous $F : X -> [-1, 1]$ with $F (x) = f (x)$ for all $x in A$. More generally a continuous $f : A -> RR$ extends to a continuous $F : X -> RR$.
] <ext3E-thm-tietze>

#lemma("Uniform limits on topological spaces preserve continuity")[
  Let $X$ be a topological space and let $f_n : X -> RR$ be continuous functions converging uniformly to $f : X -> RR$, that is,
  $
    forall epsilon > 0, exists N, forall n >= N, forall y in X, abs(f_n (y) - f(y)) < epsilon.
  $
  Then $f$ is continuous.
] <ext3E-lem-uniform-limit-continuity>

#proof[
  In @ra-u02-thm-uniform-limit this is proved for metric-space domains via $delta$-balls; the same $epsilon/3$ estimate works on any topological space $X$ by substituting an open neighborhood of $x$. Fix $x in X$ and $epsilon > 0$, choose $n$ so that $abs(f_n (y) - f(y)) < epsilon/3$ for all $y in X$, and by continuity of $f_n$ at $x$ choose a neighborhood $U$ of $x$ on which $abs(f_n (y) - f_n (x)) < epsilon/3$. For $y in U$,
  $
    abs(f(y) - f(x)) &<= abs(f(y) - f_n (y)) + abs(f_n (y) - f_n (x)) \
      &+ abs(f_n (x) - f(x)) < epsilon.
  $
  Thus $f$ is continuous at every $x$.
]

#proof-sketch[
  _Bounded case._ Put $A_1 = f ^(-1) ([-1, -1 slash 3])$ and $B_1 = f ^(-1) ([1 slash 3, 1])$. These are disjoint closed subsets of $A$, and $A$ is closed in $X$, so they are closed in $X$; Urysohn's lemma gives $g_1 : X -> [-1 slash 3, 1 slash 3]$ with $g_1 = -1 slash 3$ on $A_1$ and $g_1 = 1 slash 3$ on $B_1$. On $A$ one has $abs(f - g_1) <= 2 slash 3$: the pointwise claim is immediate on $A_1$, on $B_1$ and on the remaining part, where $abs(f) <= 1 slash 3$.

  Repeat with $f - g_1$ in place of $f$ and the bound $2 slash 3$ in place of $1$. This produces continuous $g_n : X -> RR$ with $abs(g_n) <= (2 slash 3)^(n-1) slash 3$ on $X$ and the approximation error on $A$ satisfies:
  $
  abs(f (x) - sum_(k=1)^n g_k (x)) <= (2 slash 3)^n,
  $
  for $x in A$. The series is
  $
  F &= sum_(n >= 1) g_n,
  $
  and converges uniformly on $X$, because
  $
  sum_n (2 slash 3)^(n-1) slash 3 < infinity,
  $
  and $abs(F) <= 1$; on $A$ it sums to $f$ by the displayed estimate. This is the argument of 18.901 L10, and the construction of each $g_n$ is exactly Urysohn's lemma.

  The bounded-case sum is continuous by @ext3E-lem-uniform-limit-continuity. For
  an arbitrary continuous $f:A->RR$, let $h(t)=t/(1+abs(t))$, a homeomorphism
  from $RR$ onto $(-1,1)$ with inverse $h^(-1)(s)=s/(1-abs(s))$. Apply the
  bounded case to $h compose f$ and call the extension $G:X->[-1,1]$. The closed
  set $C={x in X:abs(G(x))=1}$ is disjoint from $A$. By Urysohn's lemma choose
  a continuous $theta:X->[0,1]$ with $theta=1$ on $A$ and $theta=0$ on $C$.
  Then $H=theta G$ satisfies $abs(H)<1$ everywhere and $H|_A=h compose f$. Set
  $
    F = h^(-1) compose H = H/(1-abs(H)).
  $
  This is continuous and agrees with $f$ on $A$, completing the unbounded case.
]

#corollary("Extending maps into a Euclidean space")[
  Let $X$ be normal, $A subset.eq X$ closed and $f : A -> RR^n$ continuous. Then $f$ extends to a continuous $F : X -> RR^n$.
] <ext3E-cor-tietze-finite>

#proof[
  Apply the unbounded case of @ext3E-thm-tietze to each of the $n$ components and reassemble, using the characteristic property of the product topology (#part-ref(<co3-thm-product-characteristic>, [the product characteristic theorem])) to conclude that the reassembled map is continuous.
]

== Partitions of Unity <ext3E-sec-partitions>

A partition of unity turns a locally finite open cover into a family of continuous functions that sums to $1$, which is how local constructions are glued into global ones.

#recall("Locally finite families and partitions of unity")[
  From #part-ref(<co3-def-paracompact>, [Part V's paracompactness and partition-of-unity definitions]), a family $(A_i)_(i in I)$ in $X$ is _locally finite_ when every $x in X$ has a neighborhood meeting $A_i$ for only finitely many $i$, and a family of functions is locally finite when the family of supports $op("supp") phi = overline({x : phi (x) != 0})$ is. A _partition of unity subordinate to_ (and indexed by) an open cover $(U_i)_(i in I)$ is a locally finite family of continuous functions $phi_i : X -> [0, 1]$ with $op("supp") phi_i subset.eq U_i$ and $sum_i phi_i (x) = 1$ for every $x in X$.
]

#lemma("Locally finite sums are continuous")[
  Let $(phi_i)_(i in I)$ be a locally finite family of continuous real-valued functions on $X$. Then $x |-> sum_i phi_i (x)$ is continuous.
] <ext3E-lem-locally-finite-sum>

#proof[
  This isolates the local-finite-sum continuity step used inline in #part-ref(<co3-thm-partition-unity>, [Part V's partition-of-unity theorem]). Fix $x in X$ and choose an open neighborhood $W$ meeting $op("supp") phi_i$ for only finitely many $i in J$; then on $W$ the sum reduces to the finite sum $sum_(i in J) phi_i$, which is continuous, and continuity is local.
]

#theorem("Partitions of unity for locally finite covers")[
  Let $X$ be normal and let $(U_i)_(i in I)$ be a locally finite open cover. Then there is a partition of unity subordinate to $(U_i)$.
] <ext3E-thm-partition-unity>

#proof[
  First shrink the cover. Notice why @ext3E-lem-shrink cannot simply be applied independently
  to each $U_i$ at once: picking smaller open subsets inside each $U_i$ separately can leave
  a gap uncovered. For a finite cover, one avoids gaps by shrinking sequentially so the
  remaining open sets always cover what is left: on $X = [0, 1]$ covered by the two
  relatively open intervals $U_1 = [0, 2 slash 3)$ and $U_2 = (1 slash 3, 1]$, first apply
  @ext3E-lem-shrink to the closed set $A_1 = X without U_2 = [0, 1 slash 3] subset.eq U_1$ to
  choose $V_1 = [0, 1 slash 2)$ with $A_1 subset.eq V_1 subset.eq macron(V_1) subset.eq U_1$
  (so $V_1 union U_2 = X$), and then apply @ext3E-lem-shrink to $A_2 = X without V_1 = [1 slash 2, 1] subset.eq U_2$
  to choose $V_2 = (5 slash 12, 1]$ with $A_2 subset.eq V_2 subset.eq macron(V_2) subset.eq U_2$,
  yielding a shrunk cover $V_1 union V_2 = X$.

  For an arbitrary locally finite open cover $(U_i)_(i in I)$ of a normal space $X$, the
  cited cover-shrinking theorem (Morris, *Topology Without Tears*, p. 308; the finite case
  is the induction in 18.901 L11 #("\u{00A7}")11.1) supplies closed sets $F_i subset.eq U_i$ with
  $
  union.big_i F_i = X.
  $
  That cover-shrinking theorem is the one external step quoted here. Once $(F_i)$ covers
  $X$, applying the single-set @ext3E-lem-shrink independently to $F_i subset.eq U_i$ gives
  open $V_i$ with $F_i subset.eq V_i subset.eq macron(V_i) subset.eq U_i$ (so $(V_i)$ still
  covers $X$), and applying @ext3E-lem-shrink once more to $macron(V_i) subset.eq U_i$ gives
  open $W_i$ with
  $
  macron(V_i) subset.eq W_i subset.eq macron(W_i) subset.eq U_i.
  $

  For each $i$ the closed sets $macron(V_i)$ and $X without W_i$ are disjoint, so Urysohn's lemma gives $phi_i : X -> [0, 1]$ with $phi_i = 1$ on $macron(V_i)$ and $phi_i = 0$ off $W_i$; then $op("supp") phi_i subset.eq macron(W_i) subset.eq U_i$, and the family $(phi_i)$ is locally finite because it is subordinate to the locally finite family $(U_i)$: a neighborhood meeting $op("supp") phi_i$ meets $U_i$. By @ext3E-lem-locally-finite-sum the sum is
  $
  sigma &= sum_i phi_i,
  $
  It is continuous, and $sigma (x) >= 1$ everywhere because $x in V_i$ for some $i$ and $phi_i = 1$ on $macron(V_i)$. Hence $psi_i = phi_i slash sigma$ is continuous, has support in $U_i$, and the functions sum to
  $
  sum_i psi_i = 1,
  $
]

#reference-note[
  The finite-cover case is 18.901 Proposition 10.3.4 (L10), proved there for manifolds; the locally finite case and the shrinking lemma for normal spaces are in Morris, *Topology Without Tears*, p. 308.
]

== Metrization <ext3E-sec-metrization>

Not every topology arises from a metric, even among compact Hausdorff spaces (@ext3E-rem-what-compactness-buys). The Urysohn metrization theorem identifies a sufficient topological condition---regularity, $T_1$, and a countable base---by embedding a second-countable normal space into the metrizable Hilbert cube $[0, 1]^NN$ and pulling back its metric.

#lemma("The Hilbert cube is metrizable")[
  On $H = [0, 1]^NN$ let $ d (x, y) = sup_(n in NN) 2^(-n) abs(x_n - y_n). $ Then $d$ is a metric on $H$ and its metric topology is the product topology.
] <ext3E-lem-hilbert-cube>

#proof[
  Every term of the family is at most $2^(-n)$, so the supremum is finite; $d >= 0$, $d (x, y) = 0$ if and only if $x = y$, and symmetry are immediate, and the triangle inequality follows from that of $abs(dot)$ on each coordinate together with the fact that the supremum of the pointwise sum of two bounded families is at most the sum of the suprema.

  Let $tau_d$ be the metric topology and $tau$ the product topology. A basic product neighborhood of $y$ has the form $W = {x : abs(x_i - y_i) < r " for" i in F}$ for a finite $F$ and $r > 0$. Choose $N in NN$ at least as large as every element of $F$ and put $delta = r 2^(-N)$. If $d (x, y) < delta$ then $2^(-i) abs(x_i - y_i) <= d (x, y) < delta$ for every $i$, so $abs(x_i - y_i) < 2^i delta = r 2^(i - N) <= r$ for $i in F$; hence $B (y, delta) subset.eq W$ and $tau subset.eq tau_d$. Conversely let $epsilon > 0$ and choose $N$ with $2^(-N) < epsilon slash 2$. The basic product neighborhood ${x : abs(x_i - y_i) < epsilon slash 2 " for" i <= N}$ is contained in $B (y, epsilon)$, because for $i > N$ one has
  $
  2^(-i) abs(x_i - y_i) <= 2^(-i) \
  &< 2^(-N) < epsilon slash 2,
  $
  and for $i <= N$ each term is less than $epsilon slash 2$ by the choice of product neighborhood. Thus the supremum is at most $epsilon slash 2 < epsilon$. Hence $tau_d subset.eq tau$ and the two topologies agree.
]

#theorem("Urysohn embedding theorem")[
  Let $X$ be a normal space with a countable base $(B_n)_(n in NN)$. Then there is an embedding $e : X -> H$ of $X$ into the Hilbert cube, that is, a homeomorphism of $X$ onto its image.
] <ext3E-thm-embedding>

#proof[
  The idea is to build a countable family of Urysohn functions separating points from closed sets and assemble them into the coordinates of a continuous, injective, relatively open map into the Hilbert cube $H$.

  _Separating family._ Enumerate the pairs $(n, m)$ with $macron(B_n) subset.eq B_m$; there are countably many. For such a pair the closed set $macron(B_n)$ and the closed set $X without B_m$ are disjoint, so Urysohn's lemma gives a continuous $f_(n,m) : X -> [0, 1]$ with $f_(n,m) = 1$ on $macron(B_n)$ and $f_(n,m) = 0$ off $B_m$. Write the resulting family as $(f_k)_(k in NN)$.

  The family has the property that for every $x in X$ and every neighborhood $U$ of $x$ there is $k$ with $f_k (x) = 1$ and $f_k = 0$ off $U$. Indeed, $U$ contains a base element $B_m$ through $x$; by @ext3E-lem-shrink applied to the closed set ${x}$ and the open set $B_m$ there is an open $V$ with $x in V subset.eq macron(V) subset.eq B_m$; and $V$ contains a base element $B_n$ through $x$. Then $macron(B_n) subset.eq macron(V) subset.eq B_m$, so the pair $(n, m)$ is in the enumeration and $f_k = f_(n,m)$ works.

  _The map._ Let $e (x) = (2^(-k) f_k (x))_(k in NN) in H$. Each component is continuous, so $e$ is continuous by the characteristic property of the product topology; the finitely indexed case is #part-ref(<co3-thm-product-characteristic>, [the product characteristic theorem]) and the general case is the same argument over a larger index set.

  _Injectivity._ If $x != y$ then $U = X without {y}$ is a neighborhood of $x$, because ${y}$ is closed in a $T_1$ space. By the property above some $f_k$ satisfies $f_k (x) = 1$ and $f_k = 0$ off $U$, so $f_k (y) = 0$ and $e (x) != e (y)$.

  _Openness onto the image._ Let $U subset.eq X$ be open and $x in U$, and choose $f_k$ with $f_k (x) = 1$ and $f_k = 0$ off $U$. The set $W = {z in e (X) : z_k > 0}$ is open in the subspace $e (X)$, being the trace of the preimage of the open set $(0, 1]$ under a projection, and it contains $e (x)$. If $z in W$ then $z = e (x')$ for a unique $x'$, and $0 < z_k = 2^(-k) f_k (x')$ forces $x' in U$; so $W subset.eq e (U)$. Hence $e (U)$ is open in $e (X)$ and $e$ is a homeomorphism onto its image.
]

#corollary("Metrization of normal spaces with a countable base")[
  A normal space with a countable base is metrizable. Explicitly, if $e$ is the embedding of @ext3E-thm-embedding then $rho (x, y) = d (e (x), e (y))$, with $d$ as in @ext3E-lem-hilbert-cube, is a metric on $X$ whose metric topology is the topology of $X$.
] <ext3E-cor-metrizable>

#proof[
  The formula defines a metric because $e$ is injective and $d$ is a metric, and the metric topology it defines is the topology pulled back from $e (X)$, which is the topology of $X$ because $e$ is an embedding. A subspace of a metric space is a metric space and the pullback of a metric along a bijection is a metric; the topology of a pullback metric under a homeomorphism is the original topology by #part-ref(<co3-thm-continuity-topological>, [the topological continuity theorem]).
]

#theorem("Urysohn metrization theorem")[
  Let $X$ be a regular $T_1$ space with a countable base. Then $X$ is metrizable.
] <ext3E-thm-metrization>

#lemma("Regular Lindelof spaces are normal")[
  Every regular $T_1$ Lindelof space is normal.
] <ext3E-lem-regular-lindelof-normal>

#proof[
  Let $A$ and $B$ be disjoint closed sets. For each $x in A$, regularity gives
  an open $U_x$ containing $x$ whose closure misses $B$. Since $A$ is Lindelof,
  choose a countable subcover $(U_n)$; similarly choose a countable cover $(V_n)$
  of $B$ by open sets whose closures miss $A$. Pad either countable cover with
  empty open sets as needed so both sequences are indexed by all positive integers. Define
  $
    U &= union_(n=1)^infinity (U_n without union.big_(k=1)^n macron(V_k)), \
    V &= union_(n=1)^infinity (V_n without union.big_(k=1)^n macron(U_k)).
  $
  Each term is open. Every point of $A$ lies in some $U_n$ and in none of the
  closures $macron(V_k)$, so $A subset.eq U$; similarly $B subset.eq V$. If a
  point belonged to terms with indices $n$ and $m$, then either $m<=n$ and the
  $U_n$ term excludes $macron(V_m)$, or $n<=m$ and the $V_m$ term excludes
  $macron(U_n)$. Thus $U$ and $V$ are disjoint open neighborhoods.
]

#proof-sketch[
  By @ext3E-cor-metrizable it suffices that $X$ is normal. Every second-countable space is Lindelof (every open cover has a countable subcover), because each point admits a base element inside a cover member and only countably many base elements exist. By @ext3E-lem-regular-lindelof-normal, $X$ is normal. Given normality, @ext3E-thm-embedding and @ext3E-cor-metrizable finish the proof.

  _What 18.901 leaves out, and what these notes add._ The 18.901 notes prove the embedding theorem as Theorem 11.4.1 of L11 #("\u{00A7}")11.4 and observe in #("\u{00A7}")11.5 that a space which is $T_1$, normal and has a countable base is metrizable, using that $RR^NN$ is metrizable while leaving the metrizability of the countable product as something "possible to also show". @ext3E-lem-hilbert-cube is that step, proved here. The regularity-to-normality implication is supplied by @ext3E-lem-regular-lindelof-normal.
]

#proposition("Separability does not suffice")[
  A separable metric space has a countable base, so a separable space with no countable base is not metrizable. The Sorgenfrey line is separable and has no countable base, and is therefore not metrizable.
] <ext3E-prop-separable>

#proof[
  If $D$ is countable and dense and
  $d$ is a metric, the balls $B (q, 1 slash n)$ for $q in D$ and
  $n >= 1$ form a countable base: for $x in U$ open choose $n$ with $B (x, 2 slash n) subset.eq U$ and then $q in D$ with $d (x, q) < 1 slash n$, and:
  $
  x in B (q, 1 slash n) subset.eq B (x, 2 slash n) \
  &subset.eq U,
  $
  The rationals are dense in the Sorgenfrey line and no countable family of half-open intervals $[a, b)$ is a base, so by the first sentence the Sorgenfrey line carries no metric. This also shows that the countable base in @ext3E-thm-metrization cannot be weakened to separability.
]

#remark("What is not covered here")[
  The metrization theorem above is the Urysohn form, and it is not the sharpest statement known. The Nagata--Smirnov theorem characterizes metrizable spaces exactly as the regular $T_1$ spaces with a $sigma$-locally finite base, that is, a base that is a countable union of locally finite families; the Bing--Nagata--Smirnov form replaces the base by a $sigma$-discrete one. Both contain @ext3E-thm-metrization as the case in which the base is itself countable, and neither is proved here; they show that a countable base is only a sufficient condition, not a characterization. Even the necessity direction---that every metrizable space admits a $sigma$-locally finite base---is nontrivial (following from paracompactness of metric spaces, or via a well-ordering refinement as in Munkres, #("\u{00A7}")40) and is omitted here. Morris covers the metrization theorems at the level used here.
] <ext3E-rem-not-covered>

== Examples Separating the Axioms <ext3E-sec-axiom-examples>

The chain $T_4 => T_3 => T_2 => T_1 => T_0$ (#part-ref(<co3-thm-separation-nested>, [the nested separation implications])) consists of four strictly one-way implications; each example recalled or verified below satisfies one axiom while failing the next.

#recall([$T_0$ without $T_1$, and $T_1$ without $T_2$])[
  The first two strictness examples appear in #part-ref(<co3-ex-separation-counterexamples>, [Part V's separation counterexamples]): the Sierpi#("\u{0144}")ski space ${0, 1}$ with open sets ${emptyset, {1}, {0, 1}}$ is $T_0$ (via ${1}$) but not $T_1$ (since ${1}$ is not closed---every open set containing $0$ also contains $1$), and the cofinite topology on an infinite set is $T_1$ (singletons have cofinite open complements) but not $T_2$ (two nonempty open sets have finite complements and hence intersect). Here we verify the upper two cases deferred by Part V.
]

#example([$T_2$ without $T_3$: the $K$-topology])[
  On $RR$ let $cal(B)$ consist of the open intervals together with the sets $(a, b) without K$, where $K = {1 slash n : n >= 1}$. These sets satisfy the base criterion, so they generate a topology, finer than the Euclidean one and therefore $T_2$, since separating a pair of points needs only two disjoint intervals. The set $U = RR without K$ is open by construction, so $K$ is closed, and $0 in.not K$. Suppose $U_0, V_0$ are disjoint open sets with $0 in U_0$ and $K subset.eq V_0$. Since $U_0$ contains a basic set through $0$, it contains $(-epsilon, epsilon) without K$ for some $epsilon > 0$. For each $n$ the set $V_0$ contains a basic neighborhood of $1 slash n$; if that basic set is an interval $(1 slash n - delta, 1 slash n + delta)$ with $delta > 0$ it contains points outside $K$, and for $n$ large enough $1 slash n < epsilon$, so it meets $(-epsilon, epsilon) without K subset.eq U_0$. A basic set of the second type cannot contain $1 slash n$, since $1 slash n in K$; so the basic set is an interval, and the preceding argument applies. So $U_0 inter V_0 != emptyset$ and $0$ cannot be separated from the closed set $K$: the space is $T_2$ but not $T_3$.
] <ext3E-ex-k-topology>

#example([$T_3$ without $T_4$: the Sorgenfrey plane])[
  The Sorgenfrey line has the topology generated by the half-open intervals $[a, b)$; it is $T_3$ and separable. The Sorgenfrey
  plane is its product with itself, and it is $T_3$ because a product of $T_3$ spaces is $T_3$. Its antidiagonal
  $L = {(x, -x) : x in RR}$ is closed and discrete, so for every $C subset.eq L$ the sets $C$ and $L without C$ are
  disjoint and closed. Let $D=QQ times QQ$, a countable
  dense subset of the plane. If the plane were normal, for each $C subset.eq L$ choose disjoint open sets $U_C,V_C$
  containing $C$ and $L without C$, respectively. The map $C |-> D inter U_C$ is an injection from the set of subsets
  of $L$ to the set of subsets of $D$: if $C,C'$ differ, choose $x in C without C'$ (interchanging them if necessary).
  Then $x in U_C inter V_(C')$, a nonempty open set, so it contains some $d in D$. This $d$ is in $D inter U_C$ but
  not $D inter U_(C')$, since $V_(C')$ is disjoint from $U_(C')$. But $L$ has cardinality continuum, so by Cantor it has
  strictly more subsets than the continuum; countable $D$ has only continuum many subsets. This contradiction shows that
  some subset $C subset.eq L$ cannot be separated from $L without C$ by disjoint open sets. Thus the plane is not normal ($T_4$), even though it is separable and
  first countable (Munkres, #("\u{00A7}")31, Example 3).
] <ext3E-ex-sorgenfrey-plane>

#remark("What the examples say about metrization")[
  Each example above also rules out a metric, because a metrizable space is $T_4$ (#part-ref(<co3-prop-metric-normal>, [the normality of metric spaces])): the Sierpi#("\u{0144}")ski space, the cofinite topology on an infinite set, the $K$-topology and the Sorgenfrey plane are not metrizable. The Sorgenfrey line is the subtler case: it is $T_3$ and even normal, so the separation axioms do not detect its non-metrizability, and @ext3E-prop-separable is what does. Metrization is a statement about countable bases and continuous functions, not about the separation hierarchy alone.
]

== The One-Point Compactification <ext3E-sec-one-point>

Compactness is not preserved by taking open subspaces, and the one-point compactification repairs this by adding a single point at infinity. It is the smallest Hausdorff compactification of a locally compact non-compact Hausdorff space, requiring local compactness and Hausdorffness (whereas general compactifications such as Stone--#("\u{010C}")ech exist for every Tychonoff space).

#recall("Locally compact Hausdorff spaces")[
  By #part-ref(<co3-def-compact-local>, [Part V's local-compactness definition]), $X$ is _locally compact_ when every $x in X$ lies in an open set $U subset.eq K$ for some compact $K subset.eq X$. Throughout this section we additionally assume $X$ is Hausdorff (so every neighborhood of $x$ in fact contains a precompact open neighborhood by #part-ref(<co3-lem-compact-hausdorff-normal>, [Part V's compact-Hausdorff lemma]) (4)).
]

#theorem("The one-point compactification")[
  Let $X$ be a locally compact Hausdorff space that is not compact, and let $X^* = X union {infinity}$ be a set with one new point, topologized by the open sets of $X$ together with the sets ${infinity} union (X without K)$ for compact closed $K subset.eq X$. Then $X^*$ is compact Hausdorff, $X$ is an open dense subspace of $X^*$, and $X^*$ is determined up to a homeomorphism fixing $X$.
] <ext3E-thm-one-point>

#proof[
  _A topology._ The stated family contains $emptyset$ (as an open subset of $X$) and $X^* = {infinity} union (X without emptyset)$ (taking the compact closed set $K = emptyset$), it is closed under finite intersections and arbitrary unions because the compact subsets of a Hausdorff space are closed and closed subsets of a compact space are compact, and $X$ is open in $X^*$ because ${infinity}$ is closed there.

  _Compactness._ Let $(W_j)_(j in J)$ be an open cover of $X^*$. Some $W_(j_0)$ contains $infinity$, so $W_(j_0) = {infinity} union (X without K)$ with $K$ compact. Then $K$ is covered by the sets $W_j inter X$ for $j in J$, so finitely many of them cover $K$, and those finitely many together with $W_(j_0)$ cover $X^*$.

  _Hausdorff._ Two points of $X$ are separated because $X$ is Hausdorff and open in $X^*$. Given $x in X$, local compactness gives a compact $K$ and an open $U$ with $x in U subset.eq K$, and then $U$ and ${infinity} union (X without K)$ are disjoint open neighborhoods of $x$ and $infinity$.

  _Open and dense._ $X = X^* without {infinity}$ is open and ${infinity}$ is not open, so $X$ is dense in $X^*$. Uniqueness: another one-point compactification is a compact Hausdorff space containing $X$ as a dense subspace, and its complement of $X$ is a single point whose neighborhoods are the complements of compact subsets of $X$, which is the topology above.
]

#example("Compactifications of familiar spaces")[
  For $X = RR$ the one-point compactification is a circle: the map is defined by
  $
  t |-> (cos(pi t slash (1 + abs(t))), sin(pi t slash (1 + abs(t)))),
  $
  extends by sending $infinity$ to $(-1,0)$ to a homeomorphism $RR^* -> S^1$. More generally $(RR^n)^* tilde.equiv S^n$ for $n >= 1$ by
  stereographic projection. The one-point compactification of an uncountable discrete space is not first countable at
  $infinity$: a countable local base would correspond to finite excluded sets cofinal among all finite subsets of $X$.
  Every singleton would then lie in one of those finite sets, so their countable union would cover $X$, impossible if
  $X$ is uncountable. For countably infinite $X$, complements of finite initial segments of an enumeration give a
  countable neighborhood base at $infinity$. If $X$ is already compact then the
  construction adds an isolated point, which is why the theorem assumes that $X$ is not compact.
] <ext3E-ex-one-point-examples>

#remark("Small and large compactifications")[
  The one-point compactification is the smallest Hausdorff compactification of a locally compact non-compact Hausdorff space $X$: for every Hausdorff compactification $Y$ containing $X$ as a dense subspace, collapsing $Y without X$ to $infinity$ defines a continuous surjection $Y -> X^*$ that restricts to the identity on $X$. At the opposite extreme is the Stone--#("\u{010C}")ech compactification, the largest compactification (mapping continuously onto every other compactification while fixing $X$), which exists for every Tychonoff space; the gap between the two measures how much of the bounded continuous function theory of $X$ extends to infinity. Neither is needed in the Core, where compactness is used only for continuous images and finite products.
]

== Exercises <ext3E-sec-exercises>

#exercise("Urysohn functions and the separation axioms")[
  Show that a $T_1$ space is normal if and only if every pair of disjoint closed sets admits a Urysohn function. Then decide, using the Sorgenfrey plane, whether $T_3$ suffices for the existence of such a function.
] <ext3E-exer-urysohn-converse>

#exercise("The one-point compactification of a discrete space")[
  Describe the one-point compactification of an infinite discrete space, decide whether it is first countable at the point at infinity, and decide whether it is metrizable.
] <ext3E-exer-one-point-discrete>

#exercise("Embedding a countable discrete space")[
  Exhibit an embedding of a countably infinite discrete space into the Hilbert cube, and explain why @ext3E-thm-embedding cannot be applied to an uncountable discrete space.
] <ext3E-exer-hilbert-cube-discrete>

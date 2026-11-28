#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note, solution, lean-source
#import "/notes/parts/05-topology-homology/lib.typ": reading-guide
#import "/notes/common/tables.typ": comparison-table
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Further Categorical Interpretations <p5-note-categorical>

#part-ref(<co4-unit-connections>, [Part IX Chapter 9, "Connecting the Structures: Comparison and Formalization"]) compares the invariants of @co4-unit-topology, @co4-unit-homology, and #part-ref(<co4-unit-functional>, [Part VI's functional-analysis chapter]) through elementary functor laws. The sections below fix the exact target categories, universal properties, and exactness failures of five constructions: the fundamental groupoid $Pi_1$ and pushout form of van Kampen's theorem, the Eilenberg--Steenrod characterization of $H_*$ on CW pairs, the derived category $op("D")(A)$ as a localization of $op("K")(A)$, group representations as $[B G, op("Vect")_k]$, and continuous duality together with non-abelianness in $op("Ban")$. Elementary functor and naturality laws are proved directly; existence and uniqueness theorems whose proofs are omitted are cited explicitly.

== Five Constructions Read Categorically <co4-xf-sec-table>
#comparison-table((
  ([$pi_1$], [the group $pi_1 (X, x_0)$, or the groupoid $Pi_1 (X)$], [covariant; invariant under based homotopy for $pi_1$, and under homotopy up to natural isomorphism for $Pi_1$], [based spaces for $pi_1$; path-connected for change of basepoint]),
  ([$H_n$], [the graded abelian group $H_* (X)$], [continuous maps, covariantly; factors through $h op("Top")$], [none on $X$; the axioms characterize the theory only on CW pairs]),
  ([$op("Ext")^n$, $op("Tor")_n$], [a graded abelian group from a resolution], [right-derived Hom (injectives in the second variable, or projectives in the first); left-derived tensor (projective/flat resolutions)], [enough injectives or projectives for Ext; projective/flat resolutions for Tor]),
  ([$X^*$], [a Banach space of bounded functionals], [bounded maps, contravariantly; $norm(T^*) = norm(T)$], [real or complex normed spaces; Hahn--Banach does not require completeness]),
  ([$op("Rep")_k (G)$], [a category, equivalently $k [G]$-modules], [$[B G, op("Vect")_k]$, contravariant in $G$: precomposition along $B f : B G -> B H$ gives restriction $op("Rep")_k (H) -> op("Rep")_k (G)$], [a field $k$ and a group $G$; semisimple when $G$ is finite and $op("char") k divides.not |G|$]),
))
The fifth row differs in kind from the first four: its value is a category rather than a single object, so its invariants concern morphisms and short exact sequences inside $[B G, op("Vect")_k]$ --- Schur's lemma constrains hom-spaces between simple objects, and Maschke's theorem forces every short exact sequence to split --- whereas the other rows output objects equipped only with a group operation, grading, or norm.

== The Fundamental Groupoid and Van Kampen <co4-xf-sec-groupoid>
#definition("The fundamental groupoid")[
  For a space $X$ the _fundamental groupoid_ $Pi_1 (X)$ has the points of $X$ as objects. A morphism $x -> y$ is a homotopy class $[gamma]$ rel endpoints of a path from $x$ to $y$; for $[gamma] : x -> y$ and $[delta] : y -> z$, composition is $[delta] compose [gamma] = [gamma dot delta]$, read "first $gamma$, then $delta$"; the identity at $x$ is $[c_x]$, and $[gamma]$ is invertible with inverse $[overline(gamma)]$. Reparametrization and homotopies rel endpoints make these data well defined and give the groupoid axioms (@co4-unit-topology). A groupoid is a category in which every morphism is invertible, so this is not a new notion of morphism but a new choice of objects: points rather than the space.
] <co4-xf-def-groupoid>
#proposition([$Pi_1$ is a functor and $pi_1$ is its automorphism group])[
  A continuous map $f : X -> Y$ defines $Pi_1 (f) : Pi_1 (X) -> Pi_1 (Y)$ by $x |-> f (x)$ on objects
  and $[gamma] |-> [f compose gamma]$ on morphisms. This is a functor $op("Top") -> op("Gpd")$. The map
  $[gamma] |-> [overline(gamma)]$ gives a canonical group isomorphism from $pi_1 (X, x_0)$ to the automorphism
  group $Pi_1 (X)(x_0, x_0)$ with multiplication given by categorical composition.
] <co4-xf-prop-groupoid-functor>
#proof[
  Well defined: a homotopy rel endpoints from $gamma$ to $gamma'$ postcomposed with $f$ gives one from
  $f compose gamma$ to $f compose gamma'$. The function $f$ sends constant paths to constant paths and
  preserves concatenation: $f compose (gamma dot delta) = (f compose gamma) dot (f compose delta)$. Identity
  maps act as identities, and successive postcompositions compose as functions do. For the last claim, the
  loop classes are the same, but the identity on classes reverses the order: Core Chapter 3 multiplies
  $[gamma] dot [delta] = [gamma dot delta]$, while $[gamma] compose [delta] = [delta dot gamma]$.
  Inversion reverses the order again and gives the stated group isomorphism.
] <co4-xf-proof-groupoid-functor>
#remark("The basepoint is an object, not a hypothesis")[
  By @co4-u1-prop-basepoint and @co4-u1-ex-basepoint-conj, a path $alpha : x_0 -> x_1$ induces an isomorphism $beta_alpha : pi_1 (X, x_1) -> pi_1 (X, x_0)$ by $[gamma] |-> [alpha dot gamma dot overline(alpha)]$, and a different $alpha$ changes it by an inner automorphism. So "the fundamental group of $X$" is defined only up to conjugacy, whereas $Pi_1 (X)$ is a genuine groupoid: choosing a basepoint is choosing an object, and the group is the automorphism group of that object.
] <co4-xf-rem-basepoint>
#theorem("Van Kampen as a pushout")[
  Let $U, V subset.eq X$ be open with $X = U union V$. Then
  #dgm-img("part4-extended-noteF-categorical-interpretations-38")
  is a pushout in $op("Gpd")$. If $U$, $V$ and $U inter V$ are path connected and $x_0 in U inter V$, then the square obtained by applying $pi_1 (-, x_0)$ is a pushout in $op("Grp")$: the group $pi_1 (X, x_0)$ is the pushout of $pi_1 (U, x_0) <- pi_1 (U inter V, x_0) -> pi_1 (V, x_0)$, the amalgamated free product.
] <co4-xf-thm-vankampen>
#reference-note[
  @co4-unit-topology proves the group form under the connectivity hypotheses (van Kampen's theorem, Hatcher
  #("\u{00A7}")1.2, Theorem 1.20); the groupoid form is due to Brown. A single basepoint can miss components of
  the intersection: cover $S^1$ by the complements of two distinct points. Both arcs have trivial fundamental
  group and so does each component of the intersection, but $pi_1 (S^1)$ is not trivial.
]

#recall([Wedge of two circles as a pushout])[
  For the wedge $X = S^1 union S^1$ meeting at $x_0$, @co4-u1-cor-wedge covers $X$ by open thickenings $U, V$ with contractible intersection $U inter V$ and deduces $pi_1 (X, x_0) tilde.equiv ZZ * ZZ$ from @co4-u1-thm-vankampen. Categorically, $pi_1 (U inter V, x_0) = 1$ reduces the pushout of $ZZ <- 1 -> ZZ$ in $op("Grp")$ to the free product, isolating the covering-space computation $pi_1 (S^1) tilde.equiv ZZ$ (@co4-unit-topology) as the only non-formal topological input.
] <co4-xf-ex-wedge>

== Homology Functors and the Eilenberg--Steenrod Axioms <co4-xf-sec-homology>
#recall([Functoriality of $H_n$ and graded homology $H_*$])[
  By @co4-u2-thm-functoriality (and @co4-u3-lem-homology-functor for complexes in any abelian category), each $H_n : op("Top") -> op("Ab")$ is a functor. Assembling these maps degreewise satisfies the identity and composition laws componentwise, making $H_*$ a functor from $op("Top")$ to graded abelian groups.
] <co4-xf-prop-homology-functor>
#theorem("The Eilenberg\u{2013}Steenrod axioms")[
  Let $h$ assign to each CW pair $(X, A)$ abelian groups $h_n (X, A)$, $n in ZZ$, and to each map of pairs homomorphisms $h_n (f)$, with $h_n ("id") = "id"$ and $h_n (g compose f) = h_n (g) compose h_n (f)$. Then $h$ is a _homology theory_ if:
  + (homotopy) $f tilde.eq g$ implies $h_n (f) = h_n (g)$;
  + (exactness) there are natural boundary maps $partial : h_n (X, A) -> h_(n-1) (A)$ for which the following sequence is exact:
    $
    dots -> h_n (A) -> h_n (X) -> h_n (X, A)\
    &-> h_(n-1) (A) -> dots
    $

  + (excision) the quotient map induces $h_n (X, A) tilde.equiv h_n (X slash A, A slash A)$ for CW pairs;
  + (dimension) $h_n ("pt") = 0$ for $n != 0$;
  + (additivity) $h_n$ of a disjoint union is the direct sum of the $h_n$ of its summands.
] <co4-xf-thm-axioms>
#theorem("Homology is determined by the axioms on CW pairs")[
  If $h$ is a homology theory on CW pairs with $h_0 ("pt") = G$ and $h_n ("pt") = 0$ for $n != 0$, then there are natural isomorphisms $h_n (X, A) tilde.equiv H_n (X, A; G)$ for every CW pair $(X, A)$ and every $n$.
] <co4-xf-thm-es-uniqueness>
#reference-note[
  Hatcher #("\u{00A7}")2.3 states the reduced form of the axioms on CW complexes, records this uniqueness theorem for CW pairs, and defers the proof to Hatcher Theorem 4.59. That singular homology satisfies the axioms is @co4-unit-homology's content. No proof of existence or uniqueness is given here. Note that uniqueness holds only on CW pairs, since excision is stated for quotient complexes, and the dimension axiom is a normalization: shifting $h$ by $k$ preserves every other axiom. Once $h_0 ("pt") = G$ is fixed, however, the axioms already suffice to compute spheres and CW complexes without re-invoking singular chains.
]
#example([Computing $h_1 (S^1)$ directly from the axioms])[
  Let $h$ be a homology theory on CW pairs with $h_0 ("pt") = G$. Applying homotopy, dimension, and additivity to the CW pair $(D^1, S^0)$ (with $D^1 tilde.eq "pt"$ and $S^0 = {-1} union.sq {1}$) gives $h_1 (D^1) = 0$, $h_0 (D^1) tilde.equiv G$, and $h_0 (S^0) tilde.equiv G plus.o G$, with the inclusion $i : S^0 -> D^1$ inducing the addition map $(x, y) |-> x + y$ (since both endpoint inclusions into $D^1$ are homotopic). Exactness of $h_1 (D^1) -> h_1 (D^1, S^0) -> h_0 (S^0) ->^(i_*) h_0 (D^1)$ then yields
  $
    h_1 (D^1, S^0) tilde.equiv ker(G plus.o G ->^(+) G) tilde.equiv G .
  $
  By excision on $D^1 \/ S^0 tilde.equiv S^1$ we get $h_1 (S^1, "pt") tilde.equiv h_1 (D^1, S^0) tilde.equiv G$. Finally, in the exact sequence $h_1 ("pt") -> h_1 (S^1) -> h_1 (S^1, "pt") -> h_0 ("pt") ->^(j_*) h_0 (S^1)$ of $(S^1, "pt")$, we have $h_1 ("pt") = 0$ and $j_*$ split injective (left-inverted by $S^1 -> "pt"$), whence $h_1 (S^1) tilde.equiv h_1 (S^1, "pt") tilde.equiv G$.
] <co4-xf-ex-es-circle>
The axioms therefore characterize homology relative to CW pairs and a choice of $h_0 ("pt") = G$, rather than constructing it: a functor $h_*$ equipped with natural connecting homomorphisms $partial : h_n (X, A) -> h_(n-1) (A)$ satisfying homotopy, exactness, excision, additivity, and dimension is determined on CW pairs up to canonical isomorphism.

== Chain Complexes, Homotopy and Localization <co4-xf-sec-localization>
#recall("Chain complexes and chain homotopy")[
  For an abelian category $A$, @co4-u3-def-chain-complex defines the category $op("Ch")(A)$ of chain complexes and chain maps, and @co4-u3-def-homotopy defines chain homotopy $f tilde.eq g$ between chain maps $f, g : C -> D$.
]
#definition("The homotopy category")[
  For an abelian category $A$, the _homotopy category_ $op("K")(A)$ has the same objects as $op("Ch")(A)$ and has the chain homotopy classes of chain maps as morphisms.
] <co4-xf-def-homotopy-category>
For $op("K")(A)$ to be a well-defined category with quotient functor $op("Ch")(A) -> op("K")(A)$, chain homotopy must be an equivalence relation compatible with composition---a property posed as @co4-u3-exer-homotopy-category (parts (a)--(b)) in @co4-unit-homalg and verified directly below.
#lemma([Chain homotopy is a congruence])[
  Homotopy is an equivalence relation on $op("Hom")(C, D)$ compatible with composition: if $f tilde.eq g$ and $f' tilde.eq g'$, then $f' compose f tilde.eq g' compose g$.
] <co4-xf-lem-congruence>
#proof[
  Reflexivity: $s = 0$. Symmetry: negate $s$. Transitivity: if $s$ realizes $f tilde.eq g$ and $t$ realizes $g tilde.eq h$, then $s + t$ realizes $f tilde.eq h$. Compatibility: if $s$ realizes $f tilde.eq g$ and $t$ realizes $f' tilde.eq g'$, then $f' compose s + t compose g$ realizes $f' compose f tilde.eq g' compose g$, because:
  $
    partial (f' s + t g) + (f' s + t g) partial\
    &= f' (partial s + s partial) + (partial t + t partial) g\
    &= f' (f - g) + (f' - g') g\
    &= f' f - g' g.
  $

] <co4-xf-proof-congruence>
#recall([$H_n$ factors through the homotopy category])[
  By @co4-u3-thm-homotopy-invariance and @co4-u3-lem-homology-functor, chain-homotopic maps induce equal maps on homology in every abelian category $A$. Because the quotient functor $op("Ch")(A) -> op("K")(A)$ is the identity on objects and sends composition of classes to classes of composites (addressing @co4-u3-exer-homotopy-category (c)), $H_n$ descends to a functor $op("K")(A) -> A$ whose composite with $op("Ch")(A) -> op("K")(A)$ is the Core homology functor.
] <co4-xf-prop-hn-factors>
#definition("Quasi-isomorphisms and the derived category")[
  A chain map is a _quasi-isomorphism_ if it induces isomorphisms on all homology groups; let $Q$ denote the class of quasi-isomorphisms. The _derived category_ is the localization $op("D")(A) = op("K")(A)[Q^(-1)]$, obtained by adjoining inverses to the maps in $Q$. Its universal property is that any functor $F : op("K")(A) -> C$ sending every quasi-isomorphism to an isomorphism factors through $op("K")(A) -> op("D")(A)$, uniquely up to unique natural isomorphism.
] <co4-xf-def-derived>
#reference-note[
  Localization at a class of morphisms is Stacks #("\u{00A7}")8; the derived category of an abelian category is Stacks,
  chapter 13 (Derived Categories). The quasi-isomorphisms in $op("K")(A)$ form a multiplicative system.
  Its calculus of fractions gives roofs $C <- W -> D$ with $C <- W$ a quasi-isomorphism; two roofs are
  identified when they have a common refinement. None of this is proved here.
]
Homology is invariant under chain homotopy, so it factors through $op("K")(A)$ and extends along $op("K")(A) -> op("D")(A)$; the derived functors of #part-ref(<co4-unit-homalg>, [Part V's homological-algebra chapter]) are the Kan extensions of $op("Hom")$ and the tensor product along this localization whenever those extensions exist [@p5-note-derived].

#remark("Why localization is the right home for derived statements")[
  $op("D")(A)$ is additive but in general not abelian. Mapping cones furnish distinguished triangles; convergence
  of a spectral sequence instead needs control of its filtration, as in @co4-xb-thm-filtered-converges.
  The objects of $op("K")(A)$ and $op("D")(A)$ are identical to those of $op("Ch")(A)$; the morphisms change.
]
== Representations as Functors <co4-xf-sec-reps>
#definition([The one-object category $B G$])[
  For a group $G$, let $B G$ be the category with one object $bullet$, with $op("Hom")(bullet, bullet) = G$, composition the group multiplication and identity the unit. A functor $B G -> op("C")$ is an object of $op("C")$ together with an action of $G$ on it.
] <co4-xf-def-bg>
Hatcher #("\u{00A7}")2.3 uses this category as the basic example of a category whose morphisms are not functions; the same construction is Part II's functor $B : op("Grp") -> op("Cat")$ on objects.
#recall([Representations as functors $B G -> op("Vect")_k$])[
  For a field $k$ and a group $G$, #part-ref(<co4-u5-prop-descriptions>, [Part IV's characterization of representations]) identifies $G$-representations $rho : G -> op("GL")_k (V)$ with functors $F : B G -> op("Vect")_k$ (via $F_rho (bullet) = V$, $F_rho (g) = rho (g)$, and conversely $rho_F (g) = F (g)$ on $F (bullet)$), and identifies intertwiners $T : V -> W$ with natural transformations via their single component $T$ at $bullet$. Because identities and composition in $[B G, op("Vect")_k]$ are taken componentwise at $bullet$, these mutually inverse correspondences give a strict isomorphism of categories $op("Rep")_k (G) tilde.eq [B G, op("Vect")_k]$ (in particular an equivalence).
] <co4-xf-thm-rep-functor>
#remark([What $B G$ does and does not carry])[
  The additive structure of $op("Rep")_k (G)$ is inherited pointwise from $op("Vect")_k$, not from $B G$: $B G$ is only a category, and direct sums, kernels and cokernels are created by $op("Vect")_k$. Correspondingly Maschke's theorem is a property of the functor category, not of $B G$: when $G$ is finite and $op("char") k divides.not |G|$, every short exact sequence in $[B G, op("Vect")_k]$ splits (#part-ref(<co4-unit-representation>, [Part IV's representation-theory chapter])), equivalently $op("Ext")^1_(k [G]) (V, W) = 0$ for all representations [@p5-note-derived]. The functor category is legitimate because $B G$ is small, with one object and one hom-set; $op("Top")$ and $op("Ban")$ are only locally small, which is why their functor categories play no role here.
]

== Duality: Exact, but Not an Involution <co4-xf-sec-dual>
#part-ref(<co4-unit-connections>, [Part IX Chapter 9, "Connecting the Structures: Comparison and Formalization"]) proves that $X |-> X^*$, $T |-> T^*$ with $(T^* f)(x) = f (T x)$ is a contravariant functor $op("Ban") -> op("Ban")$ satisfying $norm(T^*) = norm(T)$. Unlike algebraic dualization over a general ring, the continuous dual is exact on Banach short exact sequences, yet unlike finite-dimensional duality it fails to be an involution on $op("Ban")$.
#proposition([The continuous dual is exact on Banach short exact sequences])[
  Let $0 -> X ->^i Y ->^p Z -> 0$ be a short exact sequence of Banach spaces: $i$ an isometry onto a closed subspace,
  $p$ the quotient map, $Z = Y slash i (X)$. Then
  $ 0 -> Z^* ->^(p^*) Y^* ->^(i^*) X^* -> 0 $
  is exact.
] <co4-xf-prop-dual-exact>
#proof-sketch[
  The quotient norm makes $p$ contractive, so $norm(p^* f) <= norm(f)$. Conversely, given $z in Z$ with
  $norm(z) <= 1$ and $epsilon > 0$, choose a lift $y$ with $norm(y) <= 1 + epsilon$. Then
  $abs(f(z)) = abs((p^* f)(y)) <= (1 + epsilon) norm(p^* f)$. Taking the supremum over $z$ and sending
  $epsilon$ to zero shows $p^*$ is an isometry. A bounded functional on $Y$ vanishes on $i(X)$ iff it
  descends to a bounded functional on the quotient $Z$, so $op("im") p^* = op("ker") i^*$. Finally,
  $i^*$ is surjective by Hahn--Banach (18.102 #("\u{00A7}")2.2). With the quotient norm specified, this
  proof does not use the open mapping theorem.
] <co4-xf-proof-dual-exact>
By #part-ref(<co4-u6-prop-dual-functor>, [Part IX's dual-functor proposition]), the canonical evaluation $iota_X : X -> X^(**)$ defines a natural transformation $iota : "id" => (-)^(**)$ on $op("Ban")$. While #part-ref(<co4-u6-ex-dual-nonreflexive>, [Part IX's non-reflexivity example for $ell^1$]) illustrates failure of surjectivity via Banach limits, the sequence space $c_0$ yields an elementary, self-contained counterexample:
#proposition([The double dual is not the identity])[
  For $X = c_0$ the canonical evaluation $iota_X : X -> X^(**)$, $iota_X (x) (f) = f (x)$, is an isometric embedding onto a proper closed subspace; since $c_0^(**) tilde.equiv ell^infinity$, the natural transformation $iota : "id" => (-)^(**)$ is not a natural isomorphism on $op("Ban")$.
] <co4-xf-prop-double-dual>
#proof[
  $(c_0)^* tilde.equiv ell^1$ and $(ell^1)^* tilde.equiv ell^infinity$ (18.102 #("\u{00A7}")4.3), so $c_0^(**) tilde.equiv ell^infinity$. A functional on $c_0$ is a sequence $(f_n) in ell^1$, and under the identification:
  $
    iota_X (x) (f) &= sum_n x_n f_n\
  $
  This is the pairing of $x in ell^infinity$ with $f in ell^1$, so $iota_X$ is the inclusion $c_0 subset.eq ell^infinity$. It is isometric because:
  $
    norm(x)_infinity &= sup { abs(sum_n x_n f_n) : norm(f)_1 <= 1 }.
  $
  The map is not surjective because the constant sequence $bold(1)$ lies in $ell^infinity$ but not in $c_0$, and its image is closed because $c_0$ is.
] <co4-xf-proof-double-dual>
Exactness of the continuous dual is an analytic fact, and it separates $(-)^*$ from $op("Hom")_R (-, N)$, which is only left exact (#part-ref(<co4-unit-homalg>, [Part V's homological-algebra chapter])): Hahn--Banach makes restriction from a closed subspace surjective over $RR$ or $CC$. By contrast, the hypothesis $1 <= p < infinity$ in $(L^p)^* tilde.equiv L^q$ reflects failure of reflexivity rather than failure of exactness: at $p = infinity$ the natural map $L^1 -> (L^infinity)^*$ need not be surjective, since on Lebesgue $[0, 1]$ the dual contains non-countably-additive finitely additive measures not represented by $L^1$, whereas on a one-point probability space the map is surjective [#note-ref(<p5-note-lp>, [Part VI's Extended Note on Lp spaces and weak topologies])].

For finite-dimensional spaces every $iota_V$ is an isomorphism. Thus the algebraic dual gives an equivalence
$op("FinVect")_k^(op) -> op("FinVect")_k$ on the category of *finite-dimensional* $k$-vector spaces. This need
not hold for all vector spaces, nor for all Banach spaces; reflexive spaces form a proper subcategory of
$op("Ban")$.

== Additivity Without Abelianness <co4-xf-sec-ban>
#recall([$op("Ban")$ is additive but not abelian])[
  By @co4-u3-ex-banach and #part-ref(<co4-u6-prop-ban-not-abelian>, [Part IX's non-abelianness proposition]), $op("Ban")$ has zero object $0$, finite biproducts (the max-norm product $X times_infinity Y$ of @co4-u3-ex-banach and the $ell^1$-sum coproduct $X plus.o_1 Y$ are isomorphic via the bounded identity map), and abelian hom-groups with bilinear composition, yet is not abelian: the diagonal operator $(T x)_n = x_n slash n$ on $ell^1$ is bounded, injective, and has dense proper image, hence is monic and epic without being an isomorphism.
] <co4-xf-prop-ban>
#remark([Monomorphisms need not be kernels in $op("Ban")$])[
  More sharply, the dense-range monic epimorphism $T$ of @co4-u3-ex-banach is neither a kernel nor a cokernel in $op("Ban")$. Kernels of bounded linear maps are closed subspaces whereas $op("im") T$ is dense and proper, and cokernels in $op("Ban")$ are surjective quotient maps onto $Y slash overline(op("im") f)$ whereas $T$ is not surjective.
]
Failure of abelianness prevents a direct application of the abelian-category snake and five lemmas from
#part-ref(<co4-unit-homalg>, [Part V's homological-algebra chapter]). For short exact sequences of Banach spaces,
Hahn--Banach extends functionals as in @co4-xf-prop-dual-exact, and the open mapping theorem identifies
the abstract quotient with the quotient-norm space up to bounded isomorphism (see
#part-ref(<co4-unit-functional>, [Part VI's functional-analysis chapter])). The condensed probes in
#note-ref(<p5-note-condensed>, [Extended Note 5 on condensed mathematics]) give an abelian setting in which a
dense proper image can have a nonzero cokernel.

== What the Reading Buys, and What It Does Not <co4-xf-sec-limits>
Each categorical reformulation isolates what transfers formally from what requires extra input. *Naturality*: the evaluation $iota : "id" => (-)^(**)$ is natural on $op("Ban")$ and on all vector spaces, whereas $V |-> V^*$ is contravariant, so no natural identification $V tilde.equiv V^*$ exists without extra data such as a nondegenerate pairing. *Universality*: van Kampen as a pushout in $op("Gpd")$, the derived category $op("D")(A)$ as a localization, and $B G$ as a one-object category determine objects up to canonical isomorphism without computing them. *Scope limits*: functoriality transports computations without producing base values, and the Eilenberg--Steenrod axioms characterize homology only on CW pairs once $h_0 ("pt")$ is fixed. Higher-dimensional homotopy invariants appear in @p5-note-higher-homotopy, derived functors and spectral sequences in @p5-note-derived, and the condensed abelian resolution of topological non-abelianness in @p5-note-condensed.

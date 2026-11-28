#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, recall, proof, proof-sketch, reference-note, lean-source
#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/parts/09-differential-geometry/lib.typ": reading-guide
#import "/notes/common/tables.typ": comparison-table
#import "/notes/common/lean.typ": lean-snippet

= Connecting the Structures: Comparison and Formalization <co4-unit-connections>

Across Parts IV--VI and Part IX, we have repeatedly translated spaces, groups, and smooth manifolds into algebraic structures: the fundamental group $pi_1$, singular homology $H_n$, the representation category $op("Rep")_k (G)$, the continuous dual $X^*$, the Lie algebra $op("Lie")(G)$, and de Rham cohomology $H^bullet_"dR" (M)$. Whenever two objects yield non-isomorphic algebraic shadows, they cannot be isomorphic---giving sharp obstructions to topological equivalence or group isomorphism.

Yet these invariants can forget object-level structure: $RR$ and $S^1$ share a Lie algebra, $op("SU")(2)$ and $op("SO")(3)$ share both Lie algebras and real cohomology, and $CC P^2$ and $S^2 or S^4$ share all homology groups. Determining objects up to isomorphism is not the same as detecting whether a given morphism is invertible. Why do functorial invariants forget structure in different ways, and what exact domain hypotheses separate algebraic exactness from analytic closed-range obstructions?

#prerequisites[
  - *Formal Part IX Chapters 2 & 8:* The Lie functor $G |-> op("Lie")(G)$, integration on simply connected Lie groups, and $op("SU")(2) -> op("SO")(3)$ (@co4-unit-lie, @co4-u6-thm-lie-functor, @co4-u6-thm-integration, @co4-u6-thm-descend); de Rham cohomology and de Rham's comparison theorem (@dg-ch07, @dg-thm-de-rham).
  - *Formal algebraic, topological, and analytic foundations (Parts II, IV, V, VI):* Categories and functors from Part II (#part-ref(<co2-unit-categories>, [Categories]), #part-ref(<co2-unit-functors>, [Functors])); group representations, Schur's lemma, and Maschke's theorem from Part IV (#part-ref(<co4-unit-representation>, [Representation Theory]), #part-ref(<co4-u5-prop-schur>, [Schur]), #part-ref(<co4-u5-thm-maschke>, [Maschke])); $pi_1$, singular homology $H_n$, and abelian categories / exactness from Part V (#part-ref(<co4-unit-topology>, [Fundamental Group]), #part-ref(<co4-unit-homology>, [Homology]), #part-ref(<co4-unit-homalg>, [Homological Algebra])); Banach spaces, Hahn--Banach, the Open Mapping theorem, and the spectral theorem from Part VI (#part-ref(<co4-unit-functional>, [Functional Analysis])).
  - *Informal intuition (for motivation only):* Informal analogies between algebraic short exact sequences and closed-image operator sequences guide the comparison without replacing Core theorems.
]

#reading-guide((
  ([Four constructions compared],
    [Hatcher #("\u{00A7}")2.3 The Formal Viewpoint; Etingof #("\u{00A7}")2.1 What is representation theory?],
    [@co4-u6-sec-four]),
  ([Functoriality in each setting],
    [Hatcher #("\u{00A7}")1.1 and #("\u{00A7}")2.1; Etingof (LNLG) #("\u{00A7}")2.1 Lie groups; 18.102 #("\u{00A7}")2.1 Linear operators],
    [@co4-u6-sec-functoriality]),
  ([Exactness and its analytic shadow],
    [Stacks #("\u{00A7}")5 Abelian categories; 18.102 #("\u{00A7}")2.3 Cornerstones],
    [@co4-u6-sec-exactness]),
  ([What each construction requires],
    [Synthesis of the preceding Core chapters; no single source section],
    [@co4-u6-sec-assumptions]),
))

== Four constructions side by side <co4-u6-sec-four>

To compare topological, representation-theoretic, analytic, and differential-geometric invariants on common footing, we fix the categorical notion of functoriality and conservativity.

#definition("Functorial invariant")[
  Let $cal(C)$ and $cal(D)$ be categories. A *functorial invariant* is a functor
  $F : cal(C) -> cal(D)$ (or $F : cal(C)^op -> cal(D)$ in the contravariant case). It is *homotopy invariant* if homotopic morphisms have the same image, and *conservative* if $F$ reflects isomorphisms. Separately, $F$ is a *complete invariant of objects* if $F(X) tilde.equiv F(Y)$ implies $X tilde.equiv Y$.
  $
    F "homotopy invariant" &<=> forall f, g : X -> Y "in" cal(C), \
      &quad (f tilde.eq g ==> F(f) = F(g)), \
    F "conservative" &<=> forall f : X -> Y "in" cal(C), \
      &quad (F(f) "is an isomorphism in" cal(D) \
      &quad quad ==> f "is an isomorphism in" cal(C)).
  $
] <co4-u6-def-invariant>

Every functor preserves isomorphisms automatically: if $g compose f = "id"_X$ and $f compose g = "id"_Y$, then $F(g) compose F(f) = "id"_(F X)$ and $F(f) compose F(g) = "id"_(F Y)$ (for contravariant functors, the order reverses).
The two detection properties differ. For example, the forgetful functor from abelian groups to sets is conservative, because a bijective group homomorphism has a homomorphic inverse. It is not a complete invariant of objects: $ZZ slash 4 ZZ$ and $(ZZ slash 2 ZZ)^2$ have bijective underlying sets but are not isomorphic groups. The based collapse of an interval to a point shows that $pi_1$ and $H_*$ are not conservative, and the smooth collapse $RR -> {0}$ gives the same example for de Rham cohomology.

#comparison-table((
  ([$pi_1$],
    [a group $pi_1 (X, x_0)$; changes of basepoint within a path component are canonical up to inner automorphism],
    [based continuous maps, covariantly; invariant under based homotopy],
    [based spaces; path-connected for basepoint independence; locally path-connected and semilocally simply connected as well for the usual covering classification]),
  ([$H_n$],
    [a graded abelian group $H_*(X)$, functorial for all continuous maps],
    [continuous maps, covariantly; homotopy invariant],
    [no hypotheses on $X$ for singular homology; $n >= 0$]),
  ([Representations],
    [the category $op("Rep")_k (G)$; character tables in the finite complex setting],
    [group homomorphisms, contravariantly by restriction],
    [any group and field for the representation category; Maschke assumes finite $G$ and $op("char") k$ not dividing $|G|$]),
  ([Continuous dual],
    [a Banach space $X^*$ of bounded linear functionals],
    [bounded linear maps, contravariantly; preserves the operator norm],
    [a normed space; no completeness needed for Hahn--Banach or for $X^*$ to be Banach; reflexivity for the canonical evaluation map $X -> (X^*)^*$ to be surjective]),
  ([Spectrum],
    [a compact subset $sigma(T) subset CC$],
    [similarity invariant; not compatible with composition as spectral subsets],
    [a bounded operator on a complex Banach space]),
))

Part IX's two principal algebraic invariants sit alongside this table in exact parallel: the Lie functor $G |-> op("Lie")(G)$ is *covariant* on Lie groups (forgetting discrete covering kernels and disconnected components, Chapter 2), whereas de Rham cohomology $M |-> H^bullet_"dR" (M)$ is *contravariant* and homotopy invariant on smooth manifolds (agreeing with $H^bullet_"sing" (M; RR)$ by Chapter 8, while forgetting integral torsion and chain-level forms).

#example("What each invariant sees and what it misses")[
  + *$RR$ versus $S^1$ ($op("Lie")$ is blind; $pi_1, H_1, H^1_"dR"$ distinguish):* Both groups have $1$-dimensional abelian Lie algebra $RR$, yet $pi_1 (RR) = 1 != ZZ tilde.equiv pi_1 (S^1)$ and $H^1_"dR" (RR) = 0 != RR tilde.equiv H^1_"dR" (S^1)$.
  + *$op("SU")(2)$ versus $op("SO")(3)$ ($op("Lie")$ and $H^bullet_"dR"$ are blind; $pi_1$ and dimensions of irreducibles distinguish):* Both compact $3$-manifolds have isomorphic Lie algebras (@co4-u6-prop-su2-so3) and identical real cohomology $H^0 tilde.equiv H^3 tilde.equiv RR$, $H^1 = H^2 = 0$; yet $pi_1 (op("SO")(3)) tilde.equiv ZZ slash 2 ZZ != 1$. For smooth finite-dimensional complex representations, pullback along the double cover misses the spin-$1/2$ representation and all other even-dimensional irreducibles (@co4-u6-thm-descend). The abstract complex-linear abelian categories alone do not distinguish the groups: both are semisimple by averaging and have countably many simple classes with endomorphism ring $CC$, so matching the simple classes gives an equivalence. This equivalence need not preserve dimensions.
  + *$CC P^2$ versus $S^2 or S^4$ ($pi_1$ and $H_*$ are blind; cup product distinguishes):* Both spaces are simply connected with $H_0 tilde.equiv H_2 tilde.equiv H_4 tilde.equiv ZZ$ and zero otherwise, yet $CC P^2$ has a nontrivial cup square $alpha^2 != 0$ in $H^4 (CC P^2; ZZ)$ whereas all products of positive-degree classes on $S^2 or S^4$ vanish.
  + *$ell^1$ versus $ell^2$ (reflexivity separates Banach duals):* Both are separable Banach spaces, yet $(ell^2)^* tilde.equiv ell^2$ is reflexive while $(ell^1)^* tilde.equiv ell^infinity$ is non-separable, obstructing any isometric isomorphism.
] <co4-u6-ex-invariants-blindspots>

The spectrum $sigma(T)$ is defined for endomorphisms $T : X -> X$, not for arbitrary bounded maps between different spaces. It is invariant under similarity and defines an assignment on similarity classes, but spectral subsets alone do not determine composition: with $A = B = op("diag")(1, 2)$ and $B' = op("diag")(2, 1)$, one has $sigma(B) = sigma(B')$ while $sigma(A B) = {1, 4}$ and $sigma(A B') = {2}$. Also, equality of spectra does not imply similarity: the identity and a nontrivial Jordan block at $1$ have the same spectrum. Part VI uses the spectrum as an invariant of a single bounded operator (#part-ref(<co4-unit-functional>, [Functional Analysis])).

#remark("Invariants are relative to a choice of morphisms")[
  Whether $pi_1$ is a functor depends on the category. On based spaces and based
  maps it is a functor to $op("Grp")$; on unbased spaces and arbitrary continuous
  maps there is no induced homomorphism without a choice of path, and one must
  pass to the fundamental groupoid. The same space therefore "has" different
  invariants depending on which maps are declared to be morphisms. This is the
  content of Part II's warning that a universal construction is only defined
  relative to a category.
] <co4-u6-rem-relative>

== Functoriality, precisely <co4-u6-sec-functoriality>

We now line up the exact variance and proof mechanism of the four structural functors across Parts IV--VI.

#remark("Fundamental-group functoriality")[
  The fundamental group is covariantly functorial on based spaces, and based-homotopic maps induce the same
  homomorphism; see #part-ref(<co4-u1-thm-functor>, [Part V Chapter 3's
  fundamental-group functor theorem and proof]).
] <co4-u6-thm-pi1-functor>

For singular homology, functoriality holds already at the level of singular chains before
passing to homology and requires no choice of basepoint.

#remark("Singular homology functoriality")[
  Singular homology is covariantly functorial by
  #part-ref(<co4-u2-thm-functoriality>, [Part V Chapter 4's singular-homology
  functor theorem and proof]). Homotopy invariance is proved in
  #part-ref(<co4-u2-thm-homotopy-invariance>, [Part V Chapter 4's
  homotopy-invariance theorem]).
] <co4-u6-thm-homology-functor>

Representations behave differently: the assignment $G |-> op("Rep")_k (G)$ is functorial in the group, but *contravariantly*, because a group homomorphism $phi : G -> H$ pulls a representation of $H$ back to $G$ by precomposition.

#proposition("Restriction of representations")[
  Let $phi : G -> H$ be a group homomorphism and $k$ a field. There is a functor
  $op("Res")_phi : op("Rep")_k (H) -> op("Rep")_k (G)$ sending a representation
  $rho : H -> op("GL")_k (V)$ to $rho compose phi$, and an intertwiner
  $T : V -> W$ to the same linear map. Consequently $G |-> op("Rep")_k (G)$ is a
  contravariant functor from groups to categories.
] <co4-u6-prop-restriction>

#proof[
  $rho compose phi$ is a homomorphism because both factors are, and it is a
  representation on the same vector space. If $T$ intertwines $rho$ and $rho'$,
  then for every $g in G$, $T (rho (phi (g)) v) = rho' (phi (g)) (T v)$, so $T$
  intertwines the restrictions. Functoriality is immediate: $op("Res")_"id"$ is
  the identity functor, and composition satisfies
  $
    op("Res")_(psi compose phi) = op("Res")_phi compose op("Res")_psi.
  $
  The reversal of order is exactly contravariance.
]

For the category of all $k[G]$-modules (no finite-dimensional restriction), this representation functor reflects group isomorphisms when functors between the module categories are considered up to natural isomorphism. Indeed, if $op("Res")_phi$ is an equivalence, its left adjoint $k[H] times.o_(k[G]) (-)$ has invertible unit. At the regular module $k[G]$, that unit is the group algebra map $k[G] -> k[H]$ induced by $phi$. It takes the basis $G$ to the basis elements indexed by $phi(g)$, so its bijectivity forces $phi$ to be bijective. This argument uses the regular module, which need not be finite-dimensional.

#example("Restricting representations from S_3 to A_3")[
  Let $iota : A_3 arrow.hook S_3$ be the inclusion of the alternating group of order $3$ into the symmetric group of order $6$. Under $op("Res")_iota : op("Rep")_CC (S_3) -> op("Rep")_CC (A_3)$:
  - the nontrivial $1$-dimensional sign representation $op("sgn")$ of $S_3$ restricts to the *trivial* representation of $A_3$ (two distinct irreducibles of $S_3$ collapse under restriction);
  - the irreducible $2$-dimensional standard representation $V_2$ of $S_3$ (acting on ${(z_1, z_2, z_3) in CC^3 : z_1 + z_2 + z_3 = 0}$) remains $2$-dimensional, yet becomes *reducible* over $A_3$---splitting into the two $1$-dimensional characters sending the $3$-cycle $(1 thin 2 thin 3)$ to $zeta_3 = e^(2 pi i / 3)$ and $zeta_3^2$.
  Thus restriction is functorial yet preserves neither irreducibility nor isomorphism classes of irreducibles.
] <co4-u6-ex-restriction-s3>

#remark("The one-object category, again")[
  Part II's functor $B : op("Grp") -> op("Cat")$ sends $G$ to the one-object
  category $B G$ and a homomorphism $phi$ to the functor $B phi$. A functor
  $B G -> op("Vect")_k$ is precisely a representation of $G$, and a natural
  transformation between two such functors is precisely an intertwiner. #part-ref(<co4-unit-representation>, [Part IV Chapter 6])
  proves this correspondence; @co4-u6-prop-restriction is the same statement seen
  from the group side, and contravariance is simply precomposition with $B phi$.
] <co4-u6-rem-bg>

On Banach spaces, passing to bounded linear functionals $X^* = B(X, RR)$ (or $CC$) is likewise contravariant and preserves the operator norm exactly via Hahn--Banach.

#recall("Hahn\u{2013}Banach norm extension")[
  By #part-ref(<co4-unit-functional>, [Part VI Chapter 8]), for any nonzero vector $y$ in a normed space $Y$ over $RR$ or $CC$, there exists a bounded linear functional $f in Y^*$ with $norm(f) = 1$ and $f(y) = norm(y)$.
]

#proposition("The continuous dual is a contravariant functor")[
  Let $op("Ban")$ be the category of Banach spaces and bounded linear maps. The
  assignment $X |-> X^*$ with the operator norm, and $T |-> T^*$ where
  $(T^* f)(x) = f(T x)$, is a contravariant functor $op("Ban") -> op("Ban")$.
  Moreover $norm(T^*) = norm(T)$ and $T^(**) compose iota_X = iota_Y compose T$,
  where $iota_X : X -> X^(**)$ is the canonical evaluation map $iota_X (x)(f) = f(x)$.
] <co4-u6-prop-dual-functor>

*Proof strategy.* Boundedness of $T^*$ is immediate from submultiplicativity $|f(T x)| <= norm(f) norm(T) norm(x)$; the reverse inequality $norm(T) <= norm(T^*)$ chooses a unit-norm Hahn--Banach functional peaking on $T x$ for each $norm(x) <= 1$.

#proof[
  Linearity of $T^*$ is immediate from $(T^* f)(x) = f(T x)$. Boundedness gives
  $
    abs((T^* f)(x)) = abs(f(T x)) <= norm(f) norm(T) norm(x),
  $
  so $norm(T^* f) <= norm(T) norm(f)$, hence $norm(T^*) <= norm(T)$. Conversely,
  for any $x in X$ with $norm(x) <= 1$ and $T x != 0$, Hahn--Banach (#part-ref(<co4-unit-functional>, [Part VI Chapter 8])) yields
  $f in Y^*$ with $norm(f) = 1$ and $f(T x) = norm(T x)$; then
  $norm(T x) = abs((T^* f)(x)) <= norm(T^*)$. This bound is automatic when $T x = 0$, so taking the supremum gives $norm(T) <= norm(T^*)$.
  Contravariance and naturality follow directly by evaluating at vectors and functionals:
  $
    ((S compose T)^* f)(x) &= f(S(T x)) = ((T^* compose S^*) f)(x), \
    (T^(**) (iota_X (x)))(g) &= iota_X (x)(T^* g) = g(T x) = (iota_Y (T x))(g).
  $
]

The norm equality $norm(T^*) = norm(T)$ uses Hahn--Banach, which requires the
scalar field to be $RR$ or $CC$ but not completeness of $X$; by contrast,
surjectivity of the canonical evaluation $iota_X : X -> X^(**)$ requires reflexivity, hence completeness. The algebraic dual is an exact functor on all vector spaces, yet it ignores norm and continuity.

On $op("Ban")$, the continuous dual is conservative. If $T^*$ is an isomorphism, every $g in X^*$ with $norm(g) <= 1$ has a preimage $f$ with $norm(f) <= norm((T^*)^(-1))$. Taking the supremum of $abs(g(x)) = abs(f(T x))$ and using Hahn--Banach gives $norm(x) <= norm((T^*)^(-1)) norm(T x)$. Thus $T$ is injective with closed range by completeness. The range must also be dense: otherwise Hahn--Banach supplies a nonzero $f in Y^*$ vanishing on the range, contrary to injectivity of $T^*$. Hence $T$ is an isomorphism.

#example("Dualizing an inclusion and non-reflexivity")[
  Let $T : ell^1 arrow.hook ell^2$ be the continuous inclusion ($norm(x)_2 <= norm(x)_1$, so $norm(T) = 1$ since $norm(e_1)_2 = norm(e_1)_1 = 1$). Its dual map $T^* : (ell^2)^* -> (ell^1)^* tilde.equiv ell^infinity$ sends a Hilbert functional $y in ell^2$ to the same sequence $y in ell^infinity$ (also with norm $norm(T^*) = 1$), embedding $ell^2$ onto a proper subspace of $ell^infinity$. Meanwhile, the canonical evaluation $iota_(ell^1) : ell^1 -> (ell^1)^(**) tilde.equiv (ell^infinity)^*$ is isometric yet *not* surjective: Banach limits on $ell^infinity$ produce functionals not represented by any sequence in $ell^1$.
] <co4-u6-ex-dual-nonreflexive>

== Exactness and its analytic shadow <co4-u6-sec-exactness>

#recall("Abelian categories and the Open Mapping theorem")[
  By #part-ref(<co4-unit-homalg>, [Part V Chapter 5]), in an *abelian category* (such as $k[G]$-modules or chain complexes), every morphism has a kernel and cokernel, and every morphism that is both monic and epic is an isomorphism. By #part-ref(<co4-unit-functional>, [Part VI Chapter 8]), the *Open Mapping theorem* guarantees that a bounded linear operator between Banach spaces is an isomorphism iff it is bijective.
]

Homological algebra is the theory of exact sequences in abelian categories. Two
of our theories sit inside an abelian category: chain complexes of abelian groups or
modules, and representations of a group over a field (which are modules over $k[G]$). The target category $op("Grp")$ of $pi_1$ is not additive, whereas $op("Ban")$ is additive yet fails to be
abelian because a bounded injection can have a dense, non-closed image.

#proposition("Banach spaces are additive but not abelian")[
  The category $op("Ban")$ of Banach spaces and bounded linear maps is additive:
  its hom-sets are abelian groups under pointwise addition, composition is
  bilinear, and finite products and coproducts exist (the $ell^1$-sum with norm
  $norm((x, y)) = norm(x) + norm(y)$ is both). It is not abelian: there is a
  morphism that is both monic and epic but not an isomorphism:
  $
    &exists X, Y in op("Ban"), exists T : X -> Y, \
    &quad (T "is monic and epic" "and" \
    &quad not exists S : Y -> X, (S compose T = "id"_X and T compose S = "id"_Y)).
  $
] <co4-u6-prop-ban-not-abelian>

*Proof strategy.* Verify additivity directly from pointwise vector-space operations, then exhibit the diagonal scaling operator $(T x)_n = x_n / n$ on $ell^1$: it is injective and has dense image (making it both monic and epic in $op("Ban")$), yet $(1 / n^2)$ escapes its image because the formal preimage $(1 / n)$ fails to lie in $ell^1$.

#proof[
  Additivity is checked directly from the vector-space operations and the
  triangle inequality. For the failure, take $T : ell^1 -> ell^1$ given by
  $(T x)_n = x_n / n$. It is bounded ($norm(T) = 1$) and injective ($x_n / n = 0 => x_n = 0$), so it is monic. Its image
  contains every finitely supported sequence (since $e_k = T(k e_k)$), hence is dense in $ell^1$. For any Banach
  space $Z$, if bounded maps $S, R : ell^1 -> Z$ satisfy $S compose T = R compose T$, then they agree on
  this dense image and therefore everywhere by continuity; thus $T$ is epic. Yet
  $(1 / n^2)_(n >= 1)$ belongs to $ell^1$ ($sum_(n=1)^oo 1 / n^2 = pi^2 / 6 < oo$) and is not in the image, since its only
  possible preimage is $(1 / n)_(n >= 1)$, whose $ell^1$-norm diverges. So $T$ is not an
  isomorphism, and an abelian category---where every monic epimorphism is an
  isomorphism---cannot contain this morphism.
] <co4-u6-proof-ban>

#example("Dense range versus closed image in practice")[
  In the proof of @co4-u6-prop-ban-not-abelian, notice *why* $T$ fails to violate the Open Mapping theorem: $T$ is injective with dense image, yet *not surjective*, because its image is not closed! Explicitly, the partial-sum truncations
  $
    y^((N)) = sum_(k=1)^N k^(-2) e_k = T(sum_(k=1)^N k^(-1) e_k) in op("im")(T)
  $
  converge in $ell^1$ to $y = (1 / n^2)$, whereas their preimages $x^((N)) = sum_(k=1)^N k^(-1) e_k$ blow up in $ell^1$-norm ($sum_(k=1)^N 1 / k -> oo$). By contrast, in the abelian category $op("Rep")_k (G)$, every injective and surjective $k[G]$-linear map is automatically an isomorphism of representations.
] <co4-u6-ex-dense-vs-closed>

The kernel of $T : X -> Y$ in $op("Ban")$ is the closed subspace $ker T$ with its inherited norm. The cokernel is the Banach quotient $Y slash overline(op("im") T)$, so the categorical image (kernel of the cokernel) is the closure of the range. A sequence can therefore be exact in this categorical sense without closed ranges: the dense-range scaling map above gives such a sequence $0 -> ell^1 ->^T ell^1 -> 0$.

In *strict* short exact sequences of Banach spaces,
 $0 -> U ->^(i) V ->^(p) W -> 0,$
 the map $i$ identifies $U$ with the closed kernel of $p$ and $p$ identifies the quotient $V slash i(U)$ with $W$ by a bounded isomorphism. The Open Mapping theorem gives these bounded inverses for a sequence with $i$ injective, $p$ surjective and $i(U) = ker p$. The identifications need not be isometries with the original norms.

#remark("Where the analogy stops")[
  The functor $B(X, -)$ is left exact on strict short exact sequences: for a closed subspace
  $U subset V$ with quotient $W = V slash U$, the sequence
  $0 -> B(X, U) -> B(X, V) -> B(X, W)$ is exact, by the same argument as for
  $op("Hom")_R (M, -)$ in Part V Chapter 5. It is not right exact in general: the quotient
  map $V -> W$ need not admit a bounded linear section. For
  $U = c_0 subset ell^infinity = V$ with quotient map $p : ell^infinity -> ell^infinity slash c_0$, take $X = W = ell^infinity slash c_0$: lifting $op("id")_W in B(W, W)$ to $B(W, ell^infinity)$ is equivalent to $p$ admitting a bounded linear section, which fails by a theorem of Phillips (Sobczyk's theorem guarantees such a projection in separable Banach superspaces, so it does not apply to $ell^infinity$). Thus $B(W, ell^infinity) -> B(W, ell^infinity slash c_0)$ is not surjective and the sequence of Hom-spaces fails to be exact on the right.
  This obstruction can also be studied through right derived functors for the strict exact structure on Banach spaces. There are enough injectives for this structure: Hahn--Banach embeds every $Y$ isometrically by evaluation into $ell^infinity(B_(Y^*))$, where $B_(Y^*)$ is the closed dual unit ball. Spaces $ell^infinity(I)$ are injective for closed embeddings because one can extend each coordinate functional by Hahn--Banach with a uniform bound.
] <co4-u6-rem-analogy>

In a chain complex, exactness is the algebraic condition
$op("im") partial_(n+1) = op("ker") partial_n$, and homology measures its failure.
In $op("Ban")$, strict exactness also requires the image to be closed. For a bounded operator $T : X -> Y$ between Banach spaces that may have a nonzero kernel (for instance, the projection $RR^2 -> RR$, $(x, y) |-> x$, which has closed range even though $inf_(norm(x)=1) norm(T x) = 0$), closedness of $op("im") T$ is governed not by the ordinary minimum modulus, but by the *reduced minimum modulus*
$ gamma(T) = inf { norm(T x) / op("dist")(x, ker T) : x in X without ker T }, $
the minimum modulus of the induced injection $X slash ker T -> Y$ (which reduces to $inf_(norm(x)=1) norm(T x)$ when $T$ is injective, as in @co4-u6-ex-dense-vs-closed): by the Open Mapping theorem, $op("im") T$ is closed iff $gamma(T) > 0$. Here $gamma(0) = infinity$ by the empty-infimum convention.
One can also embed Banach spaces and suitable topological abelian groups into an abelian category of sheaves on profinite test spaces. Full faithfulness applies, for instance, to topological abelian groups with compactly generated underlying spaces in the ordinary theory, and to metrizable ones in the light variant. In the condensed category, dense-range maps such as $T$ can retain nonzero cokernels; see #note-ref(<p5-note-condensed>, [Part V's Extended Note on condensed mathematics]) for this example and the role of hard analytic estimates in the theory of liquid modules.

#remark("Smooth manifolds as locally ringed spaces and smooth probes")[
  Part IX defines smooth manifolds through coordinate atlases (@dg-ch01), whereas Part X defines schemes as *locally ringed spaces* covered by affine opens (#part-ref(<ag-c7-def-scheme>, [Part X Chapter 7])). The two perspectives coincide on smooth manifolds: equipping a smooth manifold $M$ with its sheaf $C^infinity_M$ of smooth real-valued functions makes $(M, C^infinity_M)$ a locally ringed space (the stalk $C^infinity_(M, p)$ is a local ring whose unique maximal ideal consists of germs vanishing at $p$) locally isomorphic to $(RR^n, C^infinity_(RR^n))$, and morphisms of locally ringed spaces over $RR$ recover precisely the smooth maps $M -> N$. Equally, by the functor-of-points viewpoint developed in #note-ref(<p5-note-condensed>, [Part V's Extended Note on condensed mathematics]), $M$ is determined by the sheaf $U |-> C^infinity (U, M)$ of smooth probes from Euclidean open sets $U subset.eq RR^k$, and tangent vectors as derivations of $C^infinity_(M, p)$ mirror algebraic tangent vectors probed by $op("Spec")(k[epsilon] slash (epsilon^2))$.
] <co4-u6-rem-lrs-probes>

== What each construction requires <co4-u6-sec-assumptions>

Every major theorem across Parts IV--VI and Part IX fails once a key hypothesis is dropped, as recorded in the ledger below.

#comparison-table((
  ([Fundamental group],
    [basepoint independence],
    [path-connected $X$],
    [$pi_1 (X, x_0) tilde.equiv pi_1 (X, x_1)$ only up to conjugacy; for non-path-connected $X$ the groups at different components may differ]),
  ([Van Kampen],
    [identification of $pi_1$ of a union],
    [two path-connected open sets with nonempty, path-connected intersection],
    [the naive formula for a connected intersection does not apply to $S^1$ covered by two open arcs whose intersection has two components]),
  ([Covering classification],
    [based connected covers correspond to subgroups of $pi_1$; unbased connected covers to their conjugacy classes],
    [path-connected, locally path-connected, semilocally simply connected],
    [without semilocality the subgroup--covering correspondence fails]),
  ([Homology],
    [vanishing and computation],
    [no hypothesis for singular homology; $H_0$ needs path components],
    [$H_n$ of a point vanishes for $n > 0$ because the chain complex is exact there]),
  ([$op("Ext")$ and $op("Tor")$],
    [derived functors],
    [an abelian category with enough projectives or injectives],
    [over a general abelian category, enough projectives need not exist]),
  ([Maschke],
    [complete reducibility],
    [finite $G$ and $op("char") k divides.not |G|$],
    [in characteristic $p$ dividing $|G|$, the two-dimensional representation of $C_p$ by a unipotent Jordan block is reducible but not decomposable]),
  ([Schur],
    [endomorphism algebra of an irreducible],
    [$k$ algebraically closed and $V$ finite-dimensional],
    [over $RR$ the rotation representation of $ZZ slash 4 ZZ$ on $RR^2$ is irreducible with endomorphism algebra $CC$]),
  ([Hahn--Banach],
    [extension of functionals],
    [the analytic form needs only a sublinear bound; the normed form gives norm-preserving extension],
    [the extension is not unique in general]),
  ([Open mapping],
    [bounded inverse],
    [complete domain and codomain; bounded bijection for the inverse theorem (bounded surjection for open mapping)],
    [on incomplete spaces a continuous bijection can have discontinuous inverse]),
  ([Spectral theorem],
    [orthonormal eigenbasis],
    [compact, self-adjoint, Hilbert space over $RR$ or $CC$],
    [for a general bounded self-adjoint operator one needs the projection-valued measure form, not an eigenbasis]),
  ([Lie functor],
    [uniqueness and existence of global integration],
    [connected source for uniqueness; also simply connected source for existence for every Lie-algebra homomorphism],
    [$RR$ and $S^1$ have isomorphic Lie algebras but are not isomorphic; a nonzero map of Lie algebras from $S^1$ to $RR$ cannot integrate]),
))

#example("Two hypothesis failures worked out explicitly")[
  + *Maschke without coprime characteristic:* Take $G = C_2 = {1, g}$ over $k = FF_2$ ($op("char") FF_2 = 2$ divides $|C_2|$) acting on $V = FF_2^2$ by $rho(g) = mat(1, 1; 0, 1)$. The line $W = FF_2 e_1$ is $G$-invariant. Any complementary $1$-dimensional subspace would be spanned by $v = (a, 1)^T$, yet $rho(g) v = (a + 1, 1)^T != v$ and $rho(g) v != 0$, so no $G$-invariant complement exists.
  + *Schur without algebraic closure:* Take $G = C_4$ generated by $R_(pi / 2) = mat(0, -1; 1, 0)$ acting on $V = RR^2$. Since $R_(pi / 2)$ has no real eigenvalues, $V$ is irreducible over $RR$. Every matrix $mat(a, -b; b, a)$ commutes with $R_(pi / 2)$, so $op("End")_(C_4)(RR^2) tilde.equiv CC != RR$.
] <co4-u6-ex-hypothesis-failures>

== Formalization in Lean <co4-u6-sec-lean>

Each of the four constructions has a Core chapter with a kernel-checked Lean fragment; the sources
live under `lean/Structural/`, complementing the Part IX geometry files `SmoothMaps.lean` (Chapter 1) and `DifferentialForms.lean` (Chapter 3). The fragments are deliberately small---a
definition plus one or two theorems, occasionally three---and the textbook claims
only what the checked declarations say. This is the same discipline as Part II's
Lean chapter: a Lean statement is a statement about a formal model, not a certificate that the model matches informal expectation.

The Lean fragment below formalizes the identification of a $k$-representation of
$G$ with a $k[G]$-module and expresses complete reducibility as the existence of
invariant complements.

#lean-source("/lean/AlgebraAndRepresentation/RepresentationTheory.lean", "co4-rep")
#lean-snippet("/lean/AlgebraAndRepresentation/RepresentationTheory.lean", "co4-rep")

Three formalization gaps separate the prose theorems from what mathlib currently
provides.

+ *The Lie correspondence is not formalized.* mathlib has Lie algebras and Lie
  groups as separate structures, and it has the Lie algebra of a Lie group, but
  the integration theorem of #ref(<co4-u6-thm-integration>)---the equivalence between
  connected simply connected Lie groups and their Lie algebras---is not available
  as a checked statement. Chapter 2 therefore states it as a theorem with a sketch
  and cites Etingof (LNLG) #("\u{00A7}")8.1 and Lee Ch. 20.
+ *The smooth-manifold bridge is partial.* There is a substantial manifold
  library, but the chain from a smooth manifold to its de Rham complex and then
  to singular cohomology is not developed to the point where the comparison of
  Chapter 8 could be checked end to end.
+ *The analytic spectral theorem is only partly formalized.* mathlib has bounded
  linear operators and Hilbert spaces, and it does have the compact self-adjoint
  spectral theorem---but in the dense-span form, "the supremum of the eigenspaces
  is dense" (`spectralTheorem_compact_selfAdjoint`, displayed in Part VI Chapter 8's region
  `co4-hilbert`), not in the eigenbasis enumeration of Part VI Chapter 8's statement. The
  enumeration theorem is what these notes prove; the Lean library reaches the same
  mathematical content one step earlier.

These are formalization gaps, not mathematical gaps: the statements compared here
are theorems with proofs or explicit citations, and the Lean fragments are
evidence for the parts that are machine-checked, not a substitute for the rest.

Taken together, this comparison closes Part IX: functors send geometric and algebraic structure to invariants. Which objects and morphisms they distinguish depends on the categories, and the comparison and exactness theorems depend on explicit topological, algebraic, or completeness hypotheses.

#key-idea[
  Functorial invariants preserve isomorphisms, but distinguishing objects and reflecting isomorphisms are separate questions. For example, the Lie functor misses covering kernels, while the continuous dual on Banach spaces reflects isomorphisms. In exactness arguments, distinguish categorical image from closed-range conditions and check which hypotheses and proofs apply to each category.
]

== Exercises <co4-u6-exercises>

#exercise("Functors preserve isomorphism (foundational)")[
  Let $F : cal(C) -> cal(D)$ be a functor and $f : X -> Y$ an isomorphism in
  $cal(C)$. Show that $F(f)$ is an isomorphism in $cal(D)$, with inverse
  $F(f^(-1))$. Deduce that a homeomorphism induces isomorphisms on fundamental groups
  at corresponding basepoints and on homology, and that isomorphic groups have
  equivalent categories of finite-dimensional representations over a field.
] <co4-u6-exer-functor-iso>

#exercise("Basepoints and conjugation")[
  Let $f : (X, x_0) -> (Y, y_0)$ be a based homotopy equivalence. Show that
  $pi_1 (f)$ is an isomorphism. Then let $g : X -> Y$ be a homotopy equivalence
  (not necessarily basepoint-preserving) with $y_0$ in the path component of
  $g(x_0)$, and show that $pi_1 (g) : pi_1 (X, x_0) -> pi_1 (Y, g(x_0))$ is an
  isomorphism, giving an isomorphism $pi_1 (X, x_0) tilde.equiv pi_1 (Y, y_0)$ after
  identifying $pi_1 (Y, g(x_0))$ with $pi_1 (Y, y_0)$ by conjugation along a
  path.
] <co4-u6-exer-basepoint>

#exercise("The line and the circle")[
  Show that $op("Lie")(RR)$ and $op("Lie")(S^1)$ are isomorphic Lie algebras and
  that $RR$ and $S^1$ are not isomorphic Lie groups. Which hypothesis of the
  integration theorem fails, and what is the resulting covering map?
] <co4-u6-exer-line-circle>

#exercise("Additive but not abelian")[
  Verify that the category of Banach spaces and bounded linear maps is additive,
  and that the inclusion from $(C[0, 1], norm(dot)_infinity)$ into
  $(L^1[0, 1], norm(dot)_1)$ is monic and epic but not an isomorphism. Why does
  this not contradict the abelian-category axiom that every monic epimorphism is
  an isomorphism?
] <co4-u6-exer-ban>

#exercise("Descent for the double cover")[
  Show that the two-dimensional standard representation of $op("SU")(2)$ does
  not descend to $op("SO")(3)$, while the three-dimensional adjoint
  representation does. Identify the element of $op("SU")(2)$ that obstructs the
  descent.
] <co4-u6-exer-descent>

#exercise("What homology forgets")[
  Show that $H_*(CC P^2 ; ZZ)$ and $H_*(S^2 or S^4 ; ZZ)$ are isomorphic as
  graded abelian groups, but that the spaces are not homotopy equivalent. Which
  invariant in #note-ref(<p5-note-higher-homotopy>, [Part V's Extended Note "Higher Homotopy, Cohomology and Further Homology"]) separates them, and why does $pi_1$ not?
] <co4-u6-exer-homology-forgets>

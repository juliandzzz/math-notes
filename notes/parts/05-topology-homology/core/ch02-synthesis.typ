#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, proof, proof-sketch, recall, reference-note, solution, lean-source
#import "/notes/parts/05-topology-homology/lib.typ": reading-guide
#import "/notes/common/tables.typ": data-table
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Structural Synthesis <co3-unit-synthesis>

Across Part IV and Chapter 1, the same construction names keep returning in different settings: subsets and subobjects, quotients, cartesian products, and "free" objects built from a set of generators. At first sight, the algebraic worlds of groups, rings, modules, and vector spaces look much like the geometric worlds of metric and topological spaces. Yet arguments that succeed in one setting misfire without warning in another: quotienting a metric space can destroy distances altogether; the integer inclusion $ZZ arrow.r.hook QQ$ determines every map out of $QQ$ as if it were surjective, even though it misses every non-integer fraction; and the continuous bijection $[0, 1) -> S^1$ has no continuous inverse.

What structural features of a mathematical universe---its choice of maps, its zero objects, its quotients, and its products---explain when an argument transfers unchanged across subjects and when it breaks? Rather than re-proving theorems separately in each domain, this chapter compares seven concrete categories built from sets, algebra, and topology to isolate the exact mechanisms behind universal constructions and their failures.

#prerequisites[
  - *Formal Part II Core:* Categories, morphisms, monomorphisms, epimorphisms, and initial/terminal objects (#part-ref(<co2-unit-categories>, [Part II Chapter 1])); functors, full/faithful/essentially surjective functors, and equivalences (#part-ref(<co2-unit-functors>, [Part II Chapter 2])); products, coproducts, equalizers, and limits (#part-ref(<co2-unit-limits>, [Part II Chapter 4])); and adjoint functors (#part-ref(<co2-unit-adjunctions>, [Part II Chapter 5])).
  - *Formal Part IV Core:* Groups, normal subgroups, and quotients (#part-ref(<co3-unit-groups>, [Part IV Chapter 1])); unital rings, ideals, and quotient rings (#part-ref(<co3-unit-rings>, [Part IV Chapter 2])); and modules, vector spaces, bases, and free modules (#part-ref(<co3-unit-modules>, [Part IV Chapter 3])).
  - *Formal Part V Chapter 1:* Metric spaces, topological spaces, subspace/product/quotient topologies, and separation axioms (@co3-unit-topology).
  - *Informal intuition (for motivation only):* Familiar coordinatewise operations on tuples and gluing intervals or spaces by equivalence relations motivate the categorical comparisons without replacing formal proofs.
]

#reading-guide((
  ([Seven categories and zero objects], [Part II Ch. 1, 4; Part IV Ch. 1--3; Part V Ch. 1], [@co3-sec-syn-table]),
  ([Morphisms and forgetful functors], [Part II Ch. 2; Part V Ch. 1], [@co3-sec-syn-morphisms]),
  ([Subobjects and quotients], [Part IV Ch. 1--3; Part V Ch. 1], [@co3-sec-syn-subobjects]),
  ([Products and coproducts], [Part II Ch. 4; Part V Ch. 1], [@co3-sec-syn-products]),
  ([Universal properties and free objects], [Part II Ch. 5; Part IV Ch. 3], [@co3-sec-syn-adjunctions]),
  ([Mono + epi vs. iso and abelianness], [Part II Ch. 1; Hatcher #("\u{00A7}")1.2 (free products)], [@co3-sec-syn-limits]),
  ([Shared mechanisms and diagnostic checklist], [Synthesis of Parts II, IV, and V], [@co3-sec-syn-shared]),
))

Because no single textbook compares all seven categories side by side, every proposition below is proved directly from the Core definitions of Parts II, IV, and V Chapter 1, with any omitted completeness facts isolated explicitly in reference notes.

== Seven Categories at a Glance <co3-sec-syn-table>

Before comparing constructions, we fix the exact objects and morphisms of each of the seven categories. Changing the morphism convention on the *same* underlying objects---for instance, requiring ring maps to preserve $1$, or replacing continuous maps between metric spaces by distance-nonincreasing maps---immediately alters initial objects, products, and quotients.

#definition("The seven categories")[
  $op("Set")$, sets and all functions; $op("Grp")$, groups and homomorphisms; $op("Ring")$, unital rings and *unital* homomorphisms ($phi (1) = 1$, #part-ref(<co3-def-ring-hom>, [the definition of a unital ring homomorphism])), not assumed commutative; $op("Mod")_R$, left modules over a fixed ring $R$ with $R$-linear maps (#part-ref(<co3-def-module>, [the definition of a module])); $op("Vect")_K = op("Mod")_K$ for a field $K$ (#part-ref(<co3-def-vector-space>, [the definition of a vector space])); $op("Met")$, metric spaces with finite distances and *short* (distance-nonincreasing) maps, $d_Y (f x, f y) <= d_X (x, y)$, written $op("Met")_"cont"$ when the morphisms are continuous maps instead; $op("Top")$, spaces and continuous maps (@co3-def-topology). The full subcategory of $op("Met")$ on spaces of diameter at most $1$ is $op("Met")_1$, and the constructions of #part-ref(<co3-sec-syn-products>, [the product comparison in Part V's synthesis]) are computed there.
] <co3-def-syn-seven>

Taking short maps as the morphisms of $op("Met")$ makes the isomorphisms bijective isometries rather than homeomorphisms (@co3-sec-syn-morphisms) and forces the categorical product to carry the sup metric rather than any topologically equivalent metric (@co3-prop-syn-products). The table below summarizes the resulting structural landscape.

#data-table(
  (
    [$op("Set")$], [sets], [all functions], [$emptyset$], [${star}$], [cartesian product], [disjoint union], [not pointed; every equivalence relation is a quotient],
    [$op("Grp")$], [groups], [homomorphisms], [$1$], [$1$], [direct product], [free product $G ast H$], [pointed (zero object $1$), not additive; kernels and cokernels exist],
    [$op("Ring")$], [unital rings], [unital homomorphisms], [$ZZ$], [zero ring $0$], [$R times S$], [free product $A ast_ZZ B$], [no zero object (@co3-syn-zero-object); not additive, not abelian],
    [$op("Mod")_R$], [$R$-modules], [$R$-linear maps], [$0$], [$0$], [direct product], [direct sum], [pointed, additive, abelian; kernels are the submodules],
    [$op("Vect")_K$], [$K$-spaces], [$K$-linear maps], [$0$], [$0$], [direct product], [direct sum], [abelian; finite-dimensional objects classified by dimension],
    [$op("Met")$], [metric spaces], [short maps], [$emptyset$], [${star}$], [sup metric], [none in general], [neither complete nor cocomplete; not cartesian closed],
    [$op("Top")$], [spaces], [continuous maps], [$emptyset$], [${star}$], [product topology], [disjoint union], [complete and cocomplete; not pointed; bijective is not iso],
  ),
  columns: (1.15fr, 0.9fr, 1.35fr, 0.7fr, 0.9fr, 1.0fr, 1.1fr, 1.45fr),
  header: ([Category], [Objects], [Morphisms], [Initial], [Terminal], [Product], [Coproduct], [Note]),
  size: 8pt,
  inset: 4pt,
)

Two entries require qualification beyond the table. In $op("Ring")$, the coproduct of $A$ and $B$ is the free product $A ast_ZZ B$ even when $A$ and $B$ are commutative, because target rings need not be commutative; restricting to commutative unital rings forces images from the two factors to commute and replaces the coproduct by $A times.o_ZZ B$. In $op("Set")$, $op("Top")$, and $op("Met")$, the empty map out of $emptyset$ satisfies the morphism axioms vacuously, while ${star}$ receives a unique constant map; because $emptyset$ and ${star}$ are not isomorphic, none of these three categories has a zero object.

#remark([The zero object in $op("Ring")$])[
  With *unital* homomorphisms $op("Ring")$ has no zero object. The initial object is $ZZ$, since $n |-> n dot 1_S$ is the only unital homomorphism out of it, and the terminal object is the zero ring $0$, since the only map into $0$ is $a |-> 0$ and it is unital because $0 = 1$ there; the two are not isomorphic, because a unital homomorphism $0 -> ZZ$ would send $1$ to $1 != 0$. The opposite impression comes from the convention of *non-unital* rings and homomorphisms not preserving $1$ (see the remark on unital rings in #part-ref(<co3-unit-rings>, [Part IV's chapter on rings and fields])): there the zero ring is a zero object and the kernel is an ideal, and the hom-sets are not abelian groups under pointwise addition, since $(f + g)(x y)$ differs from $(f + g)(x)(f + g)(y)$ by the cross terms.
] <co3-syn-zero-object>

== Morphisms and Forgetful Functors <co3-sec-syn-morphisms>

#recall("Functors, faithfulness, fullness, and isomorphisms")[
  By #part-ref(<co2-unit-categories>, [Part II Chapter 1]) and #part-ref(<co2-unit-functors>, [Chapter 2]), a functor $U : cal(C) -> cal(D)$ is *faithful* when $op("Hom")(X, Y) -> op("Hom")(U X, U Y)$ is injective, *full* when surjective, and *essentially surjective* when every object of $cal(D)$ is isomorphic to some $U X$; it is an *equivalence* when it has all three properties. A morphism is an *isomorphism* if it has a two-sided inverse inside $cal(C)$.
]

Each of the seven categories admits a forgetful functor $U : cal(C) -> op("Set")$ retaining the underlying set and function.

#proposition("The forgetful functors are faithful")[
  For the six structured categories the forgetful functor to $op("Set")$ is faithful, since a morphism is a function. It is not full, except for $op("Mod")_R$ when $R = 0$: set maps need not preserve the algebraic operations, be continuous, or be short, according to the category. When $R = 0$, every unital $R$-module is zero, so the forgetful functor is full. On $op("Set")$ the functor is the identity, which is full and essentially surjective. The functors $op("Grp") -> op("Set")$, $op("Ring") -> op("Set")$, $op("Mod")_R -> op("Set")$ and $op("Vect")_K -> op("Set")$ are not essentially surjective because $emptyset$ is not the underlying set of a group, ring or module, and $op("Met")_"cont" -> op("Top")$ because not every space is metrizable.
] <co3-prop-syn-forgetful>

Because $U$ is faithful but not full, keeping the exact same objects while changing which functions count as morphisms alters both the hom-sets and which maps are invertible.

#example("Same objects, different morphisms in Met and Ring")[
  + *$op("Met")$ with short maps vs. continuous maps:* Let $d$ be the Euclidean metric on $RR$ and $d' (x, y) = abs(arctan x - arctan y)$ (@co3-ex-same-topology-different-uniform). The identity map $(RR, d') -> (RR, d)$ is a homeomorphism, hence an isomorphism in $op("Met")_"cont"$ and $op("Top")$. Yet in $op("Met")$ it is not even a morphism, since $d' (0, n) < pi slash 2$ while $d (0, n) = n -> infinity$ violates shortness. Conversely, $(RR, d) -> (RR, d')$ is short (because $abs(arctan x - arctan y) <= abs(x - y)$ by the mean value theorem) and bijective, yet not an isomorphism in $op("Met")$.
  + *$op("Ring")$ with and without $1$:* The zero map $ZZ -> ZZ$, $n |-> 0$, is a morphism of non-unital rings and not of unital $op("Ring")$. Thus categorical kernels exist in the non-unital category and not in $op("Ring")$ (@co3-syn-zero-object). The fiber over $0$ of a unital homomorphism $phi : R -> S$ is an ideal rather than a unital subring because $phi(r x) = phi(r) phi(x) = 0$ closes the fiber under multiplication by $R$ while excluding $1$ whenever $S != 0$.
  + *What "isomorphism" means:* In $op("Set")$, $op("Grp")$, $op("Ring")$ and $op("Mod")_R$, a bijective morphism is automatically an isomorphism; in $op("Met")$ an isomorphism is a bijective isometry, and in $op("Top")$ it is a homeomorphism, so the continuous bijection $[0, 1) -> S^1$ (@co3-ex-continuous-bijection) is not an isomorphism.
] <co3-ex-syn-morphisms>

== Subobjects and Quotients <co3-sec-syn-subobjects>

A subobject of $X$ is an isomorphism class over $X$ of monomorphisms into $X$. In the algebraic categories here, monomorphisms are injective homomorphisms and can be represented by substructures. In $op("Top")$ and $op("Met")$ monomorphisms are also injective, but need not be topological embeddings or isometries onto the restricted metric: the domain topology or metric is part of the subobject data.

#proposition("Monos are injective; algebraic subobjects are substructures")[
  In all seven categories a morphism $f : X -> Y$ is a monomorphism if and only if it is injective:
  $
    &(forall Z, forall g, h : Z -> X, (f compose g = f compose h ==> g = h)) \
    &quad <=> quad (forall x, x' in X, (f (x) = f (x') ==> x = x')).
  $
  Hence the subobjects of a set are subsets, of $G$ in $op("Grp")$ subgroups, of $R$ in $op("Ring")$ unital subrings, and of $M$ in $op("Mod")_R$ or $V$ in $op("Vect")_K$ submodules or subspaces. In $op("Top")$ they are isomorphism classes over $X$ of injective continuous maps, not necessarily topological embeddings. In $op("Met")$ they are isomorphism classes over $X$ of injective short maps; the domain metric need only dominate the metric restricted from $X$, so restricted-metric inclusions do not represent every subobject.
] <co3-prop-syn-mono>

#proof[
  If $f$ is injective and $f compose g = f compose h$ then $g = h$ pointwise. Conversely let $f (x) = f (y)$ with $x != y$. In $op("Set")$, $op("Top")$ and $op("Met")$ the two maps from the one-point space sending the point to $x$ and to $y$ have the same composite; in $op("Grp")$ and $op("Mod")_R$ the two maps $ZZ -> G$ (respectively $R -> M$) sending $1$ to $x$ and to $y$ do; in $op("Ring")$ use the free unital associative ring on one generator (namely $ZZ[t]$), with maps sending its generator to $x$ and $y$. A unital subring contains $1$ because the inclusion is unital.
]

#example("Monomorphisms that are not embeddings in Top and Met")[
  In $op("Top")$, the identity map $(RR, tau_"disc") -> (RR, tau_"eucl")$ is injective and continuous, hence a monomorphism, yet not a topological embedding because its inverse to the image with the Euclidean subspace topology is discontinuous. In $op("Met")$, for the Euclidean metric $d$ the identity map $(RR, 2 d) -> (RR, d)$ is injective and short, yet not an isometry onto the restricted metric. Both represent subobjects distinct from the standard subspace or metric-restriction inclusion.
] <co3-ex-syn-nonembedding>

In $op("Ring")$, a proper ideal is not a subobject of $R$ because it omits $1$ and therefore lacks a unital inclusion, although it is a subobject of $R$ as an abelian group and as a left $R$-module (#part-ref(<co3-def-submodule>, [the definition of a submodule])). Only the whole ring is both an ideal and a unital subring: subrings classify subobjects in $op("Ring")$, whereas ideals classify kernels and ring quotients.

#example([$ZZ subset.eq QQ$: a subring that is not an ideal, and a group quotient that is not a ring quotient])[
  The inclusion $iota : ZZ arrow.r.hook QQ$ is injective and unital, so $ZZ$ is a subring and a subobject of $QQ$. It is not an ideal: $2 in ZZ$, $1 slash 3 in QQ$, and $2 dot (1 slash 3) = 2 slash 3 in.not ZZ$. Hence $QQ slash ZZ$ is a quotient in $op("Grp")$ and not in $op("Ring")$: a unital homomorphism $pi : QQ -> QQ slash ZZ$ would have $pi (1) = 1 != 0$, while $pi (2) = 0$ and $pi (2) dot pi (1 slash 2) = pi (1) = 1$. The subgroup $ZZ$ has no quotient ring; what would have to be quotiented is the ideal it generates, which is $QQ$.
] <co3-ex-syn-z-in-q>

*The rule for quotients.* A structure-compatible equivalence relation gives a quotient, but its coequalizer presentation depends on the category. In $op("Set")$ every equivalence relation has a quotient, and every surjection is the coequalizer of the two projections of its kernel pair. In $op("Top")$ the same set quotient, given the final topology, has the quotient universal property (@co3-def-quotient-space, @co3-thm-quotient-characteristic), though it may lose separation --- the line with two origins is not Hausdorff (@co3-thm-quotient-not-hausdorff). In $op("Grp")$ and $op("Mod")_R$, quotients by normal subgroups and submodules are cokernels; in unital $op("Ring")$, quotients by ideals are universal among unital homomorphisms that kill the ideal, although the ideal inclusion is not generally a morphism in that category. The compatible equivalence relations in these algebraic categories correspond to normal subgroups, ideals and submodules respectively (#part-ref(<co3-def-ideal>, [the definition of an ideal]), #part-ref(<co3-lem-quotient-well-defined>, [the quotient-ring construction])).

In $op("Met")$, by contrast, forming a topological quotient can destroy metrizability altogether.

#proposition("The topological quotient of a metric space need not be metrizable")[
  Let $X = RR times {0, 1}$ with $d ((x, i), (y, j)) = abs(x - y)$ when $i = j$ and $abs(x - y) + 1$ otherwise, and let $tilde$ identify $(x, 0)$ with $(x, 1)$ for $x != 0$, leaving the two origins distinct. Then $X slash tilde$ with the quotient topology is not metrizable, so it is not the underlying space of any metric quotient.
] <co3-prop-syn-met-quotient>

#proof[
  Let $q$ be the quotient map; the points $q (0, 0)$ and $q (0, 1)$ are distinct. If $U$ is an open neighborhood of $q (0, 0)$ then $q^(-1) (U)$ is open and contains $(0, 0)$, hence all $(x, 0)$ with $abs(x) < epsilon$, so by saturation the classes $q (x, 0) = q (x, 1)$ for $0 < abs(x) < epsilon$ lie in $U$. Symmetrically every open neighborhood $V$ of $q (0, 1)$ contains $q (x, 1) = q (x, 0)$ for all small $x != 0$. Hence $U inter V != emptyset$ for all such $U, V$: the two origins are not separated by open sets, the space is not Hausdorff, and by #part-ref(<co3-prop-metric-normal>, [the normality of metric spaces]) it is not metrizable.
]

To build quotients *inside* $op("Met")$, one cannot merely take the quotient topology: any short map $h : Y -> Z$ satisfying $h compose f = h compose g$ forces $h (f x) = h (g x)$ and also satisfies the triangle inequality across alternating jumps $a = x_0 tilde y_0, x_1 tilde y_1, dots, x_n tilde y_n = b$, so $d_Z (h (a), h (b)) <= sum_(i=0)^(n-1) d_Y (y_i, x_(i+1))$. Minimizing over all such chains defines the quotient pseudometric---and then collapses points at zero pseudodistance.

#proposition("Coequalizers in metric spaces")[
  Let $f, g : X -> Y$ be short maps in $op("Met")$, and let $tilde$ be the smallest equivalence relation on $Y$ containing $f (x) tilde g (x)$ for every $x in X$. A chain from $a$ to $b$ is a finite list of the form
  $ a = x_0 tilde y_0, x_1 tilde y_1, dots, x_n tilde y_n = b. $
  Taking the infimum over all such chains, define
  $ d_q ([a], [b]) = inf sum_(i=0)^(n-1) d_Y (y_i, x_(i+1)). $
  This is a pseudometric on $Y slash tilde$. Identifying pairs at $d_q$-distance zero gives a metric space $Y_q$, and the quotient map $q : Y -> Y_q$ is a coequalizer of $f$ and $g$ in $op("Met")$.
] <co3-prop-met-coequalizer>

#proof[
  Replacing the first or last endpoint by an equivalent representative does not affect the admissible costs, by transitivity of $tilde$. A chain with no jumps has cost zero from a class to itself. Reversing chains, or joining two chains at a common intermediate class, gives symmetry and the triangle inequality after taking infima. The chain with $x_0 = y_0 = a$ and $x_1 = y_1 = b$ shows $d_q ([a], [b]) <= d_Y (a, b)$, so the pseudometric is finite and $q$ is short. Since $f (x) tilde g (x)$, one has $q compose f = q compose g$.

  Let $h : Y -> Z$ be short with $h compose f = h compose g$. Then $h$ is constant on $tilde$-classes, and along any chain,
  $ d_Z (h (a), h (b)) <= sum_(i=0)^(n-1) d_Y (y_i, x_(i+1)). $
  Taking the infimum shows that $h$ is constant on zero-distance classes and induces a short map $overline(h) : Y_q -> Z$. It is unique because $q$ is surjective.
]

#example("Metric coequalizer collapsing distinct points")[
  In the setting of @co3-prop-syn-met-quotient, take $Y = RR times {0, 1}$ and $tilde$ identifying $(x, 0)$ with $(x, 1)$ for $x != 0$. For the two distinct origins $a = (0, 0)$ and $b = (0, 1)$ and any $epsilon > 0$, the chain $(0, 0) tilde (0, 0)$, $(epsilon, 0) tilde (epsilon, 1)$, $(0, 1) tilde (0, 1)$ has cost $d ((0, 0), (epsilon, 0)) + d ((epsilon, 1), (0, 1)) = 2 epsilon$. Taking $epsilon -> 0$ gives $d_q ([(0, 0)], [(0, 1)]) = 0$, so $Y_q$ identifies the two origins and returns a single copy of $(RR, abs(dot))$, whereas $op("Top")$ keeps them separate and loses metrizability. Thus the forgetful functor $op("Met") -> op("Top")$ does not preserve coequalizers.
] <co3-ex-syn-met-coequalizer>

#remark("Why quotients behave differently in Met")[
  A quotient needs a structure-compatible relation, and "compatible" is a statement about operations. A metric is not an operation on $X$ but a real-valued function $X times X -> RR$, so nothing prevents identifications from forcing two unglued points arbitrarily close together: algebraic categories answer with normal subgroups, ideals, or submodules, $op("Set")$ and $op("Top")$ admit every equivalence relation, and $op("Met")$ must identify zero-pseudodistance points to remain metric.
]

== Products and Coproducts <co3-sec-syn-products>

#recall("Products and coproducts")[
  By #part-ref(<co2-def-products>, [Part II Chapter 4]), a product of $X$ and $Y$ is a terminal cone $P -> X, Y$, and a coproduct is an initial cocone $X, Y -> Q$.
]

Finite products exist in all seven categories and are carried by the cartesian product of underlying sets. Coproducts, by contrast, take different forms --- disjoint union in $op("Set")$ and $op("Top")$, free product in $op("Grp")$ and $op("Ring")$, direct sum in $op("Mod")_R$ and $op("Vect")_K$ --- and fail to exist in general in $op("Met")$. They do exist in the bounded subcategory $op("Met")_1$.

#definition("Product and coproduct")[
  A *product* of $X$ and $Y$ is an object $P$ with projections $pi_1 : P -> X$ and $pi_2 : P -> Y$ through which every pair of maps into $X$ and $Y$ factors uniquely:
  $
    forall Z, forall f : Z -> X, forall g : Z -> Y, \
    quad exists! h : Z -> P, (pi_1 compose h = f and pi_2 compose h = g).
  $
  Dually, a *coproduct* is an object $Q$ with inclusions $iota_1 : X -> Q$ and $iota_2 : Y -> Q$ through which every pair of maps out of $X$ and $Y$ factors uniquely:
  $
    forall Z, forall f : X -> Z, forall g : Y -> Z, \
    quad exists! h : Q -> Z, (h compose iota_1 = f and h compose iota_2 = g).
  $
] <co3-def-syn-product>

#dgm-img("part3-core-unit06-synthesis-247")

#dgm-img("part3-core-unit06-synthesis-254")

#proposition("Products are computed componentwise")[
  In $op("Set")$, $op("Grp")$, $op("Ring")$, $op("Mod")_R$ and $op("Vect")_K$ the product is the cartesian product with the componentwise structure and the projections. In $op("Top")$ it is the cartesian product with the product topology. In $op("Met")$ it is the cartesian product with $d ((x, y), (x', y')) = max(d_X (x, x'), d_Y (y, y'))$, and the projections are short.
] <co3-prop-syn-products>

#proof[
  In each algebraic case the coordinatewise candidate is an object: a product of groups is a group componentwise, of rings a ring with identity $(1, 1)$ (#part-ref(<co3-thm-product-ring>, [the product ring construction])), of modules a module. The map $h (z) = (f (z), g (z))$ is a morphism because $f$ and $g$ are, and any $h$ satisfying the two equations has that form. For $op("Met")$ the metric is forced: the projections short give $max <= d$, and the pairing of the two projections short gives $d <= max$, so $d = max$, and the universal property holds because
  $ max(d_X (f z, f z'), d_Y (g z, g z')) <= d_Z (z, z'). $
]

#example("Max, sum and Euclidean metrics on a product")[
  On $RR^2$ the metrics $d_infinity$, $d_1$ and $d_2$ of @co3-ex-euclidean induce the same topology, so all three give the product in $op("Top")$, and only $max$ gives it in $op("Met")$ with the given projections: for $d_1$, the diagonal pairing $z |-> (z, z)$ from $(RR, abs(dot))$ stretches distances by $2$ and is not short. Nor are $d_infinity$ and $d_2$ isometric: in $(RR^2, d_infinity)$, $(1, -1)$ and $(1, 1)$ have distance $2$ and infinitely many midpoints $(1 + t, 0)$ ($t in [-1, 1]$) at distance $1$ from both, whereas in $(RR^2, d_2)$ any two points at distance $2$ have a unique midpoint at distance $1$ from both. On $RR^2$ the metrics $d_1$ and $d_infinity$ *are* isometric, via $(x, y) |-> (x + y, x - y)$.
] <co3-ex-syn-product-metric>

*Proof strategy.* For each category, construct the coproduct object from the elements required to receive maps from both factors without imposing extra relations: disjoint union in $op("Set")$ and $op("Top")$, reduced words in $op("Grp")$, noncommutative polynomials/words in $op("Ring")$, direct sums in $op("Mod")_R$, and distance-$1$ separation in $op("Met")_1$.

#proposition("Coproducts")[
  The coproduct is the disjoint union in $op("Set")$ and in $op("Top")$ (with the sum topology, in which the summands are open), the free product $G ast H$ in $op("Grp")$, the free product $A ast_ZZ B$ in $op("Ring")$, the direct sum in $op("Mod")_R$ and $op("Vect")_K$, and in $op("Met")_1$ the disjoint union with $d (x, y) = 1$ for $x$, $y$ in different summands. In $op("Met")$ no coproduct of two nonempty spaces exists.
] <co3-prop-syn-coproducts>

#proof[
  For sets and spaces the union with the inclusions has the universal property by cases, the sum topology being the final topology for the two inclusions. For groups, $G ast H$ is the set of reduced words with concatenation and cancellation; a pair of homomorphisms extends by evaluating letter by letter. For unital rings, the free product has the universal property for arbitrary pairs of unital homomorphisms. In the category of commutative unital rings, a pair $f : A -> C$, $g : B -> C$ instead gives the bilinear map $(a, b) |-> f(a) g(b)$ and hence the unique ring homomorphism $A times.o_ZZ B -> C$ extending both maps. For modules the direct sum is the submodule of finitely supported families, and a pair of linear maps extends by finite sums. For $op("Met")_1$, given short $f : X -> Z$, $g : Y -> Z$ define $k$ by cases: within a summand shortness is that of $f$ or $g$, and across summands $d (x, y) = 1 >= d_Z (f x, g y)$ because $Z$ has diameter at most $1$, which is where the hypothesis is used. No smaller constant works for all targets, and $0$ would not be a metric.

  In $op("Met")$, fix $x in X$, $y in Y$ and suppose a coproduct $Q$ exists with coprojections $i, j$. For every $c > 0$, the constant maps $X -> RR$ with value $0$ and $Y -> RR$ with value $c$ are short. The induced map $Q -> RR$ would force $c <= d_Q (i (x), j (y))$ for all $c$, contradicting finiteness of this distance.
]

#example("Comparing products and coproducts on concrete objects")[
  For $G = H = ZZ$, the product in $op("Grp")$ is the abelian group $ZZ^2$ (with $(1, 0) + (0, 1) = (0, 1) + (1, 0)$), whereas the coproduct is the nonabelian free group $ZZ ast ZZ = F_2$, where the generators $a$ and $b$ do not commute; in $op("Mod")_ZZ = op("Ab")$, forcing commutativity makes $ZZ plus.o ZZ = ZZ^2$ coincide with the product. In $op("Ring")$, the product $ZZ times ZZ$ has zero divisors $(1, 0) dot (0, 1) = (0, 0)$, whereas the coproduct $ZZ ast_ZZ ZZ tilde.equiv ZZ$ is the initial ring itself and is an integral domain.
] <co3-ex-syn-prod-coprod>

#proposition([$op("Met")$ is neither complete nor cocomplete])[
  In $op("Met")$ the coproduct of $RR$ with itself does not exist, and neither does the product of the countably many copies of $RR$; hence $op("Met")$ is neither cocomplete nor complete. The full subcategory $op("Met")_1$ has, by contrast, all small limits and colimits: products use the supremum metric, coproducts use distance $1$ between summands, and equalizers and coequalizers use the subspace and pseudometric constructions of @co3-sec-syn-subobjects. A coequalizer can identify points at zero pseudodistance in addition to the points identified by the set-theoretic coequalizer.
] <co3-prop-syn-met-complete>

#proof[
  The missing coproduct follows from @co3-prop-syn-coproducts. If $P$ were a product of the spaces $RR_n = RR$ then $P = product_(n in NN) RR$ as a set, since $op("Hom")({star}, -)$ preserves limits, but $n = d (0, n) <= d_P (0, e)$ for $e = (n)_n$ and every $n$, so again infinite. In $op("Met")_1$ the same constructions with $max$ and with the constant distance $1$ stay finite, and the constructions named in the statement give the general limits and colimits.
]

Even worse, neither $op("Met")$ nor $op("Met")_1$ admits internal function spaces (exponentials $Y^X$) for every pair $X, Y$.

#proposition([$op("Met")$ is not cartesian closed])[
  In $op("Met")$ the functor $- times RR$ has no right adjoint.
] <co3-prop-syn-met-not-cc>

#proof[
  If $(-)^(RR)$ existed then the underlying set of $Y^(RR)$ would be $op("Hom")(RR, Y)$, because:
  $
    op("Hom")({star}, Y^(RR)) &tilde.equiv op("Hom")({star} times RR, Y)\
    &tilde.equiv op("Hom")(RR, Y)
  $
  as sets. Evaluation $e : Y^(RR) times RR -> Y$ would be short, and the product metric is the max, so for all $f, g$ and $x$:
  $
    d_Y (f x, g x) &= d_Y (e (f, x), e (g, x))\
    &<= d_(Y^(RR)) (f, g).
  $
  With $Y = RR$, $f = "id"$ and $g = -"id"$ the left side is $2 abs(x)$, unbounded, so no finite $d_(Y^(RR)) (f, g)$ exists.
]

*Proof strategy.* Even in diameter at most $1$, construct three short maps $f, g, h : X -> Y$ on a two-point space $X$ with $d (f, g) <= 0.05$ and $d (g, h) <= 0.05$ forced by short currying on fibers, while shortness of evaluation forces $d (f, h) >= 0.45$, breaking the triangle inequality.

#proposition("The bounded metric category is not cartesian closed")[
  Let $X = {x, z}$ with $d_X (x, z) = 0.4$, and let $Y = [0, 0.45]$. Define short maps $f, g, h : X -> Y$ by
  $
    (f (x), f (z)) = (0, 0.4), \
    (g (x), g (z)) = (0.05, 0.4), \
    (h (x), h (z)) = (0.1, 0.45).
  $
  In $op("Met")_1$ there is no exponential object $Y^X$.
] <co3-prop-met1-not-cartesian-closed>

#proof[
  Let $Z = {u, v}$ with $d_Z (u, v) = 0.05$. The maps $F_1, F_2 : Z times X -> Y$ with sections $F_1 (u, -) = f$, $F_1 (v, -) = g$, and $F_2 (u, -) = g$, $F_2 (v, -) = h$ are short for the max product metric $d_(Z times X) ((z_1, x_1), (z_2, x_2)) = max(d_Z (z_1, z_2), d_X (x_1, x_2))$:
  - within a single $Z$-fiber ($u$ or $v$ fixed), the input distance is $0.4$ and the output distance is at most $0.4$ by shortness of the sections $f, g, h$;
  - across $Z$-fibers with the same $X$-coordinate ($x$ or $z$), the input distance is $max(0.05, 0) = 0.05$, while the output differences at $x$ and $z$ are $(0.05, 0)$ for $F_1$ (from $(abs(f(x) - g(x)), abs(f(z) - g(z)))$) and $(0.05, 0.05)$ for $F_2$ (from $(abs(g(x) - h(x)), abs(g(z) - h(z)))$), all at most $0.05$;
  - across $Z$-fibers with distinct $X$-coordinates ($x$ vs $z$), the input distance is $max(0.05, 0.4) = 0.4$, and all output distances are at most $0.4$ ($0.4$ and $0.35$ for $F_1$; $0.4$ and $0.3$ for $F_2$).
  If an exponential $E = Y^X$ existed in $op("Met")_1$, its underlying set would be $op("Hom")(X, Y)$ as in @co3-prop-syn-met-not-cc, and currying $F_1, F_2$ would give short maps $Z -> E$, hence
  $ d_E (f, g) <= 0.05 and d_E (g, h) <= 0.05. $
  Shortness of evaluation, applied to $(f, x)$ and $(h, z)$, gives
  $ 0.45 = d_Y (f (x), h (z)) <= max(d_E (f, h), 0.4). $
  Thus $d_E (f, h) >= 0.45$, contradicting the triangle inequality:
  $ 0.45 <= d_E (f, h) <= d_E (f, g) + d_E (g, h) <= 0.1. $
]

The obstruction is intrinsic: currying needs the hom-sets to be objects, and the sup metric on the set of short maps fails to keep evaluation short across different points of $X$, which restricting to $op("Met")_1$ does not repair.

== Universal Properties and Free Objects <co3-sec-syn-adjunctions>

#recall("Adjoint functors and triangle identities")[
  By #part-ref(<co2-def-adjunction>, [Part II Chapter 5]), $F : cal(D) -> cal(C)$ is left adjoint to $U : cal(C) -> cal(D)$ ($F tack.l U$) when $op("Hom")_cal(C) (F S, M) tilde.equiv op("Hom")_cal(D) (S, U M)$ naturally in $S$ and $M$, equivalently via natural transformations $eta : 1_cal(D) => U F$ (unit) and $epsilon : F U => 1_cal(C)$ (counit) satisfying $U epsilon_M compose eta_(U M) = "id"$ and $epsilon_(F S) compose F eta_S = "id"$.
]

Each free construction in Part IV's Chapters 1--3 --- free groups, free modules, vector spaces with a given basis, and free unital associative rings --- is a left adjoint $F : op("Set") -> cal(C)$ to the corresponding forgetful functor $U : cal(C) -> op("Set")$.

#definition("Free\u{2013}forgetful adjunction")[
  Let $U : cal(C) -> op("Set")$ be a functor. A *left adjoint* functor $F : op("Set") -> cal(C)$ (written $F tack.l U$) assigns to each set $S$ an object $F S$ and a *unit* map $eta_S : S -> U F S$ such that for every object $M$ of $cal(C)$, every set map $S -> U M$ extends uniquely to a morphism $F S -> M$:
  $
    forall M, forall phi : S -> U M, \
    quad exists! overline(phi) : F S -> M, (U overline(phi) compose eta_S = phi),
  $
  inducing a natural bijection $op("Hom")_cal(C) (F S, M) tilde.equiv op("Hom")_("Set") (S, U M)$. Equivalently, there exist a *unit* $eta : 1_(op("Set")) => U F$ and a *counit* $epsilon : F U => 1_cal(C)$, both natural transformations, satisfying the triangle identities:
  $
    U epsilon_M compose eta_(U M) = op("id")_(U M) quad "and" quad epsilon_(F S) compose F eta_S = op("id")_(F S).
  $
] <co3-def-syn-adjunction>

#dgm-img("part3-core-unit06-synthesis-361")

#data-table(
  (
    [$op("Grp") -> op("Set")$], [free group on $S$], [inclusion of the generators],
    [$op("Mod")_R -> op("Set")$], [direct sum $plus.big_S R$], [$s |-> e_s$],
    [$op("Vect")_K -> op("Set")$], [space with basis $S$], [$s |-> e_s$],
    [$op("Ring") -> op("Set")$], [free unital associative ring on $S$], [inclusion of the generators],
    [$op("Top") -> op("Set")$], [discrete topology], [the identity on underlying sets],
  ),
  columns: (1.5fr, 2.0fr, 2.5fr),
  header: ([$U$], [$F$], [Unit]),
  size: 8.6pt,
  inset: 4.5pt,
)

The coproduct of @co3-prop-syn-coproducts and the free objects here are one construction in two variables: $F S = product.co_(s in S) F {s}$, because a left adjoint preserves coproducts (#part-ref(<co2-cor-left-adjoint-colimits>, [Part II Chapter 5])).

#proposition([The free $R$-module on a set])[
  Let $R$ be a ring and $S$ a set. Put $F S = {sum_(s in S) r_s e_s : r_s in R, "finitely many" r_s != 0}$ with the obvious $R$-module structure and $eta_S (s) = e_s$. Then for every $R$-module $M$ and every map $phi : S -> U M$ there is a unique linear $overline(phi) : F S -> M$ with $U overline(phi) compose eta_S = phi$. The counit $epsilon_M : F U M -> M$ sends
  $
    sum_(m in M) r_m e_m |-> sum_(m in M) r_m m.
  $
  It is surjective, since $epsilon_M (e_m) = m$. The set map $m |-> e_m$ is a section of the underlying function, but need not be $R$-linear, so $epsilon_M$ need not split in $op("Mod")_R$.
] <co3-prop-syn-free-module>

#proof[
  Set $overline(phi)$ by the finite-sum formula:
  $
    overline(phi) (sum r_s e_s) &= sum r_s phi (s).
  $
  The right side is therefore defined; it is additive and $R$-linear because addition and scalar multiplication in $M$ are, and $overline(phi) (e_s) = phi (s)$. If $psi$ is another such map then $psi (sum r_s e_s) = sum r_s phi (s)$, so $psi = overline(phi)$. The formula for $epsilon_M$ is the case $phi = "id"$; $epsilon_M (e_m) = m$ gives the first triangle identity. The set map $m |-> e_m$ is not generally $R$-linear, so it need not split $epsilon_M$ in $op("Mod")_R$.
]

#example("Computing units and counits on Z/6Z and discrete spaces")[
  + For $R = ZZ$ and $M = ZZ slash 6 ZZ$, $F U M = plus.big_(k=0)^5 ZZ e_k tilde.equiv ZZ^6$, and the counit $epsilon_M (sum_(k=0)^5 a_k e_k) = sum_(k=0)^5 k a_k mod 6$ is surjective (sending $e_1 |-> overline(1)$) yet has a large kernel containing $e_0$, $6 e_1$, and $e_2 - 2 e_1$. Any $ZZ$-linear map $s : M -> F U M$ must send the torsion element $overline(1)$ to a torsion element in $ZZ^6$, hence $s = 0$, so $epsilon_M$ does not split in $op("Mod")_ZZ$. Freeness means $M tilde.equiv F B$ for some basis $B subset.eq U M$, not that $epsilon_M$ is invertible.
  + Across the table, the unit $eta_S$ is injective in $op("Grp")$, $op("Vect")_K$, $op("Ring")$, and $op("Top")$, and in $op("Mod")_R$ whenever $R != 0$ (when $R = 0$, every module is zero). Every counit $epsilon_M$ is surjective on underlying sets because the triangle identity gives the set section $eta_(U M)$; in $op("Top")$, $epsilon_M$ is the identity from $(U M, tau_"disc")$ to $M$, which is a homeomorphism only when $M$ is already discrete.
] <co3-ex-syn-counit>

Unlike the algebraic categories, $op("Top") -> op("Set")$ admits *both* a left adjoint (discrete topology) and a right adjoint (indiscrete topology).

#proposition("The indiscrete topology is right adjoint to the forgetful functor")[
  Let $U : op("Top") -> op("Set")$ and let $I(S)$ be the set $S$ with the indiscrete topology. For every space $X$ and set $S$ there is a natural bijection
  $ op("Hom")_("Top") (X, I(S)) tilde.equiv op("Hom")_("Set") (U X, S). $
] <co3-prop-top-indiscrete-adjunction>

#proof[
  Every set map $U X -> S$ is continuous as a map $X -> I(S)$ because the only open subsets of $I(S)$ are $emptyset$ and $S$. The bijection sends each continuous map to its underlying set map, so it is natural in both variables.
]

== Where the Analogy Stops <co3-sec-syn-limits>

In linear algebra and set theory, a map that is both injective and surjective is invertible; categorically, one asks whether a morphism that is both monic and epic must be an isomorphism. That holds in $op("Set")$, $op("Mod")_R$, $op("Vect")_K$, and even $op("Grp")$---where the proof requires a subtle non-abelian replacement for quotient groups by images.

*Proof strategy.* Choose right coset representatives $T_G subset.eq G$ and $T_H subset.eq H$ of $A$ containing $1$, form the set $W$ of reduced normal forms $(a, (t_1, dots, t_m))$ with $a in A$ and $t_k in (T_G union T_H) without {1}$ alternating between factors, and let $G$ and $H$ act on $W$ by left coset multiplication. By the pushout universal property this defines a homomorphism $G ast_A H -> op("Sym")(W)$ sending any nonempty alternating word to a permutation moving $(1, ())$.

#lemma("Normal form for amalgamated free products")[
  Let $i : A -> G$ and $j : A -> H$ be injective homomorphisms, and identify $A$ with its images. The canonical maps $G -> G ast_A H$ and $H -> G ast_A H$ are injective, and every nonempty reduced alternating word with letters from $G$ or $H$ outside $A$ is nonidentity.
] <co3-lem-amalgamated-normal-form>

#proof[
  Choose right coset representative sets $T_G subset.eq G$ and $T_H subset.eq H$ for $A$ with $1 in T_G inter T_H$, so every $g in G$ writes uniquely as $a t$ ($a in A, t in T_G$) and every $h in H$ uniquely as $a s$ ($a in A, s in T_H$). Let $W$ be the set of pairs $(a, (t_1, dots, t_m))$ with $a in A$, $m >= 0$, each $t_k in (T_G without {1}) union (T_H without {1})$, and adjacent $t_k, t_(k+1)$ in opposite sets.

  For $g in G$, define $lambda (g) : W -> W$ on $(a_0, (t_1, dots, t_m))$ by two rules: if $m >= 1$ and $t_1 in T_G$, write $g a_0 t_1 = a_1 t'_1$ ($a_1 in A, t'_1 in T_G$) and send the pair to $(a_1, (t'_1, t_2, dots, t_m))$ if $t'_1 != 1$ and to $(a_1, (t_2, dots, t_m))$ if $t'_1 = 1$; if $m = 0$ or $t_1 in T_H$, write $g a_0 = a_1 t'$ ($a_1 in A, t' in T_G$) and send the pair to $(a_1, (t', t_1, dots, t_m))$ if $t' != 1$ and to $(a_1, (t_1, dots, t_m))$ if $t' = 1$. Associativity in $G$ checks $lambda (g_1 g_2) = lambda (g_1) compose lambda (g_2)$ in each case, and $lambda (1) = op("id")_W$, so $lambda : G -> op("Sym")(W)$ is a group homomorphism. Defining $mu : H -> op("Sym")(W)$ symmetrically gives $lambda (a) = mu (a)$ for every $a in A$ (both send $(a_0, w)$ to $(a a_0, w)$), so the pushout property yields a homomorphism $Phi : G ast_A H -> op("Sym")(W)$.

  Acting on $(1, ()) in W$ from right to left along any nonempty reduced alternating word $x_1 dots x_r$ ($x_k in (G without A) union (H without A)$) prepends one nontrivial representative $t_k != 1$ at each step without cancellation, yielding $(a_1, (t_1, dots, t_r)) != (1, ())$. Hence no nonempty reduced alternating word is the identity, and applying $Phi$ to $g in G without {1}$ moves $(1, ())$, so $G -> G ast_A H$ (and symmetrically $H -> G ast_A H$) is injective.
]

#theorem("Mono plus epi implies iso in Set, Grp, modules, and vector spaces")[
  In $op("Set")$, $op("Grp")$, $op("Mod")_R$ and $op("Vect")_K$ a morphism that is both a monomorphism and an epimorphism is an isomorphism.
] <co3-thm-syn-mono-epi>

#proof[
  A monomorphism is injective (@co3-prop-syn-mono), so it suffices to show that an epimorphism is surjective; then $f$ is bijective and its set-theoretic inverse preserves the operations. For $op("Mod")_R$ and $op("Vect")_K$: if $f$ is not surjective, $q : Y -> Y slash "im" f$ is a quotient by a proper submodule, and $q compose f = 0$ while $q != 0$. For $op("Set")$: the characteristic function of a point outside the image and the constant map $0$ agree on the image and differ. For $op("Grp")$ the quotient by the image is unavailable, since an image need not be normal: take the amalgamated free product $H *_K H$ of $K = "im" f$ with itself, whose coprojections $i_1, i_2$ satisfy $i_1 compose f = i_2 compose f$, so $i_1 = i_2$. If $h in.not K$, then $i_1 (h) i_2 (h^(-1))$ is a reduced alternating word of length two and is nontrivial by @co3-lem-amalgamated-normal-form. Hence $i_1 (h) != i_2 (h)$, a contradiction; therefore $K = H$.
]

Outside those four categories, mono plus epi fails to force invertibility for two completely different reasons: algebraic extension of scalars in $op("Ring")$ and missing inverse continuity in $op("Top")$.

#theorem([$ZZ arrow.r.hook QQ$ is a monomorphism and an epimorphism of rings, and not an isomorphism])[
  The inclusion $iota : ZZ -> QQ$ is a monomorphism and an epimorphism in $op("Ring")$ and is not an isomorphism, so @co3-thm-syn-mono-epi fails in $op("Ring")$.
] <co3-thm-syn-zq>

#proof[
  It is injective, hence a monomorphism. For the epimorphism property let $f, g : QQ -> S$ be unital homomorphisms agreeing on $ZZ$. For $n != 0$ the element $f (n) = g (n)$ is the image of a nonzero integer, hence a unit of $S$ when $S != {0}$, with inverse $f (1 slash n) = g (1 slash n)$; so $f (m slash n) = f (m) f (1 slash n) = g (m slash n)$, and if $S = {0}$ both maps are equal. It is not an isomorphism because a unital homomorphism $QQ -> ZZ$ would send $1 slash 2$ to an inverse of $2$ in $ZZ$.
]

#theorem([Monomorphisms and epimorphisms in $op("Top")$])[
  In $op("Top")$, a continuous map $f : X -> Y$ is a monomorphism if and only if it is injective, and an epimorphism if and only if it is surjective:
  $
    (forall Z, forall g, h : Y -> Z, (g compose f = h compose f ==> g = h)) \
    quad <=> quad (forall y in Y, exists x in X, f (x) = y).
  $
  Hence a continuous bijection is a monomorphism and an epimorphism and need not be an isomorphism, as $[0, 1) -> S^1$ shows (@co3-ex-continuous-bijection). In the full subcategory of Hausdorff spaces the criteria differ: there the inclusion $QQ arrow.r.hook RR$ is an epimorphism and is not surjective.
] <co3-thm-syn-top-mono-epi>

#proof[
  Injections are monomorphisms and surjections are epimorphisms by the pointwise argument, and a non-injective map equalizes the two maps from the one-point space through two points with the same image. For the epimorphism claim, if $f : X -> Y$ misses $y_0$, the constant map $0$ and the characteristic function of ${y_0}$ into the indiscrete two-point space are continuous, agree on the image and differ, so $f$ is not an epimorphism; the indiscrete topology is what makes the test maps continuous. For the Hausdorff clause, if $f, g : RR -> Z$ with $Z$ Hausdorff agree on $QQ$ and $x in RR$, choose rationals $q_n -> x$; then $f (q_n) = g (q_n)$ converges to both $f (x)$ and $g (x)$, and limits in a Hausdorff space are unique.
]

#example("Why QQ -> RR is epic among Hausdorff spaces but not in Top")[
  In $op("Top")$, let $I = {0, 1}$ carry the indiscrete topology, let $c_0 : RR -> I$ be constant $0$, and let $chi_(RR without QQ) : RR -> I$ be $0$ on $QQ$ and $1$ on $RR without QQ$. Both maps are continuous because $I$ is indiscrete, and they agree on $QQ$ yet differ on $sqrt(2)$, so $QQ arrow.r.hook RR$ is not an epimorphism in $op("Top")$. Restricting the codomain category to Hausdorff spaces eliminates $I$, and unique Hausdorff limits force any two continuous maps agreeing on dense $QQ$ to agree everywhere.
] <co3-ex-syn-hausdorff-epi>

Thus the failure in $op("Top")$ is not a failure of the mono/epi correspondence but the absence of a continuous inverse: the difference between a bijection and a homeomorphism. The Hausdorff clause also shows that "epimorphism is surjective" depends on the ambient category: with fewer test objects, more maps are epic.

*Kernels, cokernels, biproducts, and exactness.* In a pointed category, a kernel is the equalizer of a morphism with the zero morphism, and a cokernel is the dual coequalizer. The pointed definitions do not apply to $op("Set")$, $op("Top")$, $op("Met")$, or unital $op("Ring")$ (@co3-syn-zero-object); in these categories some hom-sets are empty, so there cannot be a zero morphism between every pair of objects. $op("Grp")$ has a zero object and has both kernels and cokernels; $op("Mod")_R$ and $op("Vect")_K$ have both and are abelian (Chapter 5). The first isomorphism theorem, in the form "the quotient by the kernel is the image", holds in $op("Grp")$, $op("Mod")_R$ and $op("Vect")_K$ (#part-ref(<co3-thm-first-iso>, [the first isomorphism theorem for groups]), #part-ref(<co3-thm-first-iso-modules>, [the first isomorphism theorem for modules])), and in $op("Ring")$ only because quotients are taken by ideals, not because $op("Ring")$ has categorical kernels. Similarly, in $op("Mod")_R$ finite products and coproducts coincide as biproducts, supplying the additive structure used in homological algebra, whereas in $op("Ring")$ the product $ZZ times ZZ$ and coproduct $ZZ$ are not isomorphic.

*Invariants and classification.* Dimension classifies finite-dimensional vector spaces (#part-ref(<co3-thm-steinitz>, [the Steinitz exchange theorem]), #part-ref(<co3-def-dimension>, [the definition of dimension])) and fails for modules over a general ring, where finitely generated modules over a principal ideal domain require rank and torsion (#note-ref(<ext3C>, [Part IV's Extended Note on module theory])); in $op("Met")$ isomorphism means isometry, and in $op("Top")$ the fundamental group and homology do not classify spaces up to homeomorphism (Chapters 3--4).

#reference-note[
  Beyond the finite limits and coproducts proved here, $op("Set")$, $op("Grp")$, $op("Ring")$, $op("Mod")_R$, $op("Vect")_K$, and $op("Top")$ are complete and cocomplete: every small limit or colimit can be assembled from products and equalizers (or coproducts and coequalizers), as shown for $op("Set")$ in #part-ref(<co2-cor-set-limits>, [Part II Chapter 4])\; the general algebraic and topological completeness proofs are omitted here. By contrast, $op("Met")$ is neither complete nor cocomplete (@co3-prop-syn-met-complete), and the failure is unboundedness rather than shortness (allowing infinite distances restores both).
]

== What Is Genuinely Shared <co3-sec-syn-shared>

The common behavior across the seven categories rests on four explicit mechanisms, each valid only under its stated categorical hypothesis.

*Universal properties.* Whenever a product, coproduct, quotient or free-object construction considered here exists, its universal property determines it up to unique isomorphism. A subobject is instead a monomorphism up to isomorphism over its codomain, and in $op("Top")$ or $op("Met")$ it need not carry the induced subspace or restricted metric (@co3-prop-syn-mono). The diagrams of #part-ref(<co3-sec-syn-products>, [the product comparison in Part V's synthesis]) and #part-ref(<co3-sec-syn-adjunctions>, [the adjunction comparison in Part V's synthesis]) express these universal properties wherever the corresponding constructions exist.

*Limits over small diagrams in complete categories.* In a complete category a construction given by a universal property over a small diagram exists and is unique up to isomorphism, and a functor preserving the relevant limits carries it from one category to another: that is why the product of groups is the product of the underlying sets with a group structure.

*The forgetful-functor pattern.* In each algebraic case the forgetful functor is faithful, has a left adjoint and does not preserve coproducts; the left adjoint constructs the free object, and the failure of preservation is the difference between the free product and the disjoint union. The forgetful functor $op("Top") -> op("Set")$ has both adjoints: discrete topology is left adjoint, and indiscrete topology is right adjoint. This does not extend to $op("Met")$ with short maps: a free metric space on two generators would need their finite distance to dominate every distance in two-point target metrics, which is impossible.

*Transport of proofs by universal property.* A proof using only the universal property applies in every category in which the construction exists, with the same diagram; a proof using elements does not. The universal-property method of @co3-prop-syn-free-module also proves freeness for groups, unital associative rings and vector spaces, using respectively words, noncommutative polynomials and finite linear combinations.

Returning to our opening question of why analogies transfer or fail across subjects, the morphism choice and categorical axioms act as a precise diagnostic filter: whenever two settings share a universal property or adjunction, proofs transfer verbatim; whenever they diverge on zero objects, biproducts, boundedness, or mono-epi invertibility, that divergence pinpoints the exact mechanism that breaks.

#key-idea[
  *Diagnostic checklist for a category.* Fixing a category determines ten properties that control which constructions transfer across settings: (1) its objects and defining axioms; (2) its morphisms, chosen as part of the definition rather than forced by the objects; (3) its isomorphisms as a subclass of bijections; (4) its initial and terminal objects, and whether they coincide as a zero object; (5) existence of products and coproducts, and whether the forgetful functor preserves them; (6) characterization of monomorphisms and epimorphisms, and whether mono plus epi implies iso; (7) compatible equivalence relations, quotients, kernels, and cokernels; (8) completeness, cocompleteness, cartesian closure, and abelianness; (9) existence of left or right adjoints to the forgetful functor; and (10) isomorphism invariants and the point where classification ceases to be complete.
]

== In Lean <co3-sec-synthesis-lean>

#note-ref(<ext3F>, [Extended Note 2]) records how mathlib represents the hierarchy. The two regions of `lean/TopologyAndHomology/StructuralSynthesis.lean` cited here verify the *class-instance* structure and named mathlib lemmas only; no categorical theorem of this chapter is formalized there.

The first region is the $op("Mod")_R$ and $op("Vect")_K$ rows of the first table. Mathlib has one class, `Module`, and none for vector spaces: a vector space over $K$ is a `Module K V` when `K` is a `Field`, the formal counterpart of $op("Vect")_K = op("Mod")_K$ in @co3-def-syn-seven. Over a division ring every module is free, and this is an *instance*, so a basis is available with no hypothesis; over a general ring it is false and no such instance can exist. That asymmetry is the formal image of the remark after @co3-prop-syn-free-module.

#lean-source("/lean/TopologyAndHomology/StructuralSynthesis.lean", "co3-hierarchy-modules")
#lean-snippet("/lean/TopologyAndHomology/StructuralSynthesis.lean", "co3-hierarchy-modules")

The second region is @co3-sec-syn-subobjects: a group homomorphism's kernel is a `Subgroup`, a unital ring homomorphism's kernel is an `Ideal`, and an `Ideal` of $R$ *is* a `Submodule R R` --- a proper ideal is a subobject of $R$ as a module, not as a unital ring, exactly the failure of @co3-ex-syn-z-in-q.

#lean-source("/lean/TopologyAndHomology/StructuralSynthesis.lean", "co3-hierarchy-maps")
#lean-snippet("/lean/TopologyAndHomology/StructuralSynthesis.lean", "co3-hierarchy-maps")

== Exercises <co3-sec-syn-exercises>

The first three carry a worked solution in the appendix, the fourth does not.

#exercise("Products and coproducts in Met and Top \u{25C6}")[
  (a) Show that $max(d_X, d_Y)$ is the only metric on $X times Y$ for which both projections and every pairing of two short maps are short.
  (b) Show that on $RR times RR$ the sum metric $d_1$ keeps both projections short, and that the pairing $z |-> (z, z)$ of two short maps is not short for it.
  (c) For $n >= 2$, show that the max, sum and Euclidean metrics induce the product topology on $RR^n$: all three compute the product in $op("Top")$, and only the max metric computes it in $op("Met")$ with the usual projections.
  (d) Show that the disjoint union with distance $1$ across summands is the coproduct in $op("Met")_1$, and that $op("Met")$ has no coproduct of $RR$ with itself.
] <co3-exer-syn-products>

#exercise("Q/Z: a group quotient that is not a ring quotient \u{25C6}")[
  (a) Show that $QQ slash ZZ$ is an abelian group in which every element has finite order, and identify the elements of order dividing $n >= 1$ as a cyclic group of order $n$.
  (b) Show that $ZZ arrow.r.hook QQ$ is a subring of $QQ$ and not an ideal of $QQ$, and that the ideal it generates is $QQ$.
  (c) Show that no ring structure on the abelian group $QQ slash ZZ$ makes the quotient map $QQ arrow.r.twohead QQ slash ZZ$ a unital homomorphism, and say which hypothesis of the quotient construction fails.
] <co3-exer-syn-z-in-q>

#exercise("Free modules and the counit \u{25C6}")[
  Let $R$ be a ring, $S$ a set and $F S = plus.big_S R$ the free $R$-module on $S$.
  (a) Prove the universal property of @co3-def-syn-adjunction for $F tack.l U$, with uniqueness and naturality in $M$.
  (b) Compute $epsilon_M : F U M -> M$ for $R = ZZ$, $M = ZZ slash 6$ and $M = ZZ$; show that it is surjective and not injective in both cases.
  (c) Deduce that $epsilon_M$ is injective only when $R = 0$, so that "$epsilon_M$ is an isomorphism" is not a definition of a free module; state the correct definition.
] <co3-exer-syn-free-module>

#exercise("Zero objects, kernels and epis in three categories")[
  (a) Show that $op("Set")$, $op("Top")$ and $op("Met")$ have no zero object. (b) Show that $op("Ring")$ has initial object $ZZ$ and terminal object $0$, and deduce that it has no zero object and no kernels in the categorical sense. (c) Show that the equalizer of $f, g : R -> S$ in $op("Ring")$ is the unital subring on which they agree, and explain why it is not the kernel of $f - g$. (d) Show that $QQ arrow.r.hook RR$ is an epimorphism of Hausdorff spaces and not of spaces, and deduce that "is an epimorphism" is not a property of the underlying continuous map.
] <co3-exer-syn-epi>

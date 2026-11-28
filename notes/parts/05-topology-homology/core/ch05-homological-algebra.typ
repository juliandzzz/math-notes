#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, prerequisites, proof, proof-sketch, recall, reference-note, lean-source
#import "/notes/parts/05-topology-homology/lib.typ": reading-guide
#import "/notes/common/diagrams.typ": dgm-img
#import "/notes/common/lean.typ": lean-snippet

= Homological Algebra and Exactness <co4-unit-homalg>

In @co4-unit-homology, once singular chains on a topological space are turned into abelian groups and boundary maps $partial_n$ satisfying $partial_(n-1) compose partial_n = 0$, the geometric proofs of functoriality, homotopy invariance, and long exact sequences never touch topological points again: they only add and subtract maps, take kernels and quotients, and chase elements across grids of homomorphisms. Yet attempting those exact same constructions in non-abelian groups (such as $pi_1$) or in Banach spaces with bounded linear maps immediately breaks down: in $op("Grp")$ an image subgroup need not be normal, blocking quotient formation, while in Banach spaces an injective bounded linear map with dense non-closed range behaves simultaneously as a monomorphism and an epimorphism without admitting a bounded inverse.

What categorical axioms capture the algebraic setting in which kernels, images, diagram chases, and long exact sequences behave reliably? And when standard module constructions such as $op("Hom")$ and $times.o$ preserve exactness at only one end of a short exact sequence, how can we build computable algebraic invariants that measure the exact defect at the missing end?

#prerequisites[
  - *Formal Part II Core:* Categories, opposite categories, monomorphisms, epimorphisms, limits, colimits, equalizers/kernels, pullbacks, and adjoint functors (#part-ref(<co2-unit-categories>, [Part II Chapter 1]), #part-ref(<co2-unit-limits>, [Chapter 4]), #part-ref(<co2-unit-adjunctions>, [Chapter 5])).
  - *Formal Part IV Core:* Groups, normal subgroups, and quotient groups (#part-ref(<co3-unit-groups>, [Part IV Chapter 1])); unital rings, ideals, and modules (#part-ref(<co3-unit-rings>, [Chapter 2]), #part-ref(<co3-unit-modules>, [Chapter 3])); and the tensor product $M times.o_R N$ and tensor--Hom adjunction (#part-ref(<co3-sec-tensor>, [Part IV Chapter 3's tensor products]), #part-ref(<co3-thm-tensor-hom>, [tensor--Hom adjunction])).
  - *Formal Part V Core (Chapters 2, 4):* Categorical comparisons across $op("Set")$, $op("Grp")$, $op("Ring")$, and $op("Mod")_R$ (@co3-unit-synthesis); singular chain complexes, chain maps, chain homotopies, and the long exact sequence of a pair (@co4-unit-homology).
  - *Informal intuition (for motivation only):* Solving homogeneous linear systems $A x = 0$ and dimension counting ($dim ker T + dim op("im") T = dim V$) from linear algebra motivate exact sequences, while sequence spaces such as $ell^1$ provide concrete analytic counterexamples.
]

#reading-guide((
  ([Preadditive and additive categories], [Stacks, #("\u{00A7}")3 (Definition 3.1 and biproducts)], [@co4-u3-sec-abelian]),
  ([Abelian categories and the coimage--image comparison], [Stacks, #("\u{00A7}")5 (Definition 5.1, Lemmas 5.2 and 5.4)], [@co4-u3-sec-abelian]),
  ([Exact sequences, snake lemma, five lemma], [Stacks, #("\u{00A7}")5 (Definition 5.9, Lemmas 5.10 and 5.17)], [@co4-u3-sec-snake]),
  ([Complexes, chain maps and quasi-isomorphisms], [Stacks, #("\u{00A7}")13 (Definitions 13.1, 13.2 and 13.4)], [@co4-u3-sec-complexes]),
  ([Homotopy and the long exact homology sequence], [Stacks, #("\u{00A7}")14 (Definition 14.1) and #("\u{00A7}")13 (Lemmas 13.5 and 13.6)], [@co4-u3-sec-complexes]),
  ([Additive and exact functors], [Stacks, #("\u{00A7}")7 (additive functors) and #("\u{00A7}")5 (Lemma 5.8)], [@co4-u3-sec-functors]),
  ([Injectives, projectives and resolutions], [Stacks, #("\u{00A7}")27 (Definitions 27.1 and 27.4) and #("\u{00A7}")28 (Definitions 28.1 and 28.4)], [@co4-u3-sec-resolutions]),
  ([Extensions and the first Ext group], [Stacks, #("\u{00A7}")6 (Definition 6.2 and extensions)], [@co4-u3-sec-ext-tor]),
))

*Conventions.* Every category is *locally small*, so $op("Hom")(X, Y)$ is a set and the functors below take values in sets or abelian groups. A *ring* is associative with a unit and $R$-Mod is the category of left unital $R$-modules; from @co4-u3-sec-functors onwards $R$ is commutative. Complexes are indexed by $ZZ$ with differentials of degree $-1$; cochain conventions are not used except in @co4-u3-sec-ext-tor.

== Exactness and the Right Category <co4-u3-sec-exactness>

#recall("Kernels, cokernels, and subobjects")[
  In a category with a zero object (@co3-sec-syn-table), the *kernel* $op("ker") f$ of $f : X -> Y$ is the equalizer of $f$ and $0 : X -> Y$, and the *cokernel* $op("coker") f$ is the coequalizer of $f$ and $0$. In an abelian category (@co4-u3-def-abelian below), every morphism $f$ has an image subobject $op("im") f = op("ker")(op("coker") f)$ agreeing canonically with $op("Coim") f = op("coker")(op("ker") f)$.
]

The fundamental notion linking chain complexes, resolutions, and long homology sequences is *exactness*---the requirement that every element killed by the next map already comes from the previous map.

#definition("Exact sequence")[
  Let $A$ be abelian (@co4-u3-def-abelian) and let
  $ dots -> A_(n+1) ->^(f_(n+1)) A_n ->^(f_n) A_(n-1) -> dots $
  be a sequence with $f_n compose f_(n+1) = 0$ for all $n$. It is *exact at $A_n$* if $op("im") f_(n+1) = op("ker") f_n$ as subobjects of $A_n$ (equivalently, the canonical monomorphism $op("im") f_(n+1) -> op("ker") f_n$ is an isomorphism), and *exact* if
  $ forall n, quad op("im") f_(n+1) = op("ker") f_n. $
  A *short exact sequence* is an exact sequence
  $ 0 -> A ->^(i) B ->^(p) C -> 0, $
  meaning $op("ker") i = 0$, $op("im") i = op("ker") p$, and $op("coker") p = 0$ (equivalently, $i$ is monic, $op("im") i = op("ker") p$, and $p$ is epic).
] <co4-u3-def-exact>

Exactness at $A$ says $i$ is monic ($op("ker") i = 0$), at $B$ that $op("im") i = op("ker") p$, and at $C$ that $p$ is epic ($op("coker") p = 0$). It uses only kernels, cokernels and subobjects, so it makes sense in any abelian category and is preserved by any additive functor preserving kernels and cokernels.

#example("Short exact sequences of abelian groups")[
  For $n >= 1$ the sequence
  $ 0 -> ZZ ->^(dot n) ZZ ->^(pi) ZZ \/ n ZZ -> 0 $
  is exact: $dot n$ is injective with image $n ZZ = op("ker") pi$, and $pi$ is surjective. The same sequence is the
  standard free resolution of $ZZ \/ n ZZ$ used in @co4-u3-sec-ext-tor. By contrast, two non-isomorphic groups $B$ can sit in the middle of exact sequences with the same outer terms: both $0 -> ZZ \/ 2 ZZ -> (ZZ \/ 2 ZZ) plus.o (ZZ \/ 2 ZZ) -> ZZ \/ 2 ZZ -> 0$ and $0 -> ZZ \/ 2 ZZ ->^(dot 2) ZZ \/ 4 ZZ ->^(pi) ZZ \/ 2 ZZ -> 0$ are short exact.
] <co4-u3-ex-short-exact-z>

Exactness fails outside the right categorical setting, and its two ingredients---additivity and the coimage--image comparison---are independent. $op("Grp")$ has kernels and cokernels but is not additive: $op("Grp")(G, H)$ carries no natural abelian group structure, so the subtraction used in diagram chases is unavailable. Concretely, $0 -> ZZ \/ 2 ZZ -> S_3 -> 1 -> 0$, with the first map including a transposition subgroup, is not exact at $S_3$: the kernel of the map to $1$ is all of $S_3$, while the image is just that two-element subgroup (and cannot be quotiented out because it is not normal). The abelian axioms rule out this failure of an image to be a kernel.

Lean formalizes exactness through mathlib's `ShortComplex`, a pair of composable morphisms with zero composite. The first checked declaration
in the region below states that such a short complex is exact at its middle object if and only if the image of the first morphism
equals the kernel of the second, in an abelian category; the second reads the same criterion off elements of modules, and the third
records one concrete short exact sequence of $ZZ$-modules, the kernel of a surjection.

#lean-source("/lean/TopologyAndHomology/HomologicalAlgebra.lean", "co4-exact")
#lean-snippet("/lean/TopologyAndHomology/HomologicalAlgebra.lean", "co4-exact")

== Additive and Abelian Categories <co4-u3-sec-abelian>

To isolate the minimal categorical hypotheses needed for subtracting morphisms and equating images with coimages, we build abelian categories in two stages: linear structure on hom-sets and biproducts first, then kernels and cokernels.

#definition("Preadditive and additive categories")[
  A category $A$ is *preadditive* if every hom-set $A (X, Y)$ is an abelian group and composition $A (Y, Z) times A (X, Y) -> A (X, Z)$ is bilinear: for all objects $X, Y, Z$, all $f, f_1, f_2 in A (X, Y)$, and all $g, g_1, g_2 in A (Y, Z)$,
  $
    (g_1 + g_2) compose f &= g_1 compose f + g_2 compose f, \
    g compose (f_1 + f_2) &= g compose f_1 + g compose f_2.
  $
  It is *additive* if it is preadditive, has a zero object, and every pair of objects $X, Y$ has a *biproduct* $(X plus.o Y, j_X, j_Y, p_X, p_Y)$ satisfying
  $
    p_X j_X = op("id")_X, quad p_Y j_Y &= op("id")_Y, quad p_X j_Y = 0 = p_Y j_X, \
    j_X p_X + j_Y p_Y &= op("id")_(X plus.o Y).
  $
] <co4-u3-def-additive>

In an additive category the zero object is both initial and terminal, the zero morphism is the identity of each abelian group $A(X, Y)$, and finite products and coproducts exist and coincide as the biproduct $A plus.o B$.

#example("Additive vs. pointed non-additive categories")[
  + $op("Ab")$, $R$-Mod, and $op("Vect")_k$ are additive: pointwise addition makes $op("Hom")(X, Y)$ an abelian group with bilinear composition, $0$ is a zero object, and the direct sum $M plus.o N$ is simultaneously the product and coproduct.
  + $op("Grp")$ has a zero object $1$, products $G times H$, and coproducts $G ast H$, yet fails additivity doubly: pointwise multiplication of two homomorphisms $G -> H$ need not be a homomorphism when $H$ is nonabelian, and $G times H != G ast H$ in general (@co3-sec-syn-table).
] <co4-u3-ex-additive-vs-grp>

Adding kernels, cokernels, and the requirement that monomorphisms and epimorphisms arise strictly as kernels and cokernels completes the axiomatization.

#definition("Abelian category")[
  An *abelian category* is an additive category $A$ satisfying:
  - *(i) Kernels and cokernels:* every morphism $f : X -> Y$ has both a kernel $op("ker") f -> X$ and a cokernel $Y -> op("coker") f$;
  - *(ii) Monos and epis are normal:* every monomorphism is a kernel of some morphism and every epimorphism is a cokernel of some morphism:
    $
      &(forall m : X -> Y "monic", exists g : Y -> Z, m = op("ker") g), \
      &(forall e : X -> Y "epic", exists h : W -> X, e = op("coker") h).
    $
] <co4-u3-def-abelian>

For $f: X -> Y$ put $op("Coim") f = op("coker")(op("ker") f)$ and $op("im") f = op("ker")(op("coker") f)$; there is a canonical morphism $op("Coim") f -> op("im") f$ through which $f$ factors. Condition (ii) is equivalent to requiring this canonical morphism to be an isomorphism for every $f$, the form in which the axiom is usually verified. The equivalence of the two formulations, and the fact that $f$ is monic exactly when $op("ker") f = 0$ and epic exactly when $op("coker") f = 0$, is proved in Stacks #("\u{00A7}")5 (Definition 5.1, Definition 5.3 and Lemma 5.4); we use both formulations freely. $op("Ab")$, $R$-Mod and $op("Vect")_k$ are abelian, and if $A$ is abelian then so is $op("Ch")(A)$ of @co4-u3-sec-complexes, with kernels, cokernels and biproducts formed degreewise; presheaves on a small category with values in $op("Ab")$ are abelian for the same degreewise reason.

*Proof strategy.* Factor $f$ as $i compose g compose q$ through its coimage $q = op("coker")(op("ker") f)$ and image $i = op("ker")(op("coker") f)$; pulling back the epimorphism $q$ shows $g$ is monic, duality in the opposite abelian category makes $g$ epic, and balancedness forces $g$ to be an isomorphism.

#theorem("Coimage-image isomorphism")[
  In an abelian category, for every morphism $f$ the canonical morphism $op("coker")(op("ker") f) -> op("ker")(op("coker") f)$ is an isomorphism.
] <co4-u3-thm-coimage-image>

#proof-sketch[
  Write $f = i compose g compose q$, where $q$ is the cokernel of $op("ker") f$ and $i$ is the kernel of $op("coker") f$. If $g u = 0$ for a subobject $u$, pull $q$ back along $u$: the pullback projection is epic, and its composite into $X$ is killed by $f$, hence factors through $op("ker") f$. Since $q$ kills that kernel, epicity forces $u = 0$, so $g$ is monic. The dual argument in the opposite abelian category makes $g$ epic. Abelian categories are balanced, so $g$ is an isomorphism. The omitted steps---constructing pullbacks from kernels and biproducts, and verifying that pullbacks preserve epimorphisms---are proved in Stacks #("\u{00A7}")5 (Definition 5.3 and Lemma 5.4).
]

Even when a category is additive and has all kernels and cokernels, condition (ii) can fail dramatically in analysis because epimorphisms only need *dense* range rather than surjective range.

#example("Banach spaces are additive but not abelian")[
  Let $op("Ban")$ be the category of Banach spaces over $RR$ or
  $CC$ with bounded linear maps. It is additive: the zero space is a zero object, $X plus.o Y$ with $norm((x, y)) = max(norm(x), norm(y))$
  is a biproduct, and $op("Hom")(X, Y)$ is an abelian group under pointwise addition with bilinear composition. For bounded $T:
  X -> Y$ the kernel is the closed subspace ${x : T x = 0}$ and the cokernel is $Y \/ overline(op("im") T)$, so kernels and cokernels
  exist. Let $T: ell^1 -> ell^1$ be $(T x)_n = x_n \/ n$. It is bounded and injective, and its image is dense because it contains
  the finitely supported sequences; hence $op("ker") T = 0$ and $op("coker") T = ell^1 \/ overline(op("im") T) = 0$. Therefore
  $op("Coim") T = ell^1$ and $op("im") T = op("ker")(op("coker") T) = ell^1$, and the canonical morphism $op("Coim") T -> op("im")
  T$ is $x |-> (x_n \/ n)$. It is injective and has dense image, but is not surjective: $(1 \/ n^2)_n$ lies in $ell^1$ and not in the image,
  since its preimage would be $(1 \/ n)_n$, which is not in $ell^1$. Thus the canonical morphism is not a bijection. Its inverse
  on its actual range is $y |-> (n y_n)$, and is unbounded since $norm(n e_n) = n$ while $norm(e_n) = 1$; so it is not an
  isomorphism of Banach spaces, and the abelian axiom fails. Since $T$ has dense image, its cokernel is zero and it is an epimorphism.
  In $op("Ban")$, unlike in $op("Vect")_k$, an epimorphism need not be surjective.
] <co4-u3-ex-banach>

== Exact Sequences and the Snake Lemma <co4-u3-sec-snake>

In an abelian category, a short exact sequence decomposes as a biproduct if and only if either end admits a one-sided inverse.

*Proof strategy.* Given a section $s : C -> B$ with $p s = op("id")_C$, the map $op("id")_B - s compose p$ is killed by $p$ and therefore factors uniquely through $i = op("ker") p$ to produce the retraction $r : B -> A$, exhibiting $B$ as the biproduct $A plus.o C$.

#proposition("Splitting of a short exact sequence")[
  Let $0 -> A ->^(i) B ->^(p) C -> 0$ be short exact in an abelian
  category. The following are equivalent: (1) there is $s: C -> B$ with $p s = op("id")_C$; (2) there is $r: B -> A$ with $r i
  = op("id")_A$; (3) $B$ is a biproduct of $A$ and $C$ with inclusions $i, s$ and projections $r, p$.
] <co4-u3-prop-splitting>

#proof[
  (1) $=>$ (3). Since $p s = op("id")_C$ and $p i = 0$, we have
  $p compose (op("id")_B - s compose p) = 0$. Exactness says $i$ is a kernel of $p$, so there is a unique $r: B -> A$
  with $i compose r = op("id")_B - s compose p$. Then $i compose r compose i = i$ and $i compose r compose s = 0$;
  since $i$ is monic, $r compose i = op("id")_A$ and $r compose s = 0$. The maps
  $phi: A plus.o C -> B$ with components $i,s$ and $psi: B -> A plus.o C$ with components $r,p$ satisfy
  $
    phi compose psi &= i compose r + s compose p\
    &= op("id")_B,
  $
  and $psi compose phi = op("id")_(A plus.o C)$ by the biproduct identities.
  Thus $B$ is a biproduct with the stated inclusions and projections. (2) $=>$ (3) is dual. (3) $=>$ (1), (2) is immediate from
  the biproduct identities.
]

#example([Why $0 -> ZZ \/ 2 ZZ -> ZZ \/ 4 ZZ -> ZZ \/ 2 ZZ -> 0$ does not split])[
  In @co4-u3-ex-short-exact-z, the middle term $ZZ \/ 4 ZZ$ is not isomorphic to $(ZZ \/ 2 ZZ) plus.o (ZZ \/ 2 ZZ)$, because $ZZ \/ 4 ZZ$ has an element of order $4$ while every element of the direct sum has order dividing $2$. Concretely, any homomorphism $s : ZZ \/ 2 ZZ -> ZZ \/ 4 ZZ$ must send $overline(1)$ to an element of order dividing $2$, hence to $overline(0)$ or $overline(2) in 2 ZZ \/ 4 ZZ = op("ker") pi$, forcing $pi compose s = 0 != op("id")$. Thus condition (1) of @co4-u3-prop-splitting fails.
] <co4-u3-ex-nonsplit-z4>

The snake lemma is the central diagram chase of homological algebra, constructing the connecting morphism that yields the long exact homology sequence (@co4-u3-prop-long-exact) in @co4-u3-sec-complexes and hence the long exact sequence of a pair in @co4-unit-homology.

*Proof strategy.* Construct $delta : op("ker") gamma -> op("coker") alpha$ by pulling back $g$ along $k_C : op("ker") gamma -> C$ (which preserves epicity of $g$ in any abelian category), pushing across $beta$ into $op("ker") g' = op("im") f'$, and descending to $op("coker") alpha$; prove exactness at $op("ker") beta$ and $op("ker") gamma$ by pulling back along the epimorphic halves of $f$ and $alpha$, and obtain the cokernel half by duality in $A^"op"$.

#theorem("The snake lemma")[
  Let $A$ be abelian and let #dgm-img("part4-core-unit03-homological-algebra-139") be commutative with exact rows. Then there is $delta: op("ker") gamma -> op("coker") alpha$ such that
  $ op("ker") alpha -> op("ker") beta -> op("ker") gamma ->^(delta) op("coker") alpha -> op("coker") beta -> op("coker") gamma $
  is exact. If $f$ is monic then $op("ker") alpha -> op("ker") beta$ is monic, and if $g'$ is epic then $op("coker") beta -> op("coker")
  gamma$ is epic.
] <co4-u3-thm-snake>

#proof[
  Write $k_A: K_A -> A$, $k_B: K_B -> B$, $k_C: K_C -> C$ for the kernels of $alpha, beta, gamma$ and $q_A: A'
  -> Q_A$, $q_B: B' -> Q_B$, $q_C: C' -> Q_C$ for their cokernels.

  *Step 1 (induced maps).* Since $beta f k_A = f' alpha k_A = 0$, the morphism $f k_A$ factors uniquely through $k_B$: there is
  $overline(f): K_A -> K_B$ with $k_B overline(f) = f k_A$. Since $gamma g k_B = g' beta k_B
  = 0$, similarly $g k_B = k_C overline(g)$ for a unique $overline(g): K_B -> K_C$.

  *Step 2 (the connecting morphism).* Let $p: P -> K_C$ be the pullback of $g$ along $k_C$, with second projection $r: P -> B$,
  so $g r = k_C p$; $p$ is epic because pullbacks preserve epimorphisms in an abelian category (Stacks #("\u{00A7}")5, Lemma 5.4) and $g$ is epic. From
  $g' beta r = gamma g r = gamma k_C p = 0$ and $f' = op("ker") g'$ we get a unique $sigma: P -> A'$ with $f' sigma = beta r$.
  Put $phi = q_A sigma: P -> Q_A$. Factor $f = f_m f_e$ through $op("im") f$ with $f_e: A -> op("im") f$ epic and
  $f_m: op("im") f -> B$ monic; exactness of the top row gives $f_m = op("ker") g$. Let $kappa: op("ker") p -> P$ be the kernel
  of $p$. Then $g r kappa = k_C p kappa = 0$, so $r kappa = f_m u$ for a unique $u: op("ker") p -> op("im") f$. Pulling back the
  epimorphism $f_e$ along $u$ gives an epimorphism $pi: T -> op("ker") p$ and $tau: T -> A$ with $f_e tau = u pi$, hence
  $r kappa pi = f_m u pi = f tau$. Therefore:
  $
    f' sigma kappa pi &= beta r kappa pi\
    &= beta f tau\
    &= f' alpha tau,
  $
  since $f'$ is
  monic, $sigma kappa pi = alpha tau$, so $phi kappa pi = q_A alpha tau = 0$, and since $pi$ is epic, $phi kappa = 0$. Because
  $p$ is epic with kernel $kappa$, it is the cokernel of $kappa$, so there is a unique $delta: K_C -> Q_A$ with $delta p = phi$.

  *Step 3 (exactness at $K_B$).* $overline(g) overline(f) = 0$ because $k_C overline(g) overline(f) = g k_B overline(f)
  = g f k_A = 0$ and $k_C$ is monic, so $op("im") overline(f) subset.eq op("ker") overline(g)$. Conversely let $e: E -> K_B$ be the
  kernel of $overline(g)$ (so $overline(g) e = 0$). Then $g k_B e = k_C overline(g) e = 0$, so $k_B e = f_m u$ for a unique
  $u: E -> op("im") f$. Pulling back the epimorphism $f_e: A -> op("im") f$ along $u$ gives an epimorphism $pi: E' -> E$ and
  $a: E' -> A$ with $f_e a = u pi$, hence $f a = f_m u pi = k_B e pi$. Then $f' alpha a = beta f a = beta k_B e pi = 0$, and $f'$
  is monic, so $alpha a = 0$; thus $a = k_A overline(a)$ for a unique $overline(a): E' -> K_A$. Consequently:
  $
    k_B overline(f) overline(a) &= f k_A overline(a)\
    &= f a\
    &= k_B e pi,
  $
  whence $overline(f) overline(a) = e pi$ because $k_B$ is
  monic. Let $c: K_B -> op("coker") overline(f)$ be the cokernel of $overline(f)$; then $c e pi = c overline(f) overline(a) = 0$,
  so $c e = 0$ because $pi$ is epic. Since $op("im") overline(f) = op("ker") c$, the kernel morphism $e$ factors through
  $op("im") overline(f) -> K_B$, giving $op("ker") overline(g) subset.eq op("im") overline(f)$ and hence
  $op("ker") overline(g) = op("im") overline(f)$.

  *Step 4 (exactness at $K_C$).* First $delta overline(g) = 0$: the pullback property gives $s: K_B -> P$ with $r s = k_B$ and
  $p s = overline(g)$; then $f' (sigma s) = beta r s = beta k_B = 0$, so $sigma s = 0$ because $f'$ is monic, and the chain is:
  $
    delta overline(g) &= delta p s\
    &= phi s\
    &= q_A sigma s\
    &= 0,
  $
  giving $op("im") overline(g) subset.eq op("ker") delta$. Conversely let
  $e: E -> K_C$ be the kernel of $delta$ (so $delta e = 0$). Form the pullback $p': E' -> E$ of $p$ along $e$, with
  $e': E' -> P$, so $p e' = e p'$; $p'$ is epic as a pullback of the epic $p$. Then $q_A sigma e' = phi e' = delta p e' = delta e p'
  = 0$. Factor $alpha = alpha_m alpha_e$ through $op("im") alpha$ with $alpha_e: A -> op("im") alpha$ epic and
  $alpha_m: op("im") alpha -> A'$ monic; since $op("im") alpha = op("ker") q_A$, there is a unique $v: E' -> op("im") alpha$ with
  $sigma e' = alpha_m v$. Pulling back the epimorphism $alpha_e$ along $v$ gives an epimorphism $q': E'' -> E'$ and $a: E'' -> A$
  with $alpha_e a = v q'$, hence $alpha a = alpha_m v q' = sigma e' q'$. Then
  $
    beta (r e' q' - f a) = f' sigma e' q' - f' alpha a = 0,
  $
  so $r e' q' - f a = k_B b$ for a unique $b: E'' -> K_B$. Hence:
  $
    k_C overline(g) b &= g k_B b\
    &= g r e' q' - g f a\
    &= k_C p e' q'\
    &= k_C e p' q',
  $
  and $k_C$ is monic, so
  $overline(g) b = e (p' q')$. Since $p' q': E'' -> E$ is a composite of epimorphisms, it is epic. Let
  $c: K_C -> op("coker") overline(g)$ be the cokernel of $overline(g)$; then $c e (p' q') = c overline(g) b = 0$, so $c e = 0$
  because $p' q'$ is epic. Since $op("im") overline(g) = op("ker") c$, the kernel morphism $e$ factors through the monomorphism
  $op("im") overline(g) -> K_C$, giving $op("ker") delta subset.eq op("im") overline(g)$ and hence
  $op("ker") delta = op("im") overline(g)$.

  *Step 5 (remaining terms and outer maps).* Let $t: B' -> W$ and $j: Q_A -> W$ be
  the pushout of $f'$ along $q_A$. Then $j$ is monic and $t f' = j q_A$. Since
  $t beta f = t f' alpha = 0$ and $g$ is a cokernel of $f$, there is a unique
  $v: C -> W$ with $v g = t beta$. In the opposite category, Step 2 constructs a
  connecting morphism that in $A$ is $delta': K_C -> Q_A$, with $j delta' = v k_C$.
  Now $j delta' p = v g r = t beta r = t f' sigma = j q_A sigma = j delta p$.
  Cancelling the monomorphism $j$ and epimorphism $p$ gives $delta' = delta$. Thus
  Steps 3 and 4 in the opposite category establish exactness at $Q_A$ and $Q_B$.
  Finally, if $f$ is monic and $overline(f) e = 0$, then $f (k_A e) = k_B overline(f) e = 0$,
  so $k_A e = 0$ and $e = 0$; dually $Q_B -> Q_C$ is epic when $g'$ is.
]

#example("The snake lemma on multiplication by 2")[
  Apply @co4-u3-thm-snake with both rows $0 -> ZZ ->^(dot 2) ZZ ->^(pi) ZZ \/ 2 ZZ -> 0$, taking vertical maps $alpha = dot 2$, $beta = dot 2$, and $gamma = 0 : ZZ \/ 2 ZZ -> ZZ \/ 2 ZZ$ (multiplication by $2$ on $ZZ \/ 2 ZZ$). Then $op("ker") alpha = op("ker") beta = 0$ and $op("ker") gamma = ZZ \/ 2 ZZ$, while $op("coker") alpha = op("coker") beta = op("coker") gamma = ZZ \/ 2 ZZ$, where $f' = dot 2$ induces $0$ on $op("coker") alpha -> op("coker") beta$ and $g' = pi$ induces $op("id")$ on $op("coker") beta -> op("coker") gamma$. Lifting $overline(x) in op("ker") gamma$ to $x in ZZ$, applying $beta(x) = 2 x$, pulling back along $f' = dot 2$ to $x$, and projecting to $op("coker") alpha = ZZ \/ 2 ZZ$ gives $delta = op("id")_(ZZ \/ 2 ZZ)$, yielding the exact six-term sequence $0 -> 0 -> ZZ \/ 2 ZZ ->^(op("id")) ZZ \/ 2 ZZ ->^(0) ZZ \/ 2 ZZ ->^(op("id")) ZZ \/ 2 ZZ$.
] <co4-u3-ex-snake-mul2>

The five lemma deduces monicity, epicity, or invertibility of the middle vertical map in a five-term commutative ladder from
exactness of the rows and conditions on the flanking vertical maps.

#theorem("The five lemma")[
  Let $A$ be abelian and let #dgm-img("part4-core-unit03-homological-algebra-193")
  be commutative with exact rows. (a) If $f_1$ is epic and $f_2, f_4$ monic, then $f_3$ is monic. (b) If $f_5$ is monic and $f_2,
  f_4$ epic, then $f_3$ is epic. In particular, if $f_1, f_2, f_4, f_5$ are isomorphisms then so is $f_3$.
] <co4-u3-thm-five>

#proof-sketch[
  We prove (a) in $R$-Mod by an element chase; write the rows as $a_i: A_i -> A_(i+1)$ and $b_i: B_i ->
  B_(i+1)$. Let $x in A_3$ with $f_3(x) = 0$. Then $b_3 f_3(x) = 0$, so $f_4 a_3(x) = 0$ and $a_3(x) = 0$ because $f_4$ is monic.
  Exactness at $A_3$ gives $x = a_2(y)$ with $y in A_2$. Then $b_2 f_2(y) = f_3 a_2(y) = 0$, so $f_2(y)
  = b_1(z)$ for some $z in B_1$ (exactness at $B_2$). Since $f_1$ is epic, $z = f_1(w)$ for some $w in A_1$.
  Then $f_2(y - a_1(w)) = f_2(y) - b_1 f_1(w) = 0$, so $y - a_1(w) = 0$ because $f_2$ is monic, and $x = a_2(y)
  = a_2 a_1(w) = 0$ since $a_2 a_1 = 0$. Hence $f_3$ is monic.

  Part (b) is the dual, obtained by reversing every arrow and using that $A^op$ is abelian (Stacks #("\u{00A7}")5, Lemma 5.2 and Lemma 5.17); the dual chase
  and the pullback translation for an arbitrary abelian category (replacing elements by members and lifting along covers) are the two steps omitted here.
]

#example("Why the outer hypotheses in the five lemma are necessary")[
  In @co4-u3-thm-five (a), omitting the hypothesis that $f_1$ is epic breaks injectivity of $f_3$: take the top row $0 -> ZZ \/ 2 ZZ ->^(op("id")) ZZ \/ 2 ZZ -> 0 -> 0$ and bottom row $ZZ \/ 2 ZZ ->^(op("id")) ZZ \/ 2 ZZ -> 0 -> 0 -> 0$, with $f_1 : 0 -> ZZ \/ 2 ZZ$ (not epic), $f_2 = op("id")$, $f_3 : ZZ \/ 2 ZZ -> 0$, and $f_4 = f_5 = 0$. Both rows are exact at positions $2, 3, 4$, the diagram commutes, and $f_2, f_4$ are monic, yet $f_3$ is not monic. Dually, $f_5$ monic cannot be dropped in (b).
] <co4-u3-ex-five-counter>

== Chain Complexes and Chain Homotopy <co4-u3-sec-complexes>

We now package exactness failures inside an abelian category into chain complexes, homology functors, long exact sequences, and chain homotopies---capturing the exact algebraic skeleton behind @co4-unit-homology.

#definition("Chain complex and chain map")[
  Let $A$ be additive. A *chain complex* $C_bullet$ is a family of objects $C_n$
  and morphisms $partial_n: C_n -> C_(n-1)$ with
  $ forall n, partial_(n-1) compose partial_n = 0. $
  A *chain map* $f: C_bullet -> D_bullet$ is a family $f_n: C_n -> D_n$ with
  $ forall n, partial^D_n compose f_n = f_(n-1) compose partial^C_n. $
  The category $op("Ch")(A)$
  has chain complexes as objects and chain maps as morphisms.
] <co4-u3-def-chain-complex>

When $A$ is abelian, every chain complex produces cycles and boundaries as subobjects in each degree.

#definition("Cycles, boundaries and homology")[
  Let $A$ be abelian and let $C_bullet$ be a chain complex. The *cycles* are
  $Z_n = op("ker") partial_n$, the *boundaries* are $B_n = op("im") partial_(n+1)$, and $B_n subset.eq Z_n$ because $partial_n partial_(n+1)
  = 0$. The *homology* is $H_n (C_bullet) = Z_n \/ B_n = op("coker")(B_n -> Z_n)$.
] <co4-u3-def-homology>

#example("A two-term complex and its homology")[
  In $op("Ch")(op("Ab"))$ let $C_bullet$ be $0 -> ZZ ->^(dot 2) ZZ -> 0$, with $C_1 = C_0 = ZZ$. Then $Z_1 = op("ker")(dot 2) = 0 = B_1$, so $H_1(C_bullet) = 0$; and $Z_0 = ZZ$, $B_0 = op("im")(dot 2) = 2 ZZ$, so $H_0(C_bullet) = ZZ \/ 2 ZZ$; all other homology vanishes. The only nonzero differential is injective, so the failure of exactness is concentrated in degree $0$.
] <co4-u3-ex-two-term>

#lemma("Homology is a functor")[
  Let $A$ be abelian. For each $n$, $H_n$ is a functor $op("Ch")(A) -> A$ sending a chain
  map $f$ to $H_n (f)$, with $H_n (op("id")) = op("id")$ and $H_n (g compose f) = H_n (g) compose H_n (f)$.
] <co4-u3-lem-homology-functor>

#proof[
  If $z: Z_n (C_bullet) -> C_n$ is the inclusion then $partial^D_n f_n z = f_(n-1) partial^C_n z = 0$, so $f_n z$ factors
  uniquely through $z': Z_n (D_bullet) -> D_n$: there is $Z_n (f)$ with $z' Z_n (f) = f_n z$. Similarly $f_n$ maps $B_n (C_bullet)$ into $B_n (D_bullet)$
  because $f_n partial^C_(n+1) = partial^D_(n+1) f_(n+1)$, so $f_n$ induces $H_n (f)$ on the cokernels defining $H_n$. The functor
  laws follow from uniqueness of the factorizations: the induced map of $op("id")$ is $op("id")$, and the induced map of a composite
  is the composite of the induced maps.
]

Applying the snake lemma (@co4-u3-thm-snake) to adjacent degrees of a short exact sequence of chain complexes splices the induced homology maps into a single long exact sequence.

#proposition("Long exact homology sequence")[
  Let $A$ be abelian and let $0 -> C_bullet ->^(i) D_bullet ->^(p) E_bullet -> 0$ be a short
  exact sequence of chain complexes. Then there are $delta_n: H_n (E_bullet) -> H_(n-1)(C_bullet)$ such that
  $ dots -> H_n (C_bullet) -> H_n (D_bullet) -> H_n (E_bullet) ->^(delta_n) H_(n-1)(C_bullet) -> H_(n-1)(D_bullet) -> dots $
  is exact.
] <co4-u3-prop-long-exact>

#proof-sketch[
  Apply the snake lemma (@co4-u3-thm-snake) to the diagram whose top row is $C_n \/ B_n (C_bullet) -> D_n \/ B_n (D_bullet) -> E_n \/ B_n (E_bullet)
  -> 0$, whose bottom row is $0 -> Z_(n-1)(C_bullet) -> Z_(n-1)(D_bullet) -> Z_(n-1)(E_bullet)$, and whose vertical maps are induced by the differentials; identifying the kernels of those vertical maps as $H_n$ and their cokernels as $H_(n-1)$ makes the connecting morphisms $delta_n$. The missing step, which we do not repeat, is the exactness of the two displayed rows, where the maps on cycles and on chains modulo boundaries are compared; it is carried out in Stacks #("\u{00A7}")13, Lemma 13.6.
]

Just as continuous homotopies make topological invariants agree, a degree-$(+1)$ chain homotopy makes two chain maps indistinguishable on homology.

#definition("Chain homotopy")[
  Let $A$ be additive and let $f, g: C_bullet -> D_bullet$ be chain maps. A *chain homotopy* $h: f tilde.eq g$ is a family $h_n: C_n -> D_(n+1)$ with
  $ forall n, quad f_n - g_n = partial^D_(n+1) compose h_n + h_(n-1) compose partial^C_n. $
  Two chain maps are *homotopic* ($f tilde.eq g$) if such a family $(h_n)$ exists, and a chain map $f$ is a *homotopy equivalence* if $exists g : D_bullet -> C_bullet$ (chain map) with $g compose f tilde.eq op("id")_(C_bullet)$ and $f compose g tilde.eq op("id")_(D_bullet)$.
] <co4-u3-def-homotopy>

#example("A contractible chain complex via chain homotopy")[
  Let $C_bullet$ be $0 -> ZZ ->^(op("id")) ZZ -> 0$ concentrated in degrees $1$ and $0$. Setting $h_0 = op("id")_ZZ : C_0 -> C_1$ and $h_n = 0$ otherwise gives $partial_1 compose h_0 + h_(-1) compose partial_0 = op("id")_(C_0)$ and $partial_2 compose h_1 + h_0 compose partial_1 = op("id")_(C_1)$, so $op("id")_(C_bullet) tilde.eq 0$. Thus $C_bullet$ is chain-homotopy equivalent to the zero complex, explaining why $H_n (C_bullet) = 0$ for all $n$.
] <co4-u3-ex-null-homotopy>

#theorem("Homotopic maps induce the same map on homology")[
  Let $A$ be abelian, let $f, g: C_bullet -> D_bullet$ be chain maps
  and suppose $f tilde.eq g$. Then $H_n (f) = H_n (g)$ for every $n$.
] <co4-u3-thm-homotopy-invariance>

#proof[
  Let $z: Z_n (C_bullet) -> C_n$ and $z': Z_n (D_bullet) -> D_n$ be the cycle inclusions,
  and let $q_C$ and $q_D$ be the respective quotient maps to homology. By @co4-u3-lem-homology-functor,
  $H_n (f) q_C = q_D Z_n (f)$, and similarly for $g$. Since $partial^C_n z = 0$,
  $ z' (Z_n (f) - Z_n (g)) = (f_n - g_n) z = partial^D_(n+1) h_n z . $
  The right-hand side factors through the boundary subobject of $D_n$. Cancelling $z'$
  shows that $Z_n (f) - Z_n (g)$ factors through $B_n (D_bullet)$ inside $Z_n (D_bullet)$,
  so $q_D (Z_n (f) - Z_n (g)) = 0$. As $q_C$ is epic, $H_n (f) = H_n (g)$.
]

#remark("Chain homotopy is not topological homotopy")[
  The notions are related but not the same. A topological homotopy
  between continuous maps $u, v: X -> Y$ is a continuous $H: X times [0, 1] -> Y$ restricting to $u$ and $v$ at the ends; it induces
  a chain homotopy between the induced maps of singular chain complexes: the prism operator $P$ of
  @co4-unit-homology satisfies $partial P + P partial = C_* (v) - C_* (u)$, so $h = -P$
  has the sign in @co4-u3-def-homotopy. Consequently $H_n (u) = H_n (v)$ by
  @co4-u3-thm-homotopy-invariance. A chain homotopy is a purely
  algebraic datum: a family of morphisms $h_n$ in an additive category, writable for complexes of modules that come from no space,
  and a relation between chain maps rather than between maps of spaces. The implication "topological homotopy $=>$ chain homotopy"
  is one-directional in general: @co4-u3-thm-homotopy-invariance shows that $H_n$ is constant on chain-homotopy classes, and
  topological homotopy provides one source of such classes.
]

== Exact Functors <co4-u3-sec-functors>

Throughout this section $R$ is a commutative ring, $R$-Mod is the category of $R$-modules, and $times.o$ means $times.o_R$.

#recall("Modules and the tensor\u{2013}Hom adjunction")[
  By #part-ref(<co3-def-tensor-product>, [Part IV Chapter 3]), $M times.o_R N$ classifies $R$-bilinear maps out of $M times N$, and by #part-ref(<co3-thm-tensor-hom>, [the tensor--Hom adjunction]) there is a natural isomorphism $op("Hom")_R (M times.o_R N, L) tilde.equiv op("Hom")_R (M, op("Hom")_R (N, L))$.
]

Functors between abelian categories rarely preserve all exact sequences, so we distinguish whether they preserve kernels (left) or cokernels (right).

#definition("Left exact, right exact and exact functors")[
  Let $F: A -> B$ be an additive functor between abelian categories.
  - $F$ is *left exact* if every short exact sequence yields a left exact sequence in $B$:
    $
      forall (0 -> X -> Y -> Z -> 0 "exact in" A), \
      quad (0 -> F X -> F Y -> F Z "exact in" B).
    $
  - $F$ is *right exact* if every short exact sequence yields a right exact sequence in $B$:
    $
      forall (0 -> X -> Y -> Z -> 0 "exact in" A), \
      quad (F X -> F Y -> F Z -> 0 "exact in" B).
    $
  - $F$ is *exact* if it is both left exact and right exact (preserving all short exact sequences).
] <co4-u3-def-exact-functor>

An additive functor preserves zero morphisms and finite biproducts, so only kernels and cokernels are at issue. A left exact
functor preserves kernels but not necessarily cokernels, a right exact functor the other way round; the two fundamental functors
of module theory are each exact on one side only.

#proposition("Hom is left exact")[
  Let $0 -> N' ->^(i) N ->^(p) N'' -> 0$ be short exact in $R$-Mod and let $M$ be an
  $R$-module. Then
  $ 0 -> op("Hom")_R (M, N') ->^(i_*) op("Hom")_R (M, N) ->^(p_*) op("Hom")_R (M, N'') $
  is exact, where $i_*(u) = i compose u$ and $p_*(u) = p compose u$. Dually, for any
  $R$-module $L$, $op("Hom")_R (-, L)$ is left exact:
  $ 0 -> op("Hom")_R (N'', L) -> op("Hom")_R (N, L) -> op("Hom")_R (N', L) $
  is exact.
] <co4-u3-prop-hom-left-exact>

#proof[
  (i) $i_*$ is injective: if $i compose u = 0$ and $i$ is monic then $u = 0$. (ii) $p_* i_* = 0$: indeed $p_* i_*(u)
  = p compose i compose u = 0$. (iii) $op("ker") p_* subset.eq op("im") i_*$: let $p compose u = 0$. Since $i = op("ker") p$, $u$
  factors uniquely through $i$, say $u = i compose v$ with $v: M -> N'$; then $u = i_*(v)$. Together with (i) and (ii) this is
  exactness at the first two Hom terms. The dual statement is the same three steps with arrows reversed, using that $p$ is epic in place
  of $i$ monic.
]

#proposition("Tensor is right exact")[
  Let $0 -> M' ->^(i) M ->^(p) M'' -> 0$ be short exact in $R$-Mod and let $N$ be
  an $R$-module. Then
  $ M' times.o N ->^(i times.o op("id")) M times.o N ->^(p times.o op("id")) M'' times.o N -> 0 $
  is exact.
] <co4-u3-prop-tensor-right-exact>

#proof[
  The map $p times.o op("id")$ is epic: a generator $m'' times.o n$ is the image of $m times.o n$ for any lift $m$ of $m''$. The
  composite is zero because $(p times.o op("id"))(i times.o op("id")) = (p i) times.o op("id") = 0$. For the reverse inclusion let $K = op("ker")
  p = op("im") i$ and define $psi: M'' times.o N -> (M times.o N) \/ op("im")(i times.o op("id"))$ by $psi(m'' times.o n) = [m times.o n]$ for any $m$ with $p(m)
  = m''$. It is well defined: two lifts differ by $i(m')$, and $i(m') times.o n$ lies in $op("im")(i times.o op("id"))$. It is bilinear, hence
  a morphism, and it is inverse to the morphism induced by $p times.o op("id")$, which is well defined because $p times.o op("id")$ kills $op("im")(i
  times.o op("id"))$. Hence $op("ker")(p times.o op("id")) = op("im")(i times.o op("id"))$.
]

#example([Failure of right exactness for $op("Hom")$ and left exactness for $times.o$])[
  Neither functor is exact in general. For $M = ZZ \/ n ZZ$ with $n >= 2$, applying $op("Hom")_ZZ (M, -)$ to the short exact sequence $0 -> ZZ ->^(dot n) ZZ -> ZZ \/ n ZZ -> 0$ gives
  $
    0 -> op("Hom")(M, ZZ) -> op("Hom")(M, ZZ) -> op("Hom")(M, ZZ \/ n ZZ),
  $
  where $op("Hom")(M, ZZ) = 0$ and $op("Hom")(M, ZZ \/ n ZZ) tilde.equiv ZZ \/ n ZZ$, so the last map fails to be surjective. Similarly, $- times.o ZZ \/ n ZZ$ turns the same sequence into
  $
    ZZ \/ n ZZ ->^(dot n) ZZ \/ n ZZ -> ZZ \/ n ZZ times.o ZZ \/ n ZZ -> 0,
  $
  whose first map is zero ($n x = 0$ in $ZZ \/ n ZZ$) and therefore fails to be injective.
] <co4-u3-ex-hom-tensor-fail>

The missing surjectivity and injectivity in @co4-u3-ex-hom-tensor-fail are precisely what $op("Ext")$ and $op("Tor")$ measure in @co4-u3-sec-ext-tor.

== Projectives, Injectives and Resolutions <co4-u3-sec-resolutions>

If we replace an arbitrary module $M$ by a resolution built from objects on which $op("Hom")$ and $times.o$ *are* exact, applying $op("Hom")$ or $times.o$ and taking homology turns the exactness defects into well-defined groups.

#definition("Projective and injective objects")[
  Let $A$ be abelian.
  - An object $P$ is *projective* if every morphism out of $P$ lifts along every epimorphism:
    $
      forall e : X -> Y "epic", forall f : P -> Y, \
      quad exists g : P -> X, (e compose g = f).
    $
  - Dually, an object $I$ is *injective* if every morphism into $I$ extends along every monomorphism:
    $
      forall m : X -> Y "monic", forall f : X -> I, \
      quad exists g : Y -> I, (g compose m = f).
    $
] <co4-u3-def-projective>

#dgm-img("part4-core-unit03-homological-algebra-346")

Equivalently $P$ is projective iff $op("Hom")(P, -)$ is exact, and $I$ is injective iff $op("Hom")(-, I)$ is exact (Stacks #("\u{00A7}")27, Lemma 27.2 and #("\u{00A7}")28, Lemma 28.2). Over a ring $R$, projectivity reduces to splitting an epimorphism from a free module.

*Proof strategy.* In the forward direction, projectivity lifts $op("id")_P$ through a surjection $F -> P$ from a free module $F$, splitting $F$ as $P plus.o op("ker") pi$ by @co4-u3-prop-splitting; in the reverse direction, a free module lifts maps along any epimorphism basis element by basis element, and the summand inherits that lift.

#proposition("Projective modules are summands of free modules")[
  Let $R$ be a ring and let $P$ be an $R$-module. Then
  $P$ is projective if and only if $P$ is a direct summand of a free $R$-module.
] <co4-u3-prop-projective-free>

#proof[
  ($=>$) Choose a free $F$ and an epimorphism $pi: F -> P$, for instance the free module on a generating set of
  $P$. Since $P$ is projective, $op("id")_P$ lifts along $pi$ to $s: P -> F$ with $pi s = op("id")_P$. Then $F tilde.equiv P plus.o op("ker")
  pi$: the morphism $P plus.o op("ker") pi -> F$, $(p, k) |-> s(p) + k$, is an isomorphism with inverse $f |-> (pi(f), f - s pi(f))$,
  so $P$ is a summand of $F$.

  ($<=$) Let $F = P plus.o Q$ be free. A morphism $P -> Y$ extends by zero on $Q$ to $F -> Y$; since $F$ is free, choose a basis $(e_j)$
  and lifts $x_j in X$ of the images of $e_j$ along the epimorphism $e: X -> Y$, then define $F -> X$ on the basis by $e_j |->
  x_j$. Restricting this lift along the inclusion $P -> F$ gives the required lift, so $P$ is projective.
]

#example([Projective, non-projective, injective, and non-injective $ZZ$-modules])[
  + *Projective vs. non-projective:* Every free $ZZ$-module $ZZ^(plus.o I)$ is projective by @co4-u3-prop-projective-free. By contrast, $ZZ \/ n ZZ$ ($n >= 2$) is *not* projective: if it were, the epimorphism $ZZ arrow.r.twohead ZZ \/ n ZZ$ would admit a section $s : ZZ \/ n ZZ -> ZZ$, which is impossible because $op("Hom")_ZZ (ZZ \/ n ZZ, ZZ) = 0$.
  + *Injective vs. non-injective:* The $ZZ$-module $QQ$ is divisible ($n QQ = QQ$ for every $n != 0$) and injective, whereas $ZZ$ is *not* injective: the inclusion $2 ZZ arrow.r.hook ZZ$ with map $2 k |-> k$ cannot extend to a $ZZ$-linear map $phi : ZZ -> ZZ$ because $2 phi (1) = phi (2) = 1$ has no integer solution.
] <co4-u3-ex-proj-inj-z>

Replacing an arbitrary module by an exact sequence of projective or injective modules requires knowing that enough such objects exist.

#definition("Enough projectives and injectives")[
  Let $A$ be an abelian category.
  - $A$ has *enough projectives* if every object receives an epimorphism from a projective object, and *enough injectives* if every object embeds into an injective object:
    $
      A "has enough projectives" &<=> forall Y, exists P "projective", \
      &quad exists e : P -> Y "epic", \
      A "has enough injectives" &<=> forall X, exists I "injective", \
      &quad exists m : X -> I "monic".
    $
  - A *projective resolution* of $M$ is an exact sequence
    $ dots -> P_2 -> P_1 -> P_0 -> M -> 0 $
    with $P_n$ projective for every $n >= 0$.
] <co4-u3-def-resolution>

*Proof strategy.* Reduce extension along arbitrary monomorphisms $A subset.eq B$ to left ideals $I subset.eq R$ by choosing a maximal partial extension via Zorn's lemma and extending one element $b in B without A$ at a time; then embed any module into a product of copies of $op("Hom")_ZZ (R, QQ \/ ZZ)$, using the tensor--Hom adjunction and divisibility of $QQ \/ ZZ$ to verify injectivity.

#theorem("Baer's criterion and enough injectives for modules")[
  Let $R$ be a ring and $E$ a left $R$-module. Then $E$ is injective if and only if every $R$-linear map from a left ideal extends to $R$:
  $
    E "is injective" quad <=> quad &forall I subset.eq R "left ideal", forall phi in op("Hom")_R (I, E), \
    &quad exists tilde(phi) in op("Hom")_R (R, E), quad tilde(phi)|_I = phi.
  $
  Moreover, every left $R$-module embeds in an injective module.
] <co4-u3-thm-baer-enough-injectives>

#proof-sketch[
  Necessity follows from injectivity applied to $I -> R$. For sufficiency, extend a map $A -> E$ along a monomorphism $A subset.eq B$ as far as possible by Zorn's lemma. If the maximal domain $A'$ omits $b in B$, the set $I = {r in R : r b in A'}$ is a left ideal and $r |-> f'(r b)$ extends to $R -> E$ by hypothesis, say with value $e$ at $1$. Then $a + r b |-> f'(a) + r e$ extends $f'$ to $A' + R b$, a contradiction. Thus $E$ is injective.

  For enough injectives, take $D = QQ \/ ZZ$, an injective cogenerator of abelian groups. For each $phi : M -> D$, the left module $E_D = op("Hom")_ZZ (R, D)$, with $(a psi)(r) = psi (r a)$, is injective because $op("Hom")_R (-, E_D) tilde.equiv op("Hom")_ZZ (-, D)$ is exact. The product of these modules over all $phi$ is injective, and $m |-> (r |-> phi (r m))_phi$ embeds $M$ in it: a $phi$ separating a nonzero $m$ detects the value at $r=1$.
]

$R$-Mod has enough projectives, because every module is a quotient of a free module and free modules are projective by @co4-u3-prop-projective-free.
The enough-injectives construction is given in @co4-u3-thm-baer-enough-injectives, so injective resolutions exist.

#reference-note[
  Baer's criterion and the product embedding into copies of $op("Hom")_ZZ (R, QQ \/ ZZ)$ are sketched in
  @co4-u3-thm-baer-enough-injectives. The omitted set-theoretic and adjunction details (checking Zorn's lemma chain conditions, divisibility of $QQ \/ ZZ$, and exactness of products of injectives) are given in Stacks #("\u{00A7}")27 (Definitions 27.1 and 27.4, Lemma 27.2). In particular, injective resolutions exist, so right-derived
  functors in the second variable can be defined as in @co4-u3-sec-ext-tor.
]

== Ext and Tor <co4-u3-sec-ext-tor>

We can now define the derived invariants that repair the one-sided exactness of $op("Hom")$ and $times.o$.

#definition("Ext and Tor")[
  Let $R$ be a commutative ring, $M, N$ be $R$-modules and $P_bullet -> M$ a projective resolution. The *Ext-groups*
  are $op("Ext")_R^n (M, N) = H^n (op("Hom")_R (P_bullet, N))$, the cohomology of $0 -> op("Hom")(P_0, N) -> op("Hom")(P_1, N) -> dots$
  with differentials given by precomposition with those of $P_bullet$. The *Tor-groups* are $op("Tor")_n^R (M, N)
  = H_n (P_bullet times.o_R N)$.
] <co4-u3-def-ext>

Both constructions are additive functors in each variable. Left exactness of contravariant Hom gives
the exact sequence $0 -> op("Hom")_R (M, N) -> op("Hom")_R (P_0, N) -> op("Hom")_R (P_1, N)$,
so $op("Ext")_R^0 (M, N) tilde.equiv op("Hom")_R (M, N)$. Right exactness of tensor gives
 $op("Tor")_0^R (M, N) tilde.equiv M times.o_R N$. When $M = P$ is itself projective, the
one-term resolution $0 -> P ->^(op("id")) P -> 0$ shows that $op("Ext")_R^n (P, N) = 0$
and $op("Tor")_n^R (P, N) = 0$ for all $n >= 1$. The definitions are independent of
the choice of resolution, by the comparison theorem cited below.

#reference-note[
  Independence of the projective resolution is the comparison theorem for resolutions together with @co4-u3-thm-homotopy-invariance
  applied to the Hom complex; both are proved in #note-ref(<p5-note-derived>, [Extended Note 3]). For $n = 1$ it can also be read off from the description of $op("Ext")_R^1
  (M, N)$ as the set of isomorphism classes of extensions $0 -> N -> E -> M -> 0$ (where equivalences induce the identity on $N$ and $M$, Stacks #("\u{00A7}")6, Definition 6.2), which mentions no
  resolution. The balancedness of $op("Tor")$ is likewise deferred to #note-ref(<p5-note-derived>, [Extended Note 3]).
]

#example("Computing the first Ext group of a cyclic group")[
  Let $n >= 1$ and $M = ZZ \/ n ZZ$. The sequence $0 -> ZZ
  ->^(dot n) ZZ ->^(pi) ZZ \/ n ZZ -> 0$ is a free resolution $P_bullet -> M$ with $P_0 = P_1 = ZZ$ and $P_k = 0$ for $k >= 2$. Applying
  $op("Hom")_ZZ (-, ZZ)$ and using $op("Hom")(ZZ, ZZ) tilde.equiv ZZ$, with differential $u |-> u compose (dot n) = dot n compose u$, gives
  the cochain complex $0 -> ZZ ->^(dot n) ZZ -> 0$. Therefore $op("Ext")_ZZ^0 (M, ZZ) = op("ker")(dot n) = 0$ and $op("Ext")_ZZ^1
  (M, ZZ) = op("coker")(dot n) = ZZ \/ n ZZ$, while $op("Ext")_ZZ^k (M, ZZ) = 0$ for $k >= 2$ because $P_k = 0$. The class of $0
  -> ZZ ->^(dot n) ZZ -> ZZ \/ n ZZ -> 0$ is a generator, consistent with the interpretation of $op("Ext")^1$ as extensions of
  $ZZ \/ n ZZ$ by $ZZ$. Replacing $ZZ$ by $ZZ \/ m ZZ$ gives $op("Ext")_ZZ^1 (ZZ \/ n ZZ, ZZ \/ m ZZ) tilde.equiv ZZ \/ op("gcd")(n, m) ZZ$.
] <co4-u3-ex-ext>

#example("Computing the first Tor group of two cyclic groups")[
  Hence, writing $g = op("gcd")(n, m)$,
  $
    op("Tor")_1^ZZ (ZZ \/ n ZZ, ZZ \/ m ZZ) &= op("ker")(dot n) = {x in ZZ \/ m ZZ : n x = 0} \
    &= (m \/ g) ZZ \/ m ZZ tilde.equiv ZZ \/ g ZZ, \
    op("Tor")_0^ZZ (ZZ \/ n ZZ, ZZ \/ m ZZ) &= op("coker")(dot n) tilde.equiv ZZ \/ g ZZ,
  $
  and higher Tor-groups vanish. In particular $ZZ \/ n ZZ times.o ZZ \/ m ZZ tilde.equiv ZZ \/ op("gcd")(n, m) ZZ$, and the two examples
  show that $op("Ext")$ and $op("Tor")$ detect torsion that $op("Hom")$ and $times.o$ alone do not see.
] <co4-u3-ex-tor>

== Connections <co4-u3-sec-connections>

The language of this chapter is that of @co4-unit-homology made explicit. There the singular chain complex $C_bullet (X; ZZ)$ is a complex
of free abelian groups, a continuous map induces a chain map and a topological homotopy a chain homotopy; @co4-u3-thm-homotopy-invariance
makes $H_n$ a homotopy invariant, and the long exact sequence of a pair is an instance of @co4-u3-prop-long-exact. The categorical
vocabulary is that of #part-ref(<co2-unit-categories>, [Part II]): category, functor and natural transformation were defined there without additive structure, and
here the additive and abelian hypotheses are added so that kernels, cokernels and the coimage--image comparison exist. A left
exact functor preserves finite limits and a right exact functor finite colimits; $op("Hom")$ is left exact because it preserves
limits and $times.o$ is right exact because it is a left adjoint, and that adjunction is the Part II statement behind the asymmetry
of @co4-u3-sec-functors.

The contrast with #part-ref(<co4-unit-functional>, [Part VI's functional-analysis chapter]) is the reason for the hypotheses. Banach spaces with bounded maps are additive but not
abelian, as @co4-u3-ex-banach shows, so the snake lemma and the long exact sequence are unavailable there without extra hypotheses
(closed range, complemented subspaces, or the language of exact categories). Finally #part-ref(<co4-unit-connections>, [Part IX Chapter 9, "Connecting the Structures: Comparison and Formalization"]) uses these constructions
as a common language: chain complexes over $R$-Mod, their homology, and $op("Ext")$ and $op("Tor")$ are computable invariants
comparing the structures of Parts II and IV; the full derived-functor theory is in #note-ref(<p5-note-derived>, [Extended Note 3]).

Returning to our opening question, the abelian axioms (@co4-u3-def-abelian) identify the precise categorical structure behind Chapter 4's proofs: additivity provides differences and biproducts, kernels and cokernels exist everywhere, and $op("Coim") f tilde.equiv op("im") f$ rules out both non-normal images (as in $op("Grp")$) and morphisms that are monic and epic but not isomorphisms (as in $op("Ban")$). In any abelian category, the snake lemma and chain homotopy drive long exact sequences and invariance, while projective resolutions turn the one-sided exactness failures of $op("Hom")$ and $times.o$ into $op("Ext")$ and $op("Tor")$.

#key-idea[
  Exactness at $A_n$ is the equality $op("im") f_(n+1) = op("ker") f_n$ of two subobjects, and $H_n = Z_n \/ B_n$ measures its obstruction. In any *abelian category* (additive with kernels, cokernels, and $op("Coim") f tilde.equiv op("im") f$), the *snake lemma* constructs connecting morphisms for long exact homology sequences and *chain homotopy* guarantees $H_n (f) = H_n (g)$ independently of topology; *projective resolutions* then extend the one-sided exactness of $op("Hom")$ and $times.o$ into the derived invariants $op("Ext")^n_R$ and $op("Tor")_n^R$.
]

== Exercises <co4-u3-sec-exercises>

#exercise("(foundational) Monomorphisms, kernels and exactness")[
  Let $A$ be abelian and $f: X -> Y$. (a) Show that $f$
  is monic iff $op("ker") f$ is a zero object, and dually that $f$ is epic iff $op("coker") f$ is a zero object. (b) Deduce that
  $0 -> X ->^(f) Y$ is exact iff $f$ is monic and $X ->^(f) Y -> 0$ is exact iff $f$ is epic. (c) Show that a morphism which is
  both monic and epic is an isomorphism, and deduce that in $0 -> A ->^(i) B ->^(p) C -> 0$ the morphism $i$ is a kernel of $p$
  and $p$ a cokernel of $i$.
] <co4-u3-exer-foundations>

#exercise("The dual half of the five lemma")[
  Write out the dual chase in @co4-u3-thm-five: if $f_5$ is monic and $f_2,
  f_4$ are epic, then $f_3$ is epic. You may either reverse all arrows and dualize the mono chase, or chase elements in $R$-Mod.
] <co4-u3-exer-five-dual>

#exercise("Ext and Tor for cyclic groups")[
  Let $n, m >= 1$ and $g = op("gcd")(n, m)$. Using $0 -> ZZ ->^(dot n) ZZ ->
  ZZ \/ n ZZ -> 0$: (a) compute $op("Ext")_ZZ^0 (ZZ \/ n ZZ, ZZ \/ m ZZ)$ and $op("Ext")_ZZ^1 (ZZ \/ n ZZ, ZZ \/ m ZZ)$; (b) compute
  $op("Tor")_0^ZZ (ZZ \/ n ZZ, ZZ \/ m ZZ)$ and $op("Tor")_1^ZZ (ZZ \/ n ZZ, ZZ \/ m ZZ)$; (c) explain why the answers are consistent
  with $op("Ext")^1$ classifying extensions $0 -> ZZ \/ m ZZ -> E -> ZZ \/ n ZZ -> 0$ and with $op("Tor")_0$ being the tensor product.
] <co4-u3-exer-tor-gcd>

#exercise("Banach spaces are additive but not abelian")[
  Let $op("Ban")$ be the category of Banach spaces over $RR$ with
  bounded linear maps. (a) Show that $op("Ban")$ is additive: describe the zero object, the biproduct and the group structure on
  $op("Hom")(X, Y)$. (b) For $T: ell^1 -> ell^1$, $(T x)_n = x_n \/ n$, identify $op("ker") T$, $op("coker") T$, $op("Coim") T$
  and $op("im") T$, and show that $op("Coim") T -> op("im") T$ is not an isomorphism. (c) Show that $T$ is an epimorphism which
  is not surjective, and show that it is monic as well. Explain why a morphism that is both monic
  and epic but not an isomorphism cannot occur in an abelian category.
] <co4-u3-exer-banach-not-abelian>

#exercise("Homotopy classes of chain maps")[
  Let $A$ be additive and let $C_bullet, D_bullet$ be chain complexes of $A$. (a) Show
  that chain homotopy is an equivalence relation on the set of chain maps $C_bullet -> D_bullet$. (b) Show that if $f tilde.eq f'$ and $g tilde.eq g'$
  then $g compose f tilde.eq g' compose f'$ whenever the composites are defined; deduce that chain complexes with homotopy classes of
  chain maps form a category $K(A)$. (c) Assume further that $A$ is abelian; show that $H_n$ is constant on homotopy classes, so that it defines a functor $K(A) ->
  A$. Explain why additivity alone does not guarantee the cokernels used to define homology: for a field $k$,
  consider multiplication by $t$ on $R = k[t] \/ (t^2)$ in the category of finite-rank free $R$-modules.
  Show that this morphism has no cokernel in that category.
] <co4-u3-exer-homotopy-category>

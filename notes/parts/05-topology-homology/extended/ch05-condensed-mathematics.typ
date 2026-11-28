#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note
#import "/notes/common/template.typ": pdf-math-align, pdf-math-break
#import "/notes/common/tables.typ": data-table

= Condensed Mathematics and Functor-of-Points Unification <p5-note-condensed>

The previous note ended at a structural fault line (@co4-xf-sec-ban): the category $op("Ban")$ of Banach spaces
is additive, yet fails to be abelian because the bounded operator $(T x)_n = x_n slash n$ on $ell^1$ is monic
and epic without being an isomorphism (@co4-xf-prop-ban). The category $op("TopAb")$ of topological abelian groups
also has monic epimorphisms that are not isomorphisms: the identity $RR_"disc" -> RR$ is a continuous bijective
group homomorphism but not a homeomorphism. In Hausdorff topological groups or Banach spaces, a map with dense range
has zero cokernel. Without the Hausdorff requirement, the quotient by a dense subgroup is indiscrete but need
not be zero. Abelianness matters when applying the tools of #part-ref(<co4-unit-homalg>, [Part V's homological-algebra chapter]).

Clausen and Scholze's *condensed mathematics* uses Grothendieck's *functor-of-points principle* to record how
each profinite test space $S$ maps continuously into a space $X$: $X |-> (S |-> C(S, X))$. The associated
functor is faithful on all spaces and fully faithful on compactly generated spaces (on sequential spaces,
including metric spaces, for light condensed sets). The same restrictions give fully faithful embeddings of
topological modules over a discrete ring $R$ with those underlying spaces into condensed or light condensed
$R$-modules. These abelian categories have exact filtered colimits and coproducts; products are exact for
arbitrary small families in the full theory and for countable families in the light theory.

This note develops the core architecture of condensed and light condensed mathematics using only the categorical tools of Part II (#part-ref(<co2-unit-yoneda>, [Yoneda]), #part-ref(<co2-unit-limits>, [limits]), #part-ref(<co2-unit-adjunctions>, [adjunctions])) and the homological algebra of Part V. It also places condensed mathematics inside a broader cross-curriculum synthesis---showing how distributions in Part VII, smooth manifolds in Part IX, and schemes in Part X are all instances of the same probe-based viewpoint---while marking clearly where formal categorical structure ends and hard analytic inequalities begin.

== Four Realizations of the Functor-of-Points Principle <p5-cond-sec-unification>

A recurring shift across modern mathematics is to replace an internal description of an object ("what are its elements and subsets?") by an external one ("what are its morphisms from a well-behaved family of test probes?"). By the Yoneda lemma (#part-ref(<co2-unit-yoneda>, [Part II Chapter 3])), any object $X$ of a category $cal(C)$ is determined up to unique isomorphism by its functor of points $h_X = op("Hom")_cal(C) (-, X) : cal(C)^op -> op("Set")$. When the ambient category $cal(C)$ lacks good limits, quotients, or exactness, enlarging $cal(C)$ to a category of sheaves on a smaller site of *test objects* supplies the missing formal operations while retaining a faithful---and on well-behaved objects, fully faithful---copy of the classical theory.

Across this book, four major frameworks instantiate this single strategy:

#data-table(
  (
    ([Category theory (#part-ref(<co2-unit-yoneda>, [Part II]))],
      [All objects of $cal(C)$],
      [$X |-> op("Hom")_cal(C) (-, X)$ (presheaves, no gluing)],
      [Universal properties become representability; limits commute with $op("Hom")$]),
    ([Distributions (#part-ref(<cha-c06>, [Part VII]))],
      [Test functions $phi in S(RR^n)$ or $C_c^infinity (Omega)$],
      [$u |-> lr(chevron.l u, - chevron.r)$ (continuous linear functionals)],
      [Singular objects ($delta_a$, step functions) gain arbitrary derivatives and Fourier transforms]),
    ([Schemes (#part-ref(<ag-unit-schemes>, [Part X]))],
      [Affine schemes $op("Spec")(R)$, including $op("Spec")(k[epsilon] slash (epsilon^2))$],
      [$X |-> (R |-> op("Hom")(op("Spec")(R), X))$ (Zariski sheaves)],
      [Nilpotents and tangent vectors become geometric probes; fiber products glue formally]),
    ([Condensed spaces (this note)],
      [Profinite / Stone spaces (e.g. $NN union {infinity}$, $ZZ_p$, ${0, 1}^NN$)],
      [$X |-> (S |-> C(S, X))$ (coherent sheaves)],
      [Compactly generated topological abelian groups embed fully faithfully into an abelian category with $op("AB5")$ and $op("AB4")^*$]),
  ),
  columns: (1.05fr, 1.25fr, 1.35fr, 1.45fr),
  header: ([Framework], [Test probes], [Functor of points & gluing], [Structural payoff]),
  size: 9pt,
  inset: 4.5pt,
)

#key-idea[
  *What categorification buys---and what it does not.* Condensed mathematics supplies an abelian setting in which
  dense proper images can have nonzero cokernels and filtered colimits are exact. It does *not* eliminate the
  quantitative heart of functional analysis. Hahn--Banach, the Open Mapping theorem, Baire category, Sobolev
  embeddings, and spectral theory do not turn into diagram chases. The stronger homological statements in
  Clausen and Scholze's liquid theory (@p5-cond-rem-liquid) require quantitative $p$-norm inequalities.
] <p5-cond-key-scope>

== Profinite Test Spaces and the Coherent Site <p5-cond-sec-site>

To probe convergence and compactness without importing open-set pathologies, condensed mathematics uses *profinite* (equivalently *Stone*) spaces as its test objects. They are small enough to be completely combinatorial---limits of finite discrete sets---yet rich enough to contain convergent sequences, Cantor sets, and $p$-adic integers.

#definition("Compact Hausdorff, profinite, and extremally disconnected spaces")[
  Let $op("CompHaus")$ be the category of compact Hausdorff topological spaces and continuous maps.
  + A *profinite space* (or *Stone space*) is a compact Hausdorff, totally disconnected topological space; let $op("ProFin") subset.eq op("CompHaus")$ denote the full subcategory of profinite spaces. Equivalently, $S$ is profinite iff $S$ is homeomorphic to a cofiltered inverse limit $limits(lim)_(arrow.l.long_i) S_i$ of finite discrete spaces (and, by Stone duality, $op("ProFin")^op tilde.equiv op("BoolAlg")$, the category of Boolean algebras, via $S |-> op("Clopen")(S)$).
  + A compact Hausdorff space $S$ is *extremally disconnected* (or *Stonean*) if the closure of every open subset of $S$ is open. Let $op("Stonean") subset.eq op("ProFin")$ denote the full subcategory of extremally disconnected compact Hausdorff spaces.
] <p5-cond-def-profinite>

#example("Prototypical profinite test spaces")[
  + Every finite discrete set $F$ belongs to $op("Stonean") subset.eq op("ProFin")$.
  + The one-point compactification $NN union {infinity} = limits(lim)_(arrow.l.long_n) {0, 1, dots, n}$ (with $infinity$ as the limit point of $0, 1, 2, dots$) is profinite and metrizable, though not extremally disconnected (the closure of the open set of even integers contains $infinity$, hence is not open).
  + The Cantor set ${0, 1}^NN = limits(lim)_(arrow.l.long_n) {0, 1}^n$ and the ring of $p$-adic integers $ZZ_p = limits(lim)_(arrow.l.long_n) ZZ slash p^n ZZ$ (#part-ref(<ant6-def-padic>, [Part X's $p$-adic chapter])) are compact, Hausdorff, totally disconnected, and metrizable, hence profinite.
  + For any discrete set $I$, the Stone--#("\u{010C}")ech compactification $beta I$ is extremally disconnected, hence an object of $op("Stonean")$. In particular, every compact Hausdorff space $K$ admits a continuous surjection $beta(K_"disc") -> K$ from a Stonean space.
] <p5-cond-ex-profinite>

The gluing condition on these test spaces is encoded by the *coherent Grothendieck topology*, whose covers are finite jointly surjective families.

#definition("The coherent topology and condensed objects")[
  On any of the categories $cal(S) in {op("CompHaus"), op("ProFin"), op("Stonean")}$, a finite family
  ${f_i : S_i -> S}_(i=1)^n$ is a *coherent cover* if the induced map $union.sq_(i=1)^n S_i -> S$ is surjective.
  These families generate the covering sieves. For a category $cal(C)$ with finite products and equalizers
  (typically $op("Set")$, $op("Ab")$, or $op("Mod")_R$), sheaves $F : cal(S)^op -> cal(C)$ can be described
  explicitly on $op("CompHaus")$ and $op("ProFin")$ by the following two conditions:
  + (Finite disjoint unions) $F(emptyset)$ is terminal in $cal(C)$, and for every pair $S_1, S_2 in cal(S)$, the natural map $F(S_1 union.sq S_2) -> F(S_1) times F(S_2)$ is an isomorphism;
  + (Surjective descent) for every continuous surjection $pi : T -> S$ in $cal(S)$, the diagram
    $
      F(S) ->^(pi^*) F(T) arrows.rr^(p_1^*)_(p_2^*) F(T times_S T)
    $
    is an equalizer in $cal(C)$, where $p_1, p_2 : T times_S T -> T$ are the two projections from the fiber product.
  On $op("Stonean")$ only the finite disjoint-union condition is needed (@p5-cond-thm-site-equiv); the displayed
  fiber product need not exist there.

  Working in compatible universes (or with a sufficiently large strong-limit cardinal bound), the category of
  *condensed objects in $cal(C)$* is the sheaf category
  $
    op("Cond")(cal(C)) := op("Sh")(op("CompHaus"), cal(C)),
  $
  and a *condensed set* is an object of $op("Cond")(op("Set"))$.
] <p5-cond-def-condensed>

#remark("Profinite spaces are probes, not open subsets")[
  A frequent informal shorthand says that condensed mathematics "uses Stone spaces as open sets." Strictly speaking, a Stone space $S$ is not an open subset of a space $X$; rather, $op("ProFin")$ is the underlying category of a Grothendieck site whose covering families are finite jointly surjective continuous maps. In topology, a classical sheaf on a space $X$ evaluates on open inclusions $U subset.eq X$; in condensed mathematics, a sheaf evaluates on arbitrary test spaces $S in op("ProFin")$ mapping into $X$, exactly as a scheme evaluates on arbitrary affine test schemes $op("Spec")(R)$ mapping into it (#part-ref(<ag-extA-thm-yoneda>, [Part X's Yoneda embedding for schemes])).
] <p5-cond-rem-probes>

A remarkable feature of the coherent topology is that passing from all compact Hausdorff spaces down to profinite spaces---and even all the way down to extremally disconnected Stonean spaces---does not change the sheaf category at all.

#theorem("Equivalence of the compact Hausdorff, profinite, and Stonean sites")[
  The full inclusions $op("Stonean") arrow.r.hook op("ProFin") arrow.r.hook op("CompHaus")$ induce equivalences of sheaf categories
  $
    op("Sh")(op("CompHaus"), cal(C)) tilde.equiv op("Sh")(op("ProFin"), cal(C)) tilde.equiv op("Sh")(op("Stonean"), cal(C)).
  $
  Moreover, on $op("Stonean")$ every continuous surjection splits. A presheaf $F : op("Stonean")^op -> cal(C)$
  is therefore a sheaf iff it converts finite disjoint unions into finite products in $cal(C)$.
] <p5-cond-thm-site-equiv>

#proof-sketch[
  Every $K in op("CompHaus")$ receives a continuous surjection $beta(K_"disc") -> K$ from the Stone--#("\u{010C}")ech
  compactification of its underlying discrete set, and $beta(K_"disc")$ is extremally disconnected. Thus Stonean
  spaces supply covers in both $op("ProFin")$ and $op("CompHaus")$, and the comparison lemma yields the
  equivalences. By Gleason's theorem, every continuous surjection onto a Stonean space has a continuous section.
  Once $F$ sends finite coproducts to products, descent for a finite covering family reduces to descent for the
  map from its coproduct. On $op("Stonean")$ that map splits and generates the maximal sieve, whose descent
  condition holds for any presheaf.
] <p5-cond-proof-site-equiv>

#reference-note[
  For the full Grothendieck comparison argument and Gleason's projectivity theorem, see Clausen--Scholze, *Lectures on Condensed Mathematics* (2019), Lecture I--II, and the Lean formalization in `Mathlib.Condensed.Equivalence` and `Mathlib.Condensed.Explicit`.
]

== Light Condensed Sets and the Comparison with Topological Spaces <p5-cond-sec-light-top>

Because $op("CompHaus")$ and $op("ProFin")$ are proper classes (there are compact Hausdorff spaces of arbitrarily large cardinality), defining $op("Cond")(op("Set"))$ formally requires either a Grothendieck universe shift or a filtered colimit over strong limit cardinals $kappa$. For almost all of classical analysis, metric geometry, functional analysis, and $p$-adic arithmetic, a much simpler, essentially small site suffices: Clausen and Scholze's *light* condensed sets.

#definition("Light profinite spaces and light condensed objects")[
  A *light profinite space* is a profinite space homeomorphic to a countable (equivalently sequential) inverse limit $limits(lim)_(arrow.l.long_(n in NN)) S_n$ of finite discrete spaces; equivalently, a metrizable (or second-countable) profinite space. Let $op("LightProFin") subset.eq op("ProFin")$ be the full subcategory of light profinite spaces, equipped with the coherent topology (finite jointly surjective covers). For a category $cal(C)$, the category of *light condensed objects in $cal(C)$* is
  $
    op("LightCond")(cal(C)) := op("Sh")(op("LightProFin"), cal(C)),
  $
  and $op("LightCond")(op("Set"))$ is the category of *light condensed sets*.
] <p5-cond-def-light>

Every light profinite space embeds as a closed subset of the Cantor set ${0, 1}^NN$, so $op("LightProFin")$ is *essentially small* (equivalent to a small category) and no cardinal cutoffs are needed: hom-sets in $op("LightCond")(cal(C))$ are automatically small sets. Both $NN union {infinity}$ and $ZZ_p$ lie in $op("LightProFin")$.

We now connect both sites back to ordinary point-set topology.

#definition("The condensed set associated to a topological space")[
  For any topological space $X in op("Top")$, define the presheaf $underline(X)$ on $op("CompHaus")$ (respectively on $op("LightProFin")$) by
  $
    underline(X)(S) := C(S, X) = op("Hom")_op("Top") (S, X),
  $
  with restriction along a continuous map $g : T -> S$ given by precomposition $g^*(f) = f compose g$.
] <p5-cond-def-top-to-cond>

#proposition([$underline(X)$ is a condensed and light condensed set])[
  For every topological space $X$, the presheaf $underline(X)$ satisfies the explicit sheaf condition of @p5-cond-def-condensed, defining functors $underline((-)) : op("Top") -> op("Cond")(op("Set"))$ and $underline((-)) : op("Top") -> op("LightCond")(op("Set"))$.
] <p5-cond-prop-top-sheaf>

#proof[
  For finite disjoint unions, a function $S_1 union.sq S_2 -> X$ is continuous iff its restrictions to the clopen summands $S_1$ and $S_2$ are continuous, giving $C(S_1 union.sq S_2, X) tilde.equiv C(S_1, X) times C(S_2, X)$ and $C(emptyset, X) = {*}$.

  For surjective descent, let $pi : T -> S$ be a continuous surjection between compact Hausdorff (in particular, light profinite) spaces. Since $T$ is compact and $S$ is Hausdorff, $pi$ is a closed map, hence a *quotient map* in $op("Top")$ (#part-ref(<co3-lem-compact-hausdorff-normal>, [Part V Chapter 1])): a function $h : S -> X$ is continuous iff $h compose pi : T -> X$ is continuous. Pullback $pi^* : C(S, X) -> C(T, X)$ is injective because $pi$ is surjective. Its image consists precisely of those $f in C(T, X)$ that are constant on every fiber of $pi$, i.e. that satisfy $f(t_1) = f(t_2)$ whenever $pi(t_1) = pi(t_2)$, which is the exact condition $p_1^*(f) = p_2^*(f)$ in $C(T times_S T, X)$: any such $f$ factors uniquely through a set map $h : S -> X$ with $f = h compose pi$, and $h$ is automatically continuous because $pi$ is a quotient map. Thus $C(S, X) -> C(T, X) arrows.rr C(T times_S T, X)$ is an equalizer.
] <p5-cond-proof-top-sheaf>

How much information does $X |-> underline(X)$ preserve? Evaluation at the one-point space
$* in op("LightProFin") subset.eq op("CompHaus")$ recovers the underlying set $underline(X)(*) = C(*, X) tilde.equiv X$.
For each $x in F(S)$ there is an evaluation map $S -> F(*)$ sending $s$ to $s^*(x)$, where $s : * -> S$. These maps
supply the topology on $F(*)$ for the left adjoint.

#theorem("Adjunction with Top and full faithfulness on classical spaces")[
  The functor $underline((-)) : op("Top") -> op("Cond")(op("Set"))$ admits a left adjoint
  $(-)_"top" : op("Cond")(op("Set")) -> op("Top")$. It equips $F(*)$ with the final topology for the evaluation maps
  $s |-> s^*(x)$ as $S$ ranges over compact Hausdorff test spaces and $x$ ranges over $F(S)$. The light
  version uses the same construction with $S in op("LightProFin")$.
  + In both settings, the counit $(underline(X))_"top" -> X$ is a continuous bijection, so $underline((-))$ is *faithful* on all of $op("Top")$.
  + On $op("Cond")(op("Set"))$, the counit is a homeomorphism iff $X$ is *compactly generated* (a subset $U subset.eq X$ is open iff $f^(-1)(U)$ is open for every continuous $f : K -> X$ from a compact Hausdorff space $K$). Thus $underline((-))$ restricts to a *fully faithful* embedding of compactly generated spaces into $op("Cond")(op("Set"))$.
  + On $op("LightCond")(op("Set"))$, the counit is a homeomorphism iff $X$ is *sequential* (a subset $U subset.eq X$ is open iff every sequence converging to a point of $U$ is eventually in $U$). Thus $underline((-))$ restricts to a *fully faithful* embedding of sequential spaces---in particular all metric spaces, Banach and Fr#("\u{00E9}")chet spaces, CW complexes, and smooth manifolds---into $op("LightCond")(op("Set"))$.
] <p5-cond-thm-top-adjunction>

#proof-sketch[
  For any $F$ and $X$, a natural transformation $alpha : F -> underline(X)$ is determined by its underlying set map $alpha_* : F(*) -> X$ (since for each $s in S$, naturality along $s : * -> S$ forces $alpha_S (x)(s) = alpha_* (s^*(x))$), and $alpha_S (x) : S -> X$ is continuous for all $S$ and $x in F(S)$ precisely when $alpha_* : F(*)_"top" -> X$ is continuous for the coinduced topology. This yields the adjunction $(-)_"top" tack.l underline((-))$. Since the counit $underline(X)(*)_"top" -> X$ is the identity on underlying sets, it is an epimorphism in $op("Top")$, so the right adjoint $underline((-))$ is faithful everywhere. For a full subcategory of spaces $X$ whose topology coincides with the coinduced topology from the test site (compactly generated spaces for $op("CompHaus")$, sequential spaces for $op("LightProFin")$), the counit is an isomorphism; by general adjunction theory (#part-ref(<co2-def-adjunction>, [Part II Chapter 5])), a right adjoint is fully faithful on the objects where the counit is an isomorphism. That sequential spaces are detected by $op("LightProFin")$ follows because every light profinite space is metrizable (hence sequential) and $NN union {infinity} in op("LightProFin")$ already tests every convergent sequence.
] <p5-cond-proof-top-adjunction>

#example([What the single probe $NN union {infinity}$ sees---and misses])[
  For any topological space $X$, an element of $underline(X)(NN union {infinity}) = C(NN union {infinity}, X)$ is precisely a sequence $(x_n)_(n in NN)$ in $X$ together with a limit point $x_infinity in X$ such that $x_n -> x_infinity$ in $X$.
  - For the Euclidean real line $RR$, $underline(RR)(NN union {infinity})$ contains all convergent real sequences, such as $(1 slash (n + 1)) -> 0$.
  - For the discrete real line $RR_"disc"$, a sequence converges iff it is *eventually constant*, so $underline(RR_"disc")(NN union {infinity})$ contains only eventually constant sequences.
  - By contrast, on the uncountable set $RR$ with the *cocountable* topology (recalled in Part V Chapter 1), convergent sequences are also only the eventually constant ones, even though the open sets differ from $RR_"disc"$. Consequently, $underline(RR_"cocount") tilde.equiv underline(RR_"disc")$ in $op("LightCond")(op("Set"))$: the embedding into $op("LightCond")(op("Set"))$ is faithful on all of $op("Top")$, but *not* full on non-sequential spaces! This illustrates concretely why @p5-cond-thm-top-adjunction requires compact generation (respectively sequentiality) for full faithfulness.
] <p5-cond-ex-convergent-seq>

== Condensed Abelian Groups, Modules, and Resolution of Non-Abelian Pathologies <p5-cond-sec-abelian>

Replacing $op("Set")$ by the category $op("Mod")_R$ of modules over a commutative ring $R$ (in particular $R = ZZ$, giving $op("Ab")$) produces the abelian home that topological algebra was missing.

#definition("Condensed and light condensed R-modules")[
  Let $R$ be a commutative ring. The categories of *condensed $R$-modules* and *light condensed $R$-modules* are
  $
    op("Cond")(op("Mod")_R) #pdf-math-align := op("Sh")(op("CompHaus"), op("Mod")_R), quad #pdf-math-break
    op("LightCond")(op("Mod")_R) #pdf-math-align := op("Sh")(op("LightProFin"), op("Mod")_R),
  $
  with $op("Cond")(op("Ab")) := op("Cond")(op("Mod")_ZZ)$ and $op("LightCond")(op("Ab")) := op("LightCond")(op("Mod")_ZZ)$.
  The forgetful functor $U : op("Cond")(op("Mod")_R) -> op("Cond")(op("Set"))$ (respectively on light objects) admits a left adjoint $R[-] : op("Cond")(op("Set")) -> op("Cond")(op("Mod")_R)$ (sheafification of the pointwise free $R$-module presheaf $S |-> R[X(S)]$), giving the *free--forgetful adjunction* $R[-] tack.l U$.
] <p5-cond-def-modules>

Recall Grothendieck's exactness axioms for an abelian category $cal(A)$: *AB4* states that arbitrary coproducts exist and are exact; *AB5* states that filtered colimits exist and are exact (implying AB4); *$op("AB4")^*$* states that arbitrary products exist and are exact; and a *Grothendieck abelian category* is an AB5 abelian category admitting a generator (which, by Grothendieck's theorem, automatically has enough injectives). In ordinary sheaf categories on manifolds, AB5 holds but $op("AB4")^*$ generally fails. Condensed modules enjoy *all* of them at once.

#theorem("Abelianness, exactness axioms, and closed symmetric monoidal structure")[
  Let $R$ be a commutative ring.
  + $op("Cond")(op("Mod")_R)$ is an abelian category satisfying *AB5*, *AB4*, and *$op("AB4")^*$* (filtered colimits, arbitrary coproducts, and arbitrary products are all exact).
  + $op("LightCond")(op("Mod")_R)$ is a *Grothendieck abelian category* (hence abelian, AB5, with enough injectives and well-defined derived functors $op("Ext")^n$ and $op("Tor")_n$), in which countable products are exact.
  + $op("LightCond")(op("Mod")_R)$ is a *closed symmetric monoidal category*: it carries a symmetric tensor product $M times.o_R N$ (sheafification of $S |-> M(S) times.o_R N(S)$) and an internal Hom $underline(op("Hom"))_R (M, N)$ satisfying the tensor--Hom adjunction
    $
      op("Hom")(M times.o_R N, P) tilde.equiv op("Hom")(M, underline(op("Hom"))_R (N, P)),
    $
    and the free functor $R[-]$ is strong symmetric monoidal: $R[X times Y] tilde.equiv R[X] times.o_R R[Y]$.
] <p5-cond-thm-abelian>

#proof-sketch[
  By @p5-cond-thm-site-equiv, $op("Cond")(op("Mod")_R)$ is equivalent to the category of finite-product-preserving functors $op("Stonean")^op -> op("Mod")_R$. Because kernels, cokernels, filtered colimits, arbitrary coproducts, and arbitrary products in $op("Mod")_R$ all commute with finite products, they are computed *objectwise* on $op("Stonean")$! Consequently, $op("Cond")(op("Mod")_R)$ inherits abelianness, AB5, AB4, and $op("AB4")^*$ directly from $op("Mod")_R$.

  For $op("LightCond")(op("Mod")_R)$, the site $op("LightProFin")$ is essentially small, so the sheaf category of $R$-modules on a small site is automatically a Grothendieck abelian category (with generators $R[underline(S)]$ for $S in op("LightProFin")$) and inherits a closed symmetric monoidal structure via sheafification of the pointwise tensor product on presheaves. Exactness of countable products in $op("LightCond")(op("Mod")_R)$ relies on a subtle lifting property of countable inverse systems of surjections in $op("LightProFin")$ (formalized in `Mathlib.Condensed.Light.Epi`).
] <p5-cond-proof-abelian>

Understanding kernels and cokernels in condensed modules hinges on how epimorphisms behave.

#proposition("Characterization of epimorphisms in condensed modules")[
  + A morphism $f : M -> N$ in $op("Cond")(op("Mod")_R)$ is an epimorphism iff $f(S) : M(S) -> N(S)$ is surjective for every Stonean space $S in op("Stonean")$.
  + A morphism $f : M -> N$ in $op("LightCond")(op("Mod")_R)$ is an epimorphism iff it is *locally surjective* on $op("LightProFin")$: for every $S in op("LightProFin")$ and every $y in N(S)$, there exists a continuous surjection $pi : T -> S$ in $op("LightProFin")$ and an element $x in M(T)$ such that $f(T)(x) = pi^*(y)$.
] <p5-cond-prop-epi>

This criterion resolves the two non-abelian pathologies that motivated the entire theory.

#proposition("Resolution of the discrete-real and Banach-operator pathologies")[
  + *Discrete versus Euclidean reals:* The continuous group bijection $iota : RR_"disc" -> RR$ induces a monomorphism $underline(iota) : underline(RR_"disc") -> underline(RR)$ in $op("LightCond")(op("Ab"))$ (and in $op("Cond")(op("Ab"))$) that is *not* an epimorphism. Its cokernel $Q = op("coker")(underline(iota))$ satisfies $Q(*) = 0$ on underlying points, yet $Q != 0$ as a condensed abelian group: in fact $Q(NN union {infinity}) != 0$.
  + *The dense-range Banach operator:* The bounded operator $T : ell^1 -> ell^1$, $(T x)_n = x_n slash n$ of
    @co4-xf-prop-ban induces a monomorphism $underline(T)$ in $op("LightCond")(op("Ab"))$ that is not an
    epimorphism. Its condensed cokernel on $*$ is the nonzero algebraic quotient $ell^1 slash T(ell^1)$, containing
    the class of $(1 slash n^2)$. On the convergent-sequence probe it also detects a null sequence in the image
    whose preimages do not converge.
] <p5-cond-prop-pathologies>

#proof[
  For (1), $underline(iota)(S) : C(S, RR_"disc") -> C(S, RR)$ is injective for every $S$ because the underlying map $RR_"disc" -> RR$ is injective, so $underline(iota)$ is a monomorphism. Suppose for contradiction that $underline(iota)$ were an epimorphism in $op("LightCond")(op("Ab"))$. Take $S = NN union {infinity}$ and the convergent sequence $y in C(NN union {infinity}, RR)$ given by $y(n) = 1 slash (n + 1)$ and $y(infinity) = 0$. By @p5-cond-prop-epi, there would exist a continuous surjection $pi : T -> NN union {infinity}$ in $op("LightProFin")$ and a continuous map $x : T -> RR_"disc"$ such that $x = y compose pi$. Because $T$ is compact and $RR_"disc"$ is discrete, $x(T) = y(pi(T)) = y(NN union {infinity})$ would have to be a *finite* subset of $RR$---contradicting that ${0} union {1 slash (n + 1) : n in NN}$ is infinite! Thus $underline(iota)$ is not an epimorphism, and in the abelian category $op("LightCond")(op("Ab"))$ its cokernel $Q = op("coker")(underline(iota))$ is nonzero (and $y$ defines a nonzero class in $Q(NN union {infinity})$). On the other hand, on $S = *$ every singleton cover splits and $iota(*) : RR -> RR$ is surjective, so $Q(*) = 0$.

  For (2), $underline(T)$ is injective on each test space since $T$ is injective. Evaluating at $*$ computes
  the cokernel without sheafification changing it, since every surjection to $*$ splits. The element
  $y = (1 slash n^2)_(n >= 1)$ has preimage $(1 slash n)_(n >= 1)$ outside $ell^1$, so the cokernel is nonzero.
  For the null sequence $z^((m)) = m^(-1) e_m = T(e_m)$, a lift on any compact cover of $NN union {infinity}$
  would have compact image containing the $e_m$. That is impossible, since distinct $e_m$ are at distance $2$
  in $ell^1$. Thus the null sequence, although pointwise in the range, defines a nonzero cokernel section.
] <p5-cond-proof-pathologies>

#remark("Why the nonzero cokernel with Q(*) = 0 is a feature, not a bug")[
  In $op("TopAb")$, the map $RR_"disc" -> RR$ is surjective, so its cokernel is the zero group.
  In $op("LightCond")(op("Ab"))$, the quotient $Q = underline(RR) slash underline(RR_"disc")$ has $Q(*) = 0$
  yet remembers that the two topologies differ: $Q(NN union {infinity}) != 0$. Similarly,
  $op("Spec")(k[epsilon] slash (epsilon^2))$ has a single underlying point yet remembers first-order tangent
  information through its functor of points (#part-ref(<ag-c7-def-scheme>, [Part X Chapter 7])).
] <p5-cond-rem-ghost-cokernel>

Ordinary sets and algebraic $R$-modules sit inside condensed sets and condensed modules as the *discrete* objects, characterized concretely by locally constant maps.

#theorem("Characterization of discrete condensed objects")[
  For a set $M$ (respectively an $R$-module $M$), the assignment $S |-> op("LC")(S, M)$ of locally constant maps defines a condensed set (respectively condensed $R$-module) $M_"disc"$, agreeing with $underline(M_"disc")$ for the discrete topology on $M$.
  + The functor $M |-> M_"disc"$ is *fully faithful* from $op("Set")$ to $op("Cond")(op("Set"))$ and $op("LightCond")(op("Set"))$, and from $op("Mod")_R$ to $op("Cond")(op("Mod")_R)$ and $op("LightCond")(op("Mod")_R)$.
  + A condensed set or module $X$ is discrete (in the essential image of $M |-> M_"disc"$) iff for every cofiltered
    inverse limit $S = limits(lim)_(arrow.l.long_i) S_i$ of finite sets in its test site, the canonical map
    $limits(lim)_(arrow.r.long_i) X(S_i) -> X(S)$ is an isomorphism. In the light case use countable systems,
    so that $S$ is light profinite.
] <p5-cond-thm-discrete>

#proof-sketch[
  A continuous map from a compact Hausdorff space $S$ to a discrete space $M$ is locally constant, hence takes only finitely many values and factors through a finite discrete quotient $S -> S_i$ whenever $S = limits(lim)_(arrow.l.long_i) S_i$ is profinite. Thus $op("LC")(S, M) tilde.equiv limits(lim)_(arrow.r.long_i) op("Hom")(S_i, M)$ sends profinite limits to filtered colimits, and $op("LC")(*, M) = M$ recovers $M$ naturally (yielding full faithfulness). Conversely, if a sheaf $X$ takes every profinite limit $S = limits(lim)_(arrow.l.long_i) S_i$ to the filtered colimit of $X(S_i)$, then because $X$ preserves finite products ($X(S_i) tilde.equiv X(*)^(S_i)$ for finite $S_i$), we obtain $X(S) tilde.equiv limits(lim)_(arrow.r.long_i) op("Hom")(S_i, X(*)) tilde.equiv op("LC")(S, X(*))$, identifying $X$ with $X(*)_"disc"$.
] <p5-cond-proof-discrete>

== Non-Archimedean Solid Modules vs. Archimedean Liquid Spaces <p5-cond-sec-solid-liquid>

Embedding topological modules into $op("Cond")(op("Ab"))$ solves exactness, but a second analytic question immediately arises: *completeness*. For instance, in $op("Cond")(op("Ab"))$, the naive condensed tensor product $underline(ZZ_p) times.o_ZZ underline(ZZ_p)$ is *not* isomorphic to $underline(ZZ_p)$---just as the ordinary algebraic tensor product $ZZ_p times.o_ZZ ZZ_p$ is an uncountable $QQ$-vector-space-like monster that forgets $p$-adic convergence. To capture topological completeness categorically, Clausen and Scholze isolate the subcategory of *solid* modules in the non-Archimedean world, and *liquid* modules in the Archimedean world.

#definition("Solidification of free profinite modules")[
  Let $R$ be a commutative ring. For a finite discrete set $F in op("FinSet")$, let $R[F] in op("Cond")(op("Mod")_R)$ be its discrete free $R$-module. For an arbitrary profinite space $S = limits(lim)_(arrow.l.long_i) S_i$, the *solid free $R$-module on $S$* is the inverse limit
  $
    R[S]^square.filled := limits(lim)_(arrow.l.long_i) R[S_i] in op("Cond")(op("Mod")_R),
  $
  which is the pointwise right Kan extension of $F |-> R[F]$ along the inclusion $op("FinSet") arrow.r.hook op("ProFin")$. The universal property of the limit yields a canonical *solidification map* $R[S] -> R[S]^square.filled$. A condensed $R$-module $M$ is *solid* if for every profinite space $S$, precomposition with $R[S] -> R[S]^square.filled$ induces an isomorphism
  $
    op("Hom")_(op("Cond")(op("Mod")_R)) (R[S]^square.filled, M) tilde.equiv op("Hom")_(op("Cond")(op("Mod")_R)) (R[S], M) tilde.equiv M(S).
  $
] <p5-cond-def-solid>

Evaluate @p5-cond-def-solid on the universal convergent sequence $S = NN union {infinity} = limits(lim)_(arrow.l.long_n) {0, 1, dots, n}$. Splitting off the basepoint $infinity$ gives a canonical identification
$
  ZZ[NN union {infinity}]^square.filled slash ZZ[infinity] tilde.equiv product_(n in NN) ZZ,
$
On $*$, the unsolidified quotient $ZZ[NN union {infinity}] slash ZZ[infinity]$ consists of finite sums of
$[n] - [infinity]$. In particular, if $M$ is solid, every section on $NN union {infinity}$ vanishing at
$infinity$ extends uniquely to a condensed homomorphism $product_(n in NN) ZZ -> M$. Applied to an integer
sequence, the extension gives a sum, with the finite partial sums converging in the sense of the
convergent-sequence probe: the sequences of truncated coefficients converge in the product topology.

#example([The $p$-adic integers as the prototypical solid module])[
  Recall from #part-ref(<ant6-def-padic>, [Part X's chapter on valuations and local fields]) that the ring of $p$-adic integers is the inverse limit $ZZ_p = limits(lim)_(arrow.l.long_n) ZZ slash p^n ZZ$, where a series $sum_(k=0)^infinity a_k x_k$ converges whenever $x_k -> 0$ in the $p$-adic metric---because every integer $a_k in ZZ$ satisfies $|a_k|_p <= 1$!
  + As a topological space, $ZZ_p$ lies in $op("LightProFin")$.
  + As a condensed abelian group, $underline(ZZ_p) tilde.equiv limits(lim)_(arrow.l.long_n) (ZZ slash p^n ZZ)_"disc"$ is a limit of discrete (hence solid) modules, so $underline(ZZ_p)$ is *solid*---and the same holds for $underline(QQ_p)$, every complete $p$-adic Banach space, and every discrete abelian group.
  + Inside the abelian category of solid abelian groups, the *solid tensor product* $M times.o^square.filled N := (M times.o_ZZ N)^square.filled$ automatically performs the $p$-adic completion: $underline(ZZ_p) times.o^square.filled underline(ZZ_p) tilde.equiv underline(ZZ_p)$, and for any $p$-adic Banach spaces it recovers the completed projective tensor product without hand-crafting seminorms.
] <p5-cond-ex-zp-solid>

#remark("Why real Banach spaces need liquid rather than solid structure")[
  The condensed real line is not solid. A continuous homomorphism $product_(n in NN) ZZ -> RR$ need not be zero:
  coordinate projections followed by $ZZ arrow.r.hook RR$ give examples. But every such homomorphism depends on
  finitely many coordinates. By continuity, the subgroup of tuples vanishing on a suitable finite set of
  coordinates has bounded image, and the only bounded subgroup of $RR$ is zero. Both spaces are metrizable,
  so full faithfulness identifies these continuous maps with the condensed homomorphisms. The real null sequence
  $x_n = 1 slash (n + 1)$ therefore cannot extend to a map sending each coordinate generator $e_n$ to $x_n$.

  To incorporate real and complex Banach spaces, Fr#("\u{00E9}")chet spaces, and complex analytic geometry, Clausen
  and Scholze use $cal(M)_(< p) (S)$, spaces of real measures with summability bounds at exponents strictly
  below $p$, for $0 < p <= 1$. The bounds are imposed on the coefficients over the finite quotients of $S$.
  Proving the main homological theorem for $p$-liquid real vector spaces (the *Liquid Tensor Experiment*,
  challenged by Scholze in 2020 and formally verified in Lean in 2022) requires quantitative $p$-norm estimates
  and combinatorial convex geometry.
] <p5-cond-rem-liquid>

#reference-note[
  The solid and liquid theories are developed in P. Scholze, *Lectures on Condensed Mathematics* (2019), Lectures V--IX, and D. Clausen and P. Scholze, *Lectures on Analytic Geometry* (2019--2020). The Lean 4 companion module `TopologyAndHomology.CondensedMathematics` formalizes @p5-cond-def-condensed, @p5-cond-thm-site-equiv, @p5-cond-def-light, @p5-cond-thm-top-adjunction, @p5-cond-def-modules, @p5-cond-thm-abelian, @p5-cond-prop-epi, @p5-cond-prop-pathologies, @p5-cond-thm-discrete, and @p5-cond-def-solid directly against `Mathlib.Condensed`.
]

== Exercises <p5-cond-sec-exercises>

#exercise("Why compact Hausdorffness matters for surjective descent")[
  In the proof of @p5-cond-prop-top-sheaf, identify the exact step that uses compactness of $T$ and Hausdorffness of $S$. Exhibit a continuous surjection $pi : T -> S$ between non-compact topological spaces and a space $X$ for which $C(S, X) -> C(T, X) arrows.rr C(T times_S T, X)$ fails to be an equalizer.
] <p5-cond-exer-quotient>

#exercise("Sequential continuity from naturality on light profinite spaces")[
  Let $X$ and $Y$ be topological spaces, and let $alpha : underline(X) -> underline(Y)$ be a morphism in $op("LightCond")(op("Set"))$. Using the single test space $S = NN union {infinity}$ together with the point inclusions $n, infinity : * -> NN union {infinity}$, prove directly that the underlying map $alpha_* : X -> Y$ preserves all convergent sequences (i.e. $x_n -> x$ in $X$ implies $alpha_*(x_n) -> alpha_*(x)$ in $Y$). Deduce that when $X$ is sequential, $alpha_*$ is continuous.
] <p5-cond-exer-sequential>

#exercise([Profinite structure of $ZZ_p$])[
  Verify directly from the inverse-limit topology on $ZZ_p = limits(lim)_(arrow.l.long_n) ZZ slash p^n ZZ subset.eq product_(n >= 1) ZZ slash p^n ZZ$ that $ZZ_p$ is compact (by Tychonoff's theorem), Hausdorff, totally disconnected, and metrizable---hence an object of $op("LightProFin")$.
] <p5-cond-exer-zp>

#exercise("Pointwise exactness on Stonean vs. general profinite spaces")[
  Let $0 -> M' -> M -> M'' -> 0$ be a short exact sequence in $op("Cond")(op("Ab"))$.
  + Show that for every $S in op("CompHaus")$, the sequence $0 -> M'(S) -> M(S) -> M''(S)$ is exact in $op("Ab")$.
  + Explain using @p5-cond-prop-epi why $M(S) -> M''(S)$ is surjective whenever $S in op("Stonean")$.
  + Evaluate the short exact sequence $0 -> underline(ZZ) -> underline(RR) -> underline(RR slash ZZ) -> 0$ at $S = S^1 in op("CompHaus")$ and explain why $underline(RR)(S^1) -> underline(RR slash ZZ)(S^1)$ fails to be surjective (the identity map $S^1 -> RR slash ZZ$ has nonzero winding number and does not lift continuously to $RR$).
] <p5-cond-exer-stonean-exact>

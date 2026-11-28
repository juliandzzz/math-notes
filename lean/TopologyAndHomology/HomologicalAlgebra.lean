module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib
public meta import WebMeta
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness


/-
Copyright: Part IV notes.
-/


@[expose]
public section

/-!
# Homological algebra and exactness

Checked companions for Part IV, Unit 3. Exactness is stated for mathlib's `ShortComplex`: a pair
of composable morphisms `X₁ --f--> X₂ --g--> X₃` together with a proof that `g ∘ f = 0`. Such a
complex is `Exact` when it is exact at `X₂`, i.e. when `ker g = im f`. Everything here is
categorical/algebraic; there is no topology. The first region records the subobject and
elementwise criteria for exactness, plus a concrete short exact sequence in `ModuleCat ℤ`; the
second records what additivity buys for functors.
-/

namespace TopologyAndHomology.HomologicalAlgebra

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u v

/-! ## Exactness in an abelian category -/

-- BEGIN: co4-exact
section exact
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- A short complex is exact iff `image f = kernel g` as subobjects of the middle object
(mathlib `ShortComplex.exact_iff_image_eq_kernel`). -/
theorem exact_iff_image_eq_kernel (S : ShortComplex C) :
    S.Exact ↔ imageSubobject S.f = kernelSubobject S.g :=
  ShortComplex.exact_iff_image_eq_kernel S

/-- In a category of modules exactness is detected on elements: the range of `f` is the kernel
of `g`. -/
theorem moduleCat_exact_iff_range_eq_ker (S : ShortComplex (ModuleCat ℤ)) :
    S.Exact ↔ LinearMap.range S.f.hom = LinearMap.ker S.g.hom :=
  ShortComplex.moduleCat_exact_iff_range_eq_ker S

/-- **A short exact sequence of `ℤ`-modules.** For a surjective linear map `f : M →ₗ[R] N`, the
short complex `0 → ker f → M → N` is short exact: it is exact at the middle, the map
`ker f → M` is monic and the map `M → N` is epic (mathlib
`LinearMap.shortExact_shortComplexKer`). Here `f = snd`, so `0 → ℤ → ℤ × ℤ → ℤ → 0` is short
exact. -/
theorem shortExact_snd : (LinearMap.snd ℤ ℤ ℤ).shortComplexKer.ShortExact :=
  LinearMap.shortExact_shortComplexKer LinearMap.snd_surjective
end exact
-- END: co4-exact

/-! ## Additive functors and exactness -/

-- BEGIN: co4-additive
section additive
variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u} [Category.{v} D] [Preadditive D]

/-- An additive functor preserves addition of morphisms: `F (f + g) = F f + F g`; this is the
defining property of mathlib's class `Functor.Additive`. -/
theorem additive_map_add (F : C ⥤ D) [F.Additive] {X Y : C} (f g : X ⟶ Y) :
    F.map (f + g) = F.map f + F.map g :=
  Functor.map_add F

/-- An additive functor preserves finite sums of morphisms, in particular `0`. -/
theorem additive_map_sum (F : C ⥤ D) [F.Additive] {X Y : C} {α : Type*} (s : Finset α)
    (f : α → (X ⟶ Y)) : F.map (∑ a ∈ s, f a) = ∑ a ∈ s, F.map (f a) :=
  Functor.map_sum F f s

/-- **Exact functors preserve exactness.** A functor preserving zero morphisms and the homology
of `S` sends an exact short complex to an exact short complex (mathlib
`ShortComplex.Exact.map`). -/
theorem exact_map_of_preservesHomology (F : C ⥤ D) [F.Additive] {S : ShortComplex C}
    (hS : S.Exact) [F.PreservesLeftHomologyOf S] [F.PreservesRightHomologyOf S] :
    (S.map F).Exact :=
  hS.map F
end additive
-- END: co4-additive

end TopologyAndHomology.HomologicalAlgebra



@[expose] public section

namespace TopologyAndHomology.HomologicalAlgebra

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w

/-! # Homological algebra and exactness -/

/-- Exactness at the middle object of two composable morphisms. -/
@[book_ref "co4-u3-def-exact"]
def ExactAt {C : Type u} [Category.{v} C] [Abelian C] (S : ShortComplex C) : Prop :=
  S.Exact

/-- A preadditive category with a zero object and binary biproducts is additive. -/
@[book_ref "co4-u3-def-additive"]
def IsAdditiveCategory (C : Type u) [Category.{v} C] [Preadditive C] : Prop :=
  HasZeroObject C ∧ HasBinaryBiproducts C

/-- Mathlib's abelian-category structure expresses the textbook axioms: additivity, kernels,
cokernels, and normal monomorphisms and epimorphisms. -/
@[book_ref "co4-u3-def-abelian"]
abbrev IsAbelianCategory (C : Type u) [Category.{v} C] := Abelian C

/-- In an abelian category the canonical coimage-to-image comparison is an isomorphism. -/
@[book_ref "co4-u3-thm-coimage-image"]
noncomputable def coimageImageIso {C : Type u} [Category.{v} C] [Abelian C]
    {X Y : C} (f : X ⟶ Y) : Abelian.coimage f ≅ Abelian.image f :=
  Abelian.coimageIsoImage f

/-- A short exact sequence splits precisely when either endpoint map has the appropriate
one-sided inverse. `ShortComplex.Splitting` packages the section, retraction, and biproduct
decomposition identity. -/
@[book_ref "co4-u3-prop-splitting"]
theorem shortExactSplittingCriterion {C : Type u} [Category.{v} C] [Abelian C]
    (S : ShortComplex C) (hS : S.ShortExact) :
    ((∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃) ↔ Nonempty S.Splitting) ∧
    ((∃ r : S.X₂ ⟶ S.X₁, S.f ≫ r = 𝟙 S.X₁) ↔ Nonempty S.Splitting) := by
  constructor
  · constructor
    · rintro ⟨s, hs⟩
      exact ⟨ShortComplex.Splitting.ofExactOfSection S hS.exact s hs hS.mono_f⟩
    · rintro ⟨s⟩
      exact ⟨s.s, s.s_g⟩
  · constructor
    · rintro ⟨r, hr⟩
      exact ⟨ShortComplex.Splitting.ofExactOfRetraction S hS.exact r hr hS.epi_g⟩
    · rintro ⟨s⟩
      exact ⟨s.r, s.f_r⟩

/-- The snake lemma: the induced six-term sequence is exact, with the usual monomorphism and
epimorphism conclusions at its ends. A `SnakeInput` is precisely a commutative diagram with
exact rows in an abelian category, together with the required kernels and cokernels. -/
@[book_ref "co4-u3-thm-snake"]
theorem snakeLemma {C : Type u} [Category.{v} C] [Abelian C]
    (S : ShortComplex.SnakeInput C) :
    S.composableArrows.Exact ∧ (∀ [Mono S.L₁.f], Mono S.L₀.f) ∧
      (∀ [Epi S.L₂.g], Epi S.L₃.g) := by
  refine ⟨S.snake_lemma, ?_, ?_⟩
  · intro h
    exact @ShortComplex.SnakeInput.mono_L₀_f C _ _ S h
  · intro h
    exact @ShortComplex.SnakeInput.epi_L₃_g C _ _ S h

/-- Foundational exactness facts: monomorphisms and epimorphisms are characterized by zero
kernels and cokernels; the endpoint short complexes detect these properties; and a short exact
sequence identifies its first map as a kernel and its second as a cokernel. -/
@[book_ref "co4-u3-exer-foundations"]
theorem exactnessFoundations {C : Type u} [Category.{v} C] [Abelian C]
    {X Y : C} (f : X ⟶ Y) :
    (Mono f ↔ IsZero (kernel f)) ∧
    (Epi f ↔ IsZero (cokernel f)) ∧
    ((ShortComplex.mk (0 : X ⟶ X) f).Exact ↔ Mono f) ∧
    ((ShortComplex.mk f (0 : Y ⟶ Y)).Exact ↔ Epi f) ∧
    ((Mono f ∧ Epi f) → IsIso f) ∧
    (∀ S : ShortComplex C, S.ShortExact →
      Nonempty (IsLimit (KernelFork.ofι S.f S.zero)) ∧
        Nonempty (IsColimit (CokernelCofork.ofπ S.g S.zero))) := by
  refine ⟨Preadditive.mono_iff_isZero_kernel f,
    Preadditive.epi_iff_isZero_cokernel f, ?_, ?_, ?_, ?_⟩
  · simpa using ShortComplex.exact_iff_mono
      (ShortComplex.mk (0 : X ⟶ X) f) (by simp)
  · simpa using ShortComplex.exact_iff_epi
      (ShortComplex.mk f (0 : Y ⟶ Y)) (by simp)
  · intro h
    exact (isIso_iff_mono_and_epi f).2 h
  · intro S hS
    exact ⟨⟨hS.fIsKernel⟩, ⟨hS.gIsCokernel⟩⟩

/-- Chain complexes indexed by the integers, with differential of degree `-1`. -/
@[book_ref "co4-u3-def-chain-complex"]
abbrev ChainComplex (C : Type u) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] :=
  _root_.ChainComplex C ℤ

/-- A chain map is a morphism in the category of chain complexes. -/
@[book_ref "co4-u3-def-chain-complex"]
abbrev ChainMap {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C]
    {K L : ChainComplex C} := K ⟶ L

/-- The cycle object in degree `n`, namely the kernel of the differential. -/
@[book_ref "co4-u3-def-homology"]
noncomputable abbrev Cycles {C : Type u} [Category.{v} C] [Abelian C]
    (K : ChainComplex C) (n : ℤ) := kernel (K.d n (n - 1))

/-- The boundary subobject in degree `n`, namely the image of the next differential. -/
@[book_ref "co4-u3-def-homology"]
noncomputable abbrev Boundaries {C : Type u} [Category.{v} C] [Abelian C]
    (K : ChainComplex C) (n : ℤ) := Abelian.image (K.d (n + 1) n)

/-- The degree-`n` homology object of a chain complex. -/
@[book_ref "co4-u3-def-homology"]
noncomputable abbrev HomologyObject {C : Type u} [Category.{v} C] [Abelian C]
    (K : ChainComplex C) (n : ℤ) [K.HasHomology n] := K.homology n

/-- Homology in a fixed degree is a functor on chain complexes; the functor laws are those of
mathlib's `HomologicalComplex.homologyFunctor`. -/
@[book_ref "co4-u3-lem-homology-functor"]
noncomputable abbrev homologyFunctor (C : Type u) [Category.{v} C] [Abelian C] (n : ℤ) :
    ChainComplex C ⥤ C := HomologicalComplex.homologyFunctor C (ComplexShape.down ℤ) n

/-- The indexed exact short complexes witnessing the long exact homology sequence of a short
exact sequence of chain complexes. The three adjacent exactness statements overlap, so together
they express exactness at every term of the doubly infinite sequence. -/
structure LongExactHomologySequence {C : Type u} [Category.{v} C] [Abelian C]
    (S : ShortComplex (ChainComplex C)) (hS : S.ShortExact) where
  exactAtFirstHomology : ∀ n : ℤ, (S.map (homologyFunctor C n)).Exact
  exactAtThirdTerm : ∀ n : ℤ,
    (ShortComplex.mk (HomologicalComplex.homologyMap S.g n)
      (hS.δ n (n - 1) (by change n - 1 + 1 = n; omega))
      (hS.comp_δ n (n - 1) (by change n - 1 + 1 = n; omega))).Exact
  exactAtConnectingTerm : ∀ n : ℤ,
    (ShortComplex.mk (hS.δ n (n - 1) (by change n - 1 + 1 = n; omega))
      (HomologicalComplex.homologyMap S.f (n - 1))
      (hS.δ_comp n (n - 1) (by change n - 1 + 1 = n; omega))).Exact

/-- Every short exact sequence of chain complexes in an abelian category induces a long exact
sequence in homology. -/
@[book_ref "co4-u3-prop-long-exact"]
theorem longExactHomologySequence {C : Type u} [Category.{v} C] [Abelian C]
    (S : ShortComplex (ChainComplex C)) (hS : S.ShortExact) :
    LongExactHomologySequence S hS := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    exact hS.homology_exact₂ n
  · intro n
    exact hS.homology_exact₃ n (n - 1) (by change n - 1 + 1 = n; omega)
  · intro n
    exact hS.homology_exact₁ n (n - 1) (by change n - 1 + 1 = n; omega)

/-- Chain homotopies and homotopy equivalences for integer-indexed chain complexes. -/
@[book_ref "co4-u3-def-homotopy"]
abbrev ChainHomotopy {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C]
    {K L : ChainComplex C} (f g : K ⟶ L) := _root_.Homotopy f g

@[book_ref "co4-u3-def-homotopy"]
abbrev ChainHomotopyEquiv {C : Type u} [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C]
    (K L : ChainComplex C) := _root_.HomotopyEquiv K L

/-- Homotopic chain maps induce equal maps on homology in every degree. -/
@[book_ref "co4-u3-thm-homotopy-invariance"]
theorem homotopicMapsHaveEqualHomology {C : Type u} [Category.{v} C] [Abelian C]
    {K L : ChainComplex C} (f g : K ⟶ L) (h : _root_.Homotopy f g)
    (n : ℤ) [K.HasHomology n] [L.HasHomology n] :
    HomologicalComplex.homologyMap f n = HomologicalComplex.homologyMap g n :=
  h.homologyMap_eq n

/-- The left-exact condition for an additive functor between abelian categories: it preserves
the first two terms of every short exact sequence. -/
@[book_ref "co4-u3-def-exact-functor"]
def IsLeftExactFunctor {C D : Type u} [Category.{v} C] [Category.{v} D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] : Prop :=
  ∀ S : ShortComplex C, S.ShortExact → (S.map F).Exact ∧ Mono (F.map S.f)

/-- The right-exact condition for an additive functor between abelian categories: it preserves
the last two terms of every short exact sequence. -/
@[book_ref "co4-u3-def-exact-functor"]
def IsRightExactFunctor {C D : Type u} [Category.{v} C] [Category.{v} D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] : Prop :=
  ∀ S : ShortComplex C, S.ShortExact → (S.map F).Exact ∧ Epi (F.map S.g)

/-- An exact additive functor is both left exact and right exact. -/
@[book_ref "co4-u3-def-exact-functor"]
def IsExactFunctor {C D : Type u} [Category.{v} C] [Category.{v} D]
    [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive] : Prop :=
  IsLeftExactFunctor F ∧ IsRightExactFunctor F

/-- Both halves of the five lemma for a commutative ladder with exact rows, and its usual
isomorphism corollary. The left and right four-term subdiagrams are the four-lemma inputs. -/
@[book_ref "co4-u3-thm-five"]
theorem fiveLemma {C : Type u} [Category.{v} C] [Abelian C]
    {R₁ R₂ : ComposableArrows C 4} (hR₁ : R₁.Exact) (hR₂ : R₂.Exact) (φ : R₁ ⟶ R₂) :
    ((Epi (ComposableArrows.app' φ 0) ∧ Mono (ComposableArrows.app' φ 1) ∧
      Mono (ComposableArrows.app' φ 3)) → Mono (ComposableArrows.app' φ 2)) ∧
    ((Mono (ComposableArrows.app' φ 4) ∧ Epi (ComposableArrows.app' φ 1) ∧
      Epi (ComposableArrows.app' φ 3)) → Epi (ComposableArrows.app' φ 2)) ∧
    ((IsIso (ComposableArrows.app' φ 0) ∧ IsIso (ComposableArrows.app' φ 1) ∧
      IsIso (ComposableArrows.app' φ 3) ∧ IsIso (ComposableArrows.app' φ 4)) →
      IsIso (ComposableArrows.app' φ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨h₀, h₁, h₃⟩
    exact CategoryTheory.Abelian.mono_of_epi_of_mono_of_mono
      (ComposableArrows.δlastFunctor.map φ) (R₁.exact_iff_δlast.1 hR₁).1
      (R₂.exact_iff_δlast.1 hR₂).1 h₀ h₁ h₃
  · rintro ⟨h₄, h₁, h₃⟩
    exact CategoryTheory.Abelian.epi_of_epi_of_epi_of_mono
      (ComposableArrows.δ₀Functor.map φ) (R₁.exact_iff_δ₀.1 hR₁).2
      (R₂.exact_iff_δ₀.1 hR₂).2 h₁ h₃ h₄
  · rintro ⟨h₀, h₁, h₃, h₄⟩
    have h₀props := (isIso_iff_mono_and_epi (ComposableArrows.app' φ 0)).1 h₀
    have h₄props := (isIso_iff_mono_and_epi (ComposableArrows.app' φ 4)).1 h₄
    exact CategoryTheory.Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
      hR₁ hR₂ φ h₀props.2 h₁ h₃ h₄props.1

/-- The dual five-lemma half: the rightmost vertical map is monic and the second and fourth are
epic, so the middle map is epic. This is the right four-term subdiagram of a five-term ladder. -/
@[book_ref "co4-u3-exer-five-dual"]
theorem fiveLemmaEpiHalf {C : Type u} [Category.{v} C] [Abelian C]
    {R₁ R₂ : ComposableArrows C 3} (hR₁ : R₁.Exact) (hR₂ : R₂.Exact) (φ : R₁ ⟶ R₂)
    (h₀ : Epi (ComposableArrows.app' φ 0)) (h₂ : Epi (ComposableArrows.app' φ 2))
    (h₃ : Mono (ComposableArrows.app' φ 3)) : Epi (ComposableArrows.app' φ 1) :=
  CategoryTheory.Abelian.epi_of_epi_of_epi_of_mono φ hR₁ hR₂ h₀ h₂ h₃

/-- Tensoring a short exact sequence of modules with a fixed module preserves exactness at the
middle term and preserves surjectivity at the right endpoint. -/
@[book_ref "co4-u3-prop-tensor-right-exact"]
theorem tensorProductRightExact {R : Type u} [CommRing R]
    {M' M M'' N : Type v} [AddCommGroup M'] [Module R M'] [AddCommGroup M] [Module R M]
    [AddCommGroup M''] [Module R M''] [AddCommGroup N] [Module R N]
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'') (hfg : Function.Exact f g)
    (_hf : Function.Injective f) (hg : Function.Surjective g) :
    Function.Exact (LinearMap.rTensor N f) (LinearMap.rTensor N g) ∧
      Function.Surjective (LinearMap.rTensor N g) := by
  exact ⟨_root_.rTensor_exact N hfg hg, LinearMap.rTensor_surjective N hg⟩

/-- Categorical projective and injective objects, characterized by their lifting and extension
properties against epis and monos. -/
@[book_ref "co4-u3-def-projective"]
abbrev IsProjective {C : Type u} [Category.{v} C] [Abelian C] (P : C) :=
  CategoryTheory.Projective P

@[book_ref "co4-u3-def-projective"]
abbrev IsInjective {C : Type u} [Category.{v} C] [Abelian C] (I : C) :=
  CategoryTheory.Injective I

/-- Over a ring, a module is projective exactly when it is a direct summand of a free module,
expressed by a split linear inclusion into a free module. -/
@[book_ref "co4-u3-prop-projective-free"]
abbrev moduleProjectiveIffSplitFree {R : Type u} [Ring R] {P : Type v}
    [AddCommGroup P] [Module R P] := Module.Projective.iff_split (R := R) (P := P)

/-- Existence of enough projectives and enough injectives in an abelian category. -/
@[book_ref "co4-u3-def-resolution"]
abbrev HasEnoughProjectives (C : Type u) [Category.{v} C] [Abelian C] :=
  CategoryTheory.EnoughProjectives C

@[book_ref "co4-u3-def-resolution"]
abbrev HasEnoughInjectives (C : Type u) [Category.{v} C] [Abelian C] :=
  CategoryTheory.EnoughInjectives C

/-- A projective resolution is a nonnegative chain complex of projective objects with a
quasi-isomorphism to the object placed in degree zero. -/
@[book_ref "co4-u3-def-resolution"]
abbrev ProjectiveResolution {C : Type u} [Category.{v} C] [Abelian C] (X : C) :=
  CategoryTheory.ProjectiveResolution X

/-- Baer's criterion for modules, together with the existence of enough injectives in the
category of modules over any ring. -/
@[book_ref "co4-u3-thm-baer-enough-injectives"]
theorem baerCriterionAndEnoughInjectives {R : Type u} [Ring R] [Small.{v} R]
    (E : ModuleCat.{v} R) :
    (Module.Baer R E ↔ Module.Injective R E) ∧ CategoryTheory.EnoughInjectives (ModuleCat.{v} R) := by
  constructor
  · exact Module.Baer.iff_injective
  · infer_instance

end TopologyAndHomology.HomologicalAlgebra

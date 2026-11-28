module

public import Mathlib
public import Mathlib.Condensed.Light.Limits
public import Mathlib.Condensed.Light.Small
public meta import WebMeta

@[expose] public section
namespace TopologyAndHomology.CondensedMathematics

open CategoryTheory regularTopology
open CategoryTheory.Limits

universe u v w
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 500000

/-- Compact Hausdorff test spaces and the full inclusions of Stonean and profinite sites. -/
@[book_ref "p5-cond-def-profinite"]
abbrev compactHausdorffSpaces := CompHaus
@[book_ref "p5-cond-def-profinite"]
abbrev profiniteSpaces := Profinite
@[book_ref "p5-cond-def-profinite"]
abbrev stoneanSpaces := Stonean
@[book_ref "p5-cond-def-profinite"]
abbrev compHausInclusion := compHausToTop
@[book_ref "p5-cond-def-profinite"]
abbrev profiniteInclusion := profiniteToCompHaus
@[book_ref "p5-cond-def-profinite"]
abbrev stoneanInclusion := Stonean.toProfinite

/-- Condensed objects are coherent sheaves on compact Hausdorff spaces. -/
@[book_ref "p5-cond-def-condensed"]
abbrev condensedCategory := _root_.Condensed
@[book_ref "p5-cond-def-condensed"]
abbrev condensedSetCategory := _root_.CondensedSet
@[book_ref "p5-cond-def-condensed"]
theorem condensed_equalizer_condition {C : Type v} [Category.{w} C] (X : Condensed.{u} C) :
    EqualizerCondition X.obj :=
  Condensed.equalizerCondition X
@[book_ref "p5-cond-def-condensed"]
theorem condensed_equalizer_condition_profinite {C : Type v} [Category.{w} C]
    (X : Sheaf (coherentTopology Profinite.{u}) C) : EqualizerCondition X.obj :=
  Condensed.equalizerCondition_profinite X

/-- The site equivalences induced by the Stonean ⊆ Profinite ⊆ CompHaus inclusions. -/
@[book_ref "p5-cond-thm-site-equiv"]
noncomputable abbrev stoneanToCompHausSheafEquivalence := Condensed.StoneanCompHaus.equivalence
@[book_ref "p5-cond-thm-site-equiv"]
noncomputable abbrev stoneanToProfiniteSheafEquivalence := Condensed.StoneanProfinite.equivalence
@[book_ref "p5-cond-thm-site-equiv"]
noncomputable abbrev profiniteToCompHausSheafEquivalence := Condensed.ProfiniteCompHaus.equivalence
@[book_ref "p5-cond-thm-site-equiv"]
theorem stonean_to_profinite_effectivelyEnough : Stonean.toProfinite.EffectivelyEnough := inferInstance

/-- The essentially-small metrizable profinite site and its sheaf categories. -/
@[book_ref "p5-cond-def-light"]
abbrev lightProfiniteSpaces := LightProfinite
@[book_ref "p5-cond-def-light"]
abbrev lightCondensedCategory := LightCondensed
@[book_ref "p5-cond-def-light"]
abbrev lightCondensedSetCategory := LightCondSet
@[book_ref "p5-cond-def-light"]
theorem lightCondSet_hom_small (X Y : LightCondSet.{u}) : Small.{u + 1} (X ⟶ Y) := inferInstance
@[book_ref "p5-cond-prop-top-sheaf"]
theorem light_condensed_equalizer_condition {C : Type v} [Category.{w} C]
    (X : LightCondensed.{u} C) : EqualizerCondition X.obj :=
  LightCondensed.equalizerCondition X

/-- The pointwise continuous-map functors into ordinary and light condensed sets. -/
@[book_ref "p5-cond-def-top-to-cond"]
noncomputable abbrev topCatToCondensedSetFunctor := topCatToCondensedSet
@[book_ref "p5-cond-def-top-to-cond"]
noncomputable abbrev topCatToLightCondSetFunctor := topCatToLightCondSet
@[book_ref "p5-cond-prop-top-sheaf"]
theorem topological_space_condensed_sheaf (X : TopCat.{u + 1}) :
    EqualizerCondition (topCatToCondensedSet.obj X).obj :=
  Condensed.equalizerCondition _
@[book_ref "p5-cond-prop-top-sheaf"]
theorem topological_space_light_condensed_sheaf (X : TopCat.{u}) :
    EqualizerCondition (topCatToLightCondSet.obj X).obj :=
  LightCondensed.equalizerCondition _

/-- Adjunctions and their faithful, fully-faithful subspace restrictions. -/
@[book_ref "p5-cond-thm-top-adjunction"]
noncomputable abbrev condensedSetToTopCatAdjunction := CondensedSet.topCatAdjunction
@[book_ref "p5-cond-thm-top-adjunction"]
noncomputable abbrev lightCondSetToTopCatAdjunction := LightCondSet.topCatAdjunction
@[book_ref "p5-cond-thm-top-adjunction"]
theorem topCatToCondensedSet_faithful : topCatToCondensedSet.Faithful := inferInstance
@[book_ref "p5-cond-thm-top-adjunction"]
theorem topCatToLightCondSet_faithful : topCatToLightCondSet.Faithful := inferInstance
@[book_ref "p5-cond-thm-top-adjunction"]
noncomputable abbrev compactlyGeneratedAdjunction := CondensedSet.compactlyGeneratedAdjunction
@[book_ref "p5-cond-thm-top-adjunction"]
theorem compactlyGeneratedAdjunction_counit_isIso :
    IsIso CondensedSet.compactlyGeneratedAdjunction.counit := inferInstance
@[book_ref "p5-cond-thm-top-adjunction"]
noncomputable abbrev sequentialAdjunction := LightCondSet.sequentialAdjunction.{0}
@[book_ref "p5-cond-thm-top-adjunction"]
theorem sequentialAdjunction_counit_isIso : IsIso LightCondSet.sequentialAdjunction.{0}.counit := inferInstance

/-- Condensed and light condensed module categories and their free-forgetful adjunctions. -/
@[book_ref "p5-cond-def-modules"]
abbrev condensedModuleCategory := _root_.CondensedMod
@[book_ref "p5-cond-def-modules"]
abbrev condensedAbelianGroupCategory := _root_.CondensedAb
@[book_ref "p5-cond-def-modules"]
abbrev lightCondensedModuleCategory := _root_.LightCondMod
@[book_ref "p5-cond-def-modules"]
abbrev lightCondensedAbelianGroupCategory := _root_.LightCondAb
@[book_ref "p5-cond-def-modules"]
noncomputable abbrev condensedFreeForgetAdjunction := Condensed.freeForgetAdjunction
@[book_ref "p5-cond-def-modules"]
noncomputable abbrev lightCondensedFreeForgetAdjunction := LightCondensed.freeForgetAdjunction

/-- Exactness and symmetric monoidal structure of condensed module categories. -/
@[book_ref "p5-cond-thm-abelian"]
noncomputable abbrev condensedMod_abelian (R : Type (u + 1)) [CommRing R] : Abelian (CondensedMod.{u} R) := inferInstance
@[book_ref "p5-cond-thm-abelian"]
theorem condensedMod_AB5 (R : Type (u + 1)) [CommRing R] : AB5 (CondensedMod.{u} R) := inferInstance
@[book_ref "p5-cond-thm-abelian"]
theorem condensedMod_AB4 (R : Type (u + 1)) [CommRing R] : AB4 (CondensedMod.{u} R) := inferInstance
@[book_ref "p5-cond-thm-abelian"]
theorem condensedMod_AB4Star (R : Type (u + 1)) [CommRing R] : AB4Star (CondensedMod.{u} R) := inferInstance
@[book_ref "p5-cond-thm-abelian"]
theorem lightCondMod_grothendieckAbelian (R : Type u) [CommRing R] :
    IsGrothendieckAbelian.{u} (LightCondMod.{u} R) := inferInstance
@[book_ref "p5-cond-thm-abelian"]
theorem lightCondMod_hasCountableLimits (R : Type u) [CommRing R] : HasCountableLimits (LightCondMod.{u} R) := inferInstance
@[book_ref "p5-cond-thm-abelian"]
theorem lightCondMod_countableProducts_preserveEpimorphisms (R : Type u) [CommRing R] :
    (lim (J := Discrete ℕ) (C := LightCondMod R)).PreservesEpimorphisms := inferInstance
@[book_ref "p5-cond-thm-abelian"]
noncomputable abbrev lightCondMod_monoidal (R : Type u) [CommRing R] : MonoidalCategory (LightCondMod.{u} R) := inferInstance
@[book_ref "p5-cond-thm-abelian"]
noncomputable abbrev lightCondMod_symmetric (R : Type u) [CommRing R] : SymmetricCategory (LightCondMod.{u} R) := inferInstance
@[book_ref "p5-cond-thm-abelian"]
noncomputable abbrev lightCondMod_closed (R : Type u) [CommRing R] : MonoidalClosed (LightCondMod.{u} R) := inferInstance
@[book_ref "p5-cond-thm-abelian"]
noncomputable abbrev lightCondensed_free_monoidal (R : Type u) [CommRing R] : (LightCondensed.free R).Monoidal := inferInstance

/-- Epimorphisms are detected by surjectivity on Stonean probes or local surjectivity on light probes. -/
@[book_ref "p5-cond-prop-epi"]
abbrev condensedModEpiIffSurjectiveOnStonean := CondensedMod.epi_iff_surjective_on_stonean
@[book_ref "p5-cond-prop-epi"]
abbrev lightCondModEpiIffLocallySurjective := LightCondMod.epi_iff_locallySurjective_on_lightProfinite

/-- The discrete-object predicates and their inverse-limit characterizations. -/
@[book_ref "p5-cond-thm-discrete"]
abbrev condensedSetIsDiscrete {C : Type v} [Category.{w} C]
    [HasWeakSheafify (coherentTopology CompHaus.{u}) C] (X : Condensed.{u} C) :=
  Condensed.IsDiscrete X
@[book_ref "p5-cond-thm-discrete"]
abbrev lightCondensedIsDiscrete {C : Type v} [Category.{w} C]
    [HasWeakSheafify (coherentTopology LightProfinite.{u}) C] (X : LightCondensed.{u} C) := LightCondensed.IsDiscrete X
@[book_ref "p5-cond-thm-discrete"]
abbrev condensedSetIsDiscreteTfae := CondensedSet.isDiscrete_tfae
@[book_ref "p5-cond-thm-discrete"]
abbrev condensedModIsDiscreteTfae := CondensedMod.isDiscrete_tfae
@[book_ref "p5-cond-thm-discrete"]
abbrev lightCondSetIsDiscreteTfae := LightCondSet.isDiscrete_tfae
@[book_ref "p5-cond-thm-discrete"]
abbrev lightCondModIsDiscreteTfae := LightCondMod.isDiscrete_tfae
@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev discreteCondensedSetFunctor : Type (u + 1) ⥤ CondensedSet.{u} :=
  Condensed.discrete (Type (u + 1))
@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev discreteLightCondSetFunctor : Type u ⥤ LightCondSet.{u} :=
  LightCondensed.discrete (Type u)
@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev discreteCondensedModFunctor (R : Type (u + 1)) [Ring R] :
    ModuleCat.{u + 1} R ⥤ CondensedMod.{u} R :=
  Condensed.discrete (ModuleCat.{u + 1} R)
@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev discreteLightCondModFunctor (R : Type u) [Ring R] :
    ModuleCat.{u} R ⥤ LightCondMod.{u} R :=
  LightCondensed.discrete (ModuleCat.{u} R)

@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev discreteCondensedSetFull : discreteCondensedSetFunctor.Full := inferInstance
@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev discreteCondensedSetFaithful : discreteCondensedSetFunctor.Faithful := inferInstance
@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev discreteLightCondSetFull : discreteLightCondSetFunctor.Full := inferInstance
@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev discreteLightCondSetFaithful : discreteLightCondSetFunctor.Faithful := inferInstance
@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev discreteCondensedModFull (R : Type (u + 1)) [Ring R] :
    (discreteCondensedModFunctor R).Full := inferInstance
@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev discreteCondensedModFaithful (R : Type (u + 1)) [Ring R] :
    (discreteCondensedModFunctor R).Faithful := inferInstance
@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev discreteLightCondModFull (R : Type u) [Ring R] :
    (discreteLightCondModFunctor R).Full := inferInstance
@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev discreteLightCondModFaithful (R : Type u) [Ring R] :
    (discreteLightCondModFunctor R).Faithful := inferInstance
@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev condensedSetLocallyConstantFunctor := CondensedSet.LocallyConstant.functor
@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev condensedSetLocallyConstantFullyFaithful :=
  CondensedSet.LocallyConstant.functorFullyFaithful
@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev lightCondSetLocallyConstantFunctor := LightCondSet.LocallyConstant.functor
@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev lightCondSetLocallyConstantFullyFaithful :=
  LightCondSet.LocallyConstant.functorFullyFaithful
@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev condensedModLocallyConstantFunctor (R : Type (u + 1)) [Ring R] :=
  CondensedMod.LocallyConstant.functor R
@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev condensedModLocallyConstantFullyFaithful (R : Type (u + 1)) [Ring R] :=
  CondensedMod.LocallyConstant.fullyFaithfulFunctor R
@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev lightCondModLocallyConstantFunctor (R : Type u) [Ring R] :=
  LightCondMod.LocallyConstant.functor R
@[book_ref "p5-cond-thm-discrete"]
noncomputable abbrev lightCondModLocallyConstantFullyFaithful (R : Type u) [Ring R] :=
  LightCondMod.LocallyConstant.fullyFaithfulFunctor R

/-- Pointwise right Kan extension of finite free modules and its solidification map. -/
@[book_ref "p5-cond-def-solid"]
noncomputable abbrev profiniteFree := Condensed.profiniteFree
@[book_ref "p5-cond-def-solid"]
noncomputable abbrev profiniteSolid := Condensed.profiniteSolid
@[book_ref "p5-cond-def-solid"]
noncomputable abbrev profiniteSolidIsPointwiseRightKanExtension := Condensed.profiniteSolidIsPointwiseRightKanExtension
@[book_ref "p5-cond-def-solid"]
noncomputable abbrev profiniteSolidification := Condensed.profiniteSolidification

/-- The module-valued presheaf of continuous sections of a topological abelian group. -/
@[book_ref "p5-cond-prop-pathologies"]
noncomputable def continuousSectionPresheaf (M : TopCat) [AddCommGroup M] [Module ℤ M]
    [IsTopologicalAddGroup M] [ContinuousSMul ℤ M] : LightProfiniteᵒᵖ ⥤ ModuleCat ℤ where
  obj S := ModuleCat.of ℤ C(LightProfinite.toTopCat.obj S.unop, M)
  map f := ModuleCat.ofHom {
    toFun := fun g => g.comp (LightProfinite.toTopCat.map f.unop).hom
    map_add' := by intro g h; ext x; rfl
    map_smul' := by intro a g; ext x; rfl
  }
  map_id S := by ext g x; rfl
  map_comp f g := by ext h x; rfl

/-- A topological abelian group defines a light condensed abelian group of continuous sections. -/
@[book_ref "p5-cond-prop-pathologies"]
noncomputable def topologicalLightCondAb (M : TopCat) [AddCommGroup M] [Module ℤ M]
    [IsTopologicalAddGroup M] [ContinuousSMul ℤ M] : LightCondAb := by
  let F := continuousSectionPresheaf M
  have h : (F ⋙ CategoryTheory.forget (ModuleCat ℤ)) = (topCatToLightCondSet.obj M).obj := by
    rfl
  letI : PreservesFiniteProducts (F ⋙ CategoryTheory.forget (ModuleCat ℤ)) := by
    rw [h]
    infer_instance
  have hF : regularTopology.EqualizerCondition (F ⋙ CategoryTheory.forget (ModuleCat ℤ)) := by
    rw [h]
    exact LightCondensed.equalizerCondition (topCatToLightCondSet.obj M)
  exact LightCondensed.ofSheafForgetLightProfinite F hF

/-- A continuous additive homomorphism induces its sectionwise light condensed morphism. -/
@[book_ref "p5-cond-prop-pathologies"]
noncomputable def topologicalLightCondAbMap {M N : TopCat}
    [AddCommGroup M] [AddCommGroup N] [Module ℤ M] [Module ℤ N]
    [IsTopologicalAddGroup M] [IsTopologicalAddGroup N]
    [ContinuousSMul ℤ M] [ContinuousSMul ℤ N]
    (f : M →ₗ[ℤ] N) (hf : Continuous f) :
    topologicalLightCondAb M ⟶ topologicalLightCondAb N where
  hom := {
    app S := by
      change ModuleCat.of ℤ C(LightProfinite.toTopCat.obj S.unop, M) ⟶
        ModuleCat.of ℤ C(LightProfinite.toTopCat.obj S.unop, N)
      exact ModuleCat.ofHom {
        toFun := fun (g : C(LightProfinite.toTopCat.obj S.unop, M)) =>
          ContinuousMap.mk (fun x => f (g x)) (hf.comp g.continuous)
        map_add' := by intro g h; ext x; simp
        map_smul' := by intro a g; ext x; simp
      }
    naturality S T g := by ext h; rfl
  }


@[book_ref "p5-cond-prop-pathologies"]
theorem topologicalLightCondAbMap_mono_of_injective {M N : TopCat}
    [AddCommGroup M] [AddCommGroup N] [Module ℤ M] [Module ℤ N]
    [IsTopologicalAddGroup M] [IsTopologicalAddGroup N]
    [ContinuousSMul ℤ M] [ContinuousSMul ℤ N]
    (f : M →ₗ[ℤ] N) (hf : Continuous f) (hfi : Function.Injective f) :
    Mono (topologicalLightCondAbMap f hf) := by
  have hNat : Mono (topologicalLightCondAbMap f hf).hom := by
    rw [NatTrans.mono_iff_mono_app]
    intro S
    rw [ModuleCat.mono_iff_injective]
    intro g h hgh
    apply ContinuousMap.ext
    intro x
    apply hfi
    change (ContinuousMap.mk f hf).comp g = (ContinuousMap.mk f hf).comp h at hgh
    have hx := congrArg (fun k : C(LightProfinite.toTopCat.obj S.unop, N) => k x) hgh
    exact hx
  exact (sheafToPresheaf _ (ModuleCat ℤ)).mono_of_mono_map hNat


/-- The module of real numbers with the discrete topology, viewed as a light condensed abelian group. -/
@[book_ref "p5-cond-prop-pathologies"]
noncomputable def discreteRealCondensed : LightCondAb := by
  letI : AddCommGroup (TopCat.discrete.obj ℝ) := inferInstanceAs (AddCommGroup ℝ)
  letI : Module ℤ (TopCat.discrete.obj ℝ) := inferInstanceAs (Module ℤ ℝ)
  exact topologicalLightCondAb (TopCat.discrete.obj ℝ)

/-- The identity from discrete to Euclidean reals as a light condensed abelian-group map. -/
@[book_ref "p5-cond-prop-pathologies"]
noncomputable def discreteRealInclusion :
    discreteRealCondensed ⟶ topologicalLightCondAb (TopCat.of ℝ) := by
  letI : AddCommGroup (TopCat.discrete.obj ℝ) := inferInstanceAs (AddCommGroup ℝ)
  letI : Module ℤ (TopCat.discrete.obj ℝ) := inferInstanceAs (Module ℤ ℝ)
  exact topologicalLightCondAbMap (M := TopCat.discrete.obj ℝ) (N := TopCat.of ℝ)
    (LinearMap.id : ℝ →ₗ[ℤ] ℝ) continuous_of_discreteTopology

@[book_ref "p5-cond-prop-pathologies"]
theorem discreteRealInclusion_mono : Mono discreteRealInclusion := by
  let : AddCommGroup (TopCat.discrete.obj ℝ) := inferInstanceAs (AddCommGroup ℝ)
  let : Module ℤ (TopCat.discrete.obj ℝ) := inferInstanceAs (Module ℤ ℝ)
  exact topologicalLightCondAbMap_mono_of_injective
    (M := TopCat.discrete.obj ℝ) (N := TopCat.of ℝ) (LinearMap.id : ℝ →ₗ[ℤ] ℝ)
    continuous_of_discreteTopology (by intro x y h; exact h)

@[book_ref "p5-cond-prop-pathologies"]
theorem discreteRealInclusion_not_epi : ¬ Epi discreteRealInclusion := by
  intro hepi
  have hlocal := (LightCondMod.epi_iff_locallySurjective_on_lightProfinite
    (R := ℤ) discreteRealInclusion).mp hepi
  let S : LightProfinite := LightProfinite.NatUnionInfty
  obtain ⟨S', φ, hsurj, x, hx⟩ := hlocal S LightProfinite.natUnionInftyEmbedding
  let xDisc : C(LightProfinite.toTopCat.obj S', TopCat.discrete.obj ℝ) := x
  let xVal : S' → ℝ := fun z => (xDisc z : ℝ)
  have hpoint (z : S') : xVal z = LightProfinite.natUnionInftyEmbedding (φ z) := by
    have hz := congrArg
      (fun g : C(LightProfinite.toTopCat.obj S', TopCat.of ℝ) => g z) hx
    change xVal z = LightProfinite.natUnionInftyEmbedding (φ z) at hz
    exact hz
  have hxFinite : (Set.range xVal).Finite := by
    have hfiniteDisc : (Set.range xDisc).Finite := by
      let : TopologicalSpace ℝ := ⊥
      let : DiscreteTopology ℝ := ⟨rfl⟩
      exact (isCompact_range xDisc.continuous).finite_of_discrete
    have hImage : Set.range xVal = (fun a : TopCat.discrete.obj ℝ => (a : ℝ)) '' Set.range xDisc := by
      ext r
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨xDisc z, ⟨z, rfl⟩, rfl⟩
      · rintro ⟨a, ⟨z, rfl⟩, rfl⟩
        exact ⟨z, rfl⟩
    rw [hImage]
    exact hfiniteDisc.image (fun a : TopCat.discrete.obj ℝ => (a : ℝ))
  let seq : ℕ → ℝ := fun n => LightProfinite.natUnionInftyEmbedding (OnePoint.some n)
  have hseqInjective : Function.Injective seq := by
    intro m n hmn
    have h' : OnePoint.some m = OnePoint.some n :=
      LightProfinite.isClosedEmbedding_natUnionInftyEmbedding.injective hmn
    simpa using h'
  have hseqInfinite : (Set.range seq).Infinite := Set.infinite_range_of_injective hseqInjective
  have hseqSubset : Set.range seq ⊆ Set.range xVal := by
    rintro r ⟨n, rfl⟩
    obtain ⟨z, hz⟩ := hsurj (OnePoint.some n)
    refine ⟨z, ?_⟩
    rw [hpoint z, hz]
  exact hseqInfinite (hxFinite.subset hseqSubset)

@[book_ref "p5-cond-prop-pathologies"]
theorem discreteRealInclusion_cokernel_not_zero : ¬ IsZero (cokernel discreteRealInclusion) := by
  intro hzero
  exact discreteRealInclusion_not_epi (CategoryTheory.Preadditive.epi_of_isZero_cokernel _ hzero)

@[book_ref "p5-cond-prop-pathologies"]
abbrev realLpOne := lp (fun _ : ℕ => ℝ) 1

/-- The bounded diagonal operator on real `ℓ¹`, multiplying the `n`th entry by `1/(n+1)`. -/
@[book_ref "p5-cond-prop-pathologies"]
noncomputable def realLpDiagonalLinear : realLpOne →ₗ[ℝ] realLpOne where
  toFun x := ⟨fun n => x n / (n + 1 : ℝ), by
    apply (lp.memℓp x).mono'
    intro n
    calc
      ‖x n / (n + 1 : ℝ)‖ = ‖x n‖ / ‖(n + 1 : ℝ)‖ := norm_div _ _
      _ = ‖x n‖ / (n + 1 : ℝ) := by
        have hden : ‖(n + 1 : ℝ)‖ = (n + 1 : ℝ) := by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        rw [hden]
      _ ≤ ‖x n‖ := div_le_self (norm_nonneg _) (by norm_cast; omega)
  ⟩
  map_add' x y := by
    apply lp.ext
    change (fun n => (x + y) n / (n + 1 : ℝ)) =
      (fun n => x n / (n + 1 : ℝ)) + fun n => y n / (n + 1 : ℝ)
    funext n
    simp [PreLp.add_apply, add_div]
  map_smul' a x := by
    ext n
    simp [smul_eq_mul, mul_div_assoc]

@[simp] theorem realLpDiagonalLinear_apply (x : realLpOne) (n : ℕ) :
    realLpDiagonalLinear x n = x n / (n + 1 : ℝ) := rfl

/-- The diagonal operator is continuous with operator norm bounded by one. -/
@[book_ref "p5-cond-prop-pathologies"]
noncomputable def realLpDiagonal : realLpOne →L[ℝ] realLpOne :=
  LinearMap.mkContinuous realLpDiagonalLinear 1 (by
    intro x
    calc
      ‖realLpDiagonalLinear x‖ ≤ ‖x‖ :=
        lp.norm_mono (by norm_num) (fun n => by
          calc
            ‖realLpDiagonalLinear x n‖ = ‖x n‖ / (n + 1 : ℝ) := by
              have hden : ‖(n + 1 : ℝ)‖ = (n + 1 : ℝ) := by
                rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              rw [realLpDiagonalLinear_apply, norm_div, hden]
            _ ≤ ‖x n‖ := div_le_self (norm_nonneg _) (by norm_cast; omega))
      _ = 1 * ‖x‖ := by simp)

@[simp] theorem realLpDiagonal_apply (x : realLpOne) (n : ℕ) :
    realLpDiagonal x n = x n / (n + 1 : ℝ) := rfl

@[book_ref "p5-cond-prop-pathologies"]
theorem realLpDiagonal_injective : Function.Injective realLpDiagonal := by
  intro x y h
  apply lp.ext
  funext n
  have hdiv : x n / (n + 1 : ℝ) = y n / (n + 1 : ℝ) := by
    simpa using congrArg (fun z : realLpOne => z n) h
  have hden : (n + 1 : ℝ) ≠ 0 := by positivity
  calc
    x n = (x n / (n + 1 : ℝ)) * (n + 1 : ℝ) := by field_simp [hden]
    _ = (y n / (n + 1 : ℝ)) * (n + 1 : ℝ) := by rw [hdiv]
    _ = y n := by field_simp [hden]

/-- The square-reciprocal sequence belongs to `ℓ¹` but has no diagonal preimage. -/
@[book_ref "p5-cond-prop-pathologies"]
noncomputable def realLpDiagonalWitness : realLpOne := by
  refine ⟨fun n => 1 / ((n + 1 : ℝ) ^ 2), ?_⟩
  apply memℓp_gen
  have hsum : Summable (fun n : ℕ => 1 / |(n : ℝ) + 1| ^ (2 : ℝ)) :=
    (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
  convert hsum using 1
  ext n
  simp [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity)]

@[book_ref "p5-cond-prop-pathologies"]
theorem realLpDiagonalWitness_not_in_range :
    ¬ ∃ x, realLpDiagonal x = realLpDiagonalWitness := by
  rintro ⟨x, hx⟩
  have hcoord (n : ℕ) : x n = 1 / (n + 1 : ℝ) := by
    have hdiv : x n / (n + 1 : ℝ) = realLpDiagonalWitness n := by
      simpa using congrArg (fun z : realLpOne => z n) hx
    have hden : (n + 1 : ℝ) ≠ 0 := by positivity
    calc
      x n = (x n / (n + 1 : ℝ)) * (n + 1 : ℝ) := by field_simp [hden]
      _ = realLpDiagonalWitness n * (n + 1 : ℝ) := by rw [hdiv]
      _ = 1 / (n + 1 : ℝ) := by simp [realLpDiagonalWitness]; field_simp [hden]
  have hxsum : Summable (fun n : ℕ => ‖x n‖) := by
    simpa using (lp.memℓp x).summable (by norm_num)
  have hshift : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) := by
    convert hxsum using 1
    ext n
    rw [hcoord n]
    simp [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (n : ℝ) + 1 by positivity), Nat.cast_add]
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).mp hshift
  exact Real.not_summable_one_div_natCast hsum

@[book_ref "p5-cond-prop-pathologies"]
theorem realLpDiagonal_not_surjective : ¬ Function.Surjective realLpDiagonal := by
  intro hsurj
  exact realLpDiagonalWitness_not_in_range (hsurj realLpDiagonalWitness)

@[book_ref "p5-cond-prop-pathologies"]
noncomputable def realLpDiagonalCondensedMap :
    topologicalLightCondAb (TopCat.of realLpOne) ⟶ topologicalLightCondAb (TopCat.of realLpOne) :=
  topologicalLightCondAbMap
    (M := TopCat.of realLpOne) (N := TopCat.of realLpOne)
    (realLpDiagonal.toLinearMap.restrictScalars ℤ) realLpDiagonal.continuous

@[book_ref "p5-cond-prop-pathologies"]
theorem realLpDiagonalCondensedMap_mono : Mono realLpDiagonalCondensedMap := by
  apply topologicalLightCondAbMap_mono_of_injective
    (M := TopCat.of realLpOne) (N := TopCat.of realLpOne)
    (realLpDiagonal.toLinearMap.restrictScalars ℤ) realLpDiagonal.continuous
  exact realLpDiagonal_injective

@[book_ref "p5-cond-prop-pathologies"]
theorem realLpDiagonalCondensedMap_not_epi : ¬ Epi realLpDiagonalCondensedMap := by
  intro hepi
  have hlocal := (LightCondMod.epi_iff_locallySurjective_on_lightProfinite
    (R := ℤ) realLpDiagonalCondensedMap).mp hepi
  let P : LightProfinite := LightProfinite.of PUnit
  obtain ⟨S', φ, hsurj, x, hx⟩ := hlocal P (ContinuousMap.const PUnit realLpDiagonalWitness)
  obtain ⟨z, hz⟩ := hsurj PUnit.unit
  let xSection : C(LightProfinite.toTopCat.obj S', realLpOne) := x
  have hpoint : realLpDiagonal (xSection z) = realLpDiagonalWitness := by
    have h := congrArg
      (fun g : C(LightProfinite.toTopCat.obj S', realLpOne) => g z) hx
    change realLpDiagonal (xSection z) = realLpDiagonalWitness at h
    exact h
  exact realLpDiagonalWitness_not_in_range ⟨xSection z, hpoint⟩

@[book_ref "p5-cond-prop-pathologies"]
theorem realLpDiagonalCondensedMap_cokernel_not_zero :
    ¬ IsZero (cokernel realLpDiagonalCondensedMap) := by
  intro hzero
  exact realLpDiagonalCondensedMap_not_epi
    (CategoryTheory.Preadditive.epi_of_isZero_cokernel _ hzero)

/-- P-adic integers are compact, Hausdorff, totally disconnected and second countable. -/
@[book_ref "p5-cond-exer-zp"]
theorem padicInt_compact (p : ℕ) [Fact (Nat.Prime p)] : CompactSpace (PadicInt p) := inferInstance
@[book_ref "p5-cond-exer-zp"]
theorem padicInt_hausdorff (p : ℕ) [Fact (Nat.Prime p)] : T2Space (PadicInt p) := inferInstance
@[book_ref "p5-cond-exer-zp"]
theorem padicInt_totallyDisconnected (p : ℕ) [Fact (Nat.Prime p)] : TotallyDisconnectedSpace (PadicInt p) := inferInstance
@[book_ref "p5-cond-exer-zp"]
theorem padicInt_secondCountable (p : ℕ) [Fact (Nat.Prime p)] : SecondCountableTopology (PadicInt p) := inferInstance
@[book_ref "p5-cond-exer-zp"]
noncomputable abbrev padicInt_isLightProfinite (p : ℕ) [Fact (Nat.Prime p)] : LightProfinite.{0} := LightProfinite.of (PadicInt p)
@[book_ref "p5-cond-ex-zp-solid"]
noncomputable abbrev padicInt_solidExample := padicInt_isLightProfinite

end TopologyAndHomology.CondensedMathematics

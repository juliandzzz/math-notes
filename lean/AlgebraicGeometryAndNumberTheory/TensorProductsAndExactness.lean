module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace AlgebraicGeometryAndNumberTheory.TensorProductsAndExactness

open scoped TensorProduct

universe u v

/-! ## Tensor products and the universal property -/

variable {R : Type u} [CommRing R]
variable {M N P : Type v} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable [Module R M] [Module R N] [Module R P]

/-- The elementary additivity and balancing identities for pure tensors. -/
@[book_ref "ag-c4-def-tensor"]
theorem pureTensor_bilinear_rules (m₁ m₂ : M) (n₁ n₂ : N) (r : R) :
    (m₁ + m₂) ⊗ₜ[R] n₁ = m₁ ⊗ₜ n₁ + m₂ ⊗ₜ n₁ ∧
    m₁ ⊗ₜ[R] (n₁ + n₂) = m₁ ⊗ₜ n₁ + m₁ ⊗ₜ n₂ ∧
    (r • m₁) ⊗ₜ[R] n₁ = r • (m₁ ⊗ₜ n₁) ∧
    m₁ ⊗ₜ[R] (r • n₁) = r • (m₁ ⊗ₜ n₁) := by
  exact ⟨TensorProduct.add_tmul _ _ _, TensorProduct.tmul_add _ _ _,
    TensorProduct.smul_tmul' _ _ _,
    TensorProduct.tmul_smul r m₁ n₁⟩

/-- A bilinear map factors uniquely through the tensor product. -/
@[book_ref "ag-c4-ex-foundational"]
theorem balancedMap_factors_uniquely (b : M →ₗ[R] N →ₗ[R] P) :
    ∃! f : (M ⊗[R] N →ₗ[R] P), ∀ m n, f (m ⊗ₜ[R] n) = b m n := by
  refine ⟨TensorProduct.lift b, ?_, ?_⟩
  · intro m n
    simp
  · intro f hf
    exact TensorProduct.lift.unique (fun m n => hf m n)

/-- Tensoring a module with the base ring recovers that module. -/
@[book_ref "ag-c4-def-tensor" "ag-c4-ex-foundational"]
def tensorWithBaseRingEquiv : M ⊗[R] R ≃ₗ[R] M :=
  TensorProduct.rid R M

/-- A common form of the torsion-collapse calculation: the tensor product is zero. -/
@[book_ref "ag-c4-ex-vanishing"]
theorem zmodTwo_tensor_zmodThree_subsingleton : Subsingleton (ZMod 2 ⊗[ℤ] ZMod 3) := by
  classical
  have htwo (a : ZMod 2) : (2 : ℤ) • a = 0 := by
    rw [← Int.cast_smul_eq_zsmul (ZMod 2) 2 a]
    have hcast : ((2 : ℤ) : ZMod 2) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd 2 2).2 (by norm_num)
    rw [hcast, zero_smul]
  have hthree (b : ZMod 3) : (3 : ℤ) • b = 0 := by
    rw [← Int.cast_smul_eq_zsmul (ZMod 3) 3 b]
    have hcast : ((3 : ℤ) : ZMod 3) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd 3 3).2 (by norm_num)
    rw [hcast, zero_smul]
  have htmul (a : ZMod 2) (b : ZMod 3) : a ⊗ₜ[ℤ] b = 0 := by
    calc
      a ⊗ₜ[ℤ] b = (1 : ℤ) • (a ⊗ₜ[ℤ] b) := by simp
      _ = ((3 : ℤ) - 2) • (a ⊗ₜ[ℤ] b) := by
        rw [show (3 : ℤ) - 2 = 1 by norm_num, one_smul]
      _ = (3 : ℤ) • (a ⊗ₜ[ℤ] b) - 2 • (a ⊗ₜ[ℤ] b) := by
        rw [sub_smul]
        rfl
      _ = a ⊗ₜ[ℤ] ((3 : ℤ) • b) - ((2 : ℤ) • a) ⊗ₜ[ℤ] b := by
        rw [← TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
        rfl
      _ = 0 := by simp [htwo, hthree]
  have hz : ∀ z : ZMod 2 ⊗[ℤ] ZMod 3, z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a b => exact htmul a b
    | add x y hx hy => simp [hx, hy]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- The `ℤ/4ℤ` presentation reduces tensoring with `ℤ/6ℤ` to a cokernel. -/
@[book_ref "ag-c4-ex-cyclic"]
noncomputable def zmodFourTensorZmodSixPresentation :
    ZMod 4 ⊗[ℤ] ZMod 6 ≃ₗ[ℤ]
      (ZMod 6) ⧸ ((Ideal.span ({(4 : ℤ)} : Set ℤ)) • (⊤ : Submodule ℤ (ZMod 6))) := by
  let I : Ideal ℤ := Ideal.span ({(4 : ℤ)} : Set ℤ)
  let e : ZMod 4 ≃ₗ[ℤ] ℤ ⧸ I :=
    (AlgEquiv.ofRingEquiv (f := (Int.quotientSpanNatEquivZMod 4).symm) (by
      intro z
      exact congrArg (fun φ : ℤ →+* ℤ ⧸ I => φ z)
        (Int.quotientSpanNatEquivZMod_comp_castRingHom 4))).toLinearEquiv
  exact (TensorProduct.congr e (LinearEquiv.refl ℤ (ZMod 6))).trans
    (TensorProduct.quotTensorEquivQuotSMul (ZMod 6) I)

/-! ## Right exactness and its limitation -/

/-- Tensoring preserves exact pairs followed by a surjection. -/
@[book_ref "ag-c4-thm-right-exact"]
theorem tensoring_preserves_exact_pair_and_surjection
    {U V W Q : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup Q]
    [Module R U] [Module R V] [Module R W] [Module R Q]
    (f : U →ₗ[R] V) (g : V →ₗ[R] W) (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Exact (f.rTensor Q) (g.rTensor Q) ∧ Function.Surjective (g.rTensor Q) := by
  exact ⟨_root_.rTensor_exact Q hfg hg, LinearMap.rTensor_surjective Q hg⟩

/-- Multiplication by a nonzero integer is injective on the regular module `ℤ`. -/
def intScalar (n : ℤ) : ℤ →ₗ[ℤ] ℤ where
  toFun x := n * x
  map_add' x y := by simp [mul_add]
  map_smul' r x := by simp only [smul_eq_mul, RingHom.id_apply]; ring

theorem intScalar_injective {n : ℤ} (hn : n ≠ 0) : Function.Injective (intScalar n) := by
  intro x y h
  exact mul_left_cancel₀ hn h

/-- Tensoring the injection `ℤ --×2→ ℤ` with `ℤ/2ℤ` destroys injectivity. -/
@[book_ref "ag-c4-rem-not-left-exact" "ag-c4-ex-flatness"]
theorem tensorDouble_not_injective :
    ¬ Function.Injective ((intScalar 2).rTensor (ZMod 2)) := by
  intro hinj
  have hmap : (intScalar 2).rTensor (ZMod 2) (1 ⊗ₜ[ℤ] (1 : ZMod 2)) = 0 := by
    rw [LinearMap.rTensor_tmul]
    change (2 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2) = 0
    have hsmul : (2 : ℤ) • (1 : ZMod 2) = 0 := by
      rw [← Int.cast_smul_eq_zsmul (ZMod 2) 2 1]
      have hcast : ((2 : ℤ) : ZMod 2) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd 2 2).2 (by norm_num)
      rw [hcast, zero_smul]
    calc
      (2 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2) = ((2 : ℤ) • (1 : ℤ)) ⊗ₜ[ℤ] (1 : ZMod 2) := by norm_num
      _ = (1 : ℤ) ⊗ₜ[ℤ] ((2 : ℤ) • (1 : ZMod 2)) := TensorProduct.smul_tmul _ _ _
      _ = 0 := by rw [hsmul, TensorProduct.tmul_zero]
  have hnonzero : (1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 2) ≠ 0 := by
    intro h
    have h' := congrArg (TensorProduct.lid ℤ (ZMod 2)) h
    norm_num at h'
  apply hnonzero
  apply hinj
  simpa using hmap

/-- Multiplication by three is injective on `ℤ`, as used in the exercise's exact sequence. -/
@[book_ref "ag-c4-ex-left-exact"]
theorem intTriple_injective : Function.Injective (intScalar 3) :=
  intScalar_injective (by norm_num)

/-- Tensoring the injection `ℤ --×3→ ℤ` with `ℤ/3ℤ` destroys injectivity. -/
@[book_ref "ag-c4-ex-left-exact" "ag-c4-ex-flat-test"]
theorem tensorTriple_not_injective :
    ¬ Function.Injective ((intScalar 3).rTensor (ZMod 3)) := by
  intro hinj
  have hmap : (intScalar 3).rTensor (ZMod 3) (1 ⊗ₜ[ℤ] (1 : ZMod 3)) = 0 := by
    rw [LinearMap.rTensor_tmul]
    change (3 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 3) = 0
    have hsmul : (3 : ℤ) • (1 : ZMod 3) = 0 := by
      rw [← Int.cast_smul_eq_zsmul (ZMod 3) 3 1]
      have hcast : ((3 : ℤ) : ZMod 3) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd 3 3).2 (by norm_num)
      rw [hcast, zero_smul]
    calc
      (3 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 3) = ((3 : ℤ) • (1 : ℤ)) ⊗ₜ[ℤ] (1 : ZMod 3) := by norm_num
      _ = (1 : ℤ) ⊗ₜ[ℤ] ((3 : ℤ) • (1 : ZMod 3)) := TensorProduct.smul_tmul _ _ _
      _ = 0 := by rw [hsmul, TensorProduct.tmul_zero]
  have hnonzero : (1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 3) ≠ 0 := by
    intro h
    have h' := congrArg (TensorProduct.lid ℤ (ZMod 3)) h
    norm_num at h'
  apply hnonzero
  apply hinj
  simpa using hmap

/-! ## Flat modules and localization -/

/-- Flatness is exactly preservation of injections by tensoring with the module. -/
@[book_ref "ag-c4-def-flat"]
theorem flat_iff_tensor_preserves_injections {F : Type v} [AddCommGroup F] [Module R F] :
    Module.Flat R F ↔
      ∀ ⦃U V : Type (max u v)⦄ [AddCommGroup U] [AddCommGroup V] [Module R U] [Module R V]
        (f : U →ₗ[R] V), Function.Injective f → Function.Injective (f.rTensor F) :=
  Module.Flat.iff_rTensor_preserves_injective_linearMap

/-- Every free module is flat, while the preceding counterexample witnesses the failure for `ℤ/2ℤ`. -/
@[book_ref "ag-c4-ex-flatness"]
theorem free_module_is_flat {F : Type v} [AddCommGroup F] [Module R F] [Module.Free R F] :
    Module.Flat R F := inferInstance

/-- The torsion module `ℤ/2ℤ` is not flat over `ℤ`. -/
@[book_ref "ag-c4-ex-flatness"]
theorem zmodTwo_not_flat : ¬ Module.Flat ℤ (ZMod 2) := by
  intro hflat
  have hinj : Function.Injective (intScalar 2) :=
    intScalar_injective (by norm_num)
  exact tensorDouble_not_injective
    ((flat_iff_tensor_preserves_injections (R := ℤ) (F := ZMod 2)).mp hflat
      (intScalar 2) hinj)

/-- A localization of a module is the corresponding tensor product. -/
@[book_ref "ag-c4-lem-tensor-loc"]
noncomputable def tensorLocalizationEquiv {S : Submonoid R} (M : Type v)
    [AddCommGroup M] [Module R M] :
    Localization S ⊗[R] M ≃ₗ[Localization S] LocalizedModule S M :=
  (LocalizedModule.equivTensorProduct S M).symm

/-- Localization at a multiplicative set is flat over its base ring. -/
@[book_ref "ag-c4-prop-localization-flat"]
theorem localization_is_flat {K : Type*} [CommRing K] [Algebra R K]
    (s : Submonoid R) [IsLocalization s K] (_hzero : (0 : R) ∉ s) : Module.Flat R K :=
  IsLocalization.flat K s

/-- The local ring at any prime is flat over the original ring. -/
@[book_ref "ag-c4-ex-geom-flat"]
theorem localization_at_prime_is_flat (p : Ideal R) [p.IsPrime] :
    Module.Flat R (Localization.AtPrime p) :=
  IsLocalization.flat (Localization.AtPrime p) p.primeCompl

/-- Localization preserves exact pairs, and an injective map remains injective. -/
@[book_ref "ag-c4-ex-localization"]
theorem localization_preserves_exact_pair
    {S : Submonoid R} {U V W : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module R U] [Module R V] [Module R W]
    (f : U →ₗ[R] V) (g : V →ₗ[R] W) (hfg : Function.Exact f g) :
    Function.Exact (LocalizedModule.map S f) (LocalizedModule.map S g) :=
  LocalizedModule.map_exact S f g hfg

/-- Localization preserves surjections and injections; injectivity is used only for the left end. -/
@[book_ref "ag-c4-ex-localization"]
theorem localizedMap_preserves_mono_and_epi
    {S : Submonoid R} {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module R U] [Module R V] (f : U →ₗ[R] V) :
    (Function.Injective f → Function.Injective (LocalizedModule.map S f)) ∧
      (Function.Surjective f → Function.Surjective (LocalizedModule.map S f)) := by
  exact ⟨LocalizedModule.map_injective S f, LocalizedModule.map_surjective S f⟩

/-- A flat tensor factor preserves exact pairs and surjections. -/
@[book_ref "ag-c4-ex-flat-test"]
theorem flat_tensor_preserves_exact_pair_and_surjection
    {U V W F : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [AddCommGroup F]
    [Module R U] [Module R V] [Module R W] [Module R F] [Module.Flat R F]
    (f : U →ₗ[R] V) (g : V →ₗ[R] W) (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Injective (f.rTensor F) ∧ Function.Exact (f.rTensor F) (g.rTensor F) ∧
      Function.Surjective (g.rTensor F) := by
  exact ⟨Module.Flat.rTensor_preserves_injective_linearMap f hf,
    _root_.rTensor_exact F hfg hg, LinearMap.rTensor_surjective F hg⟩

end AlgebraicGeometryAndNumberTheory.TensorProductsAndExactness

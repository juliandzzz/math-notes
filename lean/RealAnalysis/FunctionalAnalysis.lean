module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib
public meta import WebMeta


/-
Copyright: Part IV notes.
-/


@[expose]
public section

/-!
# Functional analysis

Checked companions for Part IV, Unit 4. Two themes: the operator norm on bounded linear maps
between normed spaces (the `≤`-estimate that makes `E →L[𝕜] F` a normed space), and orthogonal
projection, the Riesz representation theorem on a Hilbert space, and the spectral theorem for
compact self-adjoint operators.

Mathlib names the orthogonal projection `Submodule.starProjection` (the name used in older
versions, `orthogonalProjection`, is now a deprecated alias); it is available for a subspace `K`
carrying the instance `K.HasOrthogonalProjection`, e.g. a closed subspace of a complete space.
Note that mathlib's `⟪x, y⟫` notation is file-local in the inner-product-space library, so the
displayed statement uses the underlying function `inner 𝕜 x y`.
-/

namespace RealAnalysis.FunctionalAnalysis

/-! ## Bounded linear maps and the operator norm -/

-- BEGIN: co4-normed
section normed
variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- The operator norm is the least constant `C ≥ 0` with `‖f x‖ ≤ C * ‖x‖` for all `x`
(mathlib `ContinuousLinearMap.opNorm_le_bound`). -/
theorem opNorm_le_of_forall_le (f : E →L[𝕜] F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖f x‖ ≤ C * ‖x‖) : ‖f‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound f hC h

/-- A bounded linear map satisfies its own estimate `‖f x‖ ≤ ‖f‖ * ‖x‖`
(mathlib `ContinuousLinearMap.le_opNorm`). -/
theorem norm_apply_le_opNorm_mul (f : E →L[𝕜] F) (x : E) : ‖f x‖ ≤ ‖f‖ * ‖x‖ :=
  f.le_opNorm x

/-- The operator norm is submultiplicative for composition: `‖h ∘ f‖ ≤ ‖h‖ * ‖f‖`
(mathlib `ContinuousLinearMap.opNorm_comp_le`). -/
theorem opNorm_comp_le (h : F →L[𝕜] G) (f : E →L[𝕜] F) : ‖h.comp f‖ ≤ ‖h‖ * ‖f‖ :=
  ContinuousLinearMap.opNorm_comp_le h f
end normed
-- END: co4-normed

/-! ## Hilbert spaces: orthogonal projection, Riesz representation, spectral theorem -/

-- BEGIN: co4-hilbert
section hilbert
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The orthogonal projection of `v` onto a subspace `K` lies in `K`
(mathlib `Submodule.starProjection_apply_mem`). -/
theorem starProjection_mem (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (v : E) :
    K.starProjection v ∈ K :=
  K.starProjection_apply_mem v

/-- The residual `v - proj_K v` is orthogonal to `K` (mathlib
`Submodule.sub_starProjection_mem_orthogonal`). -/
theorem sub_starProjection_mem_orthogonal (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] (v : E) :
    v - K.starProjection v ∈ Kᗮ :=
  K.sub_starProjection_mem_orthogonal v

/-- **Riesz representation.** A complete inner product space is isometrically isomorphic to its
continuous dual, via `x ↦ inner 𝕜 x ·`: mathlib's `InnerProductSpace.toDual` is a star-linear
isometry `E ≃ₗᵢ⋆[𝕜] StrongDual 𝕜 E`. -/
noncomputable def rieszDualEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] : E ≃ₗᵢ⋆[𝕜] StrongDual 𝕜 E :=
  InnerProductSpace.toDual 𝕜 E

/-- The Riesz isomorphism is computed by the inner product: `toDual x` is the functional
`y ↦ inner 𝕜 x y` (mathlib `InnerProductSpace.toDual_apply_apply`). -/
theorem rieszDualEquiv_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [CompleteSpace E] {x y : E} : InnerProductSpace.toDual 𝕜 E x y = inner 𝕜 x y :=
  InnerProductSpace.toDual_apply_apply

/-- **Spectral theorem for compact self-adjoint operators.** A compact self-adjoint continuous
linear operator on a Hilbert space has eigenspaces with trivial orthogonal complement, i.e. they
span a dense subspace (mathlib
`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`). -/
theorem spectralTheorem_compact_selfAdjoint [CompleteSpace E] (T : E →L[𝕜] E)
    (hT : IsCompactOperator T) (hT' : T.IsSymmetric) :
    (⨆ μ, Module.End.eigenspace (T : Module.End 𝕜 E) μ)ᗮ = ⊥ :=
  T.orthogonalComplement_iSup_eigenspaces_eq_bot hT hT'
end hilbert
-- END: co4-hilbert

end RealAnalysis.FunctionalAnalysis



@[expose] public section

namespace RealAnalysis.FunctionalAnalysis

open scoped InnerProductSpace

universe u v w

/-!
# Functional analysis

This chapter companion states the canonical normed-space objects and exports the principal
functional-analytic theorems through Mathlib's standard structures. Results whose textbook
statements need additional analytic constructions are left untagged rather than weakened.
-/

section NormedSpaces

variable {𝕜 : Type u} [RCLike 𝕜]
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The closed unit ball of a normed space. -/
@[book_ref "co4-u4-def-norm"]
def closedUnitBall (E : Type*) [NormedAddCommGroup E] : Set E := Metric.closedBall 0 1

/-- Completeness is the additional structure making a normed space Banach. -/
@[book_ref "co4-u4-def-norm"]
def IsBanachSpace (𝕜 : Type*) [RCLike 𝕜] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] : Prop := CompleteSpace E

/-- In a normed additive group, the norm induces the translation-invariant metric. -/
@[book_ref "co4-u4-def-norm"]
theorem dist_eq_norm_sub (x y : E) : dist x y = ‖x - y‖ := by
  simpa using (dist_eq_norm x y)

/-- Continuous functions on the compact interval form a standard Banach space. -/
@[book_ref "co4-u4-ex-standard-banach"]
theorem continuousMap_Icc_isComplete :
    CompleteSpace (ContinuousMap (Set.Icc (0 : ℝ) 1) ℝ) := by
  infer_instance

/-- The textbook's global bound for a linear operator. -/
@[book_ref "co4-u4-def-bounded"]
def IsBoundedLinearMap (T : E →ₗ[𝕜] F) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖T x‖ ≤ C * ‖x‖

/-- A continuous linear map satisfies the defining operator-norm estimate. -/
@[book_ref "co4-u4-def-bounded"]
theorem operatorNorm_apply_bound (T : E →L[𝕜] F) (x : E) :
    ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x

/-- The operator norm is the least nonnegative global bound. -/
@[book_ref "co4-u4-def-bounded"]
theorem operatorNorm_le_iff (T : E →L[𝕜] F) (C : ℝ) (hC : 0 ≤ C) :
    ‖T‖ ≤ C ↔ ∀ x, ‖T x‖ ≤ C * ‖x‖ := by
  constructor
  · intro h x
    exact (T.le_opNorm x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg x))
  · exact T.opNorm_le_bound hC

/-- A linear map between normed spaces is bounded exactly when it is continuous. -/
@[book_ref "co4-u4-thm-bounded-cont"]
theorem linearMap_continuous_iff_bounded (T : E →ₗ[𝕜] F) :
    Continuous T ↔ IsBoundedLinearMap T := by
  constructor
  · intro hT
    let f : E →L[𝕜] F := ⟨T, hT⟩
    refine ⟨‖f‖, norm_nonneg f, ?_⟩
    intro x
    exact f.le_opNorm x
  · rintro ⟨C, hC, hT⟩
    exact (T.mkContinuous C hT).continuous

/-- Bounded operators into a Banach space form a Banach space in operator norm. -/
@[book_ref "co4-u4-thm-BXY"]
theorem continuousLinearMap_complete [CompleteSpace F] :
    CompleteSpace (E →L[𝕜] F) := by
  infer_instance

/-- Finite-dimensional Euclidean spaces give the standard finite-dimensional Hilbert examples. -/
@[book_ref "co4-u4-ex-hilbert-toy"]
theorem euclideanSpace_complete (n : ℕ) :
    CompleteSpace (EuclideanSpace 𝕜 (Fin n)) := by
  infer_instance

end NormedSpaces

section Hilbert

variable {𝕜 : Type u} [RCLike 𝕜]
variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- An inner product space is Hilbert precisely when it is complete. -/
@[book_ref "co4-u4-def-inner"]
def IsHilbertSpace (H : Type*) [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] : Prop :=
  CompleteSpace H

/-- Cauchy–Schwarz, its equality case, and the parallelogram identity. -/
@[book_ref "co4-u4-lem-cs"]
theorem cauchy_schwarz_and_parallelogram (x y : H) :
    ‖inner 𝕜 x y‖ ≤ ‖x‖ * ‖y‖ ∧
      (‖inner 𝕜 x y‖ = ‖x‖ * ‖y‖ ↔ x = 0 ∨ ∃ c : 𝕜, y = c • x) ∧
      ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  exact ⟨norm_inner_le_norm x y, (norm_inner_eq_norm_tfae 𝕜 x y).out 1 3,
    parallelogram_law_with_norm 𝕜 x y⟩

/-- Bessel's inequality, summability, and countable support of coefficients. -/
@[book_ref "co4-u4-thm-bessel"]
theorem bessel_inequality {ι : Type*} (v : ι → H) (hv : Orthonormal 𝕜 v) (x : H) :
    ({i | inner 𝕜 (v i) x ≠ 0}).Countable ∧
      Summable (fun i => ‖inner 𝕜 (v i) x‖ ^ 2) ∧
      (∑' i, ‖inner 𝕜 (v i) x‖ ^ 2 ≤ ‖x‖ ^ 2) := by
  have hs := hv.inner_products_summable x
  have hc := hs.countable_support
  refine ⟨?_, hs, hv.tsum_inner_products_le x⟩
  apply hc.mono
  intro i hi
  change inner 𝕜 (v i) x ≠ 0 at hi
  change ‖inner 𝕜 (v i) x‖ ^ 2 ≠ 0
  simpa using hi

/-- A Hilbert basis gives the convergent orthonormal expansion and Parseval's identity. -/
@[book_ref "co4-u4-thm-bessel"]
theorem hilbertBasis_expansion_and_parseval {ι : Type*} [CompleteSpace H]
    (b : HilbertBasis ι 𝕜 H) (x : H) :
    HasSum (fun i => b.repr x i • b i) x ∧
      (∑' i, ‖inner 𝕜 (b i) x‖ ^ 2 = ‖x‖ ^ 2) := by
  have hnorm : ‖b.repr x‖ = ‖x‖ := b.repr.norm_map x
  have hsum := lp.norm_rpow_eq_tsum
    (by norm_num : 0 < (2 : ENNReal).toReal) (b.repr x)
  have htwo : (2 : ENNReal).toReal = 2 := by norm_num
  rw [htwo] at hsum
  refine ⟨b.hasSum_repr x, ?_⟩
  rw [← hnorm]
  simpa only [← Real.rpow_natCast, Nat.cast_ofNat, b.repr_apply_apply] using hsum.symm

/-- Riesz representation as the canonical conjugate-linear isometric equivalence.
This is the inverse of Mathlib's `InnerProductSpace.toDual`. -/
@[book_ref "co4-u4-thm-riesz"]
noncomputable def rieszRepresentation [CompleteSpace H] : StrongDual 𝕜 H ≃ₗᵢ⋆[𝕜] H :=
  (InnerProductSpace.toDual 𝕜 H).symm

/-- Each continuous linear functional has a unique representing vector. -/
@[book_ref "co4-u4-thm-riesz"]
theorem riesz_representation_exists_unique [CompleteSpace H] (φ : StrongDual 𝕜 H) :
    ∃! y : H, ∀ x : H, (InnerProductSpace.toDual 𝕜 H y) x = φ x := by
  let e : H ≃ₗᵢ⋆[𝕜] StrongDual 𝕜 H := InnerProductSpace.toDual 𝕜 H
  refine ⟨e.symm φ, ?_, ?_⟩
  · intro x
    change (e (e.symm φ)) x = φ x
    rw [e.apply_symm_apply]
  · intro y hy
    apply e.injective
    ext x
    rw [e.apply_symm_apply]
    exact hy x

/-- Mathlib's continuous dual is the textbook continuous dual `B(X, 𝕜)`. -/
@[book_ref "co4-u4-def-dual"]
abbrev ContinuousDual (𝕜 : Type*) [RCLike 𝕜] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] := StrongDual 𝕜 E

/-- The algebraic dual consists of all linear functionals, without a continuity condition. -/
@[book_ref "co4-u4-def-dual"]
abbrev AlgebraicDual (𝕜 : Type*) [Semiring 𝕜] (E : Type*)
    [AddCommMonoid E] [Module 𝕜 E] := E →ₗ[𝕜] 𝕜

/-- The adjoint is characterized by the fundamental inner-product identity. -/
@[book_ref "co4-u4-def-adjoint"]
theorem adjoint_inner_identity [CompleteSpace H] (T : H →L[𝕜] H) (x y : H) :
    inner 𝕜 (T x) y = inner 𝕜 x (T.adjoint y) := by
  exact (T.adjoint_inner_right x y).symm

end Hilbert

section HahnBanach

variable {𝕜 : Type u} [RCLike 𝕜]
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Norm-preserving extensions of continuous linear functionals. -/
@[book_ref "co4-u4-cor-norming"]
theorem norm_preserving_extension (M : Subspace 𝕜 E) (f : StrongDual 𝕜 M) :
    ∃ F : StrongDual 𝕜 E, (∀ y : M, F y = f y) ∧ ‖F‖ = ‖f‖ :=
  exists_extension_norm_eq M f

/-- Every nonzero vector admits a norm-one functional attaining its norm. -/
@[book_ref "co4-u4-cor-norming"]
theorem exists_norming_functional (x : E) (hx : x ≠ 0) :
    ∃ F : StrongDual 𝕜 E, ‖F‖ = 1 ∧ F x = ‖x‖ :=
  exists_dual_vector 𝕜 x (norm_ne_zero_iff.mpr hx)

end HahnBanach

section BaireCategory

variable {X : Type u} [MetricSpace X]

/-- A set is nowhere dense when its closure has empty interior. -/
@[book_ref "co4-u4-def-meager"]
def IsNowhereDenseSet (s : Set X) : Prop := interior (closure s) = ∅

/-- A meagre set is a countable union of nowhere dense sets. -/
@[book_ref "co4-u4-def-meager"]
def IsMeagreSet (s : Set X) : Prop :=
  ∃ A : ℕ → Set X, s = ⋃ n, A n ∧ ∀ n, IsNowhereDenseSet (A n)

/-- In a complete metric space, every countable intersection of open dense sets is dense. -/
@[book_ref "co4-u4-thm-baire"]
theorem baire_complete_metric_space [CompleteSpace X] {U : ℕ → Set X}
    (hopen : ∀ n, IsOpen (U n)) (hdense : ∀ n, Dense (U n)) : Dense (⋂ n, U n) := by
  exact dense_iInter_of_isOpen_nat hopen hdense

end BaireCategory

section BanachPrinciples

variable {𝕜 : Type u} [RCLike 𝕜]
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
variable {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Pointwise bounded families of bounded linear maps on a Banach space are uniformly bounded. -/
@[book_ref "co4-u4-thm-ubp"]
theorem uniform_boundedness_principle {ι : Type*} (T : ι → E →L[𝕜] F)
    (hT : ∀ x, ∃ C : ℝ, ∀ i, ‖T i x‖ ≤ C) : ∃ C : ℝ, ∀ i, ‖T i‖ ≤ C := by
  exact banach_steinhaus hT

/-- A surjective bounded linear map between Banach spaces is open. -/
@[book_ref "co4-u4-thm-omt"]
theorem open_mapping_theorem [CompleteSpace F] (T : E →L[𝕜] F)
    (hT : Function.Surjective T) : IsOpenMap T :=
  T.isOpenMap hT

/-- The inverse mapping and closed graph theorems for Banach spaces. -/
@[book_ref "co4-u4-cor-inverse-closed"]
theorem inverse_mapping_and_closed_graph
    [CompleteSpace F] (T : E →L[𝕜] F) (hT : Function.Bijective T)
    (S : E →ₗ[𝕜] F) (hS : IsClosed (S.graph : Set (E × F))) :
    (∃ e : E ≃L[𝕜] F, (e : E → F) = T) ∧ IsBoundedLinearMap S := by
  let e : E ≃ₗ[𝕜] F := LinearEquiv.ofBijective T.toLinearMap hT
  have he : Continuous e := T.continuous
  refine ⟨⟨e.toContinuousLinearEquivOfContinuous he, rfl⟩, ?_⟩
  exact (linearMap_continuous_iff_bounded S).mp (S.continuous_of_isClosed_graph hS)

end BanachPrinciples

section OperatorTheory

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Type w} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The compact-operator condition is compactness of the closure of the image of the unit ball. -/
@[book_ref "co4-u4-def-compact"]
theorem compact_operator_iff_compact_closed_unit_ball_image (T : E →L[ℂ] F) :
    IsCompactOperator T ↔ IsCompact (closure (T.toLinearMap '' Metric.closedBall 0 1)) := by
  exact isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one

/-- The spectrum of a bounded operator, using Mathlib's Banach-algebra spectrum. -/
@[book_ref "co4-u4-def-spectrum"]
def operatorSpectrum [CompleteSpace E] (T : E →L[ℂ] E) : Set ℂ := spectrum ℂ T

/-- The resolvent set of a bounded operator. -/
@[book_ref "co4-u4-def-spectrum"]
def operatorResolventSet [CompleteSpace E] (T : E →L[ℂ] E) : Set ℂ := resolventSet ℂ T

/-- The inverse of `λ I - T` at a scalar in the resolvent set. -/
@[book_ref "co4-u4-def-spectrum"]
noncomputable def operatorResolvent [CompleteSpace E] (T : E →L[ℂ] E)
    (z : operatorResolventSet T) : E →L[ℂ] E := resolvent T z.val

/-- The spectral radius of a bounded operator. -/
@[book_ref "co4-u4-def-spectrum"]
noncomputable def operatorSpectralRadius [CompleteSpace E] (T : E →L[ℂ] E) : ENNReal :=
  spectralRadius ℂ T

end OperatorTheory

section FiniteDimensional

variable {𝕜 : Type u} [RCLike 𝕜]
variable {V : Type v} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
variable {W : Type w} [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]

/-- In finite dimension, linear equivalences between normed copies are homeomorphisms;
finite-dimensional spaces are complete and their finite-dimensional subspaces are closed. -/
@[book_ref "co4-u4-prop-finite-dim"]
theorem finite_dimensional_normed_space_properties (e : V ≃ₗ[𝕜] W) :
    Continuous e ∧ Continuous e.symm ∧
      Nonempty (CompleteSpace V) ∧ Nonempty (CompleteSpace W) ∧
      (∀ M : Submodule 𝕜 V, FiniteDimensional 𝕜 M → IsClosed (M : Set V)) ∧
      (∀ M : Submodule 𝕜 W, FiniteDimensional 𝕜 M → IsClosed (M : Set W)) := by
  refine ⟨e.continuous_of_finiteDimensional, e.symm.continuous_of_finiteDimensional,
    ⟨FiniteDimensional.complete 𝕜 V⟩, ⟨FiniteDimensional.complete 𝕜 W⟩, ?_, ?_⟩
  · intro M hM
    exact @Submodule.closed_of_finiteDimensional 𝕜 V _ _ _ _ _ _ _ _ M hM
  · intro M hM
    exact @Submodule.closed_of_finiteDimensional 𝕜 W _ _ _ _ _ _ _ _ M hM

end FiniteDimensional

section AnalyticHahnBanach

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- The real analytic Hahn–Banach theorem for a sublinear majorant. -/
@[book_ref "co4-u4-thm-hb"]
theorem hahn_banach_sublinear_majorant (f : V →ₗ.[ℝ] ℝ) (p : V → ℝ)
    (hp_smul : ∀ c : ℝ, 0 < c → ∀ x, p (c • x) = c * p x)
    (hp_add : ∀ x y, p (x + y) ≤ p x + p y)
    (hf : ∀ x : f.domain, f x ≤ p x) :
    ∃ F : V →ₗ[ℝ] ℝ, (∀ x : f.domain, F x = f x) ∧ ∀ x, F x ≤ p x :=
  exists_extension_of_le_sublinear f p hp_smul hp_add hf

end AnalyticHahnBanach

end RealAnalysis.FunctionalAnalysis

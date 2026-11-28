module

public import Mathlib
public meta import WebMeta

@[expose] public section
namespace RealAnalysis.GelfandDuality

open scoped ComplexOrder InnerProductSpace

/-- The unital C⋆-algebra structure used by the chapter. -/
@[book_ref "p6-gel-def-cstar"]
abbrev UnitalCStarAlgebra (A : Type*) := CStarAlgebra A

/-- Self-adjoint elements, bundled from Mathlib's predicate. -/
@[book_ref "p6-gel-def-cstar"]
abbrev SelfAdjointElements (A : Type*) [Star A] := {a : A // IsSelfAdjoint a}

/-- Unitaries, bundled from Mathlib's standard unitary submonoid. -/
@[book_ref "p6-gel-def-cstar"]
abbrev UnitaryElements (A : Type*) [Monoid A] [StarMul A] := {u : A // u ∈ unitary A}

/-- Normal elements with respect to the involution. -/
@[book_ref "p6-gel-def-cstar"]
abbrev StarNormalElements (A : Type*) [Mul A] [StarMul A] := {a : A // IsStarNormal a}

/-- The complex spectrum in a unital C⋆-algebra. -/
@[book_ref "p6-gel-def-cstar"]
abbrev cstarSpectrum {A : Type*} [CStarAlgebra A] (a : A) : Set ℂ := spectrum ℂ a

/-- For a normal element, the spectral radius is its nonnegative norm. -/
@[book_ref "p6-gel-def-cstar"]
theorem starNormal_spectralRadius_identity {A : Type*} [CStarAlgebra A] (a : A)
    [IsStarNormal a] : spectralRadius ℂ a = ↑‖a‖₊ :=
  IsStarNormal.spectralRadius_eq_nnnorm a

/-- The same spectral-radius identity for self-adjoint elements. -/
@[book_ref "p6-gel-def-cstar"]
theorem selfAdjoint_spectralRadius_identity {A : Type*} [CStarAlgebra A] {a : A}
    (ha : IsSelfAdjoint a) : spectralRadius ℂ a = ↑‖a‖₊ :=
  ha.spectralRadius_eq_nnnorm

/-- The compact Hausdorff space of complex characters of a commutative C⋆-algebra. -/
@[book_ref "p6-gel-def-spectrum"]
abbrev CharacterSpace (A : Type*) [CommCStarAlgebra A] := WeakDual.characterSpace ℂ A

/-- The Gelfand transform, as Mathlib's algebra homomorphism into continuous functions. -/
@[book_ref "p6-gel-def-spectrum"]
noncomputable abbrev gelfandTransform (A : Type*) [CommCStarAlgebra A] :=
  WeakDual.gelfandTransform ℂ A

/-- Compactness of the character space. -/
@[book_ref "p6-gel-prop-spectrum-comphaus"]
theorem characterSpace_isCompact {A : Type*} [CommCStarAlgebra A] :
    IsCompact (Set.univ : Set (CharacterSpace A)) :=
  isCompact_univ

/-- Hausdorffness of the character space. -/
@[book_ref "p6-gel-prop-spectrum-comphaus"]
theorem characterSpace_isT2 {A : Type*} [CommCStarAlgebra A] :
    T2Space (CharacterSpace A) :=
  inferInstance

/-- Evaluation at an element is continuous on the character space. -/
@[book_ref "p6-gel-prop-spectrum-comphaus"]
theorem character_eval_continuous {A : Type*} [CommCStarAlgebra A] (a : A) :
    Continuous (fun χ : CharacterSpace A => χ a) := by
  exact (gelfandTransform A a).continuous

/-- Every character is contractive. -/
@[book_ref "p6-gel-prop-spectrum-comphaus"]
theorem character_norm_apply_le {A : Type*} [CommCStarAlgebra A]
    (χ : CharacterSpace A) (a : A) : ‖χ a‖ ≤ ‖a‖ :=
  NonUnitalStarAlgHom.norm_apply_le χ a

/-- Each character preserves the involution. -/
@[book_ref "p6-gel-prop-spectrum-comphaus"]
theorem character_map_star {A : Type*} [CommCStarAlgebra A]
    (χ : CharacterSpace A) (a : A) : χ (star a) = star (χ a) :=
  map_star χ a

/-- The values of all characters on `a` are exactly its complex spectrum. -/
@[book_ref "p6-gel-prop-spectrum-comphaus"]
theorem character_eval_range_eq_spectrum {A : Type*} [CommCStarAlgebra A] (a : A) :
    Set.range (fun χ : CharacterSpace A => χ a) = spectrum ℂ a := by
  ext z
  exact WeakDual.CharacterSpace.mem_spectrum_iff_exists.symm

/-- The Gelfand transform preserves the involution. -/
@[book_ref "p6-gel-prop-spectrum-comphaus"]
theorem gelfandTransform_map_star {A : Type*} [CommCStarAlgebra A] (a : A) :
    gelfandTransform A (star a) = star (gelfandTransform A a) := by
  exact _root_.gelfandTransform_map_star a

/-- The commutative Gelfand–Naimark *-isomorphism. -/
@[book_ref "p6-gel-thm-commutative-gn"]
noncomputable abbrev gelfandStarAlgEquiv (A : Type*) [CommCStarAlgebra A] :=
  _root_.gelfandStarTransform A

/-- The Gelfand transform is isometric, hence preserves the norm. -/
@[book_ref "p6-gel-thm-commutative-gn"]
theorem gelfandTransform_isometry {A : Type*} [CommCStarAlgebra A] :
    Isometry (gelfandTransform A) := by
  simpa [gelfandTransform] using (_root_.gelfandTransform_isometry A)

/-- The isometric Gelfand transform preserves norms. -/
@[book_ref "p6-gel-thm-commutative-gn"]
theorem gelfandTransform_norm_eq {A : Type*} [CommCStarAlgebra A] (a : A) :
    ‖gelfandTransform A a‖ = ‖a‖ := by
  simpa [gelfandTransform] using (_root_.gelfandTransform_isometry A).dist_eq a 0

/-- Evaluation identifies a compact Hausdorff space with the character space of its function algebra. -/
@[book_ref "p6-gel-thm-duality-equiv"]
noncomputable abbrev homeomorphEval (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    X ≃ₜ CharacterSpace C(X, ℂ) :=
  WeakDual.CharacterSpace.homeoEval X ℂ

/-- The normal continuous functional calculus available in every C⋆-algebra. -/
@[book_ref "p6-gel-cor-cfc"]
abbrev normalContinuousFunctionalCalculus (A : Type*) [CStarAlgebra A] :=
  ContinuousFunctionalCalculus ℂ A IsStarNormal

/-- The continuous functional calculus as a star-algebra homomorphism. -/
@[book_ref "p6-gel-cor-cfc"]
noncomputable abbrev normalCfcHom {A : Type*} [CStarAlgebra A] {a : A}
    (ha : IsStarNormal a) : C(spectrum ℂ a, ℂ) →⋆ₐ[ℂ] A :=
  cfcHom (p := IsStarNormal) ha

/-- Spectral mapping for `cfc` on a normal element. -/
@[book_ref "p6-gel-cor-cfc"]
theorem spectrum_cfc {A : Type*} [CStarAlgebra A] {a : A} [IsStarNormal a]
    (f : ℂ → ℂ) (hf : ContinuousOn f (spectrum ℂ a)) :
    spectrum ℂ (cfc f a) = f '' spectrum ℂ a :=
  cfc_map_spectrum f a (hf := hf)

/-- Spectral mapping for the bundled `cfcHom`. -/
@[book_ref "p6-gel-cor-cfc"]
theorem spectrum_normalCfcHom {A : Type*} [CStarAlgebra A] {a : A}
    (ha : IsStarNormal a) (f : C(spectrum ℂ a, ℂ)) :
    spectrum ℂ (normalCfcHom ha f) = Set.range f :=
  cfcHom_map_spectrum (p := IsStarNormal) ha f

/-- The GNS representation of a positive functional on a unital C⋆-algebra. -/
@[book_ref "p6-gel-thm-gns"]
noncomputable abbrev gnsRepresentation {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ) :=
  PositiveLinearMap.gnsStarAlgHom f

/-- The vector represented by the algebra unit in the GNS completion. -/
@[book_ref "p6-gel-thm-gns"]
noncomputable abbrev gnsCyclicVector {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ) : PositiveLinearMap.GNS f :=
  (f.toPreGNS 1 : PositiveLinearMap.GNS f)

/-- Acting on the GNS vector gives the completion of the corresponding pre-GNS vector. -/
@[book_ref "p6-gel-thm-gns"]
theorem gnsRepresentation_on_cyclicVector {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ) (a : A) :
    gnsRepresentation f a (gnsCyclicVector f) = (f.toPreGNS a : PositiveLinearMap.GNS f) := by
  simp [gnsRepresentation, gnsCyclicVector, PositiveLinearMap.gnsStarAlgHom,
    PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe, PositiveLinearMap.leftMulMapPreGNS]

/-- The GNS vector reproduces the positive functional as a matrix coefficient. -/
@[book_ref "p6-gel-thm-gns"]
theorem gnsRepresentation_reproduces {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ) (a : A) :
    ⟪gnsCyclicVector f, gnsRepresentation f a (gnsCyclicVector f)⟫_ℂ = f a := by
  simp [gnsRepresentation, gnsCyclicVector, PositiveLinearMap.gnsStarAlgHom,
    PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe, PositiveLinearMap.preGNS_inner_def,
    PositiveLinearMap.leftMulMapPreGNS]

/-- A normalized positive functional gives a unit GNS vector. -/
@[book_ref "p6-gel-thm-gns"]
theorem gnsCyclicVector_norm_eq_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ) (hf : f 1 = 1) :
    ‖gnsCyclicVector f‖ = 1 := by
  simp [gnsCyclicVector, PositiveLinearMap.preGNS_norm_def,
    PositiveLinearMap.ofPreGNS_toPreGNS, hf]

/-- The orbit of the GNS vector is dense, so this representation is cyclic. -/
@[book_ref "p6-gel-thm-gns"]
theorem gnsCyclicVector_orbit_dense {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ) :
    Dense (Set.range fun a : A => gnsRepresentation f a (gnsCyclicVector f)) := by
  have hd : Dense (Set.range fun b : PositiveLinearMap.PreGNS f =>
      (b : PositiveLinearMap.GNS f)) := UniformSpace.Completion.denseRange_coe
  apply Dense.mono ?_ hd
  rintro x ⟨b, rfl⟩
  refine ⟨f.ofPreGNS b, ?_⟩
  simp [gnsRepresentation, gnsCyclicVector, PositiveLinearMap.gnsStarAlgHom,
    PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe, PositiveLinearMap.leftMulMapPreGNS]

/-- The unique positive square root furnished by the real continuous functional calculus. -/
@[book_ref "p6-gel-exer-sqrt"]
theorem cfc_sqrt_existsUnique {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (a : A) (ha : 0 ≤ a) : ∃! b : A, 0 ≤ b ∧ b * b = a := by
  refine ⟨CFC.sqrt a, ⟨CFC.sqrt_nonneg a, CFC.sqrt_mul_sqrt_self a ha⟩, ?_⟩
  intro b hb
  exact (CFC.sqrt_eq_iff a b ha hb.1).2 hb.2 |>.symm

end RealAnalysis.GelfandDuality

module

public import Mathlib
public meta import WebMeta
public import RealAnalysis.FunctionalAnalysis
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension



@[expose] public section

namespace RealAnalysis.OperatorTheory

open scoped Topology ENNReal
open Filter

/-!
# General operator and spectral theory

This companion formalizes the operator-spectrum facts and definitions that have
exact counterparts in Mathlib. Spectral measures, unbounded adjoints, Stone's
theorem, and the full Atkinson/index-stability theorems are recorded as gaps
rather than represented by weaker propositions.
-/

section Spectrum

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
variable (T : X →L[ℂ] X)

/-- The spectrum of a bounded operator, with the textbook convention. -/
@[book_ref "co4-xc-def-spectrum"]
noncomputable def operatorSpectrum : Set ℂ := spectrum ℂ T

/-- The resolvent set is the complement of the operator spectrum. -/
@[book_ref "co4-xc-def-spectrum"]
noncomputable def operatorResolventSet : Set ℂ := resolventSet ℂ T

/-- The textbook resolvent `(T - z I)⁻¹` on the resolvent set; Mathlib's
resolvent uses the opposite sign, so this is its negative. -/
@[book_ref "co4-xc-def-spectrum"]
noncomputable def bookResolvent (z : operatorResolventSet T) : X →L[ℂ] X :=
  -resolvent T z.val

/-- The point spectrum consists of scalars for which `T - z I` is not injective. -/
@[book_ref "co4-xc-def-spectrum"]
def pointSpectrum : Set ℂ :=
  {z | ¬ Function.Injective (fun x : X => T x - z • x)}

/-- The continuous spectrum consists of scalars for which `T - z I` is
injective with dense, non-surjective range. -/
@[book_ref "co4-xc-def-spectrum"]
def continuousSpectrum : Set ℂ :=
  {z | Function.Injective (fun x : X => T x - z • x) ∧
    Dense (Set.range fun x : X => T x - z • x) ∧
    ¬ Function.Surjective (fun x : X => T x - z • x)}

/-- The residual spectrum consists of scalars for which `T - z I` is
injective with non-dense range. -/
@[book_ref "co4-xc-def-spectrum"]
def residualSpectrum : Set ℂ :=
  {z | Function.Injective (fun x : X => T x - z • x) ∧
    ¬ Dense (Set.range fun x : X => T x - z • x)}

/-- The resolvent is analytic on its resolvent set; the spectrum is compact,
nonempty, and contained in the closed operator-norm disk. -/
@[book_ref "co4-xc-thm-resolvent"]
theorem resolvent_properties [Nontrivial X] :
    IsOpen (resolventSet ℂ T) ∧
    DifferentiableOn ℂ (fun z : ℂ => -resolvent T z) (resolventSet ℂ T) ∧
    IsCompact (spectrum ℂ T) ∧
    (spectrum ℂ T).Nonempty ∧
    ∀ z ∈ spectrum ℂ T, ‖z‖ ≤ ‖T‖ := by
  refine ⟨spectrum.isOpen_resolventSet T, ?_, spectrum.isCompact T,
    spectrum.nonempty T, ?_⟩
  · intro z hz
    exact ((spectrum.hasDerivAt_resolvent_const_left hz).neg.differentiableAt).differentiableWithinAt
  · intro z hz
    exact spectrum.norm_le_norm_of_mem hz

/-- Gelfand's limit formula and the spectral supremum/maximum characterizations. -/
@[book_ref "co4-xc-thm-spectral-radius"]
theorem spectral_radius_formula [Nontrivial X] :
    Tendsto (fun n : ℕ => ENNReal.ofReal (‖T ^ n‖ ^ (1 / (n : ℝ)))) atTop
        (𝓝 (spectralRadius ℂ T)) ∧
    spectralRadius ℂ T = ⨆ z ∈ spectrum ℂ T, (‖z‖₊ : ℝ≥0∞) ∧
    ∃ z ∈ spectrum ℂ T, (‖z‖₊ : ℝ≥0∞) = spectralRadius ℂ T := by
  exact ⟨spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius T,
    spectralRadius_eq_of_unital T, spectrum.exists_nnnorm_eq_spectralRadius T⟩

end Spectrum

section ResolventIdentity

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable (T : X →L[ℂ] X)

/-- The resolvent identity with the book's convention `R_z = (T - z I)⁻¹`. -/
@[book_ref "co4-xc-exer-resolvent"]
theorem resolvent_identity {z w : ℂ}
    (hz : z ∈ resolventSet ℂ T) (hw : w ∈ resolventSet ℂ T) :
    (-resolvent T z) - (-resolvent T w) =
      (z - w) • ((-resolvent T z) * (-resolvent T w)) := by
  have hz' : (0 : ℂ) ∈ resolventSet ℂ (T - algebraMap ℂ (X →L[ℂ] X) z) := by
    change IsUnit (algebraMap ℂ (X →L[ℂ] X) 0 - (T - algebraMap ℂ _ z))
    change IsUnit (algebraMap ℂ (X →L[ℂ] X) z - T) at hz
    simpa [map_zero, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, add_comm, add_left_comm] using hz
  have hw' : (0 : ℂ) ∈ resolventSet ℂ (T - algebraMap ℂ (X →L[ℂ] X) w) := by
    change IsUnit (algebraMap ℂ (X →L[ℂ] X) 0 - (T - algebraMap ℂ _ w))
    change IsUnit (algebraMap ℂ (X →L[ℂ] X) w - T) at hw
    simpa [map_zero, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, add_comm, add_left_comm] using hw
  have h := spectrum.resolvent_sub_resolvent hz' hw'
  have hdiff : (T - algebraMap ℂ (X →L[ℂ] X) z) -
      (T - algebraMap ℂ (X →L[ℂ] X) w) = algebraMap ℂ (X →L[ℂ] X) (w - z) := by
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [sub_smul]
    abel
  have h' : resolvent T z - resolvent T w =
      resolvent T z * ((T - algebraMap ℂ (X →L[ℂ] X) z) -
        (T - algebraMap ℂ (X →L[ℂ] X) w)) * resolvent T w := by
    simpa [resolvent, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg, add_comm, add_left_comm,
      add_assoc] using h
  calc
    (-resolvent T z) - (-resolvent T w) = -(resolvent T z - resolvent T w) := by abel
    _ = -(resolvent T z * ((T - algebraMap ℂ (X →L[ℂ] X) z) -
        (T - algebraMap ℂ (X →L[ℂ] X) w)) * resolvent T w) := by rw [h']
    _ = (z - w) • ((-resolvent T z) * (-resolvent T w)) := by
      rw [hdiff, Algebra.algebraMap_eq_smul_one]
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
      simp
      have hzw : w - z = -(z - w) := by ring
      rw [hzw, neg_smul, neg_neg]

end ResolventIdentity

section UnboundedOperators

/-- A linear operator whose domain is a linear subspace of a complex inner
product space. -/
@[book_ref "co4-xc-def-unbounded"]
structure UnboundedOperator (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] where
  domain : Submodule ℂ H
  action : domain →ₗ[ℂ] H

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An unbounded operator is densely defined when its domain is dense. -/
@[book_ref "co4-xc-def-unbounded"]
def UnboundedOperator.IsDenselyDefined (T : UnboundedOperator H) : Prop :=
  Dense (T.domain : Set H)

/-- The graph of an unbounded operator, viewed as a subset of `H × H`. -/
def UnboundedOperator.graph (T : UnboundedOperator H) : Set (H × H) :=
  Set.range fun x : T.domain => ((x : H), T.action x)

/-- An unbounded operator is closed when its graph is closed. -/
@[book_ref "co4-xc-def-unbounded"]
def UnboundedOperator.IsClosedOperator (T : UnboundedOperator H) : Prop :=
  IsClosed T.graph

/-- Symmetry is the inner-product identity on the operator's domain. -/
@[book_ref "co4-xc-def-unbounded"]
def UnboundedOperator.IsSymmetric (T : UnboundedOperator H) : Prop :=
  ∀ x y : T.domain, inner ℂ (T.action x) (y : H) = inner ℂ (x : H) (T.action y)

end UnboundedOperators

section Fredholm

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The textbook Fredholm condition: finite-dimensional kernel, closed range,
and finite-dimensional cokernel. -/
@[book_ref "co4-xc-def-fredholm"]
def IsBookFredholm (T : X →L[ℂ] Y) : Prop :=
  FiniteDimensional ℂ T.ker ∧ IsClosed (T.range : Set Y) ∧
    FiniteDimensional ℂ (Y ⧸ T.range)

/-- The Fredholm index is the integer dimension of the kernel minus that of
the cokernel. -/
@[book_ref "co4-xc-def-fredholm"]
noncomputable def bookFredholmIndex (T : X →L[ℂ] Y)
    (_hT : IsBookFredholm T) : ℤ := T.toLinearMap.index

/-- The Fredholm index is the finite-dimensional kernel minus cokernel dimension. -/
@[book_ref "co4-xc-def-fredholm"]
theorem bookFredholmIndex_eq_finrank_sub (T : X →L[ℂ] Y)
    (hT : IsBookFredholm T) :
    bookFredholmIndex T hT =
      (Module.finrank ℂ T.ker : ℤ) - Module.finrank ℂ (Y ⧸ T.range) := by
  exact LinearMap.index_eq_finrank_sub

set_option linter.style.haveILetI false
/-- The Fredholm index is additive under composition, as in the index theorem. -/
@[book_ref "co4-xc-thm-index"]
theorem bookFredholmIndex_comp {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℂ Z] (S : Y →L[ℂ] Z) (T : X →L[ℂ] Y)
    (hS : IsBookFredholm S) (hT : IsBookFredholm T)
    (_hST : IsBookFredholm (S.comp T)) :
    bookFredholmIndex (S.comp T) _hST = bookFredholmIndex S hS + bookFredholmIndex T hT := by
  haveI : FiniteDimensional ℂ S.ker := hS.1
  haveI : FiniteDimensional ℂ (Z ⧸ S.range) := hS.2.2
  haveI : FiniteDimensional ℂ T.ker := hT.1
  haveI : FiniteDimensional ℂ (Y ⧸ T.range) := hT.2.2
  have hindex := LinearMap.index_comp S.toLinearMap T.toLinearMap
  change (S.toLinearMap ∘ₗ T.toLinearMap).index =
    S.toLinearMap.index + T.toLinearMap.index
  exact hindex
set_option linter.style.haveILetI true

end Fredholm

section CompactSpectrum

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Every nonzero spectral value of a compact operator is an eigenvalue. -/
@[book_ref "co4-xc-exer-compact"]
theorem compact_nonzero_spectral_value_is_eigenvalue
    (T : X →L[ℂ] X) (hT : IsCompactOperator T) {z : ℂ} (hz : z ≠ 0)
    (hzSpec : z ∈ spectrum ℂ T) : Module.End.HasEigenvalue (T : Module.End ℂ X) z := by
  exact (hT.hasEigenvalue_iff_mem_spectrum hz).2 hzSpec

end CompactSpectrum

section CompactSpectrumZero

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A compact operator on an infinite-dimensional Banach space has zero in its spectrum. -/
@[book_ref "co4-xc-exer-compact"]
theorem compact_operator_zero_in_spectrum
    (T : X →L[ℂ] X) (hT : IsCompactOperator T)
    (hX : ¬ FiniteDimensional ℂ X) : (0 : ℂ) ∈ spectrum ℂ T := by
  by_contra hz
  have hunit : IsUnit T := spectrum.isUnit_of_zero_notMem ℂ hz
  have hmul : T * (↑(hunit.unit⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) = 1 := by
    simpa only [hunit.unit_spec] using hunit.unit.mul_inv
  have hid : IsCompactOperator (id : X → X) := by
    convert hT.comp_clm (↑(hunit.unit⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) using 1
    funext x
    have hx : T ((↑(hunit.unit⁻¹ : (X →L[ℂ] X)ˣ) : X →L[ℂ] X) x) = x := by
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using
        congrArg (fun f : X →L[ℂ] X => f x) hmul
    exact hx.symm
  exact hX (isCompactOperator_id_iff_finiteDimensional.mp hid)

end CompactSpectrumZero

end RealAnalysis.OperatorTheory

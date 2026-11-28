module

public import Mathlib
public meta import WebMeta

@[expose] public section
namespace ComplexHarmonicAnalysis.AbstractHarmonicAnalysis

open MeasureTheory
open scoped BigOperators ComplexConjugate FourierTransform Convolution

noncomputable section

/-- The algebraic Pontryagin dual of a finite additive group, with complex values. -/
@[book_ref "p7-aha-def-lca-dual"]
abbrev FinitePontryaginDual (G : Type*) [AddCommGroup G] := AddChar G ℂ

/-- Continuous multiplicative characters with values in the complex unit circle. -/
@[book_ref "p7-aha-def-lca-dual"]
abbrev ContinuousPontryaginDual (G : Type*) [Group G] [TopologicalSpace G] := G →ₜ* Circle

/-- Continuous characters of an additive topological group, viewed as homomorphisms from `Multiplicative G`. -/
@[book_ref "p7-aha-def-lca-dual"]
abbrev ContinuousAdditivePontryaginDual (G : Type*) [AddGroup G] [TopologicalSpace G] :=
  Multiplicative G →ₜ* Circle

/-- A chosen Haar measure on a locally compact topological group. -/
@[book_ref "p7-aha-def-lca-dual"]
noncomputable abbrev haarMeasure (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] : Measure G :=
  MeasureTheory.Measure.haar

/-- Mathlib's chosen Haar measure satisfies the Haar invariance and positivity axioms. -/
@[book_ref "p7-aha-def-lca-dual"]
theorem haarMeasure_isHaarMeasure (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] :
    MeasureTheory.Measure.IsHaarMeasure (haarMeasure G) := by
  infer_instance

/-- Uniqueness of Haar measure up to a scalar in a second-countable locally compact group. -/
@[book_ref "p7-aha-def-lca-dual"]
theorem isHaarMeasure_eq_smul {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
    [SecondCountableTopology G] (μ' μ : Measure G)
    [MeasureTheory.Measure.IsHaarMeasure μ] [MeasureTheory.Measure.IsHaarMeasure μ'] :
    μ' = MeasureTheory.Measure.haarScalarFactor μ' μ • μ :=
  MeasureTheory.Measure.isMulLeftInvariant_eq_smul μ' μ

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The finite Fourier transform, with the counting-measure normalization. -/
@[book_ref "p7-aha-def-fourier-lca"]
def fourierTransform (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  ∑ x : G, f x * star (χ x)

/-- Convolution on a finite additive group. -/
@[book_ref "p7-aha-def-fourier-lca"]
def conv (f g : G → ℂ) (x : G) : ℂ :=
  ∑ y : G, f y * g (x - y)

/-- Translation by `a`, in the convention `(translate a f) x = f (x - a)`. -/
@[book_ref "p7-aha-def-fourier-lca"]
def translate (a : G) (f : G → ℂ) : G → ℂ :=
  fun x ↦ f (x - a)

/-- Character orthogonality on a finite additive group. -/
@[book_ref "p7-aha-prop-finite-pontryagin"]
theorem character_orthogonality (χ : AddChar G ℂ) :
    ∑ x : G, χ x = if χ = 0 then (Fintype.card G : ℂ) else 0 := by
  classical
  exact AddChar.sum_eq_ite χ

/-- Dual character orthogonality on a finite additive group. -/
@[book_ref "p7-aha-prop-finite-pontryagin"]
theorem dual_character_orthogonality [DecidableEq G] (x : G) :
    ∑ χ : AddChar G ℂ, χ x = if x = 0 then (Fintype.card G : ℂ) else 0 := by
  classical
  exact AddChar.sum_apply_eq_ite x

/-- The complex-valued character group has the same cardinality as the finite group. -/
@[book_ref "p7-aha-prop-finite-pontryagin"]
theorem dual_cardinality : Fintype.card (AddChar G ℂ) = Fintype.card G :=
  AddChar.card_eq

/-- The canonical evaluation isomorphism from a finite group to its double dual. -/
@[book_ref "p7-aha-prop-finite-pontryagin"]
def evaluationEquiv : G ≃+ AddChar (AddChar G ℂ) ℂ :=
  AddChar.doubleDualEquiv

/-- Evaluation at `x` is the character in the double dual associated to `x`. -/
@[book_ref "p7-aha-prop-finite-pontryagin"]
theorem evaluationEquiv_apply (x : G) (χ : AddChar G ℂ) : evaluationEquiv x χ = χ x := rfl

theorem character_star_apply (χ : AddChar G ℂ) (x : G) : star (χ x) = χ (-x) := by
  simpa using (AddChar.map_neg_eq_conj χ x).symm

/-- Fourier inversion for a finite additive group with counting measure. -/
@[book_ref "p7-aha-prop-finite-pontryagin"]
theorem fourier_inversion (f : G → ℂ) (x : G) :
    f x = (Fintype.card G : ℂ)⁻¹ *
      ∑ χ : AddChar G ℂ, fourierTransform f χ * χ x := by
  classical
  have hsum : ∑ χ : AddChar G ℂ, fourierTransform f χ * χ x =
      (Fintype.card G : ℂ) * f x := by
    simp only [fourierTransform]
    calc
      (∑ χ : AddChar G ℂ, (∑ y : G, f y * star (χ y)) * χ x) =
          ∑ χ : AddChar G ℂ, ∑ y : G, f y * star (χ y) * χ x := by
            apply Fintype.sum_congr
            intro χ
            rw [Finset.sum_mul]
      _ = ∑ y : G, ∑ χ : AddChar G ℂ, f y * star (χ y) * χ x := by
            rw [Finset.sum_comm]
      _ = ∑ y : G, ∑ χ : AddChar G ℂ, f y * χ (x - y) := by
            apply Fintype.sum_congr
            intro y
            apply Fintype.sum_congr
            intro χ
            calc
              f y * star (χ y) * χ x = f y * (χ (-y) * χ x) := by
                rw [character_star_apply]
                ring
              _ = f y * χ (-y + x) := by rw [← AddChar.map_add_eq_mul]
              _ = f y * χ (x - y) := by congr 2; abel
      _ = ∑ y : G, f y * ∑ χ : AddChar G ℂ, χ (x - y) := by
            apply Fintype.sum_congr
            intro y
            rw [← Finset.mul_sum]
      _ = (Fintype.card G : ℂ) * f x := by
            simp [dual_character_orthogonality, mul_comm, sub_eq_zero]
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    f x = (Fintype.card G : ℂ)⁻¹ * ((Fintype.card G : ℂ) * f x) := by field_simp
    _ = (Fintype.card G : ℂ)⁻¹ *
        ∑ χ : AddChar G ℂ, fourierTransform f χ * χ x := by rw [hsum]

/-- Parseval's identity for the finite Fourier transform. -/
@[book_ref "p7-aha-prop-finite-pontryagin"]
theorem parseval (f : G → ℂ) :
    ∑ x : G, ‖f x‖ ^ 2 = (Fintype.card G : ℝ)⁻¹ *
      ∑ χ : AddChar G ℂ, ‖fourierTransform f χ‖ ^ 2 := by
  classical
  have hcomplex :
      (∑ χ : AddChar G ℂ, (Complex.normSq (fourierTransform f χ) : ℂ)) =
        (Fintype.card G : ℂ) * ∑ x : G, (Complex.normSq (f x) : ℂ) := by
    calc
      (∑ χ : AddChar G ℂ, (Complex.normSq (fourierTransform f χ) : ℂ)) =
          ∑ χ : AddChar G ℂ, conj (fourierTransform f χ) * fourierTransform f χ := by
            apply Fintype.sum_congr
            intro χ
            exact Complex.normSq_eq_conj_mul_self
      _ = ∑ χ : AddChar G ℂ,
          (∑ x : G, conj (f x) * χ x) *
            (∑ y : G, f y * star (χ y)) := by
            apply Fintype.sum_congr
            intro χ
            simp [fourierTransform, map_sum, map_mul]
      _ = ∑ χ : AddChar G ℂ, ∑ x : G, ∑ y : G,
          (conj (f x) * χ x) * (f y * star (χ y)) := by
            apply Fintype.sum_congr
            intro χ
            rw [Fintype.sum_mul_sum]
      _ = ∑ x : G, ∑ χ : AddChar G ℂ, ∑ y : G,
          (conj (f x) * χ x) * (f y * star (χ y)) := by
            rw [Finset.sum_comm]
      _ = ∑ x : G, ∑ y : G, ∑ χ : AddChar G ℂ,
          (conj (f x) * χ x) * (f y * star (χ y)) := by
            apply Fintype.sum_congr
            intro x
            rw [Finset.sum_comm]
      _ = ∑ x : G, ∑ y : G, (conj (f x) * f y) *
          ∑ χ : AddChar G ℂ, χ (x - y) := by
            apply Fintype.sum_congr
            intro x
            apply Fintype.sum_congr
            intro y
            calc
              (∑ χ : AddChar G ℂ, (conj (f x) * χ x) * (f y * star (χ y))) =
                  ∑ χ : AddChar G ℂ, (conj (f x) * f y) * (χ x * star (χ y)) := by
                    apply Fintype.sum_congr
                    intro χ
                    ring
              _ = ∑ χ : AddChar G ℂ, (conj (f x) * f y) * χ (x - y) := by
                    apply Fintype.sum_congr
                    intro χ
                    rw [character_star_apply]
                    rw [← AddChar.map_add_eq_mul]
                    congr 2; abel
              _ = (conj (f x) * f y) *
                  ∑ χ : AddChar G ℂ, χ (x - y) := by
                    rw [← Finset.mul_sum]
      _ = (Fintype.card G : ℂ) * ∑ x : G, (Complex.normSq (f x) : ℂ) := by
            simp [dual_character_orthogonality, sub_eq_zero, Complex.normSq_eq_conj_mul_self]
            rw [Finset.mul_sum]
            apply Fintype.sum_congr
            intro x
            ring
  have hreal :
      ∑ χ : AddChar G ℂ, Complex.normSq (fourierTransform f χ) =
        (Fintype.card G : ℝ) * ∑ x : G, Complex.normSq (f x) := by
    exact_mod_cast hcomplex
  have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hreal_norm :
      ∑ χ : AddChar G ℂ, ‖fourierTransform f χ‖ ^ 2 =
        (Fintype.card G : ℝ) * ∑ x : G, ‖f x‖ ^ 2 := by
    simpa only [← Complex.normSq_eq_norm_sq] using hreal
  calc
    ∑ x : G, ‖f x‖ ^ 2 = (Fintype.card G : ℝ)⁻¹ *
        ((Fintype.card G : ℝ) * ∑ x : G, ‖f x‖ ^ 2) := by field_simp [hcard]
    _ = (Fintype.card G : ℝ)⁻¹ *
        ∑ χ : AddChar G ℂ, ‖fourierTransform f χ‖ ^ 2 := by rw [← hreal_norm]

/-- Mathlib's Euclidean Fourier integral sends integrable convolution to pointwise products. -/
@[book_ref "p7-aha-thm-pontryagin"]
theorem real_fourier_convolution {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f g : V → ℂ) (hf : Integrable f) (hg : Integrable g) (ξ : V) :
    𝓕 (f ⋆[ContinuousLinearMap.mul ℂ ℂ] g) ξ = 𝓕 f ξ * 𝓕 g ξ :=
  Real.fourier_mul_convolution_eq hf hg ξ

/-- Mathlib's Euclidean `L²` Fourier transform is an isometry (Plancherel). -/
@[book_ref "p7-aha-thm-pontryagin"]
theorem real_plancherel {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    [BorelSpace V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (f : Lp (α := V) ℂ 2) : ‖𝓕 f‖ = ‖f‖ :=
  MeasureTheory.Lp.norm_fourier_eq f

/-- The standard real Fourier characters form a continuous family of characters. -/
@[book_ref "p7-aha-exer-r-t"]
theorem real_fourier_char_continuous : Continuous Real.fourierChar :=
  Real.continuous_fourierChar

/-- Mathlib's normalized Haar measure on `AddCircle T` has the Fourier-basis Parseval theorem. -/
@[book_ref "p7-aha-exer-r-t"]
theorem addCircle_fourier_parseval {T : ℝ} [Fact (0 < T)]
    (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) :
    ∑' i : ℤ, ‖_root_.fourierCoeff f i‖ ^ 2 =
      ∫ t : AddCircle T, ‖f t‖ ^ 2 ∂AddCircle.haarAddCircle :=
  _root_.tsum_sq_fourierCoeff f

/-- The finite Fourier transform turns convolution into pointwise multiplication. -/
@[book_ref "p7-aha-def-fourier-lca"]
theorem fourierTransform_conv (f g : G → ℂ) (χ : AddChar G ℂ) :
    fourierTransform (conv f g) χ = fourierTransform f χ * fourierTransform g χ := by
  classical
  simp only [fourierTransform, conv]
  conv_lhs => simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    (∑ y : G, ∑ x : G, f y * g (x - y) * star (χ x)) =
        ∑ y : G, ∑ z : G, f y * g z * star (χ (y + z)) := by
          apply Fintype.sum_congr
          intro y
          exact Fintype.sum_equiv (Equiv.addLeft (-y)) _ _ fun z ↦ by simp [sub_eq_add_neg, add_comm]
    _ = ∑ y : G, ∑ z : G, (f y * star (χ y)) * (g z * star (χ z)) := by
          apply Fintype.sum_congr
          intro y
          apply Fintype.sum_congr
          intro z
          rw [AddChar.map_add_eq_mul]
          simp only [star_mul]
          ring
    _ = (∑ y : G, f y * star (χ y)) * ∑ z : G, g z * star (χ z) := by
          exact (Fintype.sum_mul_sum (fun y : G ↦ f y * star (χ y))
            (fun z : G ↦ g z * star (χ z))).symm

/-- Translation modulates the finite Fourier transform by the conjugate character. -/
@[book_ref "p7-aha-def-fourier-lca"]
theorem fourierTransform_translate (a : G) (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierTransform (translate a f) χ = star (χ a) * fourierTransform f χ := by
  classical
  unfold fourierTransform translate
  calc
    (∑ x : G, f (x - a) * star (χ x)) =
        ∑ y : G, f ((a + y) - a) * star (χ (a + y)) := by
          exact Fintype.sum_equiv (Equiv.addLeft (-a)) _ _ fun y ↦ by simp [sub_eq_add_neg, add_comm]
    _ = ∑ y : G, star (χ a) * (f y * star (χ y)) := by
          apply Fintype.sum_congr
          intro y
          rw [AddChar.map_add_eq_mul]
          simp only [add_sub_cancel_left, star_mul]
          ring
    _ = star (χ a) * ∑ y : G, f y * star (χ y) := by rw [Finset.mul_sum]

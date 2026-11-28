module

public import Mathlib
public meta import WebMeta
public import ComplexHarmonicAnalysis.FourierTransform



@[expose] public section

namespace ComplexHarmonicAnalysis.SingularIntegrals

noncomputable section

open MeasureTheory
open scoped _root_.FourierTransform NNReal ENNReal

/- The positive-frequency multiplier is the projection onto functions supported on ξ > 0. -/
def positiveFrequencySet : Set ℝ := Set.Ioi 0

theorem positiveFrequencySetMeasurable : MeasurableSet positiveFrequencySet := by
  exact measurableSet_Ioi

def positiveFrequencyIndicator (f : Lp (α := ℝ) ℂ 2 volume) : Lp (α := ℝ) ℂ 2 volume :=
  MemLp.toLp (positiveFrequencySet.indicator (f : ℝ → ℂ))
    ((Lp.memLp f).indicator (positiveFrequencySetMeasurable.nullMeasurableSet))

def positiveFrequencyIndicatorLinear :
    Lp (α := ℝ) ℂ 2 volume →ₗ[ℂ] Lp (α := ℝ) ℂ 2 volume where
  toFun := positiveFrequencyIndicator
  map_add' f g := by
    unfold positiveFrequencyIndicator
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    filter_upwards [AEEqFun.coeFn_add f.val g.val] with x hfg
    by_cases hx : x ∈ positiveFrequencySet <;> simp [hx, hfg, Pi.add_apply]
  map_smul' c f := by
    unfold positiveFrequencyIndicator
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    filter_upwards [Lp.coeFn_smul c f] with x hsmul
    by_cases hx : x ∈ positiveFrequencySet
    · simpa [hx, Pi.smul_apply] using hsmul
    · simp [hx]

theorem positiveFrequencyIndicator_norm_le (f : Lp (α := ℝ) ℂ 2 volume) :
    ‖positiveFrequencyIndicator f‖ ≤ ‖f‖ := by
  dsimp [positiveFrequencyIndicator]
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_indicator_le (f : ℝ → ℂ) positiveFrequencySetMeasurable.nullMeasurableSet)

noncomputable def positiveFrequencyProjection :
    Lp (α := ℝ) ℂ 2 volume →L[ℂ] Lp (α := ℝ) ℂ 2 volume :=
  (LinearMap.mkContinuous positiveFrequencyIndicatorLinear 1 (by
    intro f
    change ‖positiveFrequencyIndicator f‖ ≤ 1 * ‖f‖
    rw [one_mul]
    exact positiveFrequencyIndicator_norm_le f))

/-- The Fourier multiplier with symbol `1_(0,∞)` on `L²(ℝ)`. -/
noncomputable def positiveFourierMultiplier :
    Lp (α := ℝ) ℂ 2 volume →L[ℂ] Lp (α := ℝ) ℂ 2 volume := by
  let F : Lp (α := ℝ) ℂ 2 volume ≃ₗᵢ[ℂ] Lp (α := ℝ) ℂ 2 volume :=
    ComplexHarmonicAnalysis.FourierTransform.fourierTransformL2 (V := ℝ)
  exact F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (positiveFrequencyProjection.comp F.toContinuousLinearEquiv.toContinuousLinearMap)

def positiveFrequencyTestSet : Set ℝ := Set.Icc 1 2

theorem positiveFrequencyTestSet_measurable : MeasurableSet positiveFrequencyTestSet := by
  simp [positiveFrequencyTestSet]

theorem positiveFrequencyTestSet_finite : volume positiveFrequencyTestSet ≠ ∞ := by
  simp [positiveFrequencyTestSet]

noncomputable def positiveFrequencyTest : Lp (α := ℝ) ℂ 2 volume :=
  indicatorConstLp (p := 2) (s := positiveFrequencyTestSet)
    positiveFrequencyTestSet_measurable positiveFrequencyTestSet_finite
    (1 : ℂ)

theorem positiveFrequencyProjection_norm_le (f : Lp (α := ℝ) ℂ 2 volume) :
    ‖positiveFrequencyProjection f‖ ≤ ‖f‖ := by
  change ‖positiveFrequencyIndicator f‖ ≤ ‖f‖
  exact positiveFrequencyIndicator_norm_le f

theorem positiveFrequencyTest_norm : ‖positiveFrequencyTest‖ = 1 := by
  rw [positiveFrequencyTest, norm_indicatorConstLp (by norm_num) (by norm_num)]
  norm_num [positiveFrequencyTestSet, MeasureTheory.measureReal_def, Real.volume_Icc, Real.one_rpow]

theorem positiveFrequencyProjection_fixes_test :
    positiveFrequencyProjection positiveFrequencyTest = positiveFrequencyTest := by
  change positiveFrequencyIndicator positiveFrequencyTest = positiveFrequencyTest
  dsimp [positiveFrequencyIndicator]
  apply Lp.ext
  filter_upwards [
    MemLp.coeFn_toLp
      ((Lp.memLp positiveFrequencyTest).indicator positiveFrequencySetMeasurable.nullMeasurableSet),
    (show (positiveFrequencyTest : ℝ → ℂ) =ᵐ[volume]
      positiveFrequencyTestSet.indicator (fun _ => (1 : ℂ)) by
        simpa [positiveFrequencyTest] using
          (indicatorConstLp_coeFn (p := 2) (s := positiveFrequencyTestSet)
            (hs := positiveFrequencyTestSet_measurable)
            (hμs := positiveFrequencyTestSet_finite) (c := (1 : ℂ))))
  ] with x hproject htest
  by_cases hx : x ∈ positiveFrequencyTestSet
  · have hxpos : x ∈ positiveFrequencySet := by
      change 0 < x
      exact lt_of_lt_of_le (by norm_num) hx.1
    rw [hproject]
    rw [Set.indicator_of_mem hxpos, htest]
  · rw [hproject]
    by_cases hxpos : x ∈ positiveFrequencySet
    · rw [Set.indicator_of_mem hxpos, htest]
    · rw [Set.indicator_of_notMem hxpos, htest]
      rw [Set.indicator_of_notMem hx]

@[book_ref "cha-ex-multiplier-norm"]
theorem positiveFourierMultiplier_operatorNorm : ‖positiveFourierMultiplier‖ = 1 := by
  apply le_antisymm
  · apply positiveFourierMultiplier.opNorm_le_bound (by norm_num)
    intro f
    rw [one_mul]
    let F : Lp (α := ℝ) ℂ 2 volume ≃ₗᵢ[ℂ] Lp (α := ℝ) ℂ 2 volume :=
      ComplexHarmonicAnalysis.FourierTransform.fourierTransformL2 (V := ℝ)
    change ‖F.symm (positiveFrequencyProjection (F f))‖ ≤ ‖f‖
    calc
      ‖F.symm (positiveFrequencyProjection (F f))‖
          = ‖positiveFrequencyProjection (F f)‖ := F.symm.norm_map _
      _ ≤ ‖F f‖ := positiveFrequencyProjection_norm_le _
      _ = ‖f‖ := F.norm_map f
  · let F : Lp (α := ℝ) ℂ 2 volume ≃ₗᵢ[ℂ] Lp (α := ℝ) ℂ 2 volume :=
      ComplexHarmonicAnalysis.FourierTransform.fourierTransformL2 (V := ℝ)
    let f := F.symm positiveFrequencyTest
    have hf : ‖f‖ = 1 := by
      dsimp [f]
      rw [F.symm.norm_map, positiveFrequencyTest_norm]
    have hfix : positiveFourierMultiplier f = f := by
      dsimp [f]
      change F.symm (positiveFrequencyProjection (F (F.symm positiveFrequencyTest))) =
        F.symm positiveFrequencyTest
      rw [F.apply_symm_apply, positiveFrequencyProjection_fixes_test]
    have hle := positiveFourierMultiplier.le_opNorm f
    simpa [hfix, hf] using hle

/-- The kernel `x_j / |x|^(n+1)` obeys the standard size estimate. -/
def rieszKernel {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x j / ‖x‖ ^ (n + 1)

@[book_ref "cha-ex-kernel"]
theorem rieszKernel_size {n : ℕ} (j : Fin n) (x : EuclideanSpace ℝ (Fin n)) (hx : x ≠ 0) :
    |rieszKernel j x| ≤ ‖x‖⁻¹ ^ n := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hcoord : |x j| ≤ ‖x‖ := by
    rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    calc
      |x j| ^ 2 = (x j) ^ 2 := by rw [sq_abs]
      _ ≤ ∑ i, (x i) ^ 2 :=
        Finset.single_le_sum (fun i hi => sq_nonneg (x i)) (Finset.mem_univ j)
  have hden : 0 < ‖x‖ ^ (n + 1) := pow_pos hnorm _
  calc
    |rieszKernel j x| = |x j| / ‖x‖ ^ (n + 1) := by
      simp [rieszKernel, abs_div, abs_of_pos hden]
    _ ≤ ‖x‖ / ‖x‖ ^ (n + 1) := div_le_div_of_nonneg_right hcoord (le_of_lt hden)
    _ = ‖x‖⁻¹ ^ n := by
      rw [pow_succ]
      field_simp [ne_of_gt hnorm]
      rw [one_div, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hnorm), one_pow]

end

end ComplexHarmonicAnalysis.SingularIntegrals

module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace RealAnalysis.DifferentiationOfMeasures

open Set Filter MeasureTheory Metric
open scoped Topology Interval NNReal ENNReal

/-! # Differentiation of integrals and measures -/

/-- A real-valued measurable function is locally integrable when it is integrable on a
neighborhood of every point; on `ℝ` this is equivalent to integrability on every compact
interval, as in the textbook definition. -/
@[book_ref "ra-extC-def-local"]
def LocallyIntegrableReal (f : ℝ → ℝ) : Prop := LocallyIntegrable f volume

/-- The centered local average, written as the average over the corresponding closed interval.
For positive `r`, this is `(2r)⁻¹ ∫_{x-r}^{x+r} f`. -/
@[book_ref "ra-extC-def-local"]
noncomputable def CenteredLocalAverage (f : ℝ → ℝ) (x r : ℝ) : ℝ :=
  ⨍ y in closedBall x r, f y ∂volume

/-- The mean absolute oscillation on the centered interval of radius `r`. -/
@[book_ref "ra-extC-def-local"]
noncomputable def CenteredMeanOscillation (f : ℝ → ℝ) (x r : ℝ) : ℝ :=
  ⨍ y in closedBall x r, |f y - f x| ∂volume

/-- Lebesgue differentiation: at almost every point the centered mean oscillation tends to zero,
and consequently centered averages converge to the value of the function. -/
@[book_ref "ra-extC-thm-differentiation"]
theorem lebesgue_differentiation (f : ℝ → ℝ) (hf : LocallyIntegrable f volume) :
    (∀ᵐ x ∂volume,
      Tendsto (fun r : ℝ => CenteredMeanOscillation f x r) (𝓝[>] (0 : ℝ)) (𝓝 0)) ∧
    (∀ᵐ x ∂volume,
      Tendsto (fun r : ℝ => CenteredLocalAverage f x r) (𝓝[>] (0 : ℝ)) (𝓝 (f x))) := by
  constructor
  · filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub
      (μ := volume) hf 1] with x hx
    specialize hx (l := 𝓝[>] (0 : ℝ)) (w := fun _ : ℝ => x) (δ := fun r : ℝ => r)
      tendsto_id (by
        filter_upwards [self_mem_nhdsWithin] with r hr
        simp [mem_closedBall, le_of_lt (by simpa using hr)])
    simpa [CenteredMeanOscillation, Real.norm_eq_abs] using hx
  · filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average
      (μ := volume) (E := ℝ) hf 1] with x hx
    specialize hx (l := 𝓝[>] (0 : ℝ)) (w := fun _ : ℝ => x) (δ := fun r : ℝ => r)
      tendsto_id (by
        filter_upwards [self_mem_nhdsWithin] with r hr
        simp [mem_closedBall, le_of_lt (by simpa using hr)])
    simpa [CenteredLocalAverage] using hx

/-- The fundamental theorem for Lebesgue integrals: the indefinite integral is absolutely
continuous on the interval, and its derivative agrees almost everywhere with the integrand. -/
@[book_ref "ra-extC-cor-ftc"]
theorem indefinite_integral_ac_and_derivative {a b : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in a..x, f t) a b ∧
      (∀ᵐ x ∂volume, x ∈ uIcc a b → deriv (fun x => ∫ t in a..x, f t) x = f x) := by
  constructor
  · exact hf.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  · filter_upwards [hf.ae_hasDerivAt_integral] with x hx
    intro hxmem
    exact (hx hxmem a (by simp)).deriv

/-- Absolute continuity on `[a,b]` is the `ε`-`δ` condition for sums of endpoint
increments over finite disjoint interval families. -/
@[book_ref "ra-extC-def-ac"]
def IsAbsolutelyContinuousOn (F : ℝ → ℝ) (a b : ℝ) : Prop :=
  AbsolutelyContinuousOnInterval F a b

/-- The integral representation of an absolutely continuous function has this direct converse:
an interval integral of an integrable function is absolutely continuous. This is one implication
of the representation theorem; the reverse implication requires the signed Stieltjes measure and
Radon–Nikodym construction described in the text. -/
@[book_ref "ra-extC-thm-ac-representation"]
theorem absolutelyContinuous_of_integral_representation {a b : ℝ} {F f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hF : ∀ x ∈ uIcc a b, F x = F a + ∫ t in a..x, f t) :
    AbsolutelyContinuousOnInterval F a b := by
  have hIntegral : AbsolutelyContinuousOnInterval (fun x => ∫ t in a..x, f t) a b :=
    hf.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hConstant : AbsolutelyContinuousOnInterval (fun _ : ℝ => F a) a b := by
    simp [AbsolutelyContinuousOnInterval]
    exact tendsto_const_nhds
  apply (hIntegral.add hConstant).congr
  intro x hx
  rw [hF x hx]
  simp only [Pi.add_apply]
  exact add_comm _ _

/-- The indicator density of `[0,1]` used in the simple-density exercise. -/
@[book_ref "ra-extC-ex-density"]
noncomputable def unitIntervalDensity (x : ℝ) : ℝ := if x ∈ Icc 0 1 then 1 else 0

/-- The explicit distribution function associated with the indicator of `[0,1]`. -/
@[book_ref "ra-extC-ex-density"]
noncomputable def unitIntervalDistribution (x : ℝ) : ℝ := if x < 0 then 0 else if x < 1 then x else 1

/-- The piecewise formula is the distribution function `∫_{(-∞,x]} 1_[0,1]`. -/
@[book_ref "ra-extC-ex-density"]
theorem unitIntervalDistribution_eq_integral (x : ℝ) :
    unitIntervalDistribution x = ∫ y in Iic x, unitIntervalDensity y ∂volume := by
  have hIndicator : unitIntervalDensity = (Icc 0 1).indicator (fun _ : ℝ => (1 : ℝ)) := by
    funext y
    simp [unitIntervalDensity, Set.indicator]
  rw [hIndicator]
  have hIntegral :
      (∫ y in Iic x, (Icc 0 1).indicator (fun _ : ℝ => (1 : ℝ)) y ∂volume) =
        volume.real (Icc 0 1 ∩ Iic x) := by
    rw [integral_indicator_const 1 measurableSet_Icc, measureReal_restrict_apply measurableSet_Icc]
    simp
  rw [hIntegral]
  by_cases hx0 : x < 0
  · have hset : Icc 0 1 ∩ Iic x = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_Icc, mem_Iic, mem_empty_iff_false]
      constructor
      · rintro ⟨⟨hy0, hy1⟩, hyx⟩
        linarith
      · intro h
        contradiction
    simp [unitIntervalDistribution, hx0, hset]
  · by_cases hx1 : x < 1
    · have hset : Icc 0 1 ∩ Iic x = Icc 0 x := by
        ext y
        simp only [mem_inter_iff, mem_Icc, mem_Iic]
        constructor
        · rintro ⟨⟨hy0, hy1⟩, hyx⟩
          exact ⟨hy0, hyx⟩
        · rintro ⟨hy0, hyx⟩
          exact ⟨⟨hy0, le_trans hyx hx1.le⟩, hyx⟩
      rw [hset, Measure.real, Real.volume_Icc]
      have hx0' : 0 ≤ x := le_of_not_gt hx0
      simp [unitIntervalDistribution, hx0, hx1, hx0', sub_zero]
    · have hset : Icc 0 1 ∩ Iic x = Icc 0 1 := by
        ext y
        simp only [mem_inter_iff, mem_Icc, mem_Iic]
        constructor
        · rintro ⟨hy, _⟩
          exact hy
        · intro hy
          exact ⟨hy, le_trans hy.2 (le_of_not_gt hx1)⟩
      rw [hset, Measure.real, Real.volume_Icc]
      simp [unitIntervalDistribution, hx0, hx1]

private theorem unitIntervalDistribution_not_differentiable_zero :
    ¬ DifferentiableAt ℝ unitIntervalDistribution 0 := by
  intro hd
  have h := hd.hasDerivAt
  let slope (t : ℝ) := t⁻¹ • (unitIntervalDistribution (0 + t) - unitIntervalDistribution 0)
  have hRightEq : slope =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ) := by
    have hltEvent : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t < 1 := Iio_mem_nhds (by norm_num)
    filter_upwards [self_mem_nhdsWithin, hltEvent.filter_mono nhdsWithin_le_nhds] with t ht ht1
    have htpos : 0 < t := by simpa using ht
    have htlt : t < 1 := by simpa using ht1
    simp [slope, unitIntervalDistribution, not_lt_of_gt htpos, htlt]
    field_simp [ne_of_gt htpos]
  have hLeftEq : slope =ᶠ[𝓝[<] (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htneg : t < 0 := by simpa using ht
    simp [slope, unitIntervalDistribution, htneg]
  have hRight : Tendsto slope (𝓝[>] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds.congr' hRightEq.symm
  have hLeft : Tendsto slope (𝓝[<] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds.congr' hLeftEq.symm
  have hDerivRight := h.tendsto_slope_zero_right
  have hDerivLeft := h.tendsto_slope_zero_left
  have hOne : deriv unitIntervalDistribution 0 = 1 := tendsto_nhds_unique hDerivRight hRight
  have hZero : deriv unitIntervalDistribution 0 = 0 := tendsto_nhds_unique hDerivLeft hLeft
  linarith

private theorem unitIntervalDistribution_not_differentiable_one :
    ¬ DifferentiableAt ℝ unitIntervalDistribution 1 := by
  intro hd
  have h := hd.hasDerivAt
  let slope (t : ℝ) := t⁻¹ • (unitIntervalDistribution (1 + t) - unitIntervalDistribution 1)
  have hRightEq : slope =ᶠ[𝓝[>] (0 : ℝ)] fun _ => (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := by simpa using ht
    have hgt : 1 < 1 + t := by linarith
    have hpos' : 0 < 1 + t := by linarith
    simp [slope, unitIntervalDistribution, not_lt_of_gt hpos', not_lt_of_gt htpos]
    norm_num
  have hLeftEq : slope =ᶠ[𝓝[<] (0 : ℝ)] fun _ => (1 : ℝ) := by
    have hgtEvent : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), -1 < t := Ioi_mem_nhds (by norm_num)
    filter_upwards [self_mem_nhdsWithin, hgtEvent.filter_mono nhdsWithin_le_nhds] with t ht ht1
    have htneg : t < 0 := by simpa using ht
    have htm1 : -1 < t := by simpa using ht1
    have hpos : 0 < 1 + t := by linarith
    simp [slope, unitIntervalDistribution, not_lt_of_gt hpos, htneg]
    norm_num
    field_simp [ne_of_lt htneg]
  have hRight : Tendsto slope (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_const_nhds.congr' hRightEq.symm
  have hLeft : Tendsto slope (𝓝[<] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds.congr' hLeftEq.symm
  have hDerivRight := h.tendsto_slope_zero_right
  have hDerivLeft := h.tendsto_slope_zero_left
  have hZero : deriv unitIntervalDistribution 1 = 0 := tendsto_nhds_unique hDerivRight hRight
  have hOne : deriv unitIntervalDistribution 1 = 1 := tendsto_nhds_unique hDerivLeft hLeft
  linarith

/-- For the simple density `1_[0,1]`, the derivative of its distribution function agrees with the
density exactly away from the two endpoints. -/
@[book_ref "ra-extC-ex-density"]
theorem unitIntervalDistribution_deriv_eq_iff (x : ℝ) :
    deriv unitIntervalDistribution x = unitIntervalDensity x ↔ x ∉ ({0, 1} : Set ℝ) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hlocal : unitIntervalDistribution =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      have hy' : y < 0 := by simpa using hy
      simp [unitIntervalDistribution, hy']
    have hderiv : HasDerivAt unitIntervalDistribution 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hlocal
    rw [hderiv.deriv]
    have hx1 : x < 1 := lt_trans hx (by norm_num)
    simp [unitIntervalDensity, not_le_of_gt hx, ne_of_lt hx, ne_of_lt hx1]
  · simp [unitIntervalDensity, unitIntervalDistribution_not_differentiable_zero,
      deriv_zero_of_not_differentiableAt]
  · rcases lt_trichotomy x 1 with hx1 | rfl | hx1
    · have hlocal : unitIntervalDistribution =ᶠ[𝓝 x] fun y => y := by
        filter_upwards [Ioo_mem_nhds hx hx1] with y hy
        have hy0 : 0 < y := by simpa using hy.1
        have hy1 : y < 1 := by simpa using hy.2
        have hyNeg : ¬ y < 0 := by linarith
        simp [unitIntervalDistribution, hyNeg, hy1]
      have hderiv : HasDerivAt unitIntervalDistribution 1 x :=
        (hasDerivAt_id x).congr_of_eventuallyEq hlocal
      rw [hderiv.deriv]
      simp [unitIntervalDensity, le_of_lt hx, ne_of_gt hx, ne_of_lt hx1]
      exact hx1.le
    · simp [unitIntervalDensity, unitIntervalDistribution_not_differentiable_one,
        deriv_zero_of_not_differentiableAt]
    · have hlocal : unitIntervalDistribution =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hx1] with y hy
        have hy0 : 1 < y := by simpa using hy
        have hyNeg : ¬ y < 0 := by linarith
        have hy1 : ¬ y < 1 := not_lt.mpr hy0.le
        simp [unitIntervalDistribution, hyNeg, hy1]
      have hderiv : HasDerivAt unitIntervalDistribution 0 x :=
        (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hlocal
      rw [hderiv.deriv]
      simp [unitIntervalDensity, not_le_of_gt hx1, ne_of_gt hx, ne_of_gt hx1]

/-- The absolutely continuous component of the one-atom exercise. -/
noncomputable def oneAtomLebesguePart : Measure ℝ :=
  (2 : ℝ≥0∞) • volume.restrict (Icc (-1) 1)

/-- The singular component of the one-atom exercise. -/
noncomputable def oneAtomSingularPart : Measure ℝ := (3 : ℝ≥0∞) • Measure.dirac 0

/-- The measure in the one-atom exercise, written as its Lebesgue and atomic components. -/
noncomputable def oneAtomMeasure : Measure ℝ := oneAtomLebesguePart + oneAtomSingularPart

/-- The distribution function of the one-atom measure, viewed as a real-valued function. -/
noncomputable def oneAtomDistribution (x : ℝ) : ℝ := (oneAtomMeasure (Iic x)).toReal

/-- Explicit distribution function for the interval density plus the atom at zero. -/
@[book_ref "ra-extC-ex-atom"]
theorem oneAtomDistribution_formula (x : ℝ) :
    oneAtomDistribution x =
      if x < -1 then 0 else if x < 0 then 2 * (x + 1)
      else if x < 1 then 2 * (x + 1) + 3 else 7 := by
  by_cases hx₁ : x < -1
  · have hset : Icc (-1 : ℝ) 1 ∩ Iic x = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_Icc, mem_Iic, mem_empty_iff_false]
      constructor
      · rintro ⟨⟨hylo, hyhi⟩, hyx⟩
        linarith
      · intro h
        contradiction
    have hset' : Iic x ∩ Icc (-1 : ℝ) 1 = ∅ := by rw [Set.inter_comm]; exact hset
    have hneg : ¬ 0 ≤ x := by linarith
    simp [oneAtomDistribution, oneAtomMeasure, oneAtomLebesguePart, oneAtomSingularPart,
      hx₁, hset', hneg, Measure.add_apply, Measure.smul_apply, Measure.restrict_apply, Measure.dirac_apply']
  · by_cases hx₀ : x < 0
    · have hset : Iic x ∩ Icc (-1 : ℝ) 1 = Icc (-1) x := by
        ext y
        simp only [mem_inter_iff, mem_Icc, mem_Iic]
        constructor
        · rintro ⟨hyx, ⟨hylo, hyhi⟩⟩
          exact ⟨hylo, hyx⟩
        · rintro ⟨hylo, hyx⟩
          have hxhi : x ≤ 1 := le_trans (le_of_lt hx₀) (by norm_num)
          exact ⟨hyx, ⟨hylo, le_trans hyx hxhi⟩⟩
      rw [oneAtomDistribution, oneAtomMeasure, Measure.add_apply]
      have hplus : 0 ≤ x + 1 := by linarith [le_of_not_gt hx₁]
      simp [oneAtomLebesguePart, oneAtomSingularPart, Measure.smul_apply,
        Measure.restrict_apply, Measure.dirac_apply', hset, hx₀, hx₁, Real.volume_Icc, hplus]
    · by_cases hx₁' : x < 1
      · have hset : Iic x ∩ Icc (-1 : ℝ) 1 = Icc (-1) x := by
          ext y
          simp only [mem_inter_iff, mem_Icc, mem_Iic]
          constructor
          · rintro ⟨hyx, ⟨hylo, hyhi⟩⟩
            exact ⟨hylo, hyx⟩
          · rintro ⟨hylo, hyx⟩
            have hxhi : x ≤ 1 := hx₁'.le
            exact ⟨hyx, ⟨hylo, le_trans hyx hxhi⟩⟩
        rw [oneAtomDistribution, oneAtomMeasure, Measure.add_apply]
        have hxnonneg : 0 ≤ x := le_of_not_gt hx₀
        have hplus : 0 ≤ x + 1 := by linarith [le_of_not_gt hx₁]
        simp [oneAtomLebesguePart, oneAtomSingularPart, Measure.smul_apply,
          Measure.restrict_apply, Measure.dirac_apply', hset, hx₀, hx₁, hx₁', hxnonneg,
          Real.volume_Icc]
        have hfinite : (2 : ℝ≥0∞) * ENNReal.ofReal (x + 1) ≠ ∞ :=
          ENNReal.mul_ne_top (by simp) (by simp)
        rw [ENNReal.toReal_add hfinite (by simp)]
        simp [ENNReal.toReal_mul, hplus]
      · have hset : Iic x ∩ Icc (-1 : ℝ) 1 = Icc (-1) 1 := by
          ext y
          simp only [mem_inter_iff, mem_Icc, mem_Iic]
          constructor
          · rintro ⟨_, hy⟩
            exact hy
          · intro hy
            have hxlo : 1 ≤ x := le_of_not_gt hx₁'
            exact ⟨le_trans hy.2 hxlo, hy⟩
        rw [oneAtomDistribution, oneAtomMeasure, Measure.add_apply]
        have hxnonneg : 0 ≤ x := le_of_not_gt hx₀
        have hfinite : (2 : ℝ≥0∞) * ENNReal.ofReal (1 + 1) ≠ ∞ :=
          ENNReal.mul_ne_top (by simp) (by simp)
        simp [oneAtomLebesguePart, oneAtomSingularPart, Measure.smul_apply,
          Measure.restrict_apply, Measure.dirac_apply', hset, hx₀, hx₁, hx₁', hxnonneg,
          Real.volume_Icc]
        rw [ENNReal.toReal_add hfinite (by simp)]
        norm_num [ENNReal.toReal_mul, ENNReal.toReal_ofReal]

/-- The density of the absolutely continuous part of the one-atom measure. -/
noncomputable def oneAtomLebesgueDensity (x : ℝ) : ℝ :=
  if x ∈ Icc (-1) 1 then 2 else 0

/-- Away from the endpoints and the atom, the derivative of the distribution function is its
Lebesgue density. -/
@[book_ref "ra-extC-ex-atom"]
theorem oneAtomDistribution_deriv_ae :
    ∀ᵐ x ∂volume, deriv oneAtomDistribution x = oneAtomLebesgueDensity x := by
  have hne1 : ∀ᵐ x ∂volume, x ≠ (-1 : ℝ) := by simp [ae_iff, measure_singleton]
  have hne0 : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by simp [ae_iff, measure_singleton]
  have hne2 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
  have hgood : ∀ᵐ x ∂volume, x ≠ (-1 : ℝ) ∧ x ≠ 0 ∧ x ≠ 1 := by
    filter_upwards [hne1, hne0, hne2] with x h1 h0 h2
    exact ⟨h1, h0, h2⟩
  filter_upwards [hgood] with x hx
  rcases lt_trichotomy x (-1) with hxneg | hxeq | hxpos
  · have hlocal : oneAtomDistribution =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hxneg] with y hy
      have hy' : y < -1 := by simpa using hy
      rw [oneAtomDistribution_formula y]
      simp [hy']
    have hderiv : HasDerivAt oneAtomDistribution 0 x :=
      (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hlocal
    rw [hderiv.deriv]
    simp [oneAtomLebesgueDensity, not_le_of_gt hxneg]
  · exact (hx.1 hxeq).elim
  · rcases lt_trichotomy x 0 with hxneg0 | hxeq0 | hxpos0
    · have hlocal : oneAtomDistribution =ᶠ[𝓝 x] fun y => (y + 1) * 2 := by
        filter_upwards [Ioo_mem_nhds hxpos hxneg0] with y hy
        have hylo : -1 < y := by simpa using hy.1
        have hyhi : y < 0 := by simpa using hy.2
        rw [oneAtomDistribution_formula y]
        simp [not_lt_of_gt hylo, hyhi]
        ring
      have hbase : HasDerivAt (fun y : ℝ => (y + 1) * 2) 2 x := by
        convert ((hasDerivAt_id x).const_add 1).const_mul 2 using 1
        · ext y
          simp [id]
          ring
        · norm_num
      have hderiv : HasDerivAt oneAtomDistribution 2 x := hbase.congr_of_eventuallyEq hlocal
      rw [hderiv.deriv]
      have hxlt1 : x ≤ 1 := by linarith
      simp [oneAtomLebesgueDensity, le_of_lt hxpos, hxlt1]
    · exact (hx.2.1 hxeq0).elim
    · rcases lt_trichotomy x 1 with hxlt1 | hxeq1 | hxgt1
      · have hlocal : oneAtomDistribution =ᶠ[𝓝 x] fun y => 3 + (y + 1) * 2 := by
          filter_upwards [Ioo_mem_nhds hxpos0 hxlt1] with y hy
          have hylo : -1 < y := by linarith [hy.1]
          have hyzero : 0 < y := by simpa using hy.1
          have hyhi : y < 1 := by simpa using hy.2
          rw [oneAtomDistribution_formula y]
          simp [not_lt_of_gt hylo, not_lt_of_gt hyzero, hyhi]
          ring
        have hbase : HasDerivAt (fun y : ℝ => (y + 1) * 2) 2 x := by
          convert ((hasDerivAt_id x).const_add 1).const_mul 2 using 1
          · ext y
            simp [id]
            ring
          · norm_num
        have hderiv : HasDerivAt oneAtomDistribution 2 x :=
          (hbase.const_add 3).congr_of_eventuallyEq hlocal
        rw [hderiv.deriv]
        have hxlo : -1 ≤ x := by linarith
        simp [oneAtomLebesgueDensity, hxlo, hxlt1.le]
      · exact (hx.2.2 hxeq1).elim
      · have hlocal : oneAtomDistribution =ᶠ[𝓝 x] fun _ => (7 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hxgt1] with y hy
          have hygt : 1 < y := by simpa using hy
          rw [oneAtomDistribution_formula y]
          have hyneg : -1 < y := lt_trans (by norm_num) hygt
          have hyzero : 0 < y := lt_trans (by norm_num) hygt
          simp [not_lt_of_gt hyneg, not_lt_of_gt hyzero, not_lt_of_gt hygt]
        have hderiv : HasDerivAt oneAtomDistribution 0 x :=
          (hasDerivAt_const x (7 : ℝ)).congr_of_eventuallyEq hlocal
        rw [hderiv.deriv]
        simp [oneAtomLebesgueDensity, not_le_of_gt hxgt1]

/-- The stated interval density is absolutely continuous with respect to Lebesgue measure. -/
@[book_ref "ra-extC-ex-atom"]
theorem oneAtomLebesguePart_absolutelyContinuous :
    Measure.AbsolutelyContinuous oneAtomLebesguePart volume := by
  unfold oneAtomLebesguePart
  exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left (2 : ℝ≥0∞)

/-- The point mass is singular to Lebesgue measure, and has exactly the prescribed mass. -/
@[book_ref "ra-extC-ex-atom"]
theorem oneAtomSingularPart_isSingular :
    Measure.MutuallySingular oneAtomSingularPart volume ∧ oneAtomSingularPart {0} = 3 := by
  constructor
  · change ∃ s, MeasurableSet s ∧ oneAtomSingularPart s = 0 ∧ volume sᶜ = 0
    refine ⟨{0}ᶜ, (MeasurableSet.singleton 0).compl, ?_, ?_⟩
    · simp [oneAtomSingularPart]
    · simp
  · simp [oneAtomSingularPart]

/-- The displayed summands form the Lebesgue decomposition in the one-atom exercise. -/
@[book_ref "ra-extC-ex-atom"]
theorem oneAtomMeasure_hasLebesgueDecomposition :
    oneAtomMeasure = oneAtomLebesguePart + oneAtomSingularPart ∧
      Measure.AbsolutelyContinuous oneAtomLebesguePart volume ∧
      Measure.MutuallySingular oneAtomSingularPart volume := by
  exact ⟨rfl, oneAtomLebesguePart_absolutelyContinuous, oneAtomSingularPart_isSingular.1⟩

end RealAnalysis.DifferentiationOfMeasures

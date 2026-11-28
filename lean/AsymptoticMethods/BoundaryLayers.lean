module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace AsymptoticMethods.BoundaryLayers

open Filter
open scoped Topology

/-- The additive composite obtained by adding the outer and inner descriptions and subtracting their common part. -/
@[book_ref "am15-u4-def-composite"]
noncomputable def compositeApproximation (outer inner common : ℝ → ℝ → ℝ) (x ε : ℝ) : ℝ :=
  outer x ε + inner (x / ε) ε - common x ε

/-- The intermediate overlap coordinate `η = x / ε^γ`, written as `x = ε^γ η`. -/
@[book_ref "am15-u4-def-overlap"]
noncomputable def overlapCoordinate (γ η ε : ℝ) : ℝ :=
  ε ^ γ * η

/-- The stretched coordinate in the overlap, `X = ε^(γ - 1) η`. -/
@[book_ref "am15-u4-def-overlap"]
noncomputable def overlapInnerCoordinate (γ η ε : ℝ) : ℝ :=
  ε ^ (γ - 1) * η

/-- The order-`M` matching condition on a nonempty interval of overlap exponents. -/
@[book_ref "am15-u4-def-overlap"]
def matchesThroughOrder (outer inner : ℝ → ℝ → ℝ) (M : ℕ) (J : Set ℝ) : Prop :=
  J.Nonempty ∧ Set.OrdConnected J ∧ J ⊆ Set.Ioo (0 : ℝ) 1 ∧
    ∀ γ ∈ J, ∀ η : ℝ, 0 < η →
      (fun ε : ℝ =>
        outer (overlapCoordinate γ η ε) ε - inner (overlapInnerCoordinate γ η ε) ε)
        =o[𝓝[>] (0 : ℝ)] fun ε => ε ^ M

/-- The right-endpoint inner profile for the incorrectly placed layer in the unit-convection example. -/
@[book_ref "am15-u4-ex-wrong-endpoint"]
noncomputable def wrongEndpointProfile (B X : ℝ) : ℝ :=
  1 + B * (Real.exp X - 1)

/-- No choice of the right-endpoint mode has the required outer limit zero. -/
@[book_ref "am15-u4-ex-wrong-endpoint"]
theorem wrongEndpointProfileDoesNotMatch (B : ℝ) :
    ¬ Tendsto (wrongEndpointProfile B) atTop (𝓝 0) := by
  by_cases hBzero : B = 0
  · subst B
    intro h
    have hconst : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hfun : wrongEndpointProfile 0 = fun _ : ℝ => (1 : ℝ) := by
      funext X
      simp [wrongEndpointProfile]
    have hlimit : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 0) := by
      rw [← hfun]
      exact h
    have hEq := tendsto_nhds_unique hconst hlimit
    norm_num at hEq
  · intro h
    have hupper : ∀ᶠ X in atTop, wrongEndpointProfile B X < 1 :=
      (tendsto_order.1 h).2 1 zero_lt_one
    by_cases hBpos : 0 < B
    · have hlarge : ∀ᶠ X in atTop, 2 ≤ Real.exp X :=
        tendsto_atTop.1 Real.tendsto_exp_atTop 2
      obtain ⟨X, hX⟩ := (hupper.and hlarge).exists
      rcases hX with ⟨hupperX, hlargeX⟩
      have hdiff : 0 < Real.exp X - 1 := by linarith
      have hprofile : 1 < wrongEndpointProfile B X := by
        unfold wrongEndpointProfile
        nlinarith [mul_pos hBpos hdiff]
      linarith
    · have hBneg : B < 0 := by
        rcases lt_or_eq_of_le (le_of_not_gt hBpos) with hlt | heq
        · exact hlt
        · exact (hBzero heq).elim
      have hlower : ∀ᶠ X in atTop, -1 < wrongEndpointProfile B X :=
        (tendsto_order.1 h).1 (-1) (by norm_num)
      let C : ℝ := 2 + 2 / (-B)
      have hlarge : ∀ᶠ X in atTop, C ≤ Real.exp X :=
        tendsto_atTop.1 Real.tendsto_exp_atTop C
      obtain ⟨X, hX⟩ := (hlower.and hlarge).exists
      rcases hX with ⟨hlowerX, hlargeX⟩
      have hnegpos : 0 < -B := neg_pos.mpr hBneg
      have hdiff : 2 / (-B) < Real.exp X - 1 := by
        dsimp [C] at hlargeX
        linarith
      have hmul0 := mul_lt_mul_of_pos_left hdiff hnegpos
      have hmul : 2 < (-B) * (Real.exp X - 1) := by
        have hcancel : (-B) * (2 / (-B)) = 2 := by
          field_simp [ne_of_gt hnegpos]
        rw [hcancel] at hmul0
        exact hmul0
      have hprofile : wrongEndpointProfile B X < -1 := by
        have hprod : B * (Real.exp X - 1) < -2 := by
          calc
            B * (Real.exp X - 1) = -((-B) * (Real.exp X - 1)) := by ring
            _ < -2 := neg_lt_neg hmul
        unfold wrongEndpointProfile
        linarith
      linarith

/-- The leading composite profile displayed for the convection--diffusion model. -/
@[book_ref "am15-u4-ex-model"]
noncomputable def convectionDiffusionComposite (ε x : ℝ) : ℝ :=
  1 - Real.exp (-x / ε)

/-- The explicit scalar profile appearing in the solvable model's formula. -/
noncomputable def convectionDiffusionProfile (ε x : ℝ) : ℝ :=
  (1 - Real.exp (-x / ε)) * (1 - Real.exp (-1 / ε))⁻¹

private theorem positive_model_denominator {ε : ℝ} (hε : 0 < ε) :
    0 < 1 - Real.exp (-1 / ε) := by
  apply sub_pos.mpr
  apply Real.exp_lt_one_iff.mpr
  have hεinv : 0 < 1 / ε := one_div_pos.mpr hε
  rw [neg_div]
  linarith

/-- The exact algebraic error estimate for the explicit model profile and its composite. -/
theorem explicitModelProfileErrorBound {ε x : ℝ} (hε : 0 < ε) (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    convectionDiffusionProfile ε x =
      (1 - Real.exp (-x / ε)) / (1 - Real.exp (-1 / ε)) ∧
    |convectionDiffusionProfile ε x - convectionDiffusionComposite ε x| ≤
      Real.exp (-1 / ε) / (1 - Real.exp (-1 / ε)) := by
  let q : ℝ := Real.exp (-x / ε)
  let r : ℝ := Real.exp (-1 / ε)
  have hD : 0 < 1 - r := by
    simpa [r] using positive_model_denominator hε
  have hr : 0 < r := by simpa [r] using Real.exp_pos (-1 / ε)
  have hqpos : 0 < q := by simp [q, Real.exp_pos]
  have hqle : q ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have harg : -x / ε ≤ 0 := by
      have hxdiv : 0 ≤ x / ε := div_nonneg hx0 (le_of_lt hε)
      rw [neg_div]
      exact neg_nonpos.mpr hxdiv
    exact harg
  refine ⟨?_, ?_⟩
  · simp [convectionDiffusionProfile, div_eq_mul_inv, mul_comm]
  · have hN : 0 ≤ 1 - q := sub_nonneg.mpr hqle
    have herror : convectionDiffusionProfile ε x - convectionDiffusionComposite ε x =
        (1 - q) * r / (1 - r) := by
      calc
        convectionDiffusionProfile ε x - convectionDiffusionComposite ε x =
            (1 - r)⁻¹ * (1 - q) - (1 - q) := by
              simp [convectionDiffusionProfile, convectionDiffusionComposite, q, r, mul_comm]
        _ = (1 - q) * r / (1 - r) := by
              field_simp [ne_of_gt hD]; ring
    have herr_nonneg : 0 ≤ (1 - q) * r / (1 - r) :=
      div_nonneg (mul_nonneg hN hr.le) hD.le
    rw [herror, abs_of_nonneg herr_nonneg]
    have hprod : (1 - q) * r ≤ r := by
      have hNle : 1 - q ≤ 1 := by linarith [hqpos]
      simpa using (mul_le_mul_of_nonneg_right hNle hr.le)
    calc
      (1 - q) * r / (1 - r) = ((1 - q) * r) * (1 - r)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ r * (1 - r)⁻¹ := mul_le_mul_of_nonneg_right hprod (inv_nonneg.mpr hD.le)
      _ = r / (1 - r) := by rw [div_eq_mul_inv]

end AsymptoticMethods.BoundaryLayers

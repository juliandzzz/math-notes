module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace DifferentialGeometry.FlowsAndSymmetries

open Set
open scoped ContDiff

/-- The explicit global flow of the planar rotation field. -/
noncomputable def planarRotationFlow (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos t - p.2 * Real.sin t, p.1 * Real.sin t + p.2 * Real.cos t)

/-- The planar rotation flow is smooth in time and initial point. -/
@[book_ref "dg-ex-rotation-flow"]
theorem planarRotationFlow_smooth :
    ContDiff ℝ ∞ (fun z : ℝ × (ℝ × ℝ) => planarRotationFlow z.1 z.2) := by
  unfold planarRotationFlow
  fun_prop

/-- Each coordinate curve of the planar rotation flow satisfies the rotation ODE. -/
@[book_ref "dg-ex-rotation-flow"]
theorem planarRotationFlow_derivative (p : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (planarRotationFlow s p).1) (-(planarRotationFlow t p).2) t ∧
      HasDerivAt (fun s : ℝ => (planarRotationFlow s p).2) (planarRotationFlow t p).1 t := by
  constructor
  · convert
      ((hasDerivAt_const t p.1).mul (Real.hasDerivAt_cos t)).sub
        ((hasDerivAt_const t p.2).mul (Real.hasDerivAt_sin t)) using 1
    · funext s
      simp [planarRotationFlow]
    · simp [planarRotationFlow]
      ring
  · convert
      ((hasDerivAt_const t p.1).mul (Real.hasDerivAt_sin t)).add
        ((hasDerivAt_const t p.2).mul (Real.hasDerivAt_cos t)) using 1
    · funext s
      simp [planarRotationFlow]
    · simp [planarRotationFlow]
      ring

/-- The rotation flow has the one-parameter group law and starts at the identity. -/
@[book_ref "dg-ex-rotation-flow"]
theorem planarRotationFlow_group_law (p : ℝ × ℝ) (s t : ℝ) :
    planarRotationFlow t (planarRotationFlow s p) = planarRotationFlow (t + s) p ∧
      planarRotationFlow 0 p = p := by
  constructor
  · ext <;> simp [planarRotationFlow, Real.cos_add, Real.sin_add] <;> ring
  · ext <;> simp [planarRotationFlow]

/-- Translation on the line is the global flow of the constant unit field. -/
def translationFlow (t x : ℝ) : ℝ := x + t

@[book_ref "dg-ex-flows"]
theorem translationFlow_derivative (x t : ℝ) :
    HasDerivAt (fun s : ℝ => translationFlow s x) 1 t := by
  simpa [translationFlow] using (hasDerivAt_id t).const_add x

@[book_ref "dg-ex-flows"]
theorem translationFlow_group_law (x s t : ℝ) :
    translationFlow t (translationFlow s x) = translationFlow (t + s) x := by
  simp [translationFlow]
  ring

@[book_ref "dg-ex-flows"]
theorem translationFlow_exits_open_interval (x₀ : ℝ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) :
    0 < 1 - x₀ ∧ translationFlow (1 - x₀) x₀ = 1 ∧
      translationFlow (1 - x₀) x₀ ∉ Ioo (0 : ℝ) 1 := by
  refine ⟨by linarith [hx₀.2], ?_, ?_⟩
  · simp [translationFlow]
  · rw [show translationFlow (1 - x₀) x₀ = 1 by simp [translationFlow]]
    norm_num

/-- The flow and coordinate vector fields for the non-commuting-flow example. -/
def translationFlowPlane (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + t, p.2)

def constantHorizontalField (_p : ℝ × ℝ) : ℝ × ℝ := (1, 0)

def shearField (p : ℝ × ℝ) : ℝ × ℝ := (0, p.1)

@[book_ref "dg-ex-lie-deriv-bracket"]
theorem shearField_along_translationFlow (t : ℝ) (p : ℝ × ℝ) :
    shearField (translationFlowPlane t p) = (0, p.1 + t) := by
  rfl

@[book_ref "dg-ex-lie-deriv-bracket"]
theorem translation_shear_lie_bracket (p : ℝ × ℝ) :
    VectorField.lieBracket ℝ constantHorizontalField shearField p = (0, 1) := by
  have hs : HasFDerivAt shearField
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    change HasFDerivAt (fun q : ℝ × ℝ => (0, q.1))
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)) p
    exact (hasFDerivAt_const (0 : ℝ) p).prodMk hasFDerivAt_fst
  have hc : HasFDerivAt constantHorizontalField (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p := by
    change HasFDerivAt (fun _ : ℝ × ℝ => (1, 0))
      (0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p
    exact hasFDerivAt_const (1, 0) p
  rw [VectorField.lieBracket, hs.fderiv, hc.fderiv]
  simp [constantHorizontalField, shearField, ContinuousLinearMap.prod_apply]

/-- The radial dilation flow used in the Lie-derivative exercise. -/
noncomputable def lieExerciseFlow (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.exp t * p.1, Real.exp (-t) * p.2)

noncomputable def lieExerciseAreaScale (t : ℝ) : ℝ :=
  (lieExerciseFlow t (1, 0)).1 * (lieExerciseFlow t (0, 1)).2

@[book_ref "dg-exer-lie"]
theorem lieExercise_area_scale (t : ℝ) : lieExerciseAreaScale t = 1 := by
  simp [lieExerciseAreaScale, lieExerciseFlow, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

@[book_ref "dg-exer-lie"]
theorem lieExercise_area_scale_derivative :
    HasDerivAt lieExerciseAreaScale 0 0 := by
  have hfun : lieExerciseAreaScale = fun _ => (1 : ℝ) := by
    funext t
    exact lieExercise_area_scale t
  rw [hfun]
  exact hasDerivAt_const _ _

@[book_ref "dg-ex-noncompact-action"]
theorem no_dilation_invariant_positive_bilinear_form
    (B : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ)
    (hpos : ∀ v : ℝ, v ≠ 0 → 0 < B v v)
    (hinv : ∀ t v : ℝ, B (Real.exp t * v) (Real.exp t * v) = B v v) : False := by
  have h := hinv (Real.log 2) 1
  rw [Real.exp_log (by norm_num : (2 : ℝ) > 0)] at h
  have h' : B (2 : ℝ) 2 = B 1 1 := by simpa using h
  have hfirst : B (2 : ℝ) = (2 : ℝ) • B 1 := by
    simpa using map_smul B (2 : ℝ) 1
  have hsecond : (B 1) (2 : ℝ) = 2 * B 1 1 := by
    simpa [smul_eq_mul] using map_smul (B 1) 2 1
  have hbil : B (2 : ℝ) 2 = 4 * B 1 1 := by
    calc
      B (2 : ℝ) 2 = ((2 : ℝ) • B 1) 2 := by rw [hfirst]
      _ = 2 * B 1 2 := by simp
      _ = 2 * (2 * B 1 1) := by rw [hsecond]
      _ = 4 * B 1 1 := by ring
  rw [hbil] at h'
  have hstrict := hpos 1 (by norm_num)
  nlinarith

end DifferentialGeometry.FlowsAndSymmetries

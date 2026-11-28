module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace AsymptoticMethods.AsymptoticIntegrals

open Filter Asymptotics
open scoped Topology Asymptotics

/-- The Laplace-type integral on a compact interval, as defined in the chapter. -/
@[book_ref "am15-u2-def-laplace"]
noncomputable def laplaceIntegral (a b lam : ℝ) (f g : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, Real.exp (lam * f x) * g x

/-- A `C²` function has a nondegenerate interior global maximum at `x₀` when
`x₀` is strictly interior, strictly dominates every other point of `[a,b]`,
and its first and second derivatives satisfy the stated criticality and
negative-curvature conditions. -/
@[book_ref "am15-u2-def-laplace"]
def IsNondegenerateInteriorMaximum (a b : ℝ) (f : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ContDiffOn ℝ 2 f (Set.Icc a b) ∧
    a < x₀ ∧ x₀ < b ∧
    (∀ x ∈ Set.Icc a b, x ≠ x₀ → f x < f x₀) ∧
    deriv f x₀ = 0 ∧ deriv (deriv f) x₀ < 0

/-- The exact Gaussian prototype from the local-scaling example. -/
noncomputable def gaussianPrototype (lam : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, Real.exp (-lam * x ^ 2)

/-- The chapter's substitution `y = √lam x` gives an exact finite-interval
scaling identity for the Gaussian prototype. -/
@[book_ref "am15-u2-ex-gaussian-laplace"]
theorem gaussianPrototype_scaled (lam : ℝ) (hlam : 0 < lam) :
    gaussianPrototype lam = (Real.sqrt lam)⁻¹ *
      (∫ y in -Real.sqrt lam..Real.sqrt lam, Real.exp (-y ^ 2)) := by
  have hsqrt : Real.sqrt lam ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hlam)
  have hfun : (fun x : ℝ => Real.exp (-lam * x ^ 2)) =
      (fun x => Real.exp (-(x * Real.sqrt lam) ^ 2)) := by
    funext x
    congr 1
    rw [mul_pow, Real.sq_sqrt hlam.le]
    ring
  rw [gaussianPrototype, hfun, intervalIntegral.integral_comp_mul_right
    (f := fun y : ℝ => Real.exp (-y ^ 2)) (a := -1) (b := 1)
    (c := Real.sqrt lam) hsqrt]
  simp [smul_eq_mul]

/-- A point of a `C²` real phase is nondegenerate stationary precisely when
its first derivative vanishes and its second derivative is nonzero. -/
@[book_ref "am15-u2-def-stationary"]
def IsNondegenerateStationaryPoint (φ : ℝ → ℝ) (x₀ : ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ deriv φ x₀ = 0 ∧ deriv (deriv φ) x₀ ≠ 0

/-- The two signs of the quadratic Fresnel phase. -/
@[book_ref "am15-u2-def-stationary"]
abbrev FresnelSign := {σ : ℝ // σ = -1 ∨ σ = 1}

/-- The Gaussian-damped integral whose limit defines the oscillatory Fresnel
integral in the chapter. -/
@[book_ref "am15-u2-def-stationary"]
noncomputable def fresnelDampingIntegral (lam : {x : ℝ // 0 < x})
    (σ : FresnelSign) (η : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp
    ((Complex.I * (lam.val * σ.val / 2) - η) * (t : ℂ) ^ 2)

/-- The closed-form value stated for the Fresnel integral. -/
@[book_ref "am15-u2-def-stationary"]
noncomputable def fresnelClosedForm (lam : {x : ℝ // 0 < x}) (σ : FresnelSign) : ℂ :=
  (Real.sqrt (2 * Real.pi / lam.val) : ℂ) *
    Complex.exp (Complex.I * (Real.pi * σ.val / 4))

/-- The cubic phase used in the two-stationary-points exercise. -/
noncomputable def cubicPhase (x : ℝ) : ℝ := x ^ 3 / 3 - x

/-- Its critical points are exactly `-1` and `1`. -/
@[book_ref "am15-u2-exer-two-stationary"]
theorem cubicPhase_stationaryPoints (x : ℝ) :
    deriv cubicPhase x = 0 ↔ x = -1 ∨ x = 1 := by
  have hderiv : deriv cubicPhase x = x ^ 2 - 1 := by
    have hpoly : DifferentiableAt ℝ (fun y : ℝ => y ^ 3 / 3) x := by fun_prop
    change deriv ((fun y : ℝ => y ^ 3 / 3) - id) x = x ^ 2 - 1
    rw [deriv_sub hpoly differentiableAt_id, deriv_div_const, deriv_pow_field, deriv_id]
    norm_num
  rw [hderiv]
  constructor
  · intro hx
    have hfactor : (x - 1) * (x + 1) = 0 := by nlinarith [hx]
    rcases mul_eq_zero.mp hfactor with h | h
    · right
      linarith
    · left
      linarith
  · rintro (rfl | rfl) <;> norm_num

/-- A steepest-descent path is a smooth regular local curve through a
holomorphic critical point, with constant imaginary phase, strict real-part
decay, and the specified quadratic local normal form. -/
@[book_ref "am15-u2-def-steepest"]
def IsSteepestDescentPath (Φ : ℂ → ℂ) (z : ℝ → ℂ) (z₀ : ℂ) : Prop :=
  deriv Φ z₀ = 0 ∧
    (∃ r > 0, ∀ w ∈ Metric.ball z₀ r, DifferentiableAt ℂ Φ w) ∧
    ∃ s₀ > 0,
      ContDiffOn ℝ ⊤ z (Set.Ioo (-s₀) s₀) ∧
      z 0 = z₀ ∧ deriv z 0 ≠ 0 ∧
      (∀ s ∈ Set.Ioo (-s₀) s₀, (Φ (z s)).im = (Φ z₀).im) ∧
      (∀ s ∈ Set.Ioo (-s₀) s₀, s ≠ 0 → (Φ (z s)).re < (Φ z₀).re) ∧
      ∃ q : ℝ, 0 < q ∧ IsBigO (𝓝 (0 : ℝ))
        (fun s : ℝ => Φ (z s) - Φ z₀ + (↑(q / 2) : ℂ) * (↑s : ℂ) ^ 2)
        (fun s : ℝ => (↑s : ℂ) ^ 3)

/-- The finite singularities of `1 / (1 + z²)` are at `i` and `-i`. -/
@[book_ref "am15-u2-exer-contour"]
theorem contourDenominator_zeros (z : ℂ) :
    1 + z ^ 2 = 0 ↔ z = Complex.I ∨ z = -Complex.I := by
  constructor
  · intro hz
    have hz' : z ^ 2 + 1 = 0 := by simpa [add_comm] using hz
    have hfactor : (z - Complex.I) * (z + Complex.I) = 0 := by
      calc
        (z - Complex.I) * (z + Complex.I) = z ^ 2 - Complex.I ^ 2 := by ring
        _ = z ^ 2 + 1 := by rw [Complex.I_sq]; ring
        _ = 0 := hz'
    rcases mul_eq_zero.mp hfactor with h | h
    · left
      exact sub_eq_zero.mp h
    · right
      exact eq_neg_of_add_eq_zero_right (by simpa [add_comm] using h)
  · rintro (rfl | rfl) <;> simp [Complex.I_sq]

end AsymptoticMethods.AsymptoticIntegrals

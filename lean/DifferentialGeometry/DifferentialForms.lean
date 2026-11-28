module

public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib
public meta import WebMeta


/-
Checked companion for Chapter 2. Mathlib's current `extDeriv` is defined for
forms on a normed vector space, represented as a function into continuous
alternating maps. This module does not claim a bundled differential-form API
for arbitrary smooth manifolds.
-/

@[expose] public section

open Filter ContinuousAlternatingMap Set
open scoped Topology

namespace DifferentialGeometry.DifferentialForms

variable {𝕜 E F : Type*}
  [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ} {r : WithTop ℕ∞}
  {ω : E → E [⋀^Fin n]→L[𝕜] F}

-- BEGIN: dg-extderiv
/-- On a normed vector space, `d²ω=0` for forms with at least two derivatives. -/
theorem extDeriv_squared_eq_zero
    (hω : ContDiff 𝕜 r ω) (hr : minSmoothness 𝕜 2 ≤ r) :
    extDeriv (extDeriv ω) = 0 :=
  extDeriv_extDeriv hω hr
-- END: dg-extderiv

end DifferentialGeometry.DifferentialForms



@[expose] public section

namespace DifferentialGeometry.DifferentialForms

/-- The covector on `ℝ³` with coordinate coefficients `a`. -/
def covector3 (a v : Fin 3 → ℝ) : ℝ :=
  a 0 * v 0 + a 1 * v 1 + a 2 * v 2

/-- The normalized wedge of two covectors on `ℝ³`, evaluated on two vectors. -/
def wedge2Covectors3 (a b v w : Fin 3 → ℝ) : ℝ :=
  covector3 a v * covector3 b w - covector3 a w * covector3 b v

/-- In coordinates, the wedge of two covectors has the cross-product coefficients. -/
@[book_ref "dg-ex-wedge-r3"]
theorem wedge2Covectors3_coordinate_expansion (a b v w : Fin 3 → ℝ) :
    wedge2Covectors3 a b v w =
      (a 1 * b 2 - a 2 * b 1) * (v 1 * w 2 - v 2 * w 1) +
        (a 2 * b 0 - a 0 * b 2) * (v 2 * w 0 - v 0 * w 2) +
        (a 0 * b 1 - a 1 * b 0) * (v 0 * w 1 - v 1 * w 0) := by
  simp only [wedge2Covectors3, covector3]
  ring

/-- The angular one-form `(-y dx + x dy)/(x² + y²)` applied to a tangent vector. -/
noncomputable def polarAngleForm (p v : ℝ × ℝ) : ℝ :=
  (-p.2 / (p.1 ^ 2 + p.2 ^ 2)) * v.1 + (p.1 / (p.1 ^ 2 + p.2 ^ 2)) * v.2

/-- The point and velocity of the radius-`R` circle parametrization. -/
noncomputable def circlePoint (R t : ℝ) : ℝ × ℝ := (R * Real.cos t, R * Real.sin t)
noncomputable def circleVelocity (R t : ℝ) : ℝ × ℝ := (-R * Real.sin t, R * Real.cos t)

/-- Pulling back the polar-angle form to the circle gives the coefficient of `dt`. -/
@[book_ref "dg-ex-polar-form"]
theorem polarAngleForm_on_circle (R t : ℝ) (hR : R ≠ 0) :
    polarAngleForm (circlePoint R t) (circleVelocity R t) = 1 := by
  have hden : (R * Real.cos t) ^ 2 + (R * Real.sin t) ^ 2 = R ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq t]
  simp only [polarAngleForm, circlePoint, circleVelocity]
  rw [hden]
  field_simp [pow_ne_zero 2 hR]
  nlinarith [Real.sin_sq_add_cos_sq t]

/-- Coordinate formula for the exterior derivative of a one-form on `ℝ²`. -/
noncomputable def exteriorDerivativeOneFormCoefficientR2 (P Q : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s => Q s y) x - deriv (fun s => P x s) y

/-- Coefficients of the radial primitive of `dx ∧ dy` on `ℝ²`. -/
noncomputable def radialPrimitiveP (_x y : ℝ) : ℝ := -y / 2
noncomputable def radialPrimitiveQ (x _y : ℝ) : ℝ := x / 2

/-- The radial primitive `½(x dy - y dx)` differentiates to `dx ∧ dy`. -/
@[book_ref "dg-ex-poincare-explicit"]
theorem exteriorDerivative_radialPrimitiveR2 (x y : ℝ) :
    exteriorDerivativeOneFormCoefficientR2 radialPrimitiveP radialPrimitiveQ x y = 1 := by
  have hq : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) x := by
    simpa using (hasDerivAt_id x).div_const 2
  have hp : HasDerivAt (fun s : ℝ => -s / 2) (-1 / 2) y := by
    simpa using ((hasDerivAt_id y).neg.div_const 2)
  change deriv (fun s : ℝ => s / 2) x - deriv (fun s : ℝ => -s / 2) y = 1
  rw [hq.deriv, hp.deriv]
  norm_num

end DifferentialGeometry.DifferentialForms

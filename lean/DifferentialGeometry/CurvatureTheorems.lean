module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace DifferentialGeometry.CurvatureTheorems

/-- The arclength parametrization of the positively oriented Euclidean circle of radius `R`. -/
noncomputable def euclideanCirclePosition (R s : ℝ) : ℝ × ℝ :=
  (R * Real.cos (s / R), R * Real.sin (s / R))

/-- The unit tangent to the positively oriented Euclidean circle of radius `R`. -/
noncomputable def euclideanCircleUnitTangent (R s : ℝ) : ℝ × ℝ :=
  (-Real.sin (s / R), Real.cos (s / R))

/-- Positive rotation by a right angle in the oriented Euclidean plane. -/
def rotateByPositiveQuarterTurn (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)

/-- The Euclidean inner product in the standard coordinates on the plane. -/
def euclideanDot (v w : ℝ × ℝ) : ℝ := v.1 * w.1 + v.2 * w.2

/-- The arclength parametrization of a positively oriented circle has its stated unit tangent. -/
@[book_ref "dg-extB-ex-gauss-bonnet-disk"]
theorem euclideanCirclePosition_hasDerivAt (R : ℝ) (hR : 0 < R) (s : ℝ) :
    HasDerivAt (euclideanCirclePosition R) (euclideanCircleUnitTangent R s) s := by
  have harg : HasDerivAt (fun u : ℝ => u / R) (1 / R) s :=
    (hasDerivAt_id s).div_const R
  have hcos := (Real.hasDerivAt_cos (s / R)).comp s harg
  have hsin := (Real.hasDerivAt_sin (s / R)).comp s harg
  have h₁ : HasDerivAt (fun u : ℝ => R * Real.cos (u / R))
      (-Real.sin (s / R)) s := by
    convert (hasDerivAt_const s R).mul hcos using 1
    · ext u
      rfl
    · field_simp [ne_of_gt hR]
      ring
  have h₂ : HasDerivAt (fun u : ℝ => R * Real.sin (u / R))
      (Real.cos (s / R)) s := by
    convert (hasDerivAt_const s R).mul hsin using 1
    · ext u
      rfl
    · field_simp [ne_of_gt hR]
      ring
  change HasDerivAt (fun u : ℝ =>
    (R * Real.cos (u / R), R * Real.sin (u / R))) _ _
  exact h₁.prodMk h₂

/-- Along the positively oriented circle, the tangent acceleration is `J T / R`. -/
@[book_ref "dg-extB-ex-gauss-bonnet-disk"]
theorem euclideanCircleUnitTangent_hasDerivAt (R s : ℝ) :
    HasDerivAt (euclideanCircleUnitTangent R)
      ((rotateByPositiveQuarterTurn (euclideanCircleUnitTangent R s)).1 / R,
       (rotateByPositiveQuarterTurn (euclideanCircleUnitTangent R s)).2 / R) s := by
  have harg : HasDerivAt (fun u : ℝ => u / R) (1 / R) s :=
    (hasDerivAt_id s).div_const R
  have hsin := (Real.hasDerivAt_sin (s / R)).comp s harg
  have hcos := (Real.hasDerivAt_cos (s / R)).comp s harg
  have h₁ : HasDerivAt (fun u : ℝ => -Real.sin (u / R))
      (-Real.cos (s / R) / R) s := by
    convert hsin.neg using 1
    · ext u
      rfl
    · simp only [div_eq_mul_inv]
      ring
  have h₂ : HasDerivAt (fun u : ℝ => Real.cos (u / R))
      (-Real.sin (s / R) / R) s := by
    convert hcos using 1
    · ext u
      rfl
    · simp only [div_eq_mul_inv]
      ring
  change HasDerivAt (fun u : ℝ =>
    (-Real.sin (u / R), Real.cos (u / R)))
    (-Real.cos (s / R) / R, -Real.sin (s / R) / R) s
  exact h₁.prodMk h₂

/-- The signed geodesic curvature of the positively oriented Euclidean circle. -/
noncomputable def euclideanCircleSignedGeodesicCurvature (R s : ℝ) : ℝ :=
  euclideanDot (deriv (fun u : ℝ => euclideanCircleUnitTangent R u) s)
    (rotateByPositiveQuarterTurn (euclideanCircleUnitTangent R s))

/-- The signed geodesic curvature of the radius-`R` circle is `1 / R`. -/
@[book_ref "dg-extB-ex-gauss-bonnet-disk"]
theorem euclideanCircle_signedGeodesicCurvature (R : ℝ) (hR : 0 < R) (s : ℝ) :
    euclideanCircleSignedGeodesicCurvature R s = 1 / R := by
  unfold euclideanCircleSignedGeodesicCurvature
  rw [(euclideanCircleUnitTangent_hasDerivAt R s).deriv]
  simp only [euclideanDot, rotateByPositiveQuarterTurn, euclideanCircleUnitTangent]
  field_simp [ne_of_gt hR]
  nlinarith [Real.sin_sq_add_cos_sq (s / R)]

end DifferentialGeometry.CurvatureTheorems

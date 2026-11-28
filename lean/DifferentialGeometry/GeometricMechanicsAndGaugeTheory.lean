module

public import Mathlib
public meta import WebMeta
public import DifferentialGeometry.DifferentialForms



@[expose] public section

namespace DifferentialGeometry.GeometricMechanicsAndGaugeTheory

/-- The local real connection form `x dy` from the abelian gauge example, written by its coordinate coefficients. -/
def abelianConnectionP (_x _y : ℝ) : ℝ := 0
def abelianConnectionQ (x _y : ℝ) : ℝ := x

/-- The gauge parameter `χ = xy` used in the worked abelian gauge change. -/
def abelianGaugeParameter (x y : ℝ) : ℝ := x * y

/-- Coordinate coefficients of `a + dχ`, defined using the actual one-variable derivatives of `χ`. -/
noncomputable def changedConnectionP (x y : ℝ) : ℝ :=
  deriv (fun s => abelianGaugeParameter s y) x
noncomputable def changedConnectionQ (x y : ℝ) : ℝ :=
  abelianConnectionQ x y + deriv (fun s => abelianGaugeParameter x s) y

/-- The gauge change in the example has coefficients `y dx + 2x dy`. -/
@[book_ref "dg-extE-ex-gauge-change"]
theorem abelianGaugeChange_coefficients (x y : ℝ) :
    changedConnectionP x y = y ∧ changedConnectionQ x y = 2 * x := by
  constructor
  · simp [changedConnectionP, abelianGaugeParameter]
  · simp [changedConnectionQ, abelianConnectionQ, abelianGaugeParameter]
    ring

/-- The curvature coefficient of `x dy` and of its gauge transform `y dx + 2x dy` is one. -/
@[book_ref "dg-extE-ex-gauge-change"]
theorem abelianGaugeChange_preserves_curvature (x y : ℝ) :
    DifferentialGeometry.DifferentialForms.exteriorDerivativeOneFormCoefficientR2
        abelianConnectionP abelianConnectionQ x y =
      DifferentialGeometry.DifferentialForms.exteriorDerivativeOneFormCoefficientR2
        changedConnectionP changedConnectionQ x y := by
  simp [DifferentialGeometry.DifferentialForms.exteriorDerivativeOneFormCoefficientR2,
    abelianConnectionP, abelianConnectionQ, changedConnectionP, changedConnectionQ,
    abelianGaugeParameter, deriv_const_mul_id, deriv_const]

/-- Radial and angular momenta in polar cotangent coordinates, as in the reduction exercise. -/
noncomputable def radialMomentum (x y px py r : ℝ) : ℝ := (x * px + y * py) / r
def planarAngularMomentum (x y px py : ℝ) : ℝ := x * py - y * px

/-- The polar cotangent coordinate change reconstructs both Cartesian momentum components. -/
@[book_ref "dg-extE-exercise-reduction"]
theorem polarMomentum_reconstruction (x y px py r : ℝ) (hr : 0 < r)
    (hr2 : r ^ 2 = x ^ 2 + y ^ 2) :
    radialMomentum x y px py r * (x / r) - planarAngularMomentum x y px py * (y / r ^ 2) = px ∧
      radialMomentum x y px py r * (y / r) + planarAngularMomentum x y px py * (x / r ^ 2) = py := by
  have hrne : r ≠ 0 := ne_of_gt hr
  constructor
  · unfold radialMomentum planarAngularMomentum
    field_simp [hrne]
    rw [hr2]
    ring
  · unfold radialMomentum planarAngularMomentum
    field_simp [hrne]
    rw [hr2]
    ring

/-- The polar kinetic-energy identity that produces the centrifugal term after fixing angular momentum. -/
@[book_ref "dg-extE-ex-reduced-particle"]
theorem planarKineticEnergy_polar (x y px py r m : ℝ) (hr : 0 < r)
    (hr2 : r ^ 2 = x ^ 2 + y ^ 2) (hm : 0 < m) :
    (px ^ 2 + py ^ 2) / (2 * m) =
      (radialMomentum x y px py r) ^ 2 / (2 * m) +
        (planarAngularMomentum x y px py) ^ 2 / (2 * m * r ^ 2) := by
  have hrne : r ≠ 0 := ne_of_gt hr
  have hpoly : (x * px + y * py) ^ 2 + (x * py - y * px) ^ 2 =
      (x ^ 2 + y ^ 2) * (px ^ 2 + py ^ 2) := by ring
  unfold radialMomentum planarAngularMomentum
  field_simp [hrne, ne_of_gt hm]
  nlinarith [hpoly, hr2]

/-- The cotangent coordinates on the plane, ordered as `(x, y, pₓ, pᵧ)`. -/
structure PlanarPhasePoint where
  x : ℝ
  y : ℝ
  px : ℝ
  py : ℝ

/-- The angular momentum function for the cotangent lift of planar rotations. -/
def angularMomentumFunction (z : PlanarPhasePoint) : ℝ := z.x * z.py - z.y * z.px

/-- The four coordinate partial derivatives of the angular momentum function. -/
noncomputable def angularMomentumXDerivative (z : PlanarPhasePoint) : ℝ :=
  deriv (fun s => angularMomentumFunction { z with x := s }) z.x
noncomputable def angularMomentumYDerivative (z : PlanarPhasePoint) : ℝ :=
  deriv (fun s => angularMomentumFunction { z with y := s }) z.y
noncomputable def angularMomentumPxDerivative (z : PlanarPhasePoint) : ℝ :=
  deriv (fun s => angularMomentumFunction { z with px := s }) z.px
noncomputable def angularMomentumPyDerivative (z : PlanarPhasePoint) : ℝ :=
  deriv (fun s => angularMomentumFunction { z with py := s }) z.py

/-- The differential of angular momentum, evaluated on a tangent vector in these coordinates. -/
noncomputable def angularMomentumDifferential (z v : PlanarPhasePoint) : ℝ :=
  angularMomentumXDerivative z * v.x + angularMomentumYDerivative z * v.y +
    angularMomentumPxDerivative z * v.px + angularMomentumPyDerivative z * v.py

/-- The canonical cotangent symplectic form on the plane, evaluated on two tangent vectors. -/
def canonicalSymplecticPairing (u v : PlanarPhasePoint) : ℝ :=
  u.x * v.px - u.px * v.x + u.y * v.py - u.py * v.y

/-- The infinitesimal cotangent-lifted rotation field used in the angular momentum example. -/
def planarRotationGenerator (z : PlanarPhasePoint) : PlanarPhasePoint :=
  ⟨-z.y, z.x, -z.py, z.px⟩

/-- Contracting the canonical symplectic form with the rotation generator gives `dJ`. -/
@[book_ref "dg-extE-ex-angular-momentum"]
theorem angularMomentum_contraction (z v : PlanarPhasePoint) :
    canonicalSymplecticPairing (planarRotationGenerator z) v = angularMomentumDifferential z v := by
  simp [canonicalSymplecticPairing, planarRotationGenerator, angularMomentumDifferential,
    angularMomentumXDerivative, angularMomentumYDerivative, angularMomentumPxDerivative,
    angularMomentumPyDerivative, angularMomentumFunction, deriv_const_mul_id, deriv_const]
  ring

end DifferentialGeometry.GeometricMechanicsAndGaugeTheory

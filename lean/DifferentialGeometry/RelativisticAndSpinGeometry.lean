module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace DifferentialGeometry.RelativisticAndSpinGeometry

/-- The closed future cone in a time axis and a positive-definite spatial space. -/
@[book_ref "dg-extD-ex-light-cone"]
def futureCausalCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set (ℝ × E) := {v | ‖v.2‖ ≤ v.1}

/-- The standard future cone is closed. -/
@[book_ref "dg-extD-prop-cone-convex"]
theorem futureCausalCone_isClosed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsClosed (futureCausalCone (E := E)) := by
  dsimp [futureCausalCone]
  exact isClosed_le (continuous_norm.comp continuous_snd) continuous_fst

/-- The sum of two future-causal Minkowski vectors is future causal. -/
@[book_ref "dg-extD-prop-cone-convex"]
theorem futureCausalCone_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v w : ℝ × E}
    (hv : v ∈ futureCausalCone) (hw : w ∈ futureCausalCone) :
    v + w ∈ futureCausalCone := by
  change ‖v.2 + w.2‖ ≤ v.1 + w.1
  exact (norm_add_le _ _).trans (add_le_add hv hw)

/-- Convexity of the closed future cone in the standard Lorentz vector space. -/
@[book_ref "dg-extD-prop-cone-convex"]
theorem futureCausalCone_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Convex ℝ (futureCausalCone (E := E)) := by
  rw [convex_iff_add_mem]
  intro v hv w hw a b ha hb hab
  change ‖a • v.2 + b • w.2‖ ≤ a * v.1 + b * w.1
  calc
    ‖a • v.2 + b • w.2‖ ≤ ‖a • v.2‖ + ‖b • w.2‖ := norm_add_le _ _
    _ = a * ‖v.2‖ + b * ‖w.2‖ := by simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * v.1 + b * w.1 :=
      add_le_add (mul_le_mul_of_nonneg_left hv ha) (mul_le_mul_of_nonneg_left hw hb)

/-- The Minkowski quadratic form in coordinates of signature `(-,+,+,+)`. -/
@[book_ref "dg-extD-ex-minkowski"]
def minkowskiQuadratic (v : Fin 4 → ℝ) : ℝ :=
  -(v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2

/-- The norm classification asked for in the local-frame exercise. -/
@[book_ref "dg-extD-ex-local-causal-types"]
theorem local_frame_causal_classification :
    minkowskiQuadratic ![2, 1, 1, 1] = -1 ∧
      minkowskiQuadratic ![1, 1, 0, 0] = 0 ∧
      minkowskiQuadratic ![1, 2, 0, 0] = 3 ∧
      ( ![2, 1, 1, 1] : Fin 4 → ℝ) 0 > 0 ∧
      ( ![1, 1, 0, 0] : Fin 4 → ℝ) 0 > 0 := by
  norm_num [minkowskiQuadratic]

/-- The Lorentz quadratic form on a time-space pair. -/
def lorentzQuadratic (v : ℝ × ℝ) : ℝ := -(v.1) ^ 2 + (v.2) ^ 2

/-- The boost of rapidity `χ` in the `(t,x)` plane, with the chapter's sign convention. -/
noncomputable def lorentzBoost (χ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cosh χ * v.1 - Real.sinh χ * v.2,
    -Real.sinh χ * v.1 + Real.cosh χ * v.2)

/-- The boost preserves the Minkowski quadratic form in the `(t,x)` plane. -/
@[book_ref "dg-extD-ex-boost"]
theorem lorentzBoost_preserves_quadratic (χ : ℝ) (v : ℝ × ℝ) :
    lorentzQuadratic (lorentzBoost χ v) = lorentzQuadratic v := by
  dsimp [lorentzQuadratic, lorentzBoost]
  nlinarith [Real.cosh_sq_sub_sinh_sq χ]

/-- The boost sends the two null directions to positive multiples of themselves. -/
@[book_ref "dg-extD-ex-boost-exercise"]
theorem lorentzBoost_null_directions (χ : ℝ) :
    lorentzBoost χ (1, 1) = (Real.exp (-χ), Real.exp (-χ)) ∧
      lorentzBoost χ (1, -1) = (Real.exp χ, -Real.exp χ) := by
  constructor
  · apply Prod.ext
    · simp [lorentzBoost, Real.cosh_sub_sinh]
    · calc
        -Real.sinh χ * 1 + Real.cosh χ * 1 = Real.cosh χ - Real.sinh χ := by ring
        _ = Real.exp (-χ) := Real.cosh_sub_sinh χ
  · apply Prod.ext
    · calc
        Real.cosh χ * 1 - Real.sinh χ * (-1) = Real.cosh χ + Real.sinh χ := by ring
        _ = Real.exp χ := Real.cosh_add_sinh χ
    · calc
        -Real.sinh χ * 1 + Real.cosh χ * (-1) = -(Real.cosh χ + Real.sinh χ) := by ring
        _ = -Real.exp χ := by rw [Real.cosh_add_sinh χ]

/-- The hyperbolic identity used in the Lorentz-boost calculation. -/
@[book_ref "dg-extD-ex-boost"]
theorem lorentzBoost_determinant_identity (χ : ℝ) :
    Real.cosh χ * Real.cosh χ - Real.sinh χ * Real.sinh χ = 1 := by
  nlinarith [Real.cosh_sq_sub_sinh_sq χ]

/-- Null-coordinate expressions for the boost. -/
theorem lorentzBoost_lightCone_coordinates (χ : ℝ) (v : ℝ × ℝ) :
    (lorentzBoost χ v).1 + (lorentzBoost χ v).2 =
        Real.exp (-χ) * (v.1 + v.2) ∧
      (lorentzBoost χ v).1 - (lorentzBoost χ v).2 =
        Real.exp χ * (v.1 - v.2) := by
  constructor
  · dsimp [lorentzBoost]
    calc
      Real.cosh χ * v.1 - Real.sinh χ * v.2 +
          (-Real.sinh χ * v.1 + Real.cosh χ * v.2) =
          (Real.cosh χ - Real.sinh χ) * (v.1 + v.2) := by ring
      _ = Real.exp (-χ) * (v.1 + v.2) := by rw [Real.cosh_sub_sinh]
  · dsimp [lorentzBoost]
    calc
      Real.cosh χ * v.1 - Real.sinh χ * v.2 -
          (-Real.sinh χ * v.1 + Real.cosh χ * v.2) =
          (Real.cosh χ + Real.sinh χ) * (v.1 - v.2) := by ring
      _ = Real.exp χ * (v.1 - v.2) := by rw [Real.cosh_add_sinh]

/-- Every future-causal vector stays in the future cone under the boost. -/
@[book_ref "dg-extD-ex-boost"]
theorem lorentzBoost_preserves_future_cone (χ : ℝ) (v : ℝ × ℝ)
    (hv : |v.2| ≤ v.1) : |(lorentzBoost χ v).2| ≤ (lorentzBoost χ v).1 := by
  have hv' := abs_le.mp hv
  have hplus : 0 ≤ v.1 + v.2 := by linarith [hv'.1]
  have hminus : 0 ≤ v.1 - v.2 := by linarith [hv'.2]
  have hplus' : 0 ≤ (lorentzBoost χ v).1 + (lorentzBoost χ v).2 := by
    rw [(lorentzBoost_lightCone_coordinates χ v).1]
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) hplus
  have hminus' : 0 ≤ (lorentzBoost χ v).1 - (lorentzBoost χ v).2 := by
    rw [(lorentzBoost_lightCone_coordinates χ v).2]
    exact mul_nonneg (le_of_lt (Real.exp_pos _)) hminus
  rw [abs_le]
  constructor <;> linarith

/-- A future-timelike vector has positive time component after every boost. -/
@[book_ref "dg-extD-ex-boost"]
theorem lorentzBoost_preserves_future_timelike_time (χ : ℝ) (v : ℝ × ℝ)
    (hv : |v.2| < v.1) : 0 < (lorentzBoost χ v).1 := by
  have hv' := abs_lt.mp hv
  have hplus : 0 < v.1 + v.2 := by linarith [hv'.1]
  have hminus : 0 < v.1 - v.2 := by linarith [hv'.2]
  have hplus' : 0 < (lorentzBoost χ v).1 + (lorentzBoost χ v).2 := by
    rw [(lorentzBoost_lightCone_coordinates χ v).1]
    exact mul_pos (Real.exp_pos _) hplus
  have hminus' : 0 < (lorentzBoost χ v).1 - (lorentzBoost χ v).2 := by
    rw [(lorentzBoost_lightCone_coordinates χ v).2]
    exact mul_pos (Real.exp_pos _) hminus
  linarith

/-- The Clifford algebra with the sign convention `v² = -g(v,v)`. -/
@[book_ref "dg-extD-def-clifford"]
abbrev RelativisticCliffordAlgebra {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : QuadraticForm ℝ V) (_hg : g.Nondegenerate) := CliffordAlgebra (-g)

/-- The generating vectors square to minus their metric quadratic form. -/
@[book_ref "dg-extD-def-clifford"]
theorem relativisticClifford_square {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : QuadraticForm ℝ V) (hg : g.Nondegenerate) (v : V) :
    let A := RelativisticCliffordAlgebra g hg
    CliffordAlgebra.ι (-g) v * CliffordAlgebra.ι (-g) v =
      algebraMap ℝ A (-g v) := by
  exact CliffordAlgebra.ι_sq_scalar (-g) v

/-- The Clifford anticommutator is the negative polarization of the metric form. -/
@[book_ref "dg-extD-def-clifford"]
theorem relativisticClifford_anticommutator {V : Type*} [AddCommGroup V] [Module ℝ V]
    (g : QuadraticForm ℝ V) (hg : g.Nondegenerate) (v w : V) :
    CliffordAlgebra.ι (-g) v * CliffordAlgebra.ι (-g) w +
        CliffordAlgebra.ι (-g) w * CliffordAlgebra.ι (-g) v =
      algebraMap ℝ (RelativisticCliffordAlgebra g hg)
        (-QuadraticMap.polar g v w) := by
  rw [CliffordAlgebra.ι_mul_ι_add_swap]
  congr 1
  change QuadraticMap.polar (-(g : V → ℝ)) v w =
    -QuadraticMap.polar (g : V → ℝ) v w
  exact QuadraticMap.polar_neg (g : V → ℝ) v w

end DifferentialGeometry.RelativisticAndSpinGeometry

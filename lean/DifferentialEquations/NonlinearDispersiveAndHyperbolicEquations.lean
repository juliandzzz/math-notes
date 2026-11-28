module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace DifferentialEquations.NonlinearDispersiveAndHyperbolicEquations

/-!
# Nonlinear hyperbolic and dispersive methods

The elementary algebraic parts of the chapter are formalized below. The cited
endpoint inhomogeneous Strichartz theorem, the distributional entropy proof for
the rarefaction fan, the general convex-entropy sign test for shocks, and the
Schrödinger Duhamel identity are intentionally left as honest analytic gaps.
-/

/-! ## Burgers rarefaction fan -/

/- The Riemann states, including their required ordering. -/
structure BurgersRiemannData where
  uL : ℝ
  uR : ℝ
  statesOrdered : uL < uR

/-- The explicit self-similar Burgers rarefaction profile from the chapter, for
Riemann states `uL < uR` and positive time. Its branch conditions are written
using `x / t`, as in the displayed formula in the text. -/
@[book_ref "de-extD-example-rarefaction"]
noncomputable def burgersRarefaction (data : BurgersRiemannData) (x : ℝ)
    (t : {t : ℝ // 0 < t}) : ℝ :=
  if x / t.val ≤ data.uL then data.uL
  else if x / t.val < data.uR then x / t.val else data.uR

/-- On the fan sector, the rarefaction profile is the self-similar value `x / t`. -/
@[book_ref "de-extD-example-rarefaction"]
theorem burgersRarefaction_middle (data : BurgersRiemannData) (x : ℝ)
    (t : {t : ℝ // 0 < t}) (hLeft : data.uL < x / t.val)
    (hRight : x / t.val < data.uR) :
    burgersRarefaction data x t = x / t.val := by
  unfold burgersRarefaction
  simp [not_le.mpr hLeft, hRight]

/-! ## Rankine--Hugoniot speed for Burgers -/

/-- The speed forced by the Burgers Rankine--Hugoniot jump condition when the
two constant states are distinct. -/
@[book_ref "de-extD-ex-shock-entropy"]
noncomputable def burgersShockSpeed (uL uR : ℝ) : ℝ := (uL + uR) / 2

/-- The arithmetic-mean speed satisfies the Burgers Rankine--Hugoniot identity. -/
@[book_ref "de-extD-ex-shock-entropy"]
theorem burgersShockSpeed_satisfies_rankineHugoniot (uL uR : ℝ) :
    burgersShockSpeed uL uR * (uR - uL) = uR ^ 2 / 2 - uL ^ 2 / 2 := by
  unfold burgersShockSpeed
  ring

/-- For unequal states the Rankine--Hugoniot identity determines the speed. -/
@[book_ref "de-extD-ex-shock-entropy"]
theorem burgersShockSpeed_unique (uL uR s : ℝ) (hneq : uL ≠ uR)
    (hRH : s * (uR - uL) = uR ^ 2 / 2 - uL ^ 2 / 2) :
    s = burgersShockSpeed uL uR := by
  have hden : uR - uL ≠ 0 := sub_ne_zero.mpr (Ne.symm hneq)
  have hscaled := hRH
  field_simp at hscaled
  have hproduct : (s * 2 - (uL + uR)) * (uR - uL) = 0 := by
    nlinarith [hscaled]
  have hfactor : s * 2 - (uL + uR) = 0 := by
    rcases mul_eq_zero.mp hproduct with hfactor | hfactor
    · exact hfactor
    · exact (hden hfactor).elim
  unfold burgersShockSpeed
  field_simp
  nlinarith [hfactor]

/-! ## First zero of the characteristic Jacobian -/

/-- The first candidate crossing time associated with a negative minimum `m`
of `f''(u₀)u₀'`, written as `1 / (-m)`. -/
@[book_ref "de-extD-ex-gradient-blowup"]
noncomputable def characteristicCrossingTime (m : ℝ) : ℝ := 1 / (-m)

/-- If `m < 0` is a lower bound for all characteristic slopes, the Jacobian
stays positive before `1 / (-m)`. -/
@[book_ref "de-extD-ex-gradient-blowup"]
theorem characteristicJacobian_positive_before (a : ℝ → ℝ) (m : ℝ)
    (hm : m < 0) (hLower : ∀ x, m ≤ a x) (x t : ℝ)
    (htNonnegative : 0 ≤ t) (htBefore : t < characteristicCrossingTime m) :
    0 < 1 + t * a x := by
  have hden : 0 < -m := by linarith
  have hmul : t * (-m) < 1 := (lt_div_iff₀ hden).mp (by
    simpa [characteristicCrossingTime] using htBefore)
  have hbase : 0 < 1 + t * m := by nlinarith
  have hmonotone : t * m ≤ t * a x := mul_le_mul_of_nonneg_left (hLower x) htNonnegative
  linarith

/-- At a point attaining the negative minimum, the Jacobian vanishes at the
candidate crossing time. -/
@[book_ref "de-extD-ex-gradient-blowup"]
theorem characteristicJacobian_zero_at_crossing (a : ℝ → ℝ) (m x₀ : ℝ)
    (hm : m < 0) (hMin : a x₀ = m) :
    1 + characteristicCrossingTime m * a x₀ = 0 := by
  rw [hMin, characteristicCrossingTime]
  have hmne : m ≠ 0 := ne_of_lt hm
  field_simp [hmne]
  ring

/-! ## Schrödinger scaling relation -/

/-- The exponent of `λ` in the three-dimensional mixed norm under the
Schrödinger scaling `ψλ(x,t) = λ^(3/2) ψ(λx, λ²t)`. -/
noncomputable def schrScalingExponent (q r : ℝ) : ℝ := 3 / 2 - 3 / r - 2 / q

/-- Scale invariance of the mixed norm is equivalent to the admissibility
relation in the chapter, for nonzero exponents `q` and `r`. -/
@[book_ref "de-extD-ex-schr-scaling"]
theorem schrScalingExponent_zero_iff (q r : ℝ) (_hq : q ≠ 0) (_hr : r ≠ 0) :
    schrScalingExponent q r = 0 ↔ 2 / q + 3 / r = 3 / 2 := by
  unfold schrScalingExponent
  constructor <;> intro h <;> linarith

/-- The endpoint pair `(q,r) = (2,6)` satisfies the scaling relation. -/
@[book_ref "de-extD-ex-schr-scaling"]
theorem schrScalingExponent_endpoint : schrScalingExponent 2 6 = 0 := by
  norm_num [schrScalingExponent]

end DifferentialEquations.NonlinearDispersiveAndHyperbolicEquations

module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace NumericalAnalysis.ComputationalPhysics

/-!
# Computational physics: exact worked calculations

This module formalizes the finite arithmetic and two-state balance calculations
from Extended Note A. Asymptotic probability limits, general ergodicity and
homogenization theorems, symplecticity proofs, and the qualitative simulation
error-budget discussion are not replaced by proxy statements here.
-/

/-! ## Importance sampling -/

@[book_ref "na-extA-ex-mc-calc"]
private theorem uniform_integral_id : (∫ x in (0 : ℝ)..1, x) = 1 / 2 := by
  have hderiv (x : ℝ) (hx : x ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
    convert (((hasDerivAt_id x).pow 2).div_const (2 : ℝ)) using 1 <;> norm_num [pow_two]
  have hint : IntervalIntegrable (fun x : ℝ => x) MeasureTheory.volume 0 1 :=
    continuous_id.continuousOn.intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

@[book_ref "na-extA-ex-mc-calc", book_ref "na-extA-ex-importance"]
private theorem uniform_integral_sq : (∫ x in (0 : ℝ)..1, x ^ 2) = 1 / 3 := by
  have hderiv (x : ℝ) (hx : x ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
    convert (((hasDerivAt_id x).pow 3).div_const (3 : ℝ)) using 1 <;> norm_num [pow_two, pow_succ]
  have hint : IntervalIntegrable (fun x : ℝ => x ^ 2) MeasureTheory.volume 0 1 := by
    exact (continuous_id.pow 2).continuousOn.intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

@[book_ref "na-extA-ex-importance"]
private theorem uniform_integral_fourth : (∫ x in (0 : ℝ)..1, x ^ 4) = 1 / 5 := by
  have hderiv (x : ℝ) (hx : x ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t : ℝ => t ^ 5 / 5) (x ^ 4) x := by
    convert (((hasDerivAt_id x).pow 5).div_const (5 : ℝ)) using 1 <;> norm_num [pow_two, pow_succ]
  have hint : IntervalIntegrable (fun x : ℝ => x ^ 4) MeasureTheory.volume 0 1 := by
    exact (continuous_id.pow 4).continuousOn.intervalIntegrable_of_Icc (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

@[book_ref "na-extA-ex-mc-calc"]
theorem importance_uniform_integral : (∫ x in (0 : ℝ)..1, x) = 1 / 2 :=
  uniform_integral_id

@[book_ref "na-extA-ex-mc-calc"]
theorem importance_uniform_variance :
    (∫ x in (0 : ℝ)..1, x ^ 2) - (∫ x in (0 : ℝ)..1, x) ^ 2 = 1 / 12 := by
  rw [uniform_integral_sq, uniform_integral_id]
  norm_num

@[book_ref "na-extA-ex-mc-calc"]
theorem importance_proposal_weight (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    x / (2 * x) = 1 / 2 := by
  field_simp [ne_of_gt hx.1]

@[book_ref "na-extA-ex-importance"]
theorem importance_exercise_integral : (∫ x in (0 : ℝ)..1, x ^ 2) = 1 / 3 :=
  uniform_integral_sq

@[book_ref "na-extA-ex-importance"]
theorem importance_uniform_estimator_variance :
    (∫ x in (0 : ℝ)..1, x ^ 4) - (∫ x in (0 : ℝ)..1, x ^ 2) ^ 2 = 4 / 45 := by
  rw [uniform_integral_fourth, uniform_integral_sq]
  norm_num

@[book_ref "na-extA-ex-importance"]
theorem importance_exercise_proposal_weight (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    x ^ 2 / (3 * x ^ 2) = 1 / 3 := by
  field_simp [ne_of_gt hx.1]

@[book_ref "na-extA-ex-importance"]
theorem importance_exercise_weight_has_zero_deviation (x : ℝ)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : x ^ 2 / (3 * x ^ 2) - 1 / 3 = 0 := by
  have hw := importance_exercise_proposal_weight x hx
  rw [hw]
  ring

/-! ## Two-state chains -/

@[book_ref "na-extA-ex-mcmc-two-state"]
def exampleTransition (x y : Bool) : ℚ :=
  if x then (if y then 4 / 5 else 1 / 5) else (if y then 1 / 10 else 9 / 10)

@[book_ref "na-extA-ex-mcmc-two-state"]
def exampleStationaryMass (x : Bool) : ℚ := if x then 1 / 3 else 2 / 3

@[book_ref "na-extA-ex-mcmc-two-state"]
theorem example_detailed_balance : ∀ x y : Bool,
    exampleStationaryMass x * exampleTransition x y =
      exampleStationaryMass y * exampleTransition y x := by
  intro x y
  cases x <;> cases y <;> norm_num [exampleStationaryMass, exampleTransition]

@[book_ref "na-extA-ex-mcmc-two-state"]
theorem example_stationary_distribution : ∀ y : Bool,
    exampleStationaryMass false * exampleTransition false y +
      exampleStationaryMass true * exampleTransition true y = exampleStationaryMass y := by
  intro y
  cases y <;> norm_num [exampleStationaryMass, exampleTransition]

@[book_ref "na-extA-ex-mcmc"]
def exerciseTransition (x y : Bool) : ℚ :=
  if x then (if y then 3 / 5 else 2 / 5) else (if y then 1 / 5 else 4 / 5)

@[book_ref "na-extA-ex-mcmc"]
def exerciseStationaryMass (x : Bool) : ℚ := if x then 1 / 3 else 2 / 3

@[book_ref "na-extA-ex-mcmc"]
theorem exercise_detailed_balance : ∀ x y : Bool,
    exerciseStationaryMass x * exerciseTransition x y =
      exerciseStationaryMass y * exerciseTransition y x := by
  intro x y
  cases x <;> cases y <;> norm_num [exerciseStationaryMass, exerciseTransition]

@[book_ref "na-extA-ex-mcmc"]
theorem exercise_stationary_distribution : ∀ y : Bool,
    exerciseStationaryMass false * exerciseTransition false y +
      exerciseStationaryMass true * exerciseTransition true y = exerciseStationaryMass y := by
  intro y
  cases y <;> norm_num [exerciseStationaryMass, exerciseTransition]

@[book_ref "na-extA-ex-mcmc"]
def identityTransition (x y : Bool) : ℚ := if x = y then 1 else 0

@[book_ref "na-extA-ex-mcmc"]
theorem identity_detailed_balance : ∀ x y : Bool,
    exerciseStationaryMass x * identityTransition x y =
      exerciseStationaryMass y * identityTransition y x := by
  intro x y
  cases x <;> cases y <;> norm_num [identityTransition, exerciseStationaryMass]

@[book_ref "na-extA-ex-mcmc"]
theorem identity_chain_cannot_move_between_states : identityTransition false true = 0 := by
  norm_num [identityTransition]

/-! ## Velocity-Verlet arithmetic -/

@[book_ref "na-extA-ex-verlet"]
def oscillatorVerletStep (q p h : ℚ) : ℚ × ℚ :=
  let pHalf := p - (h / 2) * q
  let qNext := q + h * pHalf
  let pNext := pHalf - (h / 2) * qNext
  (qNext, pNext)

@[book_ref "na-extA-ex-verlet"]
def oscillatorEnergy (q p : ℚ) : ℚ := (q ^ 2 + p ^ 2) / 2

@[book_ref "na-extA-ex-verlet"]
theorem oscillator_verlet_step :
    oscillatorVerletStep 1 0 (1 / 10) = (199 / 200, -399 / 4000) := by
  norm_num [oscillatorVerletStep]

@[book_ref "na-extA-ex-verlet"]
theorem oscillator_verlet_energy_after_step :
    oscillatorEnergy (199 / 200) (-399 / 4000) = 15999601 / 32000000 := by
  norm_num [oscillatorEnergy]

@[book_ref "na-extA-ex-symplectic"]
theorem oscillator_verlet_does_not_preserve_energy_exactly :
    oscillatorEnergy (oscillatorVerletStep 1 0 (1 / 10)).1
      (oscillatorVerletStep 1 0 (1 / 10)).2 ≠ oscillatorEnergy 1 0 := by
  norm_num [oscillatorVerletStep, oscillatorEnergy]

/-! ## Periodic-cell effective coefficients -/

@[book_ref "na-extA-ex-homog"]
theorem two_material_effective_coefficient :
    1 / ((1 / 2 : ℚ) * 1 + (1 / 2) * (1 / 4)) = 8 / 5 := by
  norm_num

@[book_ref "na-extA-ex-homog"]
theorem two_material_arithmetic_average :
    (1 / 2 : ℚ) * 1 + (1 / 2) * 4 = 5 / 2 := by
  norm_num

@[book_ref "na-extA-ex-multiscale"]
theorem exercise_harmonic_effective_coefficient :
    1 / ((1 / 3 : ℚ) / 2 + (2 / 3) / 5) = 10 / 3 := by
  norm_num

@[book_ref "na-extA-ex-multiscale"]
theorem exercise_arithmetic_average :
    (1 / 3 : ℚ) * 2 + (2 / 3) * 5 = 4 := by
  norm_num

end NumericalAnalysis.ComputationalPhysics

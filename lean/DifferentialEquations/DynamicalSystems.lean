module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace DifferentialEquations.DynamicalSystems

open Set Filter
open scoped Topology

/-- The state space used for a real autonomous system of dimension `n`. -/
abbrev State (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The saddle-node nondegeneracy conditions in the scalar chapter statement.
The first coordinate of `F` is the state and the second is the parameter. -/
@[book_ref "de-dynamics-def-sn-pitchfork"]
def SaddleNodeThresholdCondition (F : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (fun z : ℝ × ℝ => F z.1 z.2) ∧
    F 0 0 = 0 ∧ deriv (fun x => F x 0) 0 = 0 ∧
    deriv (fun μ => F 0 μ) 0 ≠ 0 ∧
    deriv (fun x => deriv (fun y => F y 0) x) 0 ≠ 0

/-- Oddness of a scalar family with respect to its state variable. -/
def OddInState (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ x μ, F (-x) μ = -F x μ

/-- The symmetry and nondegeneracy conditions for a scalar pitchfork threshold. -/
@[book_ref "de-dynamics-def-sn-pitchfork"]
def PitchforkThresholdCondition (F : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 (fun z : ℝ × ℝ => F z.1 z.2) ∧ OddInState F ∧
    deriv (fun x => F x 0) 0 = 0 ∧
    deriv (fun x => deriv (fun μ => F x μ) 0) 0 ≠ 0 ∧
    deriv (fun x => deriv (fun y => deriv (fun z => F z 0) y) x) 0 ≠ 0

/-- The omega-limit set of a forward trajectory, as the intersection of the
closures of all forward tails. -/
@[book_ref "de-dynamics-def-omega"]
def OmegaLimitSet {n : ℕ} (U : Set (State n))
    (γ : {t : ℝ // 0 ≤ t} → U) : Set U :=
  {x | ∀ T : {t : ℝ // 0 ≤ t}, x ∈ closure (γ '' Set.Ici T)}

/-- The alpha-limit set of a backward trajectory, as the intersection of the
closures of all backward tails. -/
@[book_ref "de-dynamics-def-omega"]
def AlphaLimitSet {n : ℕ} (U : Set (State n))
    (γ : {t : ℝ // t ≤ 0} → U) : Set U :=
  {x | ∀ T : {t : ℝ // t ≤ 0}, x ∈ closure (γ '' Set.Iic T)}

/-- Hamilton's vector field in split position-momentum coordinates. -/
@[book_ref "de-dynamics-def-hamiltonian"]
noncomputable def HamiltonianVectorField {n : ℕ} (U : Set (State n × State n))
    (_hU : IsOpen U) (H : State n × State n → ℝ)
    (_hH : ContDiffOn ℝ 2 H U) (z : U) : State n × State n :=
  (gradient (fun q => H (q, z.val.2)) z.val.1,
    -gradient (fun p => H (z.val.1, p)) z.val.2)

/-- The explicit solution formula for `x' = x^2` with initial value `a`. -/
@[book_ref "de-dyn-ex1"]
noncomputable def quadraticFlow (a t : ℝ) : ℝ := a / (1 - a * t)

/-- At every time away from the pole, the explicit formula satisfies the ODE. -/
@[book_ref "de-dyn-ex1"]
theorem quadraticFlow_hasDerivAt (a t : ℝ) (h : 1 - a * t ≠ 0) :
    HasDerivAt (quadraticFlow a) (quadraticFlow a t ^ 2) t := by
  have hnum : HasDerivAt (fun _ : ℝ => a) 0 t := hasDerivAt_const t a
  have hden : HasDerivAt (fun s : ℝ => 1 - a * s) (-a) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul a) using 1
    · ext s
      simp
    · ring
  have hq := hnum.div hden h
  convert hq using 1
  · rfl
  · dsimp [quadraticFlow]
    field_simp [h]
    ring

/-- The explicit solution has the requested initial condition. -/
@[book_ref "de-dyn-ex1"]
theorem quadraticFlow_initial (a : ℝ) : quadraticFlow a 0 = a := by
  simp [quadraticFlow]

/-- The explicit solution obeys the flow law whenever the intermediate, final,
and combined-time values are all defined. -/
@[book_ref "de-dyn-ex1"]
theorem quadraticFlow_flowLaw (a s t : ℝ) (hs : 1 - a * s ≠ 0)
    (ht : 1 - quadraticFlow a s * t ≠ 0) (hst : 1 - a * (s + t) ≠ 0) :
    quadraticFlow a (s + t) = quadraticFlow (quadraticFlow a s) t := by
  have hr : 1 - a / (1 - a * s) * t ≠ 0 := by
    simpa [quadraticFlow] using ht
  have hst' : 1 - a * s - a * t ≠ 0 := by
    have heq : 1 - a * s - a * t = 1 - a * (s + t) := by ring
    rw [heq]
    exact hst
  unfold quadraticFlow
  field_simp [hs, hr, hst']
  ring

/-- A positive initial value reaches a pole in finite forward time, so this formula
does not define a global flow on all of `ℝ`. -/
@[book_ref "de-dyn-ex1"]
theorem quadraticFlow_not_global : ¬ ∀ a t : ℝ, 1 - a * t ≠ 0 := by
  intro h
  exact (h 1 1) (by norm_num)

/-- The transcritical vector field has exactly the two equilibrium branches. -/
@[book_ref "de-dyn-ex2"]
theorem transcritical_equilibria (μ : ℝ) :
    {x : ℝ | μ * x - x ^ 2 = 0} = {0, μ} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hprod : x * (μ - x) = 0 := by nlinarith [hx]
    rcases mul_eq_zero.mp hprod with h | h
    · left; exact h
    · right; nlinarith [h]
  · rintro (rfl | rfl) <;> ring

/-- The linearization derivatives of the transcritical branches are `μ` and `-μ`. -/
@[book_ref "de-dyn-ex2"]
theorem transcritical_branch_derivatives (μ : ℝ) :
    deriv (fun x : ℝ => μ * x - x ^ 2) 0 = μ ∧
      deriv (fun x : ℝ => μ * x - x ^ 2) μ = -μ := by
  have hderiv (x : ℝ) : deriv (fun y : ℝ => μ * y - y ^ 2) x = μ - 2 * x := by
    rw [deriv_fun_sub (by fun_prop) (by fun_prop)]
    simp
  constructor <;> rw [hderiv] <;> ring

/-- The derivative of the one-dimensional central-force energy vanishes at every
time along a differentiable Hamiltonian trajectory. -/
@[book_ref "de-dyn-ex4"]
theorem centralForce_energy_derivative (m : ℝ) (V : ℝ → ℝ)
    (q p : ℝ → ℝ) (t : ℝ) (hm : m ≠ 0)
    (hV : DifferentiableAt ℝ V (q t))
    (hq : HasDerivAt q (p t / m) t)
    (hp : HasDerivAt p (-deriv V (q t)) t) :
    HasDerivAt (fun s : ℝ => p s ^ 2 / (2 * m) + V (q s)) 0 t := by
  have hcomp : HasDerivAt (fun s : ℝ => V (q s))
      (deriv V (q t) * (p t / m)) t := by
    convert HasDerivAt.comp_of_eq t hV.hasDerivAt hq rfl using 1
    ext s
    rfl
  have hkin : HasDerivAt (fun s : ℝ => p s ^ 2 / (2 * m))
      ((2 : ℝ) * p t ^ (2 - 1) * (-deriv V (q t)) / (2 * m)) t := by
    simpa using (hp.pow 2).div_const (2 * m)
  have hzero :
      ((2 : ℝ) * p t ^ (2 - 1) * (-deriv V (q t)) / (2 * m)) +
        deriv V (q t) * (p t / m) = 0 := by
    norm_num
    field_simp [hm]
    ring
  have hsum := hkin.add hcomp
  convert hsum using 1
  exact hzero.symm

/-- Both example vector fields have zero derivative at their equilibrium. -/
@[book_ref "de-dyn-ex5"]
theorem zeroLinearization_examples :
    deriv (fun x : ℝ => x ^ 2) 0 = 0 ∧ deriv (fun x : ℝ => -x ^ 3) 0 = 0 := by
  constructor <;> simp

/-- The nonlinear terms in the two zero-linearization examples point in opposite
directions on the positive half-line. -/
@[book_ref "de-dyn-ex5"]
theorem zeroLinearization_signs (x : ℝ) (hx : 0 < x) : 0 < x ^ 2 ∧ -x ^ 3 < 0 := by
  constructor
  · positivity
  · exact neg_lt_zero.mpr (pow_pos hx 3)

end DifferentialEquations.DynamicalSystems

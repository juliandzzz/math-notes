module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace AsymptoticMethods.MultipleScales

open Filter Set
open MeasureTheory
open scoped Topology
noncomputable section

/-- The expanding fast-time interval corresponding to fixed slow time `T₀`. -/
@[book_ref "am15-u5-def-secular"]
def slowTimeInterval (T₀ ε : ℝ) : Set ℝ := Set.Icc 0 (T₀ / ε)

/-- A secular term has arbitrarily large magnitude arbitrarily far out in fast time,
equivalently its limsup at `+∞` is `+∞`. -/
@[book_ref "am15-u5-def-secular"]
def SecularTerm (s : ℝ → ℝ) : Prop :=
  ∀ M t₀ : ℝ, ∃ t : ℝ, t₀ ≤ t ∧ M < |s t|

@[book_ref "am15-u5-def-secular"]
theorem secular_term_large_on_slow_intervals (s : ℝ → ℝ) (hs : SecularTerm s)
    {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∀ M : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ t ∈ slowTimeInterval T₀ ε, M < |s t| := by
  intro M
  obtain ⟨t, ht, hM⟩ := hs M 1
  have htpos : 0 < t := by linarith
  refine ⟨T₀ / t, div_pos hT₀ htpos, ?_⟩
  intro ε hε hε₀
  have hprod : ε * t < T₀ := by
    have hmul := (lt_div_iff₀ htpos).mp hε₀
    nlinarith
  have htbound : t ≤ T₀ / ε := (le_div_iff₀ hε).2 (by linarith)
  exact ⟨t, ⟨le_of_lt (by linarith), htbound⟩, hM⟩

/-- The exact shifted-frequency signal from the spurious-secularity example. -/
def shiftedFrequency (ω ε t : ℝ) : ℝ := Real.cos ((1 + ω * ε) * t)

@[book_ref "am15-u5-ex-spurious-secular"]
theorem shiftedFrequency_bounded (ω ε t : ℝ) : |shiftedFrequency ω ε t| ≤ 1 := by
  exact Real.abs_cos_le_one _

/-- The slow exponential envelope for the weakly damped oscillator. -/
def dampingEnvelope (ε t : ℝ) : ℝ := Real.exp (-ε * t)

@[book_ref "am15-u5-ex-spurious-secular"]
theorem dampingEnvelope_nonnegative_and_bounded {ε t : ℝ}
    (hε : 0 ≤ ε) (ht : 0 ≤ t) : 0 < dampingEnvelope ε t ∧ dampingEnvelope ε t ≤ 1 := by
  constructor
  · exact Real.exp_pos _
  · apply Real.exp_le_one_iff.mpr
    nlinarith

/-- The two-scale approximation evaluated on the diagonal `t₀=t`, `T=εt`. -/
@[book_ref "am15-u5-def-two-scale"]
def twoScaleLift (X₀ X₁ : ℝ → ℝ → ℝ) (ε t : ℝ) : ℝ :=
  X₀ t (ε * t) + ε * X₁ t (ε * t)

/-- Partial differentiation in the fast variable, with slow time held fixed. -/
@[book_ref "am15-u5-def-two-scale"]
def D₀ (X : ℝ → ℝ → ℝ) (t₀ T : ℝ) : ℝ := deriv (fun u => X u T) t₀

/-- Partial differentiation in the slow variable, with fast time held fixed. -/
@[book_ref "am15-u5-def-two-scale"]
def D₁ (X : ℝ → ℝ → ℝ) (t₀ T : ℝ) : ℝ := deriv (X t₀) T

/-- The first-order chain-rule operator along the diagonal `T=εt`. -/
@[book_ref "am15-u5-def-two-scale"]
def Dₜ (X : ℝ → ℝ → ℝ) (ε t₀ T : ℝ) : ℝ := D₀ X t₀ T + ε * D₁ X t₀ T

/-- The second-order chain-rule expression, with the mixed partial written in `D₀D₁` order. -/
@[book_ref "am15-u5-def-two-scale"]
def DₜSquared (X : ℝ → ℝ → ℝ) (ε t₀ T : ℝ) : ℝ :=
  deriv (fun u => deriv (fun v => X v T) u) t₀ +
    2 * ε * deriv (fun u => deriv (X u) T) t₀ +
    ε ^ 2 * deriv (fun v => deriv (X t₀) v) T

/-- The leading slow amplitude in the damped-oscillator multiple-scales calculation. -/
@[book_ref "am15-u5-ex-damped"]
def dampedAmplitude (T : ℝ) : ℝ := Real.exp (-T)

@[book_ref "am15-u5-ex-damped"]
theorem dampedAmplitude_initial : dampedAmplitude 0 = 1 := by
  simp [dampedAmplitude]

@[book_ref "am15-u5-ex-damped"]
theorem dampedAmplitude_derivative (T : ℝ) : deriv dampedAmplitude T = -dampedAmplitude T := by
  have h := (Real.hasDerivAt_exp (-T)).comp T (hasDerivAt_id T).neg
  change deriv (fun t : ℝ => Real.exp (-t)) T = -Real.exp (-T)
  calc
    deriv (fun t : ℝ => Real.exp (-t)) T = Real.exp (-T) * (-1) := h.deriv
    _ = -Real.exp (-T) := by ring

/- The solvability equations are the vanishing conditions for the two resonant harmonics. -/
@[book_ref "am15-u5-ex-resonance"]
def duffingSolvabilityCondition (r r' ϕ' : ℝ) : Prop :=
  2 * r' = 0 ∧ 2 * r * ϕ' - (3 / 4 : ℝ) * r ^ 3 = 0

@[book_ref "am15-u5-ex-resonance"]
theorem duffing_phase_equations {r r' ϕ' : ℝ} (hr : 0 < r) :
    duffingSolvabilityCondition r r' ϕ' ↔ r' = 0 ∧ ϕ' = (3 / 8 : ℝ) * r ^ 2 := by
  unfold duffingSolvabilityCondition
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · linarith
    · nlinarith [h₂]
  · rintro ⟨rfl, hϕ⟩
    constructor <;> nlinarith

@[book_ref "am15-u5-ex-resonance"]
def duffingSlowPhase (a T : ℝ) : ℝ := (3 / 8 : ℝ) * a ^ 2 * T

@[book_ref "am15-u5-ex-resonance"]
theorem duffing_slow_phase_derivative (a T : ℝ) :
    deriv (duffingSlowPhase a) T = (3 / 8 : ℝ) * a ^ 2 := by
  have h := (hasDerivAt_id T).const_mul ((3 / 8 : ℝ) * a ^ 2)
  calc
    deriv (duffingSlowPhase a) T = ((3 / 8 : ℝ) * a ^ 2) * 1 := by
      change deriv (fun t : ℝ => ((3 / 8 : ℝ) * a ^ 2) * id t) T =
        ((3 / 8 : ℝ) * a ^ 2) * 1
      exact h.deriv
    _ = (3 / 8 : ℝ) * a ^ 2 := by simp

/-- A forcing is in standard averaging form with period `P` when it is periodic in fast time. -/
@[book_ref "am15-u5-def-averaging"]
def standardAveragingForm (P : ℝ) (F : ℝ → ℝ → ℝ → ℝ) : Prop :=
  0 < P ∧ ∀ z t ε, F z (t + P) ε = F z t ε

/-- The averaged vector field is the period mean of the unscaled forcing at `ε=0`. -/
@[book_ref "am15-u5-def-averaging"]
def averagedVectorField (P : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (z : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..P, F z s 0) / P

/-- Right-hand side of the associated averaged equation. -/
@[book_ref "am15-u5-def-averaging"]
def averagedRhs (P : ℝ) (F : ℝ → ℝ → ℝ → ℝ) (ε z : ℝ) : ℝ :=
  ε * averagedVectorField P F z

/-- The averaged solution in the finite-time escape example. -/
@[book_ref "am15-u5-ex-escape"]
def escapeProfile (ε t : ℝ) : ℝ := (1 - ε * t)⁻¹

@[book_ref "am15-u5-ex-escape"]
theorem escapeProfile_initial (ε : ℝ) : escapeProfile ε 0 = 1 := by
  simp [escapeProfile]

@[book_ref "am15-u5-ex-escape"]
theorem escapeProfile_satisfies_averaged_equation {ε t : ℝ}
    (hden : 1 - ε * t ≠ 0) :
    deriv (escapeProfile ε) t = ε * (escapeProfile ε t) ^ 2 := by
  have hlin : HasDerivAt (fun u : ℝ => 1 - ε * u) (-ε) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul ε) using 1
    · funext u
      rfl
    · simp
  have hinv := hlin.inv hden
  change deriv (fun u : ℝ => (1 - ε * u)⁻¹) t = _
  calc
    deriv (fun u : ℝ => (1 - ε * u)⁻¹) t = -(-ε) / (1 - ε * t) ^ 2 := hinv.deriv
    _ = ε * ((1 - ε * t)⁻¹) ^ 2 := by field_simp [hden]

@[book_ref "am15-u5-ex-escape"]
theorem escapeProfile_denominator_vanishes (ε : ℝ) (hε : ε ≠ 0) : 1 - ε * (1 / ε) = 0 := by
  field_simp
  ring

@[book_ref "am15-u5-ex-escape"]
theorem escapeProfile_unbounded_before_blowup {ε : ℝ} (hε : 0 < ε) {M : ℝ} (hM : 0 ≤ M) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 / ε ∧ M < escapeProfile ε t := by
  have hM1 : 0 < M + 1 := by linarith
  have hden : ε * (M + 1) ≠ 0 := ne_of_gt (mul_pos hε hM1)
  refine ⟨M / (ε * (M + 1)), div_nonneg hM (le_of_lt (mul_pos hε hM1)), ?_, ?_⟩
  · field_simp [hden, ne_of_gt hε]
    linarith
  · have hvalue : escapeProfile ε (M / (ε * (M + 1))) = M + 1 := by
      unfold escapeProfile
      field_simp [hden, ne_of_gt hM1, ne_of_gt hε]
      ring
    rw [hvalue]
    linarith

@[book_ref "am15-u5-rem-regime"]
theorem slow_time_on_horizon {T₀ ε : ℝ} (hε : 0 < ε) : ε * (T₀ / ε) = T₀ := by
  field_simp

/-- The exact zero-data response to resonant sine forcing. -/
@[book_ref "am15-u5-exer-secular"]
def resonantSineResponse (ε t : ℝ) : ℝ := ε / 2 * (Real.sin t - t * Real.cos t)

@[book_ref "am15-u5-exer-secular"]
def resonantSineSecularPart (ε t : ℝ) : ℝ := -(ε / 2) * t * Real.cos t

@[book_ref "am15-u5-exer-secular"]
theorem resonantSineResponse_initial (ε : ℝ) : resonantSineResponse ε 0 = 0 := by
  simp [resonantSineResponse]

@[book_ref "am15-u5-exer-secular"]
theorem resonantSineResponse_firstDerivative (ε t : ℝ) :
    deriv (resonantSineResponse ε) t = ε / 2 * t * Real.sin t := by
  have hprod := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
  have hdiff := (Real.hasDerivAt_sin t).sub hprod
  have h := hdiff.const_mul (ε / 2)
  change deriv (fun u : ℝ => ε / 2 * (Real.sin u - id u * Real.cos u)) t = _
  calc
    deriv (fun u : ℝ => ε / 2 * (Real.sin u - id u * Real.cos u)) t =
        (ε / 2) * (Real.cos t - (1 * Real.cos t + id t * -Real.sin t)) := by
      exact h.deriv
    _ = ε / 2 * t * Real.sin t := by simp [id_eq]; ring

@[book_ref "am15-u5-exer-secular"]
theorem resonantSineResponse_initialVelocity (ε : ℝ) :
    deriv (resonantSineResponse ε) 0 = 0 := by
  rw [resonantSineResponse_firstDerivative]
  simp

@[book_ref "am15-u5-exer-secular"]
theorem resonantSineResponse_secondDerivative (ε t : ℝ) :
    deriv (deriv (resonantSineResponse ε)) t = ε / 2 * (Real.sin t + t * Real.cos t) := by
  rw [show deriv (resonantSineResponse ε) =
      fun u => ε / 2 * u * Real.sin u by
        funext u
        exact resonantSineResponse_firstDerivative ε u]
  have hlin := (hasDerivAt_id t).const_mul (ε / 2)
  have hprod := hlin.mul (Real.hasDerivAt_sin t)
  change deriv ((fun u : ℝ => ε / 2 * id u) * Real.sin) t = _
  calc
    deriv ((fun u : ℝ => ε / 2 * id u) * Real.sin) t =
        (ε / 2 * 1) * Real.sin t + (ε / 2 * id t) * Real.cos t := hprod.deriv
    _ = ε / 2 * (Real.sin t + t * Real.cos t) := by simp [id_eq]; ring

@[book_ref "am15-u5-exer-secular"]
theorem resonantSineResponse_solves (ε t : ℝ) :
    deriv (deriv (resonantSineResponse ε)) t + resonantSineResponse ε t = ε * Real.sin t := by
  rw [resonantSineResponse_secondDerivative]
  simp [resonantSineResponse]
  ring

@[book_ref "am15-u5-exer-secular"]
theorem resonantSineResponse_secular_decomposition (ε t : ℝ) :
    resonantSineResponse ε t = ε / 2 * Real.sin t + resonantSineSecularPart ε t := by
  simp [resonantSineResponse, resonantSineSecularPart]
  ring

@[book_ref "am15-u5-exer-cubic"]
theorem cubic_resonance_solution {r r' ϕ' : ℝ} (hr : 0 < r) :
    duffingSolvabilityCondition r r' ϕ' ↔ r' = 0 ∧ ϕ' = (3 / 8 : ℝ) * r ^ 2 := by
  unfold duffingSolvabilityCondition
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · linarith
    · nlinarith [h₂]
  · rintro ⟨rfl, hϕ⟩
    constructor <;> nlinarith

/-- The exercise's forcing, whose mean is independent of `z`. -/
def averagingExerciseForcing (z t _ε : ℝ) : ℝ := 1 + z * Real.cos t

@[book_ref "am15-u5-exer-hypotheses"]
theorem averagingExercise_is_standard : standardAveragingForm (2 * Real.pi) averagingExerciseForcing := by
  refine ⟨by positivity, ?_⟩
  intro z t ε
  simp [averagingExerciseForcing, Real.cos_add_two_pi]

@[book_ref "am15-u5-exer-hypotheses"]
theorem averagingExercise_average (z : ℝ) :
    averagedVectorField (2 * Real.pi) averagingExerciseForcing z = 1 := by
  unfold averagedVectorField averagingExerciseForcing
  have hcos : (∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s) = 0 := by
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt Real.sin (Real.cos x) x :=
      fun x _ => Real.hasDerivAt_sin x
    have hint : IntervalIntegrable Real.cos volume 0 (2 * Real.pi) :=
      Real.continuous_cos.intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp
  simp [hcos]

@[book_ref "am15-u5-exer-hypotheses"]
def averagingExerciseAverageSolution (z₀ ε t : ℝ) : ℝ := z₀ + ε * t

@[book_ref "am15-u5-exer-hypotheses"]
theorem averagingExerciseAverageSolution_initial (z₀ ε : ℝ) :
    averagingExerciseAverageSolution z₀ ε 0 = z₀ := by
  simp [averagingExerciseAverageSolution]

@[book_ref "am15-u5-exer-hypotheses"]
theorem averagingExerciseAverageSolution_derivative (z₀ ε t : ℝ) :
    deriv (averagingExerciseAverageSolution z₀ ε) t = ε := by
  have h := (hasDerivAt_const t z₀).add ((hasDerivAt_id t).const_mul ε)
  change deriv (fun u : ℝ => z₀ + ε * id u) t = ε
  calc
    deriv (fun u : ℝ => z₀ + ε * id u) t = 0 + ε * 1 := h.deriv
    _ = ε := by ring

/-- Fast-time scale `ε^(-3/2)` written without real powers. -/
def regimeCheckTime (ε : ℝ) : ℝ := 1 / (ε * Real.sqrt ε)

@[book_ref "am15-u5-exer-regime"]
theorem regimeCheck_slowTime {ε : ℝ} (hε : 0 < ε) :
    ε * regimeCheckTime ε = 1 / Real.sqrt ε := by
  unfold regimeCheckTime
  have hs : Real.sqrt ε ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hε)
  field_simp [ne_of_gt hε, hs]

@[book_ref "am15-u5-exer-regime"]
theorem regimeCheck_secondOrderPhaseScale {ε : ℝ} (hε : 0 < ε) :
    ε ^ 2 * regimeCheckTime ε = Real.sqrt ε := by
  unfold regimeCheckTime
  have hs : Real.sqrt ε ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hε)
  field_simp [ne_of_gt hε, hs]
  exact (Real.sq_sqrt hε.le).symm

end
end AsymptoticMethods.MultipleScales

module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace AsymptoticMethods.RegularAndSingularPerturbations

open Set
noncomputable section

/-- The uniform remainder condition in a Poincaré expansion on a fixed domain. -/
@[book_ref "am15-u3-def-regular"]
def UniformPoincareRemainder (D : Set ℝ) (y : ℝ → ℝ → ℝ)
    (coeff : ℕ → ℝ → ℝ) (scale : ℕ → ℝ → ℝ) : Prop :=
  (∀ ε, scale 0 ε = 1) ∧
    ∀ N δ, 0 < δ → ∃ ε₀, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
      ∀ t, t ∈ D →
        |y ε t - ∑ n ∈ Finset.range (N + 1), scale n ε * coeff n t| ≤ δ * |scale N ε|

/-- Failure of uniform convergence to the limiting profile on the domain. -/
@[book_ref "am15-u3-def-singular"]
def FailsUniformConvergence (D : Set ℝ) (y : ℝ → ℝ → ℝ) (y₀ : ℝ → ℝ) : Prop :=
  ∃ δ₀, 0 < δ₀ ∧ ∀ ε₀, 0 < ε₀ → ∃ ε, 0 < ε ∧ ε < ε₀ ∧
    ∃ t, t ∈ D ∧ δ₀ ≤ |y ε t - y₀ t|

/-- The finite exponent condition for a distinguished power-law balance. -/
@[book_ref "am15-u3-def-distinguished"]
def DistinguishedPowerBalance {m : ℕ} (γ : Fin m → ℝ) : Prop :=
  ∃ γ₀, (∃ i j, i ≠ j ∧ γ i = γ₀ ∧ γ j = γ₀) ∧ ∀ k, γ k ≥ γ₀

/-- The residual of a `C¹` candidate for an ODE on its time interval. -/
@[book_ref "am15-u3-def-residual"]
def EquationResidual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (f : ℝ → E → ℝ → E) (yApp : ℝ → E) (ε : ℝ)
    (_hApp : ContDiffOn ℝ 1 yApp (Icc 0 T)) : Icc 0 T → E :=
  fun t => derivWithin yApp (Icc 0 T) t.1 - f t.1 (yApp t.1) ε

@[book_ref "am15-u3-def-residual"]
def InitialMismatch {E : Type*} [NormedAddCommGroup E] (y yApp : ℝ → E) : ℝ :=
  ‖y 0 - yApp 0‖

/-- The two algebraic roots of the quadratic perturbation example. -/
def quadraticRegularRoot (ε : ℝ) : ℝ := (-1 + Real.sqrt (1 + 4 * ε)) / (2 * ε)
def quadraticEscapingRoot (ε : ℝ) : ℝ := (-1 - Real.sqrt (1 + 4 * ε)) / (2 * ε)

@[book_ref "am15-u3-ex-quadratic-root"]
theorem quadratic_roots_satisfy_equation {ε : ℝ} (hε : 0 < ε) :
    ε * quadraticRegularRoot ε ^ 2 + quadraticRegularRoot ε - 1 = 0 ∧
    ε * quadraticEscapingRoot ε ^ 2 + quadraticEscapingRoot ε - 1 = 0 := by
  have hs : Real.sqrt (1 + 4 * ε) ^ 2 = 1 + 4 * ε :=
    Real.sq_sqrt (by positivity)
  have hs' : Real.sqrt (1 + ε * 4) ^ 2 = 1 + ε * 4 :=
    Real.sq_sqrt (by positivity)
  have hden : 2 * ε ≠ 0 := by positivity
  constructor
  · change ε * ((-1 + Real.sqrt (1 + 4 * ε)) / (2 * ε)) ^ 2 +
      (-1 + Real.sqrt (1 + 4 * ε)) / (2 * ε) - 1 = 0
    field_simp [hden]
    nlinarith [hs']
  · change ε * ((-1 - Real.sqrt (1 + 4 * ε)) / (2 * ε)) ^ 2 +
      (-1 - Real.sqrt (1 + 4 * ε)) / (2 * ε) - 1 = 0
    field_simp [hden]
    nlinarith [hs']

@[book_ref "am15-u3-ex-quadratic-root"]
theorem quadratic_escaping_root_scaled {ε : ℝ} (hε : 0 < ε) :
    ε * quadraticEscapingRoot ε = -(1 + Real.sqrt (1 + 4 * ε)) / 2 := by
  simp only [quadraticEscapingRoot]
  field_simp [ne_of_gt hε]
  ring

/-- The Riccati closed-form profile, after writing `a = exp (-t)`. -/
def riccatiExactProfile (ε a : ℝ) : ℝ := a / (1 - ε * (1 - a))
def riccatiFirstApproximation (ε a : ℝ) : ℝ := a * (1 + ε * (1 - a))
def riccatiFirstRemainder (ε a : ℝ) : ℝ := ε ^ 2 * a * (1 - a) ^ 2 / (1 - ε * (1 - a))
def riccatiSecondApproximation (ε a : ℝ) : ℝ :=
  a * (1 + ε * (1 - a) + ε ^ 2 * (1 - a) ^ 2)
def riccatiSecondRemainder (ε a : ℝ) : ℝ := ε ^ 3 * a * (1 - a) ^ 3 / (1 - ε * (1 - a))

@[book_ref "am15-u3-ex-riccati"]
theorem riccati_first_exact_remainder {ε a : ℝ} (hden : 1 - ε * (1 - a) ≠ 0) :
    riccatiExactProfile ε a = riccatiFirstApproximation ε a + riccatiFirstRemainder ε a := by
  simp only [riccatiExactProfile, riccatiFirstApproximation, riccatiFirstRemainder]
  field_simp [hden]
  ring

@[book_ref "am15-u3-ex-riccati"]
theorem riccati_first_remainder_uniform_bound {ε a : ℝ} (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 2) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |riccatiFirstRemainder ε a| ≤ 2 * ε ^ 2 := by
  have hq0 : 0 ≤ 1 - a := by linarith
  have hq1 : 1 - a ≤ 1 := by linarith
  have heq : ε * (1 - a) ≤ ε := by
    simpa using mul_le_mul_of_nonneg_left hq1 hε
  have hden : 0 < 1 - ε * (1 - a) := by linarith
  have hq2 : (1 - a) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - a)]
  have haq : a * (1 - a) ^ 2 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hq2 ha
    nlinarith
  have hnum : ε ^ 2 * a * (1 - a) ^ 2 ≤ ε ^ 2 := by
    have h := mul_le_mul_of_nonneg_left haq (sq_nonneg ε)
    nlinarith
  have hnonneg : 0 ≤ ε ^ 2 * a * (1 - a) ^ 2 / (1 - ε * (1 - a)) :=
    div_nonneg (by positivity) hden.le
  rw [riccatiFirstRemainder, abs_of_nonneg hnonneg]
  apply (div_le_iff₀ hden).2
  calc
    ε ^ 2 * a * (1 - a) ^ 2 ≤ ε ^ 2 := hnum
    _ ≤ 2 * ε ^ 2 * (1 - ε * (1 - a)) := by
      have hfactor : 1 ≤ 2 * (1 - ε * (1 - a)) := by linarith
      calc
        ε ^ 2 = ε ^ 2 * 1 := by ring
        _ ≤ ε ^ 2 * (2 * (1 - ε * (1 - a))) :=
          mul_le_mul_of_nonneg_left hfactor (sq_nonneg ε)
        _ = 2 * ε ^ 2 * (1 - ε * (1 - a)) := by ring

@[book_ref "am15-u3-exer-riccati"]
theorem riccati_second_exact_remainder {ε a : ℝ} (hden : 1 - ε * (1 - a) ≠ 0) :
    riccatiExactProfile ε a = riccatiSecondApproximation ε a + riccatiSecondRemainder ε a := by
  simp only [riccatiExactProfile, riccatiSecondApproximation, riccatiSecondRemainder]
  field_simp [hden]
  ring

@[book_ref "am15-u3-exer-riccati"]
theorem riccati_second_remainder_uniform_bound {ε a : ℝ} (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 2) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |riccatiSecondRemainder ε a| ≤ 2 * ε ^ 3 := by
  have hq0 : 0 ≤ 1 - a := by linarith
  have hq1 : 1 - a ≤ 1 := by linarith
  have heq : ε * (1 - a) ≤ ε := by
    simpa using mul_le_mul_of_nonneg_left hq1 hε
  have hden : 0 < 1 - ε * (1 - a) := by linarith
  have hq2 : (1 - a) ^ 2 ≤ 1 := by nlinarith [sq_nonneg (1 - a)]
  have hq3 : (1 - a) ^ 3 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hq2 hq0
    nlinarith
  have haq : a * (1 - a) ^ 3 ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hq3 ha
    nlinarith
  have hnum : ε ^ 3 * a * (1 - a) ^ 3 ≤ ε ^ 3 := by
    have hε3 : 0 ≤ ε ^ 3 := by positivity
    have h := mul_le_mul_of_nonneg_left haq hε3
    nlinarith
  have hnonneg : 0 ≤ ε ^ 3 * a * (1 - a) ^ 3 / (1 - ε * (1 - a)) :=
    div_nonneg (by positivity) hden.le
  rw [riccatiSecondRemainder, abs_of_nonneg hnonneg]
  apply (div_le_iff₀ hden).2
  calc
    ε ^ 3 * a * (1 - a) ^ 3 ≤ ε ^ 3 := hnum
    _ ≤ 2 * ε ^ 3 * (1 - ε * (1 - a)) := by
      have hfactor : 1 ≤ 2 * (1 - ε * (1 - a)) := by linarith
      calc
        ε ^ 3 = ε ^ 3 * 1 := by ring
        _ ≤ ε ^ 3 * (2 * (1 - ε * (1 - a))) :=
          mul_le_mul_of_nonneg_left hfactor (by positivity)
        _ = 2 * ε ^ 3 * (1 - ε * (1 - a)) := by ring

@[book_ref "am15-u3-ex-riccati-gronwall"]
theorem riccati_field_lipschitz_on_unit_interval {ε y z : ℝ} (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 2) (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    |(-y + ε * y ^ 2) - (-z + ε * z ^ 2)| ≤ |y - z| := by
  have hsum0 : 0 ≤ y + z := by linarith
  have hsum1 : y + z ≤ 2 := by linarith
  have hprod0 : 0 ≤ ε * (y + z) := mul_nonneg hε hsum0
  have hprod1 : ε * (y + z) ≤ 1 := by
    calc
      ε * (y + z) ≤ (1 / 2) * (y + z) :=
        mul_le_mul_of_nonneg_right hε' hsum0
      _ ≤ 1 := by nlinarith
  have hfactor : |-1 + ε * (y + z)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  calc
    |(-y + ε * y ^ 2) - (-z + ε * z ^ 2)| =
        |y - z| * |-1 + ε * (y + z)| := by
          rw [show (-y + ε * y ^ 2) - (-z + ε * z ^ 2) =
            (y - z) * (-1 + ε * (y + z)) by ring, abs_mul]
    _ ≤ |y - z| * 1 := mul_le_mul_of_nonneg_left hfactor (abs_nonneg _ )
    _ = |y - z| := by ring

def riccatiFirstResidual (ε a : ℝ) : ℝ :=
  -2 * ε ^ 2 * a * (a * (1 - a)) - ε ^ 3 * (a * (1 - a)) ^ 2

@[book_ref "am15-u3-ex-riccati-gronwall"]
theorem riccati_first_residual_bound {ε a : ℝ} (hε : 0 ≤ ε)
    (hε' : ε ≤ 1 / 2) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    |riccatiFirstResidual ε a| ≤ ε ^ 2 := by
  have hq0 : 0 ≤ a * (1 - a) := mul_nonneg ha (by linarith)
  have hq1 : a * (1 - a) ≤ 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 2)]
  have haq : a * (a * (1 - a)) ≤ 1 / 4 := by
    calc
      a * (a * (1 - a)) ≤ 1 * (a * (1 - a)) :=
        mul_le_mul_of_nonneg_right ha' hq0
      _ ≤ 1 / 4 := by simpa using hq1
  have hqSq : (a * (1 - a)) ^ 2 ≤ 1 / 16 := by
    nlinarith [sq_nonneg (a * (1 - a))]
  have hfirst : 2 * ε ^ 2 * (a * (a * (1 - a))) ≤ ε ^ 2 / 2 := by
    have h := mul_le_mul_of_nonneg_left haq (by positivity : 0 ≤ 2 * ε ^ 2)
    nlinarith
  have hεq : ε * (a * (1 - a)) ^ 2 ≤ 1 / 32 := by
    have h := mul_le_mul_of_nonneg_left hqSq hε
    nlinarith
  have hsecond : ε ^ 3 * (a * (1 - a)) ^ 2 ≤ ε ^ 2 / 32 := by
    calc
      ε ^ 3 * (a * (1 - a)) ^ 2 = ε ^ 2 * (ε * (a * (1 - a)) ^ 2) := by ring
      _ ≤ ε ^ 2 * (1 / 32) :=
        mul_le_mul_of_nonneg_left hεq (sq_nonneg ε)
      _ = ε ^ 2 / 32 := by ring
  have hsum : 0 ≤ 2 * ε ^ 2 * (a * (a * (1 - a))) + ε ^ 3 * (a * (1 - a)) ^ 2 :=
    by positivity
  have hr : riccatiFirstResidual ε a =
      -(2 * ε ^ 2 * (a * (a * (1 - a))) + ε ^ 3 * (a * (1 - a)) ^ 2) := by
    unfold riccatiFirstResidual
    ring
  rw [hr, abs_neg, abs_of_nonneg hsum]
  nlinarith [hfirst, hsecond]

@[book_ref "am15-u3-ex-boundary-layer"]
def boundaryLayerSolution (ε t : ℝ) : ℝ := Real.exp (-t / ε)

@[book_ref "am15-u3-ex-boundary-layer"]
theorem boundary_layer_initial_value (ε : ℝ) : boundaryLayerSolution ε 0 = 1 := by
  simp [boundaryLayerSolution]

@[book_ref "am15-u3-ex-boundary-layer"]
theorem boundary_layer_exact_equation {ε t : ℝ} (hε : ε ≠ 0) :
    ε * deriv (boundaryLayerSolution ε) t + boundaryLayerSolution ε t = 0 := by
  have harg : HasDerivAt (fun s : ℝ => -s / ε) (-1 / ε) t := by
    simpa using (hasDerivAt_id t).neg.div_const ε
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s / ε))
      (Real.exp (-t / ε) * (-1 / ε)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t / ε)).comp t harg
  change ε * deriv (fun s : ℝ => Real.exp (-s / ε)) t + Real.exp (-t / ε) = 0
  rw [hexp.deriv]
  field_simp [hε]
  ring

@[book_ref "am15-u3-ex-boundary-layer"]
theorem boundary_layer_stretched_profile {ε τ : ℝ} (hε : ε ≠ 0) :
    boundaryLayerSolution ε (ε * τ) = Real.exp (-τ) := by
  simp only [boundaryLayerSolution]
  congr 1
  field_simp [hε]

@[book_ref "am15-u3-ex-boundary-layer"]
theorem boundary_layer_boundary_mismatch (ε : ℝ) :
    |boundaryLayerSolution ε 0 - 0| = 1 := by
  simp [boundaryLayerSolution]

@[book_ref "am15-u3-exer-boundary"]
def boundaryExerciseComposite (ε t : ℝ) : ℝ := t - ε + ε * Real.exp (-t / ε)

@[book_ref "am15-u3-exer-boundary"]
theorem boundary_exercise_exact_equation {ε t : ℝ} (hε : ε ≠ 0) :
    ε * deriv (boundaryExerciseComposite ε) t + boundaryExerciseComposite ε t = t := by
  have harg : HasDerivAt (fun s : ℝ => -s / ε) (-1 / ε) t := by
    simpa using (hasDerivAt_id t).neg.div_const ε
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s / ε))
      (Real.exp (-t / ε) * (-1 / ε)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t / ε)).comp t harg
  have hlinear : HasDerivAt (fun s : ℝ => s - ε) 1 t := by
    simpa using (hasDerivAt_id t).sub_const ε
  have hscaled : HasDerivAt (fun s : ℝ => ε * Real.exp (-s / ε))
      (ε * (Real.exp (-t / ε) * (-1 / ε))) t := by
    convert (hasDerivAt_const t ε).mul hexp using 1; simp
  have h := hlinear.add hscaled
  change ε * deriv ((fun s : ℝ => s - ε) + (fun s => ε * Real.exp (-s / ε))) t +
    (t - ε + ε * Real.exp (-t / ε)) = t
  rw [h.deriv]
  field_simp [hε]
  ring

@[book_ref "am15-u3-exer-boundary"]
theorem boundary_exercise_initial_value (ε : ℝ) : boundaryExerciseComposite ε 0 = 0 := by
  simp [boundaryExerciseComposite]

@[book_ref "am15-u3-ex-cubic-balance"]
theorem cubic_balance_exponents :
    (2 * (0 : ℝ) = 0 ∧ 0 = 0 ∧ 1 + 3 * (0 : ℝ) > 0) ∧
    (1 + 3 * (-1 : ℝ) = 2 * (-1 : ℝ) ∧ 0 > 2 * (-1 : ℝ)) ∧
    (1 + 3 * (-(1 / 3 : ℝ)) = 0 ∧ 2 * (-(1 / 3 : ℝ)) < 0) := by
  norm_num

@[book_ref "am15-u3-exer-resonance"]
theorem duffing_frequency_correction_cancels_resonance :
    2 * (3 / 8 : ℝ) - 3 / 4 = 0 := by
  norm_num

end

end AsymptoticMethods.RegularAndSingularPerturbations

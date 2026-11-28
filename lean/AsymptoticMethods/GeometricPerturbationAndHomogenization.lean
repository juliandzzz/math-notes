module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace AsymptoticMethods.GeometricPerturbationAndHomogenization

noncomputable section

/-- Fast and slow vector fields, written in slow time. Regularity hypotheses are
deliberately kept separate from the data of the system. -/
@[book_ref "p15-gh-def-fast-slow"]
structure FastSlowSystem (X Y : Type*) where
  slowField : X → Y → ℝ → X
  fastField : X → Y → ℝ → Y

/-- The critical manifold is the zero set of the fast field at `ε = 0`. -/
@[book_ref "p15-gh-def-fast-slow"]
def criticalManifold {X Y : Type*} [Zero Y] (system : FastSlowSystem X Y) : Set (X × Y) :=
  {p | system.fastField p.1 p.2 0 = 0}

/-- In the scalar case, normal hyperbolicity is nonvanishing of the fast
linearization, the one-dimensional version of a spectrum disjoint from the
imaginary axis. -/
@[book_ref "p15-gh-def-fast-slow"]
def scalarNormallyHyperbolicAt (system : FastSlowSystem ℝ ℝ) (x y : ℝ) : Prop :=
  deriv (fun y' : ℝ => system.fastField x y' 0) y ≠ 0

/-- The scalar first-order Fenichel correction, from the invariance equation
`D_y g * h₁ = D_x h₀ * f - ∂ε g`. -/
@[book_ref "p15-gh-thm-fenichel"]
def scalarFenichelCorrection (Dyg Dh0 f0 partialEpsG : ℝ) : ℝ :=
  (Dh0 * f0 - partialEpsG) / Dyg

/-- The scalar invariance equation determines the correction uniquely and gives
the displayed Fenichel formula whenever the fast linearization is nonzero. -/
@[book_ref "p15-gh-thm-fenichel"]
theorem scalar_fenichel_correction_spec (Dyg Dh0 f0 partialEpsG : ℝ)
    (hDyg : Dyg ≠ 0) :
    Dyg * scalarFenichelCorrection Dyg Dh0 f0 partialEpsG = Dh0 * f0 - partialEpsG ∧
      ∀ h1 : ℝ, Dyg * h1 = Dh0 * f0 - partialEpsG →
        h1 = scalarFenichelCorrection Dyg Dh0 f0 partialEpsG := by
  constructor
  · unfold scalarFenichelCorrection
    field_simp [hDyg]
  · intro h1 hh1
    unfold scalarFenichelCorrection
    calc
      h1 = (Dyg * h1) / Dyg := by field_simp [hDyg]
      _ = (Dh0 * f0 - partialEpsG) / Dyg := by rw [hh1]

/-- The exact invariant graph for `x' = -x`, `ε y' = -y + x²`. -/
@[book_ref "p15-gh-ex-slow-manifold"]
def quadraticSlowManifold (ε x : ℝ) : ℝ := x ^ 2 / (1 - 2 * ε)

/-- Its exact invariance equation, valid away from the singular parameter
`ε = 1/2`. -/
@[book_ref "p15-gh-ex-slow-manifold"]
theorem quadratic_slow_manifold_invariant {ε x : ℝ} (hε : 1 - 2 * ε ≠ 0) :
    ε * deriv (quadraticSlowManifold ε) x * (-x) =
      -quadraticSlowManifold ε x + x ^ 2 := by
  have hderiv : deriv (quadraticSlowManifold ε) x = 2 * x / (1 - 2 * ε) := by
    unfold quadraticSlowManifold
    rw [deriv_div_const, deriv_pow_field]
    norm_num
  rw [hderiv]
  unfold quadraticSlowManifold
  have hden : 1 - ε * 2 ≠ 0 := by simpa [mul_comm] using hε
  field_simp [hden]
  ring

/-- The exact graph has the first two Fenichel terms `x² + 2 ε x²`; the
remainder is displayed rather than hidden in asymptotic notation. -/
@[book_ref "p15-gh-ex-slow-manifold"]
theorem quadratic_slow_manifold_expansion {ε x : ℝ} (hε : 1 - 2 * ε ≠ 0) :
    quadraticSlowManifold ε x = x ^ 2 + ε * (2 * x ^ 2) +
      4 * ε ^ 2 * x ^ 2 / (1 - 2 * ε) := by
  unfold quadraticSlowManifold
  field_simp [hε]
  ring

/-- The coefficient in the preceding exact example agrees with the scalar
Fenichel invariance formula. -/
@[book_ref "p15-gh-thm-fenichel"]
theorem quadratic_fenichel_first_correction (x : ℝ) :
    scalarFenichelCorrection (-1) (2 * x) (-x) 0 = 2 * x ^ 2 := by
  unfold scalarFenichelCorrection
  norm_num
  ring

/-- The two-phase, one-dimensional periodic cell energy. The corrector gradients
on the two equally weighted cells are `t` and `-t`, so their mean is zero. -/
@[book_ref "p15-gh-def-homog"]
def twoPhaseCellEnergy (a b ξ t : ℝ) : ℝ :=
  (a * (ξ + t) ^ 2 + b * (ξ - t) ^ 2) / 2

/-- Arithmetic (Voigt) mean for two equally weighted scalar phases. -/
@[book_ref "p15-gh-thm-homog"]
def twoPhaseVoigtMean (a b : ℝ) : ℝ := (a + b) / 2

/-- Harmonic (Reuss) mean for two equally weighted scalar phases. -/
@[book_ref "p15-gh-thm-homog"]
def twoPhaseReussMean (a b : ℝ) : ℝ := 2 * a * b / (a + b)

/-- Completing the square gives the exact variational cell formula in the
two-phase one-dimensional model. -/
@[book_ref "p15-gh-thm-homog"]
theorem two_phase_cell_energy_completion (a b ξ t : ℝ) (hab : a + b ≠ 0) :
    twoPhaseCellEnergy a b ξ t = twoPhaseReussMean a b * ξ ^ 2 +
      (a + b) / 2 * (t - (b - a) / (a + b) * ξ) ^ 2 := by
  unfold twoPhaseCellEnergy twoPhaseReussMean
  field_simp [hab]
  ring

/-- The cell energy is bounded below by the harmonic mean times `ξ²`, and the
lower bound is attained by the explicit periodic corrector. -/
@[book_ref "p15-gh-thm-homog"]
theorem two_phase_cell_minimum (a b ξ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∀ t : ℝ, twoPhaseReussMean a b * ξ ^ 2 ≤ twoPhaseCellEnergy a b ξ t) ∧
      ∃ t : ℝ, twoPhaseCellEnergy a b ξ t = twoPhaseReussMean a b * ξ ^ 2 := by
  have hab : a + b ≠ 0 := ne_of_gt (by positivity)
  constructor
  · intro t
    rw [two_phase_cell_energy_completion a b ξ t hab]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))
  · refine ⟨(b - a) / (a + b) * ξ, ?_⟩
    rw [two_phase_cell_energy_completion a b ξ ((b - a) / (a + b) * ξ) hab]
    simp

/-- The harmonic mean never exceeds the arithmetic mean. This is the
two-phase Voigt–Reuss inequality. -/
@[book_ref "p15-gh-thm-homog"]
theorem two_phase_reuss_le_voigt (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    twoPhaseReussMean a b ≤ twoPhaseVoigtMean a b := by
  unfold twoPhaseReussMean twoPhaseVoigtMean
  have hab : a + b ≠ 0 := ne_of_gt (by positivity)
  rw [div_le_iff₀ (by positivity : 0 < a + b)]
  field_simp [hab]
  nlinarith [sq_nonneg (a - b)]

/-- Tangential cell energy for a two-phase laminate: a gradient correction
in the layer-normal variable is orthogonal to the imposed tangential field. -/
@[book_ref "p15-gh-ex-laminate"]
def twoPhaseTangentialCellEnergy (a b ξ t : ℝ) : ℝ :=
  (a * (ξ ^ 2 + t ^ 2) + b * (ξ ^ 2 + t ^ 2)) / 2

/-- The tangential cell energy is minimized by the zero corrector, with the
arithmetic mean as its effective coefficient. -/
@[book_ref "p15-gh-ex-laminate"]
theorem two_phase_tangential_cell_minimum (a b ξ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∀ t : ℝ, twoPhaseVoigtMean a b * ξ ^ 2 ≤
      twoPhaseTangentialCellEnergy a b ξ t) ∧
      ∃ t : ℝ, twoPhaseTangentialCellEnergy a b ξ t = twoPhaseVoigtMean a b * ξ ^ 2 := by
  constructor
  · intro t
    unfold twoPhaseVoigtMean twoPhaseTangentialCellEnergy
    have hsum : ξ ^ 2 ≤ ξ ^ 2 + t ^ 2 := by nlinarith [sq_nonneg t]
    calc
      (a + b) / 2 * ξ ^ 2 ≤ (a + b) / 2 * (ξ ^ 2 + t ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (a * (ξ ^ 2 + t ^ 2) + b * (ξ ^ 2 + t ^ 2)) / 2 := by ring
  · refine ⟨0, ?_⟩
    unfold twoPhaseTangentialCellEnergy twoPhaseVoigtMean
    ring

/-- The two-phase laminate cell problems attain the harmonic normal bound and
the arithmetic tangential bound simultaneously. -/
@[book_ref "p15-gh-ex-laminate"]
theorem two_phase_laminate_cell_minima (a b ξ : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ((∀ t : ℝ, twoPhaseReussMean a b * ξ ^ 2 ≤ twoPhaseCellEnergy a b ξ t) ∧
      ∃ t : ℝ, twoPhaseCellEnergy a b ξ t = twoPhaseReussMean a b * ξ ^ 2) ∧
    ((∀ t : ℝ, twoPhaseVoigtMean a b * ξ ^ 2 ≤
      twoPhaseTangentialCellEnergy a b ξ t) ∧
      ∃ t : ℝ, twoPhaseTangentialCellEnergy a b ξ t =
        twoPhaseVoigtMean a b * ξ ^ 2) := by
  exact ⟨two_phase_cell_minimum a b ξ ha hb,
    two_phase_tangential_cell_minimum a b ξ ha hb⟩

/-- The real cubic phase in the Chester–Friedman–Ursell normal form. -/
@[book_ref "p15-gh-thm-cfu"]
def cfuCubicPhase (A ζ u : ℝ) : ℝ := u ^ 3 / 3 - ζ * u + A

/-- The positive offset of the two critical values of the cubic phase. -/
@[book_ref "p15-gh-thm-cfu"]
def cfuSaddleOffset (ζ : ℝ) : ℝ := (2 / 3) * ζ * Real.sqrt ζ

/-- The derivative of the cubic normal form is `u² - ζ`. -/
@[book_ref "p15-gh-thm-cfu"]
theorem cfu_cubic_phase_derivative (A ζ u : ℝ) :
    deriv (cfuCubicPhase A ζ) u = u ^ 2 - ζ := by
  have hpow : DifferentiableAt ℝ (fun v : ℝ => v ^ 3 / 3) u := by fun_prop
  have hlinear : DifferentiableAt ℝ (fun v : ℝ => ζ * v) u := by fun_prop
  have hconst : DifferentiableAt ℝ (fun _ : ℝ => A) u := by fun_prop
  change deriv (((fun v : ℝ => v ^ 3 / 3) - (fun v : ℝ => ζ * v)) +
    (fun _ : ℝ => A)) u = u ^ 2 - ζ
  rw [deriv_add (hpow.sub hlinear) hconst, deriv_sub hpow hlinear, deriv_div_const,
    deriv_pow_field]
  rw [deriv_const_mul_field (u := ζ)]
  have hidentity : deriv (fun v : ℝ => v) u = 1 := by
    change deriv (id : ℝ → ℝ) u = 1
    exact (hasDerivAt_id u).deriv
  rw [hidentity, deriv_const]
  norm_num

/-- The cubic normal form has the two coalescing critical points and critical
values `A ± (2/3) ζ^(3/2)` for `ζ > 0`, written using `ζ * sqrt ζ`. -/
@[book_ref "p15-gh-thm-cfu"]
theorem cfu_cubic_saddle_values {A ζ : ℝ} (hζ : 0 < ζ) :
    (deriv (cfuCubicPhase A ζ) (Real.sqrt ζ) = 0 ∧
        cfuCubicPhase A ζ (Real.sqrt ζ) = A - cfuSaddleOffset ζ) ∧
      (deriv (cfuCubicPhase A ζ) (-Real.sqrt ζ) = 0 ∧
        cfuCubicPhase A ζ (-Real.sqrt ζ) = A + cfuSaddleOffset ζ) := by
  have hsqrt : Real.sqrt ζ ^ 2 = ζ := Real.sq_sqrt (le_of_lt hζ)
  have hcube : Real.sqrt ζ ^ 3 = ζ * Real.sqrt ζ := by
    calc
      Real.sqrt ζ ^ 3 = Real.sqrt ζ ^ 2 * Real.sqrt ζ := by ring
      _ = ζ * Real.sqrt ζ := by rw [hsqrt]
  constructor
  · constructor
    · rw [cfu_cubic_phase_derivative, hsqrt]
      ring
    · rw [cfuCubicPhase, cfuSaddleOffset, hcube]
      ring
  · constructor
    · rw [cfu_cubic_phase_derivative]
      rw [show (-Real.sqrt ζ) ^ 2 = Real.sqrt ζ ^ 2 by ring, hsqrt]
      ring
    · rw [cfuCubicPhase, cfuSaddleOffset]
      calc
        (-Real.sqrt ζ) ^ 3 / 3 - ζ * (-Real.sqrt ζ) + A =
            -(Real.sqrt ζ ^ 3) / 3 + ζ * Real.sqrt ζ + A := by ring
        _ = A + (2 / 3) * ζ * Real.sqrt ζ := by rw [hcube]; ring

end

end AsymptoticMethods.GeometricPerturbationAndHomogenization

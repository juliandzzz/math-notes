module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace AsymptoticMethods.WkbAndTurningPoints

/-- A positive real parameter, used for the semiclassical parameter and positive slopes. -/
abbrev PositiveParameter := {x : ℝ // 0 < x}

/-- The oscillatory phase-amplitude WKB ansatz `A(x) exp(i S(x) / h)`. -/
@[book_ref "am15-u6-def-wkb"]
noncomputable def oscillatoryWKBAnsatz (A S : ℝ → ℝ) (h : PositiveParameter) (x : ℝ) : ℂ :=
  (A x : ℂ) * Complex.exp (Complex.I * ((S x : ℂ) / (h.val : ℂ)))

/-- The real exponential phase-amplitude WKB ansatz in a forbidden region. -/
@[book_ref "am15-u6-def-wkb"]
noncomputable def forbiddenWKBAnsatz (A σ : ℝ → ℝ) (h : PositiveParameter) (x : ℝ) : ℝ :=
  A x * Real.exp (σ x / h.val)

/-- The allowed-region eikonal and first transport equations at a point with positive potential. -/
@[book_ref "am15-u6-def-wkb"]
def oscillatoryWKBEquations (q A S : ℝ → ℝ) (x : ℝ) : Prop :=
  0 < q x ∧ (deriv S x) ^ 2 = q x ∧
    2 * deriv S x * deriv A x + deriv (deriv S) x * A x = 0

/-- The forbidden-region eikonal and conserved-transport equations at a point with negative potential. -/
@[book_ref "am15-u6-def-wkb"]
def forbiddenWKBEquations (q A σ : ℝ → ℝ) (x : ℝ) : Prop :=
  q x < 0 ∧ (deriv σ x) ^ 2 = -q x ∧ deriv (fun y : ℝ => A y ^ 2 * deriv σ y) x = 0

/-- Differentiating the conserved transport quantity gives the amplitude times the transport expression. -/
@[book_ref "am15-u6-def-wkb"]
theorem transportConservationIdentity {A S : ℝ → ℝ} {x : ℝ}
    (hA : DifferentiableAt ℝ A x)
    (hS' : DifferentiableAt ℝ (deriv S) x) :
    deriv (fun y : ℝ => A y ^ 2 * deriv S y) x =
      A x * (2 * deriv S x * deriv A x + deriv (deriv S) x * A x) := by
  have hrewrite : (fun y : ℝ => A y ^ 2 * deriv S y) =
      fun y => (A y * A y) * deriv S y := by
    funext y
    ring
  calc
    deriv (fun y : ℝ => A y ^ 2 * deriv S y) x =
        deriv ((fun y : ℝ => A y * A y) * deriv S) x :=
      congrArg (fun f : ℝ → ℝ => deriv f x) hrewrite
    _ = deriv (fun y : ℝ => A y * A y) x * deriv S x +
        (A x * A x) * deriv (deriv S) x := deriv_mul (hA.mul hA) hS'
    _ = A x * (2 * deriv S x * deriv A x + deriv (deriv S) x * A x) := by
      change deriv (A * A) x * deriv S x +
        (A x * A x) * deriv (deriv S) x = _
      rw [deriv_mul hA hA]
      ring

/-- The dimensionless slow-variation diagnostic `h |q'| / |q|^(3/2)`, at a C¹ nonzero point. -/
@[book_ref "am15-u6-def-diagnostic"]
noncomputable def slowVariationDiagnostic (q : ℝ → ℝ) (h : PositiveParameter) (x : ℝ)
    (_hq : ContDiffAt ℝ 1 q x) (_hq0 : q x ≠ 0) : ℝ :=
  h.val * |deriv q x| / |q x| ^ (3 / 2 : ℝ)

/-- Uniform little-o of the chapter's diagnostic on an h-dependent family of intervals. -/
@[book_ref "am15-u6-def-diagnostic"]
def UniformSlowVariation (q : ℝ → ℝ) (I : ℝ → Set ℝ) : Prop :=
  (∀ h x, 0 < h → x ∈ I h → q x ≠ 0 ∧ ContDiffAt ℝ 1 q x) ∧
    ∀ ε, 0 < ε → ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h < h₀ → ∀ x ∈ I h,
      h * |deriv q x| / |q x| ^ (3 / 2 : ℝ) < ε

/-- A point is a simple turning point exactly when the potential vanishes there with nonzero slope. -/
@[book_ref "am15-u6-def-turning"]
def IsSimpleTurningPoint (I : Set ℝ) (q : ℝ → ℝ) (xₜ : ℝ) : Prop :=
  ContDiffOn ℝ 1 q I ∧ xₜ ∈ I ∧ q xₜ = 0 ∧ deriv q xₜ ≠ 0

/-- A real-valued solution of the canonical Airy differential equation `w''(z) - z w(z) = 0`. -/
@[book_ref "am15-u6-def-turning"]
def IsAiryEquationSolution (w : ℝ → ℝ) : Prop :=
  ∀ z, iteratedDeriv 2 w z = z * w z

/-- The affine slope in the exact linear turning-point Airy coordinate. -/
@[book_ref "am15-u6-ex-airy"]
noncomputable def airySlope (κ h : PositiveParameter) : ℝ :=
  -(Real.rpow κ.val (1 / 3 : ℝ)) / Real.rpow h.val (2 / 3 : ℝ)

/-- The Airy variable `z = -κ^(1/3) (x - xₜ) / h^(2/3)`. -/
@[book_ref "am15-u6-ex-airy"]
noncomputable def airyCoordinate (κ h : PositiveParameter) (xₜ x : ℝ) : ℝ :=
  airySlope κ h * (x - xₜ)

private lemma airySlope_cube (κ h : PositiveParameter) :
    h.val ^ 2 * (airySlope κ h) ^ 3 = -κ.val := by
  let a : ℝ := Real.rpow κ.val (1 / 3 : ℝ)
  let b : ℝ := Real.rpow h.val (2 / 3 : ℝ)
  have ha : a ^ 3 = κ.val := by
    dsimp [a]
    calc
      (Real.rpow κ.val (1 / 3 : ℝ)) ^ 3 =
          Real.rpow (Real.rpow κ.val (1 / 3 : ℝ)) (3 : ℝ) := by
            exact (Real.rpow_natCast (Real.rpow κ.val (1 / 3 : ℝ)) 3).symm
      _ = Real.rpow κ.val ((1 / 3 : ℝ) * 3) :=
        (Real.rpow_mul κ.property.le _ _).symm
      _ = κ.val := by norm_num [Real.rpow_one]
  have hb : b ^ 3 = h.val ^ 2 := by
    dsimp [b]
    calc
      (Real.rpow h.val (2 / 3 : ℝ)) ^ 3 =
          Real.rpow (Real.rpow h.val (2 / 3 : ℝ)) (3 : ℝ) := by
            exact (Real.rpow_natCast (Real.rpow h.val (2 / 3 : ℝ)) 3).symm
      _ = Real.rpow h.val ((2 / 3 : ℝ) * 3) :=
        (Real.rpow_mul h.property.le _ _).symm
      _ = h.val ^ 2 := by norm_num [Real.rpow_natCast]
  rw [airySlope]
  dsimp only [a, b] at ha hb
  rw [show h.val ^ 2 * (-(Real.rpow κ.val (1 / 3 : ℝ)) / Real.rpow h.val (2 / 3 : ℝ)) ^ 3 =
      -(h.val ^ 2 * (Real.rpow κ.val (1 / 3 : ℝ)) ^ 3 / (Real.rpow h.val (2 / 3 : ℝ)) ^ 3) by ring]
  rw [ha, hb]
  field_simp [ne_of_gt h.property]

private lemma airyPotentialCancellation (κ h : PositiveParameter) (xₜ x : ℝ) :
    h.val ^ 2 * (airySlope κ h) ^ 2 * airyCoordinate κ h xₜ x +
      κ.val * (x - xₜ) = 0 := by
  rw [airyCoordinate]
  calc
    h.val ^ 2 * (airySlope κ h) ^ 2 * (airySlope κ h * (x - xₜ)) + κ.val * (x - xₜ) =
        (h.val ^ 2 * (airySlope κ h) ^ 3 + κ.val) * (x - xₜ) := by ring
    _ = 0 := by rw [airySlope_cube]; ring

private theorem iteratedDeriv_affine {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (c xₜ x : ℝ) :
    iteratedDeriv 2 (fun y : ℝ => w (c * (y - xₜ))) x =
      c ^ 2 * iteratedDeriv 2 w (c * (x - xₜ)) := by
  have hfun : (fun y : ℝ => w (c * (y - xₜ))) =
      fun y => (fun z : ℝ => w (c * z)) ((-xₜ) + y) := by
    funext y
    congr 1
    ring
  rw [hfun, iteratedDeriv_comp_const_add (n := 2) (f := fun z : ℝ => w (c * z)) (-xₜ)]
  rw [iteratedDeriv_comp_const_mul (n := 2) hw c]
  simp [sub_eq_add_neg, add_comm]

/-- The constant-coefficient WKB cosine with transport amplitude `k^(-1/2)`. -/
@[book_ref "am15-u6-ex-constant"]
noncomputable def constantCoefficientWKBWave (k h : PositiveParameter) (x₀ : ℝ) : ℝ → ℝ :=
  fun x => Real.rpow k.val (-1 / 2 : ℝ) * Real.cos ((k.val / h.val) * (x - x₀))

/-- The constant-coefficient WKB wave solves the equation exactly. -/
@[book_ref "am15-u6-ex-constant"]
theorem constantCoefficientWKBExact (k h : PositiveParameter) (x₀ x : ℝ) :
    h.val ^ 2 * iteratedDeriv 2 (constantCoefficientWKBWave k h x₀) x +
      k.val ^ 2 * constantCoefficientWKBWave k h x₀ x = 0 := by
  let c : ℝ := k.val / h.val
  let A : ℝ := Real.rpow k.val (-1 / 2 : ℝ)
  have hphase :
      iteratedDeriv 2 (fun y : ℝ => Real.cos (c * (y - x₀))) x =
        c ^ 2 * iteratedDeriv 2 Real.cos (c * (x - x₀)) :=
    iteratedDeriv_affine Real.contDiff_cos c x₀ x
  have hcos : iteratedDeriv 2 Real.cos = fun y => -Real.cos y := by
    convert Real.iteratedDeriv_even_cos (1 : ℕ) using 1; norm_num
    ext y
    rfl
  change h.val ^ 2 * iteratedDeriv 2 (fun y : ℝ => A * Real.cos (c * (y - x₀))) x +
    k.val ^ 2 * (A * Real.cos (c * (x - x₀))) = 0
  rw [iteratedDeriv_const_mul_field, hphase, hcos]
  dsimp [c]
  field_simp [ne_of_gt h.property]
  ring

/-- The exact linear potential is transformed into the Airy equation by the stated rescaling. -/
@[book_ref "am15-u6-ex-airy"]
theorem linearAiryPullbackSolves (κ h : PositiveParameter) (xₜ : ℝ) (w : ℝ → ℝ)
    (hw : ContDiff ℝ 2 w) (hAiry : IsAiryEquationSolution w) :
    ∀ x, h.val ^ 2 * iteratedDeriv 2 (fun y : ℝ => w (airyCoordinate κ h xₜ y)) x +
      κ.val * (x - xₜ) * w (airyCoordinate κ h xₜ x) = 0 := by
  intro x
  have hchain :
      iteratedDeriv 2 (fun y : ℝ => w (airyCoordinate κ h xₜ y)) x =
        (airySlope κ h) ^ 2 * iteratedDeriv 2 w (airyCoordinate κ h xₜ x) := by
    simpa [airyCoordinate] using iteratedDeriv_affine hw (airySlope κ h) xₜ x
  calc
    h.val ^ 2 * iteratedDeriv 2 (fun y : ℝ => w (airyCoordinate κ h xₜ y)) x +
        κ.val * (x - xₜ) * w (airyCoordinate κ h xₜ x) =
      (h.val ^ 2 * (airySlope κ h) ^ 2 * airyCoordinate κ h xₜ x +
        κ.val * (x - xₜ)) * w (airyCoordinate κ h xₜ x) := by
          rw [hchain, hAiry (airyCoordinate κ h xₜ x)]
          ring
    _ = 0 := by rw [airyPotentialCancellation]; ring

/-- The balance `2 - 2α = α` forces the turning-point exponent `α = 2/3`. -/
@[book_ref "am15-u6-exer-scaling"]
theorem turningPointBalanceExponent (α : ℝ) (hbalance : 2 - 2 * α = α) : α = 2 / 3 := by
  linarith

/-- For `q(x)=x`, the diagnostic at the Airy width `x=h^(2/3)` is exactly one. -/
@[book_ref "am15-u6-exer-regime"]
theorem linearPotentialDiagnosticAtAiryWidth (h : PositiveParameter) :
    slowVariationDiagnostic (fun x : ℝ => x) h (Real.rpow h.val (2 / 3 : ℝ))
      (by fun_prop) (ne_of_gt (Real.rpow_pos_of_pos h.property _)) = 1 := by
  have hx : 0 < Real.rpow h.val (2 / 3 : ℝ) := Real.rpow_pos_of_pos h.property _
  have hpower : (Real.rpow h.val (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = h.val := by
    calc
      (Real.rpow h.val (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) =
          Real.rpow h.val ((2 / 3 : ℝ) * (3 / 2 : ℝ)) :=
        (Real.rpow_mul h.property.le _ _).symm
      _ = h.val := by norm_num [Real.rpow_one]
  unfold slowVariationDiagnostic
  simp only [deriv_id'', abs_one]
  rw [abs_of_pos hx, hpower]
  field_simp [ne_of_gt h.property]

/-- The ratio of the oscillatory and decaying Airy leading coefficients is two. -/
@[book_ref "am15-u6-exer-factor"]
theorem airyConnectionPrefactorRatio :
    (1 / Real.sqrt Real.pi) / (1 / (2 * Real.sqrt Real.pi)) = 2 := by
  have hsqrt : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.2 Real.pi_pos)
  field_simp [hsqrt]

/-- The left- and right-turning-point phase convention gives the displayed sine identity. -/
@[book_ref "am15-u6-ex-quantization"]
theorem twoTurningPointPhaseIdentity (thetaMinus thetaPlus action h : ℝ)
    (hsum : thetaMinus + thetaPlus = action / h) :
    Real.sin (thetaPlus + Real.pi / 4) =
      Real.sin (action / h + Real.pi / 2 - (thetaMinus + Real.pi / 4)) := by
  rw [← hsum]
  congr 1
  ring

/-- Substituting the harmonic-oscillator action into the phase rule gives `Eₙ=h(2n+1)`. -/
@[book_ref "am15-u6-ex-harmonic"]
theorem harmonicOscillatorEnergyFromAction {E h : ℝ} (n : ℕ)
    (hquant : Real.pi * E / 2 = Real.pi * h * ((n : ℝ) + 1 / 2)) :
    E = h * (2 * (n : ℝ) + 1) := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hdivide := congrArg (fun y : ℝ => y / Real.pi) hquant
  field_simp [hpi] at hdivide
  nlinarith

end AsymptoticMethods.WkbAndTurningPoints

module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace Optimization.PontryaginAndHjb

noncomputable section

/-- The Hamiltonian is the running cost plus the costate paired with the dynamics. -/
@[book_ref "oc-u8-def-hamiltonian"]
def Hamiltonian {n m : ℕ}
    (L : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (t : ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) (costate : Fin n → ℝ) : ℝ :=
  L t x u + ∑ i, costate i * f t x u i

/-- The classical deterministic HJB terminal-value equation, written using the
infimum of Hamiltonian values over the control set. -/
@[book_ref "oc-u8-def-hjb"]
def DeterministicHJB {n m : ℕ} (T : ℝ) (U : Set (Fin m → ℝ))
    (L : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (φ : (Fin n → ℝ) → ℝ) (V : ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  (∀ t, 0 ≤ t → t ≤ T → ∀ x,
    -deriv (fun s : ℝ => V s x) t =
      sInf {z : ℝ | ∃ u ∈ U, z = L t x u +
        (fderiv ℝ (fun y : Fin n → ℝ => V t y) x) (f t x u)}) ∧
  (∀ x, V T x = φ x)

/-- The scalar linear-quadratic candidate has the stated constant costate and
constant minimizing control, satisfying the terminal costate identity. -/
@[book_ref "oc-u8-ex-lq"]
theorem scalar_lqr_pontryagin_candidate (T x₀ r : ℝ) (hT : 0 ≤ T) :
    let costate := (x₀ - r) / (1 + T)
    let u := (r - x₀) / (1 + T)
    u = -costate ∧ x₀ + T * u - r = costate := by
  dsimp
  have hden : 1 + T ≠ 0 := by linarith
  constructor <;> field_simp [hden] <;> ring

/-- The scalar LQR value function used in the explicit HJB example. -/
def scalarLqrValue (T r t x : ℝ) : ℝ := (x - r) ^ 2 / (2 * (1 + T - t))

/-- The optimal scalar LQR state trajectory from the chapter's example. -/
def scalarLqrTrajectory (T x₀ r t : ℝ) : ℝ := x₀ + t * (r - x₀) / (1 + T)

/-- The PMP costate in the scalar LQR example. -/
def scalarLqrCostate (T x₀ r : ℝ) : ℝ := (x₀ - r) / (1 + T)

/-- The spatial derivative of the scalar LQR candidate is the displayed HJB
gradient. -/
@[book_ref "oc-u8-ex-hjb-lq"]
theorem scalar_lqr_value_has_derivative (T r t x : ℝ) (hden : 1 + T - t ≠ 0) :
    HasDerivAt (fun y => scalarLqrValue T r t y)
      ((x - r) / (1 + T - t)) x := by
  unfold scalarLqrValue
  have hsub : HasDerivAt (fun y : ℝ => y - r) 1 x := (hasDerivAt_id x).sub_const r
  have hpow : HasDerivAt (fun y : ℝ => (y - r) ^ 2) (2 * (x - r)) x := by
    convert hsub.pow 2 using 1
    ring
  convert hpow.div_const (2 * (1 + T - t)) using 1
  field_simp [hden]

/-- The HJB spatial gradient along the scalar LQR trajectory equals the PMP
costate, as in the chapter's comparison. -/
@[book_ref "oc-u8-ex-hjb-lq"]
theorem scalar_lqr_gradient_matches_costate (T x₀ r t : ℝ)
    (hT : 0 ≤ T) (ht : t ≤ T) :
    (scalarLqrTrajectory T x₀ r t - r) / (1 + T - t) = scalarLqrCostate T x₀ r := by
  unfold scalarLqrTrajectory scalarLqrCostate
  have hden₁ : 1 + T - t ≠ 0 := by linarith
  have hden₂ : 1 + T ≠ 0 := by linarith
  field_simp [hden₁, hden₂]
  ring

/-- The same costate/value-gradient identity answers the PMP-versus-HJB exercise. -/
@[book_ref "oc-u8-exer-pmp-hjb"]
theorem scalar_lqr_gradient_matches_costate_exercise (T x₀ r t : ℝ)
    (hT : 0 ≤ T) (ht : t ≤ T) :
    (scalarLqrTrajectory T x₀ r t - r) / (1 + T - t) = scalarLqrCostate T x₀ r := by
  exact scalar_lqr_gradient_matches_costate T x₀ r t hT ht

/-- The bounded-control Hamiltonian for the quadratic scalar control cost. -/
def boundedControlHamiltonian (p u : ℝ) : ℝ := u ^ 2 / 2 + p * u

/-- On `[-1,1]`, the quadratic scalar Hamiltonian is minimized by clipping
the unconstrained minimizer `-p` to the admissible interval. -/
@[book_ref "oc-u8-exer-bound"]
theorem bounded_control_clipped_minimizer (p : ℝ) :
    let uStar := max (-1) (min (-p) 1)
    uStar ∈ Set.Icc (-1) 1 ∧ ∀ u ∈ Set.Icc (-1) 1,
      boundedControlHamiltonian p uStar ≤ boundedControlHamiltonian p u := by
  constructor
  · constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) (min_le_right _ _)
  · intro u hu
    by_cases hp : 1 ≤ p
    · have hc : max (-1) (min (-p) 1) = -1 := by
        rw [min_eq_left (by linarith : -p ≤ 1), max_eq_left (by linarith : -p ≤ -1)]
      have hprod : 0 ≤ (u + 1) * ((u - 1) / 2 + p) :=
        mul_nonneg (by linarith [hu.1]) (by linarith [hu.1, hp])
      rw [hc]
      dsimp [boundedControlHamiltonian]
      nlinarith [hprod]
    · by_cases hm : p ≤ -1
      · have hc : max (-1) (min (-p) 1) = 1 := by
          rw [min_eq_right (by linarith : 1 ≤ -p), max_eq_right (by norm_num : -1 ≤ (1 : ℝ))]
        have hprod : 0 ≤ (u - 1) * ((u + 1) / 2 + p) :=
          mul_nonneg_of_nonpos_of_nonpos (by linarith [hu.2]) (by linarith [hu.2, hm])
        rw [hc]
        dsimp [boundedControlHamiltonian]
        nlinarith [hprod]
      · have hpLower : -1 < p := by linarith
        have hpUpper : p < 1 := by linarith
        have hc : max (-1) (min (-p) 1) = -p := by
          rw [min_eq_left (by linarith : -p ≤ 1), max_eq_right (by linarith : -1 ≤ -p)]
        rw [hc]
        dsimp [boundedControlHamiltonian]
        nlinarith [sq_nonneg (u + p)]

/-- Completing the square gives the scalar integrator's unconstrained
Hamiltonian minimum and feedback. -/
@[book_ref "oc-u8-exer-hjb"]
theorem scalar_integrator_hamiltonian_minimum (p : ℝ) :
    (∀ u : ℝ, -p ^ 2 / 2 ≤ u ^ 2 / 2 + p * u) ∧
    (-p) ^ 2 / 2 + p * (-p) = -p ^ 2 / 2 := by
  constructor
  · intro u
    nlinarith [sq_nonneg (u + p)]
  · ring

/-- For constant scalar diffusion, the stochastic generator contributes
`sigma^2 * V_xx / 2` to the minimized Hamiltonian. -/
@[book_ref "oc-u8-exer-stochastic-hjb"]
theorem scalar_diffusion_hamiltonian_minimum (p q σ : ℝ) :
    (∀ u : ℝ, -p ^ 2 / 2 + σ ^ 2 * q / 2 ≤
      u ^ 2 / 2 + p * u + σ ^ 2 * q / 2) ∧
    (-p) ^ 2 / 2 + p * (-p) + σ ^ 2 * q / 2 =
      -p ^ 2 / 2 + σ ^ 2 * q / 2 := by
  constructor
  · intro u
    nlinarith [sq_nonneg (u + p)]
  · ring

/-- The foundational exercise's Hamiltonian and its state/control
derivatives, together with the pointwise unconstrained minimizer. -/
@[book_ref "oc-u8-exer-pmp"]
theorem foundational_pmp_hamiltonian (x u costate : ℝ) :
    HasDerivAt (fun y => (y ^ 2 + u ^ 2) / 2 + costate * u) x x ∧
    HasDerivAt (fun v => (x ^ 2 + v ^ 2) / 2 + costate * v) (u + costate) u ∧
    (∀ v : ℝ, (x ^ 2 + (-costate) ^ 2) / 2 + costate * (-costate) ≤ (x ^ 2 + v ^ 2) / 2 + costate * v) ∧
    HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
  have hsquare (z : ℝ) : HasDerivAt (fun y : ℝ => y ^ 2) (2 * z) z := by
    convert (hasDerivAt_id z).pow 2 using 1
    · ext y
      rfl
    · simp
  have hx : HasDerivAt (fun y : ℝ => (y ^ 2 + u ^ 2) / 2 + costate * u) x x := by
    have h := (hsquare x).div_const 2
    convert h.const_add (u ^ 2 / 2 + costate * u) using 1
    · ext y
      ring
    · ring
  have hu : HasDerivAt (fun v : ℝ => (x ^ 2 + v ^ 2) / 2 + costate * v) (u + costate) u := by
    have hquad := (hsquare u).div_const 2
    have hlinear : HasDerivAt (fun v : ℝ => costate * v) costate u := by
      simpa [id] using (hasDerivAt_id u).const_mul costate
    have hconst := hasDerivAt_const u (x ^ 2 / 2)
    have h := (hconst.add hquad).add hlinear
    convert h using 1
    · ext v
      dsimp
      ring
    · ring
  refine ⟨hx, hu, ?_, ?_⟩
  · intro v
    nlinarith [sq_nonneg (v + costate)]
  · convert (hsquare x).div_const 2 using 1
    ring

end
end Optimization.PontryaginAndHjb

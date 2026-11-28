module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace NumericalAnalysis.NumericalPdes

noncomputable section

/-- The one-step residual divided by the time step for sampled exact data. -/
@[book_ref "na-def-fd-scheme"]
def LocalTruncationError {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → ℝ → E →L[ℝ] E) (U : ℝ → ℝ → ℕ → E) (h k : ℝ) (n : ℕ) : E :=
  k⁻¹ • (U h k (n + 1) - G h k (U h k n))

/-- Consistency with orders `(p,q)` on the stated admissible meshes and time interval. -/
@[book_ref "na-def-fd-scheme"]
def FiniteDifferenceConsistent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T p q : ℝ) (admissible : ℝ → ℝ → Prop)
    (G : ℝ → ℝ → E →L[ℝ] E) (U : ℝ → ℝ → ℕ → E) : Prop :=
  ∃ C h₀ k₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ 0 < k₀ ∧
    ∀ h k, admissible h k → h ≤ h₀ → k ≤ k₀ → ∀ n : ℕ,
      (n : ℝ) * k ≤ T →
        ‖LocalTruncationError G U h k n‖ ≤ C * (Real.rpow k p + Real.rpow h q)

/-- Uniform stability of the powers of the one-step operator in its given norm. -/
@[book_ref "na-def-fd-scheme"]
def FiniteDifferenceUniformlyStable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (admissible : ℝ → ℝ → Prop) (G : ℝ → ℝ → E →L[ℝ] E) : Prop :=
  ∃ Cₜ h₀ k₀ : ℝ, 0 < Cₜ ∧ 0 < h₀ ∧ 0 < k₀ ∧
    ∀ h k, admissible h k → h ≤ h₀ → k ≤ k₀ → ∀ n : ℕ, (n : ℝ) * k ≤ T → ‖(G h k) ^ n‖ ≤ Cₜ

/-- Exact discrete variation-of-constants formula for a forced linear recurrence. -/
theorem finiteDifference_error_unroll {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : E →L[ℝ] E) (r e : ℕ → E)
    (hrec : ∀ n, e (n + 1) = G (e n) + r n) :
    ∀ n, e n = (G ^ n) (e 0) +
      ∑ j ∈ Finset.range n, (G ^ (n - 1 - j)) (r j) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hrec n, ih]
    have hterm : ∀ j ∈ Finset.range n,
        G ((G ^ (n - 1 - j)) (r j)) = (G ^ (n - j)) (r j) := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have hexp : n - 1 - j + 1 = n - j := by omega
      rw [← hexp, pow_succ']
      simp only [ContinuousLinearMap.mul_apply]
    calc
      G ((G ^ n) (e 0) +
          ∑ j ∈ Finset.range n, (G ^ (n - 1 - j)) (r j)) + r n
      = (G ^ (n + 1)) (e 0) +
              (∑ j ∈ Finset.range n, (G ^ (n - j)) (r j)) + r n := by
            rw [map_add, map_sum]
            apply congrArg (fun z : E => z + r n)
            congr 1
            · rw [pow_succ']
              simp only [ContinuousLinearMap.mul_apply]
            · apply Finset.sum_congr rfl
              intro j hj
              exact hterm j hj
      _ = (G ^ (n + 1)) (e 0) +
        ∑ j ∈ Finset.range (n + 1), (G ^ (n + 1 - 1 - j)) (r j) := by
          simp [Finset.sum_range_succ, add_assoc]

/-- Stability of all powers up to time `n` bounds a forced recurrence's total error. -/
theorem finiteDifference_forced_error_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (G : E →L[ℝ] E) (r e : ℕ → E)
    (hrec : ∀ m, e (m + 1) = G (e m) + r m)
    (n : ℕ) (B R : ℝ) (hB : 0 ≤ B)
    (hstable : ∀ m, m ≤ n → ‖(G ^ m)‖ ≤ B)
    (hforcing : ∀ j, j < n → ‖r j‖ ≤ R) :
    ‖e n‖ ≤ B * ‖e 0‖ + (n : ℝ) * B * R := by
  rw [finiteDifference_error_unroll G r e hrec n]
  have hinitial : ‖(G ^ n) (e 0)‖ ≤ B * ‖e 0‖ := by
    calc
      ‖(G ^ n) (e 0)‖ ≤ ‖(G ^ n)‖ * ‖e 0‖ := (G ^ n).le_opNorm _
      _ ≤ B * ‖e 0‖ := mul_le_mul_of_nonneg_right (hstable n le_rfl) (norm_nonneg _)
  have hterm : ∀ j ∈ Finset.range n,
      ‖(G ^ (n - 1 - j)) (r j)‖ ≤ B * R := by
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hexp : n - 1 - j ≤ n := by omega
    calc
      ‖(G ^ (n - 1 - j)) (r j)‖
          ≤ ‖(G ^ (n - 1 - j))‖ * ‖r j‖ := (G ^ (n - 1 - j)).le_opNorm _
      _ ≤ B * R := mul_le_mul (hstable (n - 1 - j) hexp) (hforcing j hjn)
            (norm_nonneg _) hB
  have hsum : ‖∑ j ∈ Finset.range n, (G ^ (n - 1 - j)) (r j)‖
      ≤ (n : ℝ) * (B * R) := by
    calc
      ‖∑ j ∈ Finset.range n, (G ^ (n - 1 - j)) (r j)‖
          ≤ ∑ j ∈ Finset.range n, ‖(G ^ (n - 1 - j)) (r j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range n, B * R :=
            Finset.sum_le_sum fun j hj => hterm j hj
      _ = (n : ℝ) * (B * R) := by simp
  calc
    ‖(G ^ n) (e 0) + ∑ j ∈ Finset.range n, (G ^ (n - 1 - j)) (r j)‖
        ≤ ‖(G ^ n) (e 0)‖ +
            ‖∑ j ∈ Finset.range n, (G ^ (n - 1 - j)) (r j)‖ := norm_add_le _ _
    _ ≤ B * ‖e 0‖ + (n : ℝ) * (B * R) := add_le_add hinitial hsum
    _ = B * ‖e 0‖ + (n : ℝ) * B * R := by ring

/-- One-step error recurrence for a sampled exact solution and an explicit scheme. -/
theorem finiteDifference_oneStep_error {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (G : ℝ → ℝ → E →L[ℝ] E)
    (U v : ℝ → ℝ → ℕ → E) (h k : ℝ) (hk : k ≠ 0)
    (hstep : ∀ n, v h k (n + 1) = G h k (v h k n)) (n : ℕ) :
    U h k (n + 1) - v h k (n + 1) =
      G h k (U h k n - v h k n) + k • LocalTruncationError G U h k n := by
  calc
    U h k (n + 1) - v h k (n + 1) = U h k (n + 1) - G h k (v h k n) := by
      rw [hstep n]
    _ = G h k (U h k n - v h k n) + k • LocalTruncationError G U h k n := by
      rw [map_sub, LocalTruncationError, smul_smul, mul_inv_cancel₀ hk, one_smul]
      abel

/- Stability and order-(1,2) consistency give the standard finite-time error bound. -/
theorem finiteDifference_stability_consistency_error_bound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ)
    (admissible : ℝ → ℝ → Prop) (G : ℝ → ℝ → E →L[ℝ] E)
    (U v : ℝ → ℝ → ℕ → E)
    (hcons : FiniteDifferenceConsistent T 1 2 admissible G U)
    (hstable : FiniteDifferenceUniformlyStable T admissible G)
    (h k : ℝ) (hk : 0 < k) (hadm : admissible h k)
    (n : ℕ) (hn : (n : ℝ) * k ≤ T)
    (hstep : ∀ m, v h k (m + 1) = G h k (v h k m)) :
    ∃ Cτ Cₜ h₀ k₀, 0 < Cτ ∧ 0 < Cₜ ∧ 0 < h₀ ∧ 0 < k₀ ∧
      ((h ≤ h₀ ∧ k ≤ k₀) →
        ‖U h k n - v h k n‖ ≤
          Cₜ * ‖U h k 0 - v h k 0‖ +
            (n : ℝ) * k * Cₜ * Cτ * (Real.rpow k 1 + Real.rpow h 2)) := by
  rcases hcons with ⟨Cτ, h₀, k₀, hCτ, hh₀, hk₀, hτ⟩
  rcases hstable with ⟨Cₜ, h₁, k₁, hCₜ, hh₁, hk₁, hG⟩
  refine ⟨Cτ, Cₜ, min h₀ h₁, min k₀ k₁, hCτ, hCₜ, lt_min hh₀ hh₁, lt_min hk₀ hk₁, ?_⟩
  rintro ⟨hhsmall, hksmall⟩
  have hhsmall₀ : h ≤ h₀ := le_trans hhsmall (min_le_left _ _)
  have hksmall₀ : k ≤ k₀ := le_trans hksmall (min_le_left _ _)
  have hhsmall₁ : h ≤ h₁ := le_trans hhsmall (min_le_right _ _)
  have hksmall₁ : k ≤ k₁ := le_trans hksmall (min_le_right _ _)
  have hrec : ∀ m, U h k (m + 1) - v h k (m + 1) =
      G h k (U h k m - v h k m) + k • LocalTruncationError G U h k m := by
    intro m
    exact finiteDifference_oneStep_error G U v h k (ne_of_gt hk) hstep m
  have hpow : ∀ m, m ≤ n → ‖(G h k ^ m)‖ ≤ Cₜ := by
    intro m hmn
    apply hG h k hadm hhsmall₁ hksmall₁ m
    calc
      (m : ℝ) * k ≤ (n : ℝ) * k :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) (le_of_lt hk)
      _ ≤ T := hn
  have hforce : ∀ j, j < n →
      ‖k • LocalTruncationError G U h k j‖ ≤
        k * (Cτ * (Real.rpow k 1 + Real.rpow h 2)) := by
    intro j hj
    have hjt : (j : ℝ) * k ≤ T := by
      calc
        (j : ℝ) * k ≤ (n : ℝ) * k :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt hj)) (le_of_lt hk)
        _ ≤ T := hn
    have hτj := hτ h k hadm hhsmall₀ hksmall₀ j hjt
    calc
      ‖k • LocalTruncationError G U h k j‖
          = k * ‖LocalTruncationError G U h k j‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
      _ ≤ k * (Cτ * (Real.rpow k 1 + Real.rpow h 2)) :=
            mul_le_mul_of_nonneg_left hτj (le_of_lt hk)
  have hbase := finiteDifference_forced_error_bound (G h k)
    (fun j => k • LocalTruncationError G U h k j)
    (fun j => U h k j - v h k j) hrec n Cₜ
    (k * (Cτ * (Real.rpow k 1 + Real.rpow h 2))) (le_of_lt hCₜ) hpow hforce
  calc
    ‖U h k n - v h k n‖
        ≤ Cₜ * ‖U h k 0 - v h k 0‖ +
            (n : ℝ) * Cₜ * (k * (Cτ * (Real.rpow k 1 + Real.rpow h 2))) := hbase
    _ = Cₜ * ‖U h k 0 - v h k 0‖ +
          (n : ℝ) * k * Cₜ * Cτ * (Real.rpow k 1 + Real.rpow h 2) := by ring

/-
The tagged Lax equivalence claim remains open: the recurrence and stability-consistency
error bounds above do not formalize well-posedness, admissible uniform-grid families,
boundary compatibility, the topology of mesh refinement, or the converse
convergence-implies-stability argument (uniform boundedness principle).
Consequently this module deliberately does not attach `na-thm-lax` to a proxy statement.
-/
/-- The von Neumann bound, with constants independent of wave number and small time step. -/
@[book_ref "na-def-von-neumann-cfl"]
def VonNeumannStable (g : ℝ → ℝ → ℂ) : Prop :=
  ∃ C k₀ : ℝ, 0 ≤ C ∧ 0 < k₀ ∧
    ∀ k θ : ℝ, 0 < k → k ≤ k₀ → θ ∈ Set.Icc (-Real.pi) Real.pi →
      ‖g k θ‖ ≤ 1 + C * k

/-- The numerical domain of dependence of a nearest-neighbor stencil after `n` steps. -/
@[book_ref "na-def-von-neumann-cfl"]
def InNumericalDomainOfDependence (h : ℝ) (n : ℕ) (x x₀ : ℝ) : Prop :=
  |x - x₀| ≤ (n : ℝ) * h

/-- The characteristic foot for speed `c`, time step `k`, and `n` steps. -/
@[book_ref "na-def-von-neumann-cfl"]
def CharacteristicFoot (x₀ c k : ℝ) (n : ℕ) : ℝ :=
  x₀ - c * ((n : ℝ) * k)

/-- The Courant-number condition for a nearest-neighbor explicit stencil. -/
@[book_ref "na-def-von-neumann-cfl"]
def CFLCondition (c k h : ℝ) : Prop := |c * k / h| ≤ 1

/-- For positive mesh and time steps, geometric containment is equivalent to CFL. -/
@[book_ref "na-def-von-neumann-cfl"]
theorem nearestNeighbor_CFL_iff (x₀ c k h : ℝ) (_hk : 0 < k) (hh : 0 < h) :
    (∀ n : ℕ, InNumericalDomainOfDependence h n (CharacteristicFoot x₀ c k n) x₀) ↔
      CFLCondition c k h := by
  constructor
  · intro hcontain
    have h1 : |c * k| ≤ h := by
      simpa [InNumericalDomainOfDependence, CharacteristicFoot] using hcontain 1
    have h1' : |c * k| ≤ 1 * h := by simpa using h1
    have hq : |c * k| / h ≤ 1 := by
      exact (div_le_iff₀ hh).2 h1'
    simpa [CFLCondition, abs_div, abs_of_pos hh] using hq
  · intro hc n
    have hspeed : |c * k| ≤ h := by
      have hq : |c * k| / h ≤ 1 := by
        simpa [CFLCondition, abs_div, abs_of_pos hh, one_mul] using hc
      have h1' : |c * k| ≤ 1 * h := (div_le_iff₀ hh).1 hq
      simpa using h1'
    change |CharacteristicFoot x₀ c k n - x₀| ≤ (n : ℝ) * h
    rw [CharacteristicFoot, show x₀ - c * ((n : ℝ) * k) - x₀ = (-(n : ℝ)) * (c * k) by ring, abs_mul]
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
    exact mul_le_mul_of_nonneg_left hspeed (Nat.cast_nonneg n)

/-- The Fourier amplification factor of the one-dimensional FTCS heat scheme. -/
def FTCSAmplificationFactor (μ θ : ℝ) : ℝ :=
  1 - 4 * μ * (Real.sin (θ / 2)) ^ 2

/-- FTCS has modulus at most one at every wave number exactly for `0 ≤ μ ≤ 1/2`. -/
@[book_ref "na-prop-ftcs"]
theorem ftcs_amplification_bound_iff (μ : ℝ) :
    (∀ θ ∈ Set.Icc (-Real.pi) Real.pi, |FTCSAmplificationFactor μ θ| ≤ 1) ↔
      0 ≤ μ ∧ μ ≤ 1 / 2 := by
  constructor
  · intro h
    have hπ : |FTCSAmplificationFactor μ Real.pi| ≤ 1 :=
      h Real.pi ⟨by linarith [Real.pi_pos], le_rfl⟩
    have hπ' : |1 - 4 * μ| ≤ 1 := by
      simpa [FTCSAmplificationFactor, Real.sin_pi_div_two] using hπ
    rcases abs_le.mp hπ' with ⟨hlo, hhi⟩
    constructor <;> nlinarith
  · rintro ⟨hμ₀, hμ₁⟩ θ hθ
    have hs₀ : 0 ≤ (Real.sin (θ / 2)) ^ 2 := sq_nonneg _
    have hs₁ : (Real.sin (θ / 2)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hfactor : 0 ≤ 4 * μ := by positivity
    have hprod₀ : 0 ≤ 4 * μ * (Real.sin (θ / 2)) ^ 2 := mul_nonneg hfactor hs₀
    have hmul := mul_le_mul_of_nonneg_left hs₁ hfactor
    have hprod₁ : 4 * μ * (Real.sin (θ / 2)) ^ 2 ≤ 2 := by nlinarith
    have _ := hθ
    rw [FTCSAmplificationFactor]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- The full arithmetic answer to the FTCS stability exercise. -/
@[book_ref "na-ex-9-1"]
theorem exercise_9_1_ftcs_stability (μ : ℝ) :
    ((∀ θ ∈ Set.Icc (-Real.pi) Real.pi, |FTCSAmplificationFactor μ θ| ≤ 1) ↔
      0 ≤ μ ∧ μ ≤ 1 / 2) ∧
      FTCSAmplificationFactor (3 / 4) Real.pi = -2 := by
  constructor
  · exact ftcs_amplification_bound_iff μ
  · norm_num [FTCSAmplificationFactor, Real.sin_pi_div_two]

/-- The unstable alternating mode has amplification `-2` at `μ = 3/4`. -/
@[book_ref "na-ex-ftcs-unstable"]
theorem ftcs_alternating_mode_amplification :
    FTCSAmplificationFactor (3 / 4) Real.pi = -2 := by
  norm_num [FTCSAmplificationFactor, Real.sin_pi_div_two]

/-- The alternating-mode amplitude doubles at every FTCS step when `μ = 3/4`. -/
@[book_ref "na-ex-ftcs-unstable"]
theorem ftcs_alternating_mode_growth (n : ℕ) : |(-2 : ℝ) ^ n| = 2 ^ n := by
  simp

/-- The three interior entries after one zero-boundary FTCS heat step. -/
structure ThreeInteriorValues where
  first : ℝ
  second : ℝ
  third : ℝ
  deriving DecidableEq

@[ext]
theorem ThreeInteriorValues.ext {x y : ThreeInteriorValues}
    (h₁ : x.first = y.first) (h₂ : x.second = y.second) (h₃ : x.third = y.third) : x = y := by
  cases x
  cases y
  simp_all

def FTCSThreeInteriorStep (μ : ℝ) (u : ThreeInteriorValues) : ThreeInteriorValues :=
  { first := u.first + μ * (0 - 2 * u.first + u.second),
    second := u.second + μ * (u.first - 2 * u.second + u.third),
    third := u.third + μ * (u.second - 2 * u.third + 0) }

/-- One exactly checkable three-cell heat step at `μ = 1/4`. -/
@[book_ref "na-ex-ftcs"]
theorem ftcs_three_cell_step :
    FTCSThreeInteriorStep (1 / 4) ⟨1, 0, 0⟩ = ⟨1 / 2, 1 / 4, 0⟩ := by
  ext <;> norm_num [FTCSThreeInteriorStep]

/-- Boundedness of a bilinear form with the stated operator-norm constant. -/
@[book_ref "na-def-galerkin-fem"]
def BilinearFormBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E →L[ℝ] E →L[ℝ] ℝ) (M : ℝ) : Prop :=
  ∀ w v, ‖a w v‖ ≤ M * ‖w‖ * ‖v‖

/-- Coercivity of a bilinear form with the stated constant. -/
@[book_ref "na-def-galerkin-fem"]
def BilinearFormCoercive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E →L[ℝ] E →L[ℝ] ℝ) (α : ℝ) : Prop :=
  ∀ v, α * ‖v‖ ^ 2 ≤ a v v

/-- A continuous coercive bilinear form with positive boundedness and coercivity constants. -/
@[book_ref "na-def-galerkin-fem"]
def IsContinuousCoerciveBilinearForm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (a : E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  ∃ M α : ℝ, 0 < M ∧ 0 < α ∧ BilinearFormBounded a M ∧ BilinearFormCoercive a α

/-- The conforming Galerkin equation on a finite-dimensional subspace. -/
@[book_ref "na-def-galerkin-fem"]
def ConformingGalerkinSolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E →L[ℝ] E →L[ℝ] ℝ) (l : E →L[ℝ] ℝ)
    (Vh : Submodule ℝ E) [FiniteDimensional ℝ Vh] (uₕ : E) : Prop :=
  uₕ ∈ Vh ∧ ∀ vₕ, vₕ ∈ Vh → a uₕ vₕ = l vₕ

/-- Best-approximation error over a conforming finite-dimensional subspace. -/
@[book_ref "na-thm-cea"]
def BestApproximationError {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E) (Vh : Submodule ℝ E) : ℝ :=
  sInf (Set.range fun vₕ : Vh => ‖u - (vₕ : E)‖)

/-- Céa's quasi-optimality estimate for the conforming Galerkin solution. -/
@[book_ref "na-thm-cea"]
theorem cea_quasi_optimality {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (a : E →L[ℝ] E →L[ℝ] ℝ) (l : E →L[ℝ] ℝ)
    (Vh : Submodule ℝ E) [FiniteDimensional ℝ Vh] (u uₕ : E) (M α : ℝ)
    (hM : 0 < M) (hα : 0 < α)
    (hbound : BilinearFormBounded a M) (hcoercive : BilinearFormCoercive a α)
    (hu : ∀ v, a u v = l v)
    (hgal : ConformingGalerkinSolution a l Vh uₕ) :
    ‖u - uₕ‖ ≤ (M / α) * BestApproximationError u Vh := by
  let e := u - uₕ
  have horth : ∀ v, v ∈ Vh → a e v = 0 := by
    intro v hv
    change a (u - uₕ) v = 0
    have hm : a (u - uₕ) = a u - a uₕ := map_sub _ _ _
    rw [hm]
    change a u v - a uₕ v = 0
    rw [hu v, hgal.2 v hv]
    ring
  have hset_nonempty : (Set.range fun vₕ : Vh => ‖u - (vₕ : E)‖).Nonempty :=
    ⟨‖u - (0 : Vh)‖, ⟨0, rfl⟩⟩
  have hαdiv : 0 < M / α := div_pos hM hα
  have hbest : ‖e‖ / (M / α) ≤ BestApproximationError u Vh := by
    apply le_csInf hset_nonempty
    rintro d ⟨vₕ, rfl⟩
    by_cases he : e = 0
    · simp [he]
    · have hnorm : 0 < ‖e‖ := norm_pos_iff.mpr he
      have hmem : (vₕ : E) - uₕ ∈ Vh := Vh.sub_mem vₕ.2 hgal.1
      have hdecomp : a e e = a e (u - (vₕ : E)) := by
        calc
          a e e = a e ((u - (vₕ : E)) + ((vₕ : E) - uₕ)) := by
            congr 1
            dsimp [e]
            abel
          _ = a e (u - (vₕ : E)) + a e ((vₕ : E) - uₕ) := map_add _ _ _
          _ = a e (u - (vₕ : E)) := by rw [horth _ hmem, add_zero]
      have hestimate : α * ‖e‖ ^ 2 ≤ M * ‖e‖ * ‖u - (vₕ : E)‖ := by
        calc
          α * ‖e‖ ^ 2 ≤ a e e := hcoercive e
          _ = a e (u - (vₕ : E)) := hdecomp
          _ ≤ ‖a e (u - (vₕ : E))‖ := le_abs_self _
          _ ≤ M * ‖e‖ * ‖u - (vₕ : E)‖ := hbound e (u - (vₕ : E))
      have hcancel : α * ‖e‖ ≤ M * ‖u - (vₕ : E)‖ := by
        apply (mul_le_mul_iff_left₀ hnorm).mp
        nlinarith [hestimate]
      have hpoint : ‖e‖ ≤ (M / α) * ‖u - (vₕ : E)‖ := by
        have hdivα : ‖e‖ ≤ (M * ‖u - (vₕ : E)‖) / α := by
          apply (le_div_iff₀ hα).2
          nlinarith [hcancel]
        calc
          ‖e‖ ≤ (M * ‖u - (vₕ : E)‖) / α := hdivα
          _ = (M / α) * ‖u - (vₕ : E)‖ := by ring
      have hdiv : ‖e‖ / (M / α) ≤ ‖u - (vₕ : E)‖ :=
        (div_le_iff₀ hαdiv).2 (by nlinarith [hpoint])
      exact hdiv
  have hfinal := (div_le_iff₀ hαdiv).1 hbest
  dsimp [BestApproximationError] at hfinal
  simpa [BestApproximationError, mul_comm] using hfinal

/-- With `M = α`, Céa's estimate is the best-approximation bound. -/
@[book_ref "na-ex-9-2"]
theorem cea_equal_constants {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (a : E →L[ℝ] E →L[ℝ] ℝ) (l : E →L[ℝ] ℝ)
    (Vh : Submodule ℝ E) [FiniteDimensional ℝ Vh] (u uₕ : E) (M : ℝ)
    (hM : 0 < M) (hbound : BilinearFormBounded a M)
    (hcoercive : BilinearFormCoercive a M) (hu : ∀ v, a u v = l v)
    (hgal : ConformingGalerkinSolution a l Vh uₕ) :
    ‖u - uₕ‖ ≤ BestApproximationError u Vh := by
  have h := cea_quasi_optimality a l Vh u uₕ M M hM hM hbound hcoercive hu hgal
  simpa [div_self hM.ne'] using h

/-- The error-budget inequality in one common norm. -/
@[book_ref "na-def-error-budget"]
theorem compatible_error_budget {E : Type*} [NormedAddCommGroup E]
    (uTrue uModel uDisc uAlg : E) :
    ‖uTrue - uAlg‖ ≤ ‖uTrue - uModel‖ + ‖uModel - uDisc‖ + ‖uDisc - uAlg‖ := by
  have hdecomp : uTrue - uAlg = (uTrue - uModel) + (uModel - uDisc) + (uDisc - uAlg) := by abel
  rw [hdecomp]
  calc
    ‖(uTrue - uModel) + (uModel - uDisc) + (uDisc - uAlg)‖
        ≤ ‖(uTrue - uModel) + (uModel - uDisc)‖ + ‖uDisc - uAlg‖ := norm_add_le _ _
    _ ≤ ‖uTrue - uModel‖ + ‖uModel - uDisc‖ + ‖uDisc - uAlg‖ := by
      exact add_le_add (norm_add_le (uTrue - uModel) (uModel - uDisc)) le_rfl

/-- The measurement uncertainty is the largest of the four listed indicators. -/
@[book_ref "na-ex-9-3"]
theorem exercise_9_3_measurement_dominates :
    (2 : ℝ) / 1000 < 3 / 1000 ∧ (4 : ℝ) / 10000 < 3 / 1000 ∧
      (1 : ℝ) / 100000000 < 3 / 1000 := by
  norm_num

end

end NumericalAnalysis.NumericalPdes

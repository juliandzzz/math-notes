module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace TheoreticalComputerScience.QuantumComputation

/-- Squared Hilbert norm of a finite complex amplitude vector. -/
def stateNormSq {ι : Type*} [Fintype ι] (psi : ι → ℂ) : ℝ := ∑ x, Complex.normSq (psi x)

/-- Finite-dimensional pure quantum state: a complex amplitude vector with unit norm. -/
@[book_ref "tcs-u9-def-quantum-state"]
def IsPureState {ι : Type*} [Fintype ι] (psi : ι → ℂ) : Prop := stateNormSq psi = 1

/-- Born probability of a computational-basis outcome. -/
@[book_ref "tcs-u9-def-quantum-state"]
def bornProbability {ι : Type*} (psi : ι → ℂ) (x : ι) : ℝ := Complex.normSq (psi x)

/-- Unitarity of a finite complex matrix, stated as `U† U = I`. -/
def IsUnitaryMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) : Prop := Matrix.conjTranspose U * U = 1

/-- Hadamard matrix `2⁻¹/² [[1,1],[1,-1]]`. -/
@[book_ref "tcs-u9-def-quantum-state"]
noncomputable def hadamard : Matrix (Fin 2) (Fin 2) ℂ := fun i j =>
  let c : ℂ := (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)
  if i.val = 1 ∧ j.val = 1 then -c else c

/-- Pauli `X`. -/
@[book_ref "tcs-u9-def-quantum-state"]
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := fun i j => if i.val ≠ j.val then 1 else 0

/-- Pauli `Z`. -/
@[book_ref "tcs-u9-def-quantum-state"]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := fun i j => if i = j then if i.val = 0 then 1 else -1 else 0

/-- Computational-basis permutation for CNOT: `|a,b⟩ ↦ |a,a xor b⟩`. -/
def cnotBasis (i : Fin 4) : Fin 4 :=
  ⟨if i.val = 2 then 3 else if i.val = 3 then 2 else i.val, by split_ifs <;> omega⟩

@[book_ref "tcs-u9-def-quantum-state"]
def cnot : Matrix (Fin 4) (Fin 4) ℂ := fun i j => if i = cnotBasis j then 1 else 0

/-- The three standard gates above are unitary; CNOT is the permutation matrix of an
involution on its four computational basis states. -/
@[book_ref "tcs-u9-def-quantum-state"]
theorem standard_gates_unitary :
    IsUnitaryMatrix hadamard ∧ IsUnitaryMatrix pauliX ∧ IsUnitaryMatrix pauliZ ∧ IsUnitaryMatrix cnot := by
  classical
  have hsqrt2 : 0 < Real.sqrt (2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsquare : (Real.sqrt (2 : ℝ))⁻¹ * (Real.sqrt (2 : ℝ))⁻¹ = (1 / 2 : ℝ) := by
    field_simp [ne_of_gt hsqrt2]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hsquareC : ((Real.sqrt (2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt (2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    have h := congrArg (fun r : ℝ => (r : ℂ)) hsquare
    rw [Complex.ofReal_mul, Complex.ofReal_inv] at h
    norm_num at h ⊢
    exact h
  have hcnotsq (i : Fin 4) : cnotBasis (cnotBasis i) = i := by fin_cases i <;> simp [cnotBasis]
  constructor
  · unfold IsUnitaryMatrix
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hadamard, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, Complex.conj_ofReal, hsquareC] <;> norm_num
  constructor
  · unfold IsUnitaryMatrix
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
  constructor
  · unfold IsUnitaryMatrix
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliZ, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ]
  · unfold IsUnitaryMatrix
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cnot, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, cnotBasis, hcnotsq]

/-- Bell state's two-qubit coefficient matrix. Diagonal amplitudes are the same nonzero
normalizing coefficient; off-diagonal amplitudes vanish. -/
@[book_ref "tcs-u9-exer-bell"]
def bellCoefficient (c : ℂ) (i j : Fin 2) : ℂ := if i = j then c else 0

/-- Normalized two-qubit Bell amplitude vector. -/
@[book_ref "tcs-u9-exer-bell"]
def bellState (c : ℂ) : Fin 2 × Fin 2 → ℂ := fun x => bellCoefficient c x.1 x.2

@[book_ref "tcs-u9-exer-bell"]
theorem bellState_isPureState (c : ℂ) (hc : Complex.normSq c = 1 / 2) : IsPureState (bellState c) := by
  classical
  unfold IsPureState stateNormSq bellState
  simp [bellCoefficient, Fintype.sum_prod_type]
  nlinarith [hc]


/-- The Bell state cannot factor as a tensor product: every product coefficient matrix has
zero determinant, whereas this Bell coefficient matrix has determinant `c² ≠ 0`. -/
@[book_ref "tcs-u9-exer-bell"]
theorem bell_state_not_product (c : ℂ) (hc : c ≠ 0) :
    ¬ ∃ a b : Fin 2 → ℂ, ∀ i j, bellCoefficient c i j = a i * b j := by
  rintro ⟨a, b, h⟩
  have h₀₀ := h 0 0
  have h₀₁ := h 0 1
  have h₁₀ := h 1 0
  have h₁₁ := h 1 1
  simp [bellCoefficient] at h₀₀ h₀₁ h₁₀ h₁₁
  have hz₀₁ : a 0 * b 1 = 0 := by
    rcases h₀₁ with ha | hb
    · simp [ha]
    · simp [hb]
  have hz₁₀ : a 1 * b 0 = 0 := by
    rcases h₁₀ with ha | hb
    · simp [ha]
    · simp [hb]
  have hcc : c * c = 0 := by
    calc
      c * c = (a 0 * b 0) * (a 1 * b 1) := by rw [← h₀₀, ← h₁₁]
      _ = (a 0 * b 1) * (a 1 * b 0) := by ring
      _ = 0 := by rw [hz₀₁, hz₁₀]; ring
  exact (mul_ne_zero hc hc) hcc

/-- Inner-product-preserving cloning of two states with overlap `c` would require output
overlap `c²`; this scalar obstruction excludes a pair with overlap neither zero nor one. -/
@[book_ref "tcs-u9-thm-no-cloning"]
theorem no_cloning_innerProduct_obstruction (c : ℂ) (hc0 : c ≠ 0) (hc1 : c ≠ 1) : c ≠ c ^ 2 := by
  intro h
  have hz : c * (1 - c) = 0 := by
    calc
      c * (1 - c) = c - c ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hz with hc | hc
  · exact hc0 hc
  · exact hc1 (by simpa using (sub_eq_zero.mp hc).symm)

/-- Recursive path-sum expansion of a finite matrix circuit. -/
def circuitProduct {α : Type*} [Fintype α] [DecidableEq α] : List (Matrix α α ℂ) → Matrix α α ℂ
  | [] => 1
  | U :: rest => U * circuitProduct rest

def feynmanPathSum {α : Type*} [Fintype α] [DecidableEq α] : List (Matrix α α ℂ) → α → α → ℂ
  | [], x, y => if x = y then 1 else 0
  | U :: rest, x, y => ∑ z, U x z * feynmanPathSum rest z y

/-- Matrix multiplication is exactly the sum over intermediate computational-basis paths.
The result is the algebraic path expansion used in BQP-to-PSPACE simulation; precision and
space-complexity simulation are outside this finite-dimensional identity. -/
@[book_ref "tcs-u9-thm-bqp-pspace"]
theorem feynman_pathSum_matrixProduct {α : Type*} [Fintype α] [DecidableEq α]
    (gates : List (Matrix α α ℂ)) (x y : α) :
    feynmanPathSum gates x y = circuitProduct gates x y := by
  induction gates generalizing x y with
  | nil => simp [feynmanPathSum, circuitProduct, Matrix.one_apply]
  | cons U rest ih => simp [feynmanPathSum, circuitProduct, Matrix.mul_apply, ih]

/-- Phase-kickback sign in the Deutsch--Jozsa zero-outcome amplitude. -/
@[book_ref "tcs-u9-prop-simon"]
def deutschJozsaSign (b : Bool) : ℝ := if b then -1 else 1

@[book_ref "tcs-u9-prop-simon"]
noncomputable def deutschJozsaZeroAmplitude {X : Type*} [Fintype X] (f : X → Bool) (normalizer : ℝ) : ℝ :=
  (∑ x, deutschJozsaSign (f x)) / normalizer

/-- Balanced means exactly half the finite input domain maps to one. -/
@[book_ref "tcs-u9-prop-simon"]
def IsBalancedBooleanFunction {X : Type*} [Fintype X] (f : X → Bool) : Prop :=
  2 * (Finset.univ.filter (fun x => f x = true)).card = Fintype.card X

private theorem deutschJozsa_sign_sum {X : Type*} [Fintype X] [DecidableEq X] (f : X → Bool) :
    (∑ x, deutschJozsaSign (f x)) =
      (Fintype.card X : ℝ) - 2 * (Finset.univ.filter (fun x => f x = true)).card := by
  classical
  calc
    (∑ x, deutschJozsaSign (f x)) = ∑ x, (1 - 2 * if f x = true then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      cases f x <;> norm_num [deutschJozsaSign]
    _ = (Fintype.card X : ℝ) - 2 * (Finset.univ.filter (fun x => f x = true)).card := by
      have hcount : (∑ x : X, if f x = true then (1 : ℝ) else 0) =
          (Finset.univ.filter (fun x => f x = true)).card := by
        classical
        rw [← Finset.sum_filter]
        simp
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [hcount]

/-- Deutsch--Jozsa amplitude identity: constant functions yield amplitude `±1`, while a
balanced function yields zero. `normalizer` is the domain cardinality. -/
@[book_ref "tcs-u9-prop-simon"]
theorem deutschJozsa_constant_amplitude {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → Bool) (normalizer : ℝ) (hnorm : normalizer = Fintype.card X)
    (hconst : ∀ x, f x = false) (hnonzero : normalizer ≠ 0) :
    deutschJozsaZeroAmplitude f normalizer = 1 := by
  unfold deutschJozsaZeroAmplitude
  have hcard : (Fintype.card X : ℝ) ≠ 0 := by simpa [hnorm] using hnonzero
  rw [deutschJozsa_sign_sum, hnorm]
  simp [hconst, hcard]

@[book_ref "tcs-u9-prop-simon"]
theorem deutschJozsa_balanced_amplitude {X : Type*} [Fintype X] [DecidableEq X]
    (f : X → Bool) (normalizer : ℝ) (hnorm : normalizer = (Fintype.card X : ℝ))
    (hbalanced : IsBalancedBooleanFunction f) (hnonzero : normalizer ≠ 0) :
    deutschJozsaZeroAmplitude f normalizer = 0 := by
  unfold deutschJozsaZeroAmplitude
  rw [deutschJozsa_sign_sum, hnorm]
  have hbalancedR : (2 : ℝ) * (Finset.univ.filter (fun x => f x = true)).card = (Fintype.card X : ℝ) := by
    exact_mod_cast hbalanced
  have hcard : (Fintype.card X : ℝ) ≠ 0 := by simpa [hnorm] using hnonzero
  field_simp [hcard]
  linarith [hbalancedR]

/-- Discrete Fourier matrix `QFT_Q[x,y] = scale * omega^(x*y)` on `Fin Q`. -/
@[book_ref "tcs-u9-def-qft"]
def qftMatrix (Q : ℕ) (omega scale : ℂ) : Matrix (Fin Q) (Fin Q) ℂ := fun x y =>
  scale * omega ^ (x.val * y.val)

/-- Root-of-unity orthogonality identity used in the finite Fourier proof. -/
def qftRootOrthogonality (Q : ℕ) (omega : ℂ) : Prop :=
  ∀ x z : Fin Q,
    (∑ y : Fin Q, star (omega ^ (y.val * x.val)) * omega ^ (y.val * z.val)) =
      if x = z then (Q : ℂ) else 0

/-- With root orthogonality and `|scale|² Q = 1`, the QFT matrix satisfies `QFT† QFT = I`. -/
@[book_ref "tcs-u9-exer-qft-unitary"]
theorem qft_unitary_of_root_orthogonality (Q : ℕ) (omega scale : ℂ)
    (horth : qftRootOrthogonality Q omega)
    (hscale : star scale * scale * (Q : ℂ) = 1) : IsUnitaryMatrix (qftMatrix Q omega scale) := by
  classical
  unfold IsUnitaryMatrix
  ext x z
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, qftMatrix]
  calc
    (∑ y : Fin Q, star (scale * omega ^ (y.val * x.val)) * (scale * omega ^ (y.val * z.val)))
        = star scale * scale * (∑ y : Fin Q, star (omega ^ (y.val * x.val)) * omega ^ (y.val * z.val)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y hy
            simp [map_mul, star_mul]
            ring
    _ = if x = z then 1 else 0 := by
      rw [horth x z]
      by_cases hxz : x = z
      · subst z
        simp only [if_pos rfl]
        exact hscale
      · simp [hxz]

/-- Grover's two-dimensional state after `k` iterations, with coordinates `(good,bad)`. -/
noncomputable def groverState (theta : ℝ) : ℕ → ℝ × ℝ
  | 0 => (Real.sin theta, Real.cos theta)
  | k + 1 =>
      (Real.sin (2 * theta) * (groverState theta k).2 + Real.cos (2 * theta) * (groverState theta k).1,
       Real.cos (2 * theta) * (groverState theta k).2 - Real.sin (2 * theta) * (groverState theta k).1)

/-- Grover iteration is a rotation by `2 theta`; this is the exact two-dimensional amplitude
identity, independent of the separate choice of iteration count. -/
@[book_ref "tcs-u9-thm-grover"]
theorem grover_twoDimensional_rotation (theta : ℝ) (k : ℕ) :
    groverState theta k = (Real.sin ((2 * k + 1) * theta), Real.cos ((2 * k + 1) * theta)) := by
  induction k with
  | zero => simp [groverState]
  | succ k ih =>
      simp only [groverState, ih, Prod.mk.injEq]
      constructor
      · have harg : (2 * ((k + 1 : ℕ) : ℝ) + 1) * theta = 2 * theta + (2 * (k : ℝ) + 1) * theta := by
          push_cast
          ring
        rw [harg, Real.sin_add]
      · have harg : (2 * ((k + 1 : ℕ) : ℝ) + 1) * theta = 2 * theta + (2 * (k : ℝ) + 1) * theta := by
          push_cast
          ring
        rw [harg, Real.cos_add]

/-- BBBV hybrid/Cauchy--Schwarz core. `hcs` is the per-database-index Cauchy--Schwarz
estimate and `hmass` is query-register norm conservation. Their sum gives the `4 T²` bound. -/
@[book_ref "tcs-u9-thm-bbbv"]
theorem bbbv_cauchySchwarz_hybrid_sum (T N : ℕ)
    (queryAmplitude : Fin T → Fin N → ℝ) (distance : Fin N → ℝ)
    (hcs : ∀ y, distance y ^ 2 ≤ 4 * (T : ℝ) * ∑ t, (queryAmplitude t y) ^ 2)
    (hmass : ∀ t, ∑ y, (queryAmplitude t y) ^ 2 ≤ 1) :
    (∑ y, distance y ^ 2) ≤ 4 * (T : ℝ) ^ 2 := by
  calc
    (∑ y, distance y ^ 2) ≤ ∑ y, 4 * (T : ℝ) * ∑ t, (queryAmplitude t y) ^ 2 :=
      Finset.sum_le_sum (by intro y hy; exact hcs y)
    _ = 4 * (T : ℝ) * ∑ y, ∑ t, (queryAmplitude t y) ^ 2 := by rw [Finset.mul_sum]
    _ = 4 * (T : ℝ) * ∑ t, ∑ y, (queryAmplitude t y) ^ 2 := by rw [Finset.sum_comm]
    _ ≤ 4 * (T : ℝ) * ∑ t, (1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left
      · exact Finset.sum_le_sum (by intro t ht; exact hmass t)
      · positivity
    _ = 4 * (T : ℝ) ^ 2 := by
      simp
      ring

/-- Total variation between computational-basis measurement distributions, in the finite
complex-amplitude model. -/
@[book_ref "tcs-u9-exer-tv-l2"]
noncomputable def measurementTotalVariation {n : ℕ} (psi phi : Fin n → ℂ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, |Complex.normSq (psi x) - Complex.normSq (phi x)|

/-- Squared Euclidean distance between amplitude vectors. -/
def amplitudeDistanceSq {n : ℕ} (psi phi : Fin n → ℂ) : ℝ :=
  ∑ x, Complex.normSq (psi x - phi x)

private theorem normSq_gap_factor (z w : ℂ) :
    |Complex.normSq z - Complex.normSq w| = |‖z‖ - ‖w‖| * (‖z‖ + ‖w‖) := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have hsum : 0 ≤ ‖z‖ + ‖w‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    |‖z‖ ^ 2 - ‖w‖ ^ 2| = |(‖z‖ - ‖w‖) * (‖z‖ + ‖w‖)| := by congr 1; ring
    _ = |‖z‖ - ‖w‖| * |‖z‖ + ‖w‖| := abs_mul _ _
    _ = |‖z‖ - ‖w‖| * (‖z‖ + ‖w‖) := by rw [abs_of_nonneg hsum]

/-- For unit pure states, the computational-basis total variation distance is at most the
Euclidean L2 distance between their complex amplitude vectors. The proof factors the difference
of squared amplitudes and applies finite-sum Cauchy--Schwarz. -/
@[book_ref "tcs-u9-exer-tv-l2"]
theorem measurement_tv_le_l2 {n : ℕ} (psi phi : Fin n → ℂ)
    (hpsi : IsPureState psi) (hphi : IsPureState phi) :
    measurementTotalVariation psi phi ≤ Real.sqrt (amplitudeDistanceSq psi phi) := by
  let f : Fin n → ℝ := fun x => |‖psi x‖ - ‖phi x‖|
  let g : Fin n → ℝ := fun x => ‖psi x‖ + ‖phi x‖
  have hgap : (∑ x, |Complex.normSq (psi x) - Complex.normSq (phi x)|) = ∑ x, f x * g x := by
    apply Finset.sum_congr rfl
    intro x hx
    exact normSq_gap_factor (psi x) (phi x)
  have hFle (x : Fin n) : f x ≤ ‖psi x - phi x‖ := by
    dsimp [f]
    exact abs_norm_sub_norm_le (psi x) (phi x)
  have hfsq : (∑ x, f x ^ 2) ≤ amplitudeDistanceSq psi phi := by
    unfold amplitudeDistanceSq
    apply Finset.sum_le_sum
    intro x hx
    have hfn : 0 ≤ f x := abs_nonneg _
    have hgn : 0 ≤ ‖psi x - phi x‖ := norm_nonneg _
    have hprod : 0 ≤ (‖psi x - phi x‖ - f x) * (‖psi x - phi x‖ + f x) :=
      mul_nonneg (sub_nonneg.mpr (hFle x)) (add_nonneg hgn hfn)
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [hprod]
  have hgsq : (∑ x, g x ^ 2) ≤ 4 := by
    have hpoint (x : Fin n) : g x ^ 2 ≤ 2 * ‖psi x‖ ^ 2 + 2 * ‖phi x‖ ^ 2 := by
      dsimp [g]
      nlinarith [sq_nonneg (‖psi x‖ - ‖phi x‖)]
    calc
      (∑ x, g x ^ 2) ≤ ∑ x, (2 * ‖psi x‖ ^ 2 + 2 * ‖phi x‖ ^ 2) :=
        Finset.sum_le_sum (by intro x hx; exact hpoint x)
      _ = 2 * (∑ x, ‖psi x‖ ^ 2) + 2 * (∑ x, ‖phi x‖ ^ 2) := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 4 := by
        have hp : (∑ x, ‖psi x‖ ^ 2) = 1 := by
          unfold IsPureState stateNormSq at hpsi
          simpa [Complex.normSq_eq_norm_sq] using hpsi
        have hq : (∑ x, ‖phi x‖ ^ 2) = 1 := by
          unfold IsPureState stateNormSq at hphi
          simpa [Complex.normSq_eq_norm_sq] using hphi
        rw [hp, hq]
        ring
  have hD : 0 ≤ amplitudeDistanceSq psi phi := by
    unfold amplitudeDistanceSq
    apply Finset.sum_nonneg
    intro x hx
    exact Complex.normSq_nonneg _
  have hC := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) f g
  have hC' : (∑ x, f x * g x) ^ 2 ≤ (∑ x, f x ^ 2) * (∑ x, g x ^ 2) := by simpa using hC
  have hGnonneg : 0 ≤ ∑ x, g x ^ 2 := Finset.sum_nonneg (by intro x hx; exact sq_nonneg (g x))
  have hProdSq : (∑ x, f x * g x) ^ 2 ≤ 4 * amplitudeDistanceSq psi phi := by
    calc
      (∑ x, f x * g x) ^ 2 ≤ (∑ x, f x ^ 2) * (∑ x, g x ^ 2) := hC'
      _ ≤ amplitudeDistanceSq psi phi * (∑ x, g x ^ 2) := mul_le_mul_of_nonneg_right hfsq hGnonneg
      _ ≤ amplitudeDistanceSq psi phi * 4 := mul_le_mul_of_nonneg_left hgsq hD
      _ = 4 * amplitudeDistanceSq psi phi := by ring
  have hS : (∑ x, f x * g x) ≤ 2 * Real.sqrt (amplitudeDistanceSq psi phi) := by
    calc
      (∑ x, f x * g x) ≤ Real.sqrt (4 * amplitudeDistanceSq psi phi) :=
        Real.le_sqrt_of_sq_le hProdSq
      _ = 2 * Real.sqrt (amplitudeDistanceSq psi phi) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
  unfold measurementTotalVariation
  rw [hgap]
  nlinarith [hS]

end TheoreticalComputerScience.QuantumComputation

end

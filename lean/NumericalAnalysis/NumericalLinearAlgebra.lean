module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace NumericalAnalysis.NumericalLinearAlgebra

open scoped BigOperators Matrix.Norms.L2Operator InnerProductSpace

/-- A GEPP factorization predicate records the row permutation, unit lower-triangular factor, upper-triangular factor, and partial-pivot multiplier bound. -/
@[book_ref "na-def-gepp"]
def HasGEPPFactors {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (L U : Matrix (Fin n) (Fin n) ℝ),
    (∀ i j, j > i → L i j = 0) ∧
    (∀ i, L i i = 1) ∧
    (∀ i j, i > j → |L i j| ≤ 1) ∧
    (∀ i j, i > j → U i j = 0) ∧
    (∀ i j, A (σ i) j = ∑ k, L i k * U k j)

/-- The GEPP elimination count, indexed by the trailing-block size. -/
@[book_ref "na-def-gepp"]
def geppEliminationFlops (n : ℕ) : ℕ :=
  Finset.sum (Finset.range (n - 1)) (fun j => 2 * (n - j - 1) ^ 2 + (n - j - 1))

/-- The chapter's triangular-substitution count. -/
@[book_ref "na-def-gepp"]
def geppSubstitutionFlops (n : ℕ) : ℕ := 2 * n ^ 2

/-- The maximum absolute entry of a nonempty finite real matrix. -/
noncomputable def matrixMaxEntryAbs {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := by
  letI : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  exact Finset.univ.sup' Finset.univ_nonempty (fun p : Fin n × Fin n => |A p.1 p.2|)

/-- The maximum absolute entry over a finite family of intermediate matrices. -/
noncomputable def maxIntermediateEntryAbs {n : ℕ} (hn : 0 < n)
    (stages : Fin n → Matrix (Fin n) (Fin n) ℝ) : ℝ := by
  letI : Nonempty (Fin n × Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩, ⟨0, hn⟩)⟩
  exact Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin n × Fin n × Fin n => |stages p.1 p.2.1 p.2.2|)

/-- Element growth is the largest intermediate entry magnitude divided by the maximum entry magnitude of the original nonzero matrix. The initial stage is included. -/
@[book_ref "na-def-growth"]
noncomputable def elementGrowthFactor {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℝ) (_hA : A ≠ 0)
    (stages : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (_hInitial : stages ⟨0, hn⟩ = A) : ℝ :=
  maxIntermediateEntryAbs hn stages / matrixMaxEntryAbs hn A

/-- Residual-to-forward-error estimate for an invertible linear system, with residual `b - A xhat`. -/
@[book_ref "na-thm-linear-residual"]
theorem linearResidualForwardEstimate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E ≃L[ℝ] E) (x xhat : E) (b : E) (hb : b = A x) (hb0 : b ≠ 0) :
    ‖x - xhat‖ / ‖x‖ ≤
      (‖(A : E →L[ℝ] E)‖ * ‖(A.symm : E →L[ℝ] E)‖) *
        (‖b - A xhat‖ / ‖b‖) := by
  subst b
  have hx : x ≠ 0 := by
    intro hx
    subst x
    exact hb0 (by simp)
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hbn : 0 < ‖A x‖ := norm_pos_iff.mpr hb0
  have herror : ‖x - xhat‖ ≤ ‖(A.symm : E →L[ℝ] E)‖ * ‖A x - A xhat‖ := by
    have hmap : (A.symm : E →L[ℝ] E) (A x - A xhat) = x - xhat := by simp [map_sub]
    rw [← hmap]
    exact (A.symm : E →L[ℝ] E).le_opNorm _
  have hsolution : ‖A x‖ ≤ ‖(A : E →L[ℝ] E)‖ * ‖x‖ :=
    (A : E →L[ℝ] E).le_opNorm x
  have hratio : ‖A x - A xhat‖ / ‖x‖ ≤
      ‖(A : E →L[ℝ] E)‖ * ‖A x - A xhat‖ / ‖A x‖ := by
    rw [div_le_div_iff₀ hxn hbn]
    nlinarith [norm_nonneg (A x - A xhat), norm_nonneg (A : E →L[ℝ] E)]
  calc
    ‖x - xhat‖ / ‖x‖ ≤
        (‖(A.symm : E →L[ℝ] E)‖ * ‖A x - A xhat‖) / ‖x‖ :=
      div_le_div_of_nonneg_right herror (norm_nonneg x)
    _ = ‖(A.symm : E →L[ℝ] E)‖ * (‖A x - A xhat‖ / ‖x‖) := by ring
    _ ≤ ‖(A.symm : E →L[ℝ] E)‖ *
        (‖(A : E →L[ℝ] E)‖ * ‖A x - A xhat‖ / ‖A x‖) :=
      mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
    _ = (‖(A : E →L[ℝ] E)‖ * ‖(A.symm : E →L[ℝ] E)‖) *
        (‖A x - A xhat‖ / ‖A x‖) := by ring

/-- The chapter's real-matrix definition of symmetric positive definiteness. -/
@[book_ref "na-def-cholesky"]
def SymmetricPositiveDefinite {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A = Matrix.transpose A ∧ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * A i j * x j

def choleskyExampleMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![4, 2; 2, 5]
def choleskyExampleFactor : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 1, 2]

/-- The worked two-by-two Cholesky factorization is exact. -/
@[book_ref "na-ex-cholesky"]
theorem choleskyExample_factorizes :
    choleskyExampleFactor * Matrix.transpose choleskyExampleFactor = choleskyExampleMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [choleskyExampleFactor, choleskyExampleMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The matrix in the Cholesky example is symmetric positive definite. -/
@[book_ref "na-ex-cholesky"]
theorem choleskyExample_isSPD : SymmetricPositiveDefinite choleskyExampleMatrix := by
  change choleskyExampleMatrix = Matrix.transpose choleskyExampleMatrix ∧
    ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * choleskyExampleMatrix i j * x j
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [choleskyExampleMatrix]
  · intro x hx
    have hform : (∑ i : Fin 2, ∑ j : Fin 2, x i * choleskyExampleMatrix i j * x j) =
        4 * (x 0) ^ 2 + 4 * x 0 * x 1 + 5 * (x 1) ^ 2 := by
      norm_num [choleskyExampleMatrix, Fin.sum_univ_succ]
      ring
    have hcoords : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hn
      have h0 : x 0 = 0 := by
        by_contra h0
        exact hn (Or.inl h0)
      have h1 : x 1 = 0 := by
        by_contra h1
        exact hn (Or.inr h1)
      apply hx
      funext i
      fin_cases i <;> simp [h0, h1]
    rcases eq_or_ne (x 1) 0 with h1 | h1
    · have h0 : x 0 ≠ 0 := by
        intro hzero
        exact hcoords.elim (fun h => h hzero) (fun h => h h1)
      rw [hform, h1]
      nlinarith [sq_pos_of_ne_zero h0]
    · rw [hform]
      nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0 + x 1 / 2)]

/-- Householder reflection is `x - 2 (vᵀx)/(vᵀv) v` for nonzero `v`. -/
@[book_ref "na-def-householder-qr"]
noncomputable def householderReflector {n : ℕ} (v x : Fin n → ℝ) (_hv : v ≠ 0) : Fin n → ℝ :=
  fun i => x i - (2 * (∑ j, v j * x j) / (∑ j, v j ^ 2)) * v i

/-- The exact Householder map preserves the Euclidean dot product. -/
theorem householderReflector_dotProduct {n : ℕ} (v x y : Fin n → ℝ) (hv : v ≠ 0) :
    (∑ i, householderReflector v x hv i * householderReflector v y hv i) =
      ∑ i, x i * y i := by
  let den : ℝ := ∑ i, v i ^ 2
  let dx : ℝ := ∑ i, v i * x i
  let dy : ℝ := ∑ i, v i * y i
  let cx : ℝ := 2 * dx / den
  let cy : ℝ := 2 * dy / den
  have hden : den ≠ 0 := by
    intro hzero
    apply hv
    funext i
    have hall : ∀ i ∈ Finset.univ, v i = 0 := by
      apply (Finset.sum_sq_eq_zero_iff Finset.univ v).mp
      simpa [den] using hzero
    exact hall i (Finset.mem_univ i)
  calc
    (∑ i, householderReflector v x hv i * householderReflector v y hv i) =
        ∑ i, (x i - cx * v i) * (y i - cy * v i) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [householderReflector, cx, cy, dx, dy, den]
    _ = (∑ i, x i * y i) - cy * (∑ i, x i * v i) -
          cx * (∑ i, v i * y i) + cx * cy * (∑ i, v i ^ 2) := by
      calc
        (∑ i, (x i - cx * v i) * (y i - cy * v i)) =
            ∑ i, (x i * y i - cy * (x i * v i) - cx * (v i * y i) +
              cx * cy * (v i ^ 2)) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          simp_rw [← Finset.mul_sum]
    _ = ∑ i, x i * y i := by
      have hdx : (∑ i, x i * v i) = dx := by
        dsimp [dx]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      have hdy : (∑ i, v i * y i) = dy := rfl
      have hden' : (∑ i, v i ^ 2) = den := rfl
      rw [hdx, hdy, hden']
      dsimp [cx, cy]
      field_simp [hden]
      ring

private theorem householder_denominator_ne_zero {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    (∑ i, v i ^ 2) ≠ 0 := by
  intro hz
  apply hv
  funext i
  have hall : ∀ i ∈ Finset.univ, v i = 0 := by
    apply (Finset.sum_sq_eq_zero_iff Finset.univ v).mp
    simpa using hz
  exact hall i (Finset.mem_univ i)

/-- The reflector maps its defining normal to its negative. -/
theorem householderReflector_normal {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    householderReflector v v hv = fun i => -v i := by
  have hden := householder_denominator_ne_zero v hv
  have hsum : (∑ j, v j * v j) = ∑ j, v j ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    ring
  funext i
  change v i - (2 * (∑ j, v j * v j) / (∑ j, v j ^ 2)) * v i = -v i
  rw [hsum]
  field_simp [hden]
  ring

/-- Applying an exact Householder reflector twice is the identity. -/
theorem householderReflector_involutive {n : ℕ} (v x : Fin n → ℝ) (hv : v ≠ 0) :
    householderReflector v (householderReflector v x hv) hv = x := by
  have hnormal := householderReflector_normal v hv
  have hdot := householderReflector_dotProduct v v x hv
  have hdotNeg : (∑ i, v i * householderReflector v x hv i) = -(∑ i, v i * x i) := by
    have hdot' : (∑ i, householderReflector v v hv i * householderReflector v x hv i) =
        ∑ i, v i * x i := hdot
    rw [hnormal] at hdot'
    have hneg : (∑ i, -v i * householderReflector v x hv i) =
        -(∑ i, v i * householderReflector v x hv i) := by
      simp [Finset.sum_neg_distrib]
    rw [hneg] at hdot'
    linarith
  have hden := householder_denominator_ne_zero v hv
  funext i
  change householderReflector v x hv i -
      (2 * (∑ j, v j * householderReflector v x hv j) / (∑ j, v j ^ 2)) * v i = x i
  rw [hdotNeg]
  simp only [householderReflector]
  field_simp [hden]
  ring

/-- The exact reflector as a linear map on Euclidean space. -/
noncomputable def householderReflectorLinearMap {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 (householderReflector v (WithLp.ofLp x) hv)
  map_add' x y := by
    ext i
    simp [householderReflector]
    have hsum : (∑ j, v j * (WithLp.ofLp x j + WithLp.ofLp y j)) =
        (∑ j, v j * WithLp.ofLp x j) + (∑ j, v j * WithLp.ofLp y j) := by
      calc
        _ = ∑ j, (v j * WithLp.ofLp x j + v j * WithLp.ofLp y j) := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = _ := by rw [Finset.sum_add_distrib]
    rw [hsum]
    ring
  map_smul' c x := by
    ext i
    simp [householderReflector]
    have hsum : (∑ j, v j * (c * WithLp.ofLp x j)) =
        c * (∑ j, v j * WithLp.ofLp x j) := by
      calc
        (∑ j, v j * (c * WithLp.ofLp x j)) =
            ∑ j, c * (v j * WithLp.ofLp x j) := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = _ := by rw [Finset.mul_sum]
    rw [hsum]
    ring

/-- The exact reflector as a linear equivalence, using its involution law. -/
noncomputable def householderReflectorLinearEquiv {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.ofInvolutive (householderReflectorLinearMap v hv) (by
    intro x
    ext i
    simpa [householderReflectorLinearMap] using
      congrFun (householderReflector_involutive v (WithLp.ofLp x) hv) i)

/-- The exact Householder reflector as a linear isometry of Euclidean space. -/
noncomputable def householderReflectorLinearIsometry {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  { householderReflectorLinearEquiv v hv with
    norm_map' := by
      intro x
      have hnorm : ‖householderReflectorLinearEquiv v hv x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        simpa [householderReflectorLinearEquiv, householderReflectorLinearMap, pow_two] using
          householderReflector_dotProduct v (WithLp.ofLp x) (WithLp.ofLp x) hv
      nlinarith [norm_nonneg (householderReflectorLinearEquiv v hv x), norm_nonneg x]
  }

def householderExampleX : Fin 3 → ℝ := fun i => if i = 0 then 1 else 2
def householderExampleV : Fin 3 → ℝ := fun i => if i = 0 then 4 else 2

/-- The hand-computed reflector sends `(1,2,2)` to `(-3,0,0)`. -/
@[book_ref "na-ex-householder"]
theorem householderExample_result :
    householderReflector householderExampleV householderExampleX (by
      intro h
      have h0 := congrFun h 0
      norm_num [householderExampleV] at h0) = fun i => if i = 0 then -3 else 0 := by
  funext i
  fin_cases i <;>
    norm_num [householderReflector, householderExampleV, householderExampleX, Fin.sum_univ_succ]

def householderZeroFirstVector : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1

/-- Under `Real.sign 0 = 0`, the printed Householder target fails at `x = (0,1)`. -/
theorem householder_zero_first_counterexample :
    (∀ i, householderZeroFirstVector i = householderZeroFirstVector i +
      Real.sign (householderZeroFirstVector 0) *
        Real.sqrt (∑ j, householderZeroFirstVector j ^ 2) * (if i = 0 then 1 else 0)) ∧
    householderReflector householderZeroFirstVector householderZeroFirstVector (by
      intro h
      have h1 := congrFun h 1
      norm_num [householderZeroFirstVector] at h1) 1 = -1 ∧
      (-Real.sign (householderZeroFirstVector 0) * 1 *
        (if (1 : Fin 2) = 0 then 1 else 0)) = 0 := by
  constructor
  · intro i
    simp [householderZeroFirstVector, Real.sign_zero, Fin.sum_univ_succ]
  constructor
  · norm_num [householderReflector, householderZeroFirstVector, Fin.sum_univ_succ]
  · norm_num [householderZeroFirstVector, Real.sign_zero]

def householderZeroFirstPivotVector : Fin 2 → ℝ := fun _ => 1

@[book_ref "na-def-householder-qr"]
theorem householder_zero_coordinate_with_positive_sign :
    householderReflector householderZeroFirstPivotVector householderZeroFirstVector (by
      intro h
      have h0 := congrFun h 0
      norm_num [householderZeroFirstPivotVector] at h0) =
      fun i => if i = 0 then -1 else 0 := by
  funext i
  fin_cases i <;>
    norm_num [householderReflector, householderZeroFirstPivotVector, householderZeroFirstVector,
      Fin.sum_univ_succ]

/-- A stationary splitting `A = M - N` with invertible iteration block. -/
@[book_ref "na-def-stationary"]
def IsStationarySplitting {n : ℕ} (A M N : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsUnit M ∧ A = M - N

/-- The iteration matrix, constant vector, and update associated with a splitting. -/
@[book_ref "na-def-stationary"]
noncomputable def stationaryIterationMatrix {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) := M⁻¹ * N

@[book_ref "na-def-stationary"]
noncomputable def stationaryIterationConstant {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ) := M⁻¹.mulVec b

@[book_ref "na-def-stationary"]
noncomputable def stationaryUpdate {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) :=
  (stationaryIterationMatrix M N).mulVec x + stationaryIterationConstant M b

section

open Filter Topology

private theorem complex_matrix_power_tendsto_zero_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) :
    Tendsto (fun k : ℕ => B ^ k) atTop (𝓝 0) ↔ spectralRadius ℂ B < 1 := by
  constructor
  · intro h
    have hev := (tendsto_zero_iff_norm_tendsto_zero.mp h).eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    have hn : ‖B ^ (N + 1)‖ < 1 := hN _ (Nat.le_succ _)
    have hR : spectralRadius ℂ (B ^ (N + 1)) < 1 := by
      refine (spectralRadius_le_nnnorm (𝕜 := ℂ) _).trans_lt ?_
      exact_mod_cast hn
    by_contra! h
    have hk := (pow_le_pow_left' h (N + 1)).trans
      (spectrum.spectralRadius_pow_le B (N + 1) (Nat.succ_ne_zero _))
    exact (not_lt_of_ge (by simpa only [one_pow] using hk)) hR
  · intro h
    obtain ⟨r, hr, hr1⟩ := exists_between h
    have hrtop : r ≠ ⊤ := (hr1.trans ENNReal.one_lt_top).ne
    have hrlt : r.toReal < 1 := by
      simpa using (ENNReal.toReal_lt_toReal hrtop ENNReal.one_ne_top).mpr hr1
    have hlimit := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius B
    have hbound : ∀ᶠ k : ℕ in atTop, ‖B ^ k‖ ≤ r.toReal ^ k := by
      filter_upwards [hlimit.eventually (gt_mem_nhds hr), eventually_ge_atTop (1 : ℕ)] with k hk hk1
      have hk0 : 0 < (k : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hk1
      have hpow := ENNReal.rpow_lt_rpow hk hk0
      rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hk0), ENNReal.rpow_one,
        ENNReal.rpow_natCast] at hpow
      simpa only [ENNReal.toReal_pow, ENNReal.coe_toReal, coe_nnnorm] using
        ENNReal.toReal_mono (ENNReal.pow_ne_top hrtop) hpow.le
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.toReal_nonneg hrlt)
      (Eventually.of_forall fun _ => norm_nonneg _) hbound

private theorem real_matrix_orbits_tendsto_zero_iff {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    (∀ v : Fin n → ℝ, Tendsto (fun k : ℕ => (B ^ k).mulVec v) atTop (𝓝 0)) ↔
      Tendsto (fun k : ℕ => (B.map Complex.ofReal) ^ k) atTop (𝓝 0) := by
  have hmap (k : ℕ) (i j : Fin n) : ((B.map Complex.ofReal) ^ k) i j =
      Complex.ofReal ((B ^ k) i j) :=
    congr_fun (congr_fun (B.map_pow Complex.ofRealHom k).symm i) j
  constructor
  · intro h
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hj := (tendsto_pi_nhds.mp (h (Pi.single j 1))) i
    have hij : Tendsto (fun k : ℕ => (B ^ k) i j) atTop (𝓝 0) := by
      simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
        Pi.zero_apply] using hj
    simpa only [Function.comp_def, hmap, Matrix.zero_apply, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp hij
  · intro h v
    apply tendsto_pi_nhds.mpr
    intro i
    have hij (j : Fin n) : Tendsto (fun k : ℕ => (B ^ k) i j) atTop (𝓝 0) := by
      have hentry := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) j
      simpa only [Function.comp_def, hmap, Matrix.zero_apply, Complex.ofReal_re,
        Complex.zero_re] using
        (Complex.continuous_re.continuousAt (x := 0)).tendsto.comp hentry
    simpa [Matrix.mulVec, dotProduct] using
      (tendsto_finsetSum Finset.univ fun j _ => (hij j).mul_const (v j))

private theorem affine_iterate_sub {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (c x v : Fin n → ℝ) (hfix : B.mulVec x + c = x) (k : ℕ) :
    (fun y => B.mulVec y + c)^[k] v - x = (B ^ k).mulVec (v - x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    calc
      _ = (B.mulVec ((fun y => B.mulVec y + c)^[k] v) + c) - (B.mulVec x + c) := by rw [hfix]
      _ = B.mulVec ((fun y => B.mulVec y + c)^[k] v - x) := by
        rw [Matrix.mulVec_sub, add_sub_add_right_eq_sub]
      _ = _ := by rw [ih, Matrix.mulVec_mulVec, pow_succ']

/-- A stationary splitting converges to the exact solution from every starting vector precisely
when the complex spectral radius of the real iteration matrix is less than one. -/
@[book_ref "na-thm-stationary-conv"]
theorem stationary_iteration_convergence {n : ℕ} (A M N : Matrix (Fin n) (Fin n) ℝ)
    (b : Fin n → ℝ) (hA : IsUnit A) (hs : IsStationarySplitting A M N) :
    (∀ v : Fin n → ℝ, Tendsto (fun k : ℕ => (stationaryUpdate M N b)^[k] v)
      atTop (𝓝 (A⁻¹.mulVec b))) ↔
      spectralRadius ℂ ((stationaryIterationMatrix M N).map Complex.ofReal) < 1 := by
  let B := stationaryIterationMatrix M N
  let c := stationaryIterationConstant M b
  let x := A⁻¹.mulVec b
  have hx : A.mulVec x = b := by
    rw [show x = A⁻¹.mulVec b by rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA), Matrix.one_mulVec]
  have hsx : M.mulVec x = N.mulVec x + b := by
    rw [hs.2, Matrix.sub_mulVec] at hx
    exact (sub_eq_iff_eq_add.mp hx).trans (add_comm _ _)
  have hfix : B.mulVec x + c = x := by
    change (M⁻¹ * N).mulVec x + M⁻¹.mulVec b = x
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_add, ← hsx, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hs.1), Matrix.one_mulVec]
  have horbit (v : Fin n → ℝ) (k : ℕ) :
      (stationaryUpdate M N b)^[k] v - x = (B ^ k).mulVec (v - x) :=
    affine_iterate_sub B c x v hfix k
  rw [← complex_matrix_power_tendsto_zero_iff, ← real_matrix_orbits_tendsto_zero_iff]
  constructor
  · intro h e
    change ∀ v, Tendsto (fun k : ℕ => (stationaryUpdate M N b)^[k] v) atTop (𝓝 x) at h
    have hv := (h (e + x)).sub (tendsto_const_nhds (x := x))
    simpa only [horbit, add_sub_cancel_right, sub_self] using hv
  · intro h v
    change ∀ e, Tendsto (fun k : ℕ => (B ^ k).mulVec e) atTop (𝓝 0) at h
    have hfun : (fun k : ℕ => (B ^ k).mulVec (v - x) + x) =
        fun k => (stationaryUpdate M N b)^[k] v := by
      funext k
      rw [← horbit, sub_add_cancel]
    simpa only [hfun, zero_add] using (h (v - x)).add (tendsto_const_nhds (x := x))

end

/-- The exact example map `x ↦ Bx + c` for `B = diag(1/2,-2)`. -/
noncomputable def iterationExampleStep (c x : ℝ × ℝ) : ℝ × ℝ := (x.1 / 2 + c.1, -2 * x.2 + c.2)

@[book_ref "na-ex-6-2"]
noncomputable def iterationExampleFixedPoint (c : ℝ × ℝ) : ℝ × ℝ := (2 * c.1, c.2 / 3)

@[book_ref "na-ex-6-2"]
theorem iterationExample_fixedPoint (c : ℝ × ℝ) :
    iterationExampleStep c (iterationExampleFixedPoint c) = iterationExampleFixedPoint c := by
  ext <;> dsimp [iterationExampleStep, iterationExampleFixedPoint] <;> ring

noncomputable def iterationExampleOrbit (c x₀ : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => x₀
  | k + 1 => iterationExampleStep c (iterationExampleOrbit c x₀ k)

/-- Starting one unit away in the unstable coordinate leaves an error `(-2)^k`. -/
@[book_ref "na-ex-6-2"]
theorem iterationExample_unstableError (c : ℝ × ℝ) (k : ℕ) :
    (iterationExampleOrbit c (iterationExampleFixedPoint c + (0, 1)) k).2 =
      (iterationExampleFixedPoint c).2 + (-2 : ℝ) ^ k := by
  induction k with
  | zero => simp [iterationExampleOrbit, iterationExampleFixedPoint]
  | succ k ih =>
    simp only [iterationExampleOrbit, iterationExampleStep]
    rw [ih]
    simp [iterationExampleFixedPoint, pow_succ]
    ring

@[book_ref "na-ex-6-2"]
theorem iterationExample_error_never_small (c : ℝ × ℝ) (k : ℕ) :
    1 ≤ |(iterationExampleOrbit c (iterationExampleFixedPoint c + (0, 1)) k).2 -
      (iterationExampleFixedPoint c).2| := by
  rw [iterationExample_unstableError]
  have hpow : 1 ≤ |(-2 : ℝ) ^ k| := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, abs_mul]
      norm_num at *
      nlinarith
  simpa using hpow

/-- Closed form for the transient error in the Jordan-block example. -/
noncomputable def transientExampleClosedForm (k : ℕ) : ℝ × ℝ :=
  (100 * (k : ℝ) * (9 / 10 : ℝ) ^ k * (10 / 9 : ℝ), (9 / 10 : ℝ) ^ k)

noncomputable def transientExampleStep (x : ℝ × ℝ) : ℝ × ℝ :=
  ((9 / 10 : ℝ) * x.1 + 100 * x.2, (9 / 10 : ℝ) * x.2)

noncomputable def transientExampleOrbit : ℕ → ℝ × ℝ
  | 0 => (0, 1)
  | k + 1 => transientExampleStep (transientExampleOrbit k)

@[book_ref "na-ex-transient-growth"]
theorem transientExampleClosedForm_step (k : ℕ) :
    transientExampleStep (transientExampleClosedForm k) = transientExampleClosedForm (k + 1) := by
  ext <;> simp [transientExampleStep, transientExampleClosedForm, pow_succ] <;> ring

@[book_ref "na-ex-transient-growth"]
theorem transientExampleOrbit_eq (k : ℕ) : transientExampleOrbit k = transientExampleClosedForm k := by
  induction k with
  | zero => simp [transientExampleOrbit, transientExampleClosedForm]
  | succ k ih => simp [transientExampleOrbit, ih, transientExampleClosedForm_step]

@[book_ref "na-ex-transient-growth"]
theorem transientExample_grows_above_360_at_ten : |(transientExampleOrbit 10).1| > 360 := by
  rw [transientExampleOrbit_eq]
  norm_num [transientExampleClosedForm]

@[book_ref "na-ex-transient-growth"]
theorem transientExample_contraction_factor : |(9 / 10 : ℝ)| < 1 := by norm_num

/-- Exercise 6.1's normal-equation condition number is `10^10` when `κ₂(A)=10^5`. -/
@[book_ref "na-ex-6-1"]
theorem normalEquationPenalty_numbers :
    (((10 : ℝ) ^ 5) ^ 2 = 10 ^ 10) ∧ (10 ^ 10 / 10 ^ 5 = 10 ^ 5) := by
  norm_num

/-- Relative residuals for the two right-hand-side scales in Exercise 6.3. -/
@[book_ref "na-ex-6-3"]
theorem residualScale_examples :
    ((1 / (10 : ℝ) ^ 8) / (1 / (10 : ℝ) ^ 7) = 1 / 10) ∧
      ((1 / (10 : ℝ) ^ 8) / (10 : ℝ) ^ 8 = 1 / (10 : ℝ) ^ 16) := by
  norm_num

/-- Scalar estimate used to turn the finite-step perturbation bound into the textbook bound. -/
private theorem oneAddPow_le_one_sub_mul_inv (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ)
    (hn : (n : ℝ) * ε < 1) : (1 + ε) ^ n ≤ 1 / (1 - (n : ℝ) * ε) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      have hn0 : (n : ℝ) * ε < 1 := by
        have hle : (n : ℝ) * ε ≤ ((n + 1 : ℕ) : ℝ) * ε := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hε
        exact hle.trans_lt hn
      have hden : 0 < 1 - (n : ℝ) * ε := by linarith
      have hden' : 0 < 1 - ((n + 1 : ℕ) : ℝ) * ε := by linarith
      have hp := ih hn0
      rw [pow_succ]
      calc
        (1 + ε) ^ n * (1 + ε) ≤ (1 / (1 - (n : ℝ) * ε)) * (1 + ε) :=
          mul_le_mul_of_nonneg_right hp (by positivity)
        _ = (1 + ε) / (1 - (n : ℝ) * ε) := by ring
        _ ≤ 1 / (1 - ((n + 1 : ℕ) : ℝ) * ε) := by
          apply (div_le_div_iff₀ hden hden').2
          have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by norm_cast
          rw [hcast]
          nlinarith [sq_nonneg ε]

private theorem oneAddPow_sub_one_le_fraction (ε : ℝ) (hε : 0 ≤ ε) (n : ℕ)
    (hn : (n : ℝ) * ε < 1) :
    (1 + ε) ^ n - 1 ≤ (n : ℝ) * ε / (1 - (n : ℝ) * ε) := by
  have hden : 1 - (n : ℝ) * ε ≠ 0 := ne_of_gt (by linarith)
  calc
    (1 + ε) ^ n - 1 ≤ 1 / (1 - (n : ℝ) * ε) - 1 :=
      sub_le_sub_right (oneAddPow_le_one_sub_mul_inv ε hε n hn) 1
    _ = (n : ℝ) * ε / (1 - (n : ℝ) * ε) := by field_simp; ring

/-- The inverse product of a sequence of exact orthogonal steps, applied in reverse order. -/
def orthogonalInverseProduct {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P : ℕ → V ≃ₗᵢ[ℝ] V) : ℕ → V ≃ₗᵢ[ℝ] V
  | 0 => LinearIsometryEquiv.refl ℝ V
  | k + 1 => (P k).symm.trans (orthogonalInverseProduct P k)

/-- Exact orthogonal steps amplify local relative perturbations by at most the stated factor.
The natural-indexed sequences encode the finite lists of steps through index `n`; later entries
are unused. The inverse-product recursion is the linear-isometry form of `P₁ᵀ ⋯ Pₙᵀ`. -/
@[book_ref "na-lem-ortho-accum"]
theorem orthogonalStepPerturbationAccumulation {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (P : ℕ → V ≃ₗᵢ[ℝ] V) (yhat f : ℕ → V) (y0 : V)
    (n : ℕ) (ε : ℝ) (hy0 : yhat 0 = y0)
    (hstep : ∀ k < n, yhat (k + 1) = P k (yhat k) + f k)
    (hf : ∀ k < n, ‖f k‖ ≤ ε * ‖yhat k‖)
    (hn : (n : ℝ) * ε < 1) :
    ∃ δ : V, orthogonalInverseProduct P n (yhat n) = y0 + δ ∧
      ‖δ‖ ≤ ((1 + ε) ^ n - 1) * ‖y0‖ ∧
      ‖δ‖ ≤ ((n : ℝ) * ε / (1 - (n : ℝ) * ε)) * ‖y0‖ := by
  by_cases hε : 0 ≤ ε
  ·
    have hgrowth : ∀ k ≤ n, ‖yhat k‖ ≤ (1 + ε) ^ k * ‖y0‖ := by
      intro k hk
      induction k with
      | zero => simp [hy0]
      | succ k ih =>
          have hk' : k ≤ n := Nat.le_trans (Nat.le_succ k) hk
          have hkn : k < n := Nat.lt_of_succ_le hk
          rw [hstep k hkn]
          calc
            ‖P k (yhat k) + f k‖ ≤ ‖P k (yhat k)‖ + ‖f k‖ := norm_add_le _ _
            _ = ‖yhat k‖ + ‖f k‖ := by rw [(P k).norm_map]
            _ ≤ ‖yhat k‖ + ε * ‖yhat k‖ := add_le_add_right (hf k hkn) _
            _ = (1 + ε) * ‖yhat k‖ := by ring
            _ ≤ (1 + ε) * ((1 + ε) ^ k * ‖y0‖) :=
              mul_le_mul_of_nonneg_left (ih hk') (by positivity)
            _ = (1 + ε) ^ (k + 1) * ‖y0‖ := by rw [pow_succ]; ring
    have hacc : ∀ k ≤ n,
        ‖orthogonalInverseProduct P k (yhat k) - y0‖ ≤ ((1 + ε) ^ k - 1) * ‖y0‖ := by
      intro k hk
      induction k with
      | zero => simp [hy0, orthogonalInverseProduct]
      | succ k ih =>
          have hk' : k ≤ n := Nat.le_trans (Nat.le_succ k) hk
          have hkn : k < n := Nat.lt_of_succ_le hk
          have hqstep : orthogonalInverseProduct P (k + 1) (yhat (k + 1)) =
              orthogonalInverseProduct P k (yhat k) +
                orthogonalInverseProduct P k ((P k).symm (f k)) := by
            change (P k).symm.trans (orthogonalInverseProduct P k) (yhat (k + 1)) = _
            rw [hstep k hkn]
            simp only [LinearIsometryEquiv.trans_apply, map_add,
              LinearIsometryEquiv.symm_apply_apply]
          have hpert : ‖orthogonalInverseProduct P k ((P k).symm (f k))‖ = ‖f k‖ := by
            rw [(orthogonalInverseProduct P k).norm_map, (P k).symm.norm_map]
          rw [hqstep]
          calc
            ‖orthogonalInverseProduct P k (yhat k) +
                orthogonalInverseProduct P k ((P k).symm (f k)) - y0‖ =
                ‖(orthogonalInverseProduct P k (yhat k) - y0) +
                  orthogonalInverseProduct P k ((P k).symm (f k))‖ := by congr 1; abel
            _ ≤ ‖orthogonalInverseProduct P k (yhat k) - y0‖ +
                  ‖orthogonalInverseProduct P k ((P k).symm (f k))‖ := norm_add_le _ _
            _ ≤ ((1 + ε) ^ k - 1) * ‖y0‖ + ε * ‖yhat k‖ := by
              exact add_le_add (ih hk') (by rw [hpert]; exact hf k hkn)
            _ ≤ ((1 + ε) ^ k - 1) * ‖y0‖ + ε * ((1 + ε) ^ k * ‖y0‖) := by
              exact add_le_add_right (mul_le_mul_of_nonneg_left (hgrowth k hk') hε) _
            _ = ((1 + ε) ^ (k + 1) - 1) * ‖y0‖ := by rw [pow_succ]; ring
    refine ⟨orthogonalInverseProduct P n (yhat n) - y0, ?_, ?_, ?_⟩
    · abel
    · simpa using hacc n (le_refl n)
    · calc
        ‖orthogonalInverseProduct P n (yhat n) - y0‖ ≤ ((1 + ε) ^ n - 1) * ‖y0‖ := hacc n (le_refl n)
        _ ≤ ((n : ℝ) * ε / (1 - (n : ℝ) * ε)) * ‖y0‖ :=
          mul_le_mul_of_nonneg_right (oneAddPow_sub_one_le_fraction ε hε n hn) (norm_nonneg y0)
  · by_cases hn0 : n = 0
    · subst n
      refine ⟨0, ?_, ?_, ?_⟩
      · simp [orthogonalInverseProduct, hy0]
      · simp
      · simp
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hεneg : ε < 0 := lt_of_not_ge hε
      have hy00 : yhat 0 = 0 := by
        by_contra hy00
        have hnorm : 0 < ‖yhat 0‖ := norm_pos_iff.mpr hy00
        have hnonneg : 0 ≤ ε * ‖yhat 0‖ :=
          le_trans (norm_nonneg (f 0)) (hf 0 hnpos)
        exact (not_le_of_gt (mul_neg_of_neg_of_pos hεneg hnorm)) hnonneg
      have hyzero : ∀ k ≤ n, yhat k = 0 := by
        intro k hk
        induction k with
        | zero => exact hy00
        | succ k ih =>
            have hk' : k ≤ n := Nat.le_trans (Nat.le_succ k) hk
            have hkn : k < n := Nat.lt_of_succ_le hk
            have hyk : yhat k = 0 := ih hk'
            have hf0 : f k = 0 := by
              have hnorm : ‖f k‖ = 0 := by
                apply le_antisymm
                · simpa [hyk] using hf k hkn
                · exact norm_nonneg _
              exact norm_eq_zero.mp hnorm
            rw [hstep k hkn, hyk, hf0]
            simp
      have hyn : yhat n = 0 := hyzero n (le_refl n)
      have hy0zero : y0 = 0 := by rw [← hy0]; exact hy00
      refine ⟨0, ?_, ?_, ?_⟩
      · rw [hyn, hy0zero]
        simp
      · simp [hy0zero]
      · simp [hy0zero]

/-- Bernoulli's lower bound in the range where the denominator of `gamma` is positive. -/
private theorem oneSubMulPowLower {k : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hku : (k : ℝ) * u < 1) : 1 - (k : ℝ) * u ≤ (1 - u) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hkcast : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hku0 : (k : ℝ) * u < 1 :=
        (mul_le_mul_of_nonneg_right hkcast hu).trans_lt hku
      have hscale : 1 ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      have hu_le : u ≤ ((k + 1 : ℕ) : ℝ) * u := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hscale) hu]
      have hu1 : u < 1 := lt_of_le_of_lt hu_le hku
      have hfac : 0 ≤ 1 - u := by linarith
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by norm_cast
      have hprev := ih hku0
      rw [pow_succ, hcast]
      calc
        1 - ((k : ℝ) + 1) * u ≤ (1 - (k : ℝ) * u) * (1 - u) := by
          have hk0 : 0 ≤ (k : ℝ) := by positivity
          nlinarith [mul_nonneg hk0 (sq_nonneg u)]
        _ ≤ (1 - u) ^ k * (1 - u) :=
          mul_le_mul_of_nonneg_right hprev hfac

/-- One standard-model rounding factor, where `inverse = true` denotes exponent `-1`. -/
noncomputable def signedRoundoffFactor (δ : ℝ) (inverse : Bool) : ℝ :=
  if inverse then (1 + δ)⁻¹ else 1 + δ

private theorem signedRoundoffFactor_bounds {u δ : ℝ} (hu1 : u < 1)
    (hδ : |δ| ≤ u) (inverse : Bool) :
    0 < signedRoundoffFactor δ inverse ∧ 1 - u ≤ signedRoundoffFactor δ inverse ∧
      signedRoundoffFactor δ inverse ≤ 1 / (1 - u) := by
  have hlow : -u ≤ δ := (abs_le.mp hδ).1
  have hhigh : δ ≤ u := (abs_le.mp hδ).2
  have hden : 0 < 1 + δ := by linarith
  have hunit : 0 < 1 - u := by linarith
  have hcross : (1 - u) * (1 + δ) ≤ 1 := by
    have hmul : (1 - u) * δ ≤ (1 - u) * u :=
      mul_le_mul_of_nonneg_left hhigh (by linarith)
    nlinarith [sq_nonneg u]
  cases inverse with
  | false =>
      dsimp [signedRoundoffFactor]
      refine ⟨by linarith, ?_, ?_⟩
      · linarith
      · rw [le_div_iff₀ hunit]
        simpa [mul_comm] using hcross
  | true =>
      dsimp [signedRoundoffFactor]
      have hlowInv : 1 - u ≤ 1 / (1 + δ) := by
        rw [le_div_iff₀ hden]
        exact hcross
      have hhighInv : 1 / (1 + δ) ≤ 1 / (1 - u) := by
        rw [div_le_div_iff₀ hden hunit]
        linarith
      have hlowInv' : 1 - u ≤ (1 + δ)⁻¹ := by simpa [one_div] using hlowInv
      have hhighInv' : (1 + δ)⁻¹ ≤ 1 / (1 - u) := by simpa [one_div] using hhighInv
      exact ⟨by positivity, hlowInv', hhighInv'⟩

/-- Product of at most `k` standard-model factors `(1 + δ)^(±1)` is within `gamma_k`. -/
private theorem signedRoundoffProductBound {k : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hku : (k : ℝ) * u < 1) (δ : Fin k → ℝ) (inverse : Fin k → Bool)
    (hδ : ∀ i, |δ i| ≤ u) :
    |(∏ i : Fin k, signedRoundoffFactor (δ i) (inverse i)) - 1| ≤
      ((k : ℝ) * u) / (1 - (k : ℝ) * u) := by
  by_cases hk0 : k = 0
  · subst k
    simp [signedRoundoffFactor]
  · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
    have hkcast : 1 ≤ (k : ℝ) := by exact_mod_cast hkpos
    have hu_le : u ≤ (k : ℝ) * u := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hkcast) hu]
    have hu1 : u < 1 := lt_of_le_of_lt hu_le hku
    have hden : 0 < 1 - (k : ℝ) * u := by linarith
    have hdenle : 1 - (k : ℝ) * u ≤ 1 := by
      linarith [mul_nonneg (by positivity : 0 ≤ (k : ℝ)) hu]
    have hnum : 0 ≤ (k : ℝ) * u := mul_nonneg (by positivity) hu
    have hbern := oneSubMulPowLower hu hku
    have hfactor (i : Fin k) :
        0 < signedRoundoffFactor (δ i) (inverse i) ∧
          1 - u ≤ signedRoundoffFactor (δ i) (inverse i) ∧
          signedRoundoffFactor (δ i) (inverse i) ≤ 1 / (1 - u) :=
      signedRoundoffFactor_bounds hu1 (hδ i) (inverse i)
    have hprodLower : (1 - u) ^ k ≤ ∏ i : Fin k, signedRoundoffFactor (δ i) (inverse i) := by
      calc
        (1 - u) ^ k = ∏ i : Fin k, (1 - u) := by simp
        _ ≤ ∏ i : Fin k, signedRoundoffFactor (δ i) (inverse i) := by
          apply Finset.prod_le_prod₀
          · intro i hi
            linarith
          · intro i hi
            exact (hfactor i).2.1
    have hprodUpper : ∏ i : Fin k, signedRoundoffFactor (δ i) (inverse i) ≤
        1 / ((1 - u) ^ k) := by
      calc
        ∏ i : Fin k, signedRoundoffFactor (δ i) (inverse i) ≤ ∏ i : Fin k, (1 - u)⁻¹ := by
          apply Finset.prod_le_prod₀
          · intro i hi
            exact (hfactor i).1.le
          · intro i hi
            simpa [one_div] using (hfactor i).2.2
        _ = 1 / ((1 - u) ^ k) := by simp
    have hp : 0 < (1 - u) ^ k := pow_pos (by linarith) _
    have hprodUpper' : ∏ i : Fin k, signedRoundoffFactor (δ i) (inverse i) ≤
        1 / (1 - (k : ℝ) * u) := by
      calc
        ∏ i : Fin k, signedRoundoffFactor (δ i) (inverse i) ≤ 1 / ((1 - u) ^ k) := hprodUpper
        _ ≤ 1 / (1 - (k : ℝ) * u) := by
          rw [div_le_div_iff₀ hp hden]
          simpa using hbern
    have hprodLower' : 1 - (k : ℝ) * u ≤
        ∏ i : Fin k, signedRoundoffFactor (δ i) (inverse i) := hbern.trans hprodLower
    have hgammaLower : (k : ℝ) * u ≤ ((k : ℝ) * u) / (1 - (k : ℝ) * u) := by
      rw [le_div_iff₀ hden]
      simpa using mul_le_mul_of_nonneg_left hdenle hnum
    have hleft : -(((k : ℝ) * u) / (1 - (k : ℝ) * u)) ≤
        (∏ i : Fin k, signedRoundoffFactor (δ i) (inverse i)) - 1 := by
      linarith
    have hright : (∏ i : Fin k, signedRoundoffFactor (δ i) (inverse i)) - 1 ≤
        ((k : ℝ) * u) / (1 - (k : ℝ) * u) := by
      calc
        (∏ i : Fin k, signedRoundoffFactor (δ i) (inverse i)) - 1 ≤
            1 / (1 - (k : ℝ) * u) - 1 := sub_le_sub_right hprodUpper' 1
        _ = ((k : ℝ) * u) / (1 - (k : ℝ) * u) := by field_simp [ne_of_gt hden]; ring
    exact abs_le.mpr ⟨hleft, hright⟩

/-- The finite-normal-range precondition in the chapter's floating-point model. -/
def inNormalRange (Nmin Nmax x : ℝ) : Prop :=
  x = 0 ∨ Nmin ≤ |x| ∧ |x| ≤ Nmax

/-- Operation-level form of the chapter's standard rounding model. Outputs are representable;
each primitive is rounded relative to its exact real result only when that result is zero or normal. -/
structure OperationRoundingModel (F : Set ℝ) (Nmin Nmax u : ℝ) (fl : ℝ → ℝ) : Prop where
  rounded_mem : ∀ x, fl x ∈ F
  round_add : ∀ {x y : ℝ}, x ∈ F → y ∈ F → inNormalRange Nmin Nmax (x + y) →
    ∃ δ, |δ| ≤ u ∧ fl (x + y) = (x + y) * (1 + δ)
  round_sub : ∀ {x y : ℝ}, x ∈ F → y ∈ F → inNormalRange Nmin Nmax (x - y) →
    ∃ δ, |δ| ≤ u ∧ fl (x - y) = (x - y) * (1 + δ)
  round_mul : ∀ {x y : ℝ}, x ∈ F → y ∈ F → inNormalRange Nmin Nmax (x * y) →
    ∃ δ, |δ| ≤ u ∧ fl (x * y) = (x * y) * (1 + δ)
  round_div : ∀ {x y : ℝ}, x ∈ F → y ∈ F → y ≠ 0 → inNormalRange Nmin Nmax (x / y) →
    ∃ δ, |δ| ≤ u ∧ fl (x / y) = (x / y) * (1 + δ)
  round_sqrt : ∀ {x : ℝ}, x ∈ F → 0 ≤ x → (x = 0 ∨ Nmin ≤ x ∧ x ≤ Nmax) →
    ∃ δ, |δ| ≤ u ∧ fl (Real.sqrt x) = Real.sqrt x * (1 + δ)

/-- Left-to-right rounded inner product. `accum i.castSucc` is the accumulated sum before
coordinate `i`, each product and addition is one primitive operation, and the two range fields
are precisely the finite-normal guards for those operations. -/
structure RoundedDotTrace {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    (model : OperationRoundingModel F Nmin Nmax u fl) (x y : Fin n → ℝ) where
  accum : Fin (n + 1) → ℝ
  initial : accum 0 = 0
  accum_mem : ∀ k, accum k ∈ F
  x_mem : ∀ i, x i ∈ F
  y_mem : ∀ i, y i ∈ F
  multiplication_range : ∀ i, inNormalRange Nmin Nmax (x i * y i)
  addition_range : ∀ i,
    inNormalRange Nmin Nmax (accum i.castSucc + fl (x i * y i))
  step : ∀ i, accum i.succ = fl (accum i.castSucc + fl (x i * y i))

/-- Primitive operation errors for the explicit left-to-right inner-product schedule. -/
theorem roundedDotTrace_stepErrors {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl} {x y : Fin n → ℝ}
    (D : RoundedDotTrace model x y) (i : Fin n) :
    ∃ μ α, |μ| ≤ u ∧ |α| ≤ u ∧
      D.accum i.succ = (D.accum i.castSucc + x i * y i * (1 + μ)) * (1 + α) := by
  obtain ⟨μ, hμ, hmul⟩ := model.round_mul (D.x_mem i) (D.y_mem i) (D.multiplication_range i)
  obtain ⟨α, hα, hadd⟩ := model.round_add (D.accum_mem i.castSucc)
    (model.rounded_mem _) (D.addition_range i)
  refine ⟨μ, α, hμ, hα, ?_⟩
  rw [D.step i, hadd, hmul]

/-- The Householder sign convention uses `+1` at a zero leading coordinate, avoiding `sign 0 = 0`. -/
noncomputable def stableHouseholderSign {n : ℕ} (x : Fin n → ℝ) (hn : 0 < n) : ℝ :=
  if 0 ≤ x ⟨0, hn⟩ then 1 else -1

/-- Rounded construction of the Householder vector from a nonempty column segment. The norm is
computed by the same left-to-right rounded dot schedule; the sign-norm multiplication and leading
addition are explicit primitive operations with their own finite-normal guards. -/
structure RoundedHouseholderVectorTrace {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ}
    {fl : ℝ → ℝ} (model : OperationRoundingModel F Nmin Nmax u fl)
    (x : Fin n → ℝ) (hn : 0 < n) where
  normSquared : RoundedDotTrace model x x
  sqrt_input_nonneg : 0 ≤ normSquared.accum (Fin.last n)
  sqrt_input_range : normSquared.accum (Fin.last n) = 0 ∨
    Nmin ≤ normSquared.accum (Fin.last n) ∧ normSquared.accum (Fin.last n) ≤ Nmax
  normHat : ℝ
  normHat_eq : normHat = fl (Real.sqrt (normSquared.accum (Fin.last n)))
  one_mem : (1 : ℝ) ∈ F
  neg_one_mem : (-1 : ℝ) ∈ F
  signedNorm_range : inNormalRange Nmin Nmax
    (stableHouseholderSign x hn * normHat)
  signedNorm : ℝ
  signedNorm_eq : signedNorm = fl (stableHouseholderSign x hn * normHat)
  first_addition_range : inNormalRange Nmin Nmax (x ⟨0, hn⟩ + signedNorm)
  v : Fin n → ℝ
  v_eq : ∀ i, v i = if i = ⟨0, hn⟩ then fl (x i + signedNorm) else x i

/-- The leading component of a constructed Householder vector is obtained from three primitive
roundings; each error witness is derived from the corresponding operation contract and guard. -/
theorem roundedHouseholderVectorTrace_stepErrors {n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl} {x : Fin n → ℝ} {hn : 0 < n}
    (D : RoundedHouseholderVectorTrace model x hn) :
    ∃ δsqrt δsign δadd, |δsqrt| ≤ u ∧ |δsign| ≤ u ∧ |δadd| ≤ u ∧
      D.normHat = Real.sqrt (D.normSquared.accum (Fin.last n)) * (1 + δsqrt) ∧
      D.signedNorm = (stableHouseholderSign x hn * D.normHat) * (1 + δsign) ∧
      D.v ⟨0, hn⟩ = (x ⟨0, hn⟩ + D.signedNorm) * (1 + δadd) := by
  have hsign : stableHouseholderSign x hn ∈ F := by
    by_cases h : 0 ≤ x ⟨0, hn⟩
    · simpa [stableHouseholderSign, h] using D.one_mem
    · simpa [stableHouseholderSign, h] using D.neg_one_mem
  obtain ⟨δsqrt, hδsqrt, hsqrt⟩ := model.round_sqrt
    (D.normSquared.accum_mem (Fin.last n)) D.sqrt_input_nonneg D.sqrt_input_range
  have hnormHat_mem : D.normHat ∈ F := by
    rw [D.normHat_eq]
    exact model.rounded_mem _
  obtain ⟨δsign, hδsign, hsigned⟩ := model.round_mul hsign
    hnormHat_mem D.signedNorm_range
  have hsignedNorm_mem : D.signedNorm ∈ F := by
    rw [D.signedNorm_eq]
    exact model.rounded_mem _
  obtain ⟨δadd, hδadd, hadd⟩ := model.round_add
    (D.normSquared.x_mem ⟨0, hn⟩) hsignedNorm_mem D.first_addition_range
  refine ⟨δsqrt, δsign, δadd, hδsqrt, hδsign, hδadd, ?_, ?_, ?_⟩
  · rw [D.normHat_eq, hsqrt]
  · rw [D.signedNorm_eq, hsigned]
  · simpa [D.v_eq] using hadd

/-- Multiplication followed by subtraction yields two independently bounded local errors. -/
private theorem roundedMulSubOperation {F : Set ℝ} {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    (model : OperationRoundingModel F Nmin Nmax u fl) {x y z : ℝ}
    (hx : x ∈ F) (hy : y ∈ F) (hz : z ∈ F)
    (hMulRange : inNormalRange Nmin Nmax (y * z))
    (hSubRange : inNormalRange Nmin Nmax (x - fl (y * z))) :
    ∃ μ α, |μ| ≤ u ∧ |α| ≤ u ∧
      fl (x - fl (y * z)) = (x - y * z * (1 + μ)) * (1 + α) := by
  obtain ⟨μ, hμ, hmul⟩ := model.round_mul hy hz hMulRange
  obtain ⟨α, hα, hsub⟩ := model.round_sub hx (model.rounded_mem _) hSubRange
  refine ⟨μ, α, hμ, hα, ?_⟩
  rw [hsub, hmul]

/-- A standard-model division has its forward relative-error form, used with an inverse
factor during back-substitution of the elimination recurrence. -/
private theorem roundedDivisionOperation {F : Set ℝ} {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    (model : OperationRoundingModel F Nmin Nmax u fl) {x y : ℝ}
    (hx : x ∈ F) (hy : y ∈ F) (hy0 : y ≠ 0)
    (hRange : inNormalRange Nmin Nmax (x / y)) :
    ∃ δ, |δ| ≤ u ∧ fl (x / y) = (x / y) * (1 + δ) :=
  model.round_div hx hy hy0 hRange

/-- One computed Householder application, with every rounded primitive and its finite-normal
guard explicit. The two dot traces use ordered multiply-then-add accumulation; `scale` is the
rounded `tau * (vᵀy)`, and `output` rounds the final multiply and subtraction coordinatewise. -/
structure RoundedHouseholderApplyTrace {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ}
    {fl : ℝ → ℝ} (model : OperationRoundingModel F Nmin Nmax u fl)
    (v y : Fin n → ℝ) where
  dotVV : RoundedDotTrace model v v
  dotVY : RoundedDotTrace model v y
  dotVV_nonzero : dotVV.accum (Fin.last n) ≠ 0
  two_mem : (2 : ℝ) ∈ F
  division_range : inNormalRange Nmin Nmax (2 / dotVV.accum (Fin.last n))
  tau : ℝ
  tau_eq : tau = fl (2 / dotVV.accum (Fin.last n))
  scale_range : inNormalRange Nmin Nmax (tau * dotVY.accum (Fin.last n))
  scale : ℝ
  scale_eq : scale = fl (tau * dotVY.accum (Fin.last n))
  component_multiplication_range : ∀ i, inNormalRange Nmin Nmax (scale * v i)
  component_subtraction_range : ∀ i,
    inNormalRange Nmin Nmax (y i - fl (scale * v i))
  output : Fin n → ℝ
  output_eq : ∀ i, output i = fl (y i - fl (scale * v i))

/-- A successful computed pivot step composes the rounded normal construction and application,
then performs the textbook's exact overwrite of every coordinate below the pivot. The overwrite
is not a floating-point arithmetic operation. -/
structure RoundedHouseholderPivotZeroingTrace {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ}
    {fl : ℝ → ℝ} (model : OperationRoundingModel F Nmin Nmax u fl)
    (x : Fin n → ℝ) (hn : 0 < n) where
  vector : RoundedHouseholderVectorTrace model x hn
  application : RoundedHouseholderApplyTrace model vector.v x
  output : Fin n → ℝ
  output_eq : ∀ i, output i = if i = ⟨0, hn⟩ then application.output i else 0

/-- A computed Householder application obtains, rather than assumes, separate standard-model
errors for normalization, dot scaling, and every coordinate update. -/
theorem roundedHouseholderApplyTrace_stepErrors {n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl} {v y : Fin n → ℝ}
    (D : RoundedHouseholderApplyTrace model v y) :
    ∃ δdiv δscale, |δdiv| ≤ u ∧ |δscale| ≤ u ∧
      D.tau = (2 / D.dotVV.accum (Fin.last n)) * (1 + δdiv) ∧
      D.scale = (D.tau * D.dotVY.accum (Fin.last n)) * (1 + δscale) ∧
      ∀ i, ∃ μ α, |μ| ≤ u ∧ |α| ≤ u ∧
        D.output i = (y i - D.scale * v i * (1 + μ)) * (1 + α) := by
  obtain ⟨δdiv, hδdiv, hdiv⟩ := model.round_div D.two_mem
    (D.dotVV.accum_mem (Fin.last n)) D.dotVV_nonzero D.division_range
  obtain ⟨δscale, hδscale, hscale⟩ := model.round_mul
    (show D.tau ∈ F by rw [D.tau_eq]; exact model.rounded_mem _)
    (D.dotVY.accum_mem (Fin.last n)) D.scale_range
  refine ⟨δdiv, δscale, hδdiv, hδscale, ?_, ?_, ?_⟩
  · rw [D.tau_eq, hdiv]
  · rw [D.scale_eq, hscale]
  · intro i
    obtain ⟨μ, α, hμ, hα, hlocal⟩ := roundedMulSubOperation model
      (D.dotVY.y_mem i)
      (show D.scale ∈ F by rw [D.scale_eq]; exact model.rounded_mem _)
      (D.dotVV.x_mem i) (D.component_multiplication_range i)
      (D.component_subtraction_range i)
    refine ⟨μ, α, hμ, hα, ?_⟩
    rw [D.output_eq i]
    exact hlocal

/-- A relational sequence of Householder applications in one fixed Euclidean dimension. Each step
either skips an exactly zero normal (the identity branch) or stores the rounded normal and a
fully guarded application trace; the state recurrence records the computed output. -/
structure RoundedHouseholderApplySequenceTrace {steps dim : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    (model : OperationRoundingModel F Nmin Nmax u fl)
    (initial : Fin dim → ℝ) (hdim : 0 < dim) where
  normalInput : Fin steps → Fin dim → ℝ
  normal : ∀ k, Option (RoundedHouseholderVectorTrace model (normalInput k) hdim)
  normalNone_iff : ∀ k, normal k = none ↔ normalInput k = 0
  state : Fin (steps + 1) → Fin dim → ℝ
  initial_eq : state ⟨0, Nat.succ_pos steps⟩ = initial
  step : ∀ k : Fin steps,
    match normal k with
    | none => state k.succ = state k.castSucc
    | some V => ∃ App : RoundedHouseholderApplyTrace model V.v (state k.castSucc),
        state k.succ = App.output

/-- The part of row `i` used by back-substitution; the diagonal and lower triangle are absent. -/
def backSubstitutionUpperRow {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Fin n → ℝ := fun j => if i < j then R i j else 0

/-- A guarded successful back-substitution run. Each row computes a rounded dot product over the
strict upper triangle, then rounds the subtraction and division. The strict ordering means every
solution entry used by row `i` is already available in descending-index back-substitution. -/
structure GuardedBackSubstitutionTrace {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ}
    {fl : ℝ → ℝ} (model : OperationRoundingModel F Nmin Nmax u fl)
    (R : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → ℝ) where
  zero_mem : (0 : ℝ) ∈ F
  lower_zero : ∀ i j, j < i → R i j = 0
  rhs_mem : ∀ i, c i ∈ F
  diagonal_mem : ∀ i, R i i ∈ F
  pivot_nonzero : ∀ i, R i i ≠ 0
  solution : Fin n → ℝ
  products : ∀ i, RoundedDotTrace model (backSubstitutionUpperRow R i) solution
  subtraction_range : ∀ i, inNormalRange Nmin Nmax
    (c i - (products i).accum (Fin.last n))
  subtraction : Fin n → ℝ
  subtraction_eq : ∀ i, subtraction i = fl (c i - (products i).accum (Fin.last n))
  division_range : ∀ i, inNormalRange Nmin Nmax (subtraction i / R i i)
  solution_eq : ∀ i, solution i = fl (subtraction i / R i i)

/-- Operation guards derive the separate dot-independent subtraction and division rounding
factors for each completed back-substitution row. -/
theorem guardedBackSubstitutionTrace_stepErrors {n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {R : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℝ}
    (T : GuardedBackSubstitutionTrace model R c) (i : Fin n) :
    ∃ δsub δdiv, |δsub| ≤ u ∧ |δdiv| ≤ u ∧
      T.solution i =
        ((c i - (T.products i).accum (Fin.last n)) * (1 + δsub) / R i i) * (1 + δdiv) := by
  obtain ⟨δsub, hδsub, hsub⟩ := model.round_sub (T.rhs_mem i)
    ((T.products i).accum_mem (Fin.last n)) (T.subtraction_range i)
  have hsubMem : T.subtraction i ∈ F := by
    rw [T.subtraction_eq i]
    exact model.rounded_mem _
  obtain ⟨δdiv, hδdiv, hdiv⟩ := model.round_div hsubMem (T.diagonal_mem i)
    (T.pivot_nonzero i) (T.division_range i)
  refine ⟨δsub, δdiv, hδsub, hδdiv, ?_⟩
  rw [T.solution_eq i, hdiv, T.subtraction_eq i, hsub]



/-- An orthogonal residual characterizes an exact least-squares minimizer. This isolates the
Pythagorean argument used after a perturbed QR factorization and a successful triangular solve. -/
theorem leastSquares_minimizer_of_orthogonal_residual
    {V W : Type*} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (T : W →ₗ[ℝ] V) (b : V) (xhat : W)
    (horth : ∀ z, inner ℝ (T xhat - b) (T z) = 0) :
    ∀ x, ‖T xhat - b‖ ≤ ‖T x - b‖ := by
  intro x
  have hdecomp : T x - b = T (x - xhat) + (T xhat - b) := by
    rw [map_sub]
    abel
  have horth' : inner ℝ (T (x - xhat)) (T xhat - b) = 0 := by
    rw [← inner_conj_symm, map_sub]
    simpa using horth (x - xhat)
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (T (x - xhat)) (T xhat - b) horth'
  rw [← hdecomp] at hpyth
  apply (sq_le_sq₀ (norm_nonneg (T xhat - b)) (norm_nonneg (T x - b))).1
  nlinarith [hpyth, sq_nonneg (‖T (x - xhat)‖)]

/-- Lower factor extracted from the pivot-ordered elimination stages and rounded divisions. -/
noncomputable def geppTraceLower {n : ℕ} (stage : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ)
    (fl : ℝ → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if j < i then fl (stage j.castSucc i j / stage j.castSucc j j) else if i = j then 1 else 0

/-- Upper factor extracted from the pivot row at each elimination stage. -/
def geppTraceUpper {n : ℕ} (stage : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fun i j => if i ≤ j then stage i.castSucc i j else 0

/-- Relational model of a successful GEPP run. `rowOrder` records the final pivot-selection order;
rows are stored in that order from stage zero, and `pivot_max` permits any maximal remaining row
(so ties are unconstrained). Each active row is updated independently by the explicitly rounded
division, multiplication, and subtraction operations; this final-order representation retains the
same row identities as swapping the selected row into place at each step. `division_range`,
`multiplication_range`, and `subtraction_range` are the finite-normal guards for every operation
used by the run. A pivot is required nonzero only when a lower multiplier is actually computed. -/
structure GEPPTrace {n : ℕ} (F : Set ℝ) (Nmin Nmax u : ℝ) (fl : ℝ → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) where
  model : OperationRoundingModel F Nmin Nmax u fl
  zero_mem : (0 : ℝ) ∈ F
  one_mem : (1 : ℝ) ∈ F
  rowOrder : Equiv.Perm (Fin n)
  stage : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ
  stage_mem : ∀ k i j, stage k i j ∈ F
  initial : ∀ i j, stage 0 i j = A (rowOrder i) j
  pivot_max : ∀ (k i : Fin n), k ≤ i →
    |stage k.castSucc i k| ≤ |stage k.castSucc k k|
  pivot_nonzero : ∀ k : Fin n, (∃ i : Fin n, k < i) → stage k.castSucc k k ≠ 0
  division_range : ∀ (i j : Fin n), j < i →
    inNormalRange Nmin Nmax (stage j.castSucc i j / stage j.castSucc j j)
  multiplication_range : ∀ (k i j : Fin n), k < i → k < j →
    inNormalRange Nmin Nmax
      (geppTraceLower stage fl i k * geppTraceUpper stage k j)
  subtraction_range : ∀ (k i j : Fin n), k < i → k < j →
    inNormalRange Nmin Nmax
      (stage k.castSucc i j - fl (geppTraceLower stage fl i k * geppTraceUpper stage k j))
  step : ∀ (k i j : Fin n), k < i → k < j →
    stage k.succ i j =
      fl (stage k.castSucc i j - fl (geppTraceLower stage fl i k * geppTraceUpper stage k j))

private theorem geppTraceLower_mem {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (E : GEPPTrace F Nmin Nmax u fl A) :
    ∀ i j, geppTraceLower E.stage fl i j ∈ F := by
  intro i j
  by_cases hji : j < i
  · simp [geppTraceLower, hji]
    exact E.model.rounded_mem _
  · by_cases hij : i = j
    · subst j
      simpa [geppTraceLower] using E.one_mem
    · simpa [geppTraceLower, hji, hij] using E.zero_mem

private theorem geppTraceUpper_mem {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (E : GEPPTrace F Nmin Nmax u fl A) :
    ∀ i j, geppTraceUpper E.stage i j ∈ F := by
  intro i j
  by_cases hij : i ≤ j
  · simpa [geppTraceUpper, hij] using E.stage_mem i.castSucc i j
  · have hji : j < i := lt_of_not_ge hij
    simp [geppTraceUpper, hij]
    exact E.zero_mem

/-- The lower-factor division inherits a forward standard-model error witness. -/
private theorem geppTrace_lowerDivisionError {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ}
    {fl : ℝ → ℝ} {A : Matrix (Fin n) (Fin n) ℝ} (E : GEPPTrace F Nmin Nmax u fl A)
    (i j : Fin n) (hji : j < i) :
    ∃ δ, |δ| ≤ u ∧ geppTraceLower E.stage fl i j =
      (E.stage j.castSucc i j / E.stage j.castSucc j j) * (1 + δ) := by
  obtain ⟨δ, hδ, hround⟩ := E.model.round_div
    (E.stage_mem j.castSucc i j) (E.stage_mem j.castSucc j j)
    (E.pivot_nonzero j ⟨i, hji⟩) (E.division_range i j hji)
  refine ⟨δ, hδ, ?_⟩
  simpa [geppTraceLower, hji] using hround

/-- A GEPP update obtains distinct multiplication and subtraction errors from the primitive
standard model; the μ and α witnesses are not assumed in the execution record. -/
private theorem geppTrace_stepErrors {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ}
    {fl : ℝ → ℝ} {A : Matrix (Fin n) (Fin n) ℝ} (E : GEPPTrace F Nmin Nmax u fl A)
    (k i j : Fin n) (hki : k < i) (hkj : k < j) :
    ∃ μ α, |μ| ≤ u ∧ |α| ≤ u ∧
      E.stage k.succ i j =
        (E.stage k.castSucc i j -
          geppTraceLower E.stage fl i k * geppTraceUpper E.stage k j * (1 + μ)) * (1 + α) := by
  obtain ⟨μ, α, hμ, hα, hround⟩ := roundedMulSubOperation E.model
    (E.stage_mem k.castSucc i j) (geppTraceLower_mem E i k) (geppTraceUpper_mem E k j)
    (E.multiplication_range k i j hki hkj) (E.subtraction_range k i j hki hkj)
  refine ⟨μ, α, hμ, hα, ?_⟩
  rw [E.step k i j hki hkj]
  exact hround

/-- A scalar sequence with rounded multiply-subtract updates telescopes after removing each
subtraction-rounding factor. -/
private theorem scalarRoundedUpdateTelescope {m : ℕ} {x p μ α : ℕ → ℝ} {u : ℝ}
    (hu1 : u < 1) (hα : ∀ k < m, |α k| ≤ u)
    (hrec : ∀ k < m, x (k + 1) = (x k - p k * (1 + μ k)) * (1 + α k)) :
    x 0 =
      (∑ k ∈ Finset.range m, p k * (1 + μ k) *
        (∏ r ∈ Finset.range k, signedRoundoffFactor (α r) true)) +
      x m * (∏ r ∈ Finset.range m, signedRoundoffFactor (α r) true) := by
  let q : ℕ → ℝ := fun r => signedRoundoffFactor (α r) true
  let Q : ℕ → ℝ := fun k => ∏ r ∈ Finset.range k, q r
  let s : ℕ → ℝ := fun k => x k * Q k
  let t : ℕ → ℝ := fun k => p k * (1 + μ k) * Q k
  have hQsucc (k : ℕ) : Q (k + 1) = Q k * q k := by
    simp [Q, Finset.prod_range_succ]
  have hden {k : ℕ} (hk : k < m) : 1 + α k ≠ 0 := by
    have hlow := (abs_le.mp (hα k hk)).1
    have hpos : 0 < 1 + α k := by linarith
    exact ne_of_gt hpos
  have hq {k : ℕ} (hk : k < m) : (1 + α k) * q k = 1 := by
    simp [q, signedRoundoffFactor, hden hk]
  have hstep {k : ℕ} (hk : k < m) : s (k + 1) = s k - t k := by
    change x (k + 1) * Q (k + 1) = x k * Q k - p k * (1 + μ k) * Q k
    rw [hQsucc, hrec k hk]
    calc
      (x k - p k * (1 + μ k)) * (1 + α k) * (Q k * q k) =
          (x k - p k * (1 + μ k)) * Q k * ((1 + α k) * q k) := by ring
      _ = (x k - p k * (1 + μ k)) * Q k := by rw [hq hk, mul_one]
      _ = x k * Q k - p k * (1 + μ k) * Q k := by ring
  have hsum (r : ℕ) :
      (∑ k ∈ Finset.range r, (s k - s (k + 1))) = s 0 - s r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hsumT : (∑ k ∈ Finset.range m, t k) = s 0 - s m := by
    calc
      (∑ k ∈ Finset.range m, t k) =
          ∑ k ∈ Finset.range m, (s k - s (k + 1)) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hlocal := hstep (Finset.mem_range.mp hk)
        linarith
      _ = s 0 - s m := hsum m
  calc
    x 0 = s 0 := by simp [s, Q]
    _ = (∑ k ∈ Finset.range m, t k) + s m := by rw [hsumT]; ring
    _ = (∑ k ∈ Finset.range m, p k * (1 + μ k) *
          (∏ r ∈ Finset.range k, signedRoundoffFactor (α r) true)) +
        x m * (∏ r ∈ Finset.range m, signedRoundoffFactor (α r) true) := by
      simp [t, s, Q, q]

/-- The `gamma` bound is monotone in the number of permitted rounding factors. -/
private theorem signedRoundoffProductBound_le {m n : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hmn : m ≤ n) (hnu : (n : ℝ) * u < 1) (δ : Fin m → ℝ)
    (inverse : Fin m → Bool) (hδ : ∀ i, |δ i| ≤ u) :
    |(∏ i : Fin m, signedRoundoffFactor (δ i) (inverse i)) - 1| ≤
      ((n : ℝ) * u) / (1 - (n : ℝ) * u) := by
  have hmnCast : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hmul : (m : ℝ) * u ≤ (n : ℝ) * u := mul_le_mul_of_nonneg_right hmnCast hu
  have hmu : (m : ℝ) * u < 1 := hmul.trans_lt hnu
  have hdenm : 0 < 1 - (m : ℝ) * u := by linarith
  have hdenn : 0 < 1 - (n : ℝ) * u := by linarith
  calc
    |(∏ i : Fin m, signedRoundoffFactor (δ i) (inverse i)) - 1| ≤
        ((m : ℝ) * u) / (1 - (m : ℝ) * u) :=
      signedRoundoffProductBound hu hmu δ inverse hδ
    _ ≤ ((n : ℝ) * u) / (1 - (n : ℝ) * u) := by
      rw [div_le_div_iff₀ hdenm hdenn]
      nlinarith [hmul]

/-- A natural-number range product is the corresponding product over `Fin`. -/
private theorem prodRangeEqFin {m : ℕ} (f : ℕ → ℝ) :
    (∏ r ∈ Finset.range m, f r) = ∏ r : Fin m, f r.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Fin.prod_univ_castSucc]
    simp

/-- The scalar value of a fixed matrix entry at an elimination stage. -/
private def geppTraceCellStage {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {A : Matrix (Fin n) (Fin n) ℝ} (E : GEPPTrace F Nmin Nmax u fl A)
    (i j : Fin n) (k : ℕ) : ℝ :=
  if hk : k ≤ n then E.stage ⟨k, by omega⟩ i j else 0

/-- The computed lower/upper outer-product entry for one elimination stage. -/
private noncomputable def geppTraceCellTerm {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ}
    {fl : ℝ → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (E : GEPPTrace F Nmin Nmax u fl A) (i j : Fin n) (k : ℕ) : ℝ :=
  if hk : k < n then
    geppTraceLower E.stage fl i ⟨k, hk⟩ * geppTraceUpper E.stage ⟨k, hk⟩ j
  else 0

/-- Every fixed GEPP entry has an exact scalar telescope with witnesses from the primitive model. -/
private theorem geppTrace_scalarExpansion {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ}
    {fl : ℝ → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (E : GEPPTrace F Nmin Nmax u fl A) (i j : Fin n) (hu : 0 ≤ u)
    (hnu : (n : ℝ) * u < 1) :
    ∃ μ α : ℕ → ℝ,
      (∀ k < min i.val j.val, |μ k| ≤ u ∧ |α k| ≤ u) ∧
      geppTraceCellStage E i j 0 =
        (∑ k ∈ Finset.range (min i.val j.val), geppTraceCellTerm E i j k * (1 + μ k) *
          (∏ r ∈ Finset.range k, signedRoundoffFactor (α r) true)) +
        geppTraceCellStage E i j (min i.val j.val) *
          (∏ r ∈ Finset.range (min i.val j.val), signedRoundoffFactor (α r) true) := by
  classical
  let m := min i.val j.val
  let x : ℕ → ℝ := geppTraceCellStage E i j
  let p : ℕ → ℝ := geppTraceCellTerm E i j
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hncast : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hu1 : u < 1 := by
    have hu_le : u ≤ (n : ℝ) * u := by nlinarith [hu, hncast]
    exact hu_le.trans_lt hnu
  have hErr (k : ℕ) (hk : k < m) :
      ∃ μk αk, |μk| ≤ u ∧ |αk| ≤ u ∧
        x (k + 1) = (x k - p k * (1 + μk)) * (1 + αk) := by
    have hik : k < i.val := Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
    have hjk : k < j.val := Nat.lt_of_lt_of_le hk (Nat.min_le_right _ _)
    have hkn : k < n := by omega
    have hk0 : k ≤ n := by omega
    have hk1 : k + 1 ≤ n := by omega
    let q : Fin n := ⟨k, hik.trans i.isLt⟩
    have hqi : q < i := Fin.mk_lt_mk.mpr hik
    have hqj : q < j := Fin.mk_lt_mk.mpr hjk
    obtain ⟨μk, αk, hμk, hαk, hstep⟩ :=
      geppTrace_stepErrors E q i j hqi hqj
    refine ⟨μk, αk, hμk, hαk, ?_⟩
    simpa [x, p, geppTraceCellStage, geppTraceCellTerm, q, hk0, hk1, hkn] using hstep
  choose μ α hμ hα hstep using hErr
  let μN : ℕ → ℝ := fun k => if hk : k < m then μ k hk else 0
  let αN : ℕ → ℝ := fun k => if hk : k < m then α k hk else 0
  have hαN (k : ℕ) (hk : k < m) : |αN k| ≤ u := by simp [αN, hk, hα k hk]
  have hrec (k : ℕ) (hk : k < m) :
      x (k + 1) = (x k - p k * (1 + μN k)) * (1 + αN k) := by
    simpa [μN, αN, hk] using hstep k hk
  have hexp := scalarRoundedUpdateTelescope hu1 hαN hrec
  refine ⟨μN, αN, ?_, ?_⟩
  · intro k hk
    change k < m at hk
    have hμN : μN k = μ k hk := by simp [μN, hk]
    have hαN' : αN k = α k hk := by simp [αN, hk]
    rw [hμN, hαN']
    exact ⟨hμ k hk, hα k hk⟩
  · simpa [x, p, m, geppTraceCellStage, geppTraceCellTerm, μN, αN] using hexp

/-- A natural-number range sum is the corresponding sum over `Fin`. -/
private theorem sumRangeEqFin {m : ℕ} (f : ℕ → ℝ) :
    (∑ r ∈ Finset.range m, f r) = ∑ r : Fin m, f r.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Fin.sum_univ_castSucc]
    simp

/-- A range sum can be truncated when every omitted term vanishes. -/
private theorem sumRangeCutoff {n m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ)
    (hzero : ∀ k, m ≤ k → k < n → f k = 0) :
    (∑ k ∈ Finset.range n, f k) = ∑ k ∈ Finset.range m, f k := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    simp [hm0]
  | succ n ih =>
    by_cases hmn : m = n + 1
    · simp [hmn]
    · have hmn' : m ≤ n := by omega
      have hlast : f n = 0 := hzero n (by omega) (by omega)
      rw [Finset.sum_range_succ, ih hmn' (fun k hmk hkn => hzero k hmk (by omega))]
      simp [hlast]

/-- Nat-indexed view of a rounded dot-product accumulator, held at its final value after `n`. -/
private def roundedDotTraceStage {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl} {x y : Fin n → ℝ}
    (D : RoundedDotTrace model x y) (k : ℕ) : ℝ :=
  D.accum ⟨Nat.min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩

/-- The exact coordinate product scheduled at a natural loop index; indices outside the vector
contribute zero to range sums. -/
private def roundedDotTraceTerm {n : ℕ} (x y : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k < n then x ⟨k, hk⟩ * y ⟨k, hk⟩ else 0

/-- A natural-indexed accumulation step inherits separate multiplication and addition errors. -/
private theorem roundedDotTrace_natStepErrors {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ}
    {fl : ℝ → ℝ} {model : OperationRoundingModel F Nmin Nmax u fl}
    {x y : Fin n → ℝ} (D : RoundedDotTrace model x y) (k : ℕ) (hk : k < n) :
    ∃ μ α, |μ| ≤ u ∧ |α| ≤ u ∧
      roundedDotTraceStage D (k + 1) =
        (roundedDotTraceStage D k + roundedDotTraceTerm x y k * (1 + μ)) * (1 + α) := by
  let i : Fin n := ⟨k, hk⟩
  have hstage0 : roundedDotTraceStage D k = D.accum i.castSucc := by
    dsimp [roundedDotTraceStage, i]
    congr 1
    apply Fin.ext
    exact Nat.min_eq_left (Nat.le_of_lt hk)
  have hk1 : k + 1 ≤ n := Nat.succ_le_of_lt hk
  have hstage1 : roundedDotTraceStage D (k + 1) = D.accum i.succ := by
    dsimp [roundedDotTraceStage, i]
    congr 1
    apply Fin.ext
    exact Nat.min_eq_left hk1
  have hterm : roundedDotTraceTerm x y k = x i * y i := by
    simp [roundedDotTraceTerm, hk, i]
  obtain ⟨μ, α, hμ, hα, hstep⟩ := roundedDotTrace_stepErrors D i
  refine ⟨μ, α, hμ, hα, ?_⟩
  rw [hstage1, hstage0]
  simpa [hterm] using hstep

/-- Explicit local error for the zero-seeded, multiply-then-add dot schedule. When `n*u≤1/4`,
the output differs from the exact inner product by at most `5*n*u` times the sum of absolute
products. The `n=0` case is included. -/
theorem roundedDotTrace_errorBound {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl} {x y : Fin n → ℝ}
    (D : RoundedDotTrace model x y) (hu : 0 ≤ u) (hnu : (n : ℝ) * u ≤ 1 / 4) :
    |D.accum (Fin.last n) - ∑ i : Fin n, x i * y i| ≤
      5 * (n : ℝ) * u * (∑ i : Fin n, |x i * y i|) := by
  classical
  let a : ℕ → ℝ := roundedDotTraceStage D
  let t : ℕ → ℝ := roundedDotTraceTerm x y
  let s : ℕ → ℝ := fun k => ∑ r ∈ Finset.range k, t r
  let S : ℝ := ∑ r ∈ Finset.range n, |t r|
  have hS_nonneg : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg fun r hr => abs_nonneg (t r)
  have hprefixAbs (k : ℕ) (hk : k ≤ n) :
      (∑ r ∈ Finset.range k, |t r|) ≤ S := by
    dsimp [S]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
    intro r hr hnot
    exact abs_nonneg (t r)
  have htermAbs (k : ℕ) (hk : k < n) : |t k| ≤ S := by
    change |t k| ≤ ∑ r ∈ Finset.range n, |t r|
    exact Finset.single_le_sum (fun r hr => abs_nonneg (t r)) (Finset.mem_range.mpr hk)
  have hs_abs (k : ℕ) (hk : k ≤ n) : |s k| ≤ S := by
    dsimp [s]
    calc
      |∑ r ∈ Finset.range k, t r| ≤ ∑ r ∈ Finset.range k, |t r| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ S := hprefixAbs k hk
  have hmag : ∀ k ≤ n, |a k| ≤ (1 + u) ^ (2 * k) *
      (∑ r ∈ Finset.range k, |t r|) := by
    intro k hk
    induction k with
    | zero => simp [a, roundedDotTraceStage, D.initial]
    | succ k ih =>
      have hkn : k < n := by omega
      obtain ⟨μ, α, hμ, hα, hrec⟩ := roundedDotTrace_natStepErrors D k hkn
      have hrec' : a (k + 1) = (a k + t k * (1 + μ)) * (1 + α) := by
        simpa [a, t] using hrec
      have hμfactor : |1 + μ| ≤ 1 + u := by
        rw [abs_le]
        constructor <;> linarith [(abs_le.mp hμ).1, (abs_le.mp hμ).2]
      have hαfactor : |1 + α| ≤ 1 + u := by
        rw [abs_le]
        constructor <;> linarith [(abs_le.mp hα).1, (abs_le.mp hα).2]
      have hF1 : 1 ≤ 1 + u := by linarith
      have hF2 : 1 + u ≤ (1 + u) ^ 2 := by nlinarith [sq_nonneg u]
      have hsum : |a k + t k * (1 + μ)| ≤ |a k| + |t k| * |1 + μ| := by
        calc
          |a k + t k * (1 + μ)| ≤ |a k| + |t k * (1 + μ)| := abs_add_le _ _
          _ = |a k| + |t k| * |1 + μ| := by rw [abs_mul]
      calc
        |a (k + 1)| = |a k + t k * (1 + μ)| * |1 + α| := by
          rw [hrec', abs_mul]
        _ ≤ (|a k| + |t k| * |1 + μ|) * |1 + α| :=
          mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
        _ ≤ (|a k| + |t k| * (1 + u)) * |1 + α| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          exact add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hμfactor (abs_nonneg (t k)))
        _ ≤ (|a k| + |t k| * (1 + u)) * (1 + u) :=
          mul_le_mul_of_nonneg_left hαfactor (by positivity)
        _ ≤ (|a k| + |t k|) * (1 + u) ^ 2 := by
          calc
            (|a k| + |t k| * (1 + u)) * (1 + u) =
                |a k| * (1 + u) + |t k| * (1 + u) ^ 2 := by ring
            _ ≤ |a k| * (1 + u) ^ 2 + |t k| * (1 + u) ^ 2 :=
              add_le_add
                (mul_le_mul_of_nonneg_left hF2 (abs_nonneg (a k))) le_rfl
            _ = (|a k| + |t k|) * (1 + u) ^ 2 := by ring
        _ ≤ ((1 + u) ^ (2 * k) *
              (∑ r ∈ Finset.range k, |t r|) + |t k|) * (1 + u) ^ 2 :=
          mul_le_mul_of_nonneg_right (add_le_add (ih (by omega)) le_rfl) (sq_nonneg (1 + u))
        _ ≤ (1 + u) ^ (2 * (k + 1)) *
              (∑ r ∈ Finset.range (k + 1), |t r|) := by
          rw [Finset.sum_range_succ]
          have hpowEq : (1 + u) ^ (2 * (k + 1)) =
              (1 + u) ^ (2 * k) * (1 + u) ^ 2 := by
            have hexp : 2 * (k + 1) = 2 * k + 2 := by omega
            rw [hexp, pow_add]
          rw [hpowEq]
          have hA : 1 ≤ (1 + u) ^ (2 * k) := one_le_pow₀ hF1
          have hterm : |t k| * (1 + u) ^ 2 ≤
              (1 + u) ^ (2 * k) * (1 + u) ^ 2 * |t k| := by
            calc
              |t k| * (1 + u) ^ 2 = 1 * ((1 + u) ^ 2 * |t k|) := by ring
              _ ≤ (1 + u) ^ (2 * k) * ((1 + u) ^ 2 * |t k|) :=
                mul_le_mul_of_nonneg_right hA (by positivity)
              _ = (1 + u) ^ (2 * k) * (1 + u) ^ 2 * |t k| := by ring
          calc
            ((1 + u) ^ (2 * k) * (∑ r ∈ Finset.range k, |t r|) + |t k|) * (1 + u) ^ 2
                = (1 + u) ^ (2 * k) * (∑ r ∈ Finset.range k, |t r|) * (1 + u) ^ 2 +
                  |t k| * (1 + u) ^ 2 := by ring
            _ ≤ (1 + u) ^ (2 * k) * (1 + u) ^ 2 * (∑ r ∈ Finset.range k, |t r|) +
                  (1 + u) ^ (2 * k) * (1 + u) ^ 2 * |t k| := by
                exact add_le_add (le_of_eq (by ring)) hterm
            _ = (1 + u) ^ (2 * k) * (1 + u) ^ 2 *
                  (∑ r ∈ Finset.range k, |t r| + |t k|) := by ring
  have hpow : ∀ k ≤ n, (1 + u) ^ (2 * k) ≤ 2 := by
    intro k hk
    have hkcast : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    have hku : 2 * (k : ℝ) * u ≤ 1 / 2 := by
      have hprod := mul_le_mul_of_nonneg_right hkcast hu
      nlinarith [hnu, hprod]
    have hku' : ((2 * k : ℕ) : ℝ) * u < 1 := by
      push_cast
      nlinarith [hku]
    have hden : 0 < 1 - ((2 * k : ℕ) : ℝ) * u := by
      push_cast
      linarith [hku]
    have hden2 : 1 / 2 ≤ 1 - ((2 * k : ℕ) : ℝ) * u := by
      push_cast
      linarith [hku]
    have hbound := oneAddPow_le_one_sub_mul_inv u hu (2 * k) hku'
    calc
      (1 + u) ^ (2 * k) ≤ 1 / (1 - ((2 * k : ℕ) : ℝ) * u) := hbound
      _ ≤ 2 := by rw [div_le_iff₀ hden]; norm_num; nlinarith [hden2]
  have hmag2 (k : ℕ) (hk : k ≤ n) : |a k| ≤ 2 * S := by
    have hprefix_nonneg : 0 ≤ ∑ r ∈ Finset.range k, |t r| :=
      Finset.sum_nonneg fun r hr => abs_nonneg (t r)
    calc
      |a k| ≤ (1 + u) ^ (2 * k) * (∑ r ∈ Finset.range k, |t r|) := hmag k hk
      _ ≤ 2 * (∑ r ∈ Finset.range k, |t r|) := mul_le_mul_of_nonneg_right (hpow k hk) hprefix_nonneg
      _ ≤ 2 * S := mul_le_mul_of_nonneg_left (hprefixAbs k hk) (by norm_num)
  have herror : ∀ k ≤ n, |a k - s k| ≤ 5 * (k : ℝ) * u * S := by
    intro k hk
    induction k with
    | zero => simp [a, s, roundedDotTraceStage, D.initial]
    | succ k ih =>
      have hkn : k < n := by omega
      have hnpos : 0 < n := Nat.zero_lt_of_lt hkn
      have hncast : 1 ≤ (n : ℝ) := by exact_mod_cast hnpos
      have huLeNu : u ≤ (n : ℝ) * u := by nlinarith [hu, hncast]
      have huLeOne : u ≤ 1 := (huLeNu.trans (hnu.trans (by norm_num)))
      obtain ⟨μ, α, hμ, hα, hrec⟩ := roundedDotTrace_natStepErrors D k hkn
      have hrec' : a (k + 1) = (a k + t k * (1 + μ)) * (1 + α) := by
        simpa [a, t] using hrec
      have hs : s (k + 1) = s k + t k := by
        simp [s, Finset.sum_range_succ]
      have hμfactor : |1 + μ| ≤ 1 + u := by
        rw [abs_le]
        constructor <;> linarith [(abs_le.mp hμ).1, (abs_le.mp hμ).2]
      have hdiff : a (k + 1) - s (k + 1) =
          (a k - s k) + t k * μ + α * (a k + t k * (1 + μ)) := by
        rw [hrec', hs]
        ring
      have hsum : |a k + t k * (1 + μ)| ≤ 4 * S := by
        calc
          |a k + t k * (1 + μ)| ≤ |a k| + |t k| * |1 + μ| := by
            calc
              |a k + t k * (1 + μ)| ≤ |a k| + |t k * (1 + μ)| := abs_add_le _ _
              _ = |a k| + |t k| * |1 + μ| := by rw [abs_mul]
          _ ≤ 2 * S + |t k| * (1 + u) :=
            add_le_add (hmag2 k (by omega))
              (mul_le_mul_of_nonneg_left hμfactor (abs_nonneg (t k)))
          _ ≤ 2 * S + S * (1 + u) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right (htermAbs k hkn) (by positivity))
          _ ≤ 4 * S := by nlinarith [hS_nonneg, huLeOne]
      have hmulμ : |t k * μ| ≤ u * S := by
        calc
          |t k * μ| = |t k| * |μ| := abs_mul _ _
          _ ≤ S * u := mul_le_mul (htermAbs k hkn) hμ (abs_nonneg _) hS_nonneg
          _ = u * S := by ring
      have hmulα : |α * (a k + t k * (1 + μ))| ≤ 4 * u * S := by
        calc
          |α * (a k + t k * (1 + μ))| = |α| * |a k + t k * (1 + μ)| := abs_mul _ _
          _ ≤ u * (4 * S) := mul_le_mul hα hsum (abs_nonneg _) (by positivity)
          _ = 4 * u * S := by ring
      have hlocal : |a (k + 1) - s (k + 1)| ≤ |a k - s k| + 5 * u * S := by
        rw [hdiff]
        calc
          |(a k - s k) + t k * μ + α * (a k + t k * (1 + μ))|
              ≤ |a k - s k| + |t k * μ| + |α * (a k + t k * (1 + μ))| := by
                calc
                  _ ≤ |(a k - s k) + t k * μ| + |α * (a k + t k * (1 + μ))| := abs_add_le _ _
                  _ ≤ |a k - s k| + |t k * μ| + |α * (a k + t k * (1 + μ))| := by
                    linarith [abs_add_le (a k - s k) (t k * μ)]
          _ ≤ |a k - s k| + u * S + 4 * u * S := by
                gcongr
          _ = |a k - s k| + 5 * u * S := by ring
      calc
        |a (k + 1) - s (k + 1)| ≤ |a k - s k| + 5 * u * S := hlocal
        _ ≤ 5 * (k : ℝ) * u * S + 5 * u * S := add_le_add (ih (by omega)) le_rfl
        _ = 5 * ((k + 1 : ℕ) : ℝ) * u * S := by push_cast; ring
  have hfinal : a n = D.accum (Fin.last n) := by
    dsimp [a, roundedDotTraceStage]
    congr 1
    apply Fin.ext
    simp
  have hsum : s n = ∑ i : Fin n, x i * y i := by
    dsimp [s, t]
    calc
      (∑ k ∈ Finset.range n, roundedDotTraceTerm x y k) =
          ∑ i : Fin n, roundedDotTraceTerm x y i.val := sumRangeEqFin (m := n) _
      _ = ∑ i : Fin n, x i * y i := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [roundedDotTraceTerm, i.isLt]
  have hsumAbs : S = ∑ i : Fin n, |x i * y i| := by
    dsimp [S, t]
    calc
      (∑ k ∈ Finset.range n, |roundedDotTraceTerm x y k|) =
          ∑ i : Fin n, |roundedDotTraceTerm x y i.val| := sumRangeEqFin (m := n) _
      _ = ∑ i : Fin n, |x i * y i| := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [roundedDotTraceTerm, i.isLt]
  calc
    |D.accum (Fin.last n) - ∑ i : Fin n, x i * y i| = |a n - s n| := by rw [← hfinal, hsum]
    _ ≤ 5 * (n : ℝ) * u * S := herror n (le_refl n)
    _ = 5 * (n : ℝ) * u * (∑ i : Fin n, |x i * y i|) := by rw [hsumAbs]

/-- Back-substitution on a successful guarded trace has a componentwise row residual bounded by
`11 n u` times the exact absolute-product sum. This is a conditional standard-model result:
nonzero pivots alone do not supply the finite-normal guards in the trace. -/
theorem guardedBackSubstitutionTrace_rowResidualBound {n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {R : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℝ}
    (T : GuardedBackSubstitutionTrace model R c) (hu : 0 ≤ u)
    (hnu : (n : ℝ) * u ≤ 1 / 100) (i : Fin n) :
    |c i - ∑ j : Fin n, R i j * T.solution j| ≤
      11 * (n : ℝ) * u * (∑ j : Fin n, |R i j * T.solution j|) := by
  classical
  let dotHat : ℝ := (T.products i).accum (Fin.last n)
  let dotExact : ℝ := ∑ j : Fin n, backSubstitutionUpperRow R i j * T.solution j
  let Sstrict : ℝ := ∑ j : Fin n, |backSubstitutionUpperRow R i j * T.solution j|
  let S : ℝ := ∑ j : Fin n, |R i j * T.solution j|
  let diag : ℝ := R i i * T.solution i
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hncast : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have huN : u ≤ (n : ℝ) * u := by
    simpa using mul_le_mul_of_nonneg_right hncast hu
  have huSmall : u ≤ 1 / 100 := huN.trans hnu
  have hnuQuarter : (n : ℝ) * u ≤ 1 / 4 := by nlinarith [hnu]
  have hSstrictNonneg : 0 ≤ Sstrict := by
    dsimp [Sstrict]
    exact Finset.sum_nonneg fun j hj => abs_nonneg _
  have hSrow : S = Sstrict + |diag| := by
    calc
      S = ∑ j : Fin n, (|backSubstitutionUpperRow R i j * T.solution j| +
          if j = i then |diag| else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hij : i < j
        · have hne : j ≠ i := by
            intro heq
            subst j
            exact (lt_irrefl i) hij
          simp [S, backSubstitutionUpperRow, hij, hne, diag]
        · by_cases hji : j < i
          · have hne : j ≠ i := ne_of_lt hji
            rw [T.lower_zero i j hji]
            simp [S, backSubstitutionUpperRow, hij, hne, diag]
          · have hEq : j = i := le_antisymm (le_of_not_gt hij) (le_of_not_gt hji)
            simp [S, backSubstitutionUpperRow, hEq, diag]
      _ = Sstrict + |diag| := by
        simp [Sstrict, Finset.sum_add_distrib, Finset.sum_ite_eq', eq_comm]
  have hrowDot : (∑ j : Fin n, R i j * T.solution j) = dotExact + diag := by
    calc
      (∑ j : Fin n, R i j * T.solution j) =
          ∑ j : Fin n, (backSubstitutionUpperRow R i j * T.solution j +
            if j = i then diag else 0) := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hij : i < j
        · have hne : j ≠ i := by
            intro heq
            subst j
            exact (lt_irrefl i) hij
          simp [backSubstitutionUpperRow, hij, hne, diag]
        · by_cases hji : j < i
          · have hne : j ≠ i := ne_of_lt hji
            rw [T.lower_zero i j hji]
            simp [backSubstitutionUpperRow, hij, hne, diag]
          · have hEq : j = i := le_antisymm (le_of_not_gt hij) (le_of_not_gt hji)
            simp [backSubstitutionUpperRow, hEq, diag]
      _ = dotExact + diag := by
        simp [dotExact, Finset.sum_add_distrib, Finset.sum_ite_eq', eq_comm]
  have hdotError : |dotHat - dotExact| ≤
      5 * (n : ℝ) * u * Sstrict := by
    simpa [dotHat, dotExact, Sstrict] using
      (roundedDotTrace_errorBound (T.products i) hu hnuQuarter)
  obtain ⟨δsub, δdiv, hδsub, hδdiv, hsolution⟩ :=
    guardedBackSubstitutionTrace_stepErrors T i
  let fac : ℝ := (1 + δsub) * (1 + δdiv)
  have hδprod : |δsub * δdiv| ≤ u ^ 2 := by
    calc
      |δsub * δdiv| = |δsub| * |δdiv| := abs_mul _ _
      _ ≤ u * u := mul_le_mul hδsub hδdiv (abs_nonneg _) hu
      _ = u ^ 2 := by ring
  have hfacIdentity : fac - 1 = δsub + δdiv + δsub * δdiv := by
    dsimp [fac]
    ring
  have hfacError : |fac - 1| ≤ 3 * u := by
    have htriangle : |δsub + δdiv + δsub * δdiv| ≤
        |δsub| + |δdiv| + |δsub * δdiv| := by
      calc
        |δsub + δdiv + δsub * δdiv| ≤ |δsub + δdiv| + |δsub * δdiv| := abs_add_le _ _
        _ ≤ |δsub| + |δdiv| + |δsub * δdiv| := by linarith [abs_add_le δsub δdiv]
    calc
      |fac - 1| = |δsub + δdiv + δsub * δdiv| := by rw [hfacIdentity]
      _ ≤ |δsub| + |δdiv| + |δsub * δdiv| := htriangle
      _ ≤ 2 * u + u ^ 2 := by nlinarith [hδsub, hδdiv, hδprod]
      _ ≤ 3 * u := by nlinarith [huSmall, hu]
  have hfacBasePos : 0 < 1 - u := by nlinarith [huSmall]
  have hsubLower : 1 - u ≤ 1 + δsub := by linarith [(abs_le.mp hδsub).1]
  have hdivLower : 1 - u ≤ 1 + δdiv := by linarith [(abs_le.mp hδdiv).1]
  have hsubPos : 0 < 1 + δsub := lt_of_lt_of_le hfacBasePos hsubLower
  have hdivPos : 0 < 1 + δdiv := lt_of_lt_of_le hfacBasePos hdivLower
  have hfacLower : (1 - u) ^ 2 ≤ fac := by
    calc
      (1 - u) ^ 2 = (1 - u) * (1 - u) := by ring
      _ ≤ (1 + δsub) * (1 + δdiv) :=
        mul_le_mul hsubLower hdivLower (le_of_lt hfacBasePos) (le_of_lt hsubPos)
      _ = fac := rfl
  have hfacPos : 0 < fac := mul_pos hsubPos hdivPos
  have hfacHalf : 1 / 2 ≤ fac := by
    have hbase : 1 / 2 ≤ (1 - u) ^ 2 := by nlinarith [huSmall, sq_nonneg u]
    exact hbase.trans hfacLower
  have hfacInv : 1 / fac ≤ 2 := (div_le_iff₀ hfacPos).2 (by nlinarith [hfacHalf])
  have hquotError : |1 / fac - 1| ≤ 6 * u := by
    have hquotIdentity : 1 / fac - 1 = (1 - fac) / fac := by
      field_simp [ne_of_gt hfacPos]
    rw [hquotIdentity, abs_div, abs_of_pos hfacPos]
    calc
      |1 - fac| / fac = |fac - 1| / fac := by rw [abs_sub_comm]
      _ ≤ (3 * u) / fac := div_le_div_of_nonneg_right hfacError (le_of_lt hfacPos)
      _ = (3 * u) * (1 / fac) := by ring
      _ ≤ (3 * u) * 2 := mul_le_mul_of_nonneg_left hfacInv (by positivity)
      _ = 6 * u := by ring
  have hdiagEquation : diag = (c i - dotHat) * fac := by
    calc
      diag = R i i * (((c i - dotHat) * (1 + δsub) / R i i) * (1 + δdiv)) := by
        dsimp [diag, dotHat]
        rw [hsolution]
      _ = (c i - dotHat) * fac := by
        dsimp [fac]
        field_simp [T.pivot_nonzero i]
  have hresidualIdentity : c i - dotExact - diag =
      (dotHat - dotExact) + diag * (1 / fac - 1) := by
    rw [hdiagEquation]
    field_simp [ne_of_gt hfacPos]
    ring
  have hrowResidual : |c i - dotExact - diag| ≤
      11 * (n : ℝ) * u * (Sstrict + |diag|) := by
    calc
      |c i - dotExact - diag| =
          |(dotHat - dotExact) + diag * (1 / fac - 1)| := by rw [hresidualIdentity]
      _ ≤ |dotHat - dotExact| + |diag * (1 / fac - 1)| := abs_add_le _ _
      _ = |dotHat - dotExact| + |diag| * |1 / fac - 1| := by rw [abs_mul]
      _ ≤ 5 * (n : ℝ) * u * Sstrict + |diag| * (6 * u) :=
        add_le_add hdotError (mul_le_mul_of_nonneg_left hquotError (abs_nonneg diag))
      _ ≤ 5 * (n : ℝ) * u * Sstrict + 6 * (n : ℝ) * u * |diag| := by
        apply add_le_add le_rfl
        calc
          |diag| * (6 * u) = (6 * u) * |diag| := by ring
          _ ≤ (6 * (n : ℝ) * u) * |diag| :=
            mul_le_mul_of_nonneg_right (by nlinarith [huN]) (abs_nonneg diag)
          _ = 6 * (n : ℝ) * u * |diag| := by ring
      _ ≤ 11 * (n : ℝ) * u * (Sstrict + |diag|) := by
        have hnuNonneg : 0 ≤ (n : ℝ) * u := mul_nonneg (by positivity) hu
        have hcoef1 : 5 * (n : ℝ) * u ≤ 11 * (n : ℝ) * u := by nlinarith [hnuNonneg]
        have hcoef2 : 6 * (n : ℝ) * u ≤ 11 * (n : ℝ) * u := by nlinarith [hnuNonneg]
        calc
          5 * (n : ℝ) * u * Sstrict + 6 * (n : ℝ) * u * |diag| ≤
              11 * (n : ℝ) * u * Sstrict + 11 * (n : ℝ) * u * |diag| := by
            exact add_le_add
              (mul_le_mul_of_nonneg_right hcoef1 hSstrictNonneg)
              (mul_le_mul_of_nonneg_right hcoef2 (abs_nonneg diag))
          _ = 11 * (n : ℝ) * u * (Sstrict + |diag|) := by ring
  calc
    |c i - ∑ j : Fin n, R i j * T.solution j| = |c i - dotExact - diag| := by
      rw [hrowDot]
      congr 1
      ring
    _ ≤ 11 * (n : ℝ) * u * (Sstrict + |diag|) := hrowResidual
    _ = 11 * (n : ℝ) * u * (∑ j : Fin n, |R i j * T.solution j|) := by
      rw [← hSrow]

/-- A sign convention that is `+1` at zero and satisfies `sign(x) * x = |x|`. -/
private noncomputable def residualCorrectionSign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private theorem residualCorrectionSign_mul (x : ℝ) : residualCorrectionSign x * x = |x| := by
  by_cases hx : 0 ≤ x
  · simp [residualCorrectionSign, hx, abs_of_nonneg hx]
  · have hxneg : x < 0 := lt_of_not_ge hx
    simp [residualCorrectionSign, hx, abs_of_neg hxneg]

private theorem residualCorrectionSign_abs (x : ℝ) : |residualCorrectionSign x| = 1 := by
  by_cases hx : 0 ≤ x
  · simp [residualCorrectionSign, hx]
  · simp [residualCorrectionSign, hx]

/-- Distribute a row residual over its nonzero absolute products to obtain a componentwise
relative matrix perturbation. Rows with zero absolute-product sum have zero residual and use no
division. -/
private theorem componentwiseRowResidualPerturbation {n : ℕ}
    (R : Matrix (Fin n) (Fin n) ℝ) (x r : Fin n → ℝ) (γ : ℝ) (hγ : 0 ≤ γ)
    (hres : ∀ i, |r i| ≤ γ * (∑ j : Fin n, |R i j * x j|)) :
    ∃ Δ : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, |Δ i j| ≤ γ * |R i j|) ∧
      (∀ i, ∑ j : Fin n, Δ i j * x j = r i) := by
  classical
  let rowMag : Fin n → ℝ := fun i => ∑ j : Fin n, |R i j * x j|
  let Δ : Matrix (Fin n) (Fin n) ℝ := fun i j =>
    if rowMag i = 0 then 0 else
      (r i / rowMag i) * |R i j| * residualCorrectionSign (x j)
  have hrowMagNonneg (i : Fin n) : 0 ≤ rowMag i := by
    dsimp [rowMag]
    exact Finset.sum_nonneg fun j hj => abs_nonneg _
  have hweight (i : Fin n) : (∑ j : Fin n, |R i j| * |x j|) = rowMag i := by
    dsimp [rowMag]
    apply Finset.sum_congr rfl
    intro j hj
    rw [abs_mul]
  have hresRow (i : Fin n) : |r i| ≤ γ * rowMag i := by
    simpa [rowMag] using hres i
  have hrowCorrection (i : Fin n) : ∑ j : Fin n, Δ i j * x j = r i := by
    by_cases hz : rowMag i = 0
    · have hrle : |r i| ≤ 0 := by simpa [hz] using hresRow i
      have hrzero : r i = 0 := abs_eq_zero.mp (le_antisymm hrle (abs_nonneg _))
      simp [Δ, hz, hrzero]
    · have hpos : 0 < rowMag i := by
        rcases lt_or_eq_of_le (hrowMagNonneg i) with hpos | heq
        · exact hpos
        · exact False.elim (hz heq.symm)
      have hterm (j : Fin n) : Δ i j * x j =
          (r i / rowMag i) * (|R i j| * |x j|) := by
        calc
          Δ i j * x j = (r i / rowMag i) * |R i j| *
              (residualCorrectionSign (x j) * x j) := by
            simp [Δ, hz]
            ring
          _ = (r i / rowMag i) * (|R i j| * |x j|) := by
            rw [residualCorrectionSign_mul]
            ring
      calc
        (∑ j : Fin n, Δ i j * x j) =
            ∑ j : Fin n, (r i / rowMag i) * (|R i j| * |x j|) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hterm j
        _ = (r i / rowMag i) * rowMag i := by
          rw [← Finset.mul_sum, hweight]
        _ = r i := by field_simp [ne_of_gt hpos]
  have hentry (i j : Fin n) : |Δ i j| ≤ γ * |R i j| := by
    by_cases hz : rowMag i = 0
    · simp [Δ, hz]
      positivity
    · have hpos : 0 < rowMag i := by
        rcases lt_or_eq_of_le (hrowMagNonneg i) with hpos | heq
        · exact hpos
        · exact False.elim (hz heq.symm)
      have hratio : |r i / rowMag i| ≤ γ := by
        rw [abs_div, abs_of_pos hpos]
        exact (div_le_iff₀ hpos).2 (hresRow i)
      calc
        |Δ i j| = |r i / rowMag i| * |R i j| *
            |residualCorrectionSign (x j)| := by
          dsimp [Δ]
          rw [if_neg hz, abs_mul, abs_mul, abs_abs]
        _ = |r i / rowMag i| * |R i j| := by
          rw [residualCorrectionSign_abs]
          ring
        _ ≤ γ * |R i j| := mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
  exact ⟨Δ, hentry, hrowCorrection⟩

/-- A successful guarded back-substitution trace admits a componentwise relative matrix
perturbation with an explicit `11 n u` bound. -/
theorem guardedBackSubstitutionTrace_backwardPerturbationBound {n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {R : Matrix (Fin n) (Fin n) ℝ} {c : Fin n → ℝ}
    (T : GuardedBackSubstitutionTrace model R c) (hu : 0 ≤ u)
    (hnu : (n : ℝ) * u ≤ 1 / 100) :
    ∃ ΔR : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, |ΔR i j| ≤ 11 * (n : ℝ) * u * |R i j|) ∧
      (∀ i, ∑ j : Fin n, (R i j + ΔR i j) * T.solution j = c i) := by
  classical
  let residual : Fin n → ℝ := fun i => c i - ∑ j : Fin n, R i j * T.solution j
  let γ : ℝ := 11 * (n : ℝ) * u
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hres : ∀ i, |residual i| ≤ γ * (∑ j : Fin n, |R i j * T.solution j|) := by
    intro i
    simpa [residual, γ] using guardedBackSubstitutionTrace_rowResidualBound T hu hnu i
  obtain ⟨ΔR, hentry, hrows⟩ :=
    componentwiseRowResidualPerturbation R T.solution residual γ hγ hres
  refine ⟨ΔR, ?_, ?_⟩
  · intro i j
    simpa [γ] using hentry i j
  · intro i
    calc
      (∑ j : Fin n, (R i j + ΔR i j) * T.solution j) =
          (∑ j : Fin n, R i j * T.solution j) +
            ∑ j : Fin n, ΔR i j * T.solution j := by
        calc
          (∑ j : Fin n, (R i j + ΔR i j) * T.solution j) =
              ∑ j : Fin n, (R i j * T.solution j + ΔR i j * T.solution j) := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
          _ = _ := Finset.sum_add_distrib
      _ = (∑ j : Fin n, R i j * T.solution j) + residual i := by rw [hrows i]
      _ = c i := by dsimp [residual]; ring

/-- The Euclidean norm is monotone under coordinatewise absolute-value domination. -/
private theorem euclideanNorm_le_of_abs_coord {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) (hxy : ∀ i, |x i| ≤ |y i|) : ‖x‖ ≤ ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg x) (norm_nonneg y), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_le_sum fun i hi => sq_le_sq.mpr (hxy i)

/-- Coordinatewise absolute value preserves the Euclidean norm. -/
private def euclideanAbsVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => |x i|)

private theorem euclideanNorm_absVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖euclideanAbsVec x‖ = ‖x‖ := by
  apply le_antisymm
  · exact euclideanNorm_le_of_abs_coord _ _ (fun i => by simp [euclideanAbsVec])
  · exact euclideanNorm_le_of_abs_coord _ _ (fun i => by simp [euclideanAbsVec])

/-- Coordinatewise multiplication by factors of magnitude at most `u` has operator norm at
most `u` in Euclidean space. -/
private theorem euclideanNorm_coordMul_le {n : ℕ} (d : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) {u : ℝ} (hu : 0 ≤ u) (hd : ∀ i, |d i| ≤ u) :
    ‖WithLp.toLp 2 (fun i => d i * x i)‖ ≤ u * ‖x‖ := by
  let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => d i * x i)
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => u * x i)
  have hcoord : ∀ i, |z i| ≤ |w i| := by
    intro i
    change |d i * x i| ≤ |u * x i|
    rw [abs_mul, abs_mul, abs_of_nonneg hu]
    exact mul_le_mul_of_nonneg_right (hd i) (abs_nonneg (x i))
  calc
    ‖WithLp.toLp 2 (fun i => d i * x i)‖ = ‖z‖ := by rfl
    _ ≤ ‖w‖ := euclideanNorm_le_of_abs_coord z w hcoord
    _ = u * ‖x‖ := by
      have hw : w = u • x := by ext i; simp [w, smul_eq_mul]
      rw [hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu]

/-- Finite Cauchy--Schwarz controls the absolute-product sum by the Euclidean norms. -/
private theorem euclideanAbsProductSum_le {n : ℕ} (x y : Fin n → ℝ) :
    (∑ i : Fin n, |x i * y i|) ≤
      ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let yE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  let xAbs : EuclideanSpace ℝ (Fin n) := euclideanAbsVec xE
  let yAbs : EuclideanSpace ℝ (Fin n) := euclideanAbsVec yE
  have hinner : inner ℝ xAbs yAbs = ∑ i : Fin n, |x i * y i| := by
     rw [PiLp.inner_apply]
     exact Finset.sum_congr rfl (fun i hi => by
        simpa [xAbs, yAbs, euclideanAbsVec, xE, yE, abs_mul] using
           (mul_comm (|y i|) (|x i|)))
  calc
    (∑ i : Fin n, |x i * y i|) = inner ℝ xAbs yAbs := hinner.symm
    _ ≤ |inner ℝ xAbs yAbs| := le_abs_self _
    _ ≤ ‖xAbs‖ * ‖yAbs‖ := abs_real_inner_le_norm _ _
    _ = ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
       change ‖euclideanAbsVec xE‖ * ‖euclideanAbsVec yE‖ =
         ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖
       rw [euclideanNorm_absVec, euclideanNorm_absVec]

/-- The Euclidean squared norm is the finite sum of squared coordinates. -/
private theorem euclideanNorm_sq_eq_sum_mul {n : ℕ} (x : Fin n → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = ∑ i : Fin n, x i * x i := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl (fun i hi => by ring)

/-- Cauchy--Schwarz for the raw coordinate dot product. -/
private theorem euclideanDot_abs_le {n : ℕ} (x y : Fin n → ℝ) :
    |∑ i : Fin n, x i * y i| ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  calc
    |∑ i : Fin n, x i * y i| ≤ ∑ i : Fin n, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := euclideanAbsProductSum_le x y

/-- Every Euclidean coordinate is bounded by the vector norm. -/
private theorem euclideanCoord_abs_le_norm {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ ‖WithLp.toLp 2 x‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _), sq_abs, EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (fun j hj => sq_nonneg (x j)) (Finset.mem_univ i)

/-- A Euclidean vector supported on one coordinate has norm equal to that coordinate's absolute value. -/
private theorem euclideanNorm_singleSupport {n : ℕ} (hn : 0 < n) (a : ℝ) :
    ‖WithLp.toLp 2 (fun i : Fin n => if i = ⟨0, hn⟩ then a else 0)‖ = |a| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [Finset.sum_ite_eq', eq_comm]

/-- A relative square error gives a relative error for the nonnegative square root. -/
private theorem sqrt_relative_error {s d η : ℝ} (hs : 0 < s) (hη : 0 ≤ η)
    (hd : 0 ≤ d) (herr : |d - s ^ 2| ≤ η * s ^ 2) :
    |Real.sqrt d - s| ≤ η * s := by
  have hroot : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
  have hden : 0 < Real.sqrt d + s := by positivity
  have hprod : |Real.sqrt d - s| * (Real.sqrt d + s) = |d - s ^ 2| := by
    calc
      |Real.sqrt d - s| * (Real.sqrt d + s) =
          |Real.sqrt d - s| * |Real.sqrt d + s| := by rw [abs_of_pos hden]
      _ = |(Real.sqrt d - s) * (Real.sqrt d + s)| := by rw [abs_mul]
      _ = |d - s ^ 2| := by
        congr 1
        calc
          (Real.sqrt d - s) * (Real.sqrt d + s) = (Real.sqrt d) ^ 2 - s ^ 2 := by ring
          _ = d - s ^ 2 := by rw [Real.sq_sqrt hd]
  have heq : |Real.sqrt d - s| = |d - s ^ 2| / (Real.sqrt d + s) :=
    (eq_div_iff (ne_of_gt hden)).2 hprod
  rw [heq]
  apply (div_le_iff₀ hden).2
  calc
    |d - s ^ 2| ≤ η * s ^ 2 := herr
    _ ≤ η * s * (Real.sqrt d + s) := by
      have hbase : s ^ 2 ≤ s * (Real.sqrt d + s) := by
        calc
          s ^ 2 = s * s := by ring
          _ ≤ s * (Real.sqrt d + s) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg d]) (le_of_lt hs)
      calc
        η * s ^ 2 = η * (s ^ 2) := by ring
        _ ≤ η * (s * (Real.sqrt d + s)) := mul_le_mul_of_nonneg_left hbase hη
        _ = η * s * (Real.sqrt d + s) := by ring
/-- The computed Householder vector's pivot coordinate is close to the exact stable-sign
construction. With `n*u≤1/100`, its absolute error is at most `15*n*u*‖x‖`; the
assumptions refer to the explicit norm-dot, square-root, signed-norm, and addition trace. -/
theorem roundedHouseholderVectorTrace_axisError {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ}
    {fl : ℝ → ℝ} {model : OperationRoundingModel F Nmin Nmax u fl}
    {x : Fin n → ℝ} {hn : 0 < n} (D : RoundedHouseholderVectorTrace model x hn)
    (hx : x ≠ 0) (hu : 0 ≤ u) (hnu : (n : ℝ) * u ≤ 1 / 100) :
    |D.v ⟨0, hn⟩ - (x ⟨0, hn⟩ + stableHouseholderSign x hn * ‖WithLp.toLp 2 x‖)| ≤
      15 * (n : ℝ) * u * ‖WithLp.toLp 2 x‖ := by
  classical
  let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let s : ℝ := ‖xE‖
  let dh : ℝ := D.normSquared.accum (Fin.last n)
  let η : ℝ := 5 * (n : ℝ) * u
  let σ : ℝ := stableHouseholderSign x hn
  let i₀ : Fin n := ⟨0, hn⟩
  have hncast : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnuDot : (n : ℝ) * u ≤ 1 / 4 := by nlinarith [hnu]
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hηsmall : η ≤ 1 / 20 := by dsimp [η]; nlinarith [hnu]
  have huEta : u ≤ η / 5 := by
    have huN : u ≤ (n : ℝ) * u := by
      simpa using mul_le_mul_of_nonneg_right hncast hu
    dsimp [η]
    nlinarith [huN]
  have huSmall : u ≤ 1 / 100 := by nlinarith [huEta, hηsmall]
  have hs : 0 < s := by
    apply norm_pos_iff.mpr
    intro hzero
    apply hx
    funext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) hzero
    simpa [xE] using hi
  have hsumProd : (∑ i : Fin n, x i * x i) = s ^ 2 := by
    simpa [xE, s] using (euclideanNorm_sq_eq_sum_mul x).symm
  have hdot := roundedDotTrace_errorBound D.normSquared hu hnuDot
  have hdenErr : |dh - s ^ 2| ≤ η * s ^ 2 := by
    simpa [dh, η, hsumProd] using hdot
  have hrootErr : |Real.sqrt dh - s| ≤ η * s :=
    sqrt_relative_error hs hη D.sqrt_input_nonneg hdenErr
  have hrootAbs : |Real.sqrt dh| ≤ (1 + η) * s := by
    rw [abs_of_nonneg (Real.sqrt_nonneg dh)]
    have hupper := (abs_le.mp hrootErr).2
    nlinarith
  have hmulErr : u * (1 + η) ≤ η / 4 := by
    have hmul : u * (1 + η) ≤ (η / 5) * (1 + η) :=
      mul_le_mul_of_nonneg_right huEta (by positivity)
    have hηsq : η ^ 2 ≤ η / 20 := by
      calc
        η ^ 2 = η * η := by ring
        _ ≤ η * (1 / 20) := mul_le_mul_of_nonneg_left hηsmall hη
        _ = η / 20 := by ring
    calc
      u * (1 + η) ≤ (η / 5) * (1 + η) := hmul
      _ = η / 5 + η ^ 2 / 5 := by ring
      _ ≤ η / 5 + (η / 20) / 5 := add_le_add le_rfl (div_le_div_of_nonneg_right hηsq (by norm_num))
      _ ≤ η / 4 := by nlinarith [hη]
  obtain ⟨δsqrt, δsign, δadd, hδsqrt, hδsign, hδadd, hnormHat, hsignedNorm, hvFirst⟩ :=
    roundedHouseholderVectorTrace_stepErrors D
  have hnormHatErr : |D.normHat - s| ≤ (5 / 4) * η * s := by
    calc
      |D.normHat - s| = |Real.sqrt dh * (1 + δsqrt) - s| := by
        rw [show D.normHat = Real.sqrt dh * (1 + δsqrt) by simpa [dh] using hnormHat]
      _ = |(Real.sqrt dh - s) + Real.sqrt dh * δsqrt| := by congr 1; ring
      _ ≤ |Real.sqrt dh - s| + |Real.sqrt dh * δsqrt| := abs_add_le _ _
      _ ≤ η * s + u * |Real.sqrt dh| := add_le_add hrootErr
        (calc
          |Real.sqrt dh * δsqrt| = |Real.sqrt dh| * |δsqrt| := abs_mul _ _
          _ ≤ |Real.sqrt dh| * u := mul_le_mul_of_nonneg_left hδsqrt (abs_nonneg _)
          _ = u * |Real.sqrt dh| := by ring)
      _ ≤ η * s + u * ((1 + η) * s) := by
        exact add_le_add le_rfl (by
          calc
            u * |Real.sqrt dh| = |Real.sqrt dh| * u := by ring
            _ ≤ ((1 + η) * s) * u := mul_le_mul_of_nonneg_right hrootAbs hu
            _ = u * ((1 + η) * s) := by ring)
      _ = (η + u * (1 + η)) * s := by ring
      _ ≤ (5 / 4) * η * s := by
        calc
          (η + u * (1 + η)) * s ≤ (η + η / 4) * s :=
            mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hs)
          _ = (5 / 4) * η * s := by ring
  have hnormHatAbs : |D.normHat| ≤ (6 / 5) * s := by
    calc
      |D.normHat| = |(D.normHat - s) + s| := by congr 1; ring
      _ ≤ |D.normHat - s| + |s| := abs_add_le _ _
      _ ≤ (5 / 4) * η * s + s := add_le_add hnormHatErr (by rw [abs_of_pos hs])
      _ = (1 + (5 / 4) * η) * s := by ring
      _ ≤ (6 / 5) * s := by
        apply mul_le_mul_of_nonneg_right _ (le_of_lt hs)
        nlinarith [hηsmall]
  have hσAbs : |σ| = 1 := by
    by_cases h : 0 ≤ x i₀
    · simp [σ, stableHouseholderSign, i₀, h]
    · simp [σ, stableHouseholderSign, i₀, h]
  have hfactorSign : |1 + δsign| ≤ 1 + u := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hδsign).1, (abs_le.mp hδsign).2]
  have hSignedId : D.signedNorm - σ * s =
      σ * (D.normHat - s) + σ * D.normHat * δsign := by rw [hsignedNorm]; ring
  have hSignedErr : |D.signedNorm - σ * s| ≤ 2 * η * s := by
    have hSecond : |σ * D.normHat * δsign| ≤ (6 / 5) * s * u := by
      calc
        |σ * D.normHat * δsign| = |σ| * |D.normHat| * |δsign| := by simp only [abs_mul]
        _ = |D.normHat| * |δsign| := by rw [hσAbs]; ring
        _ ≤ (6 / 5) * s * u := mul_le_mul hnormHatAbs hδsign (abs_nonneg _) (by positivity)
    calc
      |D.signedNorm - σ * s| = |σ * (D.normHat - s) + σ * D.normHat * δsign| := by rw [hSignedId]
      _ ≤ |σ * (D.normHat - s)| + |σ * D.normHat * δsign| := abs_add_le _ _
      _ = |σ| * |D.normHat - s| + |σ * D.normHat * δsign| := by rw [abs_mul]
      _ ≤ (5 / 4) * η * s + (6 / 5) * s * u :=
        add_le_add (by simpa [hσAbs] using hnormHatErr) hSecond
      _ ≤ 2 * η * s := by
        have hcoef : (5 / 4) * η + (6 / 5) * u ≤ 2 * η := by nlinarith [huEta]
        calc
          (5 / 4) * η * s + (6 / 5) * s * u = ((5 / 4) * η + (6 / 5) * u) * s := by ring
          _ ≤ 2 * η * s := mul_le_mul_of_nonneg_right hcoef (le_of_lt hs)
  have hSignedAbs : |D.signedNorm| ≤ 2 * s := by
    calc
      |D.signedNorm| = |D.normHat| * |1 + δsign| := by
        rw [hsignedNorm]
        simp [σ, hσAbs, abs_mul]
      _ ≤ (6 / 5) * s * (1 + u) := by
        calc
          |D.normHat| * |1 + δsign| ≤ ((6 / 5) * s) * (1 + u) :=
            mul_le_mul hnormHatAbs hfactorSign (abs_nonneg _) (by positivity)
          _ = (6 / 5) * s * (1 + u) := by ring
      _ ≤ 2 * s := by
        calc
          (6 / 5) * s * (1 + u) = ((6 / 5) * (1 + u)) * s := by ring
          _ ≤ 2 * s := by
            have hcoef : (6 / 5) * (1 + u) ≤ 2 := by nlinarith [huSmall]
            exact mul_le_mul_of_nonneg_right hcoef (le_of_lt hs)
  have hxcoord : |x i₀| ≤ s := by simpa [s, xE] using euclideanCoord_abs_le_norm x i₀
  have hinnerAdd : |x i₀ + D.signedNorm| ≤ 3 * s := by
    calc
      |x i₀ + D.signedNorm| ≤ |x i₀| + |D.signedNorm| := abs_add_le _ _
      _ ≤ s + 2 * s := add_le_add hxcoord hSignedAbs
      _ = 3 * s := by ring
  have hAddIdentity : D.v i₀ - (x i₀ + σ * s) =
      (D.signedNorm - σ * s) + δadd * (x i₀ + D.signedNorm) := by rw [hvFirst]; ring
  have hAddRound : |δadd * (x i₀ + D.signedNorm)| ≤ u * (3 * s) := by
    calc
      |δadd * (x i₀ + D.signedNorm)| = |δadd| * |x i₀ + D.signedNorm| := abs_mul _ _
      _ ≤ u * (3 * s) := mul_le_mul hδadd hinnerAdd (abs_nonneg _) (by positivity)
  have haxis : |D.v i₀ - (x i₀ + σ * s)| ≤ 3 * η * s := by
    calc
      |D.v i₀ - (x i₀ + σ * s)| =
          |(D.signedNorm - σ * s) + δadd * (x i₀ + D.signedNorm)| := by rw [hAddIdentity]
      _ ≤ |D.signedNorm - σ * s| + |δadd * (x i₀ + D.signedNorm)| := abs_add_le _ _
      _ ≤ 2 * η * s + u * (3 * s) := add_le_add hSignedErr hAddRound
      _ ≤ 3 * η * s := by
        have hcoef : 2 * η + 3 * u ≤ 3 * η := by nlinarith [huEta]
        calc
          2 * η * s + u * (3 * s) = (2 * η + 3 * u) * s := by ring
          _ ≤ 3 * η * s := mul_le_mul_of_nonneg_right hcoef (le_of_lt hs)
  calc
    |D.v i₀ - (x i₀ + σ * s)| ≤ 3 * η * s := haxis
    _ = 15 * (n : ℝ) * u * ‖WithLp.toLp 2 x‖ := by dsimp [η, s, xE]; ring
/-- A nonzero input under the guarded rounded construction produces a nonzero reflector vector. -/
theorem roundedHouseholderVectorTrace_vector_ne_zero {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ}
    {fl : ℝ → ℝ} {model : OperationRoundingModel F Nmin Nmax u fl}
    {x : Fin n → ℝ} {hn : 0 < n} (D : RoundedHouseholderVectorTrace model x hn)
    (hx : x ≠ 0) (hu : 0 ≤ u) (hnu : (n : ℝ) * u ≤ 1 / 100) : D.v ≠ 0 := by
  classical
  let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let s : ℝ := ‖xE‖
  let σ : ℝ := stableHouseholderSign x hn
  let i₀ : Fin n := ⟨0, hn⟩
  have hs : 0 < s := by
    apply norm_pos_iff.mpr
    intro hzero
    apply hx
    funext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) hzero
    simpa [xE] using hi
  have hAxis := roundedHouseholderVectorTrace_axisError D hx hu hnu
  have hAxisSmall : |D.v i₀ - (x i₀ + σ * s)| ≤ (3 / 20) * s := by
    calc
      |D.v i₀ - (x i₀ + σ * s)| ≤ 15 * (n : ℝ) * u * ‖WithLp.toLp 2 x‖ := by
        simpa [i₀, σ, s, xE] using hAxis
      _ ≤ (3 / 20) * s := by
        have hcoef : 15 * (n : ℝ) * u ≤ 3 / 20 := by nlinarith [hnu]
        exact mul_le_mul_of_nonneg_right hcoef (le_of_lt hs)
  have hIdealAbs : |x i₀ + σ * s| = |x i₀| + s := by
    by_cases h : 0 ≤ x i₀
    · have hsum : x i₀ + σ * s = x i₀ + s := by simp [σ, stableHouseholderSign, i₀, h]
      rw [hsum, abs_of_nonneg (by linarith [hs]), abs_of_nonneg h]
    · have hxneg : x i₀ < 0 := lt_of_not_ge h
      have hsum : x i₀ + σ * s = x i₀ - s := by
        simp [σ, stableHouseholderSign, i₀, h]
        ring
      have hsumneg : x i₀ - s < 0 := by linarith
      rw [hsum, abs_of_neg hsumneg, abs_of_neg hxneg]
      ring
  have htriangle : |x i₀ + σ * s| ≤
      |(x i₀ + σ * s) - D.v i₀| + |D.v i₀| := by
    calc
      |x i₀ + σ * s| = |(x i₀ + σ * s - D.v i₀) + D.v i₀| := by congr 1; ring
      _ ≤ |(x i₀ + σ * s) - D.v i₀| + |D.v i₀| := abs_add_le _ _
  have hPivotLower : (17 / 20) * s ≤ |D.v i₀| := by
    rw [hIdealAbs] at htriangle
    have hcoord : 0 ≤ |x i₀| := abs_nonneg _
    have hAxisSmall' : |(x i₀ + σ * s) - D.v i₀| ≤ (3 / 20) * s := by
      simpa [abs_sub_comm] using hAxisSmall
    linarith [htriangle, hAxisSmall', hcoord]
  have hv0 : D.v i₀ ≠ 0 := by
    intro hzero
    have hzeroAbs : |D.v i₀| = 0 := by simp [hzero]
    linarith [hPivotLower, hs]
  intro hzero
  apply hv0
  have hi := congrFun hzero i₀
  simpa using hi

/-- The exact isometry selected at each step of a guarded Householder application sequence.
An absent normal, or a zero rounded normal, selects the identity; otherwise the normal is the one
produced by the rounded construction trace. Under the standard smallness hypotheses the zero-vector
fallback is unreachable for a nonzero input. -/
noncomputable def roundedHouseholderApplySequenceReflector {steps dim : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {initial : Fin dim → ℝ} {hdim : 0 < dim}
    (T : RoundedHouseholderApplySequenceTrace (steps := steps) (dim := dim) model initial hdim) :
    ℕ → EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim) := by
  classical
  intro k
  by_cases hk : k < steps
  · let i : Fin steps := ⟨k, hk⟩
    exact (T.normal i).elim (LinearIsometryEquiv.refl ℝ _)
      (fun V => if hv : V.v ≠ 0 then householderReflectorLinearIsometry V.v hv
        else LinearIsometryEquiv.refl ℝ _)
  · exact LinearIsometryEquiv.refl ℝ _

/-- Exact reflector tail left by the rounded normal construction. The leading-coordinate error is
bounded from the actual rounded norm/sign/add sequence, and all nonleading coordinates of the
rounded normal are unchanged. -/
theorem roundedHouseholderReflector_tail_errorBound {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ}
    {fl : ℝ → ℝ} {model : OperationRoundingModel F Nmin Nmax u fl}
    {x : Fin n → ℝ} {hn : 0 < n} (D : RoundedHouseholderVectorTrace model x hn)
    (hx : x ≠ 0) (hv : D.v ≠ 0) (hu : 0 ≤ u)
    (hnu : (n : ℝ) * u ≤ 1 / 100) :
    ‖WithLp.toLp 2 (fun i => if i = ⟨0, hn⟩ then 0 else
      householderReflector D.v x hv i)‖ ≤
      45 * (n : ℝ) * u * ‖WithLp.toLp 2 x‖ := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let s : ℝ := ‖xE‖
  let σ : ℝ := stableHouseholderSign x hn
  let ε : ℝ := 15 * (n : ℝ) * u
  let den : ℝ := ∑ i : Fin n, D.v i ^ 2
  let dot : ℝ := ∑ i : Fin n, D.v i * x i
  let xSq : ℝ := ∑ i : Fin n, x i * x i
  let a : ℝ := D.v i₀ - x i₀
  let e : ℝ := D.v i₀ - (x i₀ + σ * s)
  let lam : ℝ := 1 - 2 * dot / den
  have hs : 0 < s := by
    apply norm_pos_iff.mpr
    intro hzero
    apply hx
    funext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) hzero
    simpa [xE] using hi
  have hεnonneg : 0 ≤ ε := by dsimp [ε]; positivity
  have hεle : ε ≤ 3 / 20 := by dsimp [ε]; nlinarith [hnu]
  have h1εpos : 0 < 1 - ε := by linarith [hεle]
  have hAxis := roundedHouseholderVectorTrace_axisError D hx hu hnu
  have hAxisSmall : |D.v i₀ - (x i₀ + σ * s)| ≤ ε * s := by
    simpa [ε, i₀, σ, s, xE] using hAxis
  have htail : ∀ i, i ≠ i₀ → D.v i = x i := by
    intro i hi
    simpa [i₀, hi] using D.v_eq i
  have hIdealAbs : |x i₀ + σ * s| = |x i₀| + s := by
    by_cases h : 0 ≤ x i₀
    · have hsum : x i₀ + σ * s = x i₀ + s := by
        simp [σ, stableHouseholderSign, i₀, h]
      calc
        |x i₀ + σ * s| = |x i₀ + s| := by rw [hsum]
        _ = x i₀ + s := abs_of_nonneg (by positivity)
        _ = |x i₀| + s := by rw [abs_of_nonneg h]
    · have hxneg : x i₀ < 0 := lt_of_not_ge h
      have hsum : x i₀ + σ * s = x i₀ - s := by
        simp [σ, stableHouseholderSign, i₀, h]
        ring
      have hsumneg : x i₀ - s < 0 := by linarith
      calc
        |x i₀ + σ * s| = |x i₀ - s| := by rw [hsum]
        _ = -(x i₀ - s) := abs_of_neg hsumneg
        _ = |x i₀| + s := by rw [abs_of_neg hxneg]; ring
  have hAxisReverse : |(x i₀ + σ * s) - D.v i₀| ≤ ε * s := by
    simpa [abs_sub_comm] using hAxisSmall
  have htriangle : |x i₀ + σ * s| ≤
      |(x i₀ + σ * s) - D.v i₀| + |D.v i₀| := by
    calc
      |x i₀ + σ * s| = |((x i₀ + σ * s) - D.v i₀) + D.v i₀| := by
        congr 1 <;> ring
      _ ≤ |(x i₀ + σ * s) - D.v i₀| + |D.v i₀| := abs_add_le _ _
  have hPivotLower : (1 - ε) * s ≤ |D.v i₀| := by
    rw [hIdealAbs] at htriangle
    nlinarith [htriangle, hAxisReverse, abs_nonneg (x i₀)]
  have hsSq : s ^ 2 = xSq := by
    simpa [s, xE, xSq] using euclideanNorm_sq_eq_sum_mul x
  have hdiffSq : (∑ i : Fin n, (D.v i - x i) ^ 2) = a ^ 2 := by
    calc
      (∑ i : Fin n, (D.v i - x i) ^ 2) =
          ∑ i : Fin n, (if i = i₀ then a ^ 2 else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases h : i = i₀
        · simp [h, a]
        · rw [htail i h]
          simp [h]
      _ = a ^ 2 := by simp [Finset.sum_ite_eq', eq_comm]
  have hmult : (∑ i : Fin n, 2 * D.v i * x i) = 2 * dot := by
    calc
      (∑ i : Fin n, 2 * D.v i * x i) =
          ∑ i : Fin n, 2 * (D.v i * x i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = 2 * dot := by dsimp [dot]; rw [Finset.mul_sum]
  have hxSquareSum : (∑ i : Fin n, x i ^ 2) = xSq := by
    dsimp [xSq]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hsumExpand :
      (∑ i : Fin n, (D.v i ^ 2 - 2 * D.v i * x i + x i ^ 2)) =
        den - 2 * dot + xSq := by
    calc
      (∑ i : Fin n, (D.v i ^ 2 - 2 * D.v i * x i + x i ^ 2)) =
          (∑ i : Fin n, D.v i ^ 2) -
            (∑ i : Fin n, 2 * D.v i * x i) +
            (∑ i : Fin n, x i * x i) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [hxSquareSum]
      _ = den - 2 * dot + xSq := by dsimp [den, xSq]; rw [hmult]
  have hsumSquare :
      (∑ i : Fin n, (D.v i ^ 2 - 2 * D.v i * x i + x i ^ 2)) =
        ∑ i : Fin n, (D.v i - x i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hdenDot : den - 2 * dot + xSq = a ^ 2 := by
    calc
      den - 2 * dot + xSq =
          ∑ i : Fin n, (D.v i ^ 2 - 2 * D.v i * x i + x i ^ 2) := hsumExpand.symm
      _ = ∑ i : Fin n, (D.v i - x i) ^ 2 := hsumSquare
      _ = a ^ 2 := hdiffSq
  have hnumId : den - 2 * dot = a ^ 2 - s ^ 2 := by nlinarith [hdenDot, hsSq]
  have hσsq : σ ^ 2 = 1 := by
    dsimp [σ, stableHouseholderSign]
    split_ifs <;> norm_num
  have hσabs : |σ| = 1 := by
    dsimp [σ, stableHouseholderSign]
    split_ifs <;> norm_num
  have hA : a = σ * s + e := by dsimp [a, e]; ring
  have hE : |e| ≤ ε * s := by simpa [e] using hAxisSmall
  have hσs : |σ * s| = s := by
    rw [abs_mul, hσabs, abs_of_pos hs]
    norm_num
  have hAabs : |a| ≤ (1 + ε) * s := by
    calc
      |a| = |σ * s + e| := by rw [hA]
      _ ≤ |σ * s| + |e| := abs_add_le _ _
      _ = s + |e| := by rw [hσs]
      _ ≤ s + ε * s := add_le_add le_rfl hE
      _ = (1 + ε) * s := by ring
  have hPlusAbs : |a + σ * s| ≤ (2 + ε) * s := by
    calc
      |a + σ * s| ≤ |a| + |σ * s| := abs_add_le _ _
      _ ≤ (1 + ε) * s + s := add_le_add hAabs (le_of_eq hσs)
      _ = (2 + ε) * s := by ring
  have hAminus : a - σ * s = e := by rw [hA]; ring
  have hfactor : a ^ 2 - s ^ 2 = (a - σ * s) * (a + σ * s) := by
    calc
      a ^ 2 - s ^ 2 = a ^ 2 - (σ * s) ^ 2 := by
        rw [mul_pow, hσsq]
        ring
      _ = (a - σ * s) * (a + σ * s) := by ring
  have hnumAbs : |a ^ 2 - s ^ 2| ≤ ε * (2 + ε) * s ^ 2 := by
    calc
      |a ^ 2 - s ^ 2| = |(a - σ * s) * (a + σ * s)| := by rw [hfactor]
      _ = |e| * |a + σ * s| := by rw [abs_mul, hAminus]
      _ ≤ (ε * s) * ((2 + ε) * s) :=
        mul_le_mul hE hPlusAbs (abs_nonneg _) (by positivity)
      _ = ε * (2 + ε) * s ^ 2 := by ring
  have hdenLower : (1 - ε) ^ 2 * s ^ 2 ≤ den := by
    calc
      (1 - ε) ^ 2 * s ^ 2 = ((1 - ε) * s) ^ 2 := by ring
      _ ≤ |D.v i₀| ^ 2 :=
        (sq_le_sq₀ (le_of_lt (mul_pos h1εpos hs)) (abs_nonneg _)).2 hPivotLower
      _ = D.v i₀ ^ 2 := by rw [sq_abs]
      _ ≤ ∑ i : Fin n, D.v i ^ 2 :=
        Finset.single_le_sum (fun i hi => sq_nonneg (D.v i)) (Finset.mem_univ i₀)
      _ = den := rfl
  have hdenBasePos : 0 < (1 - ε) ^ 2 * s ^ 2 := by positivity
  have hdenPos : 0 < den := lt_of_lt_of_le hdenBasePos hdenLower
  have hcoefBase : 2 + ε ≤ 3 * (1 - ε) ^ 2 := by
    nlinarith [hεnonneg, hεle, sq_nonneg (ε - 3 / 20)]
  have hcoef : ε * (2 + ε) ≤ 3 * ε * (1 - ε) ^ 2 := by
    calc
      ε * (2 + ε) ≤ ε * (3 * (1 - ε) ^ 2) :=
        mul_le_mul_of_nonneg_left hcoefBase hεnonneg
      _ = 3 * ε * (1 - ε) ^ 2 := by ring
  have hnumBound : |den - 2 * dot| ≤ 3 * ε * den := by
    calc
      |den - 2 * dot| = |a ^ 2 - s ^ 2| := by rw [hnumId]
      _ ≤ ε * (2 + ε) * s ^ 2 := hnumAbs
      _ ≤ 3 * ε * den := by
        calc
          ε * (2 + ε) * s ^ 2 = (ε * (2 + ε)) * s ^ 2 := by ring
          _ ≤ (3 * ε * (1 - ε) ^ 2) * s ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef (sq_nonneg s)
          _ = (3 * ε) * ((1 - ε) ^ 2 * s ^ 2) := by ring
          _ ≤ (3 * ε) * den :=
            mul_le_mul_of_nonneg_left hdenLower (by positivity)
          _ = 3 * ε * den := by ring
  have hlameq : lam = (den - 2 * dot) / den := by
    dsimp [lam]
    field_simp [ne_of_gt hdenPos]
  have hlam : |lam| ≤ 3 * ε := by
    rw [hlameq, abs_div, abs_of_pos hdenPos]
    exact (div_le_iff₀ hdenPos).2 hnumBound
  let d : Fin n → ℝ := fun i => if i = i₀ then 0 else lam
  have hd : ∀ i, |d i| ≤ 3 * ε := by
    intro i
    by_cases hi : i = i₀
    · simp [d, hi]
      positivity
    · simpa [d, hi] using hlam
  have htailCoord : ∀ i, (if i = i₀ then 0 else householderReflector D.v x hv i) =
      d i * x i := by
    intro i
    by_cases hi : i = i₀
    · simp [d, hi]
    · simp [d, hi, householderReflector, htail i hi, den, dot]
      ring
  have htailEq : (fun i : Fin n => if i = i₀ then 0 else householderReflector D.v x hv i) =
      (fun i => d i * x i) := by
    funext i
    exact htailCoord i
  calc
    ‖WithLp.toLp 2 (fun i => if i = i₀ then 0 else householderReflector D.v x hv i)‖ =
        ‖WithLp.toLp 2 (fun i => d i * x i)‖ := by rw [htailEq]
    _ ≤ (3 * ε) * ‖WithLp.toLp 2 x‖ :=
      euclideanNorm_coordMul_le d (WithLp.toLp 2 x) (by positivity) hd
    _ = 45 * (n : ℝ) * u * ‖WithLp.toLp 2 x‖ := by dsimp [ε]; ring

/-- Scalar perturbation of the normalized reflector coefficient. The two dots are accurate to `η`,
and the denominator remains separated from zero; the two following primitive roundings are
included explicitly. -/
private theorem roundedHouseholderScale_error_bound
    {s t η u d dh q qh δdiv δscale scale : ℝ}
    (hs : 0 < s) (ht : 0 ≤ t) (hη : 0 ≤ η) (hηsmall : η ≤ 1 / 4)
    (hu : 0 ≤ u) (huEta : u ≤ η / 5) (hd : d = s ^ 2)
    (hdErr : |dh - d| ≤ η * d) (hqAbs : |q| ≤ s * t)
    (hqErr : |qh - q| ≤ η * s * t)
    (hδdiv : |δdiv| ≤ u) (hδscale : |δscale| ≤ u)
    (hScale : scale = ((2 / dh) * (1 + δdiv) * qh) * (1 + δscale)) :
    |scale - 2 * q / d| ≤ 8 * η * (t / s) := by
  have hdpos : 0 < d := by rw [hd]; positivity
  have h1η : 0 < 1 - η := by linarith [hηsmall]
  have hηlt : η < 1 := by linarith
  have hlow : (1 - η) * d ≤ dh := by
    have h := (abs_le.mp hdErr).1
    nlinarith
  have hdhpos : 0 < dh := by nlinarith [mul_pos h1η hdpos]
  have hdenPos : 0 < (1 - η) * d := mul_pos h1η hdpos
  have huSmall : u ≤ 1 / 20 := by nlinarith [huEta, hηsmall]
  have hfacDiv : |1 + δdiv| ≤ 1 + u := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hδdiv).1, (abs_le.mp hδdiv).2]
  have hfacScale : |1 + δscale| ≤ 1 + u := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hδscale).1, (abs_le.mp hδscale).2]
  let r : ℝ := (1 + δdiv) * (1 + δscale)
  have hrAbs : |r| ≤ 6 / 5 := by
    calc
      |r| = |1 + δdiv| * |1 + δscale| := by simp [r, abs_mul]
      _ ≤ (1 + u) * (1 + u) := mul_le_mul hfacDiv hfacScale (by positivity) (by positivity)
      _ ≤ 6 / 5 := by nlinarith [huSmall]
  have hrId : r - 1 = δdiv + δscale + δdiv * δscale := by dsimp [r]; ring
  have hδprod : |δdiv * δscale| ≤ u ^ 2 := by
    calc
      |δdiv * δscale| = |δdiv| * |δscale| := abs_mul _ _
      _ ≤ u * u := mul_le_mul hδdiv hδscale (abs_nonneg _) hu
      _ = u ^ 2 := by ring
  have hrMinus : |r - 1| ≤ η / 2 := by
    have htri : |δdiv + δscale + δdiv * δscale| ≤
        |δdiv| + |δscale| + |δdiv * δscale| := by
      calc
        |δdiv + δscale + δdiv * δscale| ≤ |δdiv + δscale| + |δdiv * δscale| := abs_add_le _ _
        _ ≤ |δdiv| + |δscale| + |δdiv * δscale| := by linarith [abs_add_le δdiv δscale]
    calc
      |r - 1| = |δdiv + δscale + δdiv * δscale| := by rw [hrId]
      _ ≤ |δdiv| + |δscale| + |δdiv * δscale| := htri
      _ ≤ 2 * u + u ^ 2 := by nlinarith [hδdiv, hδscale, hδprod]
      _ ≤ (41 / 20) * u := by nlinarith [huSmall]
      _ ≤ (41 / 100) * η := by nlinarith [huEta, hu]
      _ ≤ η / 2 := by nlinarith [hη]
  have hqhR : |qh * r - q| ≤ 2 * η * s * t := by
    have hsplit : qh * r - q = (qh - q) * r + q * (r - 1) := by ring
    have hnonneg : 0 ≤ s * t := mul_nonneg (le_of_lt hs) ht
    calc
      |qh * r - q| = |(qh - q) * r + q * (r - 1)| := by rw [hsplit]
      _ ≤ |qh - q| * |r| + |q| * |r - 1| := by
        calc
          |(qh - q) * r + q * (r - 1)| ≤ |(qh - q) * r| + |q * (r - 1)| := abs_add_le _ _
          _ = |qh - q| * |r| + |q| * |r - 1| := by simp only [abs_mul]
      _ ≤ (η * s * t) * (6 / 5) + (s * t) * (η / 2) := by
        exact add_le_add
          (mul_le_mul hqErr hrAbs (abs_nonneg _) (by positivity))
          (mul_le_mul hqAbs hrMinus (by positivity) hnonneg)
      _ ≤ 2 * η * s * t := by nlinarith [hη, hnonneg]
  have hscaleRepr : scale = (2 / dh) * qh * r := by
    rw [hScale]
    dsimp [r]
    ring
  have hdecomp : scale - 2 * q / d =
      (2 / dh) * (qh * r - q) + 2 * q * (1 / dh - 1 / d) := by
    rw [hscaleRepr]
    field_simp [ne_of_gt hdhpos, ne_of_gt hdpos]
    ring
  have hDlower : (1 - η) * d * d ≤ dh * d :=
    mul_le_mul_of_nonneg_right hlow (le_of_lt hdpos)
  have hDlowerPos : 0 < (1 - η) * d * d := mul_pos hdenPos hdpos
  have hinvDiff : |1 / dh - 1 / d| ≤ η / ((1 - η) * d) := by
    have hdenLeft : 0 < dh * d := mul_pos hdhpos hdpos
    have hdenRight : 0 < (1 - η) * d * d := hDlowerPos
    have hinvEq : 1 / dh - 1 / d = (d - dh) / (dh * d) := by
      field_simp [ne_of_gt hdhpos, ne_of_gt hdpos]
    calc
      |1 / dh - 1 / d| = |(d - dh) / (dh * d)| := by rw [hinvEq]
      _ = |d - dh| / (dh * d) := by rw [abs_div, abs_of_pos hdenLeft]
      _ = |dh - d| / (dh * d) := by rw [abs_sub_comm]
      _ ≤ (η * d) / (dh * d) := by
        apply (div_le_div_iff₀ hdenLeft hdenLeft).2
        exact mul_le_mul_of_nonneg_right hdErr (le_of_lt hdenLeft)
      _ ≤ (η * d) / ((1 - η) * d * d) := by
        apply (div_le_div_iff₀ hdenLeft hdenRight).2
        exact mul_le_mul_of_nonneg_left hDlower (by positivity)
      _ = η / ((1 - η) * d) := by
        field_simp [ne_of_gt h1η, ne_of_gt hdpos]
  have hterm1 : |(2 / dh) * (qh * r - q)| ≤
      (4 * η / (1 - η)) * (t / s) := by
    have hcoef : 2 / dh ≤ 2 / ((1 - η) * d) := by
      apply (div_le_div_iff₀ hdhpos hdenPos).2
      nlinarith [hlow]
    calc
      |(2 / dh) * (qh * r - q)| ≤ (2 / dh) * (2 * η * s * t) := by
        rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / dh)]
        exact mul_le_mul_of_nonneg_left hqhR (by positivity)
      _ ≤ (2 / ((1 - η) * d)) * (2 * η * s * t) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = (4 * η / (1 - η)) * (t / s) := by
        rw [hd]
        field_simp [ne_of_gt hs, ne_of_gt h1η]
        ring
  have hterm2 : |2 * q * (1 / dh - 1 / d)| ≤
      (2 * η / (1 - η)) * (t / s) := by
    have hprod : |q| * |1 / dh - 1 / d| ≤
        (s * t) * (η / ((1 - η) * d)) :=
      mul_le_mul hqAbs hinvDiff (abs_nonneg _) (by positivity)
    calc
      |2 * q * (1 / dh - 1 / d)| = 2 * (|q| * |1 / dh - 1 / d|) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
        ring
      _ ≤ 2 * ((s * t) * (η / ((1 - η) * d))) :=
        mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = (2 * η / (1 - η)) * (t / s) := by
        rw [hd]
        field_simp [ne_of_gt hs, ne_of_gt h1η]
  have hcoef : 4 * η / (1 - η) + 2 * η / (1 - η) ≤ 8 * η := by
    calc
      4 * η / (1 - η) + 2 * η / (1 - η) = 6 * η / (1 - η) := by ring
      _ ≤ 8 * η := by
        have hfactor : 0 ≤ 1 - 4 * η := by linarith [hηsmall]
        have hprod : 0 ≤ 2 * η * (1 - 4 * η) :=
          mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hη) hfactor
        exact (div_le_iff₀ h1η).2 (by
          calc
            6 * η = 8 * η * (1 - η) - 2 * η * (1 - 4 * η) := by ring
            _ ≤ 8 * η * (1 - η) := by linarith [hprod])
  have hratio : 0 ≤ t / s := div_nonneg ht (le_of_lt hs)
  calc
    |scale - 2 * q / d| = |(2 / dh) * (qh * r - q) + 2 * q * (1 / dh - 1 / d)| := by rw [hdecomp]
    _ ≤ |(2 / dh) * (qh * r - q)| + |2 * q * (1 / dh - 1 / d)| := abs_add_le _ _
    _ ≤ (4 * η / (1 - η)) * (t / s) + (2 * η / (1 - η)) * (t / s) := add_le_add hterm1 hterm2
    _ ≤ 8 * η * (t / s) := by
      calc
        (4 * η / (1 - η)) * (t / s) + (2 * η / (1 - η)) * (t / s) =
            (4 * η / (1 - η) + 2 * η / (1 - η)) * (t / s) := by ring
        _ ≤ (8 * η) * (t / s) := mul_le_mul_of_nonneg_right hcoef hratio
/-- Coordinatewise rounded reflector updates are controlled in Euclidean norm by the vector and
the exact rounded scale-vector product. The local witnesses come from the explicit primitive
operation schedule. -/
private theorem roundedHouseholderUpdate_error_bound {n : ℕ} {u scale : ℝ}
    {v y output : Fin n → ℝ} (hu : 0 ≤ u) (huSmall : u ≤ 1)
    (hlocal : ∀ i, ∃ μ α, |μ| ≤ u ∧ |α| ≤ u ∧
      output i = (y i - scale * v i * (1 + μ)) * (1 + α)) :
    ‖WithLp.toLp 2 output - (WithLp.toLp 2 y - scale • WithLp.toLp 2 v)‖ ≤
      u * ‖WithLp.toLp 2 y‖ + 3 * u * |scale| * ‖WithLp.toLp 2 v‖ := by
  classical
  let μ : Fin n → ℝ := fun i => Classical.choose (hlocal i)
  let α : Fin n → ℝ := fun i => Classical.choose (Classical.choose_spec (hlocal i))
  have hspec (i : Fin n) : |μ i| ≤ u ∧ |α i| ≤ u ∧
      output i = (y i - scale * v i * (1 + μ i)) * (1 + α i) := by
    dsimp [μ, α]
    exact Classical.choose_spec (Classical.choose_spec (hlocal i))
  have hpoint (i : Fin n) :
      |output i - (y i - scale * v i)| ≤ u * |y i| + 3 * u * |scale| * |v i| := by
    have hμfactor : |1 + μ i| ≤ 1 + u := by
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (hspec i).1).1, (abs_le.mp (hspec i).1).2]
    have hidentity : output i - (y i - scale * v i) =
        -(scale * v i * μ i) + α i * (y i - scale * v i * (1 + μ i)) := by
      rw [(hspec i).2.2]
      ring
    have hfirst : |scale * v i * μ i| ≤ |scale| * |v i| * u := by
      calc
        |scale * v i * μ i| = |scale| * |v i| * |μ i| := by simp only [abs_mul]
        _ ≤ |scale| * |v i| * u :=
          mul_le_mul_of_nonneg_left (hspec i).1 (by positivity)
    have hinner : |y i - scale * v i * (1 + μ i)| ≤
        |y i| + |scale| * |v i| * (1 + u) := by
      calc
        |y i - scale * v i * (1 + μ i)| =
            |y i + -(scale * v i * (1 + μ i))| := by rw [sub_eq_add_neg]
        _ ≤ |y i| + |-(scale * v i * (1 + μ i))| := abs_add_le _ _
        _ = |y i| + |scale| * |v i| * |1 + μ i| := by simp only [abs_neg, abs_mul]
        _ ≤ |y i| + |scale| * |v i| * (1 + u) := by
          gcongr
    have hsecond : |α i * (y i - scale * v i * (1 + μ i))| ≤
        u * (|y i| + |scale| * |v i| * (1 + u)) := by
      calc
        |α i * (y i - scale * v i * (1 + μ i))| =
            |α i| * |y i - scale * v i * (1 + μ i)| := abs_mul _ _
        _ ≤ u * (|y i| + |scale| * |v i| * (1 + u)) :=
          mul_le_mul (hspec i).2.1 hinner (abs_nonneg _) (by positivity)
    calc
      |output i - (y i - scale * v i)| =
          |-(scale * v i * μ i) + α i * (y i - scale * v i * (1 + μ i))| := by rw [hidentity]
      _ ≤ |-(scale * v i * μ i)| + |α i * (y i - scale * v i * (1 + μ i))| :=
        abs_add_le (-(scale * v i * μ i)) (α i * (y i - scale * v i * (1 + μ i)))
      _ = |scale * v i * μ i| + |α i * (y i - scale * v i * (1 + μ i))| := by rw [abs_neg]
      _ ≤ |scale| * |v i| * u + u * (|y i| + |scale| * |v i| * (1 + u)) :=
        add_le_add hfirst hsecond
      _ = u * |y i| + (u * (2 + u)) * |scale| * |v i| := by ring
      _ ≤ u * |y i| + (3 * u) * (|scale| * |v i|) := by
        have hcoeff : u * (2 + u) ≤ 3 * u := by nlinarith [hu, huSmall]
        exact add_le_add le_rfl (by
          simpa [mul_assoc] using
            (mul_le_mul_of_nonneg_right hcoeff
              (mul_nonneg (abs_nonneg scale) (abs_nonneg (v i)))))
      _ = u * |y i| + 3 * u * |scale| * |v i| := by ring
  let e : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i => output i - (y i - scale * v i))
  let b : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i => u * |y i| + 3 * u * |scale| * |v i|)
  have hcoord : ∀ i, |e i| ≤ |b i| := by
    intro i
    change |output i - (y i - scale * v i)| ≤
      abs (u * abs (y i) + 3 * u * abs scale * abs (v i))
    have hbnonneg : 0 ≤ u * abs (y i) + 3 * u * abs scale * abs (v i) := by positivity
    rw [abs_of_nonneg hbnonneg]
    exact hpoint i
  have hb : b = u • euclideanAbsVec (WithLp.toLp 2 y) +
      (3 * u * |scale|) • euclideanAbsVec (WithLp.toLp 2 v) := by
    ext i
    simp [b, euclideanAbsVec, smul_eq_mul]
  have heq : WithLp.toLp 2 output - (WithLp.toLp 2 y - scale • WithLp.toLp 2 v) = e := by
    ext i
    simp [e, smul_eq_mul]
  rw [heq]
  calc
    ‖e‖ ≤ ‖b‖ := euclideanNorm_le_of_abs_coord e b hcoord
    _ ≤ u * ‖WithLp.toLp 2 y‖ + 3 * u * |scale| * ‖WithLp.toLp 2 v‖ := by
      rw [hb]
      calc
        ‖u • euclideanAbsVec (WithLp.toLp 2 y) + (3 * u * |scale|) • euclideanAbsVec (WithLp.toLp 2 v)‖ ≤
            ‖u • euclideanAbsVec (WithLp.toLp 2 y)‖ +
              ‖(3 * u * |scale|) • euclideanAbsVec (WithLp.toLp 2 v)‖ := norm_add_le _ _
        _ = u * ‖WithLp.toLp 2 y‖ + 3 * u * |scale| * ‖WithLp.toLp 2 v‖ := by
          rw [norm_smul, norm_smul, euclideanNorm_absVec, euclideanNorm_absVec,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu,
            abs_of_nonneg (by positivity : 0 ≤ 3 * u * |scale|)]
/-- One explicitly guarded rounded Householder application differs from its exact orthogonal
reflector by at most `55*n*u` times the input norm. The zero-seeded dot traces use the proved
constant-5 error bound, and the scalar estimate includes division, scale multiplication,
component multiplication, and subtraction roundings. -/
theorem roundedHouseholderApplyTrace_errorBound {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ}
    {fl : ℝ → ℝ} {model : OperationRoundingModel F Nmin Nmax u fl} {v y : Fin n → ℝ}
    (D : RoundedHouseholderApplyTrace model v y) (hv : v ≠ 0) (hn : 0 < n)
    (hu : 0 ≤ u) (hnu : (n : ℝ) * u ≤ 1 / 20) :
    ‖WithLp.toLp 2 D.output -
      WithLp.toLp 2 (householderReflector v y hv)‖ ≤
      55 * (n : ℝ) * u * ‖WithLp.toLp 2 y‖ := by
  classical
  let vE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  let yE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 y
  let s : ℝ := ‖vE‖
  let t : ℝ := ‖yE‖
  let d : ℝ := s ^ 2
  let dh : ℝ := D.dotVV.accum (Fin.last n)
  let q : ℝ := ∑ i : Fin n, v i * y i
  let qh : ℝ := D.dotVY.accum (Fin.last n)
  let η : ℝ := 5 * (n : ℝ) * u
  have hncast : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnuDot : (n : ℝ) * u ≤ 1 / 4 := hnu.trans (by norm_num)
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hηsmall : η ≤ 1 / 4 := by dsimp [η]; nlinarith [hnu]
  have huN : u ≤ (n : ℝ) * u := by
    simpa using mul_le_mul_of_nonneg_right hncast hu
  have huEta : u ≤ η / 5 := by dsimp [η]; nlinarith [huN]
  have hs : 0 < s := by
    apply norm_pos_iff.mpr
    intro hzero
    apply hv
    funext i
    have hi := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i) hzero
    simpa [vE] using hi
  have ht : 0 ≤ t := by dsimp [t]; exact norm_nonneg _
  have hsumProd : (∑ i : Fin n, v i * v i) = s ^ 2 := by
    calc
      (∑ i : Fin n, v i * v i) = ‖vE‖ ^ 2 := by simpa [vE] using (euclideanNorm_sq_eq_sum_mul v).symm
      _ = s ^ 2 := rfl
  have hsumAbs : (∑ i : Fin n, |v i * v i|) = s ^ 2 := by
    calc
      (∑ i : Fin n, |v i * v i|) = ∑ i : Fin n, v i * v i := by
        exact Finset.sum_congr rfl (fun i hi => by
          rw [show v i * v i = (v i) ^ 2 by ring]
          rw [abs_of_nonneg (sq_nonneg (v i)), pow_two])
      _ = s ^ 2 := hsumProd
  have hdotVV := roundedDotTrace_errorBound D.dotVV hu hnuDot
  have hdenErr : |dh - d| ≤ η * d := by
    simpa [dh, d, η, hsumProd] using hdotVV
  have hdpos : 0 < d := by dsimp [d, s]; positivity
  have hqAbs : |q| ≤ s * t := by
    simpa [q, s, t, vE, yE] using euclideanDot_abs_le v y
  have hdotVY := roundedDotTrace_errorBound D.dotVY hu hnuDot
  have hnumErr : |qh - q| ≤ η * s * t := by
    calc
      |qh - q| ≤ 5 * (n : ℝ) * u * (∑ i : Fin n, |v i * y i|) := by
        simpa [qh, q] using hdotVY
      _ = η * (∑ i : Fin n, |v i * y i|) := by dsimp [η]
      _ ≤ η * (s * t) := by
        apply mul_le_mul_of_nonneg_left (euclideanAbsProductSum_le v y) hη
      _ = η * s * t := by ring
  obtain ⟨δdiv, δscale, hδdiv, hδscale, hτ, hscale, hlocal⟩ :=
    roundedHouseholderApplyTrace_stepErrors D
  have hScaleEquation : D.scale = ((2 / dh) * (1 + δdiv) * qh) * (1 + δscale) := by
    rw [hscale, hτ]
  let s0 : ℝ := 2 * q / d
  have hScaleBound : |D.scale - s0| ≤ 8 * η * (t / s) := by
    simpa [s0] using (roundedHouseholderScale_error_bound hs ht hη hηsmall hu huEta rfl
      hdenErr hqAbs hnumErr hδdiv hδscale hScaleEquation)
  have huSmall : u ≤ 1 := by nlinarith [huEta, hηsmall]
  let outE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 D.output
  let midE : EuclideanSpace ℝ (Fin n) := yE - D.scale • vE
  have hupdate : ‖outE - midE‖ ≤ u * t + 3 * u * |D.scale| * s := by
    simpa [outE, midE, yE, vE, t, s] using
      (roundedHouseholderUpdate_error_bound hu huSmall hlocal)
  have hscaleCoef : |D.scale - s0| * s ≤ 8 * η * t := by
    calc
      |D.scale - s0| * s ≤ (8 * η * (t / s)) * s :=
        mul_le_mul_of_nonneg_right hScaleBound (le_of_lt hs)
      _ = 8 * η * t := by field_simp [ne_of_gt hs]
  have hs0Abs : |s0| * s ≤ 2 * t := by
    have hs0AbsEq : |s0| = (2 * |q|) / d := by
      dsimp [s0]
      rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)), abs_of_pos hdpos]
    calc
      |s0| * s = ((2 * |q|) / d) * s := by rw [hs0AbsEq]
      _ ≤ ((2 * (s * t)) / d) * s := by gcongr
      _ = 2 * t := by dsimp [d]; field_simp [ne_of_gt hs]
  have hscaleNorm : |D.scale| * s ≤ 4 * t := by
    have hscaleAbs : |D.scale| ≤ |D.scale - s0| + |s0| := by
      calc
        |D.scale| = |(D.scale - s0) + s0| := by congr 1; ring
        _ ≤ |D.scale - s0| + |s0| := abs_add_le _ _
    calc
      |D.scale| * s ≤ (|D.scale - s0| + |s0|) * s :=
        mul_le_mul_of_nonneg_right hscaleAbs (le_of_lt hs)
      _ = |D.scale - s0| * s + |s0| * s := by ring
      _ ≤ 8 * η * t + 2 * t := add_le_add hscaleCoef hs0Abs
      _ ≤ 4 * t := by
        have hηcoef : 8 * η ≤ 2 := by nlinarith [hηsmall]
        calc
          8 * η * t + 2 * t ≤ 2 * t + 2 * t := by
            exact add_le_add (mul_le_mul_of_nonneg_right hηcoef ht) le_rfl
          _ = 4 * t := by ring
  have hupdateFinal : ‖outE - midE‖ ≤ 13 * u * t := by
    calc
      ‖outE - midE‖ ≤ u * t + 3 * u * |D.scale| * s := hupdate
      _ ≤ u * t + 3 * u * (4 * t) := by
        exact add_le_add le_rfl (by
          calc
            3 * u * |D.scale| * s = (3 * u) * (|D.scale| * s) := by ring
            _ ≤ (3 * u) * (4 * t) :=
              mul_le_mul_of_nonneg_left hscaleNorm (by positivity))
      _ = 13 * u * t := by ring
  have hsumPow : (∑ i : Fin n, v i ^ 2) = d := by
    calc
      (∑ i : Fin n, v i ^ 2) = ∑ i : Fin n, v i * v i :=
        Finset.sum_congr rfl (fun i hi => by ring)
      _ = s ^ 2 := hsumProd
      _ = d := rfl
  have hReflectRaw : householderReflector v y hv = fun i => y i - s0 * v i := by
    funext i
    simp only [householderReflector]
    rw [hsumPow]
  let refE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (householderReflector v y hv)
  have hreflector : refE = yE - s0 • vE := by
    ext i
    change householderReflector v y hv i = y i - s0 * v i
    rw [hReflectRaw]
  have hmidDiff : midE - refE = (s0 - D.scale) • vE := by
    rw [hreflector]
    dsimp [midE]
    ext i
    simp [smul_eq_mul]
    ring
  have hmidNorm : ‖midE - refE‖ = |D.scale - s0| * s := by
    calc
      ‖midE - refE‖ = ‖(s0 - D.scale) • vE‖ := by rw [hmidDiff]
      _ = |s0 - D.scale| * ‖vE‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = |D.scale - s0| * s := by rw [abs_sub_comm]
  have hmidFinal : ‖midE - refE‖ ≤ 8 * η * t := hmidNorm ▸ hscaleCoef
  have hdecomp : outE - refE = (outE - midE) + (midE - refE) := by abel
  have htotal : ‖outE - refE‖ ≤ 11 * η * t := by
    calc
      ‖outE - refE‖ = ‖(outE - midE) + (midE - refE)‖ := by rw [hdecomp]
      _ ≤ ‖outE - midE‖ + ‖midE - refE‖ := norm_add_le _ _
      _ ≤ 13 * u * t + 8 * η * t := add_le_add hupdateFinal hmidFinal
      _ ≤ 11 * η * t := by
        have hcoef : 13 * u ≤ (13 / 5) * η := by
          calc
            13 * u ≤ 13 * (η / 5) := mul_le_mul_of_nonneg_left huEta (by norm_num)
            _ = (13 / 5) * η := by ring
        have hsumcoef : (13 / 5) * η + 8 * η ≤ 11 * η := by
          have hnum : (13 / 5 : ℝ) + 8 ≤ 11 := by norm_num
          calc
            (13 / 5) * η + 8 * η = ((13 / 5 : ℝ) + 8) * η := by ring
            _ ≤ 11 * η := mul_le_mul_of_nonneg_right hnum hη
        calc
          13 * u * t + 8 * η * t ≤ ((13 / 5) * η) * t + 8 * η * t :=
            add_le_add (mul_le_mul_of_nonneg_right hcoef ht) le_rfl
          _ = ((13 / 5) * η + 8 * η) * t := by ring
          _ ≤ 11 * η * t := mul_le_mul_of_nonneg_right hsumcoef ht
  calc
    ‖outE - refE‖ ≤ 11 * η * t := htotal
    _ = 55 * (n : ℝ) * u * ‖WithLp.toLp 2 y‖ := by dsimp [η, t, yE]; ring
/-- A rounded Householder application followed by exact pivot-tail overwrite incurs a local
backward perturbation of at most `100 n u` relative to the exact reflector generated by the
rounded normal. -/
theorem roundedHouseholderPivotZeroing_errorBound {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ}
    {fl : ℝ → ℝ} {model : OperationRoundingModel F Nmin Nmax u fl}
    {x : Fin n → ℝ} {hn : 0 < n}
    (D : RoundedHouseholderPivotZeroingTrace model x hn)
    (hx : x ≠ 0) (hv : D.vector.v ≠ 0) (hu : 0 ≤ u)
    (hnu : (n : ℝ) * u ≤ 1 / 100) :
    ‖WithLp.toLp 2 D.output -
      WithLp.toLp 2 (householderReflector D.vector.v x hv)‖ ≤
      100 * (n : ℝ) * u * ‖WithLp.toLp 2 x‖ := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  let xE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  let outE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 D.output
  let appE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 D.application.output
  let refE : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (householderReflector D.vector.v x hv)
  let pivotE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i =>
    if i = i₀ then D.application.output i₀ - householderReflector D.vector.v x hv i₀ else 0)
  let tailE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i =>
    if i = i₀ then 0 else householderReflector D.vector.v x hv i)
  have hnuSmall : (n : ℝ) * u ≤ 1 / 20 := by nlinarith [hnu]
  have happly : ‖appE - refE‖ ≤ 55 * (n : ℝ) * u * ‖xE‖ := by
    simpa [appE, refE, xE] using
      (roundedHouseholderApplyTrace_errorBound D.application hv hn hu hnuSmall)
  have htail : ‖tailE‖ ≤ 45 * (n : ℝ) * u * ‖xE‖ := by
    simpa [tailE, i₀, xE] using
      (roundedHouseholderReflector_tail_errorBound D.vector hx hv hu hnu)
  have happDiff : appE - refE = WithLp.toLp 2 (fun i =>
      D.application.output i - householderReflector D.vector.v x hv i) := by
    ext i
    simp [appE, refE]
  have hcoord : |D.application.output i₀ - householderReflector D.vector.v x hv i₀| ≤
      ‖appE - refE‖ := by
    calc
      |D.application.output i₀ - householderReflector D.vector.v x hv i₀| ≤
          ‖WithLp.toLp 2 (fun i =>
            D.application.output i - householderReflector D.vector.v x hv i)‖ :=
        euclideanCoord_abs_le_norm
          (fun i => D.application.output i - householderReflector D.vector.v x hv i) i₀
      _ = ‖appE - refE‖ := by rw [← happDiff]
  have hpivotNorm : ‖pivotE‖ =
      |D.application.output i₀ - householderReflector D.vector.v x hv i₀| := by
    simpa [pivotE, i₀] using
      (euclideanNorm_singleSupport hn
        (D.application.output i₀ - householderReflector D.vector.v x hv i₀))
  have hpivot : ‖pivotE‖ ≤ 55 * (n : ℝ) * u * ‖xE‖ := by
    rw [hpivotNorm]
    exact hcoord.trans happly
  have hdecomp : outE - refE = pivotE - tailE := by
    ext i
    change D.output i - householderReflector D.vector.v x hv i =
      (if i = i₀ then D.application.output i₀ - householderReflector D.vector.v x hv i₀ else 0) -
        (if i = i₀ then 0 else householderReflector D.vector.v x hv i)
    rw [D.output_eq i]
    by_cases hi : i = ⟨0, hn⟩ <;> simp [i₀, hi]
  calc
    ‖outE - refE‖ = ‖pivotE - tailE‖ := by rw [hdecomp]
    _ ≤ ‖pivotE‖ + ‖tailE‖ := norm_sub_le _ _
    _ ≤ 55 * (n : ℝ) * u * ‖xE‖ + 45 * (n : ℝ) * u * ‖xE‖ :=
      add_le_add hpivot htail
    _ = 100 * (n : ℝ) * u * ‖xE‖ := by ring

/-- Split a full coordinate vector into the `k` untouched prefix and its active suffix. -/
def qrActiveSplitEquiv {m k : ℕ} (hkm : k ≤ m) : Fin (k + (m - k)) ≃ Fin m :=
  Fin.castOrderIso (Nat.add_sub_of_le hkm)

def qrActivePrefixIndex {m k : ℕ} (hkm : k ≤ m) (i : Fin k) : Fin m :=
  ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩

def qrActiveSuffixIndex {m k : ℕ} (hkm : k ≤ m) (i : Fin (m - k)) : Fin m :=
  ⟨k + i.val, by omega⟩

def qrActiveSegment {m k : ℕ} (hkm : k ≤ m) (x : Fin m → ℝ) : Fin (m - k) → ℝ :=
  fun i => x (qrActiveSuffixIndex hkm i)

def qrActiveReplace {m k : ℕ} (hkm : k ≤ m) (x : Fin m → ℝ)
    (tail : Fin (m - k) → ℝ) : Fin m → ℝ :=
  fun i => if hi : i.val < k then x ⟨i.val, by omega⟩ else tail ⟨i.val - k, by omega⟩

def qrActiveExtend {m k : ℕ} (hkm : k ≤ m) (tail : Fin (m - k) → ℝ) : Fin m → ℝ :=
  qrActiveReplace hkm (fun _ => 0) tail

/-- The full-coordinate sum is the sum over its untouched prefix and active suffix. -/
private theorem qrActive_sum_decomp {m k : ℕ} (hkm : k ≤ m) (f : Fin m → ℝ) :
    (∑ i : Fin m, f i) =
      (∑ i : Fin k, f (qrActivePrefixIndex hkm i)) +
        ∑ i : Fin (m - k), f (qrActiveSuffixIndex hkm i) := by
  let e := qrActiveSplitEquiv hkm
  calc
    (∑ i : Fin m, f i) = ∑ i : Fin (k + (m - k)), f (e i) := by
      symm
      exact Equiv.sum_comp e f
    _ = (∑ i : Fin k, f (qrActivePrefixIndex hkm i)) +
        ∑ i : Fin (m - k), f (qrActiveSuffixIndex hkm i) := by
      rw [Fin.sum_univ_add]
      congr 1

private theorem qrActiveReplace_prefix {m k : ℕ} (hkm : k ≤ m) (x : Fin m → ℝ)
    (tail : Fin (m - k) → ℝ) (i : Fin k) :
    qrActiveReplace hkm x tail (qrActivePrefixIndex hkm i) = x (qrActivePrefixIndex hkm i) := by
  simp [qrActiveReplace, qrActivePrefixIndex]

private theorem qrActiveReplace_suffix {m k : ℕ} (hkm : k ≤ m) (x : Fin m → ℝ)
    (tail : Fin (m - k) → ℝ) (i : Fin (m - k)) :
    qrActiveReplace hkm x tail (qrActiveSuffixIndex hkm i) = tail i := by
  simp [qrActiveReplace, qrActiveSuffixIndex]
private theorem qrActiveSegment_drop {m k : ℕ} (hkm1 : k + 1 ≤ m) (x : Fin m → ℝ) :
    qrActiveSegment hkm1 x = fun i =>
      qrActiveSegment (Nat.le_trans (Nat.le_succ k) hkm1) x ⟨i.val + 1, by omega⟩ := by
  funext i
  let i' : Fin (m - k) := ⟨i.val + 1, by omega⟩
  have hindex : qrActiveSuffixIndex hkm1 i =
      qrActiveSuffixIndex (Nat.le_trans (Nat.le_succ k) hkm1) i' := by
    apply Fin.ext
    simp [qrActiveSuffixIndex, i']
    omega
  simp [qrActiveSegment, hindex, i']

private theorem qrActiveSegment_afterReplace {m k : ℕ} (hkm1 : k + 1 ≤ m)
    (x : Fin m → ℝ) (tail : Fin (m - k) → ℝ) :
    qrActiveSegment hkm1 (qrActiveReplace (Nat.le_trans (Nat.le_succ k) hkm1) x tail) =
      fun i => tail ⟨i.val + 1, by omega⟩ := by
  funext i
  let i' : Fin (m - k) := ⟨i.val + 1, by omega⟩
  have hindex : qrActiveSuffixIndex hkm1 i =
      qrActiveSuffixIndex (Nat.le_trans (Nat.le_succ k) hkm1) i' := by
    apply Fin.ext
    simp [qrActiveSuffixIndex, i']
    omega
  change qrActiveReplace (Nat.le_trans (Nat.le_succ k) hkm1) x tail
      (qrActiveSuffixIndex hkm1 i) = tail ⟨i.val + 1, by omega⟩
  rw [hindex, qrActiveReplace_suffix]

private theorem roundedHouseholderPivotZeroingTrace_tail_output {n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl} {x : Fin n → ℝ} {hn : 0 < n}
    (D : RoundedHouseholderPivotZeroingTrace model x hn) (i : Fin n)
    (hi : i.val ≠ 0) : D.output i = 0 := by
  have hne : i ≠ ⟨0, hn⟩ := by
    intro h
    have hval := congrArg Fin.val h
    simp at hval
    omega
  rw [D.output_eq i]
  simp [hne]

private theorem qrActiveExtend_prefix {m k : ℕ} (hkm : k ≤ m)
    (tail : Fin (m - k) → ℝ) (i : Fin k) :
    qrActiveExtend hkm tail (qrActivePrefixIndex hkm i) = 0 := by
  simp [qrActiveExtend, qrActiveReplace_prefix]

private theorem qrActiveExtend_suffix {m k : ℕ} (hkm : k ≤ m)
    (tail : Fin (m - k) → ℝ) (i : Fin (m - k)) :
    qrActiveExtend hkm tail (qrActiveSuffixIndex hkm i) = tail i := by
  simp [qrActiveExtend, qrActiveReplace_suffix]

private theorem qrActiveReplace_difference {m k : ℕ} (hkm : k ≤ m) (x : Fin m → ℝ)
    (tail₁ tail₂ : Fin (m - k) → ℝ) :
    qrActiveReplace hkm x tail₁ - qrActiveReplace hkm x tail₂ =
      qrActiveExtend hkm (tail₁ - tail₂) := by
  funext i
  by_cases hi : i.val < k
  · simp [qrActiveReplace, qrActiveExtend, hi]
  · simp [qrActiveReplace, qrActiveExtend, hi]

private theorem qrActiveExtend_norm {m k : ℕ} (hkm : k ≤ m)
    (tail : Fin (m - k) → ℝ) :
    ‖WithLp.toLp 2 (qrActiveExtend hkm tail)‖ = ‖WithLp.toLp 2 tail‖ := by
  have hsum := qrActive_sum_decomp hkm (fun i : Fin m => (qrActiveExtend hkm tail i) ^ 2)
  have hprefix : (∑ i : Fin k, (qrActiveExtend hkm tail (qrActivePrefixIndex hkm i)) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [qrActiveExtend_prefix]
  have htail : (∑ i : Fin (m - k), (qrActiveExtend hkm tail (qrActiveSuffixIndex hkm i)) ^ 2) =
      ∑ i : Fin (m - k), tail i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [qrActiveExtend_suffix]
  have hcoord : (∑ i : Fin m, (qrActiveExtend hkm tail i) ^ 2) =
      ∑ i : Fin (m - k), tail i ^ 2 := by
    simpa [hprefix, htail] using hsum
  have hsq : ‖WithLp.toLp 2 (qrActiveExtend hkm tail)‖ ^ 2 = ‖WithLp.toLp 2 tail‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact hcoord
  nlinarith [hsq, norm_nonneg (WithLp.toLp 2 (qrActiveExtend hkm tail)),
    norm_nonneg (WithLp.toLp 2 tail)]

private theorem qrActiveSegment_norm_le {m k : ℕ} (hkm : k ≤ m) (x : Fin m → ℝ) :
    ‖WithLp.toLp 2 (qrActiveSegment hkm x)‖ ≤ ‖WithLp.toLp 2 x‖ := by
  have hsum := qrActive_sum_decomp hkm (fun i : Fin m => (x i) ^ 2)
  have hprefix : 0 ≤ ∑ i : Fin k, (x (qrActivePrefixIndex hkm i)) ^ 2 := by
    apply Finset.sum_nonneg
    intro i hi
    exact sq_nonneg _
  have hcoord : (∑ i : Fin (m - k), (qrActiveSegment hkm x i) ^ 2) ≤
      ∑ i : Fin m, (x i) ^ 2 := by
    have hdecomp : (∑ i : Fin m, (x i) ^ 2) =
        (∑ i : Fin k, (x (qrActivePrefixIndex hkm i)) ^ 2) +
          ∑ i : Fin (m - k), (qrActiveSegment hkm x i) ^ 2 := by
      simpa [qrActiveSegment] using hsum
    rw [hdecomp]
    linarith
  have hsq : ‖WithLp.toLp 2 (qrActiveSegment hkm x)‖ ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact hcoord
  nlinarith [hsq, norm_nonneg (WithLp.toLp 2 (qrActiveSegment hkm x)),
    norm_nonneg (WithLp.toLp 2 x)]

private theorem qrActiveReplace_difference_norm {m k : ℕ} (hkm : k ≤ m) (x : Fin m → ℝ)
    (tail₁ tail₂ : Fin (m - k) → ℝ) :
    ‖WithLp.toLp 2 (qrActiveReplace hkm x tail₁) -
        WithLp.toLp 2 (qrActiveReplace hkm x tail₂)‖ =
      ‖WithLp.toLp 2 (tail₁ - tail₂)‖ := by
  have hvec : WithLp.toLp 2 (qrActiveReplace hkm x tail₁) -
      WithLp.toLp 2 (qrActiveReplace hkm x tail₂) =
      WithLp.toLp 2 (qrActiveExtend hkm (tail₁ - tail₂)) := by
    ext i
    by_cases hi : i.val < k
    · simp [qrActiveReplace, qrActiveExtend, hi]
    · simp [qrActiveReplace, qrActiveExtend, hi]
  rw [hvec, qrActiveExtend_norm]

private theorem qrActiveScaled_error_bound {m k : ℕ} (hkm : k ≤ m) {u C : ℝ}
    (hu : 0 ≤ u) (hC : 0 ≤ C) (x : Fin m → ℝ) (e : Fin (m - k) → ℝ)
    (hlocal : ‖WithLp.toLp 2 e‖ ≤ C * ((m - k : ℕ) : ℝ) * u *
      ‖WithLp.toLp 2 (qrActiveSegment hkm x)‖) :
    ‖WithLp.toLp 2 e‖ ≤ C * (m : ℝ) * u * ‖WithLp.toLp 2 x‖ := by
  have hdim : ((m - k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.sub_le m k)
  have hpn : 0 ≤ ((m - k : ℕ) : ℝ) := by exact Nat.cast_nonneg _
  have hcoeff : 0 ≤ C * ((m - k : ℕ) : ℝ) * u := mul_nonneg (mul_nonneg hC hpn) hu
  have hcoeffle : C * ((m - k : ℕ) : ℝ) * u ≤ C * (m : ℝ) * u := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdim hC) hu
  calc
    ‖WithLp.toLp 2 e‖ ≤ C * ((m - k : ℕ) : ℝ) * u *
        ‖WithLp.toLp 2 (qrActiveSegment hkm x)‖ := hlocal
    _ ≤ C * ((m - k : ℕ) : ℝ) * u * ‖WithLp.toLp 2 x‖ :=
      mul_le_mul_of_nonneg_left (qrActiveSegment_norm_le hkm x) hcoeff
    _ ≤ C * (m : ℝ) * u * ‖WithLp.toLp 2 x‖ :=
      mul_le_mul_of_nonneg_right hcoeffle (norm_nonneg (WithLp.toLp 2 x))

private theorem qrActiveExtend_sq_sum {m k : ℕ} (hkm : k ≤ m) (tail : Fin (m - k) → ℝ) :
    (∑ i : Fin m, (qrActiveExtend hkm tail i) ^ 2) = ∑ i : Fin (m - k), tail i ^ 2 := by
  have hsum := qrActive_sum_decomp hkm (fun i : Fin m => (qrActiveExtend hkm tail i) ^ 2)
  have hprefix : (∑ i : Fin k, (qrActiveExtend hkm tail (qrActivePrefixIndex hkm i)) ^ 2) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [qrActiveExtend_prefix]
  have htail : (∑ i : Fin (m - k), (qrActiveExtend hkm tail (qrActiveSuffixIndex hkm i)) ^ 2) =
      ∑ i : Fin (m - k), tail i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [qrActiveExtend_suffix]
  simpa [hprefix, htail] using hsum

private theorem qrActiveExtend_dot_sum {m k : ℕ} (hkm : k ≤ m)
    (v : Fin (m - k) → ℝ) (x : Fin m → ℝ) :
    (∑ i : Fin m, qrActiveExtend hkm v i * x i) =
      ∑ i : Fin (m - k), v i * qrActiveSegment hkm x i := by
  have hsum := qrActive_sum_decomp hkm (fun i : Fin m => qrActiveExtend hkm v i * x i)
  have hprefix : (∑ i : Fin k, qrActiveExtend hkm v (qrActivePrefixIndex hkm i) *
      x (qrActivePrefixIndex hkm i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [qrActiveExtend_prefix]
  have htail : (∑ i : Fin (m - k), qrActiveExtend hkm v (qrActiveSuffixIndex hkm i) *
      x (qrActiveSuffixIndex hkm i)) =
      ∑ i : Fin (m - k), v i * qrActiveSegment hkm x i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [qrActiveExtend_suffix]
    rfl
  simpa [hprefix, htail] using hsum

private theorem qrActiveExtend_ne_zero {m k : ℕ} (hkm : k ≤ m)
    {v : Fin (m - k) → ℝ} (hv : v ≠ 0) : qrActiveExtend hkm v ≠ 0 := by
  intro hzero
  apply hv
  funext i
  have h := congrFun hzero (qrActiveSuffixIndex hkm i)
  simpa [qrActiveExtend_suffix] using h

private theorem qrActiveReflector_replace {m k : ℕ} (hkm : k ≤ m)
    (v : Fin (m - k) → ℝ) (hv : v ≠ 0) (x : Fin m → ℝ) :
    qrActiveReplace hkm x (householderReflector v (qrActiveSegment hkm x) hv) =
      householderReflector (qrActiveExtend hkm v) x (qrActiveExtend_ne_zero hkm hv) := by
  funext i
  by_cases hi : i.val < k
  · have hindex : qrActivePrefixIndex hkm ⟨i.val, hi⟩ = i := by
      apply Fin.ext
      rfl
    rw [← hindex, qrActiveReplace_prefix]
    simp [householderReflector, qrActiveExtend_prefix]
  · let j : Fin (m - k) := ⟨i.val - k, by omega⟩
    have hindex : qrActiveSuffixIndex hkm j = i := by
      apply Fin.ext
      simp [qrActiveSuffixIndex, j]
      omega
    rw [← hindex, qrActiveReplace_suffix]
    simp [householderReflector, qrActiveSegment, qrActiveExtend_dot_sum,
      qrActiveExtend_sq_sum, qrActiveExtend_suffix]

theorem qrActiveLE {m n : ℕ} (hmn : n ≤ m) (k : Fin n) : k.val ≤ m :=
  Nat.le_trans (Nat.le_of_lt k.isLt) hmn

theorem qrActivePositive {m n : ℕ} (hmn : n ≤ m) (k : Fin n) : 0 < m - k.val :=
  Nat.sub_pos_of_lt (lt_of_lt_of_le k.isLt hmn)

def qrActiveColumnStage {m n : ℕ} (hmn : n ≤ m)
    (A : Fin (n + 1) → Matrix (Fin m) (Fin n) ℝ) (k : Fin n) : Fin (m - k.val) → ℝ :=
  qrActiveSegment (qrActiveLE hmn k) (fun i => A k.castSucc i k)

def qrActiveRhsStage {m n : ℕ} (hmn : n ≤ m)
    (c : Fin (n + 1) → Fin m → ℝ) (k : Fin n) : Fin (m - k.val) → ℝ :=
  qrActiveSegment (qrActiveLE hmn k) (c k.castSucc)

/-- A successful Householder QR run records its active-block operations and exact overwrite at
each pivot. All nonpivot columns and the right-hand side reuse the same rounded normal. -/
structure RoundedHouseholderQRTrace {m n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    (model : OperationRoundingModel F Nmin Nmax u fl)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (hmn : n ≤ m) where
  matrixState : Fin (n + 1) → Matrix (Fin m) (Fin n) ℝ
  rhsState : Fin (n + 1) → Fin m → ℝ
  matrixInitial : matrixState ⟨0, Nat.succ_pos n⟩ = A
  rhsInitial : rhsState ⟨0, Nat.succ_pos n⟩ = b
  normal : ∀ k : Fin n, Option (RoundedHouseholderVectorTrace model
    (qrActiveColumnStage hmn matrixState k) (qrActivePositive hmn k))
  normalNone_iff : ∀ k, normal k = none ↔ qrActiveColumnStage hmn matrixState k = 0
  pivot : ∀ k V, normal k = some V → RoundedHouseholderPivotZeroingTrace model
    (qrActiveColumnStage hmn matrixState k) (qrActivePositive hmn k)
  pivotVector_eq : ∀ k V (hmode : normal k = some V), (pivot k V hmode).vector = V
  columnApplication : ∀ k V (hmode : normal k = some V) (j : Fin n), k < j →
    RoundedHouseholderApplyTrace model V.v (qrActiveSegment (qrActiveLE hmn k)
      (fun i => matrixState k.castSucc i j))
  rhsApplication : ∀ k V (hmode : normal k = some V),
    RoundedHouseholderApplyTrace model V.v (qrActiveRhsStage hmn rhsState k)
  zeroStep : ∀ k, normal k = none →
    matrixState k.succ = matrixState k.castSucc ∧ rhsState k.succ = rhsState k.castSucc
  nonzeroStep : ∀ k V (hmode : normal k = some V),
    matrixState k.succ = (fun i j =>
      if hjk : j < k then matrixState k.castSucc i j else
      if hEq : j = k then qrActiveReplace (qrActiveLE hmn k)
        (fun r => matrixState k.castSucc r j) (pivot k V hmode).output i else
      qrActiveReplace (qrActiveLE hmn k) (fun r => matrixState k.castSucc r j)
        (columnApplication k V hmode j (by omega)).output i) ∧
    rhsState k.succ = qrActiveReplace (qrActiveLE hmn k) (rhsState k.castSucc)
      (rhsApplication k V hmode).output


private theorem roundedHouseholderQRTrace_previousActiveColumns_zero {m n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {hmn : n ≤ m}
    (T : RoundedHouseholderQRTrace model A b hmn) (k : Fin n) (j : Fin n) (hjk : j < k) :
    qrActiveSegment (qrActiveLE hmn k) (fun i => T.matrixState k.castSucc i j) = 0 := by
  classical
  have hStage : ∀ r (hrn : r ≤ n) (hrm : r ≤ m) (j : Fin n), j.val < r →
      qrActiveSegment hrm (fun i => T.matrixState ⟨r, Nat.lt_succ_of_le hrn⟩ i j) = 0 := by
    intro r
    induction r with
    | zero =>
        intro hrn hrm j hj
        omega
    | succ r ih =>
        intro hrn hrm j hj
        let k : Fin n := ⟨r, by omega⟩
        have hbeforeStage : (⟨r, by omega⟩ : Fin (n + 1)) = k.castSucc := by
          apply Fin.ext
          rfl
        have hafterStage : (⟨r + 1, by omega⟩ : Fin (n + 1)) = k.succ := by
          apply Fin.ext
          rfl
        have hbefore : r ≤ m := by omega
        by_cases hjr : j.val < r
        · have hprev := ih (by omega) hbefore j hjr
          rw [hbeforeStage] at hprev
          have hcol : (fun i : Fin m => T.matrixState k.succ i j) =
              (fun i => T.matrixState k.castSucc i j) := by
            cases hmode : T.normal k with
            | none =>
                exact congrArg (fun M => fun i => M i j) (T.zeroStep k hmode).1
            | some V =>
                have hjk : j < k := Fin.mk_lt_mk.mpr (by simpa [k] using hjr)
                funext i
                rw [(T.nonzeroStep k V hmode).1]
                simp [hjk]
          have hseg : qrActiveSegment hrm (fun i => T.matrixState k.succ i j) = 0 := by
            rw [hcol]
            rw [qrActiveSegment_drop hrm (fun i => T.matrixState k.castSucc i j)]
            funext i
            exact congrFun hprev ⟨i.val + 1, by omega⟩
          simpa [hafterStage] using hseg
        · have hjval : j.val = r := by omega
          have hjk : j = k := by
            apply Fin.ext
            simpa [k] using hjval
          have hseg : qrActiveSegment hrm (fun i => T.matrixState k.succ i k) = 0 := by
            cases hmode : T.normal k with
            | none =>
                have hinput := (T.normalNone_iff k).mp hmode
                have hcol : (fun i : Fin m => T.matrixState k.succ i k) =
                    (fun i => T.matrixState k.castSucc i k) :=
                  congrArg (fun M => fun i => M i k) (T.zeroStep k hmode).1
                have hprev : qrActiveSegment (Nat.le_trans (Nat.le_succ r) hrm)
                    (fun i => T.matrixState k.castSucc i k) = 0 := by
                  simpa [qrActiveColumnStage] using hinput
                rw [hcol]
                rw [qrActiveSegment_drop hrm (fun i => T.matrixState k.castSucc i k)]
                funext i
                exact congrFun hprev ⟨i.val + 1, by omega⟩
            | some V =>
                let D := T.pivot k V hmode
                have hcol : (fun i : Fin m => T.matrixState k.succ i k) =
                    qrActiveReplace (qrActiveLE hmn k) (fun i => T.matrixState k.castSucc i k) D.output := by
                  funext i
                  rw [(T.nonzeroStep k V hmode).1]
                  simp [D]
                rw [hcol]
                rw [qrActiveSegment_afterReplace hrm (fun i => T.matrixState k.castSucc i k) D.output]
                funext i
                let ri : Fin (m - r) := ⟨i.val + 1, by omega⟩
                have hri : ri.val ≠ 0 := by dsimp [ri]; omega
                exact roundedHouseholderPivotZeroingTrace_tail_output D ri hri
          have hsegj : qrActiveSegment hrm (fun i => T.matrixState k.succ i j) = 0 := by
            simpa [hjk] using hseg
          simpa [hafterStage] using hsegj
  have h := hStage k.val (Nat.le_of_lt k.isLt) (qrActiveLE hmn k) j
    (Fin.mk_lt_mk.mp hjk)
  have hstage : (⟨k.val, Nat.lt_succ_of_le (Nat.le_of_lt k.isLt)⟩ : Fin (n + 1)) = k.castSucc := by
    apply Fin.ext
    rfl
  simpa [hstage] using h
private theorem roundedHouseholderQRTrace_stageTail_zero {m n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {hmn : n ≤ m}
    (T : RoundedHouseholderQRTrace model A b hmn) (r : ℕ) (hrn : r ≤ n) (hrm : r ≤ m)
    (j : Fin n) (hjr : j.val < r) (i : Fin m) (hji : j.val < i.val) :
    T.matrixState ⟨r, Nat.lt_succ_of_le hrn⟩ i j = 0 := by
  classical
  induction r with
  | zero =>
      omega
  | succ r ih =>
      by_cases hjr0 : j.val < r
      · let k : Fin n := ⟨r, by omega⟩
        have hbeforeStage : (⟨r, by omega⟩ : Fin (n + 1)) = k.castSucc := by
          apply Fin.ext
          rfl
        have hafterStage : (⟨r + 1, Nat.lt_succ_of_le hrn⟩ : Fin (n + 1)) = k.succ := by
          apply Fin.ext
          rfl
        have hbefore : r ≤ m := by omega
        have hprev := ih (Nat.le_of_succ_le hrn) hbefore hjr0
        rw [hbeforeStage] at hprev
        cases hmode : T.normal k with
        | none =>
            rw [hafterStage, (T.zeroStep k hmode).1]
            exact hprev
        | some V =>
            have hprevious : j < k := Fin.mk_lt_mk.mpr (by simpa [k] using hjr0)
            rw [hafterStage, (T.nonzeroStep k V hmode).1]
            simpa [hprevious] using hprev
      · have hjval : j.val = r := by omega
        let k : Fin n := ⟨r, by omega⟩
        have hcurrent : j = k := by
          apply Fin.ext
          simpa [k] using hjval
        have hafterStage : (⟨r + 1, Nat.lt_succ_of_le hrn⟩ : Fin (n + 1)) = k.succ := by
          apply Fin.ext
          rfl
        let ri : Fin (m - k.val) := ⟨i.val - k.val, by omega⟩
        have hri : ri.val ≠ 0 := by dsimp [ri]; omega
        have hindex : qrActiveSuffixIndex (qrActiveLE hmn k) ri = i := by
          apply Fin.ext
          simp [qrActiveSuffixIndex, ri, k]
          omega
        cases hmode : T.normal k with
        | none =>
            have hinput := (T.normalNone_iff k).mp hmode
            have hrow : T.matrixState k.castSucc i k = 0 := by
              have hseg := congrFun hinput ri
              change T.matrixState k.castSucc (qrActiveSuffixIndex (qrActiveLE hmn k) ri) k = 0 at hseg
              rw [hindex] at hseg
              exact hseg
            rw [hafterStage, (T.zeroStep k hmode).1, hcurrent]
            exact hrow
        | some V =>
            let D := T.pivot k V hmode
            have hrow : T.matrixState k.succ i k = D.output ri := by
              rw [(T.nonzeroStep k V hmode).1]
              have hrowIndex : ¬ i.val < k.val := by omega
              simp [D, hrowIndex, ri, qrActiveReplace]
            rw [hafterStage, hcurrent, hrow]
            exact roundedHouseholderPivotZeroingTrace_tail_output D ri hri
private theorem roundedHouseholderQRTrace_finalBelowZero {m n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {hmn : n ≤ m}
    (T : RoundedHouseholderQRTrace model A b hmn) (i : Fin m) (j : Fin n)
    (hji : j.val < i.val) : T.matrixState (Fin.last n) i j = 0 := by
  have h := roundedHouseholderQRTrace_stageTail_zero T n (le_refl n) hmn j j.isLt i hji
  have hstage : (⟨n, Nat.lt_succ_of_le (le_refl n)⟩ : Fin (n + 1)) = Fin.last n := by
    apply Fin.ext
    rfl
  simpa [hstage] using h
/-- The exact full-space reflector obtained by extending the active normal by a zero prefix. -/
noncomputable def roundedHouseholderQRReflector {m n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ}
    {fl : ℝ → ℝ} {model : OperationRoundingModel F Nmin Nmax u fl}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {hmn : n ≤ m}
    (T : RoundedHouseholderQRTrace model A b hmn) :
    Fin n → EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) := fun k =>
  (T.normal k).elim (LinearIsometryEquiv.refl ℝ _)
    (fun V => if hv : qrActiveExtend (qrActiveLE hmn k) V.v ≠ 0 then
      householderReflectorLinearIsometry (qrActiveExtend (qrActiveLE hmn k) V.v) hv
      else LinearIsometryEquiv.refl ℝ _)
/-- Natural-indexed finite reflector product; unused indices select the identity map. -/
noncomputable def roundedHouseholderQRReflectorSequence {m n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {hmn : n ≤ m}
    (T : RoundedHouseholderQRTrace model A b hmn) :
    ℕ → EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) := fun k =>
  if hk : k < n then roundedHouseholderQRReflector T ⟨k, hk⟩ else LinearIsometryEquiv.refl ℝ _

/-- Matrix representation of the exact accumulated QR orthogonal map in the canonical Euclidean
basis. -/
noncomputable def roundedHouseholderQRMatrix {m n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {hmn : n ≤ m}
    (T : RoundedHouseholderQRTrace model A b hmn) : Matrix (Fin m) (Fin m) ℝ :=
  let basis := EuclideanSpace.basisFun (Fin m) ℝ
  LinearMap.toMatrix basis.toBasis basis.toBasis
    ((orthogonalInverseProduct (roundedHouseholderQRReflectorSequence T) n).toLinearEquiv.toLinearMap)

private theorem roundedHouseholderQRMatrix_mulVec {m n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {hmn : n ≤ m}
    (T : RoundedHouseholderQRTrace model A b hmn) (x : Fin m → ℝ) :
    WithLp.toLp 2 (Matrix.mulVec (roundedHouseholderQRMatrix T) x) =
      orthogonalInverseProduct (roundedHouseholderQRReflectorSequence T) n (WithLp.toLp 2 x) := by
  classical
  let basis := EuclideanSpace.basisFun (Fin m) ℝ
  let Q := orthogonalInverseProduct (roundedHouseholderQRReflectorSequence T) n
  have hlin : Matrix.toLin basis.toBasis basis.toBasis (roundedHouseholderQRMatrix T) =
      Q.toLinearEquiv.toLinearMap := by
    simp [roundedHouseholderQRMatrix, basis, Q]
  have hmap := congrArg (fun f : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) =>
      f (WithLp.toLp 2 x)) hlin
  rw [Matrix.toLin_apply] at hmap
  have hrepr : basis.toBasis.repr (WithLp.toLp 2 x) = x := by
    ext i
    simp [basis, EuclideanSpace.basisFun_repr]
  rw [hrepr] at hmap
  have hsum : (∑ j : Fin m, (Matrix.mulVec (roundedHouseholderQRMatrix T) x) j • basis j) =
      WithLp.toLp 2 (Matrix.mulVec (roundedHouseholderQRMatrix T) x) := by
    calc
      (∑ j : Fin m, (Matrix.mulVec (roundedHouseholderQRMatrix T) x) j • basis j) =
          basis.repr.symm (WithLp.toLp 2 (Matrix.mulVec (roundedHouseholderQRMatrix T) x)) := by
        simpa [basis] using basis.sum_repr_symm (WithLp.toLp 2 (Matrix.mulVec (roundedHouseholderQRMatrix T) x))
      _ = WithLp.toLp 2 (Matrix.mulVec (roundedHouseholderQRMatrix T) x) := by
        apply basis.repr.injective
        ext i
        simp [basis, EuclideanSpace.basisFun_repr]
  have hmap' : (∑ j : Fin m, (Matrix.mulVec (roundedHouseholderQRMatrix T) x) j • basis j) =
      Q.toLinearEquiv (WithLp.toLp 2 x) := by
    simpa [basis] using hmap
  rw [hsum] at hmap'
  simpa [Q] using hmap'
private theorem roundedHouseholderQRMatrix_orthogonal {m n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {hmn : n ≤ m}
    (T : RoundedHouseholderQRTrace model A b hmn) :
    Matrix.transpose (roundedHouseholderQRMatrix T) * roundedHouseholderQRMatrix T = 1 := by
  classical
  let basis := EuclideanSpace.basisFun (Fin m) ℝ
  let Q := orthogonalInverseProduct (roundedHouseholderQRReflectorSequence T) n
  have hentry : ∀ i j, roundedHouseholderQRMatrix T i j = (Q (basis j)) i := by
    intro i j
    simp [roundedHouseholderQRMatrix, basis, Q, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  calc
    (∑ k : Fin m, roundedHouseholderQRMatrix T k i * roundedHouseholderQRMatrix T k j) =
        ∑ k : Fin m, (Q (basis i)) k * (Q (basis j)) k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hentry k i, hentry k j]
    _ = ⟪Q (basis i), Q (basis j)⟫_ℝ := by
      rw [PiLp.inner_apply]
      simp [mul_comm]
    _ = ⟪basis i, basis j⟫_ℝ := Q.inner_map_map _ _
    _ = (1 : Matrix (Fin m) (Fin m) ℝ) i j := by
      simp [basis, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
        EuclideanSpace.single, Matrix.one_apply]

/-- Every matrix-column update is a full-space perturbation of the exact embedded reflector,
bounded by `100*m*u` times that column's norm. Pivot columns include the exact tail overwrite. -/
private theorem roundedHouseholderQRTrace_matrixStep_errorBound {m n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {hmn : n ≤ m}
    (T : RoundedHouseholderQRTrace model A b hmn) (hu : 0 ≤ u)
    (hmu : (m : ℝ) * u ≤ 1 / 100) (k : Fin n) (j : Fin n) :
    ‖WithLp.toLp 2 (fun i => T.matrixState k.succ i j) -
      roundedHouseholderQRReflector T k
        (WithLp.toLp 2 (fun i => T.matrixState k.castSucc i j))‖ ≤
      100 * (m : ℝ) * u * ‖WithLp.toLp 2 (fun i => T.matrixState k.castSucc i j)‖ := by
  classical
  let hkm : k.val ≤ m := qrActiveLE hmn k
  let y : Fin m → ℝ := fun i => T.matrixState k.castSucc i j
  have hscale : 0 ≤ (100 : ℝ) * (m : ℝ) * u :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg m)) hu
  have hdim : ((m - k.val : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.sub_le m k.val)
  have hmuActive : ((m - k.val : ℕ) : ℝ) * u ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_right hdim hu).trans hmu
  cases hmode : T.normal k with
  | none =>
      have hstep := (T.zeroStep k hmode).1
      have hP : roundedHouseholderQRReflector T k = LinearIsometryEquiv.refl ℝ _ := by
        simp [roundedHouseholderQRReflector, hmode]
      rw [hstep, hP]
      simpa [LinearIsometryEquiv.coe_refl] using
        mul_nonneg hscale (norm_nonneg (WithLp.toLp 2 y))
  | some V =>
      have hx : qrActiveColumnStage hmn T.matrixState k ≠ 0 := by
        intro hz
        have hnone := (T.normalNone_iff k).2 hz
        rw [hmode] at hnone
        cases hnone
      have hv : V.v ≠ 0 := roundedHouseholderVectorTrace_vector_ne_zero V hx hu hmuActive
      have hfull : qrActiveExtend hkm V.v ≠ 0 := qrActiveExtend_ne_zero hkm hv
      have hP : roundedHouseholderQRReflector T k =
          householderReflectorLinearIsometry (qrActiveExtend hkm V.v) hfull := by
        simp [roundedHouseholderQRReflector, hmode, hfull]
      have hPact : roundedHouseholderQRReflector T k (WithLp.toLp 2 y) =
          WithLp.toLp 2 (qrActiveReplace hkm y
            (householderReflector V.v (qrActiveSegment hkm y) hv)) := by
        rw [hP]
        change WithLp.toLp 2 (householderReflector (qrActiveExtend hkm V.v) y hfull) = _
        rw [← qrActiveReflector_replace hkm V.v hv y]
      have hstepA := (T.nonzeroStep k V hmode).1
      by_cases hjk : j < k
      · have htailzero : qrActiveSegment hkm y = 0 := by
          simpa [hkm, y] using roundedHouseholderQRTrace_previousActiveColumns_zero T k j hjk
        have hdot : (∑ i : Fin m, qrActiveExtend hkm V.v i * y i) = 0 := by
          rw [qrActiveExtend_dot_sum, htailzero]
          simp
        have hfix : householderReflector (qrActiveExtend hkm V.v) y hfull = y := by
          funext i
          simp [householderReflector, hdot]
        have hstage : (fun i => T.matrixState k.succ i j) = y := by
          funext i
          rw [hstepA]
          simp [hjk, y]
        have hPfix : roundedHouseholderQRReflector T k (WithLp.toLp 2 y) =
            WithLp.toLp 2 y := by
          rw [hP]
          change WithLp.toLp 2 (householderReflector (qrActiveExtend hkm V.v) y hfull) = _
          rw [hfix]
        rw [hstage, hPfix]
        simp only [sub_self, norm_zero]
        exact mul_nonneg hscale (norm_nonneg (WithLp.toLp 2 y))
      · by_cases heq : j = k
        · subst j
          let D := T.pivot k V hmode
          have hvec : D.vector = V := by simpa [D] using T.pivotVector_eq k V hmode
          have hvecv : D.vector.v = V.v := congrArg (fun W => W.v) hvec
          have hvD : D.vector.v ≠ 0 := by rw [hvec]; exact hv
          have hactive : qrActiveSegment hkm y = qrActiveColumnStage hmn T.matrixState k := by
            funext r
            simp [y, qrActiveColumnStage, qrActiveSegment, hkm]
          let exactTail := householderReflector D.vector.v (qrActiveSegment hkm y) hvD
          have htailEq : exactTail = householderReflector V.v (qrActiveSegment hkm y) hv := by
            funext r
            simp [exactTail, householderReflector, hvecv]
          have hstage : (fun i => T.matrixState k.succ i k) = qrActiveReplace hkm y D.output := by
            funext i
            rw [hstepA]
            simp [D, y]
          have hlocalRaw : ‖WithLp.toLp 2 D.output - WithLp.toLp 2 exactTail‖ ≤
              100 * ((m - k.val : ℕ) : ℝ) * u * ‖WithLp.toLp 2 (qrActiveSegment hkm y)‖ := by
            simpa [exactTail, hactive] using
              (roundedHouseholderPivotZeroing_errorBound D hx hvD hu hmuActive)
          have hsub : WithLp.toLp 2 D.output - WithLp.toLp 2 exactTail =
              WithLp.toLp 2 (D.output - exactTail) := by
            ext i
            simp
          have hlocal : ‖WithLp.toLp 2 (D.output - exactTail)‖ ≤
              100 * ((m - k.val : ℕ) : ℝ) * u * ‖WithLp.toLp 2 (qrActiveSegment hkm y)‖ := by
            rw [← hsub]
            exact hlocalRaw
          calc
            ‖WithLp.toLp 2 (fun i => T.matrixState k.succ i k) -
                roundedHouseholderQRReflector T k (WithLp.toLp 2 y)‖ =
              ‖WithLp.toLp 2 (qrActiveReplace hkm y D.output) -
                WithLp.toLp 2 (qrActiveReplace hkm y exactTail)‖ := by rw [hstage, hPact, ← htailEq]
            _ = ‖WithLp.toLp 2 (D.output - exactTail)‖ :=
              qrActiveReplace_difference_norm hkm y D.output exactTail
            _ ≤ 100 * (m : ℝ) * u * ‖WithLp.toLp 2 y‖ :=
              qrActiveScaled_error_bound hkm hu (by norm_num) y (D.output - exactTail) hlocal
        · have hnot : ¬ j < k := by omega
          have hkj : k < j := by omega
          let App := T.columnApplication k V hmode j hkj
          let exactTail := householderReflector V.v (qrActiveSegment hkm y) hv
          have hstage : (fun i => T.matrixState k.succ i j) =
              qrActiveReplace hkm y App.output := by
            funext i
            rw [hstepA]
            simp [hnot, heq, App, y]
          have hmuApply : ((m - k.val : ℕ) : ℝ) * u ≤ 1 / 20 :=
            hmuActive.trans (by norm_num)
          have hlocalRaw : ‖WithLp.toLp 2 App.output - WithLp.toLp 2 exactTail‖ ≤
              55 * ((m - k.val : ℕ) : ℝ) * u * ‖WithLp.toLp 2 (qrActiveSegment hkm y)‖ := by
            simpa [exactTail, App] using
              (roundedHouseholderApplyTrace_errorBound App hv (qrActivePositive hmn k) hu hmuApply)
          have hsub : WithLp.toLp 2 App.output - WithLp.toLp 2 exactTail =
              WithLp.toLp 2 (App.output - exactTail) := by
            ext i
            simp
          have hlocal55 : ‖WithLp.toLp 2 (App.output - exactTail)‖ ≤
              55 * ((m - k.val : ℕ) : ℝ) * u * ‖WithLp.toLp 2 (qrActiveSegment hkm y)‖ := by
            rw [← hsub]
            exact hlocalRaw
          have hpn : 0 ≤ ((m - k.val : ℕ) : ℝ) := by exact Nat.cast_nonneg _
          have hfactor : 55 * ((m - k.val : ℕ) : ℝ) * u ≤
              100 * ((m - k.val : ℕ) : ℝ) * u := by nlinarith [hpn, hu]
          have hlocal100 : ‖WithLp.toLp 2 (App.output - exactTail)‖ ≤
              100 * ((m - k.val : ℕ) : ℝ) * u * ‖WithLp.toLp 2 (qrActiveSegment hkm y)‖ := by
            calc
              ‖WithLp.toLp 2 (App.output - exactTail)‖ ≤
                  55 * ((m - k.val : ℕ) : ℝ) * u * ‖WithLp.toLp 2 (qrActiveSegment hkm y)‖ := hlocal55
              _ ≤ 100 * ((m - k.val : ℕ) : ℝ) * u * ‖WithLp.toLp 2 (qrActiveSegment hkm y)‖ :=
                mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)
          calc
            ‖WithLp.toLp 2 (fun i => T.matrixState k.succ i j) -
                roundedHouseholderQRReflector T k (WithLp.toLp 2 y)‖ =
              ‖WithLp.toLp 2 (qrActiveReplace hkm y App.output) -
                WithLp.toLp 2 (qrActiveReplace hkm y exactTail)‖ := by rw [hstage, hPact]
            _ = ‖WithLp.toLp 2 (App.output - exactTail)‖ :=
              qrActiveReplace_difference_norm hkm y App.output exactTail
            _ ≤ 100 * (m : ℝ) * u * ‖WithLp.toLp 2 y‖ :=
              qrActiveScaled_error_bound hkm hu (by norm_num) y (App.output - exactTail) hlocal100
/-- Each rounded RHS update is a full-space perturbation of the selected exact reflector, with the
active operation bound embedded into the ambient column norm. -/
private theorem roundedHouseholderQRTrace_rhsStep_errorBound {m n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {hmn : n ≤ m}
    (T : RoundedHouseholderQRTrace model A b hmn) (hu : 0 ≤ u)
    (hmu : (m : ℝ) * u ≤ 1 / 100) (k : Fin n) :
    ‖WithLp.toLp 2 (fun i => T.rhsState k.succ i) -
      roundedHouseholderQRReflector T k (WithLp.toLp 2 (T.rhsState k.castSucc))‖ ≤
      55 * (m : ℝ) * u * ‖WithLp.toLp 2 (T.rhsState k.castSucc)‖ := by
  classical
  let hkm : k.val ≤ m := qrActiveLE hmn k
  let y : Fin m → ℝ := T.rhsState k.castSucc
  have hscale : 0 ≤ (55 : ℝ) * (m : ℝ) * u :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg m)) hu
  have hdim : ((m - k.val : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.sub_le m k.val)
  have hmuActive : ((m - k.val : ℕ) : ℝ) * u ≤ 1 / 100 :=
    (mul_le_mul_of_nonneg_right hdim hu).trans hmu
  cases hmode : T.normal k with
  | none =>
      have hstep := (T.zeroStep k hmode).2
      have hP : roundedHouseholderQRReflector T k = LinearIsometryEquiv.refl ℝ _ := by
        simp [roundedHouseholderQRReflector, hmode]
      rw [hstep, hP]
      simpa [LinearIsometryEquiv.coe_refl, y] using
        (mul_nonneg hscale (norm_nonneg (WithLp.toLp 2 y)))
  | some V =>
      have hx : qrActiveColumnStage hmn T.matrixState k ≠ 0 := by
        intro hz
        have hnone := (T.normalNone_iff k).2 hz
        rw [hmode] at hnone
        cases hnone
      have hv : V.v ≠ 0 := roundedHouseholderVectorTrace_vector_ne_zero V hx hu hmuActive
      have hfull : qrActiveExtend hkm V.v ≠ 0 := qrActiveExtend_ne_zero hkm hv
      have hP : roundedHouseholderQRReflector T k =
          householderReflectorLinearIsometry (qrActiveExtend hkm V.v) hfull := by
        simp [roundedHouseholderQRReflector, hmode, hfull]
      have hPact : roundedHouseholderQRReflector T k (WithLp.toLp 2 y) =
          WithLp.toLp 2 (qrActiveReplace hkm y
            (householderReflector V.v (qrActiveSegment hkm y) hv)) := by
        rw [hP]
        change WithLp.toLp 2 (householderReflector (qrActiveExtend hkm V.v) y hfull) = _
        rw [← qrActiveReflector_replace hkm V.v hv y]
      have hstepB := (T.nonzeroStep k V hmode).2
      let App := T.rhsApplication k V hmode
      let exactTail := householderReflector V.v (qrActiveSegment hkm y) hv
      have hstage : (fun i => T.rhsState k.succ i) = qrActiveReplace hkm y App.output := by
        funext i
        rw [hstepB]
      have hmuApply : ((m - k.val : ℕ) : ℝ) * u ≤ 1 / 20 :=
        hmuActive.trans (by norm_num)
      have hlocalRaw : ‖WithLp.toLp 2 App.output - WithLp.toLp 2 exactTail‖ ≤
          55 * ((m - k.val : ℕ) : ℝ) * u * ‖WithLp.toLp 2 (qrActiveSegment hkm y)‖ := by
        simpa [App, exactTail, qrActiveRhsStage, y, hkm] using
          (roundedHouseholderApplyTrace_errorBound App hv (qrActivePositive hmn k) hu hmuApply)
      have hsub : WithLp.toLp 2 App.output - WithLp.toLp 2 exactTail =
          WithLp.toLp 2 (App.output - exactTail) := by
        ext i
        simp
      have hlocal : ‖WithLp.toLp 2 (App.output - exactTail)‖ ≤
          55 * ((m - k.val : ℕ) : ℝ) * u * ‖WithLp.toLp 2 (qrActiveSegment hkm y)‖ := by
        rw [← hsub]
        exact hlocalRaw
      calc
        ‖WithLp.toLp 2 (fun i => T.rhsState k.succ i) -
            roundedHouseholderQRReflector T k (WithLp.toLp 2 y)‖ =
          ‖WithLp.toLp 2 (qrActiveReplace hkm y App.output) -
            WithLp.toLp 2 (qrActiveReplace hkm y exactTail)‖ := by rw [hstage, hPact]
        _ = ‖WithLp.toLp 2 (App.output - exactTail)‖ :=
          qrActiveReplace_difference_norm hkm y App.output exactTail
        _ ≤ 55 * (m : ℝ) * u * ‖WithLp.toLp 2 y‖ :=
          qrActiveScaled_error_bound hkm hu (by norm_num) y (App.output - exactTail) hlocal
/-- A QR trace's state sequence inherits a global backward-error bound from its local full-space
reflector perturbations. The step sequence is indexed by the finite trace and is identity-padded. -/
private theorem roundedHouseholderQRTrace_accumulateVector {m n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {hmn : n ≤ m}
    (T : RoundedHouseholderQRTrace model A b hmn)
    (state : Fin (n + 1) → Fin m → ℝ) (initial : Fin m → ℝ) (C : ℝ)
    (hC : 0 ≤ C) (hu : 0 ≤ u)
    (hinitial : state ⟨0, Nat.succ_pos n⟩ = initial)
    (hlocal : ∀ k : Fin n,
      ‖WithLp.toLp 2 (state k.succ) -
          roundedHouseholderQRReflector T k (WithLp.toLp 2 (state k.castSucc))‖ ≤
        C * (m : ℝ) * u * ‖WithLp.toLp 2 (state k.castSucc)‖)
    (hsmall : (n : ℝ) * (C * (m : ℝ) * u) < 1) :
    ∃ δ : EuclideanSpace ℝ (Fin m),
      orthogonalInverseProduct (roundedHouseholderQRReflectorSequence T) n
        (WithLp.toLp 2 (state (Fin.last n))) = WithLp.toLp 2 initial + δ ∧
      ‖δ‖ ≤ (((n : ℝ) * (C * (m : ℝ) * u)) /
        (1 - (n : ℝ) * (C * (m : ℝ) * u))) * ‖WithLp.toLp 2 initial‖ := by
  classical
  let E : Type := EuclideanSpace ℝ (Fin m)
  let P : ℕ → E ≃ₗᵢ[ℝ] E := roundedHouseholderQRReflectorSequence T
  let idx : ℕ → Fin (n + 1) := fun k =>
    ⟨Nat.min k n, Nat.lt_succ_of_le (Nat.min_le_right k n)⟩
  let yhat : ℕ → E := fun k => WithLp.toLp 2 (state (idx k))
  let y0 : E := WithLp.toLp 2 initial
  let ε : ℝ := C * (m : ℝ) * u
  let f : ℕ → E := fun k => yhat (k + 1) - P k (yhat k)
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hidx0 : idx 0 = ⟨0, Nat.succ_pos n⟩ := by
    apply Fin.ext
    simp [idx]
  have hy0 : yhat 0 = y0 := by
    dsimp [yhat, y0]
    rw [hidx0, hinitial]
  have hstep : ∀ k < n, yhat (k + 1) = P k (yhat k) + f k := by
    intro k hk
    dsimp [f]
    abel
  have hf : ∀ k < n, ‖f k‖ ≤ ε * ‖yhat k‖ := by
    intro k hk
    let i : Fin n := ⟨k, hk⟩
    have hidxCur : idx k = i.castSucc := by
      apply Fin.ext
      simp [idx, i, Nat.min_eq_left (Nat.le_of_lt hk)]
    have hidxNext : idx (k + 1) = i.succ := by
      apply Fin.ext
      simp [idx, i, Nat.min_eq_left (Nat.succ_le_of_lt hk)]
    have hcur : yhat k = WithLp.toLp 2 (state i.castSucc) := by
      dsimp [yhat]
      rw [hidxCur]
    have hnext : yhat (k + 1) = WithLp.toLp 2 (state i.succ) := by
      dsimp [yhat]
      rw [hidxNext]
    have hP : P k = roundedHouseholderQRReflector T i := by
      simp [P, roundedHouseholderQRReflectorSequence, hk, i]
    have hbound := hlocal i
    dsimp [f]
    rw [hnext, hcur, hP]
    simpa [ε] using hbound
  have hsteps : (n : ℝ) * ε < 1 := by simpa [ε] using hsmall
  obtain ⟨δ, hacc, hδ⟩ := orthogonalStepPerturbationAccumulation
    P yhat f y0 n ε hy0 hstep hf hsteps
  have hfinal : yhat n = WithLp.toLp 2 (state (Fin.last n)) := by
    dsimp [yhat]
    rw [show idx n = Fin.last n by
      apply Fin.ext
      simp [idx]]
  refine ⟨δ, ?_, ?_⟩
  · rw [hfinal] at hacc
    simpa [P, y0] using hacc
  · simpa [ε, y0] using hδ.2

private theorem roundedHouseholderQRTrace_matrixColumnAccumulation {m n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {hmn : n ≤ m}
    (T : RoundedHouseholderQRTrace model A b hmn) (hu : 0 ≤ u)
    (hmu : (m : ℝ) * u ≤ 1 / 100)
    (hsmall : (n : ℝ) * (100 * (m : ℝ) * u) < 1) (j : Fin n) :
    ∃ δ : EuclideanSpace ℝ (Fin m),
      orthogonalInverseProduct (roundedHouseholderQRReflectorSequence T) n
        (WithLp.toLp 2 (fun i => T.matrixState (Fin.last n) i j)) =
          WithLp.toLp 2 (fun i => A i j) + δ ∧
      ‖δ‖ ≤ (((n : ℝ) * (100 * (m : ℝ) * u)) /
        (1 - (n : ℝ) * (100 * (m : ℝ) * u))) * ‖WithLp.toLp 2 (fun i => A i j)‖ := by
  let state : Fin (n + 1) → Fin m → ℝ := fun s i => T.matrixState s i j
  have hinitial : state ⟨0, Nat.succ_pos n⟩ = fun i => A i j := by
    exact congrArg (fun M => fun i => M i j) T.matrixInitial
  have hlocal : ∀ k : Fin n,
      ‖WithLp.toLp 2 (state k.succ) -
          roundedHouseholderQRReflector T k (WithLp.toLp 2 (state k.castSucc))‖ ≤
        100 * (m : ℝ) * u * ‖WithLp.toLp 2 (state k.castSucc)‖ := by
    intro k
    simpa [state] using roundedHouseholderQRTrace_matrixStep_errorBound T hu hmu k j
  simpa [state] using roundedHouseholderQRTrace_accumulateVector T state (fun i => A i j)
    100 (by norm_num) hu hinitial hlocal hsmall

private theorem roundedHouseholderQRTrace_rhsAccumulation {m n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {hmn : n ≤ m}
    (T : RoundedHouseholderQRTrace model A b hmn) (hu : 0 ≤ u)
    (hmu : (m : ℝ) * u ≤ 1 / 100)
    (hsmall : (n : ℝ) * (100 * (m : ℝ) * u) < 1) :
    ∃ δ : EuclideanSpace ℝ (Fin m),
      orthogonalInverseProduct (roundedHouseholderQRReflectorSequence T) n
        (WithLp.toLp 2 (T.rhsState (Fin.last n))) = WithLp.toLp 2 b + δ ∧
      ‖δ‖ ≤ (((n : ℝ) * (100 * (m : ℝ) * u)) /
        (1 - (n : ℝ) * (100 * (m : ℝ) * u))) * ‖WithLp.toLp 2 b‖ := by
  have hlocal : ∀ k : Fin n,
      ‖WithLp.toLp 2 (T.rhsState k.succ) -
          roundedHouseholderQRReflector T k (WithLp.toLp 2 (T.rhsState k.castSucc))‖ ≤
        100 * (m : ℝ) * u * ‖WithLp.toLp 2 (T.rhsState k.castSucc)‖ := by
    intro k
    have h55 := roundedHouseholderQRTrace_rhsStep_errorBound T hu hmu k
    have hcoeff : 55 * (m : ℝ) * u ≤ 100 * (m : ℝ) * u := by
      nlinarith [mul_nonneg (Nat.cast_nonneg m) hu]
    exact h55.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))
  exact roundedHouseholderQRTrace_accumulateVector T T.rhsState b
    100 (by norm_num) hu T.rhsInitial hlocal hsmall
private theorem roundedHouseholderQRTrace_globalFactorization {m n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {hmn : n ≤ m}
    (T : RoundedHouseholderQRTrace model A b hmn) (hu : 0 ≤ u)
    (hmu : (m : ℝ) * u ≤ 1 / 100)
    (hsmall : (n : ℝ) * (100 * (m : ℝ) * u) < 1) :
    ∃ ΔA : Matrix (Fin m) (Fin n) ℝ, ∃ R : Matrix (Fin m) (Fin n) ℝ,
      A + ΔA = roundedHouseholderQRMatrix T * R ∧
      (∀ i j, R i j = T.matrixState (Fin.last n) i j) ∧
      Matrix.transpose (roundedHouseholderQRMatrix T) * roundedHouseholderQRMatrix T = 1 ∧
      (∀ i j, j.val < i.val → R i j = 0) ∧
      ∀ j : Fin n,
        ‖WithLp.toLp 2 (fun i => ΔA i j)‖ ≤
          (((n : ℝ) * (100 * (m : ℝ) * u)) /
            (1 - (n : ℝ) * (100 * (m : ℝ) * u))) *
              ‖WithLp.toLp 2 (fun i => A i j)‖ := by
  classical
  let d : Fin n → EuclideanSpace ℝ (Fin m) := fun j =>
    Classical.choose (roundedHouseholderQRTrace_matrixColumnAccumulation T hu hmu hsmall j)
  let ΔA : Matrix (Fin m) (Fin n) ℝ := fun i j => d j i
  let R : Matrix (Fin m) (Fin n) ℝ := fun i j => T.matrixState (Fin.last n) i j
  have hd (j : Fin n) :=
    Classical.choose_spec (roundedHouseholderQRTrace_matrixColumnAccumulation T hu hmu hsmall j)
  have hcolumn (j : Fin n) :
      Matrix.mulVec (roundedHouseholderQRMatrix T) (fun i => T.matrixState (Fin.last n) i j) =
        fun i => A i j + d j i := by
    have hmul := roundedHouseholderQRMatrix_mulVec T
      (fun i => T.matrixState (Fin.last n) i j)
    have h := hmul.trans (hd j).1
    funext i
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i) h
  have hproduct (i : Fin m) (j : Fin n) :
      (roundedHouseholderQRMatrix T * R) i j =
        Matrix.mulVec (roundedHouseholderQRMatrix T) (fun k => R k j) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hfactor : A + ΔA = roundedHouseholderQRMatrix T * R := by
    ext i j
    calc
      (A + ΔA) i j = A i j + d j i := by rfl
      _ = Matrix.mulVec (roundedHouseholderQRMatrix T)
          (fun k => T.matrixState (Fin.last n) k j) i := (congrArg (fun f : Fin m → ℝ => f i) (hcolumn j)).symm
      _ = (roundedHouseholderQRMatrix T * R) i j := by
        symm
        simpa [R] using hproduct i j
  refine ⟨ΔA, R, hfactor, ?_, roundedHouseholderQRMatrix_orthogonal T, ?_, ?_⟩
  · intro i j
    rfl
  · intro i j hji
    simpa [R] using roundedHouseholderQRTrace_finalBelowZero T i j hji
  · intro j
    simpa [ΔA] using (hd j).2
/-- The Frobenius norm expressed as the square root of the sum of squared Euclidean column norms. -/
private noncomputable def roundedHouseholderQRFrobeniusNorm {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => M i j)‖ ^ 2)

private theorem roundedHouseholderQRTrace_frobeniusBound {m n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {hmn : n ≤ m}
    (T : RoundedHouseholderQRTrace model A b hmn) (hu : 0 ≤ u)
    (hmu : (m : ℝ) * u ≤ 1 / 100)
    (hsmall : (n : ℝ) * (100 * (m : ℝ) * u) < 1) :
    ∃ ΔA : Matrix (Fin m) (Fin n) ℝ, ∃ R : Matrix (Fin m) (Fin n) ℝ,
      A + ΔA = roundedHouseholderQRMatrix T * R ∧
      roundedHouseholderQRFrobeniusNorm ΔA ≤
        (((n : ℝ) * (100 * (m : ℝ) * u)) /
          (1 - (n : ℝ) * (100 * (m : ℝ) * u))) * roundedHouseholderQRFrobeniusNorm A := by
  classical
  obtain ⟨ΔA, R, hfactor, hR, horth, hbelow, hcolumn⟩ :=
    roundedHouseholderQRTrace_globalFactorization T hu hmu hsmall
  let c : ℝ := ((n : ℝ) * (100 * (m : ℝ) * u)) /
    (1 - (n : ℝ) * (100 * (m : ℝ) * u))
  have hden : 0 < 1 - (n : ℝ) * (100 * (m : ℝ) * u) := sub_pos.mpr hsmall
  have hc : 0 ≤ c := by
    dsimp [c]
    positivity
  have hsum :
      (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => ΔA i j)‖ ^ 2) ≤
        ∑ j : Fin n, (c * ‖WithLp.toLp 2 (fun i => A i j)‖) ^ 2 := by
    apply Finset.sum_le_sum
    intro j hj
    have h := hcolumn j
    have he : 0 ≤ ‖WithLp.toLp 2 (fun i => ΔA i j)‖ := norm_nonneg _
    have ha : 0 ≤ ‖WithLp.toLp 2 (fun i => A i j)‖ := norm_nonneg _
    have hca : 0 ≤ c * ‖WithLp.toLp 2 (fun i => A i j)‖ := mul_nonneg hc ha
    nlinarith [sq_nonneg (c * ‖WithLp.toLp 2 (fun i => A i j)‖ -
      ‖WithLp.toLp 2 (fun i => ΔA i j)‖)]
  have hfactorSum :
      (∑ j : Fin n, (c * ‖WithLp.toLp 2 (fun i => A i j)‖) ^ 2) =
        c ^ 2 * (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => A i j)‖ ^ 2) := by
    simp only [mul_pow]
    rw [← Finset.mul_sum]
  refine ⟨ΔA, R, hfactor, ?_⟩
  change Real.sqrt (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => ΔA i j)‖ ^ 2) ≤
    c * Real.sqrt (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => A i j)‖ ^ 2)
  calc
    Real.sqrt (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => ΔA i j)‖ ^ 2) ≤
        Real.sqrt (∑ j : Fin n, (c * ‖WithLp.toLp 2 (fun i => A i j)‖) ^ 2) :=
      Real.sqrt_le_sqrt hsum
    _ = c * Real.sqrt (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => A i j)‖ ^ 2) := by
      rw [hfactorSum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, abs_of_nonneg hc]

/-- The norm of the all-ones vector in a finite Euclidean space. -/
private theorem roundedHouseholderQR_onesNorm {n : ℕ} :
    ‖WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))‖ = Real.sqrt (n : ℝ) := by
  have hs : ‖WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))‖ ^ 2 = (n : ℝ) := by
    rw [euclideanNorm_sq_eq_sum_mul]
    simp
  calc
    ‖WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))‖ =
        Real.sqrt (‖WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))‖ ^ 2) := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    _ = Real.sqrt (n : ℝ) := by rw [hs]

/-- Cauchy--Schwarz bounds the sum of absolute coordinates by `sqrt n` times the Euclidean norm. -/
private theorem roundedHouseholderQR_sum_abs_le {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (∑ j : Fin n, |x j|) ≤ Real.sqrt (n : ℝ) * ‖x‖ := by
  calc
    (∑ j : Fin n, |x j|) = ∑ j : Fin n, |x.ofLp j * (1 : ℝ)| := by simp
    _ ≤ ‖WithLp.toLp 2 x.ofLp‖ * ‖WithLp.toLp 2 (fun _ : Fin n => (1 : ℝ))‖ :=
      euclideanAbsProductSum_le x.ofLp (fun _ => 1)
    _ = Real.sqrt (n : ℝ) * ‖x‖ := by simp [roundedHouseholderQR_onesNorm]; ring

/-- Every Euclidean column of a matrix is bounded by its induced two-norm. -/
private theorem roundedHouseholderQR_columnNorm_le_opNorm {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    ‖WithLp.toLp 2 (fun i => A i j)‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.basisFun (Fin n) ℝ j
  have he : ‖e‖ = 1 := by exact (EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one j
  have h := A.l2_opNorm_mulVec e
  have hcol : A.transpose j = (fun i => A i j) := by funext i; rfl
  simpa [e, he, EuclideanSpace.basisFun_apply, Matrix.mulVec_single_one, Matrix.col, hcol] using h

/-- An induced two-norm bound follows from uniform Euclidean column bounds. -/
private theorem roundedHouseholderQR_opNorm_le_of_columnBounds {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hcol : ∀ j : Fin n, ‖WithLp.toLp 2 (fun i => A i j)‖ ≤ C) :
    ‖A‖ ≤ Real.sqrt (n : ℝ) * C := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖WithLp.toLp 2 (Matrix.mulVec A x.ofLp)‖ ≤ (Real.sqrt (n : ℝ) * C) * ‖x‖
  have hdecomp : WithLp.toLp 2 (Matrix.mulVec A x.ofLp) =
      ∑ j : Fin n, x j • WithLp.toLp 2 (fun i => A i j) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j hj
    change A i j * x.ofLp j = x.ofLp j * A i j
    ring
  rw [hdecomp]
  calc
    ‖∑ j : Fin n, x j • WithLp.toLp 2 (fun i => A i j)‖ ≤
        ∑ j : Fin n, ‖x j • WithLp.toLp 2 (fun i => A i j)‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, |x j| * ‖WithLp.toLp 2 (fun i => A i j)‖ := by
      simp [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin n, |x j| * C :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hcol j) (abs_nonneg _)
    _ = (∑ j : Fin n, |x j|) * C := by rw [Finset.sum_mul]
    _ ≤ (Real.sqrt (n : ℝ) * ‖x‖) * C :=
      mul_le_mul_of_nonneg_right (roundedHouseholderQR_sum_abs_le x) hC
    _ = (Real.sqrt (n : ℝ) * C) * ‖x‖ := by ring

/-- A columnwise relative bound yields the corresponding Frobenius-norm bound. -/
private theorem roundedHouseholderQR_frobenius_le_of_columnBounds {m n : ℕ}
    (D A : Matrix (Fin m) (Fin n) ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hcol : ∀ j : Fin n, ‖WithLp.toLp 2 (fun i => D i j)‖ ≤
      C * ‖WithLp.toLp 2 (fun i => A i j)‖) :
    roundedHouseholderQRFrobeniusNorm D ≤ C * roundedHouseholderQRFrobeniusNorm A := by
  have hsum : (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => D i j)‖ ^ 2) ≤
      ∑ j : Fin n, (C * ‖WithLp.toLp 2 (fun i => A i j)‖) ^ 2 := by
    apply Finset.sum_le_sum
    intro j hj
    have h := hcol j
    have he : 0 ≤ ‖WithLp.toLp 2 (fun i => D i j)‖ := norm_nonneg _
    have ha : 0 ≤ ‖WithLp.toLp 2 (fun i => A i j)‖ := norm_nonneg _
    have hca : 0 ≤ C * ‖WithLp.toLp 2 (fun i => A i j)‖ := mul_nonneg hC ha
    nlinarith [sq_nonneg (C * ‖WithLp.toLp 2 (fun i => A i j)‖ -
      ‖WithLp.toLp 2 (fun i => D i j)‖)]
  have hfactorSum : (∑ j : Fin n, (C * ‖WithLp.toLp 2 (fun i => A i j)‖) ^ 2) =
      C ^ 2 * (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => A i j)‖ ^ 2) := by
    simp only [mul_pow]
    rw [← Finset.mul_sum]
  change Real.sqrt (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => D i j)‖ ^ 2) ≤
    C * Real.sqrt (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => A i j)‖ ^ 2)
  calc
    Real.sqrt (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => D i j)‖ ^ 2) ≤
        Real.sqrt (∑ j : Fin n, (C * ‖WithLp.toLp 2 (fun i => A i j)‖) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = C * Real.sqrt (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => A i j)‖ ^ 2) := by
      rw [hfactorSum, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq_eq_abs, abs_of_nonneg hC]


/-- The exact accumulated QR map acts on every post-factor through Euclidean matrix maps. -/
private theorem roundedHouseholderQRMatrix_toEuclideanLin_mul {m n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {hmn : n ≤ m}
    (T : RoundedHouseholderQRTrace model A b hmn) (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.toEuclideanLin (𝕜 := ℝ) (roundedHouseholderQRMatrix T * M) =
      (orthogonalInverseProduct (roundedHouseholderQRReflectorSequence T) n).toLinearEquiv.toLinearMap.comp
        (Matrix.toEuclideanLin (𝕜 := ℝ) M) := by
  classical
  apply LinearMap.ext
  intro x
  change WithLp.toLp 2 (Matrix.mulVec (roundedHouseholderQRMatrix T * M) x.ofLp) =
    orthogonalInverseProduct (roundedHouseholderQRReflectorSequence T) n
      (WithLp.toLp 2 (Matrix.mulVec M x.ofLp))
  rw [← Matrix.mulVec_mulVec]
  exact roundedHouseholderQRMatrix_mulVec T (Matrix.mulVec M x.ofLp)

/-- A guarded back-substitution after Householder QR is an exact least-squares solve for a nearby
matrix and right-hand side. The transformed factor and right-hand side share the same exact
orthogonal product; the solve perturbation is confined to the leading square block. -/
private theorem roundedHouseholderQRTrace_leastSquaresPerturbation {m n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {hmn : n ≤ m}
    (T : RoundedHouseholderQRTrace model A b hmn)
    (S : GuardedBackSubstitutionTrace model
      (fun i j => T.matrixState (Fin.last n) (Fin.castLE hmn i) j)
      (fun i => T.rhsState (Fin.last n) (Fin.castLE hmn i)))
    (hu : 0 ≤ u) (hmu : (m : ℝ) * u ≤ 1 / 100)
    (hsmall : (n : ℝ) * (100 * (m : ℝ) * u) < 1)
    (hnu : (n : ℝ) * u ≤ 1 / 100) :
    ∃ ΔA_ls : Matrix (Fin m) (Fin n) ℝ, ∃ Δb : Fin m → ℝ,
      roundedHouseholderQRFrobeniusNorm ΔA_ls ≤
        (((n : ℝ) * (100 * (m : ℝ) * u)) /
          (1 - (n : ℝ) * (100 * (m : ℝ) * u)) +
          11 * (n : ℝ) * u *
            (1 + ((n : ℝ) * (100 * (m : ℝ) * u)) /
              (1 - (n : ℝ) * (100 * (m : ℝ) * u)))) *
          roundedHouseholderQRFrobeniusNorm A ∧
      ‖WithLp.toLp 2 Δb‖ ≤
        (((n : ℝ) * (100 * (m : ℝ) * u)) /
          (1 - (n : ℝ) * (100 * (m : ℝ) * u))) * ‖WithLp.toLp 2 b‖ ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (A + ΔA_ls)) (WithLp.toLp 2 S.solution) -
            WithLp.toLp 2 (fun i => b i + Δb i)‖ ≤
          ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (A + ΔA_ls)) x -
              WithLp.toLp 2 (fun i => b i + Δb i)‖ := by
  classical
  let R : Matrix (Fin m) (Fin n) ℝ := fun i j => T.matrixState (Fin.last n) i j
  let R1 : Matrix (Fin n) (Fin n) ℝ := fun i j => R (Fin.castLE hmn i) j
  let c : Fin m → ℝ := T.rhsState (Fin.last n)
  let c1 : Fin n → ℝ := fun i => c (Fin.castLE hmn i)
  let U : Matrix (Fin m) (Fin m) ℝ := roundedHouseholderQRMatrix T
  let q : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m) :=
    orthogonalInverseProduct (roundedHouseholderQRReflectorSequence T) n
  let γ : ℝ := ((n : ℝ) * (100 * (m : ℝ) * u)) /
    (1 - (n : ℝ) * (100 * (m : ℝ) * u))
  let β : ℝ := 11 * (n : ℝ) * u
  let η : ℝ := γ + β * (1 + γ)
  have hden : 0 < 1 - (n : ℝ) * (100 * (m : ℝ) * u) := sub_pos.mpr hsmall
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hη : 0 ≤ η := by dsimp [η]; positivity
  obtain ⟨ΔA, Rhat, hfactorHat, hRhat, horth, hbelowHat, hcolumn⟩ :=
    roundedHouseholderQRTrace_globalFactorization T hu hmu hsmall
  have hRhatEq : Rhat = R := by
    ext i j
    exact hRhat i j
  have hfactor : A + ΔA = U * R := by
    simpa [U] using hfactorHat.trans (congrArg (fun M : Matrix (Fin m) (Fin n) ℝ => U * M) hRhatEq)
  have hbelow (i : Fin m) (j : Fin n) (hji : j.val < i.val) : R i j = 0 := by
    rw [← hRhatEq]
    exact hbelowHat i j hji
  obtain ⟨δ, hacc, hδ⟩ := roundedHouseholderQRTrace_rhsAccumulation T hu hmu hsmall
  obtain ⟨ΔR, hDeltaR, hrows⟩ :=
    guardedBackSubstitutionTrace_backwardPerturbationBound S hu hnu
  let E : Matrix (Fin m) (Fin n) ℝ := fun i j =>
    if hi : i.val < n then ΔR ⟨i.val, hi⟩ j else 0
  let M : Matrix (Fin m) (Fin n) ℝ := R + E
  let ΔA_ls : Matrix (Fin m) (Fin n) ℝ := ΔA + U * E
  let Δb : Fin m → ℝ := δ.ofLp
  let xhat : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 S.solution
  have hEtop (i : Fin n) (j : Fin n) : E (Fin.castLE hmn i) j = ΔR i j := by
    simp [E]
  have hMtop (i : Fin n) (j : Fin n) : M (Fin.castLE hmn i) j = R1 i j + ΔR i j := by
    change R (Fin.castLE hmn i) j + E (Fin.castLE hmn i) j = R1 i j + ΔR i j
    rw [hEtop]
  have hMzero (i : Fin m) (hi : n ≤ i.val) (v : Fin n → ℝ) : Matrix.mulVec M v i = 0 := by
    rw [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j.val < i.val := Nat.lt_of_lt_of_le j.isLt hi
    have hr := hbelow i j hji
    have he : E i j = 0 := by simp [E, Nat.not_lt.mpr hi]
    simp [M, hr, he]
  have hMtopSolve (i : Fin n) : Matrix.mulVec M S.solution (Fin.castLE hmn i) = c1 i := by
    calc
      Matrix.mulVec M S.solution (Fin.castLE hmn i) =
          ∑ j : Fin n, (R1 i j + ΔR i j) * S.solution j := by
        simp [Matrix.mulVec, dotProduct, hMtop]
      _ = c1 i := hrows i
  have hEcol (j : Fin n) :
      ‖WithLp.toLp 2 (fun i => E i j)‖ ≤ β * ‖WithLp.toLp 2 (fun i => R i j)‖ := by
    have hcoord (i : Fin m) : |E i j| ≤ |β * R i j| := by
      by_cases hi : i.val < n
      · let i₀ : Fin n := ⟨i.val, hi⟩
        have hcast : Fin.castLE hmn i₀ = i := by apply Fin.ext; rfl
        have hE : E i j = ΔR i₀ j := by simp [E, hi, i₀]
        have hentry : |ΔR i₀ j| ≤ β * |R i j| := by
          simpa [β, R1, R, hcast] using hDeltaR i₀ j
        rw [hE]
        calc
          |ΔR i₀ j| ≤ β * |R i j| := hentry
          _ = |β * R i j| := by rw [abs_mul, abs_of_nonneg hβ]
      · have hE : E i j = 0 := by simp [E, hi]
        rw [hE]
        simpa using abs_nonneg (β * R i j)
    calc
      ‖WithLp.toLp 2 (fun i => E i j)‖ ≤
          ‖WithLp.toLp 2 (fun i => β * R i j)‖ :=
        euclideanNorm_le_of_abs_coord _ _ hcoord
      _ = β * ‖WithLp.toLp 2 (fun i => R i j)‖ := by
        have hv : WithLp.toLp 2 (fun i => β * R i j) =
            β • WithLp.toLp 2 (fun i => R i j) := by ext i; simp [smul_eq_mul]
        rw [hv, norm_smul, Real.norm_eq_abs, abs_of_nonneg hβ]
  have hRcol (j : Fin n) :
      ‖WithLp.toLp 2 (fun i => R i j)‖ ≤
        (1 + γ) * ‖WithLp.toLp 2 (fun i => A i j)‖ := by
    have hQcol := roundedHouseholderQRMatrix_mulVec T (fun i => R i j)
    have hfactorCol : Matrix.mulVec U (fun i => R i j) = (fun i => A i j + ΔA i j) := by
      funext i
      have hij := congrArg (fun X : Matrix (Fin m) (Fin n) ℝ => X i j) hfactor
      have hprod : (U * R) i j = Matrix.mulVec U (fun k => R k j) i := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      exact hprod.symm.trans hij.symm
    have hnorm : ‖WithLp.toLp 2 (fun i => R i j)‖ =
        ‖WithLp.toLp 2 (fun i => A i j + ΔA i j)‖ := by
      calc
        ‖WithLp.toLp 2 (fun i => R i j)‖ =
            ‖q (WithLp.toLp 2 (fun i => R i j))‖ := by rw [q.norm_map]
        _ = ‖WithLp.toLp 2 (Matrix.mulVec U (fun i => R i j))‖ := by rw [← hQcol]
        _ = ‖WithLp.toLp 2 (fun i => A i j + ΔA i j)‖ := by rw [hfactorCol]
    calc
      ‖WithLp.toLp 2 (fun i => R i j)‖ =
          ‖WithLp.toLp 2 (fun i => A i j + ΔA i j)‖ := hnorm
      _ ≤ ‖WithLp.toLp 2 (fun i => A i j)‖ +
          ‖WithLp.toLp 2 (fun i => ΔA i j)‖ := by
        have hv : WithLp.toLp 2 (fun i => A i j + ΔA i j) =
            WithLp.toLp 2 (fun i => A i j) + WithLp.toLp 2 (fun i => ΔA i j) := by
          ext i
          simp
        rw [hv]
        exact norm_add_le _ _
      _ ≤ ‖WithLp.toLp 2 (fun i => A i j)‖ + γ * ‖WithLp.toLp 2 (fun i => A i j)‖ :=
        add_le_add (le_refl _) (hcolumn j)
      _ = (1 + γ) * ‖WithLp.toLp 2 (fun i => A i j)‖ := by ring
  have hUEcol (j : Fin n) :
      ‖WithLp.toLp 2 (fun i => (U * E) i j)‖ ≤ β * ‖WithLp.toLp 2 (fun i => R i j)‖ := by
    have hUE : (fun i => (U * E) i j) = Matrix.mulVec U (fun i => E i j) := by
      funext i
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hQ := roundedHouseholderQRMatrix_mulVec T (fun i => E i j)
    calc
      ‖WithLp.toLp 2 (fun i => (U * E) i j)‖ =
          ‖q (WithLp.toLp 2 (fun i => E i j))‖ := by rw [hUE, hQ]
      _ = ‖WithLp.toLp 2 (fun i => E i j)‖ := q.norm_map _
      _ ≤ β * ‖WithLp.toLp 2 (fun i => R i j)‖ := hEcol j
  have hlscol (j : Fin n) :
      ‖WithLp.toLp 2 (fun i => ΔA_ls i j)‖ ≤ η * ‖WithLp.toLp 2 (fun i => A i j)‖ := by
    have hvec : WithLp.toLp 2 (fun i => ΔA_ls i j) =
        WithLp.toLp 2 (fun i => ΔA i j) + WithLp.toLp 2 (fun i => (U * E) i j) := by
      ext i
      simp [ΔA_ls]
    calc
      ‖WithLp.toLp 2 (fun i => ΔA_ls i j)‖ =
          ‖WithLp.toLp 2 (fun i => ΔA i j) + WithLp.toLp 2 (fun i => (U * E) i j)‖ := by rw [hvec]
      _ ≤ ‖WithLp.toLp 2 (fun i => ΔA i j)‖ +
          ‖WithLp.toLp 2 (fun i => (U * E) i j)‖ := norm_add_le _ _
      _ ≤ γ * ‖WithLp.toLp 2 (fun i => A i j)‖ +
          β * ‖WithLp.toLp 2 (fun i => R i j)‖ := add_le_add (hcolumn j) (hUEcol j)
      _ ≤ γ * ‖WithLp.toLp 2 (fun i => A i j)‖ +
          β * ((1 + γ) * ‖WithLp.toLp 2 (fun i => A i j)‖) := by
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hRcol j) hβ)
      _ = η * ‖WithLp.toLp 2 (fun i => A i j)‖ := by dsimp [η]; ring
  have hfrob := roundedHouseholderQR_frobenius_le_of_columnBounds ΔA_ls A hη hlscol
  have hrhsnorm : ‖WithLp.toLp 2 Δb‖ ≤ γ * ‖WithLp.toLp 2 b‖ := by
    simpa [Δb, γ] using hδ
  let LinM := Matrix.toEuclideanLin (𝕜 := ℝ) M
  have hLinM (x : EuclideanSpace ℝ (Fin n)) :
      LinM x = WithLp.toLp 2 (Matrix.mulVec M x.ofLp) := by
    simp [LinM, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hMorth : ∀ z : EuclideanSpace ℝ (Fin n),
      inner ℝ (LinM xhat - WithLp.toLp 2 c) (LinM z) = 0 := by
    intro z
    rw [hLinM xhat, hLinM z]
    change inner ℝ
      (WithLp.toLp 2 (Matrix.mulVec M S.solution) - WithLp.toLp 2 c)
      (WithLp.toLp 2 (Matrix.mulVec M z.ofLp)) = 0
    rw [PiLp.inner_apply]
    simp only [WithLp.ofLp_sub, RCLike.inner_apply, conj_trivial]
    apply Finset.sum_eq_zero
    intro k hk
    by_cases hkn : k.val < n
    · let i : Fin n := ⟨k.val, hkn⟩
      have hlead : Fin.castLE hmn i = k := by apply Fin.ext; rfl
      have hs := hMtopSolve i
      rw [hlead] at hs
      have hc : c1 i = c k := by simp [c1, c, hlead]
      simp [hs, hc]
    · have hge : n ≤ k.val := by omega
      have hz := hMzero k hge z.ofLp
      simp [hz]
  let cE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 c
  let bPert : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => b i + Δb i)
  have hbPert : bPert = q cE := by
    calc
      bPert = WithLp.toLp 2 b + δ := by
        ext i
        simp [bPert, Δb]
      _ = q cE := hacc.symm
  have hAlsMatrix : A + ΔA_ls = U * M := by
    calc
      A + ΔA_ls = (A + ΔA) + U * E := by simp [ΔA_ls, add_assoc]
      _ = U * R + U * E := by rw [hfactor]
      _ = U * (R + E) := by rw [← Matrix.mul_add]
  have hAmap (x : EuclideanSpace ℝ (Fin n)) :
      (Matrix.toEuclideanLin (𝕜 := ℝ) (A + ΔA_ls)) x =
        q (LinM x) := by
    rw [hAlsMatrix, roundedHouseholderQRMatrix_toEuclideanLin_mul]
    rfl
  have hUright (x : EuclideanSpace ℝ (Fin m)) :
      (Matrix.toEuclideanLin (𝕜 := ℝ) U) x = q x := by
    change WithLp.toLp 2 (Matrix.mulVec U x.ofLp) = q x
    simpa [U] using roundedHouseholderQRMatrix_mulVec T x.ofLp
  have horthLS : ∀ z : EuclideanSpace ℝ (Fin n),
      inner ℝ
        ((Matrix.toEuclideanLin (𝕜 := ℝ) (A + ΔA_ls)) xhat - bPert)
        ((Matrix.toEuclideanLin (𝕜 := ℝ) (A + ΔA_ls)) z) = 0 := by
    intro z
    rw [hAmap xhat, hAmap z, hbPert]
    calc
      inner ℝ (q (LinM xhat) - q cE) (q (LinM z)) =
          inner ℝ (q (LinM xhat - cE)) (q (LinM z)) := by rw [← q.map_sub]
      _ = inner ℝ (LinM xhat - cE) (LinM z) := q.inner_map_map _ _
      _ = 0 := hMorth z
  have hmin := leastSquares_minimizer_of_orthogonal_residual
    (Matrix.toEuclideanLin (𝕜 := ℝ) (A + ΔA_ls)) bPert xhat horthLS
  refine ⟨ΔA_ls, Δb, ?_, ?_, ?_⟩
  · simpa [η] using hfrob
  · exact hrhsnorm
  · simpa [xhat, bPert, Δb] using hmin
/-- Backward stability of Householder QR and its guarded least-squares solve. The
`200*m*n*u ≤ 1` hypothesis keeps the geometric error denominator uniformly away from zero;
the successful triangular-solve trace packages nonsingularity of the computed leading block and
all standard-model operation guards. -/
private theorem roundedHouseholderQRTrace_backwardErrorCore {m n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {hmn : n ≤ m}
    (T : RoundedHouseholderQRTrace model A b hmn)
    (_hfull : Function.Injective (fun x : Fin n → ℝ => Matrix.mulVec A x))
    (S : GuardedBackSubstitutionTrace model
      (fun i j => T.matrixState (Fin.last n) (Fin.castLE hmn i) j)
      (fun i => T.rhsState (Fin.last n) (Fin.castLE hmn i)))
    (hu : 0 ≤ u) (hmu : (m : ℝ) * u ≤ 1 / 100)
    (hsmall : (n : ℝ) * (100 * (m : ℝ) * u) ≤ 1 / 2) :
    ∃ ΔA : Matrix (Fin m) (Fin n) ℝ, ∃ R : Matrix (Fin m) (Fin n) ℝ,
      A + ΔA = roundedHouseholderQRMatrix T * R ∧
      (∀ i j, R i j = T.matrixState (Fin.last n) i j) ∧
      Matrix.transpose (roundedHouseholderQRMatrix T) * roundedHouseholderQRMatrix T = 1 ∧
      (∀ i j, j.val < i.val → R i j = 0) ∧
      (∀ j : Fin n, ‖WithLp.toLp 2 (fun i => ΔA i j)‖ ≤
        200 * (m : ℝ) * (n : ℝ) * u * ‖WithLp.toLp 2 (fun i => A i j)‖) ∧
      Real.sqrt (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => ΔA i j)‖ ^ 2) ≤
        200 * (m : ℝ) * (n : ℝ) * u *
          Real.sqrt (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => A i j)‖ ^ 2) ∧
      ‖ΔA‖ ≤ 200 * (m : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) * u * ‖A‖ ∧
      ∃ ΔA_ls : Matrix (Fin m) (Fin n) ℝ, ∃ Δb : Fin m → ℝ,
        Real.sqrt (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => ΔA_ls i j)‖ ^ 2) ≤
          222 * (m : ℝ) * (n : ℝ) * u *
            Real.sqrt (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => A i j)‖ ^ 2) ∧
        ‖WithLp.toLp 2 Δb‖ ≤
          200 * (m : ℝ) * (n : ℝ) * u * ‖WithLp.toLp 2 b‖ ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (A + ΔA_ls)) (WithLp.toLp 2 S.solution) -
              WithLp.toLp 2 (fun i => b i + Δb i)‖ ≤
            ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (A + ΔA_ls)) x -
                WithLp.toLp 2 (fun i => b i + Δb i)‖ := by
  classical
  let ε : ℝ := (n : ℝ) * (100 * (m : ℝ) * u)
  let γ : ℝ := ε / (1 - ε)
  let β : ℝ := 11 * (n : ℝ) * u
  let η : ℝ := γ + β * (1 + γ)
  have heps : 0 ≤ ε := by dsimp [ε]; positivity
  have hepsHalf : ε ≤ 1 / 2 := by simpa [ε] using hsmall
  have hden : 0 < 1 - ε := by linarith
  have hsmallGlobal : (n : ℝ) * (100 * (m : ℝ) * u) < 1 := by linarith [hsmall]
  have hgamma : 0 ≤ γ := by dsimp [γ]; positivity
  have hbeta : 0 ≤ β := by dsimp [β]; positivity
  have heta : 0 ≤ η := by dsimp [η]; positivity
  have hgammaBound : γ ≤ 200 * (m : ℝ) * (n : ℝ) * u := by
    have hnum : 200 * (m : ℝ) * (n : ℝ) * u = 2 * ε := by dsimp [ε]; ring
    have hfactor : 0 ≤ 1 - 2 * ε := by linarith
    calc
      γ = ε / (1 - ε) := rfl
      _ ≤ 2 * ε := by
        rw [div_le_iff₀ hden]
        nlinarith [mul_nonneg heps hfactor]
      _ = 200 * (m : ℝ) * (n : ℝ) * u := hnum.symm
  have hgammaOne : γ ≤ 1 := by
    have hsmallCast : 200 * (m : ℝ) * (n : ℝ) * u ≤ 1 := by
      have hnum : 200 * (m : ℝ) * (n : ℝ) * u = 2 * ε := by dsimp [ε]; ring
      linarith
    exact hgammaBound.trans hsmallCast
  have hbetaBound : β ≤ 11 * (m : ℝ) * (n : ℝ) * u := by
    by_cases hn : n = 0
    · simp [β, hn]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans hn1 hmn)
      have hnuNonneg : 0 ≤ (n : ℝ) * u := mul_nonneg (Nat.cast_nonneg n) hu
      have hmul : (n : ℝ) * u ≤ (m : ℝ) * (n : ℝ) * u := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hm1) hnuNonneg]
      dsimp [β]
      nlinarith
  have hetaBound : η ≤ 222 * (m : ℝ) * (n : ℝ) * u := by
    have hfactor : 1 + γ ≤ 2 := by linarith [hgammaOne]
    calc
      η = γ + β * (1 + γ) := rfl
      _ ≤ 200 * (m : ℝ) * (n : ℝ) * u + β * 2 := by
        exact add_le_add hgammaBound (mul_le_mul_of_nonneg_left hfactor hbeta)
      _ ≤ 200 * (m : ℝ) * (n : ℝ) * u + (11 * (m : ℝ) * (n : ℝ) * u) * 2 := by
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hbetaBound (by norm_num))
      _ = 222 * (m : ℝ) * (n : ℝ) * u := by ring
  have hnu : (n : ℝ) * u ≤ 1 / 100 := by
    by_cases hn : n = 0
    · simp [hn]
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans hn1 hmn)
      have hmnBound : (m : ℝ) * (n : ℝ) * u ≤ 1 / 200 := by
        have hsmallCast : (n : ℝ) * (100 * (m : ℝ) * u) ≤ 1 / 2 := by simpa [ε] using hsmall
        nlinarith [hsmallCast]
      have hnuLe : (n : ℝ) * u ≤ (m : ℝ) * (n : ℝ) * u := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (mul_nonneg (Nat.cast_nonneg n) hu)]
      linarith
  let R : Matrix (Fin m) (Fin n) ℝ := fun i j => T.matrixState (Fin.last n) i j
  let U : Matrix (Fin m) (Fin m) ℝ := roundedHouseholderQRMatrix T
  obtain ⟨ΔA, Rhat, hfactorHat, hRhat, horth, hbelowHat, hcolumn⟩ :=
    roundedHouseholderQRTrace_globalFactorization T hu hmu hsmallGlobal
  have hRhatEq : Rhat = R := by ext i j; exact hRhat i j
  have hfactor : A + ΔA = U * R := by
    simpa [U] using hfactorHat.trans (congrArg (fun M : Matrix (Fin m) (Fin n) ℝ => U * M) hRhatEq)
  have hbelow (i : Fin m) (j : Fin n) (hji : j.val < i.val) : R i j = 0 := by
    rw [← hRhatEq]
    exact hbelowHat i j hji
  have hcolBound (j : Fin n) :
      ‖WithLp.toLp 2 (fun i => ΔA i j)‖ ≤
        200 * (m : ℝ) * (n : ℝ) * u * ‖WithLp.toLp 2 (fun i => A i j)‖ := by
    calc
      ‖WithLp.toLp 2 (fun i => ΔA i j)‖ ≤ γ * ‖WithLp.toLp 2 (fun i => A i j)‖ := hcolumn j
      _ ≤ 200 * (m : ℝ) * (n : ℝ) * u * ‖WithLp.toLp 2 (fun i => A i j)‖ :=
        mul_le_mul_of_nonneg_right hgammaBound (norm_nonneg _)
  have hfrobQR := roundedHouseholderQR_frobenius_le_of_columnBounds ΔA A hgamma hcolumn
  have hfrobQRBound : roundedHouseholderQRFrobeniusNorm ΔA ≤
      200 * (m : ℝ) * (n : ℝ) * u * roundedHouseholderQRFrobeniusNorm A := by
    calc
      roundedHouseholderQRFrobeniusNorm ΔA ≤ γ * roundedHouseholderQRFrobeniusNorm A := hfrobQR
      _ ≤ 200 * (m : ℝ) * (n : ℝ) * u * roundedHouseholderQRFrobeniusNorm A :=
        mul_le_mul_of_nonneg_right hgammaBound (Real.sqrt_nonneg _)
  have hcolDeltaOp (j : Fin n) :
      ‖WithLp.toLp 2 (fun i => ΔA i j)‖ ≤ γ * ‖A‖ := by
    calc
      ‖WithLp.toLp 2 (fun i => ΔA i j)‖ ≤ γ * ‖WithLp.toLp 2 (fun i => A i j)‖ := hcolumn j
      _ ≤ γ * ‖A‖ :=
        mul_le_mul_of_nonneg_left (roundedHouseholderQR_columnNorm_le_opNorm A j) hgamma
  have hopDelta := roundedHouseholderQR_opNorm_le_of_columnBounds ΔA
    (mul_nonneg hgamma (norm_nonneg A)) hcolDeltaOp
  have hopDeltaBound :
      ‖ΔA‖ ≤ 200 * (m : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) * u * ‖A‖ := by
    calc
      ‖ΔA‖ ≤ Real.sqrt (n : ℝ) * (γ * ‖A‖) := hopDelta
      _ ≤ Real.sqrt (n : ℝ) * ((200 * (m : ℝ) * (n : ℝ) * u) * ‖A‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hgammaBound (norm_nonneg A)) (Real.sqrt_nonneg _)
      _ = 200 * (m : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) * u * ‖A‖ := by ring
  obtain ⟨ΔA_ls, Δb, hlsFrob, hlsB, hlsMin⟩ :=
    roundedHouseholderQRTrace_leastSquaresPerturbation T S hu hmu hsmallGlobal hnu
  have hlsFrobEta : roundedHouseholderQRFrobeniusNorm ΔA_ls ≤
      η * roundedHouseholderQRFrobeniusNorm A := by
    simpa [η, γ, β, ε] using hlsFrob
  have hlsFrobBound : roundedHouseholderQRFrobeniusNorm ΔA_ls ≤
      222 * (m : ℝ) * (n : ℝ) * u * roundedHouseholderQRFrobeniusNorm A := by
    calc
      roundedHouseholderQRFrobeniusNorm ΔA_ls ≤ η * roundedHouseholderQRFrobeniusNorm A := hlsFrobEta
      _ ≤ 222 * (m : ℝ) * (n : ℝ) * u * roundedHouseholderQRFrobeniusNorm A :=
        mul_le_mul_of_nonneg_right hetaBound (Real.sqrt_nonneg _)
  have hlsBγ : ‖WithLp.toLp 2 Δb‖ ≤ γ * ‖WithLp.toLp 2 b‖ := by
    simpa [γ, ε] using hlsB
  have hlsBBound : ‖WithLp.toLp 2 Δb‖ ≤
      200 * (m : ℝ) * (n : ℝ) * u * ‖WithLp.toLp 2 b‖ :=
    hlsBγ.trans (mul_le_mul_of_nonneg_right hgammaBound (norm_nonneg _))
  refine ⟨ΔA, R, ?_, ?_, ?_, ?_, hcolBound, ?_, hopDeltaBound, ?_⟩
  · simpa [U] using hfactor
  · intro i j
    rfl
  · exact horth
  · exact hbelow
  · simpa [roundedHouseholderQRFrobeniusNorm] using hfrobQRBound
  · refine ⟨ΔA_ls, Δb, ?_, ?_, hlsMin⟩
    · simpa [roundedHouseholderQRFrobeniusNorm] using hlsFrobBound
    · exact hlsBBound
/-- Backward stability of Householder QR under the operation-level standard model. The
smallness condition uses the absolute constant `200`; the successful solve trace records the
nonsingular leading block and all primitive rounding guards. -/
@[book_ref "na-prop-qr-backward"]
theorem roundedHouseholderQRTrace_backwardError {m n : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {hmn : n ≤ m}
    (T : RoundedHouseholderQRTrace model A b hmn)
    (_hfull : Function.Injective (fun x : Fin n → ℝ => Matrix.mulVec A x))
    (S : GuardedBackSubstitutionTrace model
      (fun i j => T.matrixState (Fin.last n) (Fin.castLE hmn i) j)
      (fun i => T.rhsState (Fin.last n) (Fin.castLE hmn i)))
    (hu : 0 ≤ u)
    (hsmall : (n : ℝ) * (100 * (m : ℝ) * u) < 1 / 2) :
    ∃ ΔA : Matrix (Fin m) (Fin n) ℝ, ∃ R : Matrix (Fin m) (Fin n) ℝ,
      A + ΔA = roundedHouseholderQRMatrix T * R ∧
      (∀ i j, R i j = T.matrixState (Fin.last n) i j) ∧
      Matrix.transpose (roundedHouseholderQRMatrix T) * roundedHouseholderQRMatrix T = 1 ∧
      (∀ i j, j.val < i.val → R i j = 0) ∧
      (∀ j : Fin n, ‖WithLp.toLp 2 (fun i => ΔA i j)‖ ≤
        200 * (m : ℝ) * (n : ℝ) * u * ‖WithLp.toLp 2 (fun i => A i j)‖) ∧
      Real.sqrt (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => ΔA i j)‖ ^ 2) ≤
        200 * (m : ℝ) * (n : ℝ) * u *
          Real.sqrt (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => A i j)‖ ^ 2) ∧
      ‖ΔA‖ ≤ 200 * (m : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) * u * ‖A‖ ∧
      ∃ ΔA_ls : Matrix (Fin m) (Fin n) ℝ, ∃ Δb : Fin m → ℝ,
        Real.sqrt (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => ΔA_ls i j)‖ ^ 2) ≤
          222 * (m : ℝ) * (n : ℝ) * u *
            Real.sqrt (∑ j : Fin n, ‖WithLp.toLp 2 (fun i => A i j)‖ ^ 2) ∧
        ‖WithLp.toLp 2 Δb‖ ≤
          200 * (m : ℝ) * (n : ℝ) * u * ‖WithLp.toLp 2 b‖ ∧
        ∀ x : EuclideanSpace ℝ (Fin n),
          ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (A + ΔA_ls)) (WithLp.toLp 2 S.solution) -
              WithLp.toLp 2 (fun i => b i + Δb i)‖ ≤
            ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (A + ΔA_ls)) x -
                WithLp.toLp 2 (fun i => b i + Δb i)‖ := by
  classical
  by_cases hn : n = 0
  · subst n
    let ΔA : Matrix (Fin m) (Fin 0) ℝ := 0
    let R : Matrix (Fin m) (Fin 0) ℝ := 0
    have hA0 : A = 0 := by ext i j; exact Fin.elim0 j
    have hfactor : A + ΔA = roundedHouseholderQRMatrix T * R := by simp [hA0, ΔA, R]
    have hRstate : ∀ i j, R i j = T.matrixState (Fin.last 0) i j := by
      intro i j
      exact Fin.elim0 j
    have horth := roundedHouseholderQRMatrix_orthogonal T
    have hbelow : ∀ i j, j.val < i.val → R i j = 0 := by
      intro i j hji
      exact Fin.elim0 j
    have hop : ‖ΔA‖ ≤ 200 * (m : ℝ) * (0 : ℝ) * Real.sqrt (0 : ℝ) * u * ‖A‖ := by simp [ΔA]
    have hls : ∃ ΔA_ls : Matrix (Fin m) (Fin 0) ℝ, ∃ Δb : Fin m → ℝ,
        Real.sqrt (∑ j : Fin 0, ‖WithLp.toLp 2 (fun i => ΔA_ls i j)‖ ^ 2) ≤
          222 * (m : ℝ) * (0 : ℝ) * u *
            Real.sqrt (∑ j : Fin 0, ‖WithLp.toLp 2 (fun i => A i j)‖ ^ 2) ∧
        ‖WithLp.toLp 2 Δb‖ ≤ 200 * (m : ℝ) * (0 : ℝ) * u * ‖WithLp.toLp 2 b‖ ∧
        ∀ x : EuclideanSpace ℝ (Fin 0),
          ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (A + ΔA_ls)) (WithLp.toLp 2 S.solution) -
              WithLp.toLp 2 (fun i => b i + Δb i)‖ ≤
            ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (A + ΔA_ls)) x -
                WithLp.toLp 2 (fun i => b i + Δb i)‖ := by
      refine ⟨0, 0, ?_, ?_, ?_⟩
      · simp
      · simp
      · intro x
        have hx : x = WithLp.toLp 2 S.solution := by ext i; exact Fin.elim0 i
        subst x
        rfl
    refine ⟨ΔA, R, hfactor, hRstate, horth, hbelow, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simpa using hop
    · simpa using hls
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hmu : (m : ℝ) * u ≤ 1 / 100 := by
      have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have hm0 : 0 ≤ (m : ℝ) * u := mul_nonneg (Nat.cast_nonneg m) hu
      have hscale : (m : ℝ) * u ≤ (n : ℝ) * ((m : ℝ) * u) := by
        simpa using mul_le_mul_of_nonneg_right hn1R hm0
      nlinarith [hscale, hsmall]
    exact roundedHouseholderQRTrace_backwardErrorCore T _hfull S hu hmu
      (le_of_lt hsmall)


/-- Rounded Householder applications in a fixed ambient dimension compose into an exact
orthogonal product with relative backward perturbation `((s*55*d*u)/(1-s*55*d*u))‖y₀‖`. The
trace supports the exact identity branch for zero normals and derives every nonzero-step error
from the operation-level construction/application guards. -/
theorem roundedHouseholderApplySequence_accumulation {steps dim : ℕ} {F : Set ℝ}
    {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    {model : OperationRoundingModel F Nmin Nmax u fl}
    {initial : Fin dim → ℝ} {hdim : 0 < dim}
    (T : RoundedHouseholderApplySequenceTrace (steps := steps) (dim := dim)
      model initial hdim)
    (hu : 0 ≤ u) (hmu : (dim : ℝ) * u ≤ 1 / 100)
    (hsmall : (steps : ℝ) * (55 * (dim : ℝ) * u) < 1) :
    ∃ δ : EuclideanSpace ℝ (Fin dim),
      orthogonalInverseProduct (roundedHouseholderApplySequenceReflector T) steps
        (WithLp.toLp 2 (T.state (Fin.last steps))) = WithLp.toLp 2 initial + δ ∧
      ‖δ‖ ≤ (((steps : ℝ) * (55 * (dim : ℝ) * u)) /
        (1 - (steps : ℝ) * (55 * (dim : ℝ) * u))) * ‖WithLp.toLp 2 initial‖ := by
  classical
  let E : Type := EuclideanSpace ℝ (Fin dim)
  let P : ℕ → E ≃ₗᵢ[ℝ] E := roundedHouseholderApplySequenceReflector T
  let idx : ℕ → Fin (steps + 1) := fun k =>
    ⟨Nat.min k steps, Nat.lt_succ_of_le (Nat.min_le_right k steps)⟩
  let yhat : ℕ → E := fun k => WithLp.toLp 2 (T.state (idx k))
  let y0 : E := WithLp.toLp 2 initial
  let ε : ℝ := 55 * (dim : ℝ) * u
  let f : ℕ → E := fun k => yhat (k + 1) - P k (yhat k)
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hidx0 : idx 0 = ⟨0, Nat.succ_pos steps⟩ := by
    apply Fin.ext
    simp [idx]
  have hy0 : yhat 0 = y0 := by
    dsimp [yhat, y0]
    rw [hidx0, T.initial_eq]
  have hstep : ∀ k < steps, yhat (k + 1) = P k (yhat k) + f k := by
    intro k hk
    dsimp [f]
    abel
  have hf : ∀ k < steps, ‖f k‖ ≤ ε * ‖yhat k‖ := by
    intro k hk
    let i : Fin steps := ⟨k, hk⟩
    have hidxCur : idx k = i.castSucc := by
      apply Fin.ext
      simp [idx, i, Nat.min_eq_left (Nat.le_of_lt hk)]
    have hidxNext : idx (k + 1) = i.succ := by
      apply Fin.ext
      simp [idx, i, Nat.min_eq_left (Nat.succ_le_of_lt hk)]
    have hcur : yhat k = WithLp.toLp 2 (T.state i.castSucc) := by
      dsimp [yhat]
      rw [hidxCur]
    have hnext : yhat (k + 1) = WithLp.toLp 2 (T.state i.succ) := by
      dsimp [yhat]
      rw [hidxNext]
    cases hmode : T.normal i with
    | none =>
      have hstate : T.state i.succ = T.state i.castSucc := by
        simpa [hmode] using T.step i
      have hnextEq : yhat (k + 1) = yhat k := by rw [hnext, hcur, hstate]
      have hP : P k = LinearIsometryEquiv.refl ℝ E := by
        unfold P roundedHouseholderApplySequenceReflector
        rw [dif_pos hk]
        dsimp only
        change (T.normal i).elim (LinearIsometryEquiv.refl ℝ E)
          (fun W => if h : W.v ≠ 0 then householderReflectorLinearIsometry W.v h
            else LinearIsometryEquiv.refl ℝ E) = LinearIsometryEquiv.refl ℝ E
        rw [hmode]
        rfl
      have hfzero : f k = 0 := by
        dsimp [f]
        rw [hnextEq, hP]
        simp
      rw [hfzero]
      simpa using (mul_nonneg hε (norm_nonneg (yhat k)))
    | some V =>
      have hx : T.normalInput i ≠ 0 := by
        intro hxzero
        have hnone : T.normal i = none := (T.normalNone_iff i).2 hxzero
        rw [hmode] at hnone
        cases hnone
      have hv : V.v ≠ 0 :=
        roundedHouseholderVectorTrace_vector_ne_zero V hx hu hmu
      obtain ⟨App, hstate⟩ : ∃ App : RoundedHouseholderApplyTrace model V.v
          (T.state i.castSucc), T.state i.succ = App.output := by
        simpa [hmode] using T.step i
      have hP : P k = householderReflectorLinearIsometry V.v hv := by
        unfold P roundedHouseholderApplySequenceReflector
        rw [dif_pos hk]
        dsimp only
        change (T.normal i).elim (LinearIsometryEquiv.refl ℝ E)
          (fun W => if h : W.v ≠ 0 then householderReflectorLinearIsometry W.v h
            else LinearIsometryEquiv.refl ℝ E) = householderReflectorLinearIsometry V.v hv
        rw [hmode]
        simp [hv]
      have hPapp : householderReflectorLinearIsometry V.v hv
          (WithLp.toLp 2 (T.state i.castSucc)) =
          WithLp.toLp 2 (householderReflector V.v (T.state i.castSucc) hv) := by
        rfl
      have hseq : f k = WithLp.toLp 2 App.output -
          WithLp.toLp 2 (householderReflector V.v (T.state i.castSucc) hv) := by
        dsimp [f]
        rw [hnext, hstate, hcur, hP, hPapp]
      have hmuApply : (dim : ℝ) * u ≤ 1 / 20 := by nlinarith [hmu]
      have hlocal := roundedHouseholderApplyTrace_errorBound App hv hdim hu hmuApply
      rw [hseq, hcur]
      simpa [ε] using hlocal
  have hsteps : (steps : ℝ) * ε < 1 := by simpa [ε] using hsmall
  obtain ⟨δ, hacc, hδ⟩ := orthogonalStepPerturbationAccumulation
    P yhat f y0 steps ε hy0 hstep hf hsteps
  have hfinal : yhat steps = WithLp.toLp 2 (T.state (Fin.last steps)) := by
    dsimp [yhat]
    rw [show idx steps = Fin.last steps by
      apply Fin.ext
      simp [idx]]
  refine ⟨δ, ?_, ?_⟩
  · rw [hfinal] at hacc
    simpa [P, y0] using hacc
  · simpa [ε, y0] using hδ.2

/-- The lower factor has zero entries strictly above its diagonal. -/
private theorem geppTraceLower_aboveZero {n : ℕ} {stage : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ}
    {fl : ℝ → ℝ} {i j : Fin n} (hij : i < j) : geppTraceLower stage fl i j = 0 := by
  simp [geppTraceLower, not_lt_of_ge (le_of_lt hij), ne_of_lt hij]

/-- The upper factor has zero entries strictly below its diagonal. -/
private theorem geppTraceUpper_belowZero {n : ℕ} {stage : Fin (n + 1) → Matrix (Fin n) (Fin n) ℝ}
    {i j : Fin n} (hij : j < i) : geppTraceUpper stage i j = 0 := by
  simp [geppTraceUpper, not_le.mpr hij]

/-- Appending one signed rounding factor preserves the gamma bound when its length fits. -/
private theorem signedRoundoffSnocBound {m n : ℕ} {u z : ℝ} (hu : 0 ≤ u)
    (hmn : m + 1 ≤ n) (hnu : (n : ℝ) * u < 1) (δ : Fin m → ℝ)
    (hδ : ∀ i, |δ i| ≤ u) (hz : |z| ≤ u) (inverseLast : Bool) :
    |((∏ i : Fin m, signedRoundoffFactor (δ i) true) *
        signedRoundoffFactor z inverseLast) - 1| ≤
      ((n : ℝ) * u) / (1 - (n : ℝ) * u) := by
  let d : Fin (m + 1) → ℝ := Fin.snoc δ z
  let inverse : Fin (m + 1) → Bool := Fin.snoc (fun _ => true) inverseLast
  have hd : ∀ i, |d i| ≤ u := by
    intro i
    cases i using Fin.lastCases with
    | cast i => simpa [d] using hδ i
    | last => simpa [d] using hz
  have hbound := signedRoundoffProductBound_le hu hmn hnu d inverse hd
  have hprod : (∏ i : Fin (m + 1), signedRoundoffFactor (d i) (inverse i)) =
      (∏ i : Fin m, signedRoundoffFactor (δ i) true) * signedRoundoffFactor z inverseLast := by
    rw [Fin.prod_univ_castSucc]
    simp [d, inverse, Fin.snoc_castSucc, Fin.snoc_last]
  rw [hprod] at hbound
  exact hbound

/-- Componentwise backward error for every trace satisfying the primitive rounding guards. -/
theorem geppTrace_componentwiseBackwardBound {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ}
    {fl : ℝ → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (E : GEPPTrace F Nmin Nmax u fl A) (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1)
    (i j : Fin n) :
    |A (E.rowOrder i) j - (geppTraceLower E.stage fl * geppTraceUpper E.stage) i j| ≤
      ((n : ℝ) * u) / (1 - (n : ℝ) * u) *
        (∑ k : Fin n, |geppTraceLower E.stage fl i k| * |geppTraceUpper E.stage k j|) := by
  classical
  let m := min i.val j.val
  let x : ℕ → ℝ := geppTraceCellStage E i j
  let p : ℕ → ℝ := geppTraceCellTerm E i j
  obtain ⟨μ, α, hcell, hexp⟩ := geppTrace_scalarExpansion E i j hu hnu
  let Q : ℕ → ℝ := fun r => ∏ t ∈ Finset.range r, signedRoundoffFactor (α t) true
  let ddiv : ℝ := if hji : j < i then
    Classical.choose (geppTrace_lowerDivisionError E i j hji) else 0
  let cFinal : ℝ := if i ≤ j then Q m else Q m * signedRoundoffFactor ddiv true
  let c : ℕ → ℝ := fun k => if k < m then (1 + μ k) * Q k else cFinal
  let γ : ℝ := ((n : ℝ) * u) / (1 - (n : ℝ) * u)
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hmn : m ≤ n := Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_lt i.isLt)
  have hm_lt : m < n := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) i.isLt
  have hm1 : m + 1 ≤ n := Nat.succ_le_of_lt hm_lt
  have hncast : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hu1 : u < 1 := by
    have hu_le : u ≤ (n : ℝ) * u := by nlinarith [hu, hncast]
    exact hu_le.trans_lt hnu
  have hQFin (r : ℕ) : Q r = ∏ t : Fin r, signedRoundoffFactor (α t.val) true := by
    dsimp [Q]
    exact prodRangeEqFin _
  have hαFin (r : Fin m) : |α r.val| ≤ u := by
    have hr : r.val < min i.val j.val := by simpa [m] using r.isLt
    exact (hcell r.val hr).2
  have hddiv (hji : j < i) : |ddiv| ≤ u ∧
      geppTraceLower E.stage fl i j =
        (E.stage j.castSucc i j / E.stage j.castSucc j j) * (1 + ddiv) := by
    simpa [ddiv, hji] using Classical.choose_spec (geppTrace_lowerDivisionError E i j hji)
  have hFinalCoeff : |cFinal - 1| ≤ γ := by
    by_cases hij : i ≤ j
    · have hprefix := signedRoundoffProductBound_le hu hmn hnu
        (fun r : Fin m => α r.val) (fun _ => true) hαFin
      simpa [cFinal, hij, hQFin] using hprefix
    · have hji : j < i := lt_of_not_ge hij
      obtain ⟨hd, hdiv⟩ := hddiv hji
      have hsnoc := signedRoundoffSnocBound hu hm1 hnu
        (fun r : Fin m => α r.val) hαFin hd true
      simpa [cFinal, hij, hQFin] using hsnoc
  have hFinalTerm : x m * Q m = p m * cFinal := by
    by_cases hij : i ≤ j
    · have hmEq : m = i.val := Nat.min_eq_left (Fin.le_iff_val_le_val.mp hij)
      have hidx : (⟨m, by omega⟩ : Fin n) = i := by
        apply Fin.ext
        exact hmEq
      have hstageIdx : (⟨m, by omega⟩ : Fin (n + 1)) = i.castSucc := by
        apply Fin.ext
        exact hmEq
      have hstage : x m = E.stage i.castSucc i j := by
        have hmle : m ≤ n := by omega
        simp [x, geppTraceCellStage, hmle, hstageIdx]
      have hterm : p m = geppTraceLower E.stage fl i i * geppTraceUpper E.stage i j := by
        have hm_lt' : m < n := by omega
        simp [p, geppTraceCellTerm, hm_lt', hidx]
      have hdiag : geppTraceLower E.stage fl i i = 1 := by simp [geppTraceLower]
      have hupper : geppTraceUpper E.stage i j = E.stage i.castSucc i j := by
        simp [geppTraceUpper, hij]
      rw [hstage, hterm]
      have hcFinal : cFinal = Q m := by simp [cFinal, hij]
      rw [hcFinal, hdiag, hupper]
      ring
    · have hji : j < i := lt_of_not_ge hij
      have hjval : j.val < i.val := Fin.lt_def.mp hji
      have hmEq : m = j.val := Nat.min_eq_right (Nat.le_of_lt hjval)
      have hidx : (⟨m, by omega⟩ : Fin n) = j := by
        apply Fin.ext
        exact hmEq
      have hstageIdx : (⟨m, by omega⟩ : Fin (n + 1)) = j.castSucc := by
        apply Fin.ext
        exact hmEq
      have hstage : x m = E.stage j.castSucc i j := by
        have hmle : m ≤ n := by omega
        simp [x, geppTraceCellStage, hmle, hstageIdx]
      have hterm : p m = geppTraceLower E.stage fl i j * geppTraceUpper E.stage j j := by
        have hm_lt' : m < n := by omega
        simp [p, geppTraceCellTerm, hm_lt', hidx]
      have hupper : geppTraceUpper E.stage j j = E.stage j.castSucc j j := by
        simp [geppTraceUpper]
      obtain ⟨hd, hdiv⟩ := hddiv hji
      have hpivot : E.stage j.castSucc j j ≠ 0 := E.pivot_nonzero j ⟨i, hji⟩
      have hden : 1 + ddiv ≠ 0 := by
        have hlow := (abs_le.mp hd).1
        exact ne_of_gt (by linarith [hu1])
      have hdivMul : geppTraceLower E.stage fl i j * E.stage j.castSucc j j =
          E.stage j.castSucc i j * (1 + ddiv) := by
        rw [hdiv]
        field_simp [hpivot]
      have hvalue : E.stage j.castSucc i j =
          (geppTraceLower E.stage fl i j * E.stage j.castSucc j j) * (1 + ddiv)⁻¹ := by
        rw [hdivMul]
        field_simp [hden]
      rw [hstage, hvalue, hterm, hupper]
      simp [cFinal, hij, signedRoundoffFactor]
      ring
  have hA0 : A (E.rowOrder i) j = geppTraceCellStage E i j 0 := by
    exact (E.initial i j).symm.trans (by simp [geppTraceCellStage])
  have hAexp : A (E.rowOrder i) j =
      (∑ k ∈ Finset.range m, p k * (1 + μ k) * Q k) + x m * Q m := by
    rw [hA0]
    simpa [x, p, Q, m] using hexp
  have hsumUpdate : (∑ k ∈ Finset.range m, p k * (1 + μ k) * Q k) =
      ∑ k ∈ Finset.range m, p k * c k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k < m := Finset.mem_range.mp hk
    simp [c, hkm]
    ring
  have hcm : c m = cFinal := by simp [c]
  have hAfull : A (E.rowOrder i) j = ∑ k ∈ Finset.range (m + 1), p k * c k := by
    calc
      A (E.rowOrder i) j =
          (∑ k ∈ Finset.range m, p k * (1 + μ k) * Q k) + x m * Q m := hAexp
      _ = (∑ k ∈ Finset.range m, p k * c k) + p m * cFinal := by rw [hsumUpdate, hFinalTerm]
      _ = ∑ k ∈ Finset.range (m + 1), p k * c k := by
        rw [Finset.sum_range_succ, hcm]
  have hprodRange : (geppTraceLower E.stage fl * geppTraceUpper E.stage) i j =
      ∑ k ∈ Finset.range n, p k := by
    rw [Matrix.mul_apply]
    calc
      (∑ k : Fin n, geppTraceLower E.stage fl i k * geppTraceUpper E.stage k j) =
          ∑ k : Fin n, p k.val := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [p, geppTraceCellTerm, k.isLt]
      _ = ∑ k ∈ Finset.range n, p k := (sumRangeEqFin (m := n) p).symm
  have htail : ∀ k, m + 1 ≤ k → k < n → p k = 0 := by
    intro k hmk hkn
    have hmk' : m < k := by omega
    by_cases hij : i ≤ j
    · have hmEq : m = i.val := Nat.min_eq_left (Fin.le_iff_val_le_val.mp hij)
      have hik : i < (⟨k, hkn⟩ : Fin n) := Fin.mk_lt_mk.mpr (by omega)
      have hzero := geppTraceLower_aboveZero (stage := E.stage) (fl := fl) hik
      simp [p, geppTraceCellTerm, hkn, hzero]
    · have hji : j < i := lt_of_not_ge hij
      have hjval : j.val < i.val := Fin.lt_def.mp hji
      have hmEq : m = j.val := Nat.min_eq_right (Nat.le_of_lt hjval)
      have hjk : j < (⟨k, hkn⟩ : Fin n) := Fin.mk_lt_mk.mpr (by omega)
      have hzero := geppTraceUpper_belowZero (stage := E.stage) hjk
      simp [p, geppTraceCellTerm, hkn, hzero]
  have hprodCut : (geppTraceLower E.stage fl * geppTraceUpper E.stage) i j =
      ∑ k ∈ Finset.range (m + 1), p k := by
    calc
      _ = ∑ k ∈ Finset.range n, p k := hprodRange
      _ = ∑ k ∈ Finset.range (m + 1), p k := sumRangeCutoff hm1 p htail
  have hdiff : A (E.rowOrder i) j -
      (geppTraceLower E.stage fl * geppTraceUpper E.stage) i j =
      ∑ k ∈ Finset.range (m + 1), p k * (c k - 1) := by
    rw [hAfull, hprodCut, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  have hcoeff (k : ℕ) (hk : k < m + 1) : |c k - 1| ≤ γ := by
    by_cases hkm : k < m
    · let αk : Fin k → ℝ := fun r => α r.val
      have hαk : ∀ r : Fin k, |αk r| ≤ u := by
        intro r
        exact (hcell r.val (lt_trans r.isLt hkm)).2
      have hμk : |μ k| ≤ u := (hcell k hkm).1
      have hsnoc := signedRoundoffSnocBound hu (by omega) hnu αk hαk hμk false
      have hcoef : |(1 + μ k) * Q k - 1| ≤ γ := by
        rw [hQFin k]
        simpa [αk, signedRoundoffFactor, mul_comm, γ] using hsnoc
      simpa [c, hkm] using hcoef
    · have hkeq : k = m := by omega
      subst k
      simpa [c, Nat.lt_irrefl] using hFinalCoeff
  have hzeroAbs : ∀ k, m + 1 ≤ k → k < n → |p k| = 0 := by
    intro k hmk hkn
    rw [htail k hmk hkn]
    simp
  have habsSum : (∑ k ∈ Finset.range (m + 1), |p k|) =
      ∑ k : Fin n, |geppTraceLower E.stage fl i k| * |geppTraceUpper E.stage k j| := by
    calc
      (∑ k ∈ Finset.range (m + 1), |p k|) =
          ∑ k ∈ Finset.range n, |p k| :=
        (sumRangeCutoff hm1 (fun k => |p k|) hzeroAbs).symm
      _ = ∑ k : Fin n, |p k.val| := sumRangeEqFin (m := n) (fun k => |p k|)
      _ = ∑ k : Fin n, |geppTraceLower E.stage fl i k| * |geppTraceUpper E.stage k j| := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [p, geppTraceCellTerm, k.isLt, abs_mul]
  calc
    |A (E.rowOrder i) j - (geppTraceLower E.stage fl * geppTraceUpper E.stage) i j| =
        |∑ k ∈ Finset.range (m + 1), p k * (c k - 1)| := by rw [hdiff]
    _ ≤ ∑ k ∈ Finset.range (m + 1), |p k * (c k - 1)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range (m + 1), |p k| * |c k - 1| := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [abs_mul]
    _ ≤ ∑ k ∈ Finset.range (m + 1), |p k| * γ := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (hcoeff k (Finset.mem_range.mp hk)) (abs_nonneg _)
    _ = γ * (∑ k ∈ Finset.range (m + 1), |p k|) := by rw [← Finset.sum_mul]; ring
    _ = γ * (∑ k : Fin n, |geppTraceLower E.stage fl i k| * |geppTraceUpper E.stage k j|) := by rw [habsSum]

/-- Componentwise backward stability of a successful GEPP run under the operation-level standard model.
The row-permuted input is `A (E.rowOrder i) j`; `Δ` is the perturbation in `PA + Δ = L*U`. -/
@[book_ref "na-thm-gepp-backward"]
theorem geppTrace_backwardPerturbation {n : ℕ} {F : Set ℝ} {Nmin Nmax u : ℝ}
    {fl : ℝ → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (E : GEPPTrace F Nmin Nmax u fl A) (hu : 0 ≤ u) (hnu : (n : ℝ) * u < 1) :
    ∃ Δ : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, A (E.rowOrder i) j + Δ i j =
        (geppTraceLower E.stage fl * geppTraceUpper E.stage) i j) ∧
      (∀ i j, |Δ i j| ≤
        ((n : ℝ) * u) / (1 - (n : ℝ) * u) *
          (∑ k : Fin n, |geppTraceLower E.stage fl i k| * |geppTraceUpper E.stage k j|)) := by
  classical
  refine ⟨fun i j => (geppTraceLower E.stage fl * geppTraceUpper E.stage) i j - A (E.rowOrder i) j, ?_, ?_⟩
  · intro i j
    ring
  · intro i j
    have hb := geppTrace_componentwiseBackwardBound E hu hnu i j
    calc
      |(geppTraceLower E.stage fl * geppTraceUpper E.stage) i j - A (E.rowOrder i) j| =
          |A (E.rowOrder i) j - (geppTraceLower E.stage fl * geppTraceUpper E.stage) i j| := by
        rw [show (geppTraceLower E.stage fl * geppTraceUpper E.stage) i j - A (E.rowOrder i) j =
          -(A (E.rowOrder i) j - (geppTraceLower E.stage fl * geppTraceUpper E.stage) i j) by ring]
        rw [abs_neg]
      _ ≤ ((n : ℝ) * u) / (1 - (n : ℝ) * u) *
          (∑ k : Fin n, |geppTraceLower E.stage fl i k| * |geppTraceUpper E.stage k j|) := hb

/-- The ordered eigenvalues of the square of a positive symmetric operator are the
squares of its ordered eigenvalues. -/
private theorem positive_eigenvalues_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
    (S : E →ₗ[ℝ] E) (hS : S.IsPositive) (hn : Module.finrank ℝ E = n) :
    (hS.isSymmetric.pow 2).eigenvalues hn = fun i => (hS.isSymmetric.eigenvalues hn i) ^ 2 := by
  let hT := hS.isSymmetric
  let hT2 := hT.pow 2
  let b := (hT.eigenvectorBasis hn).toBasis
  have hmatrix : LinearMap.toMatrix b b (S ^ 2) =
      Matrix.diagonal (fun i => (hT.eigenvalues hn i) ^ 2) := by
    rw [← LinearMap.toMatrix_pow (v₁ := b) S 2, hT.toMatrix_eigenvectorBasis hn]
    simp [Matrix.diagonal_pow]
  have hchar : (S ^ 2).charpoly =
      ∏ i : Fin n, (Polynomial.X - Polynomial.C ((hT.eigenvalues hn i) ^ 2)) := by
    rw [← (S ^ 2).charpoly_toMatrix b, hmatrix]
    simp [Matrix.charpoly_diagonal]
  have hrootsSq : (S ^ 2).charpoly.roots =
      Multiset.map (fun i : Fin n => (hT.eigenvalues hn i) ^ 2) Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr (fun i hi => Polynomial.X_sub_C_ne_zero _)
  have hrootsEvals := hT2.roots_charpoly_eq_eigenvalues hn
  have hperm : List.Perm (List.ofFn (hT2.eigenvalues hn))
      (List.ofFn (fun i : Fin n => (hT.eigenvalues hn i) ^ 2)) := by
    apply Multiset.coe_eq_coe.mp
    calc
      (List.ofFn (hT2.eigenvalues hn) : Multiset ℝ) = (S ^ 2).charpoly.roots := by
        simpa [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
          RCLike.ofReal, Algebra.algebraMap_self, RingHom.id_apply] using hrootsEvals.symm
      _ = Multiset.map (fun i : Fin n => (hT.eigenvalues hn i) ^ 2) Finset.univ.val := hrootsSq
      _ = (List.ofFn (fun i : Fin n => (hT.eigenvalues hn i) ^ 2) : Multiset ℝ) := by
        simp only [Fin.univ_val_map]
  have hsorted : Antitone (fun i : Fin n => (hT.eigenvalues hn i) ^ 2) := by
    intro i j hij
    have hi := hS.nonneg_eigenvalues hn i
    have hj := hS.nonneg_eigenvalues hn j
    nlinarith [hT.eigenvalues_antitone hn hij]
  have hseq := hperm.eq_of_sortedGE
    (hT2.eigenvalues_antitone hn).sortedGE_ofFn hsorted.sortedGE_ofFn
  exact List.ofFn_inj.mp hseq

/-- The singular values of a Gram operator are the squared singular values of its map. -/
private theorem singularValues_adjoint_comp_self {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}
    (T : E →ₗ[ℝ] F) (hn : Module.finrank ℝ E = n) (i : Fin n) :
    (T.adjoint.comp T).singularValues i = (T.singularValues i) ^ 2 := by
  let S : E →ₗ[ℝ] E := T.adjoint.comp T
  have hSpos : S.IsPositive := LinearMap.isPositive_adjoint_comp_self T
  have hSsym : S.IsSymmetric := hSpos.isSymmetric
  have hSsquare := positive_eigenvalues_sq S hSpos hn
  have hAdj : LinearMap.adjoint S ∘ₗ S = S ^ 2 := by
    rw [hSsym.adjoint_eq, ← Module.End.mul_eq_comp, pow_two]
  have hEig : S.isSymmetric_adjoint_comp_self.eigenvalues hn i =
      (hSpos.isSymmetric.pow 2).eigenvalues hn i := by
    have hsub :
        (⟨LinearMap.adjoint S ∘ₗ S, S.isSymmetric_adjoint_comp_self⟩ :
          {A : E →ₗ[ℝ] E // A.IsSymmetric}) = ⟨S ^ 2, hSpos.isSymmetric.pow 2⟩ :=
      Subtype.ext hAdj
    exact congrArg (fun A : {A : E →ₗ[ℝ] E // A.IsSymmetric} => A.property.eigenvalues hn i) hsub
  calc
    S.singularValues i = Real.sqrt (S.isSymmetric_adjoint_comp_self.eigenvalues hn i) :=
      S.singularValues_fin hn i
    _ = Real.sqrt ((hSpos.isSymmetric.pow 2).eigenvalues hn i) := by rw [hEig]
    _ = Real.sqrt ((hSpos.isSymmetric.eigenvalues hn i) ^ 2) := by rw [hSsquare]
    _ = hSpos.isSymmetric.eigenvalues hn i := Real.sqrt_sq (hSpos.nonneg_eigenvalues hn i)
    _ = (T.singularValues i) ^ 2 := by rw [T.sq_singularValues_fin hn i]

private theorem euclideanGramMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Matrix.transpose A * A).toEuclideanLin = A.toEuclideanLin.adjoint.comp A.toEuclideanLin := by
  calc
    (Matrix.transpose A * A).toEuclideanLin = (Matrix.conjTranspose A * A).toEuclideanLin := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial A]
    _ = (Matrix.conjTranspose A).toEuclideanLin.comp A.toEuclideanLin := by
      simp [Matrix.toEuclideanLin]
    _ = A.toEuclideanLin.adjoint.comp A.toEuclideanLin := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

/-- The rectangular 2-norm condition number, defined for full-column-rank matrices with
nonempty domain using the largest and smallest domain singular values. -/
noncomputable def kappa2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (_hfull : Function.Injective A.toEuclideanLin) (_hn : 0 < n) : ℝ :=
  A.toEuclideanLin.singularValues 0 / A.toEuclideanLin.singularValues (n - 1)

/-- Full column rank and a nonempty domain make the smallest domain singular value positive. -/
theorem kappa2_minSingularValue_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hfull : Function.Injective A.toEuclideanLin) (hn : 0 < n) :
    0 < A.toEuclideanLin.singularValues (n - 1) := by
  have hlast : n - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  exact (A.toEuclideanLin.injective_iff_forall_lt_finrank_singularValues_pos.mp hfull)
    (n - 1) hlast

/-- The normal-equations condition-number identity. This isolates the exact identity from the
separate qualitative floating-point accuracy claim in the textbook proposition. -/
theorem leastSquares_normalEquation_conditionNumber {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hn : 0 < n) (_hmn : n ≤ m)
    (hfull : Function.Injective A.toEuclideanLin) :
    kappa2 (Matrix.transpose A * A)
        (by
          rw [euclideanGramMap A]
          exact (LinearMap.adjoint_comp_self_injective_iff A.toEuclideanLin).2 hfull) hn =
      (kappa2 A hfull hn) ^ 2 := by
  have hGram := euclideanGramMap A
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have htop : (A.toEuclideanLin.adjoint.comp A.toEuclideanLin).singularValues 0 =
      (A.toEuclideanLin.singularValues 0) ^ 2 := by
    simpa using singularValues_adjoint_comp_self A.toEuclideanLin hdim ⟨0, hn⟩
  have hlast : n - 1 < n := by omega
  have hbottom : (A.toEuclideanLin.adjoint.comp A.toEuclideanLin).singularValues (n - 1) =
      (A.toEuclideanLin.singularValues (n - 1)) ^ 2 := by
    simpa using singularValues_adjoint_comp_self A.toEuclideanLin hdim ⟨n - 1, hlast⟩
  unfold kappa2
  rw [hGram, htop, hbottom, ← div_pow]


end NumericalAnalysis.NumericalLinearAlgebra

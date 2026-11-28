module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace NumericalAnalysis.ConditioningAndStability

open scoped Matrix.Norms.L2Operator

/-- The induced norm of a continuous linear map, i.e. its operator norm. -/
@[book_ref "na-def-matrix-norm"]
noncomputable def inducedMatrixNorm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) : ℝ := ‖A‖

/-- Consistency of the induced norm with matrix-vector multiplication. -/
@[book_ref "na-def-matrix-norm"]
theorem inducedMatrixNorm_consistent {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (x : E) :
    ‖A x‖ ≤ inducedMatrixNorm A * ‖x‖ := by
  exact A.le_opNorm x

/-- Submultiplicativity of induced operator norms. -/
@[book_ref "na-def-matrix-norm"]
theorem inducedMatrixNorm_submultiplicative {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : F →L[ℝ] G) (B : E →L[ℝ] F) :
    inducedMatrixNorm (A.comp B) ≤ inducedMatrixNorm A * inducedMatrixNorm B := by
  exact A.opNorm_comp_le B

/-- The Euclidean induced matrix norm, i.e. the matrix 2-norm. -/
@[book_ref "na-def-matrix-norm"]
noncomputable def matrixTwoNorm {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : ℝ := ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A‖

/-- Euclidean induced matrix norms of diagonal matrices are the maximum modulus of their
diagonal entries. -/
@[book_ref "na-def-matrix-norm"]
theorem matrixTwoNorm_diagonal {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℝ) :
    matrixTwoNorm (Matrix.diagonal v) = ‖v‖ := by
  change ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) (Matrix.diagonal v)‖ = ‖v‖
  rw [Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]

/-- The maximum column-sum norm for a two-by-two matrix. -/
@[book_ref "na-def-matrix-norm"]
def matrixOneNormTwoByTwo (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  max (|A 0 0| + |A 1 0|) (|A 0 1| + |A 1 1|)

/-- The maximum row-sum norm for a two-by-two matrix. -/
@[book_ref "na-def-matrix-norm"]
def matrixInfinityNormTwoByTwo (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  max (|A 0 0| + |A 0 1|) (|A 1 0| + |A 1 1|)

/-- The Frobenius norm for a two-by-two matrix. -/
@[book_ref "na-def-matrix-norm"]
noncomputable def frobeniusNormTwoByTwo (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  Real.sqrt (A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2)

/-- The matrix in the worked norm computation. -/
def normExampleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = 0 then (if j = 0 then 1 else -2) else (if j = 0 then 3 else 0)

/-- Exact one-, infinity-, and Frobenius-norm values in the worked example. -/
@[book_ref "na-ex-matrix-norms"]
theorem matrix_norm_example_values :
    matrixOneNormTwoByTwo normExampleMatrix = 4 ∧
      matrixInfinityNormTwoByTwo normExampleMatrix = 3 ∧
      frobeniusNormTwoByTwo normExampleMatrix = Real.sqrt 14 := by
  norm_num [matrixOneNormTwoByTwo, matrixInfinityNormTwoByTwo,
    frobeniusNormTwoByTwo, normExampleMatrix]

/-- The Euclidean norm of the identity matrix is one in dimension two. -/
@[book_ref "na-def-matrix-norm"]
theorem matrixTwoNorm_identity_two : matrixTwoNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal (fun _ : Fin 2 => (1 : ℝ)) by
    ext i j
    simp]
  rw [matrixTwoNorm_diagonal]
  norm_num

/-- In dimension two the Frobenius norm of the identity is √2, hence differs from the
induced Euclidean norm. -/
@[book_ref "na-def-matrix-norm"]
theorem frobenius_identity_two :
    frobeniusNormTwoByTwo (1 : Matrix (Fin 2) (Fin 2) ℝ) = Real.sqrt 2 ∧
      Real.sqrt 2 ≠ 1 := by
  constructor
  · norm_num [frobeniusNormTwoByTwo, Matrix.one_apply]
  · norm_num

/-- The scalar absolute condition number is the operator norm of the derivative. -/
@[book_ref "na-def-condition"]
noncomputable def absoluteConditionNumber {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (DF : E →L[ℝ] F) : ℝ := ‖DF‖

/-- The normwise relative condition number, on the domain where input and output are nonzero. -/
@[book_ref "na-def-condition"]
noncomputable def relativeConditionNumber {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : E) (y : F) (DF : E →L[ℝ] F) (_hd : d ≠ 0) (_hy : y ≠ 0) : ℝ :=
  (‖d‖ / ‖y‖) * ‖DF‖

/-- Subtraction as a continuous linear map on the max-norm product `ℝ × ℝ`. -/
@[book_ref "na-ex-subtraction-cond"]
def scalarSubtractionMap : ℝ × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Subtraction has induced operator norm two for the infinity norm on its input. -/
@[book_ref "na-ex-subtraction-cond"]
theorem scalarSubtractionMap_norm : ‖scalarSubtractionMap‖ = 2 := by
  apply le_antisymm
  · calc
      ‖scalarSubtractionMap‖ ≤
          ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ + ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ :=
        norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add
        (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ)
        (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)
      _ = 2 := by norm_num
  · have h := scalarSubtractionMap.le_opNorm (1, -1)
    have heval : scalarSubtractionMap (1, -1) = 2 := by norm_num [scalarSubtractionMap]
    have hnorm : ‖((1 : ℝ), (-1 : ℝ))‖ = 1 := by norm_num [Prod.norm_def]
    rw [heval, hnorm] at h
    simpa using h

/-- Relative conditioning of scalar subtraction in the infinity input norm. -/
@[book_ref "na-ex-subtraction-cond"]
theorem scalarSubtraction_relative_condition {a b : ℝ} (hab : a ≠ b) :
    relativeConditionNumber (a, b) (a - b) scalarSubtractionMap
      (by
        intro h
        have ha : a = 0 := by simpa using congrArg Prod.fst h
        have hb : b = 0 := by simpa using congrArg Prod.snd h
        exact hab (by rw [ha, hb]))
      (sub_ne_zero.mpr hab) = (2 * max |a| |b|) / |a - b| := by
  rw [relativeConditionNumber, scalarSubtractionMap_norm]
  simp [Prod.norm_def]
  ring

/-- The induced 2-norm condition number of a linear equivalence. -/
@[book_ref "na-def-matrix-cond"]
noncomputable def linearConditionNumber {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E ≃L[ℝ] E) : ℝ :=
  ‖(A : E →L[ℝ] E)‖ * ‖(A.symm : E →L[ℝ] E)‖

/-- Neumann perturbation for a bounded linear operator on a complete nontrivial real normed
space: `I + T` is invertible, its inverse is the geometric series, and its norm has the
standard bound. -/
@[book_ref "na-lem-neumann"]
theorem neumann_perturbation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (hT : ‖T‖ < 1) :
    IsUnit (1 + T) ∧
      (Units.oneSub (-T) (by simpa using hT)).inv = (∑' k : ℕ, (-T) ^ k) ∧
      ‖∑' k : ℕ, (-T) ^ k‖ ≤ (1 - ‖T‖)⁻¹ := by
  have hneg : ‖-T‖ < 1 := by simpa using hT
  constructor
  · have hunit := IsUnit.one_sub_of_norm_lt_one (x := -T) hneg
    simpa using hunit
  constructor
  · rfl
  · have hsum := tsum_geometric_le_of_norm_lt_one (-T) hneg
    have hnormId : ‖(1 : E →L[ℝ] E)‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro x
      simp
    calc
      ‖∑' k : ℕ, (-T) ^ k‖ ≤
          ‖(1 : E →L[ℝ] E)‖ - 1 + (1 - ‖T‖)⁻¹ := by simpa [norm_neg] using hsum
      _ ≤ (1 - ‖T‖)⁻¹ := by linarith

/-- The normwise linear backward error: the infimum of common relative perturbation bounds
for the matrix and right-hand side. -/
@[book_ref "na-def-backward"]
noncomputable def normwiseBackwardError {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (b xhat : E) (_hA : A ≠ 0) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧
    ∃ δA : E →L[ℝ] E, ∃ δb : E,
      (A + δA) xhat = b + δb ∧
        ‖δA‖ ≤ ε * ‖A‖ ∧ ‖δb‖ ≤ ε * ‖b‖}

/-- The Rigal–Gaches formula for the normwise backward error of a linear system. -/
@[book_ref "na-prop-rigal-gaches"]
theorem normwiseBackwardError_rigal_gaches {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E →L[ℝ] E) (b xhat : E) (hA : A ≠ 0)
    (hden : ‖A‖ * ‖xhat‖ + ‖b‖ ≠ 0) :
    normwiseBackwardError A b xhat hA =
      ‖b - A xhat‖ / (‖A‖ * ‖xhat‖ + ‖b‖) := by
  classical
  let D : ℝ := ‖A‖ * ‖xhat‖ + ‖b‖
  let r : E := b - A xhat
  let η : ℝ := ‖r‖ / D
  have hDne : D ≠ 0 := by simpa [D] using hden
  have hDnonneg : 0 ≤ D := by dsimp [D]; positivity
  have hD : 0 < D := lt_of_le_of_ne hDnonneg (Ne.symm hDne)
  have hη : 0 ≤ η := by
    dsimp [η]
    exact div_nonneg (norm_nonneg _) (le_of_lt hD)
  let S : Set ℝ := {ε : ℝ | 0 ≤ ε ∧ ∃ δA : E →L[ℝ] E, ∃ δb : E,
    (A + δA) xhat = b + δb ∧ ‖δA‖ ≤ ε * ‖A‖ ∧ ‖δb‖ ≤ ε * ‖b‖}
  unfold normwiseBackwardError
  change sInf S = η
  have hlower : ∀ ε ∈ S, η ≤ ε := by
    intro ε hε
    rcases hε with ⟨hεnonneg, δA, δb, hnear, hApert, hbpert⟩
    have hnear' : A xhat + δA xhat = b + δb := by
      simpa using hnear
    have hr : b - A xhat = δA xhat - δb := by
      calc
        b - A xhat = (A xhat + δA xhat) - A xhat - δb := by
          rw [hnear']
          abel
        _ = δA xhat - δb := by abel
    have hres : ‖b - A xhat‖ ≤ ε * D := by
      calc
        ‖b - A xhat‖ = ‖δA xhat - δb‖ := by rw [hr]
        _ ≤ ‖δA xhat‖ + ‖δb‖ := norm_sub_le _ _
        _ ≤ ‖δA‖ * ‖xhat‖ + ‖δb‖ :=
          add_le_add (δA.le_opNorm xhat) le_rfl
        _ ≤ (ε * ‖A‖) * ‖xhat‖ + ε * ‖b‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hApert (norm_nonneg _)) hbpert
        _ = ε * D := by
          dsimp [D]
          ring
    dsimp [η]
    exact (div_le_iff₀ hD).2 hres
  have hmem : η ∈ S := by
    refine ⟨hη, ?_⟩
    by_cases hx : xhat = 0
    · refine ⟨0, -r, ?_, ?_, ?_⟩
      · simp [r, hx]
      · simpa using mul_nonneg hη (norm_nonneg A)
      · have hbn : b ≠ 0 := by
          intro hb0
          apply hDne
          simp [D, hx, hb0]
        have hbnorm : 0 < ‖b‖ := norm_pos_iff.mpr hbn
        have hrb : r = b := by simp [r, hx]
        have hηone : η = 1 := by
          dsimp [η, D]
          rw [hrb, hx]
          simp only [norm_zero, mul_zero, zero_add]
          exact div_self hbnorm.ne'
        rw [norm_neg, hrb, hηone]
        simp
    · obtain ⟨w, hw_norm, hw_eval⟩ :=
        exists_dual_vector ℝ xhat (norm_ne_zero_iff.mpr hx)
      let δA : E →L[ℝ] E := (‖A‖ / D) • ContinuousLinearMap.smulRight w r
      let δb : E := -((‖b‖ / D) • r)
      have hDA_apply : δA xhat = ((‖A‖ / D) * ‖xhat‖) • r := by
        simp [δA, ContinuousLinearMap.smulRight_apply, hw_eval, smul_smul]
      have hcoef : (‖A‖ / D) * ‖xhat‖ + ‖b‖ / D = 1 := by
        dsimp [D]
        field_simp [hD.ne']
      have hrel : b - A xhat = δA xhat - δb := by
        rw [hDA_apply]
        dsimp [δb]
        calc
          b - A xhat = (1 : ℝ) • r := by simp [r]
          _ = ((‖A‖ / D) * ‖xhat‖ + ‖b‖ / D) • r := by rw [hcoef]
          _ = ((‖A‖ / D) * ‖xhat‖) • r + (‖b‖ / D) • r := by rw [add_smul]
          _ = ((‖A‖ / D) * ‖xhat‖) • r - (-((‖b‖ / D) • r)) := by simp
      have hnear : (A + δA) xhat = b + δb := by
        change A xhat + δA xhat = b + δb
        have hDAx : δA xhat = b - A xhat + δb := by
          calc
            δA xhat = (δA xhat - δb) + δb := by abel
            _ = b - A xhat + δb := by rw [← hrel]
        rw [hDAx]
        abel
      have hnormDA : ‖δA‖ = η * ‖A‖ := by
        calc
          ‖δA‖ = ‖‖A‖ / D‖ * ‖ContinuousLinearMap.smulRight w r‖ := by
            simp [δA, norm_smul]
          _ = (‖A‖ / D) * ‖r‖ := by
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (le_of_lt hD))]
            rw [ContinuousLinearMap.norm_smulRight_apply, hw_norm]
            simp
          _ = η * ‖A‖ := by
            dsimp [η]
            field_simp [hD.ne']
      have hnormDb : ‖δb‖ = η * ‖b‖ := by
        calc
          ‖δb‖ = ‖(‖b‖ / D) • r‖ := by simp [δb]
          _ = ‖‖b‖ / D‖ * ‖r‖ := norm_smul _ _
          _ = (‖b‖ / D) * ‖r‖ := by
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (le_of_lt hD))]
          _ = η * ‖b‖ := by
            dsimp [η]
            field_simp [hD.ne']
      exact ⟨δA, δb, hnear, le_of_eq hnormDA, le_of_eq hnormDb⟩
  have hSbdd : BddBelow S := ⟨0, by
    intro ε hε
    exact hε.1⟩
  have hSnonempty : S.Nonempty := ⟨η, hmem⟩
  apply le_antisymm
  · exact csInf_le hSbdd hmem
  · exact le_csInf hSnonempty hlower

/-- Zero data and a zero computed solution have zero normwise backward error. -/
theorem normwiseBackwardError_zero_data {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : E →L[ℝ] E) (hA : A ≠ 0) :
    normwiseBackwardError A (0 : E) 0 hA = 0 := by
  classical
  let S : Set ℝ := {ε : ℝ | 0 ≤ ε ∧ ∃ δA : E →L[ℝ] E, ∃ δb : E,
    (A + δA) 0 = (0 : E) + δb ∧ ‖δA‖ ≤ ε * ‖A‖ ∧ ‖δb‖ ≤ ε * ‖(0 : E)‖}
  unfold normwiseBackwardError
  change sInf S = 0
  have hzero : 0 ∈ S := by
    refine ⟨le_rfl, (0 : E →L[ℝ] E), (0 : E), ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
  have hSbdd : BddBelow S := ⟨0, by
    intro ε hε
    exact hε.1⟩
  have hSnonempty : S.Nonempty := ⟨0, hzero⟩
  apply le_antisymm
  · exact csInf_le hSbdd hzero
  · exact le_csInf hSnonempty (by
      intro ε hε
      exact hε.1)

/-- Normwise backward stability: for all sufficiently small unit roundoffs and all nonzero
admissible inputs, the computed output solves a nearby problem with a uniform dimension-scaled
relative perturbation bound. -/
@[book_ref "na-def-backward"]
def normwiseBackwardStable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] (D : Set E) (Fhat F : E → F) (dimensionFactor : ℕ → ℝ)
    (n : ℕ) (uThreshold C : ℝ) : Prop :=
  0 < C ∧ ∀ u : ℝ, 0 < u → u ≤ uThreshold → ∀ d : E, d ∈ D → d ≠ 0 →
    ∃ δd : E, Fhat d = F (d + δd) ∧
      ‖δd‖ ≤ C * dimensionFactor n * u * ‖d‖

/-- The matrix condition number, with value infinity at singular matrices. The matrix norm is
the Euclidean induced norm. -/
@[book_ref "na-def-matrix-cond"]
noncomputable def matrixConditionNumber {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : ENNReal := by
  classical
  exact if hA : IsUnit A then
    ENNReal.ofReal ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A‖ *
      ENNReal.ofReal ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) ((Classical.choose hA)⁻¹).val‖
  else ⊤

/-- Singular matrices have infinite condition number by convention. -/
@[book_ref "na-def-matrix-cond"]
theorem matrixConditionNumber_singular {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : ¬ IsUnit A) : matrixConditionNumber A = ⊤ := by
  simp [matrixConditionNumber, hA]

/-- On invertible matrices, the condition number is the product of the matrix and inverse norms. -/
@[book_ref "na-def-matrix-cond"]
theorem matrixConditionNumber_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (hA : IsUnit A) :
    matrixConditionNumber A =
      ENNReal.ofReal ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A‖ *
        ENNReal.ofReal ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) ((Classical.choose hA)⁻¹).val‖ := by
  simp [matrixConditionNumber, hA]

/-- The residual-to-forward-error estimate for an invertible linear solution map. -/
@[book_ref "na-prop-residual"]
theorem residual_forward_error_bound {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E ≃L[ℝ] F) (x xhat : E) (hb : A x ≠ 0) :
    ‖x - xhat‖ / ‖x‖ ≤
      (‖(A : E →L[ℝ] F)‖ * ‖(A.symm : F →L[ℝ] E)‖) *
        (‖A x - A xhat‖ / ‖A x‖) := by
  have hx : x ≠ 0 := by
    intro hx
    subst x
    exact hb (by simp)
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hbn : 0 < ‖A x‖ := norm_pos_iff.mpr hb
  have herror : ‖x - xhat‖ ≤ ‖(A.symm : F →L[ℝ] E)‖ * ‖A x - A xhat‖ := by
    have hmap : (A.symm : F →L[ℝ] E) (A x - A xhat) = x - xhat := by
      simp [map_sub]
    rw [← hmap]
    exact (A.symm : F →L[ℝ] E).le_opNorm _
  have hsolution : ‖A x‖ ≤ ‖(A : E →L[ℝ] F)‖ * ‖x‖ :=
    (A : E →L[ℝ] F).le_opNorm x
  have hratio : ‖A x - A xhat‖ / ‖x‖ ≤
      ‖(A : E →L[ℝ] F)‖ * ‖A x - A xhat‖ / ‖A x‖ := by
    rw [div_le_div_iff₀ hxn hbn]
    nlinarith [norm_nonneg (A x - A xhat), norm_nonneg (A : E →L[ℝ] F)]
  calc
    ‖x - xhat‖ / ‖x‖ ≤
        (‖(A.symm : F →L[ℝ] E)‖ * ‖A x - A xhat‖) / ‖x‖ :=
      div_le_div_of_nonneg_right herror (norm_nonneg x)
    _ = ‖(A.symm : F →L[ℝ] E)‖ * (‖A x - A xhat‖ / ‖x‖) := by ring
    _ ≤ ‖(A.symm : F →L[ℝ] E)‖ *
        (‖(A : E →L[ℝ] F)‖ * ‖A x - A xhat‖ / ‖A x‖) :=
      mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
    _ = (‖(A : E →L[ℝ] F)‖ * ‖(A.symm : F →L[ℝ] E)‖) *
        (‖A x - A xhat‖ / ‖A x‖) := by ring

/-- Euclidean 2-norm of a real vector with two coordinates. -/
noncomputable def vectorTwoNormTwoByTwo (v : Fin 2 → ℝ) : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)

/-- Right-hand side and residual in exercise 2.1. -/
noncomputable def exercise21RightHandSide : Fin 2 → ℝ :=
  fun i => if i = 0 then 1 else 1 / (10 : ℝ) ^ 8

noncomputable def exercise21Residual : Fin 2 → ℝ :=
  fun i => if i = 0 then 0 else 1 / (10 : ℝ) ^ 12

noncomputable def exercise21Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun i => if i = 0 then (1 : ℝ) else 1 / (10 : ℝ) ^ 8)

/-- Exact residual, right-hand-side, and condition-number data from exercise 2.1. -/
@[book_ref "na-ex-2-1"]
theorem exercise_2_1_numeric_data :
    vectorTwoNormTwoByTwo exercise21Residual = 1 / (10 : ℝ) ^ 12 ∧
      vectorTwoNormTwoByTwo exercise21RightHandSide =
        Real.sqrt (1 + (1 / (10 : ℝ) ^ 8) ^ 2) ∧
      matrixTwoNorm exercise21Matrix = 1 ∧
      matrixTwoNorm (Matrix.diagonal (fun i : Fin 2 =>
        if i = 0 then (1 : ℝ) else (10 : ℝ) ^ 8)) = (10 : ℝ) ^ 8 := by
  have hsmall : ‖(fun i : Fin 2 => if i = 0 then (1 : ℝ) else 1 / (10 : ℝ) ^ 8)‖ = 1 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      fin_cases i <;> norm_num
    · calc
        1 = ‖(fun i : Fin 2 => if i = 0 then (1 : ℝ) else 1 / (10 : ℝ) ^ 8) 0‖ := by norm_num
        _ ≤ ‖fun i : Fin 2 => if i = 0 then (1 : ℝ) else 1 / (10 : ℝ) ^ 8‖ := norm_le_pi_norm (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 1 / (10 : ℝ) ^ 8) (0 : Fin 2)
  have hlarge : ‖(fun i : Fin 2 => if i = 0 then (1 : ℝ) else (10 : ℝ) ^ 8)‖ = (10 : ℝ) ^ 8 := by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      fin_cases i <;> norm_num
    · calc
        (10 : ℝ) ^ 8 = ‖(fun i : Fin 2 => if i = 0 then (1 : ℝ) else (10 : ℝ) ^ 8) 1‖ := by norm_num
        _ ≤ ‖fun i : Fin 2 => if i = 0 then (1 : ℝ) else (10 : ℝ) ^ 8‖ := norm_le_pi_norm (fun i : Fin 2 => if i = 0 then (1 : ℝ) else (10 : ℝ) ^ 8) (1 : Fin 2)
  constructor
  · norm_num [vectorTwoNormTwoByTwo, exercise21Residual]
  constructor
  · norm_num [vectorTwoNormTwoByTwo, exercise21RightHandSide]
  constructor
  · rw [exercise21Matrix, matrixTwoNorm_diagonal, hsmall]
  · rw [matrixTwoNorm_diagonal, hlarge]

/-- The proposition's forward-error upper bound for the numbers in exercise 2.1. -/
@[book_ref "na-ex-2-1"]
theorem exercise_2_1_forward_bound_value :
    (10 : ℝ) ^ 8 *
        ((1 / (10 : ℝ) ^ 12) / Real.sqrt (1 + (1 / (10 : ℝ) ^ 8) ^ 2)) =
      (1 / (10 : ℝ) ^ 4) / Real.sqrt (1 + (1 / (10 : ℝ) ^ 8) ^ 2) := by
  ring

/-- Direct substitution verifies the exact solution in exercise 2.2. -/
@[book_ref "na-ex-2-2"]
theorem exercise_2_2_exact_solution (ε : ℝ) :
    1 + 1 = 2 ∧ 1 + (1 + ε) * 1 = 2 + ε := by
  constructor <;> ring

/-- A perturbation `δ` of the second right-hand-side entry changes the second solution
coordinate by `δ / ε`. -/
@[book_ref "na-ex-2-2"]
theorem exercise_2_2_perturbation_amplification {ε δ x₁ x₂ : ℝ}
    (hε : ε ≠ 0) (h₁ : x₁ + x₂ = 2)
    (h₂ : x₁ + (1 + ε) * x₂ = 2 + ε + δ) :
    x₂ = 1 + δ / ε := by
  have hdiff : ε * x₂ = ε + δ := by linarith
  field_simp [hε]
  nlinarith

/-- The maximum absolute row sum of a real two-by-two matrix. -/
def infinityNormTwoByTwo (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  max (|A 0 0| + |A 0 1|) (|A 1 0| + |A 1 1|)

/-- The matrix in the ill-conditioning example, parameterized by its small determinant. -/
def illConditionedMatrix (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = 0 then (1 : ℝ) else if j = 0 then 1 else 1 + ε

/-- Explicit inverse candidate for the ill-conditioned matrix. -/
noncomputable def illConditionedInverse (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = 0 then (if j = 0 then (1 + ε) / ε else -1 / ε)
    else (if j = 0 then -1 / ε else 1 / ε)

/-- Right-hand side and exact/computed vectors in the ill-conditioned example. -/
noncomputable def illConditionedRhs (ε : ℝ) : Fin 2 → ℝ :=
  fun i => if i = 0 then 2 else 2 + ε

def illConditionedExactSolution : Fin 2 → ℝ := fun _ => 1
def illConditionedComputedSolution : Fin 2 → ℝ := fun i => if i = 0 then 2 else 0

/-- The exact vector solves the displayed two-by-two system. -/
@[book_ref "na-ex-ill-conditioned"]
theorem illConditioned_exact_solution (ε : ℝ) :
    Matrix.mulVec (illConditionedMatrix ε) illConditionedExactSolution = illConditionedRhs ε := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, illConditionedMatrix, illConditionedExactSolution,
    illConditionedRhs] <;> ring

/-- The printed inverse is a two-sided matrix inverse when ε is nonzero. -/
@[book_ref "na-ex-ill-conditioned"]
theorem illConditioned_inverse (ε : ℝ) (hε : ε ≠ 0) :
    illConditionedMatrix ε * illConditionedInverse ε = 1 ∧
      illConditionedInverse ε * illConditionedMatrix ε = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, illConditionedMatrix, illConditionedInverse, Fin.sum_univ_succ] <;>
    field_simp [hε] <;> ring

/-- For positive ε below one, the infinity norms in the worked example have the exact
values stated in the chapter. -/
@[book_ref "na-ex-ill-conditioned"]
theorem illConditioned_infinity_norms (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    infinityNormTwoByTwo (illConditionedMatrix ε) = 2 + ε ∧
      infinityNormTwoByTwo (illConditionedInverse ε) = (2 + ε) / ε := by
  constructor
  · change max (abs (1 : ℝ) + abs (1 : ℝ)) (abs (1 : ℝ) + abs (1 + ε)) = 2 + ε
    rw [abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ)), abs_of_nonneg (by linarith : 0 ≤ 1 + ε)]
    have hsum₁ : (1 : ℝ) + 1 = 2 := by norm_num
    have hsum₂ : (1 : ℝ) + (1 + ε) = 2 + ε := by ring
    rw [hsum₁, hsum₂]
    exact max_eq_right (by linarith)
  · change max (abs ((1 + ε) / ε) + abs (-1 / ε)) (abs (-1 / ε) + abs (1 / ε)) = (2 + ε) / ε
    have hfirst : 0 ≤ (1 + ε) / ε := div_nonneg (by linarith) hε.le
    have hneg : -1 / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hε.le
    simp only [abs_of_nonneg hfirst, abs_of_nonpos hneg]
    have hdouble : -(-1 / ε) = 1 / ε := by ring
    rw [hdouble, abs_of_pos (one_div_pos.mpr hε)]
    have hrow₁ : (1 + ε) / ε + 1 / ε = (2 + ε) / ε := by
      field_simp [ne_of_gt hε]
      ring
    have hrow₂ : 1 / ε + 1 / ε ≤ (2 + ε) / ε := by
      field_simp [ne_of_gt hε]
      nlinarith [hε]
    rw [hrow₁]
    exact max_eq_left hrow₂

/-- Maximum-coordinate norm for two-dimensional real vectors. -/
def vectorInfinityNormTwoByTwo (v : Fin 2 → ℝ) : ℝ := max |v 0| |v 1|

noncomputable def illConditionedResidual (ε : ℝ) : Fin 2 → ℝ :=
  illConditionedRhs ε - Matrix.mulVec (illConditionedMatrix ε) illConditionedComputedSolution

/-- The example has a relative residual tending to zero while its relative forward error
remains one. -/
@[book_ref "na-ex-ill-conditioned"]
theorem illConditioned_error_data (ε : ℝ) (hε : 0 < ε) :
    vectorInfinityNormTwoByTwo (illConditionedResidual ε) = ε ∧
      vectorInfinityNormTwoByTwo (illConditionedComputedSolution - illConditionedExactSolution) = 1 ∧
      vectorInfinityNormTwoByTwo illConditionedExactSolution = 1 ∧
      vectorInfinityNormTwoByTwo (illConditionedRhs ε) = 2 + ε := by
  constructor
  · simp [vectorInfinityNormTwoByTwo, illConditionedResidual, illConditionedRhs,
      illConditionedMatrix, illConditionedComputedSolution, abs_of_pos hε,
      max_eq_right hε.le]
  constructor
  · norm_num [vectorInfinityNormTwoByTwo, illConditionedComputedSolution,
      illConditionedExactSolution]
  constructor
  · norm_num [vectorInfinityNormTwoByTwo, illConditionedExactSolution]
  · simp [vectorInfinityNormTwoByTwo, illConditionedRhs,
      abs_of_nonneg (by linarith : 0 ≤ 2 + ε),
      max_eq_right (show (2 : ℝ) ≤ 2 + ε by linarith)]

/-- The condition number and relative-error quantities displayed in the example. -/
@[book_ref "na-ex-ill-conditioned"]
theorem illConditioned_condition_and_relative_errors (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    infinityNormTwoByTwo (illConditionedMatrix ε) *
        infinityNormTwoByTwo (illConditionedInverse ε) = (2 + ε) ^ 2 / ε ∧
      vectorInfinityNormTwoByTwo (illConditionedResidual ε) /
          vectorInfinityNormTwoByTwo (illConditionedRhs ε) = ε / (2 + ε) ∧
      vectorInfinityNormTwoByTwo (illConditionedComputedSolution - illConditionedExactSolution) /
          vectorInfinityNormTwoByTwo illConditionedExactSolution = 1 := by
  obtain ⟨hA, hAinv⟩ := illConditioned_infinity_norms ε hε hε1
  obtain ⟨hr, he, hx, hb⟩ := illConditioned_error_data ε hε
  constructor
  · rw [hA, hAinv]
    ring
  constructor
  · rw [hr, hb]
  · rw [he, hx]
    norm_num

/-- Diagonal system used to show that the data in exercise 2.3 do not guarantee 14-digit
forward accuracy. -/
noncomputable def exercise23Matrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun i => if i = 0 then (1 : ℝ) else 1 / (10 : ℝ) ^ 12)

noncomputable def exercise23Inverse : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (fun i => if i = 0 then (1 : ℝ) else (10 : ℝ) ^ 12)

def exercise23RightHandSide : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
def exercise23ExactSolution : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
noncomputable def exercise23ComputedSolution : Fin 2 → ℝ :=
  fun i => if i = 0 then 1 else 1 / 100

noncomputable def exercise23Residual : Fin 2 → ℝ :=
  exercise23RightHandSide - Matrix.mulVec exercise23Matrix exercise23ComputedSolution

/-- This example has condition number 10^12, residual 10^-14, and relative forward error
10^-2, so 14-digit forward accuracy does not follow from the stated data. -/
@[book_ref "na-ex-2-3"]
theorem exercise_2_3_counterexample :
    infinityNormTwoByTwo exercise23Matrix * infinityNormTwoByTwo exercise23Inverse = (10 : ℝ) ^ 12 ∧
      vectorInfinityNormTwoByTwo exercise23Residual = 1 / (10 : ℝ) ^ 14 ∧
      vectorInfinityNormTwoByTwo (exercise23ComputedSolution - exercise23ExactSolution) /
        vectorInfinityNormTwoByTwo exercise23ExactSolution = 1 / 100 ∧
      (1 / (10 : ℝ) ^ 14 : ℝ) < 1 / 100 := by
  norm_num [infinityNormTwoByTwo, exercise23Matrix, exercise23Inverse,
    vectorInfinityNormTwoByTwo, exercise23Residual, exercise23RightHandSide,
    exercise23ExactSolution, exercise23ComputedSolution, Matrix.mulVec]

/-- A scaled backward-error witness for the exercise 2.3 system: equally sized perturbations
to the matrix and right-hand side of size 5×10^-15 make the computed vector exact. -/
noncomputable def exercise23MatrixPerturbation : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => if i = 1 ∧ j = 0 then -1 / (2 * (10 : ℝ) ^ 14) else 0

noncomputable def exercise23RhsPerturbation : Fin 2 → ℝ :=
  fun i => if i = 0 then 0 else 1 / (2 * (10 : ℝ) ^ 14)

/-- The residual is explained by a normwise backward perturbation at the scale 5×10^-15. -/
@[book_ref "na-def-backward" "na-ex-2-3"]
theorem exercise_2_3_backward_witness :
    infinityNormTwoByTwo exercise23Matrix = 1 ∧
      vectorInfinityNormTwoByTwo exercise23RightHandSide = 1 ∧
      infinityNormTwoByTwo exercise23MatrixPerturbation = 1 / (2 * (10 : ℝ) ^ 14) ∧
      vectorInfinityNormTwoByTwo exercise23RhsPerturbation = 1 / (2 * (10 : ℝ) ^ 14) ∧
      Matrix.mulVec (exercise23Matrix + exercise23MatrixPerturbation) exercise23ComputedSolution =
        exercise23RightHandSide + exercise23RhsPerturbation := by
  refine ⟨by norm_num [infinityNormTwoByTwo, exercise23Matrix], ?_, ?_, ?_, ?_⟩
  · norm_num [vectorInfinityNormTwoByTwo, exercise23RightHandSide]
  · norm_num [infinityNormTwoByTwo, exercise23MatrixPerturbation]
  · norm_num [vectorInfinityNormTwoByTwo, exercise23RhsPerturbation]
  · funext i
    fin_cases i <;> norm_num [Matrix.mulVec, exercise23Matrix, exercise23MatrixPerturbation,
      exercise23ComputedSolution, exercise23RightHandSide, exercise23RhsPerturbation]

/-- A negative parameter disproves the row-norm formula under an absolute-value hypothesis. -/
theorem negative_parameter_infinity_norm_counterexample :
    infinityNormTwoByTwo (illConditionedMatrix (-(1 / 2 : ℝ))) ≠
      2 + |-(1 / 2 : ℝ)| := by
  norm_num [infinityNormTwoByTwo, illConditionedMatrix]

/-- The normwise relative solution error caused by simultaneous matrix and right-hand-side
perturbations is bounded by the condition–stability estimate. -/
@[book_ref "na-thm-linear-perturbation"]
theorem linear_system_perturbation_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (A : E ≃L[ℝ] E) (x xhat b δb : E) (δA : E →L[ℝ] E)
    (εA εb : ℝ) (hAx : A x = b) (hb : b ≠ 0)
    (hpert : ((A : E →L[ℝ] E) + δA) xhat = b + δb)
    (hδA : ‖δA‖ ≤ εA * ‖(A : E →L[ℝ] E)‖)
    (hδb : ‖δb‖ ≤ εb * ‖b‖)
    (hsmall : linearConditionNumber A * εA < 1) :
    IsUnit ((A : E →L[ℝ] E) + δA) ∧
      ‖xhat - x‖ / ‖x‖ ≤
        (linearConditionNumber A / (1 - linearConditionNumber A * εA)) * (εA + εb) := by
  let A₀ : E →L[ℝ] E := A
  let κ : ℝ := linearConditionNumber A
  let T : E →L[ℝ] E := (A.symm : E →L[ℝ] E) * δA
  have hAne : (A : E →L[ℝ] E) ≠ 0 := by
    intro hzero
    apply hb
    calc
      b = A x := hAx.symm
      _ = 0 := by
        have h := congrArg (fun L : E →L[ℝ] E => L x) hzero
        simpa using h
  have hAnorm : 0 < ‖A₀‖ := norm_pos_iff.mpr (by simpa [A₀] using hAne)
  have hbnorm : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hx : x ≠ 0 := by
    intro hx0
    apply hb
    rw [← hAx, hx0]
    simp
  have hnormx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hεA : 0 ≤ εA := by
    by_contra hneg
    have hneg' : εA < 0 := lt_of_not_ge hneg
    have hprod : εA * ‖A₀‖ < 0 := mul_neg_of_neg_of_pos hneg' hAnorm
    nlinarith [norm_nonneg δA, hδA]
  have hεb : 0 ≤ εb := by
    by_contra hneg
    have hneg' : εb < 0 := lt_of_not_ge hneg
    have hprod : εb * ‖b‖ < 0 := mul_neg_of_neg_of_pos hneg' hbnorm
    nlinarith [norm_nonneg δb, hδb]
  have hκ : 0 ≤ κ := by
    dsimp [κ, linearConditionNumber]
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hTnorm : ‖T‖ ≤ κ * εA := by
    calc
      ‖T‖ ≤ ‖(A.symm : E →L[ℝ] E)‖ * ‖δA‖ := by dsimp [T]; exact norm_mul_le _ _
      _ ≤ ‖(A.symm : E →L[ℝ] E)‖ * (εA * ‖A₀‖) :=
        mul_le_mul_of_nonneg_left hδA (norm_nonneg _)
      _ = κ * εA := by simp [κ, linearConditionNumber, A₀]; ring
  have hTlt : ‖T‖ < 1 := hTnorm.trans_lt hsmall
  have hNeumann := neumann_perturbation T hTlt
  have hfactor : A₀ + δA = A₀ * (1 + T) := by
    ext y
    simp [A₀, T]
  have hAunit : IsUnit A₀ := by
    apply ContinuousLinearMap.isUnit_iff_bijective.mpr
    exact A.bijective
  let uA : Units (E →L[ℝ] E) := hAunit.unit
  have huA : (uA : E →L[ℝ] E) = A₀ := hAunit.unit_spec
  let uB : Units (E →L[ℝ] E) := Units.oneSub (-T) (by simpa using hTlt)
  have huB : (uB : E →L[ℝ] E) = 1 + T := by simp [uB]
  have hunit : IsUnit (A₀ + δA) := by
    refine ⟨uA * uB, ?_⟩
    calc
      (↑(uA * uB) : E →L[ℝ] E) = A₀ * (1 + T) := by simp [huA, huB]
      _ = A₀ + δA := hfactor.symm
  let S : E →L[ℝ] E := ∑' k : ℕ, (-T) ^ k
  have hSbound : ‖S‖ ≤ (1 - ‖T‖)⁻¹ := by simpa [S] using hNeumann.2.2
  have hSseries : (↑(uB⁻¹ : Units (E →L[ℝ] E)) : E →L[ℝ] E) = S := by simpa [uB, S] using hNeumann.2.1
  have hSmul : S * (1 + T) = 1 := by
    calc
      S * (1 + T) = (↑(uB⁻¹ : Units (E →L[ℝ] E)) : E →L[ℝ] E) * (uB : E →L[ℝ] E) := by rw [hSseries, ← huB]
      _ = (↑(uB⁻¹ * uB) : E →L[ℝ] E) := rfl
      _ = 1 := by simp
  have hrelation : (A.symm : E →L[ℝ] E) * (A₀ + δA) = 1 + T := by
    ext y
    simp [A₀, T]
  have hpertA : (1 + T) xhat = x + (A.symm : E →L[ℝ] E) δb := by
    calc
      (1 + T) xhat = ((A.symm : E →L[ℝ] E) * (A₀ + δA)) xhat := by rw [← hrelation]
      _ = (A.symm : E →L[ℝ] E) ((A₀ + δA) xhat) := rfl
      _ = (A.symm : E →L[ℝ] E) (b + δb) := congrArg (A.symm : E →L[ℝ] E) hpert
      _ = x + (A.symm : E →L[ℝ] E) δb := by rw [map_add, ← hAx]; simp
  have hTx : (1 + T) x = x + T x := by simp
  have herror : (1 + T) (xhat - x) = (A.symm : E →L[ℝ] E) δb - T x := by
    calc
      (1 + T) (xhat - x) = (1 + T) xhat - (1 + T) x := by simp [map_sub]
      _ = (x + (A.symm : E →L[ℝ] E) δb) - (x + T x) := by rw [hpertA, hTx]
      _ = (A.symm : E →L[ℝ] E) δb - T x := by abel
  have herrorSeries : xhat - x = S ((A.symm : E →L[ℝ] E) δb - T x) := by
    calc
      xhat - x = (S * (1 + T)) (xhat - x) := by rw [hSmul]; simp
      _ = S ((1 + T) (xhat - x)) := rfl
      _ = S ((A.symm : E →L[ℝ] E) δb - T x) := by rw [herror]
  have hbA : ‖b‖ ≤ ‖A₀‖ * ‖x‖ := by rw [← hAx]; exact A₀.le_opNorm x
  have hδbA : ‖(A.symm : E →L[ℝ] E) δb‖ ≤ κ * εb * ‖x‖ := by
    calc
      ‖(A.symm : E →L[ℝ] E) δb‖ ≤ ‖(A.symm : E →L[ℝ] E)‖ * ‖δb‖ := (A.symm : E →L[ℝ] E).le_opNorm _
      _ ≤ ‖(A.symm : E →L[ℝ] E)‖ * (εb * ‖b‖) := mul_le_mul_of_nonneg_left hδb (norm_nonneg _)
      _ ≤ ‖(A.symm : E →L[ℝ] E)‖ * (εb * (‖A₀‖ * ‖x‖)) := by gcongr
      _ = κ * εb * ‖x‖ := by simp [κ, linearConditionNumber, A₀]; ring
  have hTxnorm : ‖T x‖ ≤ κ * εA * ‖x‖ := by
    calc
      ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
      _ ≤ (κ * εA) * ‖x‖ := mul_le_mul_of_nonneg_right hTnorm (norm_nonneg _)
  have hresidual : ‖(A.symm : E →L[ℝ] E) δb - T x‖ ≤ κ * (εA + εb) * ‖x‖ := by
    calc
      ‖(A.symm : E →L[ℝ] E) δb - T x‖ ≤
          ‖(A.symm : E →L[ℝ] E) δb‖ + ‖T x‖ := norm_sub_le _ _
      _ ≤ κ * εb * ‖x‖ + κ * εA * ‖x‖ := add_le_add hδbA hTxnorm
      _ = κ * (εA + εb) * ‖x‖ := by ring
  have hden : 0 < 1 - κ * εA := sub_pos.mpr hsmall
  have hTden : 0 < 1 - ‖T‖ := by linarith [norm_nonneg T, hTlt]
  have hdenOrder : 1 - κ * εA ≤ 1 - ‖T‖ := by linarith [hTnorm]
  have hInvDen : (1 - ‖T‖)⁻¹ ≤ (1 - κ * εA)⁻¹ := by
    rw [inv_eq_one_div, inv_eq_one_div]
    apply (div_le_div_iff₀ hTden hden).2
    nlinarith
  have hnormError : ‖xhat - x‖ ≤
      (κ / (1 - κ * εA) * (εA + εb)) * ‖x‖ := by
    calc
      ‖xhat - x‖ = ‖S ((A.symm : E →L[ℝ] E) δb - T x)‖ := by rw [herrorSeries]
      _ ≤ ‖S‖ * ‖(A.symm : E →L[ℝ] E) δb - T x‖ := S.le_opNorm _
      _ ≤ ‖S‖ * (κ * (εA + εb) * ‖x‖) :=
        mul_le_mul_of_nonneg_left hresidual (norm_nonneg _)
      _ ≤ (1 - ‖T‖)⁻¹ * (κ * (εA + εb) * ‖x‖) :=
        mul_le_mul_of_nonneg_right hSbound (by positivity)
      _ ≤ (1 - κ * εA)⁻¹ * (κ * (εA + εb) * ‖x‖) :=
        mul_le_mul_of_nonneg_right hInvDen (by positivity)
      _ = (κ / (1 - κ * εA) * (εA + εb)) * ‖x‖ := by ring
  refine ⟨hunit, ?_⟩
  rw [div_le_iff₀ hnormx]
  exact hnormError
open Asymptotics
open Filter
open scoped Topology

/-- Fréchet differentiability makes the local condition number the first-order coefficient

in the relative forward-error bound, uniformly over admissible relative input perturbations. -/
@[book_ref "na-thm-condition-stability"]
theorem conditioning_stability_principle {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (U : Set E) (d : E) (DF : E →L[ℝ] F)
    (hd : d ≠ 0) (hfd : f d ≠ 0) (hdomain : d ∈ U)
    (hderiv : HasFDerivWithinAt f DF U d) :
    ∀ ε : ℝ, 0 < ε → ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ η : ℝ, 0 < η → η < η₀ → ∀ δ : E, d + δ ∈ U →
        ‖δ‖ / ‖d‖ ≤ η →
          ‖f (d + δ) - f d‖ / ‖f d‖ ≤
            (relativeConditionNumber d (f d) DF hd hfd + ε) * η := by
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hfn : 0 < ‖f d‖ := norm_pos_iff.mpr hfd
  intro ε hε
  let α : ℝ := ε * ‖f d‖ / ‖d‖
  have hα : 0 < α := by positivity
  have hrem : (fun y : E => f y - f d - DF (y - d)) =o[𝓝[U] d] fun y => y - d :=
    hderiv.isLittleO
  have hremEventually : ∀ᶠ y in 𝓝[U] d,
      ‖f y - f d - DF (y - d)‖ ≤ α * ‖y - d‖ :=
    (Asymptotics.isLittleO_iff.1 hrem) hα
  rw [eventually_nhdsWithin_iff] at hremEventually
  have hset : {y : E | y ∈ U →
      ‖f y - f d - DF (y - d)‖ ≤ α * ‖y - d‖} ∈ 𝓝 d := hremEventually
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hset
  refine ⟨ρ / ‖d‖, div_pos hρ hdn, ?_⟩
  intro η hη hηsmall δ hδU hδrel
  have hδ : ‖δ‖ ≤ η * ‖d‖ := (div_le_iff₀ hdn).mp hδrel
  have hdist : dist (d + δ) d < ρ := by
    rw [dist_eq_norm, show d + δ - d = δ by abel]
    calc
      ‖δ‖ ≤ η * ‖d‖ := hδ
      _ < (ρ / ‖d‖) * ‖d‖ := mul_lt_mul_of_pos_right hηsmall hdn
      _ = ρ := by field_simp
  have hremBound := hball (Metric.mem_ball.mpr hdist) hδU
  have hforward : ‖f (d + δ) - f d‖ ≤
      (‖DF‖ + α) * η * ‖d‖ := by
    have hremNorm : ‖f (d + δ) - f d - DF δ‖ ≤ α * ‖δ‖ := by
      simpa using hremBound
    calc
      ‖f (d + δ) - f d‖ = ‖(f (d + δ) - f d - DF δ) + DF δ‖ := by congr 1 <;> abel
      _ ≤ ‖f (d + δ) - f d - DF δ‖ + ‖DF δ‖ := norm_add_le _ _
      _ ≤ α * ‖δ‖ + ‖DF‖ * ‖δ‖ := add_le_add hremNorm (DF.le_opNorm _)
      _ = (‖DF‖ + α) * ‖δ‖ := by ring
      _ ≤ (‖DF‖ + α) * (η * ‖d‖) := mul_le_mul_of_nonneg_left hδ (by positivity)
      _ = (‖DF‖ + α) * η * ‖d‖ := by ring
  have hcoeff : (‖DF‖ + α) * ‖d‖ / ‖f d‖ =
      relativeConditionNumber d (f d) DF hd hfd + ε := by
    simp only [relativeConditionNumber]
    dsimp [α]
    field_simp [hdn.ne', hfn.ne']
  calc
    ‖f (d + δ) - f d‖ / ‖f d‖ ≤
        ((‖DF‖ + α) * η * ‖d‖) / ‖f d‖ :=
      div_le_div_of_nonneg_right hforward (norm_nonneg _)
    _ = ((‖DF‖ + α) * ‖d‖ / ‖f d‖) * η := by ring
    _ = (relativeConditionNumber d (f d) DF hd hfd + ε) * η := by rw [hcoeff]

end NumericalAnalysis.ConditioningAndStability

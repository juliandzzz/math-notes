module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace NumericalAnalysis.RandomizedNlaAndInverseProblems

noncomputable section

/-- A sketch preserves squared Euclidean lengths on every vector in a given subspace. -/
@[book_ref "p13-ri-def-sketch"]
def IsEpsilonSubspaceEmbedding {m ell : ℕ}
    (S : Matrix (Fin ell) (Fin m) ℝ)
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (ε : ℝ) : Prop :=
  0 < ε ∧ ε < 1 ∧ ∀ u ∈ U,
    (1 - ε) * ‖u‖ ^ 2 ≤ ‖S.toEuclideanLin u‖ ^ 2 ∧
      ‖S.toEuclideanLin u‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2

/-- The randomized range finder returns the column space of its sample matrix `A Ω`. -/
@[book_ref "p13-ri-def-sketch"]
def randomizedRangeFinderSubspace {m n ell : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin ell) ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  LinearMap.range ((A * Ω).toEuclideanLin)

/-- The sketching approximation factor is at most `1 + 2 ε` for `ε < 1/2`. -/
@[book_ref "p13-ri-prop-sketch-ls"]
theorem sketchLeastSquaresFactor_bound {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) :
    Real.sqrt ((1 + ε) / (1 - ε)) ≤ 1 + 2 * ε := by
  have hden : 0 < 1 - ε := by linarith
  have hratio : (1 + ε) / (1 - ε) ≤ (1 + 2 * ε) ^ 2 := by
    apply (div_le_iff₀ hden).2
    nlinarith [sq_nonneg ε]
  have hnonneg : 0 ≤ (1 + ε) / (1 - ε) := div_nonneg (by linarith) hden.le
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith)).1
  rw [Real.sq_sqrt hnonneg]
  nlinarith

/-- The exact sketch-and-solve residual guarantee on an embedded residual subspace. -/
@[book_ref "p13-ri-prop-sketch-ls"]
theorem sketchAndSolve_leastSquares {m n ell : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin ell) (Fin m) ℝ)
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (ε : ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (xStar xTilde : EuclideanSpace ℝ (Fin n))
    (hEmbed : IsEpsilonSubspaceEmbedding S U ε) (hεsmall : ε < 1 / 2)
    (hStar : A.toEuclideanLin xStar - b ∈ U)
    (hTilde : A.toEuclideanLin xTilde - b ∈ U)
    (hOptimal : ‖S.toEuclideanLin (A.toEuclideanLin xTilde - b)‖ ≤
      ‖S.toEuclideanLin (A.toEuclideanLin xStar - b)‖) :
    ‖A.toEuclideanLin xTilde - b‖ ≤
        Real.sqrt ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin xStar - b‖ ∧
      Real.sqrt ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin xStar - b‖ ≤
        (1 + 2 * ε) * ‖A.toEuclideanLin xStar - b‖ := by
  rcases hEmbed with ⟨hε, hεlt, hBounds⟩
  have hden : 0 < 1 - ε := by linarith
  have hSketched :
      ‖S.toEuclideanLin (A.toEuclideanLin xTilde - b)‖ ^ 2 ≤
        ‖S.toEuclideanLin (A.toEuclideanLin xStar - b)‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hOptimal
  have hResidualSq :
      ‖A.toEuclideanLin xTilde - b‖ ^ 2 ≤
        ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin xStar - b‖ ^ 2 := by
    have hT := (hBounds _ hTilde).1
    have hS := (hBounds _ hStar).2
    have hscaled : (1 - ε) * ‖A.toEuclideanLin xTilde - b‖ ^ 2 ≤
        (1 + ε) * ‖A.toEuclideanLin xStar - b‖ ^ 2 := by
      nlinarith [hT, hS, hSketched]
    have hscaled' : ‖A.toEuclideanLin xTilde - b‖ ^ 2 * (1 - ε) ≤
        (1 + ε) * ‖A.toEuclideanLin xStar - b‖ ^ 2 := by
      nlinarith [hscaled]
    have hdiv : ‖A.toEuclideanLin xTilde - b‖ ^ 2 ≤
        ((1 + ε) * ‖A.toEuclideanLin xStar - b‖ ^ 2) / (1 - ε) :=
      (le_div_iff₀ hden).2 hscaled'
    have heq : ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin xStar - b‖ ^ 2 =
        ((1 + ε) * ‖A.toEuclideanLin xStar - b‖ ^ 2) / (1 - ε) := by
      field_simp [ne_of_gt hden]
    rw [heq]
    exact hdiv
  have hratio : 0 ≤ (1 + ε) / (1 - ε) := div_nonneg (by linarith) hden.le
  have hsqrt : 0 ≤ Real.sqrt ((1 + ε) / (1 - ε)) := Real.sqrt_nonneg _
  have hnorm : 0 ≤ ‖A.toEuclideanLin xStar - b‖ := norm_nonneg _
  have hSquared :
      ‖A.toEuclideanLin xTilde - b‖ ^ 2 ≤
        (Real.sqrt ((1 + ε) / (1 - ε)) * ‖A.toEuclideanLin xStar - b‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hratio]
    exact hResidualSq
  constructor
  · exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hsqrt hnorm)).1 hSquared
  · exact mul_le_mul_of_nonneg_right (sketchLeastSquaresFactor_bound hε hεsmall) hnorm

/-- A subspace embedding preserves vector norms on the column space of a matrix. -/
@[book_ref "p13-ri-ex-singular-sketch"]
theorem epsilonEmbedding_columnNormBounds {m n ell : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (S : Matrix (Fin ell) (Fin m) ℝ) (ε : ℝ)
    (hEmbed : IsEpsilonSubspaceEmbedding S (LinearMap.range A.toEuclideanLin) ε) :
    ∀ x, Real.sqrt (1 - ε) * ‖A.toEuclideanLin x‖ ≤ ‖S.toEuclideanLin (A.toEuclideanLin x)‖ ∧
      ‖S.toEuclideanLin (A.toEuclideanLin x)‖ ≤ Real.sqrt (1 + ε) * ‖A.toEuclideanLin x‖ := by
  rcases hEmbed with ⟨hε, hεlt, hBounds⟩
  intro x
  have hx : A.toEuclideanLin x ∈ LinearMap.range A.toEuclideanLin :=
    LinearMap.mem_range.mpr ⟨x, rfl⟩
  have hlow := (hBounds _ hx).1
  have hhigh := (hBounds _ hx).2
  have hleft : 0 ≤ Real.sqrt (1 - ε) := Real.sqrt_nonneg _
  have hright : 0 ≤ Real.sqrt (1 + ε) * ‖A.toEuclideanLin x‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _) 
  have hleftSq : (Real.sqrt (1 - ε) * ‖A.toEuclideanLin x‖) ^ 2 ≤
      ‖S.toEuclideanLin (A.toEuclideanLin x)‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - ε)]
    exact hlow
  have hrightSq : ‖S.toEuclideanLin (A.toEuclideanLin x)‖ ^ 2 ≤
      (Real.sqrt (1 + ε) * ‖A.toEuclideanLin x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + ε)]
    exact hhigh
  constructor
  · exact (sq_le_sq₀ (mul_nonneg hleft (norm_nonneg _)) (norm_nonneg _)).1 hleftSq
  · exact (sq_le_sq₀ (norm_nonneg _) hright).1 hrightSq

open scoped BigOperators

/-- For an orthogonal projection, projection residuals are no larger than any residual to a fixed point of the projection. -/
@[book_ref "p13-ri-thm-hmt"]
theorem orthogonalProjection_bestApproximation {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : V →ₗ[ℝ] V)
    (horth : ∀ x y, inner ℝ (x - P x) (P y) = 0)
    (a z : V) (hz : P z = z) : ‖a - P a‖ ≤ ‖a - z‖ := by
  have hPsub : P (a - z) = P a - z := by rw [map_sub, hz]
  have horth' : inner ℝ (a - P a) (P a - z) = 0 := by
    rw [← hPsub]
    exact horth a (a - z)
  have hdecomp : a - z = (a - P a) + (P a - z) := by abel
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (a - P a) (P a - z) horth'
  rw [← hdecomp] at hpyth
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  nlinarith [hpyth, sq_nonneg ‖P a - z‖]

/-- Finite-column HMT structural bound: the projection residual Frobenius square is bounded by the squares of two orthogonal tail components. -/
@[book_ref "p13-ri-thm-hmt"]
theorem hmtStructuralFrobeniusBound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} (P : V →ₗ[ℝ] V)
    (horth : ∀ x y, inner ℝ (x - P x) (P y) = 0)
    (A Z tail correction : Fin n → V)
    (hZ : ∀ j, P (Z j) = Z j)
    (hdecomp : ∀ j, A j - Z j = tail j + correction j)
    (htailOrthogonal : ∀ j, inner ℝ (tail j) (correction j) = 0) :
    (∑ j, ‖A j - P (A j)‖ ^ 2) ≤
      (∑ j, ‖tail j‖ ^ 2) + ∑ j, ‖correction j‖ ^ 2 := by
  calc
    (∑ j, ‖A j - P (A j)‖ ^ 2) ≤ ∑ j, ‖A j - Z j‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
        (orthogonalProjection_bestApproximation P horth (A j) (Z j) (hZ j))
    _ = ∑ j, (‖tail j‖ ^ 2 + ‖correction j‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
        (tail j) (correction j) (htailOrthogonal j)
      calc
        ‖A j - Z j‖ ^ 2 = ‖tail j + correction j‖ ^ 2 := by rw [hdecomp j]
        _ = ‖tail j‖ ^ 2 + ‖correction j‖ ^ 2 := by simpa [pow_two] using hpyth
    _ = (∑ j, ‖tail j‖ ^ 2) + ∑ j, ‖correction j‖ ^ 2 := by rw [Finset.sum_add_distrib]

/-- The Tikhonov least-squares functional for a finite-dimensional real linear map. -/
@[book_ref "p13-ri-def-tikhonov"]
def tikhonovObjective {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖K.toEuclideanLin x - y‖ ^ 2 + (α / 2) * ‖x‖ ^ 2

/-- The scalar spectral filter in the singular-vector coordinates of Tikhonov regularization. -/
@[book_ref "p13-ri-thm-tikhonov"]
def tikhonovSpectralFilter (σ α : ℝ) : ℝ := σ / (σ ^ 2 + α)

/-- The Tikhonov spectral filter is bounded by `1/(2√α)`. -/
@[book_ref "p13-ri-thm-tikhonov"]
theorem tikhonovSpectralFilter_bound {σ α : ℝ} (hσ : 0 ≤ σ) (hα : 0 < α) :
    0 ≤ tikhonovSpectralFilter σ α ∧
      tikhonovSpectralFilter σ α ≤ 1 / (2 * Real.sqrt α) := by
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hden : 0 < σ ^ 2 + α := by positivity
  have hratio : 0 < 2 * Real.sqrt α := by positivity
  have hAMGM : 2 * σ * Real.sqrt α ≤ σ ^ 2 + α := by
    nlinarith [sq_nonneg (σ - Real.sqrt α), Real.sq_sqrt hα.le]
  constructor
  · exact div_nonneg hσ hden.le
  · unfold tikhonovSpectralFilter
    apply (div_le_div_iff₀ hden hratio).2
    nlinarith [hAMGM]

/-- A diagonal finite-dimensional Tikhonov objective, written in singular coordinates. -/
@[book_ref "p13-ri-def-tikhonov"]
def diagonalTikhonovObjective {n : ℕ} (σ : Fin n → ℝ) (α : ℝ)
    (y x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ((σ i * x i - y i) ^ 2 + α * (x i) ^ 2)

/-- The closed-form minimizer of the diagonal Tikhonov functional. -/
@[book_ref "p13-ri-thm-tikhonov"]
def diagonalTikhonovEstimator {n : ℕ} (σ : Fin n → ℝ) (α : ℝ)
    (y : Fin n → ℝ) : Fin n → ℝ := fun i => σ i * y i / (σ i ^ 2 + α)

/-- Completing the square proves the normal equation and the diagonal regularized objective identity. -/
@[book_ref "p13-ri-thm-tikhonov"]
private theorem diagonalTikhonovCoordinateCompletion {σ α y x : ℝ} (hα : 0 < α) :
    (σ * x - y) ^ 2 + α * x ^ 2 =
      (σ * (σ * y / (σ ^ 2 + α)) - y) ^ 2 + α * (σ * y / (σ ^ 2 + α)) ^ 2 +
        (σ ^ 2 + α) * (x - σ * y / (σ ^ 2 + α)) ^ 2 := by
  have hden : σ ^ 2 + α ≠ 0 := ne_of_gt (by positivity)
  field_simp [hden]
  ring

/-- The diagonal estimator is the unique minimizer and satisfies the Tikhonov normal equation. -/
@[book_ref "p13-ri-thm-tikhonov"]
theorem diagonalTikhonovEstimator_uniqueMinimizer {n : ℕ} (σ : Fin n → ℝ)
    (α : ℝ) (y : Fin n → ℝ) (hα : 0 < α) :
    (∀ x, diagonalTikhonovObjective σ α y (diagonalTikhonovEstimator σ α y) ≤
        diagonalTikhonovObjective σ α y x) ∧
      (∀ x, diagonalTikhonovObjective σ α y x =
          diagonalTikhonovObjective σ α y (diagonalTikhonovEstimator σ α y) →
        x = diagonalTikhonovEstimator σ α y) ∧
      (∀ i, (σ i ^ 2 + α) * diagonalTikhonovEstimator σ α y i = σ i * y i) := by
  have hdecomp (x : Fin n → ℝ) :
      diagonalTikhonovObjective σ α y x =
        diagonalTikhonovObjective σ α y (diagonalTikhonovEstimator σ α y) +
          (1 / 2 : ℝ) * ∑ i, (σ i ^ 2 + α) *
            (x i - diagonalTikhonovEstimator σ α y i) ^ 2 := by
    unfold diagonalTikhonovObjective
    have hsum : ∑ i, ((σ i * x i - y i) ^ 2 + α * x i ^ 2) =
        ∑ i, (((σ i * diagonalTikhonovEstimator σ α y i - y i) ^ 2 +
          α * (diagonalTikhonovEstimator σ α y i) ^ 2) +
          (σ i ^ 2 + α) * (x i - diagonalTikhonovEstimator σ α y i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact diagonalTikhonovCoordinateCompletion (σ := σ i) (α := α)
        (y := y i) (x := x i) hα
    rw [hsum, Finset.sum_add_distrib]
    ring
  have hnormal (i : Fin n) :
      (σ i ^ 2 + α) * diagonalTikhonovEstimator σ α y i = σ i * y i := by
    unfold diagonalTikhonovEstimator
    have hden : σ i ^ 2 + α ≠ 0 := ne_of_gt (by positivity)
    field_simp [hden]
  constructor
  · intro x
    rw [hdecomp x]
    have hsum : 0 ≤ ∑ i, (σ i ^ 2 + α) *
        (x i - diagonalTikhonovEstimator σ α y i) ^ 2 :=
      Finset.sum_nonneg fun i hi => mul_nonneg (by positivity) (sq_nonneg _)
    nlinarith [hsum]
  constructor
  · intro x hEq
    funext i
    rw [hdecomp x] at hEq
    have hsum : ∑ j, (σ j ^ 2 + α) *
        (x j - diagonalTikhonovEstimator σ α y j) ^ 2 = 0 := by linarith
    have hle : (σ i ^ 2 + α) *
        (x i - diagonalTikhonovEstimator σ α y i) ^ 2 ≤
          ∑ j : Fin n, (σ j ^ 2 + α) *
            (x j - diagonalTikhonovEstimator σ α y j) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin n => (σ j ^ 2 + α) *
        (x j - diagonalTikhonovEstimator σ α y j) ^ 2)
        (fun j hj => mul_nonneg (by positivity) (sq_nonneg _)) (Finset.mem_univ i)
    have hterm : (σ i ^ 2 + α) *
        (x i - diagonalTikhonovEstimator σ α y i) ^ 2 = 0 := by
      have hnonneg := mul_nonneg (by positivity) (sq_nonneg (x i - diagonalTikhonovEstimator σ α y i))
      rw [hsum] at hle
      nlinarith
    have hcoef : 0 < σ i ^ 2 + α := by positivity
    have hzero : (x i - diagonalTikhonovEstimator σ α y i) ^ 2 = 0 := by
      nlinarith
    nlinarith
  · exact hnormal

/-- The Euclidean norm of a finite coordinate vector, expressed by its sum of squares. -/
@[book_ref "p13-ri-thm-tikhonov"]
def coordinateEuclideanNorm {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ i, x i ^ 2)

/-- The coordinate Euclidean norm agrees with the norm on `EuclideanSpace`. -/
@[book_ref "p13-ri-thm-tikhonov"]
theorem coordinateEuclideanNorm_eq_lpNorm {n : ℕ} (x : Fin n → ℝ) :
    coordinateEuclideanNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
  simp [coordinateEuclideanNorm, EuclideanSpace.norm_eq]

/-- The coordinate Euclidean norm satisfies the triangle inequality. -/
@[book_ref "p13-ri-thm-tikhonov"]
theorem coordinateEuclideanNorm_add_le {n : ℕ} (x y : Fin n → ℝ) :
    coordinateEuclideanNorm (x + y) ≤ coordinateEuclideanNorm x + coordinateEuclideanNorm y := by
  calc
    coordinateEuclideanNorm (x + y) = ‖(WithLp.toLp 2 (x + y) : EuclideanSpace ℝ (Fin n))‖ :=
      coordinateEuclideanNorm_eq_lpNorm _
    _ = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) + WithLp.toLp 2 y‖ := by
      congr 1
    _ ≤ ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ + ‖WithLp.toLp 2 y‖ := norm_add_le _ _
    _ = coordinateEuclideanNorm x + coordinateEuclideanNorm y := by
      rw [← coordinateEuclideanNorm_eq_lpNorm x, ← coordinateEuclideanNorm_eq_lpNorm y]

/-- Multiplication of a coordinate vector by a scalar scales its Euclidean norm by the absolute value. -/
@[book_ref "p13-ri-thm-tikhonov"]
theorem coordinateEuclideanNorm_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    coordinateEuclideanNorm (c • x) = |c| * coordinateEuclideanNorm x := by
  calc
    coordinateEuclideanNorm (c • x) = ‖(WithLp.toLp 2 (c • x) : EuclideanSpace ℝ (Fin n))‖ :=
      coordinateEuclideanNorm_eq_lpNorm _
    _ = ‖c • (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := by
      congr 1
    _ = |c| * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := norm_smul _ _
    _ = |c| * coordinateEuclideanNorm x := by rw [← coordinateEuclideanNorm_eq_lpNorm x]

/-- Negation does not change the coordinate Euclidean norm. -/
@[book_ref "p13-ri-thm-tikhonov"]
theorem coordinateEuclideanNorm_neg {n : ℕ} (x : Fin n → ℝ) :
    coordinateEuclideanNorm (-x) = coordinateEuclideanNorm x := by
  rw [coordinateEuclideanNorm_eq_lpNorm, coordinateEuclideanNorm_eq_lpNorm]
  calc
    ‖(WithLp.toLp 2 (-x) : EuclideanSpace ℝ (Fin n))‖ = ‖-(WithLp.toLp 2 x)‖ := by
      congr 1
    _ = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ := norm_neg _

/-- Apply the diagonal Tikhonov reconstruction filter to data coordinates. -/
@[book_ref "p13-ri-thm-tikhonov"]
def diagonalTikhonovReconstruction {n : ℕ} (σ : Fin n → ℝ) (α : ℝ)
    (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => tikhonovSpectralFilter (σ i) α * y i

/-- The finite-dimensional diagonal reconstruction operator has norm at most `1/(2√α)`. -/
@[book_ref "p13-ri-thm-tikhonov"]
theorem diagonalTikhonovReconstruction_stability {n : ℕ} (σ : Fin n → ℝ)
    (α : ℝ) (hα : 0 < α) (hσ : ∀ i, 0 ≤ σ i) (y : Fin n → ℝ) :
    coordinateEuclideanNorm (diagonalTikhonovReconstruction σ α y) ≤
      (1 / (2 * Real.sqrt α)) * coordinateEuclideanNorm y := by
  let c := 1 / (2 * Real.sqrt α)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsum : (∑ i, (diagonalTikhonovReconstruction σ α y i) ^ 2) ≤
      c ^ 2 * ∑ i, (y i) ^ 2 := by
    calc
      (∑ i, (diagonalTikhonovReconstruction σ α y i) ^ 2) =
          ∑ i, (tikhonovSpectralFilter (σ i) α) ^ 2 * (y i) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [diagonalTikhonovReconstruction, pow_two, mul_comm, mul_left_comm, mul_assoc]
      _ ≤ ∑ i, c ^ 2 * (y i) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hfilter := tikhonovSpectralFilter_bound (hσ i) hα
        have hcoef := (sq_le_sq₀ hfilter.1 hc).2 (by simpa [c] using hfilter.2)
        exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg (y i))
      _ = c ^ 2 * ∑ i, (y i) ^ 2 := by rw [← Finset.mul_sum]
  have hsumY : 0 ≤ ∑ i, (y i) ^ 2 := Finset.sum_nonneg fun i hi => sq_nonneg _
  have hsumF : 0 ≤ ∑ i, (diagonalTikhonovReconstruction σ α y i) ^ 2 :=
    Finset.sum_nonneg fun i hi => sq_nonneg _
  have hnormSq : (coordinateEuclideanNorm (diagonalTikhonovReconstruction σ α y)) ^ 2 ≤
      (c * coordinateEuclideanNorm y) ^ 2 := by
    unfold coordinateEuclideanNorm
    rw [Real.sq_sqrt hsumF, mul_pow, Real.sq_sqrt hsumY]
    exact hsum
  have hright : 0 ≤ c * coordinateEuclideanNorm y :=
    mul_nonneg hc (Real.sqrt_nonneg _)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) hright).1
  exact hnormSq

/-- The finite diagonal source-condition error bound combines stability and regularization bias. -/
@[book_ref "p13-ri-thm-tikhonov"]
theorem diagonalTikhonov_sourceCondition_errorBound {n : ℕ} (σ : Fin n → ℝ)
    (α δ : ℝ) (hα : 0 < α) (hσ : ∀ i, 0 ≤ σ i)
    (w η : Fin n → ℝ) (hnoise : coordinateEuclideanNorm η ≤ δ) :
    coordinateEuclideanNorm
        (fun i => diagonalTikhonovReconstruction σ α
          (fun j => σ j ^ 2 * w j + η j) i - σ i * w i) ≤
      δ / (2 * Real.sqrt α) + (Real.sqrt α / 2) * coordinateEuclideanNorm w := by
  let data : Fin n → ℝ := fun i => σ i ^ 2 * w i + η i
  let reconstruction := diagonalTikhonovReconstruction σ α data
  let truth : Fin n → ℝ := fun i => σ i * w i
  let propagated := diagonalTikhonovReconstruction σ α η
  let bias : Fin n → ℝ := fun i => α * diagonalTikhonovReconstruction σ α w i
  let c := 1 / (2 * Real.sqrt α)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hden (i : Fin n) : 0 < σ i ^ 2 + α := by positivity
  have hdecomp : reconstruction - truth = propagated - bias := by
    funext i
    dsimp [reconstruction, truth, propagated, bias, data, diagonalTikhonovReconstruction, tikhonovSpectralFilter]
    field_simp [ne_of_gt (hden i)]
    ring
  have hstable : coordinateEuclideanNorm (diagonalTikhonovReconstruction σ α w) ≤
      c * coordinateEuclideanNorm w := by
    simpa [c] using diagonalTikhonovReconstruction_stability σ α hα hσ w
  have hnoiseBound : coordinateEuclideanNorm propagated ≤ δ / (2 * Real.sqrt α) := by
    dsimp [propagated] at *
    calc
      coordinateEuclideanNorm (diagonalTikhonovReconstruction σ α η) ≤
          c * coordinateEuclideanNorm η := by simpa [c] using diagonalTikhonovReconstruction_stability σ α hα hσ η
      _ ≤ c * δ := mul_le_mul_of_nonneg_left hnoise hc
      _ = δ / (2 * Real.sqrt α) := by dsimp [c]; ring
  have hbiasEq : bias = α • diagonalTikhonovReconstruction σ α w := by
    funext i
    rfl
  have hbiasBound : coordinateEuclideanNorm bias ≤
      (Real.sqrt α / 2) * coordinateEuclideanNorm w := by
    have hcoef : α * c = Real.sqrt α / 2 := by
      dsimp [c]
      field_simp [ne_of_gt hsqrt]
      nlinarith [Real.sq_sqrt hα.le]
    calc
      coordinateEuclideanNorm bias = α * coordinateEuclideanNorm (diagonalTikhonovReconstruction σ α w) := by
        rw [hbiasEq, coordinateEuclideanNorm_smul, abs_of_nonneg hα.le]
      _ ≤ α * (c * coordinateEuclideanNorm w) :=
        mul_le_mul_of_nonneg_left hstable hα.le
      _ = (Real.sqrt α / 2) * coordinateEuclideanNorm w := by rw [← mul_assoc, hcoef]
  calc
    coordinateEuclideanNorm (reconstruction - truth) = coordinateEuclideanNorm (propagated - bias) := by rw [hdecomp]
    _ ≤ coordinateEuclideanNorm propagated + coordinateEuclideanNorm bias := by
      calc
        coordinateEuclideanNorm (propagated - bias) = coordinateEuclideanNorm (propagated + -bias) := by rw [sub_eq_add_neg]
        _ ≤ coordinateEuclideanNorm propagated + coordinateEuclideanNorm (-bias) := coordinateEuclideanNorm_add_le _ _
        _ = coordinateEuclideanNorm propagated + coordinateEuclideanNorm bias := by rw [coordinateEuclideanNorm_neg]
    _ ≤ δ / (2 * Real.sqrt α) + (Real.sqrt α / 2) * coordinateEuclideanNorm w :=
      add_le_add hnoiseBound hbiasBound

/-- The scalar source-condition error bound separates propagated data noise from approximation bias. -/
@[book_ref "p13-ri-thm-tikhonov"]
theorem tikhonovScalar_sourceCondition_errorBound {σ α δ w η : ℝ}
    (hσ : 0 ≤ σ) (hα : 0 < α) (hδ : 0 ≤ δ) (hnoise : |η| ≤ δ) :
    |tikhonovSpectralFilter σ α * (σ ^ 2 * w + η) - σ * w| ≤
      δ / (2 * Real.sqrt α) + (Real.sqrt α / 2) * |w| := by
  have hfilter := tikhonovSpectralFilter_bound hσ hα
  have hf : 0 ≤ tikhonovSpectralFilter σ α := hfilter.1
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have hden : 0 < σ ^ 2 + α := by positivity
  have hdecomp :
      tikhonovSpectralFilter σ α * (σ ^ 2 * w + η) - σ * w =
        tikhonovSpectralFilter σ α * η - α * tikhonovSpectralFilter σ α * w := by
    unfold tikhonovSpectralFilter
    field_simp [ne_of_gt hden]
    ring
  have hnoiseTerm : |tikhonovSpectralFilter σ α * η| ≤ δ / (2 * Real.sqrt α) := by
    rw [abs_mul, abs_of_nonneg hf]
    calc
      tikhonovSpectralFilter σ α * |η| ≤ tikhonovSpectralFilter σ α * δ :=
        mul_le_mul_of_nonneg_left hnoise hf
      _ ≤ (1 / (2 * Real.sqrt α)) * δ :=
        mul_le_mul_of_nonneg_right hfilter.2 hδ
      _ = δ / (2 * Real.sqrt α) := by ring
  have hcoeff : α * tikhonovSpectralFilter σ α ≤ Real.sqrt α / 2 := by
    calc
      α * tikhonovSpectralFilter σ α ≤ α * (1 / (2 * Real.sqrt α)) :=
        mul_le_mul_of_nonneg_left hfilter.2 hα.le
      _ = Real.sqrt α / 2 := by
        field_simp [ne_of_gt hsqrt]
        nlinarith [Real.sq_sqrt hα.le]
  have hbiasAbs : |α * tikhonovSpectralFilter σ α * w| =
      (α * tikhonovSpectralFilter σ α) * |w| := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hα.le hf)]
  have hbiasTerm : |α * tikhonovSpectralFilter σ α * w| ≤
      (Real.sqrt α / 2) * |w| := by
    rw [hbiasAbs]
    exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg w)
  calc
    |tikhonovSpectralFilter σ α * (σ ^ 2 * w + η) - σ * w| =
        |tikhonovSpectralFilter σ α * η + -(α * tikhonovSpectralFilter σ α * w)| := by
          rw [hdecomp]
          congr 1
    _ ≤ |tikhonovSpectralFilter σ α * η| + |-(α * tikhonovSpectralFilter σ α * w)| := abs_add_le _ _
    _ = |tikhonovSpectralFilter σ α * η| + |α * tikhonovSpectralFilter σ α * w| := by rw [abs_neg]
    _ ≤ δ / (2 * Real.sqrt α) + (Real.sqrt α / 2) * |w| := add_le_add hnoiseTerm hbiasTerm

/-- At the balancing parameter `α = δ / w`, the two source-error terms sum to `√(δ w)`. -/
@[book_ref "p13-ri-thm-tikhonov"]
theorem tikhonov_sourceBalance_at_optimalAlpha {δ w : ℝ} (hδ : 0 < δ) (hw : 0 < w) :
    δ / (2 * Real.sqrt (δ / w)) + (Real.sqrt (δ / w) / 2) * w =
      Real.sqrt (δ * w) := by
  have hsqrtδ : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have hsqrtw : 0 < Real.sqrt w := Real.sqrt_pos.2 hw
  rw [Real.sqrt_div hδ.le, Real.sqrt_mul hδ.le w]
  field_simp [ne_of_gt hsqrtδ, ne_of_gt hsqrtw]
  nlinarith [Real.sq_sqrt hδ.le, Real.sq_sqrt hw.le]

/-- The Gaussian finite-dimensional negative log posterior, up to an additive constant. -/
@[book_ref "p13-ri-rem-bayes"]
def gaussianNegativeLogPosterior {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (noiseVariance priorVariance : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / (2 * noiseVariance)) * ‖K.toEuclideanLin x - y‖ ^ 2 +
    (1 / (2 * priorVariance)) * ‖x‖ ^ 2

/-- The Gaussian posterior covariance in the finite-dimensional isotropic model. -/
@[book_ref "p13-ri-rem-bayes"]
noncomputable def gaussianPosteriorCovariance {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ) (noiseVariance priorVariance : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  noiseVariance • (Matrix.transpose K * K +
    (noiseVariance / priorVariance) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹

/-- Isotopic Gaussian MAP minimizers are exactly Tikhonov minimizers with `α=σ²/τ²`. -/
@[book_ref "p13-ri-rem-bayes"]
theorem gaussianMAP_iff_tikhonovMinimizer {m n : ℕ}
    (K : Matrix (Fin m) (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin m))
    (noiseVariance priorVariance : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (hnoise : 0 < noiseVariance) (hprior : 0 < priorVariance) :
    (∀ z, gaussianNegativeLogPosterior K y noiseVariance priorVariance x ≤
      gaussianNegativeLogPosterior K y noiseVariance priorVariance z) ↔
      (∀ z, tikhonovObjective K y (noiseVariance / priorVariance) x ≤
        tikhonovObjective K y (noiseVariance / priorVariance) z) := by
  have hscale : 0 < 1 / noiseVariance := one_div_pos.mpr hnoise
  have hobj (z : EuclideanSpace ℝ (Fin n)) :
      gaussianNegativeLogPosterior K y noiseVariance priorVariance z =
        (1 / noiseVariance) * tikhonovObjective K y (noiseVariance / priorVariance) z := by
    unfold gaussianNegativeLogPosterior tikhonovObjective
    field_simp [ne_of_gt hnoise, ne_of_gt hprior]
  constructor
  · intro h z
    have h' : (1 / noiseVariance) *
        tikhonovObjective K y (noiseVariance / priorVariance) x ≤
          (1 / noiseVariance) *
            tikhonovObjective K y (noiseVariance / priorVariance) z := by
      calc
        (1 / noiseVariance) * tikhonovObjective K y (noiseVariance / priorVariance) x =
            gaussianNegativeLogPosterior K y noiseVariance priorVariance x := (hobj x).symm
        _ ≤ gaussianNegativeLogPosterior K y noiseVariance priorVariance z := h z
        _ = (1 / noiseVariance) *
            tikhonovObjective K y (noiseVariance / priorVariance) z := hobj z
    exact (mul_le_mul_iff_of_pos_left hscale).1 h'
  · intro h z
    have h' := (mul_le_mul_iff_of_pos_left hscale).2 (h z)
    calc
      gaussianNegativeLogPosterior K y noiseVariance priorVariance x =
          (1 / noiseVariance) *
            tikhonovObjective K y (noiseVariance / priorVariance) x := hobj x
      _ ≤ (1 / noiseVariance) *
          tikhonovObjective K y (noiseVariance / priorVariance) z := h'
      _ = gaussianNegativeLogPosterior K y noiseVariance priorVariance z := (hobj z).symm

/-- The symmetric preconditioned operator `L⁻¹ A L⁻ᵀ`. -/
@[book_ref "p13-ri-def-precond"]
def symmetricPreconditionedOperator {n : ℕ} (A Linv : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := Linv * A * Matrix.transpose Linv

/-- One damped Jacobi smoother `I - ω D⁻¹ A`. -/
@[book_ref "p13-ri-def-precond"]
def dampedJacobiSmoother {n : ℕ} (Dinv A : Matrix (Fin n) (Fin n) ℝ) (ω : ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) - ω • (Dinv * A)

/-- The two-grid error propagator with the stated pre- and post-smoothing counts. -/
@[book_ref "p13-ri-def-precond"]
def twoGridErrorPropagator {n : ℕ} (S C : Matrix (Fin n) (Fin n) ℝ)
    (ν₁ ν₂ : ℕ) : Matrix (Fin n) (Fin n) ℝ := S ^ ν₂ * C * S ^ ν₁

/-- The Fourier amplification factor of one damped Jacobi step for the 1D Poisson operator. -/
@[book_ref "p13-ri-def-precond"]
def oneDJacobiAmplification (θ : ℝ) : ℝ :=
  1 - (4 / 3 : ℝ) * (Real.sin (θ / 2)) ^ 2

/-- Damped Jacobi with weight `2/3` contracts every 1D Poisson high frequency by `1/3`. -/
@[book_ref "p13-ri-prop-multigrid"]
theorem oneDJacobi_highFrequency_bound {θ : ℝ}
    (hθlo : Real.pi / 2 ≤ θ) (hθhi : θ ≤ Real.pi) :
    |oneDJacobiAmplification θ| ≤ 1 / 3 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hquarter : Real.pi / 4 ≤ θ / 2 := by linarith
  have hhalf : θ / 2 ≤ Real.pi / 2 := by linarith
  have hsinlo : Real.sqrt 2 / 2 ≤ Real.sin (θ / 2) := by
    rw [← Real.sin_pi_div_four]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hhalf hquarter
  have hsinhi : Real.sin (θ / 2) ≤ 1 := Real.sin_le_one _
  have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsinLowerNonneg : 0 ≤ Real.sqrt 2 / 2 := by positivity
  have hsinNonneg : 0 ≤ Real.sin (θ / 2) := hsinLowerNonneg.trans hsinlo
  have hquarterSq : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
    nlinarith [hsqrt2]
  have hlow : (1 / 2 : ℝ) ≤ (Real.sin (θ / 2)) ^ 2 := by
    have hsq := (sq_le_sq₀ hsinLowerNonneg hsinNonneg).2 hsinlo
    rw [hquarterSq] at hsq
    exact hsq
  have hhigh : (Real.sin (θ / 2)) ^ 2 ≤ 1 := by
    have hsq := (sq_le_sq₀ hsinNonneg (show 0 ≤ (1 : ℝ) by norm_num)).2 hsinhi
    simpa using hsq
  unfold oneDJacobiAmplification
  rw [abs_le]
  constructor <;> nlinarith

end

end NumericalAnalysis.RandomizedNlaAndInverseProblems

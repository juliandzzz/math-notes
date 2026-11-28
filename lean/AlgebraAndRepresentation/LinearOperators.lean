module

public import Mathlib
public meta import WebMeta
public import AlgebraAndRepresentation.RingsAndFields
public import AlgebraAndRepresentation.ModulesAndVectorSpaces



@[expose] public section

namespace AlgebraAndRepresentation.LinearOperators

open scoped InnerProductSpace

universe u v w

/-!
# Linear operators and structure

This module uses Mathlib's canonical coordinate, eigenvalue, polynomial, and
inner-product objects. The declarations carrying `book_ref` attributes state
the corresponding textbook definitions or results without changing their
mathematical hypotheses.
-/

section Coordinates

variable {K : Type u} [Field K]
variable {V : Type v} {W : Type w}
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*} {κ : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The coordinates of a vector in an ordered basis. -/
@[book_ref "co3-def-matrix"]
noncomputable def coordinateVector (b : Module.Basis ι K V) (x : V) : ι → K := b.repr x

/-- The coordinate matrix of a linear map in the specified domain and codomain bases. -/
@[book_ref "co3-def-matrix"]
noncomputable def coordinateMatrix (b : Module.Basis ι K V) (c : Module.Basis κ K W) (T : V →ₗ[K] W) : Matrix κ ι K :=
  LinearMap.toMatrix b c T

/-- In basis coordinates, composition is multiplication in the order of application. -/
@[book_ref "co3-prop-matrix-composite"]
theorem coordinateMatrix_comp {τ : Type*} [Fintype τ] [DecidableEq τ]
    {U : Type*} [AddCommGroup U] [Module K U]
    (a : Module.Basis ι K V) (b : Module.Basis κ K W) (c : Module.Basis τ K U)
    (T : V →ₗ[K] W) (S : W →ₗ[K] U) :
    coordinateMatrix a c (S.comp T) = coordinateMatrix b c S * coordinateMatrix a b T := by
  exact LinearMap.toMatrix_comp a b c S T

/-- Change of basis conjugates the matrix of an endomorphism. -/
@[book_ref "co3-thm-change-of-basis"]
theorem changeOfBasis {b b' : Module.Basis ι K V} (T : V →ₗ[K] V) :
    ∃ P Q : Matrix ι ι K, P * Q = 1 ∧ Q * P = 1 ∧
      LinearMap.toMatrix b' b' T = Q * LinearMap.toMatrix b b T * P := by
  let P : Matrix ι ι K := LinearMap.toMatrix b' b (LinearMap.id : V →ₗ[K] V)
  let Q : Matrix ι ι K := LinearMap.toMatrix b b' (LinearMap.id : V →ₗ[K] V)
  refine ⟨P, Q, ?_, ?_, ?_⟩
  · dsimp [P, Q]
    rw [← LinearMap.toMatrix_comp b b' b (LinearMap.id : V →ₗ[K] V)
      (LinearMap.id : V →ₗ[K] V)]
    simp
  · dsimp [P, Q]
    rw [← LinearMap.toMatrix_comp b' b b' (LinearMap.id : V →ₗ[K] V)
      (LinearMap.id : V →ₗ[K] V)]
    simp
  · have h₁ : LinearMap.toMatrix b' b' T = Q * LinearMap.toMatrix b' b T := by
      calc
        LinearMap.toMatrix b' b' T =
            LinearMap.toMatrix b' b' ((LinearMap.id : V →ₗ[K] V).comp T) := by simp
        _ = LinearMap.toMatrix b b' (LinearMap.id : V →ₗ[K] V) *
            LinearMap.toMatrix b' b T := LinearMap.toMatrix_comp b' b b'
              (LinearMap.id : V →ₗ[K] V) T
        _ = Q * LinearMap.toMatrix b' b T := by rfl
    have h₂ : LinearMap.toMatrix b' b T = LinearMap.toMatrix b b T * P := by
      calc
        LinearMap.toMatrix b' b T =
            LinearMap.toMatrix b' b (T.comp (LinearMap.id : V →ₗ[K] V)) := by simp
        _ = LinearMap.toMatrix b b T *
            LinearMap.toMatrix b' b (LinearMap.id : V →ₗ[K] V) :=
              LinearMap.toMatrix_comp b' b b T (LinearMap.id : V →ₗ[K] V)
        _ = LinearMap.toMatrix b b T * P := by rfl
    calc
      LinearMap.toMatrix b' b' T = Q * LinearMap.toMatrix b' b T := h₁
      _ = Q * (LinearMap.toMatrix b b T * P) := by rw [h₂]
      _ = Q * LinearMap.toMatrix b b T * P := by rw [Matrix.mul_assoc]

/-- The matrix of the dual map in dual bases is the transpose. -/
@[book_ref "co3-proposition-dual-transpose"]
theorem dual_matrix_is_transpose (b : Module.Basis ι K V) (c : Module.Basis κ K W)
    (T : V →ₗ[K] W) :
    LinearMap.toMatrix c.dualBasis b.dualBasis (Module.Dual.transpose T) =
      Matrix.transpose (LinearMap.toMatrix b c T) := by
  exact LinearMap.toMatrix_transpose T

end Coordinates

section Similarity

variable {K : Type u} [Field K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Two square matrices are similar precisely when conjugate by an invertible matrix. -/
@[book_ref "co3-def-similar"]
def MatricesSimilar (A B : Matrix ι ι K) : Prop :=
  ∃ P Q : Matrix ι ι K, P * Q = 1 ∧ Q * P = 1 ∧ B = Q * A * P

/-- The similarity relation is reflexive, witnessed by the identity matrix. -/
theorem matricesSimilar_refl (A : Matrix ι ι K) : MatricesSimilar A A := by
  refine ⟨1, 1, ?_, ?_, ?_⟩ <;> simp

end Similarity

section Operators

variable {K : Type u} [Field K]
variable {V : Type v} [AddCommGroup V] [Module K V]
variable (T : Module.End K V)

/-- A scalar is an eigenvalue exactly when its eigenspace is nonzero. -/
@[book_ref "co3-def-eigenvalue"]
abbrev IsEigenvalue (T : Module.End K V) (μ : K) : Prop := T.HasEigenvalue μ

/-- A nonzero vector satisfying the eigenvector equation. -/
abbrev IsEigenvector (T : Module.End K V) (μ : K) (x : V) : Prop :=
  Module.End.HasEigenvector T μ x

/-- The eigenspace is the kernel of the shifted operator. -/
@[book_ref "co3-def-eigenvalue"]
def eigenspace (T : Module.End K V) (μ : K) : Submodule K V := T.eigenspace μ

/-- The eigenspace agrees with the kernel of `T - μ id`. -/
theorem eigenspace_eq_kernel (T : Module.End K V) (μ : K) :
    eigenspace T μ = LinearMap.ker (T - μ • 1) := by
  exact Module.End.eigenspace_def

/-- The eigenvalue condition is noninjectivity of the shifted operator and, in finite
dimension, is equivalent to a nonzero-dimensional kernel. -/
@[book_ref "co3-prop-eigenvalue-noninvertible"]
theorem eigenvalue_iff_shift_noninjective_and_positive_kernel
    [FiniteDimensional K V] (T : Module.End K V) (μ : K) :
    (T.HasEigenvalue μ ↔ ¬ Function.Injective (T - μ • (1 : Module.End K V))) ∧
      (T.HasEigenvalue μ ↔ 0 < Module.finrank K
        (LinearMap.ker (T - μ • (1 : Module.End K V)))) := by
  have hEigen : T.HasEigenvalue μ ↔
      LinearMap.ker (T - μ • (1 : Module.End K V)) ≠ ⊥ := by
    rw [← Module.End.eigenspace_def, Module.End.hasEigenvalue_iff]
  have hInjective :=
    AlgebraAndRepresentation.ModulesAndVectorSpaces.injective_iff_kernel_eq_bot
      (T - μ • (1 : Module.End K V))
  have hDim : LinearMap.ker (T - μ • (1 : Module.End K V)) ≠ ⊥ ↔
      0 < Module.finrank K (LinearMap.ker (T - μ • (1 : Module.End K V))) := by
    constructor
    · intro h
      have h' := (Submodule.one_le_finrank_iff).2 h
      omega
    · intro h
      apply (Submodule.one_le_finrank_iff).1
      omega
  constructor
  · exact hEigen.trans <| by simpa [ne_eq] using (not_congr hInjective).symm
  · exact hEigen.trans hDim

/-- An invariant subspace is carried into itself by the operator. -/
@[book_ref "co3-def-invariant"]
def IsInvariantSubspace (T : Module.End K V) (U : Submodule K V) : Prop :=
  ∀ x ∈ U, T x ∈ U

/-- The minimal polynomial of a finite-dimensional endomorphism. -/
@[book_ref "co3-def-minimal-polynomial"]
noncomputable abbrev minimalPolynomial [FiniteDimensional K V]
    (T : Module.End K V) : Polynomial K := minpoly K T

/-- Eigenvalues are exactly the roots of the minimal polynomial. -/
theorem hasEigenvalue_iff_minimalPolynomial_root [FiniteDimensional K V]
    (T : Module.End K V) (μ : K) :
    T.HasEigenvalue μ ↔ (minpoly K T).IsRoot μ :=
  Module.End.hasEigenvalue_iff_isRoot

/-- Generalized eigenspace as the union of kernels of positive powers. -/
@[book_ref "co3-def-generalized-eigenspace"]
def generalizedEigenspace (T : Module.End K V) (μ : K) : Submodule K V :=
  T.genEigenspace μ ⊤

/-- Membership means that some finite power of `T - μ id` kills the vector. -/
theorem mem_generalizedEigenspace_iff (T : Module.End K V) (μ : K) (x : V) :
    x ∈ generalizedEigenspace T μ ↔
      ∃ n : ℕ, x ∈ LinearMap.ker ((T - μ • 1) ^ n) := by
  exact Module.End.mem_genEigenspace_top

/-- A matrix is upper triangular when its entries below the diagonal vanish. -/
@[book_ref "co3-def-upper-triangular"]
def IsUpperTriangular {ι : Type*} [LinearOrder ι] (A : Matrix ι ι K) : Prop :=
  ∀ i j, i > j → A i j = 0

/-- Eigenvectors for pairwise distinct eigenvalues are linearly independent. -/
@[book_ref "co3-lem-eigenvectors-independent"]
theorem distinct_eigenvectors_linearlyIndependent {ι : Type*}
    (μ : ι → K) (v : ι → V)
    (hμ : Function.Injective μ) (hv : ∀ i, Module.End.HasEigenvector T (μ i) (v i)) :
    LinearIndependent K v :=
  Module.End.eigenvectors_linearIndependent' T μ hμ v hv

end Operators

section EigenvalueExistence

variable {K : Type u} [Field K] [IsAlgClosed K]
variable {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A nonzero finite-dimensional vector space over an algebraically closed field
has an eigenvalue for every endomorphism. -/
@[book_ref "co3-thm-eigenvalue-exists"]
theorem eigenvalue_exists [Nontrivial V] (T : Module.End K V) :
    ∃ μ : K, T.HasEigenvalue μ := by
  exact Module.End.exists_eigenvalue T

end EigenvalueExistence

section InnerProducts

variable {K : Type u} [RCLike K]
variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace K V]

/-- A real or complex inner product space in Mathlib's standard formulation. -/
@[book_ref "co3-def-inner-product"]
abbrev InnerProductStructure := InnerProductSpace K V

/-- An orthonormal family has inner products given by the Kronecker delta. -/
@[book_ref "co3-def-orthonormal"]
def IsOrthonormalFamily {ι : Type*} (e : ι → V) : Prop := Orthonormal K e

/-- Cauchy--Schwarz, including its equality characterization by scalar dependence. -/
@[book_ref "co3-thm-cauchy-schwarz"]
theorem cauchySchwarz (x y : V) :
    ‖⟪x, y⟫_K‖ ≤ ‖x‖ * ‖y‖ ∧
      (‖⟪x, y⟫_K‖ = ‖x‖ * ‖y‖ ↔ x = 0 ∨ ∃ c : K, y = c • x) := by
  exact ⟨norm_inner_le_norm x y, (norm_inner_eq_norm_tfae K x y).out 1 3⟩

/- This statement uses the canonical underlying real inner product when `K = ℂ`. -/
set_option linter.style.haveILetI false in
@[book_ref "co3-cor-triangle-pythagoras"]
theorem triangleAndPythagoras {E : Type*} [NormedAddCommGroup E]
    {K : Type*} [RCLike K] [InnerProductSpace K E] (x y : E) :
    ‖x + y‖ ≤ ‖x‖ + ‖y‖ ∧
      (‖x + y‖ = ‖x‖ + ‖y‖ ↔
        ((‖y‖ : ℝ) : K) • x = ((‖x‖ : ℝ) : K) • y) ∧
      (inner K x y = 0 → ‖x + y‖ * ‖x + y‖ = ‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal K E
  refine ⟨norm_add_le x y, ?_, ?_⟩
  · simpa using (norm_add_eq_iff_real (x := x) (y := y))
  · intro h
    have hR : inner ℝ x y = 0 := by
      change RCLike.re (inner K x y) = 0
      rw [h]
      simp
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero x y hR

/-- An orthogonal complement gives a direct-sum decomposition in finite dimension. -/
@[book_ref "co3-thm-orthogonal-decomposition"]
theorem orthogonal_decomposition {K : Type*} [RCLike K] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace K E] [FiniteDimensional K E]
    (U : Submodule K E) : IsCompl U Uᗮ :=
  U.isCompl_orthogonal

/-- In finite-dimensional inner product spaces, every linear map has a unique adjoint. -/
@[book_ref "co3-thm-adjoint-exists"]
theorem adjoint_exists_unique {K : Type*} [RCLike K] {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace K E]
    [NormedAddCommGroup F] [InnerProductSpace K F]
    [FiniteDimensional K E] [FiniteDimensional K F] (T : E →ₗ[K] F) :
    ∃! S : F →ₗ[K] E, ∀ x y, ⟪T x, y⟫_K = ⟪x, S y⟫_K := by
  refine ⟨T.adjoint, ?_, ?_⟩
  · intro x y
    exact (LinearMap.adjoint_inner_right T x y).symm
  · intro S h
    have hT : T = S.adjoint := (LinearMap.eq_adjoint_iff T S).2 h
    calc
      S = S.adjoint.adjoint := (LinearMap.adjoint_adjoint S).symm
      _ = T.adjoint := by rw [← hT]

end InnerProducts

section SingularValues

variable {K : Type*} [RCLike K]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace K V] [FiniteDimensional K V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace K W] [FiniteDimensional K W]

/-- A singular value is a nonnegative square root of an eigenvalue of `T†T`. -/
@[book_ref "co3-def-singular-values"]
def IsSingularValue (T : V →ₗ[K] W) (σ : ℝ) : Prop :=
  0 ≤ σ ∧ Module.End.HasEigenvalue (T.adjoint.comp T) ((σ : K) ^ 2)

/-- The multiplicity of a singular value is the dimension of the corresponding eigenspace
of `T†T`. -/
noncomputable def singularValueMultiplicity (T : V →ₗ[K] W) (σ : ℝ) : ℕ :=
  Module.finrank K (eigenspace (T.adjoint.comp T) ((σ : K) ^ 2))

end SingularValues

section GramSchmidt

variable {K : Type*} [RCLike K] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace K E]

/-- Gram--Schmidt produces an orthonormal family with the same span at every prefix. -/
@[book_ref "co3-thm-gram-schmidt"]
theorem gramSchmidt_prefix_spans {n : ℕ} (v : Fin n → E)
    (hv : LinearIndependent K v) :
    Orthonormal K (InnerProductSpace.gramSchmidtNormed K v) ∧
      ∀ j : Fin n,
        Submodule.span K (InnerProductSpace.gramSchmidtNormed K v '' Set.Iic j) =
          Submodule.span K (v '' Set.Iic j) := by
  refine ⟨InnerProductSpace.gramSchmidtNormed_orthonormal hv, ?_⟩
  intro j
  rw [InnerProductSpace.span_gramSchmidtNormed, InnerProductSpace.span_gramSchmidt_Iic]

end GramSchmidt

section AdjointMatrix

variable {K : Type*} [RCLike K]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace K V] [FiniteDimensional K V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace K W] [FiniteDimensional K W]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- In orthonormal bases, the matrix of the adjoint is the conjugate transpose. -/
@[book_ref "co3-prop-adjoint-matrix"]
theorem adjoint_matrix_conjugateTranspose (b : OrthonormalBasis ι K V)
    (c : OrthonormalBasis κ K W) (T : V →ₗ[K] W) :
    LinearMap.toMatrix c.toBasis b.toBasis T.adjoint =
      Matrix.conjTranspose (LinearMap.toMatrix b.toBasis c.toBasis T) :=
  LinearMap.toMatrix_adjoint b c T

end AdjointMatrix

section OrthogonalProjections

variable {K : Type*} [RCLike K]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace K V] [FiniteDimensional K V]

/-- Projection onto `U` along its orthogonal complement. -/
@[book_ref "co3-def-orthogonal-projection"]
noncomputable def orthogonalProjection (U : Submodule K V) : V →ₗ[K] V :=
  U.starProjection.toLinearMap

/-- Orthogonal projections are self-adjoint idempotents with the stated range and kernel;
conversely every symmetric idempotent is the orthogonal projection onto its range. -/
@[book_ref "co3-prop-orthogonal-projection"]
theorem orthogonal_projection_characterization (U : Submodule K V) :
    (IsIdempotentElem (orthogonalProjection U) ∧
      (orthogonalProjection U).IsSymmetric ∧
      LinearMap.range (orthogonalProjection U) = U ∧
      LinearMap.ker (orthogonalProjection U) = Uᗮ) ∧
      (∀ P : V →ₗ[K] V, P.IsSymmetricProjection →
        P = orthogonalProjection (LinearMap.range P)) := by
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · have hIdem := congrArg (fun P : V →L[K] V => P.toLinearMap)
        U.isIdempotentElem_starProjection
      change (orthogonalProjection U) * (orthogonalProjection U) = orthogonalProjection U
      simpa [orthogonalProjection] using hIdem
    · exact U.starProjection_isSymmetric
    · simp [orthogonalProjection]
    · simp [orthogonalProjection]
  · intro P hP
    rcases P.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hP with ⟨hRange, hEq⟩
    simpa [orthogonalProjection] using hEq

end OrthogonalProjections

section OperatorSymmetry

variable {K : Type*} [RCLike K]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace K V] [FiniteDimensional K V]

/-- Self-adjointness is symmetry with respect to the inner product. -/
@[book_ref "co3-def-self-adjoint-normal"]
abbrev IsSelfAdjointOperator (T : V →ₗ[K] V) : Prop := T.IsSymmetric

/-- Normality means commuting with the adjoint. -/
@[book_ref "co3-def-self-adjoint-normal"]
def IsNormalOperator (T : V →ₗ[K] V) : Prop := T.adjoint.comp T = T.comp T.adjoint

end OperatorSymmetry

section SelfAdjointEigenvalues

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {T : V →ₗ[ℂ] V}

/-- A self-adjoint operator on a complex inner product space has real eigenvalues, and
eigenvectors for distinct eigenvalues are orthogonal. -/
@[book_ref "co3-prop-selfadjoint-eigenvalues"]
theorem selfAdjoint_eigenvalue_properties (hT : T.IsSymmetric) :
    (∀ μ, Module.End.HasEigenvalue T μ → star μ = μ) ∧
      (∀ μ ν x y, μ ≠ ν → Module.End.HasEigenvector T μ x →
        Module.End.HasEigenvector T ν y → inner ℂ x y = 0) := by
  constructor
  · intro μ hμ
    exact hT.conj_eigenvalue_eq_self hμ
  · intro μ ν x y hμν hx hy
    have horth := hT.orthogonalFamily_eigenspaces
    exact horth hμν ⟨x, hx.1⟩ ⟨y, hy.1⟩

end SelfAdjointEigenvalues

section MatrixExamples

abbrev Index2 := Fin 2

def matrixA : Matrix Index2 Index2 ℝ := !![2, 1; 0, 3]
def matrixD : Matrix Index2 Index2 ℝ := !![2, 0; 0, 3]
def matrixP : Matrix Index2 Index2 ℝ := !![1, 1; 0, 1]
def matrixQ : Matrix Index2 Index2 ℝ := !![1, -1; 0, 1]

/-- The worked similarity calculation and the invariance of the identity matrix's similarity class. -/
@[book_ref "co3-ex-similarity-check"]
theorem similarity_calculation_and_identity_class :
    MatricesSimilar matrixA matrixD ∧
      (∀ B : Matrix Index2 Index2 ℝ, MatricesSimilar (1 : Matrix Index2 Index2 ℝ) B →
        B = 1) ∧ matrixA ≠ 1 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨matrixP, matrixQ, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [matrixP, matrixQ, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [matrixP, matrixQ, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [matrixA, matrixD, matrixP, matrixQ, Matrix.mul_apply,
          Matrix.one_apply, Fin.sum_univ_two]
  · intro B h
    rcases h with ⟨P, Q, _hPQ, hQP, hB⟩
    calc
      B = Q * (1 : Matrix Index2 Index2 ℝ) * P := hB
      _ = 1 := by simpa using hQP
  · intro h
    have h00 := congrArg (fun M : Matrix Index2 Index2 ℝ => M 0 0) h
    norm_num [matrixA] at h00

def exerciseMatrixA : Matrix Index2 Index2 ℝ := !![2, 1; 0, 3]
def exerciseMatrixB : Matrix Index2 Index2 ℝ := !![3, 0; 0, 2]
def exerciseTransition : Matrix Index2 Index2 ℝ := !![1, 1; 1, 0]
def exerciseTransitionInverse : Matrix Index2 Index2 ℝ := !![0, 1; 1, -1]

/-- The foundational exercise's change-of-basis matrix, square, and non-invariant entry. -/
@[book_ref "co3-exer-op-matrix"]
theorem foundational_matrix_exercise :
    exerciseTransition * exerciseTransitionInverse = 1 ∧
      exerciseTransitionInverse * exerciseTransition = 1 ∧
      exerciseMatrixB = exerciseTransitionInverse * exerciseMatrixA * exerciseTransition ∧
      exerciseMatrixA ^ 2 = !![4, 5; 0, 9] ∧
      exerciseMatrixB ^ 2 = !![9, 0; 0, 4] ∧
      exerciseMatrixB ^ 2 = exerciseMatrixB * exerciseMatrixB ∧
      exerciseMatrixA 0 1 = 1 ∧ exerciseMatrixB 0 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [exerciseTransition, exerciseTransitionInverse, Matrix.mul_apply,
        Matrix.one_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [exerciseTransition, exerciseTransitionInverse, Matrix.mul_apply,
        Matrix.one_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [exerciseMatrixA, exerciseMatrixB, exerciseTransition,
        exerciseTransitionInverse, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [exerciseMatrixA, Matrix.mul_apply, Fin.sum_univ_two, pow_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [exerciseMatrixB, Matrix.mul_apply, Fin.sum_univ_two, pow_two]
  · simp [pow_two]
  · constructor
    · simp [exerciseMatrixA]
    · simp [exerciseMatrixB]

def realSelfAdjointMatrix : Matrix Index2 Index2 ℝ := !![2, 1; 1, 2]
def complexSelfAdjointMatrix : Matrix Index2 Index2 ℂ := !![1, Complex.I; -Complex.I, 1]
def rotationMatrix : Matrix Index2 Index2 ℝ := !![0, -1; 1, 0]
def nonnormalMatrix : Matrix Index2 Index2 ℝ := !![1, 1; 0, 2]
def diagonalMatrix : Matrix Index2 Index2 ℝ := !![1, 0; 0, 2]

/-- Concrete self-adjoint, normal non-self-adjoint, and diagonalizable non-normal examples. -/
@[book_ref "co3-ex-self-adjoint-normal"]
theorem selfAdjoint_normal_matrix_examples :
    Matrix.conjTranspose realSelfAdjointMatrix = realSelfAdjointMatrix ∧
      Matrix.conjTranspose complexSelfAdjointMatrix = complexSelfAdjointMatrix ∧
      rotationMatrix.transpose * rotationMatrix = 1 ∧
      rotationMatrix * rotationMatrix.transpose = 1 ∧
      rotationMatrix.transpose ≠ rotationMatrix ∧
      nonnormalMatrix.transpose * nonnormalMatrix ≠
        nonnormalMatrix * nonnormalMatrix.transpose ∧
      MatricesSimilar nonnormalMatrix diagonalMatrix := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [realSelfAdjointMatrix, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [complexSelfAdjointMatrix, Matrix.conjTranspose_apply]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [rotationMatrix, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [rotationMatrix, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  · intro h
    have h01 := congrArg (fun M : Matrix Index2 Index2 ℝ => M 0 1) h
    norm_num [rotationMatrix] at h01
  · intro h
    have h00 := congrArg (fun M : Matrix Index2 Index2 ℝ => M 0 0) h
    norm_num [nonnormalMatrix, Matrix.mul_apply, Fin.sum_univ_two] at h00
  · refine ⟨matrixP, matrixQ, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [matrixP, matrixQ, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [matrixP, matrixQ, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [nonnormalMatrix, diagonalMatrix, matrixP, matrixQ, Matrix.mul_apply,
          Matrix.one_apply, Fin.sum_univ_two]

def orthogonalProjectionMatrix : Matrix Index2 Index2 ℝ := !![1, 0; 0, 0]
def obliqueProjectionMatrix : Matrix Index2 Index2 ℝ := !![1, 1; 0, 0]

/-- Symmetric and nonsymmetric idempotent matrices distinguish orthogonal and oblique projections. -/
@[book_ref "co3-ex-orthogonal-vs-oblique"]
theorem orthogonal_and_oblique_projection_examples :
    orthogonalProjectionMatrix * orthogonalProjectionMatrix = orthogonalProjectionMatrix ∧
      orthogonalProjectionMatrix.transpose = orthogonalProjectionMatrix ∧
      obliqueProjectionMatrix * obliqueProjectionMatrix = obliqueProjectionMatrix ∧
      obliqueProjectionMatrix.transpose ≠ obliqueProjectionMatrix := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [orthogonalProjectionMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [orthogonalProjectionMatrix]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [obliqueProjectionMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h01 := congrArg (fun M : Matrix Index2 Index2 ℝ => M 0 1) h
    norm_num [obliqueProjectionMatrix] at h01

end MatrixExamples

section Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The real spectral theorem: a self-adjoint endomorphism has an orthonormal eigenbasis. -/
@[book_ref "co3-thm-spectral-real"]
theorem real_spectral_theorem (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
      (μ : Fin (Module.finrank ℝ E) → ℝ),
      ∀ i, Module.End.HasEigenvector T (μ i) (b i) :=
  AlgebraAndRepresentation.ModulesAndVectorSpaces.exists_orthonormalBasis_eigenvectors T hT

end Spectral

end AlgebraAndRepresentation.LinearOperators

end

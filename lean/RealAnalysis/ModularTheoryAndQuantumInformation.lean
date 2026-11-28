module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace RealAnalysis.ModularTheoryAndQuantumInformation

open scoped BigOperators

noncomputable section

/-- The complex `n × n` matrices, representing operators on a finite-dimensional Hilbert space. -/
@[book_ref "p6-mq-def-cptp"]
abbrev QuantumMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Hermiticity of a finite complex matrix, expressed by conjugate-transpose invariance. -/
@[book_ref "p6-mq-def-cptp"]
def IsHermitianMatrix {n : ℕ} (A : QuantumMatrix n) : Prop := star A = A

/--
Positive semidefiniteness of a finite complex matrix: it is Hermitian and its quadratic form has
nonnegative real part on every vector. For a Hermitian matrix the quadratic form is real, so this
is the usual finite-dimensional PSD condition without ordering the complex numbers themselves.
-/
@[book_ref "p6-mq-def-cptp"]
def IsPositiveSemidefinite {n : ℕ} (A : QuantumMatrix n) : Prop :=
  IsHermitianMatrix A ∧ ∀ x : Fin n → ℂ, 0 ≤ (dotProduct (star x) (Matrix.mulVec A x)).re

/--
Finite-dimensional faithful density data in the Hilbert--Schmidt standard form. `root` is positive
and self-adjoint, `rootInv` is its self-adjoint two-sided inverse, and `root * root` is a density
matrix of trace one. Positivity uses the explicit finite-matrix quadratic-form predicate above.
This record encodes the finite matrix model, not arbitrary von Neumann-algebra hypotheses.
-/
@[book_ref "p6-mq-def-tomita"]
structure FaithfulDensityMatrix (n : ℕ) where
  root : QuantumMatrix n
  rootInv : QuantumMatrix n
  rootHermitian : IsHermitianMatrix root
  rootInvHermitian : IsHermitianMatrix rootInv
  rootPositive : IsPositiveSemidefinite root
  rootInverseLeft : rootInv * root = 1
  rootInverseRight : root * rootInv = 1
  densityPositive : IsPositiveSemidefinite (root * root)
  traceOne : (root * root).trace = 1

/-- The finite density matrix determined by the positive square-root data. -/
@[book_ref "p6-mq-def-tomita"]
def finiteDensityMatrix {n : ℕ} (ρ : FaithfulDensityMatrix n) : QuantumMatrix n :=
  ρ.root * ρ.root

/-- The algebraic inverse candidate `(ρ¹ᐟ²)⁻¹(ρ¹ᐟ²)⁻¹` for a faithful finite density matrix. -/
@[book_ref "p6-mq-def-tomita"]
def finiteDensityMatrixInv {n : ℕ} (ρ : FaithfulDensityMatrix n) : QuantumMatrix n :=
  ρ.rootInv * ρ.rootInv

/-- The finite-dimensional Tomita operator formula `S(X) = ρ⁻¹ᐟ² X† ρ¹ᐟ²`. -/
@[book_ref "p6-mq-def-tomita"]
def tomitaOperator {n : ℕ} (ρ : FaithfulDensityMatrix n) (X : QuantumMatrix n) : QuantumMatrix n :=
  ρ.rootInv * star X * ρ.root

/-- The modular conjugation on the Hilbert--Schmidt matrix model is conjugate transpose. -/
@[book_ref "p6-mq-def-tomita"]
def modularConjugation {n : ℕ} (X : QuantumMatrix n) : QuantumMatrix n := star X

/-- The positive square-root modular action `Δ¹ᐟ²(X) = ρ¹ᐟ² X ρ⁻¹ᐟ²`. -/
@[book_ref "p6-mq-def-tomita"]
def modularSquareRoot {n : ℕ} (ρ : FaithfulDensityMatrix n) (X : QuantumMatrix n) : QuantumMatrix n :=
  ρ.root * X * ρ.rootInv

/-- The finite-dimensional modular operator `Δ(X) = ρ X ρ⁻¹` in the matrix standard form. -/
@[book_ref "p6-mq-def-tomita"]
def modularOperator {n : ℕ} (ρ : FaithfulDensityMatrix n) (X : QuantumMatrix n) : QuantumMatrix n :=
  (ρ.root * ρ.root) * X * (ρ.rootInv * ρ.rootInv)

/-- Squaring the modular square-root action gives the modular operator. -/
@[book_ref "p6-mq-thm-tomita-takesaki"]
theorem modularSquareRoot_comp {n : ℕ} (ρ : FaithfulDensityMatrix n) (X : QuantumMatrix n) :
    modularSquareRoot ρ (modularSquareRoot ρ X) = modularOperator ρ X := by
  simp [modularSquareRoot, modularOperator, mul_assoc]

/-- Left multiplication in the standard Hilbert--Schmidt representation. -/
@[book_ref "p6-mq-def-tomita"]
def leftMatrixAction {n : ℕ} (A X : QuantumMatrix n) : QuantumMatrix n := A * X

/-- Right multiplication in the standard Hilbert--Schmidt representation. -/
@[book_ref "p6-mq-def-tomita"]
def rightMatrixAction {n : ℕ} (X A : QuantumMatrix n) : QuantumMatrix n := X * A

/--
Finite-dimensional Tomita identities in the full matrix algebra: `S = J Δ¹ᐟ²`, and `J` sends left
multiplication by `A` to right multiplication by `A†`. This proves the algebraic matrix-model
identities only; it does not assert the general unbounded-operator closure, polar decomposition,
commutant theorem, or KMS strip analyticity for arbitrary von Neumann algebras.
-/
@[book_ref "p6-mq-thm-tomita-takesaki"]
theorem finiteDimensionalTomitaPolarFormula {n : ℕ} (ρ : FaithfulDensityMatrix n)
    (X : QuantumMatrix n) : tomitaOperator ρ X = modularConjugation (modularSquareRoot ρ X) := by
  have hroot : star ρ.root = ρ.root := ρ.rootHermitian
  have hrootInv : star ρ.rootInv = ρ.rootInv := ρ.rootInvHermitian
  change ρ.rootInv * star X * ρ.root = star (ρ.root * X * ρ.rootInv)
  rw [star_mul, star_mul, hrootInv, hroot]
  simp [mul_assoc]

@[book_ref "p6-mq-thm-tomita-takesaki"]
theorem modularConjugation_intertwines_left_right {n : ℕ} (A X : QuantumMatrix n) :
    modularConjugation (leftMatrixAction A (modularConjugation X)) =
      rightMatrixAction X (star A) := by
  simp [modularConjugation, leftMatrixAction, rightMatrixAction]

/--
The finite-matrix KMS boundary identity at inverse temperature one. When `U = ρ^(it)` and
`UInv = ρ^(-it)`, this is the algebraic boundary relation at `t - i`. The proof uses cyclic
matrix trace and `Uρ = ρU`; it does not establish analytic strip extension or the general
Tomita--Takesaki KMS theorem.
-/
@[book_ref "p6-mq-thm-tomita-takesaki"]
theorem finiteMatrixKMSBoundaryIdentity {n : ℕ} (state : FaithfulDensityMatrix n)
    (A B U UInv : QuantumMatrix n)
    (hUρ : U * finiteDensityMatrix state = finiteDensityMatrix state * U) :
    Matrix.trace (finiteDensityMatrix state * A * U * finiteDensityMatrix state * B * UInv *
      finiteDensityMatrixInv state) =
    Matrix.trace (finiteDensityMatrix state * U * B * UInv * A) := by
  let ρ := finiteDensityMatrix state
  let ρInv := finiteDensityMatrixInv state
  have hρ : ρInv * ρ = 1 := by
    dsimp [ρ, ρInv, finiteDensityMatrix, finiteDensityMatrixInv]
    calc
      (state.rootInv * state.rootInv) * (state.root * state.root) =
          state.rootInv * (state.rootInv * state.root) * state.root := by noncomm_ring
      _ = state.rootInv * 1 * state.root := by rw [state.rootInverseLeft]
      _ = 1 := by simp [state.rootInverseLeft]
  have hUρ' : U * ρ = ρ * U := hUρ
  change Matrix.trace (ρ * A * U * ρ * B * UInv * ρInv) =
    Matrix.trace (ρ * U * B * UInv * A)
  calc
    Matrix.trace (ρ * A * U * ρ * B * UInv * ρInv) =
        Matrix.trace (ρInv * (ρ * A * U * ρ * B * UInv)) := by
      rw [Matrix.trace_mul_comm (ρ * A * U * ρ * B * UInv) ρInv]
    _ = Matrix.trace ((ρInv * ρ) * A * U * ρ * B * UInv) := by
      congr 1
      noncomm_ring
    _ = Matrix.trace (A * U * ρ * B * UInv) := by
      rw [hρ]
      simp
    _ = Matrix.trace (A * (ρ * U * B * UInv)) := by
      congr 1
      calc
        A * U * ρ * B * UInv = A * (U * ρ) * B * UInv := by noncomm_ring
        _ = A * (ρ * U) * B * UInv := by rw [hUρ']
        _ = A * (ρ * U * B * UInv) := by noncomm_ring
    _ = Matrix.trace ((ρ * U * B * UInv) * A) := by
      simpa [Matrix.mul_assoc] using Matrix.trace_mul_comm A (ρ * U * B * UInv)

/--
A finite-dimensional Kraus presentation of a channel. The completeness relation is the
trace-preserving condition; the representation supplies the finite Kraus form. This module does
not prove the general CP/Choi/Kraus/Stinespring equivalence, nor does it encode abstract CP at
every ancilla level as a separate predicate.
-/
@[book_ref "p6-mq-def-cptp"]
structure KrausChannel (d d' r : ℕ) where
  operators : Fin r → Matrix (Fin d') (Fin d) ℂ
  completeness : ∑ a, Matrix.conjTranspose (operators a) * operators a = 1

namespace KrausChannel

/-- The linear action `X ↦ ∑ₐ Kₐ X Kₐ†` associated with a finite Kraus family. -/
@[book_ref "p6-mq-def-cptp"]
def apply {d d' r : ℕ} (Φ : KrausChannel d d' r) (X : QuantumMatrix d) : QuantumMatrix d' :=
  ∑ a, Φ.operators a * X * Matrix.conjTranspose (Φ.operators a)

/-- The finite Kraus formula as a complex-linear map on matrix spaces. -/
@[book_ref "p6-mq-def-cptp"]
def toLinearMap {d d' r : ℕ} (Φ : KrausChannel d d' r) :
    QuantumMatrix d →ₗ[ℂ] QuantumMatrix d' where
  toFun := Φ.apply
  map_add' := by
    intro X Y
    simp [apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, Matrix.mul_assoc]
  map_smul' := by
    intro c X
    simp only [apply, Matrix.mul_smul, Matrix.smul_mul]
    rw [← Finset.smul_sum]
    simp

/-- Kraus conjugation preserves Hermitian matrices. -/
@[book_ref "p6-mq-thm-choi-kraus"]
theorem apply_hermitian {d d' r : ℕ} (Φ : KrausChannel d d' r) (X : QuantumMatrix d)
    (hX : IsHermitianMatrix X) : IsHermitianMatrix (Φ.apply X) := by
  change Matrix.conjTranspose (∑ a, Φ.operators a * X * Matrix.conjTranspose (Φ.operators a)) =
    ∑ a, Φ.operators a * X * Matrix.conjTranspose (Φ.operators a)
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hX' : Matrix.conjTranspose X = X := hX
  simp [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX', Matrix.mul_assoc]

/-- The Kraus completeness relation makes the finite-dimensional map trace-preserving. -/
@[book_ref "p6-mq-thm-choi-kraus"]
theorem apply_trace {d d' r : ℕ} (Φ : KrausChannel d d' r) (X : QuantumMatrix d) :
    (Φ.apply X).trace = X.trace := by
  calc
    (Φ.apply X).trace = ∑ a, (Φ.operators a * X * Matrix.conjTranspose (Φ.operators a)).trace := by
      simp [apply, Matrix.trace_sum]
    _ = ∑ a, (Matrix.conjTranspose (Φ.operators a) * Φ.operators a * X).trace := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Matrix.trace_mul_cycle]
    _ = ((∑ a, Matrix.conjTranspose (Φ.operators a) * Φ.operators a) * X).trace := by
      rw [← Matrix.trace_sum, ← Finset.sum_mul]
    _ = X.trace := by rw [Φ.completeness]; simp

/-- Kraus conjugation preserves the quadratic-form notion of PSD for finite complex matrices. -/
@[book_ref "p6-mq-thm-choi-kraus"]
theorem apply_positiveSemidefinite {d d' r : ℕ} (Φ : KrausChannel d d' r)
    (X : QuantumMatrix d) (hX : IsPositiveSemidefinite X) :
    IsPositiveSemidefinite (Φ.apply X) := by
  refine ⟨Φ.apply_hermitian X hX.1, ?_⟩
  intro x
  let T : Fin r → Matrix (Fin d') (Fin d') ℂ :=
    fun a => Φ.operators a * X * Matrix.conjTranspose (Φ.operators a)
  have hmulVec : Matrix.mulVec (∑ a, T a) x = ∑ a, Matrix.mulVec (T a) x := by
    change (Matrix.mulVec.addMonoidHomLeft x) (∑ a, T a) = _
    exact map_sum (Matrix.mulVec.addMonoidHomLeft x) T Finset.univ
  have hdot : dotProduct (star x) (∑ a, Matrix.mulVec (T a) x) =
      ∑ a, dotProduct (star x) (Matrix.mulVec (T a) x) := by
    simpa using dotProduct_sum (star x) Finset.univ (fun a => Matrix.mulVec (T a) x)
  have hsumRe (s : Finset (Fin r)) (z : Fin r → ℂ) :
      (∑ a ∈ s, z a).re = ∑ a ∈ s, (z a).re := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [ha, ih]
  rw [KrausChannel.apply, hmulVec, hdot, hsumRe Finset.univ]
  apply Finset.sum_nonneg
  intro a ha
  have hterm := hX.2 (Matrix.mulVec (Matrix.conjTranspose (Φ.operators a)) x)
  simpa only [T, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    Matrix.conjTranspose_conjTranspose] using hterm

end KrausChannel

/-- Basis indices for two qubits, used to display the Choi matrix of transpose. -/
@[book_ref "p6-mq-exer-transpose"]
abbrev TwoQubitBasis := Fin 2 × Fin 2

/-- The unnormalized Choi matrix of transpose on `M₂(ℂ)`, which is the swap operator. -/
@[book_ref "p6-mq-exer-transpose"]
def transposeChoiMatrix : Matrix TwoQubitBasis TwoQubitBasis ℂ :=
  fun i j => if i.1 = j.2 ∧ i.2 = j.1 then 1 else 0

/-- The antisymmetric Bell vector `|01⟩ - |10⟩`. -/
@[book_ref "p6-mq-exer-transpose"]
def antisymmetricBellVector : TwoQubitBasis → ℂ :=
  fun i => if i = (0, 1) then 1 else if i = (1, 0) then -1 else 0

/-- The transpose Choi matrix has the negative eigenvalue `-1`. -/
@[book_ref "p6-mq-exer-transpose"]
theorem transposeChoi_has_eigenvalue_neg_one :
    antisymmetricBellVector ≠ 0 ∧
      Matrix.mulVec transposeChoiMatrix antisymmetricBellVector =
        fun i => -antisymmetricBellVector i := by
  constructor
  · intro h
    have h01 := congrFun h (0, 1)
    norm_num [antisymmetricBellVector] at h01
  · funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      norm_num [transposeChoiMatrix, antisymmetricBellVector, Matrix.mulVec, dotProduct,
        Fintype.sum_prod_type, Fin.sum_univ_succ]
/-- One finite-dimensional GKSL dissipator term `L X L† - ½{L†L,X}`. -/
@[book_ref "p6-mq-exer-lindblad"]
def lindbladDissipatorTerm {n : ℕ} (L X : QuantumMatrix n) : QuantumMatrix n :=
  L * X * Matrix.conjTranspose L - (1 / 2 : ℂ) •
    ((Matrix.conjTranspose L * L) * X + X * (Matrix.conjTranspose L * L))

/-- Each finite GKSL dissipator term has zero trace by cyclicity of matrix trace. -/
@[book_ref "p6-mq-exer-lindblad"]
theorem lindbladDissipatorTerm_trace_zero {n : ℕ} (L X : QuantumMatrix n) :
    (lindbladDissipatorTerm L X).trace = 0 := by
  rw [lindbladDissipatorTerm, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_mul_cycle, Matrix.trace_mul_comm X (Matrix.conjTranspose L * L)]
  ring

/-- Each GKSL dissipator term preserves Hermiticity of a Hermitian input. -/
@[book_ref "p6-mq-exer-lindblad"]
theorem lindbladDissipatorTerm_preserves_hermitian {n : ℕ} (L X : QuantumMatrix n)
    (hX : IsHermitianMatrix X) : IsHermitianMatrix (lindbladDissipatorTerm L X) := by
  change Matrix.conjTranspose (lindbladDissipatorTerm L X) = lindbladDissipatorTerm L X
  have hX' : Matrix.conjTranspose X = X := hX
  simp [lindbladDissipatorTerm, hX', Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  abel

/-- The finite-dimensional GKSL generator with Hermitian Hamiltonian term and finitely many jumps. -/
@[book_ref "p6-mq-exer-lindblad"]
def gkslGenerator {n r : ℕ} (H : QuantumMatrix n) (jumps : Fin r → QuantumMatrix n)
    (X : QuantumMatrix n) : QuantumMatrix n :=
  (-Complex.I) • (H * X - X * H) + ∑ a, lindbladDissipatorTerm (jumps a) X

/-- Every finite-dimensional GKSL generator has zero trace on every matrix. -/
@[book_ref "p6-mq-exer-lindblad"]
theorem gkslGenerator_trace_zero {n r : ℕ} (H : QuantumMatrix n)
    (jumps : Fin r → QuantumMatrix n) (X : QuantumMatrix n) :
    (gkslGenerator H jumps X).trace = 0 := by
  have hcomm : (H * X).trace = (X * H).trace := Matrix.trace_mul_comm H X
  have hsum : ∑ a, (lindbladDissipatorTerm (jumps a) X).trace = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    exact lindbladDissipatorTerm_trace_zero (jumps a) X
  simp only [gkslGenerator, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_sum]
  rw [hcomm]
  simp [hsum]

/-- A GKSL generator sends Hermitian inputs to Hermitian outputs when the Hamiltonian is Hermitian. -/
@[book_ref "p6-mq-exer-lindblad"]
theorem gkslGenerator_preserves_hermitian {n r : ℕ} (H : QuantumMatrix n)
    (jumps : Fin r → QuantumMatrix n) (X : QuantumMatrix n)
    (hH : IsHermitianMatrix H) (hX : IsHermitianMatrix X) :
    IsHermitianMatrix (gkslGenerator H jumps X) := by
  have hH' : Matrix.conjTranspose H = H := hH
  have hX' : Matrix.conjTranspose X = X := hX
  have hcomm : Matrix.conjTranspose (H * X - X * H) = -(H * X - X * H) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH', hX']
    noncomm_ring
  have hham : Matrix.conjTranspose ((-Complex.I) • (H * X - X * H)) =
      (-Complex.I) • (H * X - X * H) := by
    rw [Matrix.conjTranspose_smul, hcomm]
    simp [Complex.conj_I]
    module
  let T : Fin r → QuantumMatrix n := fun a => lindbladDissipatorTerm (jumps a) X
  have hterm (a : Fin r) : Matrix.conjTranspose (T a) = T a := by
    change Matrix.conjTranspose (lindbladDissipatorTerm (jumps a) X) = _
    exact lindbladDissipatorTerm_preserves_hermitian (jumps a) X hX
  have hsum (s : Finset (Fin r)) : Matrix.conjTranspose (∑ a ∈ s, T a) = ∑ a ∈ s, T a := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [ha, ih, hterm a]
  change Matrix.conjTranspose ((-Complex.I) • (H * X - X * H) + ∑ a, T a) =
    (-Complex.I) • (H * X - X * H) + ∑ a, T a
  rw [Matrix.conjTranspose_add, hham, hsum Finset.univ]

/-- A strictly positive finite probability vector. -/
@[book_ref "p6-mq-thm-dpi"]
def IsStrictProbabilityVector {n : ℕ} (p : Fin n → ℝ) : Prop :=
  (∀ i, 0 < p i) ∧ ∑ i, p i = 1

/-- A doubly stochastic finite transition matrix with nonnegative entries. -/
@[book_ref "p6-mq-thm-dpi"]
def IsDoublyStochastic {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1)

/--
The finite spectral-pair expression `∑ᵢⱼ Pᵢⱼ pᵢ log(pᵢ/qⱼ)` used in the scalar proof of Klein's
inequality. It is not defined as a general noncommuting matrix relative entropy.
-/
@[book_ref "p6-mq-thm-dpi"]
def doublyWeightedRelativeEntropy {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p q : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, P i j * (p i * Real.log (p i / q j))

/-- The elementary scalar inequality underlying Klein's inequality. -/
@[book_ref "p6-mq-thm-dpi"]
theorem scalarKleinInequality (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p - q ≤ p * Real.log (p / q) := by
  have hlog : Real.log (q / p) ≤ q / p - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hq hp)
  have hlogDiv : Real.log (p / q) = -Real.log (q / p) := by
    rw [Real.log_div (ne_of_gt hp) (ne_of_gt hq), Real.log_div (ne_of_gt hq) (ne_of_gt hp)]
    ring
  have hmul : p * Real.log (q / p) ≤ q - p := by
    calc
      p * Real.log (q / p) ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left hlog hp.le
      _ = q - p := by field_simp [ne_of_gt hp]
  rw [hlogDiv]
  linarith

/--
Klein's inequality for a finite spectral-pair sum against a doubly stochastic transition matrix.
The vectors are strictly positive probability vectors and `P` is doubly stochastic. This proves
only the scalar/doubly-stochastic core; no spectral theorem, general Umegaki matrix inequality,
or data-processing theorem for arbitrary CPTP maps is asserted.
-/
@[book_ref "p6-mq-thm-dpi"]
theorem doublyStochastic_kleinInequality {n : ℕ} (p q : Fin n → ℝ)
    (hp : IsStrictProbabilityVector p) (hq : IsStrictProbabilityVector q)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsDoublyStochastic P) :
    0 ≤ doublyWeightedRelativeEntropy P p q := by
  have hrow (i : Fin n) : ∑ j, P i j = 1 := hP.2.1 i
  have hcol (j : Fin n) : ∑ i, P i j = 1 := hP.2.2 j
  have hpWeighted : ∑ i, ∑ j, P i j * p i = ∑ i, p i := by
    calc
      ∑ i, ∑ j, P i j * p i = ∑ i, (∑ j, P i j) * p i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_mul]
      _ = ∑ i, p i := by simp [hrow]
  have hqWeighted : ∑ i, ∑ j, P i j * q j = ∑ j, q j := by
    rw [Finset.sum_comm]
    calc
      ∑ j, ∑ i, P i j * q j = ∑ j, (∑ i, P i j) * q j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.sum_mul]
      _ = ∑ j, q j := by simp [hcol]
  have hbase : ∑ i, ∑ j, P i j * (p i - q j) = 0 := by
    calc
      ∑ i, ∑ j, P i j * (p i - q j) =
          (∑ i, ∑ j, P i j * p i) - (∑ i, ∑ j, P i j * q j) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
      _ = (∑ i, p i) - (∑ j, q j) := by rw [hpWeighted, hqWeighted]
      _ = 0 := by rw [hp.2, hq.2, sub_self]
  calc
    0 = ∑ i, ∑ j, P i j * (p i - q j) := hbase.symm
    _ ≤ doublyWeightedRelativeEntropy P p q := by
      unfold doublyWeightedRelativeEntropy
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left
      · exact scalarKleinInequality (p i) (q j) (hp.1 i) (hq.1 j)
      · exact hP.1 i j
end

end RealAnalysis.ModularTheoryAndQuantumInformation

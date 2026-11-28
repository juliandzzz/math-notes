module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace NumericalAnalysis.SpectralAndKrylovMethods

noncomputable section

/-- The Euclidean 2-norm of a real coordinate vector. -/
def vectorNorm2 {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (∑ i, x i ^ 2)

/-- The Rayleigh quotient of a vector for a real square matrix. -/
def rayleighQuotient {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (_hx : x ≠ 0) : ℝ :=
  dotProduct x (Matrix.mulVec A x) / dotProduct x x

/-- One power-iteration update together with the current Rayleigh-quotient estimate. -/
@[book_ref "na-def-power-iteration"]
def powerIterationStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (_hUnit : dotProduct x x = 1) (_hNonzero : Matrix.mulVec A x ≠ 0) :
    (Fin n → ℝ) × ℝ :=
  let y := Matrix.mulVec A x
  (fun i => y i / vectorNorm2 y, dotProduct x y)

/-- The exact two-step power-iteration calculation from the symmetric 2-by-2 example. -/
@[book_ref "na-ex-power-hand"]
theorem powerIteration_hand_example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 2]
    let x₀ : Fin 2 → ℝ := ![1, 0]
    let v₁ : Fin 2 → ℝ := ![2, 1]
    let v₂ : Fin 2 → ℝ := ![5, 4]
    Matrix.mulVec A x₀ = v₁ ∧ Matrix.mulVec A v₁ = v₂ ∧
      rayleighQuotient A v₁ (by intro h; have h0 := congrFun h 0; norm_num [v₁] at h0) = 14 / 5 ∧
        rayleighQuotient A v₂ (by intro h; have h0 := congrFun h 0; norm_num [v₂] at h0) = 122 / 41 := by
  constructor
  · ext i
    fin_cases i <;> norm_num [Matrix.mulVec_apply_eq_sum]
  constructor
  · ext i
    fin_cases i <;> norm_num [Matrix.mulVec_apply_eq_sum]
  constructor <;> norm_num [rayleighQuotient, Matrix.mulVec_apply_eq_sum, dotProduct]

/-- A real matrix is upper Hessenberg when entries below the first subdiagonal vanish. -/
@[book_ref "na-def-qr-iteration"]
def IsUpperHessenberg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, j.val + 1 < i.val → A i j = 0

/-- A real matrix is tridiagonal when entries more than one diagonal away vanish. -/
@[book_ref "na-def-qr-iteration"]
def IsTridiagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, i.val + 1 < j.val ∨ j.val + 1 < i.val → A i j = 0

/-- The data in one shifted QR step: an orthogonal QR factorization of `A - μ I`. -/
@[book_ref "na-def-qr-iteration"]
structure ShiftedQRStepData (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) where
  Q : Matrix (Fin n) (Fin n) ℝ
  R : Matrix (Fin n) (Fin n) ℝ
  orthogonal : Matrix.transpose Q * Q = 1
  factorization : A - μ • (1 : Matrix (Fin n) (Fin n) ℝ) = Q * R

/-- The next matrix in a shifted QR iteration. -/
@[book_ref "na-alg-shifted-qr"]
def shiftedQRNext {n : ℕ} (Q R : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  R * Q + μ • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- An exact shifted QR step is the orthogonal similarity stated in the iteration formula. -/
@[book_ref "na-alg-shifted-qr"]
theorem shiftedQR_similarity_identity {n : ℕ} (A Q R : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ)
    (hQ : Matrix.transpose Q * Q = 1)
    (hQR : A - μ • (1 : Matrix (Fin n) (Fin n) ℝ) = Q * R):
    shiftedQRNext Q R μ = Matrix.transpose Q * A * Q := by
  have hA : Q * R + μ • (1 : Matrix (Fin n) (Fin n) ℝ) = A := by
    calc
      Q * R + μ • (1 : Matrix (Fin n) (Fin n) ℝ) =
          (A - μ • (1 : Matrix (Fin n) (Fin n) ℝ)) + μ • 1 := by rw [hQR]
      _ = A := sub_add_cancel _ _
  dsimp [shiftedQRNext]
  calc
    R * Q + μ • (1 : Matrix (Fin n) (Fin n) ℝ) =
        (Matrix.transpose Q * Q) * (R * Q) + μ • (Matrix.transpose Q * Q) := by rw [hQ]; simp
    _ = Matrix.transpose Q * (Q * R + μ • 1) * Q := by noncomm_ring
    _ = Matrix.transpose Q * A * Q := by rw [hA]

noncomputable def invSqrtFive : ℝ := (Real.sqrt 5)⁻¹

theorem invSqrtFive_sq : invSqrtFive ^ 2 = 1 / 5 := by
  rw [invSqrtFive]
  have hroot : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 5 ≠ 0 := by positivity
  field_simp
  nlinarith

def qrExampleQ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![2 * invSqrtFive, -invSqrtFive; invSqrtFive, 2 * invSqrtFive]

def qrExampleR : Matrix (Fin 2) (Fin 2) ℝ :=
  !![5 * invSqrtFive, 2 * invSqrtFive; 0, -invSqrtFive]

/-- The textbook 2-by-2 shifted-QR example, including its factorization and updated matrix. -/
@[book_ref "na-ex-power-qr"]
theorem shiftedQR_hand_example :
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 1, 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := qrExampleQ
    let R : Matrix (Fin 2) (Fin 2) ℝ := qrExampleR
    Matrix.transpose Q * Q = 1 ∧ B - (1 : Matrix (Fin 2) (Fin 2) ℝ) = Q * R ∧
      shiftedQRNext Q R 1 = !![17 / 5, -(1 / 5); -(1 / 5), 3 / 5] := by
  dsimp [qrExampleQ, qrExampleR, shiftedQRNext]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ] <;> nlinarith [invSqrtFive_sq]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ] <;> nlinarith [invSqrtFive_sq]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_succ] <;> nlinarith [invSqrtFive_sq]

/-- The exact `m`-dimensional Krylov subspace generated by the first `m` powers. -/
@[book_ref "na-def-krylov-arnoldi"]
noncomputable def krylovSubspace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r₀ : Fin n → ℝ) (m : ℕ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range fun k : Fin m => Matrix.mulVec (A ^ k.val) r₀)

/-- The first `m` columns of an `(m+1)`-column Arnoldi basis. -/
def firstColumns {n m : ℕ} (V : Matrix (Fin n) (Fin (m + 1)) ℝ) :
    Matrix (Fin n) (Fin m) ℝ :=
  fun i j => V i (Fin.castSucc j)

/-- Arnoldi data with an orthonormal basis, normalized first vector, and upper-Hessenberg relation.
This structure records the stated relation but does not assert that Gram--Schmidt constructs it. -/
@[book_ref "na-def-krylov-arnoldi"]
structure ArnoldiData (n m : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (r₀ : Fin n → ℝ) where
  residual_nonzero : r₀ ≠ 0
  basis : Matrix (Fin n) (Fin (m + 1)) ℝ
  hessenberg : Matrix (Fin (m + 1)) (Fin m) ℝ
  first_vector : ∀ i, basis i 0 = r₀ i / vectorNorm2 r₀
  orthonormal : Matrix.transpose basis * basis = 1
  hessenberg_entries : ∀ i j, j.val + 1 < i.val → hessenberg i j = 0
  arnoldi_relation : A * firstColumns basis = basis * hessenberg

/-- The affine space `x₀ + K` searched by a Krylov method. -/
def affineSubspace {n : ℕ} (x₀ : Fin n → ℝ) (K : Submodule ℝ (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {x | ∃ q ∈ K, x = x₀ + q}

/-- GMRES minimizes the Euclidean residual over the prescribed Krylov affine space. -/
@[book_ref "na-def-gmres-cg"]
def IsGMRESIterate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ xₘ : Fin n → ℝ)
    (m : ℕ) : Prop :=
  IsUnit A ∧ xₘ ∈ affineSubspace x₀ (krylovSubspace A (b - Matrix.mulVec A x₀) m) ∧
    ∀ y ∈ affineSubspace x₀ (krylovSubspace A (b - Matrix.mulVec A x₀) m),
      vectorNorm2 (b - Matrix.mulVec A xₘ) ≤ vectorNorm2 (b - Matrix.mulVec A y)

/-- Positive definiteness for a real matrix, stated by symmetry and a positive quadratic form. -/
def IsRealSPD {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Matrix.transpose A = A ∧ ∀ x, x ≠ 0 → 0 < dotProduct x (Matrix.mulVec A x)


/-- The custom real SPD predicate is equivalent to Mathlib's Hermitian-matrix predicate. -/
theorem realSPD_toIsHermitian {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRealSPD A) : A.IsHermitian := by
  apply Matrix.isHermitian_iff_isSymm.mpr
  change A.transpose = A
  exact hA.1

/-- Every eigenvalue of a real SPD matrix is positive. -/
theorem realSPD_eigenvalue_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRealSPD A) (i : Fin n) :
    0 < (realSPD_toIsHermitian hA).eigenvalues i := by
  let hH := realSPD_toIsHermitian hA
  let b := hH.eigenvectorBasis
  let v : Fin n → ℝ := (b i).ofLp
  have hv : v ≠ 0 := by
    intro hv0
    have hzero : b i = 0 := by
      ext j
      have hj := congrFun hv0 j
      simpa [v] using hj
    have hnorm := b.norm_eq_one i
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  have hstar : v ⬝ᵥ star v = 1 := by
    calc
      v ⬝ᵥ star v = inner ℝ (b i) (b i) := by
        symm
        rw [EuclideanSpace.inner_eq_star_dotProduct]
      _ = 1 := by
        rw [inner_self_eq_norm_sq_to_K, b.norm_eq_one i]
        norm_num
  have hdot : dotProduct v v = 1 := by simpa [v] using hstar
  have hquad := hA.2 v hv
  rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul, hdot, smul_eq_mul, mul_one] at hquad
  exact hquad

/-- Positive finite spectral endpoints for a real SPD matrix of positive size. -/
theorem realSPD_spectral_extrema {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRealSPD A) (hn : 0 < n) :
    ∃ lamMin lamMax : ℝ, 0 < lamMin ∧ 1 ≤ lamMax / lamMin ∧
      (∀ i : Fin n, lamMin ≤ (realSPD_toIsHermitian hA).eigenvalues i ∧
        (realSPD_toIsHermitian hA).eigenvalues i ≤ lamMax) := by
  let hH := realSPD_toIsHermitian hA
  let S : Finset ℝ := Finset.univ.image hH.eigenvalues
  have hS : S.Nonempty := by
    refine ⟨hH.eigenvalues ⟨0, by omega⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  let lamMin : ℝ := S.min' hS
  let lamMax : ℝ := S.max' hS
  have hmin_mem : lamMin ∈ S := Finset.min'_mem S hS
  have hmax_mem : lamMax ∈ S := Finset.max'_mem S hS
  have hmin_pos : 0 < lamMin := by
    rcases Finset.mem_image.mp hmin_mem with ⟨i, -, hi⟩
    rw [← hi]
    simpa [hH] using realSPD_eigenvalue_pos hA i
  have hmin_le_max : lamMin ≤ lamMax := Finset.min'_le S lamMax hmax_mem
  have hκ : 1 ≤ lamMax / lamMin := (le_div_iff₀ hmin_pos).2 (by simpa using hmin_le_max)
  refine ⟨lamMin, lamMax, hmin_pos, hκ, ?_⟩
  intro i
  constructor
  · exact Finset.min'_le S _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  · exact Finset.le_max' S _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- The energy norm associated with a real symmetric positive-definite matrix. -/
noncomputable def energyNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (dotProduct x (Matrix.mulVec A x))

/-- CG minimizes the `A`-energy error over the prescribed Krylov affine space. -/
@[book_ref "na-def-gmres-cg"]
def IsCGIterate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b xStar x₀ xₘ : Fin n → ℝ)
    (m : ℕ) : Prop :=
  IsRealSPD A ∧ Matrix.mulVec A xStar = b ∧
    xₘ ∈ affineSubspace x₀ (krylovSubspace A (b - Matrix.mulVec A x₀) m) ∧
    ∀ y ∈ affineSubspace x₀ (krylovSubspace A (b - Matrix.mulVec A x₀) m),
      energyNorm A (xStar - xₘ) ≤ energyNorm A (xStar - y)

open scoped Matrix.Norms.L2Operator

/-- The Euclidean 2-operator norm controls the action of a complex matrix on Euclidean space. -/
theorem complexMatrix_l2_opNorm_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) x‖ ≤ ‖A‖ * ‖x‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM A]
  exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A).le_opNorm x

/-- The Euclidean 2-operator norm of a diagonal resolvent is bounded by the reciprocal
of a uniform lower bound on the distances to its diagonal entries. -/
theorem complexDiagonalResolvent_l2_opNorm_le {n : ℕ} (d : Fin n → ℂ) (z : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hsep : ∀ i, δ ≤ ‖z - d i‖) :
    ‖(Matrix.diagonal (fun i : Fin n => (z - d i)⁻¹) : Matrix (Fin n) (Fin n) ℂ)‖ ≤ δ⁻¹ := by
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hδ.le)).mpr
  intro i
  rw [norm_inv]
  simpa [one_div] using one_div_le_one_div_of_le hδ (hsep i)

open scoped Matrix

/-- A nonzero fixed vector of a composed resolvent and perturbation forces the product of their operator norms to be at least one. -/
private lemma eigenvector_resolvent_norm_bound {n : ℕ}
    (R E : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (x : EuclideanSpace ℂ (Fin n)) (hx : x ≠ 0) (hfix : x = R (E x)) :
    1 ≤ ‖R‖ * ‖E‖ := by
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hle : ‖x‖ ≤ (‖R‖ * ‖E‖) * ‖x‖ := by
    calc
      ‖x‖ = ‖R (E x)‖ := congrArg norm hfix
      _ ≤ ‖R‖ * ‖E x‖ := R.le_opNorm _
      _ ≤ ‖R‖ * (‖E‖ * ‖x‖) := by gcongr; exact E.le_opNorm x
      _ = (‖R‖ * ‖E‖) * ‖x‖ := by ring
  nlinarith

/-- Multiplying a diagonal resolvent by its diagonal denominator gives the identity. -/
private lemma diagonal_resolvent_left_inverse {n : ℕ} (d : Fin n → ℂ) (μ : ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hsep : ∀ i, δ ≤ ‖μ - d i‖) :
    Matrix.diagonal (fun i => (μ - d i)⁻¹) * Matrix.diagonal (fun i => μ - d i) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    have hne : μ - d i ≠ 0 := by
      intro hz
      have hzero : δ ≤ 0 := by simpa [hz] using hsep i
      exact (not_le_of_gt hδ) hzero
    simp [hne]
  · simp [hij]

/-- In diagonal coordinates, the perturbed eigenvector equation has the resolvent form. -/
private lemma transformed_eigenvector_relation {n : ℕ}
    (A E V W : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ) (μ : ℂ)
    (x : EuclideanSpace ℂ (Fin n))
    (hVW : V * W = 1) (hWV : W * V = 1)
    (hA : A = V * Matrix.diagonal d * W)
    (hEig : Module.End.HasEigenvector (((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (A + E)).toLinearMap) μ x) :
    (Matrix.diagonal (fun i => μ - d i)).mulVec (W.mulVec x.ofLp) =
      (W * E * V).mulVec (W.mulVec x.ofLp) := by
  have hcoord : A.mulVec x.ofLp + E.mulVec x.ofLp = μ • x.ofLp := by
    simpa [Matrix.ofLp_toEuclideanCLM] using congrArg (fun y : EuclideanSpace ℂ (Fin n) => y.ofLp) hEig.apply_eq_smul
  have hWA : W * A = Matrix.diagonal d * W := by
    calc
      W * A = W * (V * Matrix.diagonal d * W) := by rw [hA]
      _ = (W * V) * Matrix.diagonal d * W := by rw [← mul_assoc, ← mul_assoc]
      _ = Matrix.diagonal d * W := by rw [hWV, one_mul]
  have hVx : V.mulVec (W.mulVec x.ofLp) = x.ofLp := by
    rw [Matrix.mulVec_mulVec, hVW, Matrix.one_mulVec]
  have hWE : (W * E).mulVec x.ofLp = (W * E * V).mulVec (W.mulVec x.ofLp) := by
    calc
      (W * E).mulVec x.ofLp = (W * E).mulVec (V.mulVec (W.mulVec x.ofLp)) := by rw [hVx]
      _ = (W * E * V).mulVec (W.mulVec x.ofLp) := by rw [Matrix.mulVec_mulVec]
  have hW : (Matrix.diagonal d).mulVec (W.mulVec x.ofLp) +
      (W * E * V).mulVec (W.mulVec x.ofLp) = μ • W.mulVec x.ofLp := by
    have h := congrArg (W.mulVec) hcoord
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hWA, ← Matrix.mulVec_mulVec] at h
    rw [hWE] at h
    exact h
  funext i
  have hi := congrFun hW i
  simp only [Matrix.mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  linear_combination -hi

/-- Bauer--Fike's separated-distance estimate for a diagonalizable complex matrix. -/
private lemma bauer_fike_separated_bound {n : ℕ}
    (A E V W : Matrix (Fin n) (Fin n) ℂ) (d : Fin n → ℂ)
    (hVW : V * W = 1) (hWV : W * V = 1)
    (hA : A = V * Matrix.diagonal d * W) {μ : ℂ} (δ : ℝ)
    (hδ : 0 < δ) (hsep : ∀ i, δ ≤ ‖μ - d i‖)
    (hμ : Module.End.HasEigenvalue (((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (A + E)).toLinearMap) μ) :
    δ ≤ ‖V‖ * ‖W‖ * ‖E‖ := by
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  let y : Fin n → ℂ := W.mulVec x.ofLp
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => μ - d i)
  let R : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (μ - d i)⁻¹)
  let G : Matrix (Fin n) (Fin n) ℂ := W * E * V
  have hVx : V.mulVec y = x.ofLp := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, hVW, Matrix.one_mulVec]
  have hEq : D.mulVec y = G.mulVec y := by
    simpa [D, G, y] using transformed_eigenvector_relation A E V W d μ x hVW hWV hA hx
  have hInv : R * D = 1 := by
    simpa [R, D] using diagonal_resolvent_left_inverse d μ δ hδ hsep
  have hy : y = R.mulVec (G.mulVec y) := by
    calc
      y = (1 : Matrix (Fin n) (Fin n) ℂ).mulVec y := (Matrix.one_mulVec y).symm
      _ = (R * D).mulVec y := by rw [hInv]
      _ = R.mulVec (D.mulVec y) := by rw [← Matrix.mulVec_mulVec]
      _ = R.mulVec (G.mulVec y) := by rw [hEq]
  let yE : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 y
  have hyEfix : yE = (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) R) ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) G) yE) := by
    dsimp [yE]
    exact congrArg (WithLp.toLp 2) hy
  have hxne : x ≠ 0 := (Module.End.hasEigenvector_iff.mp hx).2
  have hx0ne : x.ofLp ≠ 0 := by
    intro hx0
    apply hxne
    have h := congrArg (WithLp.toLp 2) hx0
    simpa using h
  have hyne : y ≠ 0 := by
    intro hy0
    apply hx0ne
    calc
      x.ofLp = V.mulVec y := hVx.symm
      _ = 0 := by simp [hy0]
  have hyEne : yE ≠ 0 := by
    intro hy0
    apply hyne
    have h := congrArg (fun z : EuclideanSpace ℂ (Fin n) => z.ofLp) hy0
    simpa [yE] using h
  have hnorm : δ ≤ ‖V‖ * ‖W‖ * ‖E‖ := by
    have h0 := eigenvector_resolvent_norm_bound
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) R)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) G) yE hyEne hyEfix
    have h1 : 1 ≤ ‖R‖ * ‖G‖ := by simpa [Matrix.l2_opNorm_toEuclideanCLM] using h0
    have hR : ‖R‖ ≤ δ⁻¹ := by
      simpa [R] using complexDiagonalResolvent_l2_opNorm_le d μ δ hδ hsep
    have hG : ‖G‖ ≤ ‖V‖ * ‖W‖ * ‖E‖ := by
      dsimp [G]
      calc
        ‖W * E * V‖ ≤ ‖W * E‖ * ‖V‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖W‖ * ‖E‖) * ‖V‖ := by gcongr; exact Matrix.l2_opNorm_mul W E
        _ = ‖V‖ * ‖W‖ * ‖E‖ := by ring
    have hprod : 1 ≤ δ⁻¹ * (‖V‖ * ‖W‖ * ‖E‖) := by
      calc
        1 ≤ ‖R‖ * ‖G‖ := h1
        _ ≤ δ⁻¹ * (‖V‖ * ‖W‖ * ‖E‖) := by gcongr
    have hδ0 : δ ≠ 0 := ne_of_gt hδ
    calc
      δ = δ * 1 := by simp
      _ ≤ δ * (δ⁻¹ * (‖V‖ * ‖W‖ * ‖E‖)) := mul_le_mul_of_nonneg_left hprod hδ.le
      _ = ‖V‖ * ‖W‖ * ‖E‖ := by rw [← mul_assoc, mul_inv_cancel₀ hδ0, one_mul]
  exact hnorm

/-- Bauer--Fike: every eigenvalue of a diagonalizable complex matrix plus a perturbation lies
within its Euclidean 2-condition-number bound of some eigenvalue of the original matrix. -/
private theorem bauer_fike_diagonalized_exists_near {N : ℕ}
    (A E V W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (d : Fin (N + 1) → ℂ)
    (hVW : V * W = 1) (hWV : W * V = 1)
    (hA : A = V * Matrix.diagonal d * W) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (N + 1))) (A + E)).toLinearMap) μ) :
    ∃ i, ‖μ - d i‖ ≤ ‖V‖ * ‖W‖ * ‖E‖ := by
  obtain ⟨i₀, hi₀, hmin⟩ : ∃ i₀ ∈ (Finset.univ : Finset (Fin (N + 1))),
      ∀ i ∈ Finset.univ, ‖μ - d i₀‖ ≤ ‖μ - d i‖ :=
    Finset.exists_min_image _ _ Finset.univ_nonempty
  let δ : ℝ := ‖μ - d i₀‖
  have hsep : ∀ i, δ ≤ ‖μ - d i‖ := by
    intro i
    dsimp [δ]
    exact hmin i (Finset.mem_univ i)
  by_cases hδ0 : δ = 0
  · have hdist : ‖μ - d i₀‖ = 0 := by simpa [δ] using hδ0
    have hz : μ - d i₀ = 0 := norm_eq_zero.mp hdist
    have heq : μ = d i₀ := sub_eq_zero.mp hz
    refine ⟨i₀, ?_⟩
    have hnonneg : 0 ≤ ‖V‖ * ‖W‖ * ‖E‖ := mul_nonneg (mul_nonneg (norm_nonneg V) (norm_nonneg W)) (norm_nonneg E)
    simpa [heq] using hnonneg
  · have hδpos : 0 < δ := by
      have hne : μ - d i₀ ≠ 0 := by
        intro hz
        apply hδ0
        simp [δ, hz]
      simpa [δ] using (norm_pos_iff.mpr hne)
    have hbound := bauer_fike_separated_bound A E V W d hVW hWV hA δ hδpos hsep hμ
    exact ⟨i₀, by simpa [δ] using hbound⟩

/-- Each diagonal value in a similarity diagonalization is an eigenvalue of the original matrix. -/
private theorem diagonalized_eigenvalue_mem_spectrum {N : ℕ}
    (A V W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (d : Fin (N + 1) → ℂ)
    (hVW : V * W = 1) (hWV : W * V = 1)
    (hA : A = V * Matrix.diagonal d * W) (i : Fin (N + 1)) : d i ∈ spectrum ℂ A := by
  classical
  let e : Fin (N + 1) → ℂ := Pi.single i 1
  have he : e ≠ 0 := by
    intro hz
    have hz' := congrFun hz i
    simpa [e] using hz'
  let v : Fin (N + 1) → ℂ := V.mulVec e
  have hv : v ≠ 0 := by
    intro hv0
    apply he
    calc
      e = (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ).mulVec e := (Matrix.one_mulVec e).symm
      _ = (W * V).mulVec e := by rw [hWV]
      _ = W.mulVec (V.mulVec e) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by simpa [v, hv0]
  have hDe : (Matrix.diagonal d).mulVec e = d i • e := by
    ext j
    by_cases hji : j = i
    · subst j; simp [e, Matrix.mulVec_diagonal]
    · simp [e, hji, Matrix.mulVec_diagonal]
  have hAV : A * V = V * Matrix.diagonal d := by
    calc
      A * V = (V * Matrix.diagonal d * W) * V := by rw [hA]
      _ = (V * Matrix.diagonal d) * (W * V) := by rw [mul_assoc]
      _ = V * Matrix.diagonal d := by rw [hWV, mul_one]
  have hvEig : A.mulVec v = d i • v := by
    dsimp [v]
    calc
      A.mulVec (V.mulVec e) = (A * V).mulVec e := by rw [Matrix.mulVec_mulVec]
      _ = (V * Matrix.diagonal d).mulVec e := by rw [hAV]
      _ = V.mulVec ((Matrix.diagonal d).mulVec e) := by rw [← Matrix.mulVec_mulVec]
      _ = V.mulVec (d i • e) := by rw [hDe]
      _ = d i • V.mulVec e := by rw [Matrix.mulVec_smul]
  have hEig : Module.End.HasEigenvector (Matrix.toLin' A) (d i) v := by
    apply Module.End.hasEigenvector_iff.mpr
    constructor
    · rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      simpa [v] using hvEig
    · exact hv
  have hval : Module.End.HasEigenvalue (Matrix.toLin' A) (d i) :=
    Module.End.hasEigenvalue_of_hasEigenvector hEig
  have hmem : d i ∈ spectrum ℂ (Matrix.toLin' A) :=
    Module.End.hasEigenvalue_iff_mem_spectrum.mp hval
  simpa using hmem

/-- For every eigenvalue of `A + E`, a diagonalizable `A` has a spectral point within
`κ₂(V) * ‖E‖₂`, where `A = V * diagonal d * V⁻¹`. This is the Bauer--Fike theorem. -/
@[book_ref "na-thm-bauer-fike"]
theorem bauerFike_diagonalized_spectrum_near {N : ℕ}
    (A E V W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (d : Fin (N + 1) → ℂ)
    (hVW : V * W = 1) (hWV : W * V = 1)
    (hA : A = V * Matrix.diagonal d * W) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin (N + 1))) (A + E)).toLinearMap) μ) :
    ∃ z ∈ spectrum ℂ A, ‖μ - z‖ ≤ ‖V‖ * ‖W‖ * ‖E‖ := by
  obtain ⟨i, hi⟩ := bauer_fike_diagonalized_exists_near A E V W d hVW hWV hA hμ
  exact ⟨d i, diagonalized_eigenvalue_mem_spectrum A V W d hVW hWV hA i, hi⟩

open scoped ComplexConjugate

/-- A normal operator sends an eigenvector to its adjoint eigenvector with conjugate eigenvalue. -/
private lemma adjoint_eigen_of_normal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →L[ℂ] E) (hT : IsStarNormal T)
    {μ : ℂ} {v : E} (hv : T v = μ • v) : T.adjoint v = star μ • v := by
  let S : E →L[ℂ] E := T - μ • (1 : E →L[ℂ] E)
  have hcomm : Commute T (star (μ • (1 : E →L[ℂ] E))) := by
    rw [star_smul, star_one]
    exact (Commute.one_right T).smul_right (star μ)
  have hS : IsStarNormal S := by
    dsimp [S]
    letI : IsStarNormal T := hT
    exact hcomm.isStarNormal_sub
  have hvzero : S v = 0 := by
    dsimp [S]
    simp [hv]
  have hz := ContinuousLinearMap.IsStarNormal.adjoint_apply_eq_zero_iff hS v |>.mpr hvzero
  have hform : (ContinuousLinearMap.adjoint S) v = (T.adjoint - star μ • (1 : E →L[ℂ] E)) v := by
    have hstar : ContinuousLinearMap.adjoint S = T.adjoint - star μ • (1 : E →L[ℂ] E) := by
      ext x
      rw [← ContinuousLinearMap.star_eq_adjoint S]
      simp [S, ContinuousLinearMap.star_eq_adjoint]
    rw [hstar]
  rw [hform] at hz
  exact sub_eq_zero.mp (by simpa using hz)

/-- The orthogonal complement of a normal eigenline is invariant under the operator and its adjoint. -/
private lemma normal_restriction_of_eigenline {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (T : E →ₗ[ℂ] E)
    (hT : IsStarNormal T.toContinuousLinearMap) {μ : ℂ} {v : E}
    (hvT : T v = μ • v) (hvAdj : T.adjoint v = star μ • v) :
    let W : Submodule ℂ E := (ℂ ∙ v)ᗮ
    ∃ (hW : ∀ x ∈ W, T x ∈ W) (hWadj : ∀ x ∈ W, T.adjoint x ∈ W),
      let R := T.restrict hW
      let Rstar := T.adjoint.restrict hWadj
      R.adjoint = Rstar ∧ IsStarNormal R.toContinuousLinearMap := by
  let W : Submodule ℂ E := (ℂ ∙ v)ᗮ
  have hW : ∀ x ∈ W, T x ∈ W := by
    intro x hx
    change ∀ y ∈ ℂ ∙ v, inner ℂ y (T x) = 0
    change ∀ y ∈ ℂ ∙ v, inner ℂ y x = 0 at hx
    intro y hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_singleton.mp hy)
    rw [← T.adjoint_inner_left x (c • v)]
    have hxv := hx v (Submodule.mem_span_singleton_self v)
    simp [hvAdj, inner_smul_left, hxv]
  have hWadj : ∀ x ∈ W, T.adjoint x ∈ W := by
    intro x hx
    change ∀ y ∈ ℂ ∙ v, inner ℂ y (T.adjoint x) = 0
    change ∀ y ∈ ℂ ∙ v, inner ℂ y x = 0 at hx
    intro y hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_singleton.mp hy)
    rw [T.adjoint_inner_right (c • v) x]
    have hxv := hx v (Submodule.mem_span_singleton_self v)
    simp [hvT, inner_smul_left, hxv]
  let R := T.restrict hW
  let Rstar := T.adjoint.restrict hWadj
  have hRadj : R.adjoint = Rstar := by
    apply Eq.symm
    apply (LinearMap.eq_adjoint_iff Rstar R).2
    intro x y
    change inner ℂ (T.adjoint (x : E)) (y : E) = inner ℂ (x : E) (T (y : E))
    exact T.adjoint_inner_left (y : E) (x : E)
  have hRnormal : IsStarNormal R.toContinuousLinearMap := by
    rw [ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint]
    intro x
    rw [← LinearMap.adjoint_toContinuousLinearMap R, hRadj]
    have hn := ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint.mp hT (x : E)
    rw [← LinearMap.adjoint_toContinuousLinearMap T] at hn
    simpa [R, Rstar, LinearMap.restrict_apply] using hn
  exact ⟨hW, hWadj, hRadj, hRnormal⟩


/-- Extend the first eigenvector by an orthonormal basis of its orthogonal complement. -/
private lemma basis_append_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {n : ℕ} (W : Submodule ℂ E) (u : E) (hu : ‖u‖ = 1)
    (b : OrthonormalBasis (Fin n) ℂ W) (horth : ∀ j, inner ℂ u (b j : E) = 0)
    (hdim : Module.finrank ℂ E = n + 1) :
    ∃ b' : OrthonormalBasis (Fin (n + 1)) ℂ E,
      b' 0 = u ∧ ∀ j, b' (Fin.succ j) = (b j : E) := by
  let family : Fin (n + 1) → E := Fin.cases u fun j => (b j : E)
  have hfamily : Orthonormal ℂ family := by
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [family] using hu
      · exact b.orthonormal.norm_eq_one j
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j => simpa [family] using horth j
      | succ i =>
        cases j using Fin.cases with
        | zero =>
          change inner ℂ (b i : E) u = 0
          rw [← inner_conj_symm (b i : E) u]
          simpa using congrArg star (horth i)
        | succ j =>
          have hij' : i ≠ j := fun he => hij (congrArg Fin.succ he)
          simpa [family] using b.orthonormal.inner_eq_zero hij'
  have hcard : Module.finrank ℂ E = Fintype.card (Fin (n + 1)) := by simp [hdim]
  have hdom : Orthonormal ℂ (Set.univ.domRestrict family) :=
    hfamily.comp Subtype.val Subtype.val_injective
  obtain ⟨b', hb'⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard
    (v := family) (s := Set.univ) hdom
  refine ⟨b', ?_, ?_⟩
  · simpa [family] using hb' 0 (Set.mem_univ 0)
  · intro j
    simpa [family] using hb' (Fin.succ j) (Set.mem_univ _)

/-- A normal operator on a finite-dimensional complex inner-product space has an orthonormal eigenbasis. -/
private lemma normal_basis_aux :
    ∀ (n : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
      (T : E →ₗ[ℂ] E) (hT : IsStarNormal T.toContinuousLinearMap),
      Module.finrank ℂ E = n → ∃ (b : OrthonormalBasis (Fin n) ℂ E) (d : Fin n → ℂ),
        ∀ i, T (b i) = d i • b i := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro E instNorm instInner instFin T hT hdim
      cases n with
      | zero =>
          let b := (stdOrthonormalBasis ℂ E).reindex (finCongr hdim)
          refine ⟨b, Fin.elim0, ?_⟩
          intro i
          exact Fin.elim0 i
      | succ n =>
          have hpos : 0 < Module.finrank ℂ E := by rw [hdim]; omega
          letI : Nontrivial E := Module.nontrivial_of_finrank_pos hpos
          obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
          obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
          have hv0 : v ≠ 0 := hv.2
          have hvT : T v = μ • v := hv.apply_eq_smul
          have hvAdjCLM : (T.toContinuousLinearMap).adjoint v = star μ • v :=
            adjoint_eigen_of_normal T.toContinuousLinearMap hT hvT
          have hvAdj : T.adjoint v = star μ • v := by
            calc
              T.adjoint v = T.adjoint.toContinuousLinearMap v := rfl
              _ = (T.toContinuousLinearMap).adjoint v := by
                exact congrArg (fun A : E →L[ℂ] E => A v) (LinearMap.adjoint_toContinuousLinearMap T)
              _ = star μ • v := hvAdjCLM
          let c : ℂ := (‖v‖ : ℂ)⁻¹
          let u : E := c • v
          have hcnorm : ‖c‖ = ‖v‖⁻¹ := by
            simp [c]
          have hu : ‖u‖ = 1 := by
            dsimp [u]
            rw [norm_smul, hcnorm]
            exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)
          have huT : T u = μ • u := by
            dsimp [u]
            rw [LinearMap.map_smul, hvT, smul_smul, smul_smul]
            congr 1
            ring
          have huAdj : T.adjoint u = star μ • u := by
            dsimp [u]
            rw [LinearMap.map_smul, hvAdj, smul_smul, smul_smul]
            congr 1
            change c * (starRingEnd ℂ) μ = (starRingEnd ℂ) μ * c
            ring
          let W : Submodule ℂ E := (ℂ ∙ u)ᗮ
          obtain ⟨hW, hWadj, hRadj, hRnormal⟩ := normal_restriction_of_eigenline T hT huT huAdj
          let R : W →ₗ[ℂ] W := T.restrict hW
          have hKdim : Module.finrank ℂ (ℂ ∙ u) = 1 := finrank_span_singleton (by
            intro h
            have : ‖u‖ = 0 := by simpa [h] using norm_zero
            rw [hu] at this
            norm_num at this)
          have hWdim : Module.finrank ℂ W = n := by
            have hsum := Submodule.finrank_add_finrank_orthogonal (ℂ ∙ u)
            rw [hKdim, hdim] at hsum
            have hsumW : 1 + Module.finrank ℂ W = n + 1 := by simpa [W] using hsum
            omega
          obtain ⟨bW, dW, hEigW⟩ := ih n (Nat.lt_succ_self n) W R hRnormal hWdim
          have horth : ∀ j, inner ℂ u (bW j : E) = 0 := by
            intro j
            have hj : (bW j : E) ∈ (ℂ ∙ u)ᗮ := (bW j).property
            exact (Submodule.mem_orthogonal (ℂ ∙ u) (bW j : E)).mp hj u
              (Submodule.mem_span_singleton_self u)
          obtain ⟨b, hb0, hbsucc⟩ := basis_append_orthogonal W u hu bW horth hdim
          let d : Fin (n + 1) → ℂ := Fin.cases μ dW
          refine ⟨b, d, ?_⟩
          intro i
          cases i using Fin.cases with
          | zero =>
              rw [hb0]
              simpa [d] using huT
          | succ j =>
              rw [hbsucc j]
              have hrec := hEigW j
              change R (bW j) = dW j • bW j at hrec
              have hco := congrArg (fun x : W => (x : E)) hrec
              simpa [R, LinearMap.restrict_apply, d] using hco
private theorem normal_matrix_bauer_fike_pos {N : ℕ}
    (A F : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (hA : IsStarNormal A) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      ((Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℂ) (A + F)).toLinearMap) μ) :
    ∃ z ∈ spectrum ℂ A, ‖μ - z‖ ≤ ‖F‖ := by
  let X := EuclideanSpace ℂ (Fin (N + 1))
  let T : X →ₗ[ℂ] X := (Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℂ) A).toLinearMap
  have hT : IsStarNormal T.toContinuousLinearMap := by
    change IsStarNormal (Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℂ) A)
    letI : IsStarNormal A := hA
    exact IsStarNormal.map (Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℂ)) A
  have hdim : Module.finrank ℂ X = N + 1 := by simp [X]
  obtain ⟨b, d, heig⟩ := normal_basis_aux (N + 1) X T hT hdim
  let e := EuclideanSpace.basisFun (Fin (N + 1)) ℂ
  let V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := e.toBasis.toMatrix b.toBasis
  let W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Matrix.conjTranspose V
  have hVW : V * W = 1 := by
    simpa [V, W] using e.toMatrix_orthonormalBasis_self_mul_conjTranspose b
  have hWV : W * V = 1 := by
    simpa [V, W] using e.toMatrix_orthonormalBasis_conjTranspose_mul_self b
  have hVunit : V ∈ Matrix.unitaryGroup (Fin (N + 1)) ℂ := by
    simpa [V, e] using e.toMatrix_orthonormalBasis_mem_unitary b
  have hVnorm : ‖V‖ = 1 := CStarRing.norm_of_mem_unitary hVunit
  have hWnorm : ‖W‖ = 1 := by
    calc
      ‖W‖ = ‖star V‖ := by simp [W, Matrix.star_eq_conjTranspose]
      _ = ‖V‖ := norm_star V
      _ = 1 := hVnorm
  have hVcol (j : Fin (N + 1)) : V.mulVec (Pi.single j (1 : ℂ)) = (b j).ofLp := by
    rw [Matrix.mulVec_single_one]
    rfl
  have hraw (j : Fin (N + 1)) : A.mulVec (b j).ofLp = d j • (b j).ofLp := by
    have hj := congrArg (fun x : X => x.ofLp) (heig j)
    change (Matrix.toEuclideanCLM (n := Fin (N + 1)) (𝕜 := ℂ) A (b j)).ofLp =
      (d j • b j).ofLp at hj
    rw [Matrix.ofLp_toEuclideanCLM] at hj
    rw [WithLp.ofLp_smul] at hj
    exact hj
  let D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Matrix.diagonal d
  have hDcol (j : Fin (N + 1)) : D.mulVec (Pi.single j (1 : ℂ)) = d j • Pi.single j 1 := by
    ext k
    by_cases hkj : k = j
    · subst k
      simp [D, Matrix.mulVec_diagonal, Pi.single_apply, smul_eq_mul]
    · simp [D, Matrix.mulVec_diagonal, Pi.single_apply, smul_eq_mul, hkj]
  have hcols (j : Fin (N + 1)) :
      (A * V).mulVec (Pi.single j (1 : ℂ)) = (V * D).mulVec (Pi.single j 1) := by
    calc
      (A * V).mulVec (Pi.single j 1) = A.mulVec (V.mulVec (Pi.single j 1)) := by rw [← Matrix.mulVec_mulVec]
      _ = A.mulVec (b j).ofLp := by rw [hVcol j]
      _ = d j • (b j).ofLp := hraw j
      _ = V.mulVec (D.mulVec (Pi.single j 1)) := by
        rw [hDcol j, Matrix.mulVec_smul, hVcol j]
      _ = (V * D).mulVec (Pi.single j 1) := by rw [← Matrix.mulVec_mulVec]
  have hAV : A * V = V * D := by
    ext i j
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun (hcols j) i
  have hA_diag : A = V * Matrix.diagonal d * W := by
    calc
      A = A * (V * W) := by rw [hVW]; simp
      _ = (A * V) * W := by rw [mul_assoc]
      _ = (V * D) * W := by rw [hAV]
      _ = V * Matrix.diagonal d * W := rfl
  obtain ⟨z, hz, hbound⟩ :=
    bauerFike_diagonalized_spectrum_near A F V W d hVW hWV hA_diag hμ
  exact ⟨z, hz, by simpa [hVnorm, hWnorm] using hbound⟩
/-- Every eigenvalue of a perturbation of a normal matrix is within its perturbation norm of the spectrum. -/
@[book_ref "na-thm-normal-spectrum"]
theorem normal_matrix_bauer_fike {n : ℕ}
    (A F : Matrix (Fin n) (Fin n) ℂ) (hA : IsStarNormal A) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (A + F)).toLinearMap) μ) :
    ∃ z ∈ spectrum ℂ A, ‖μ - z‖ ≤ ‖F‖ := by
  cases n with
  | zero =>
      obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
      have hv0 : v = 0 := by
        ext i
        exact Fin.elim0 i
      exact (hv.2 hv0).elim
  | succ N =>
      exact normal_matrix_bauer_fike_pos A F hA hμ
/-- One exact CG recurrence update, given the current residual and search direction. -/
@[book_ref "na-alg-krylov-updates"]
structure CGUpdate (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (x r p : Fin n → ℝ) where
  positive_definite : IsRealSPD A
  residual_nonzero : r ≠ 0
  direction_nonzero : p ≠ 0
  alpha : ℝ
  xNext : Fin n → ℝ
  rNext : Fin n → ℝ
  beta : ℝ
  pNext : Fin n → ℝ
  alpha_eq : alpha = dotProduct r r / dotProduct p (Matrix.mulVec A p)
  xNext_eq : xNext = x + alpha • p
  rNext_eq : rNext = r - alpha • Matrix.mulVec A p
  beta_eq : beta = dotProduct rNext rNext / dotProduct r r
  pNext_eq : pNext = rNext + beta • p

/-- The three CSR arrays, with valid row offsets and one stored entry per nonzero. -/
@[book_ref "na-def-sparse-csr"]
structure CSRStorage (n m : ℕ) where
  val : Fin m → ℝ
  colInd : Fin m → Fin n
  rowPtr : Fin (n + 1) → Fin (m + 1)
  rowPtr_start : rowPtr 0 = 0
  rowPtr_end : rowPtr (Fin.last n) = m
  rowPtr_monotone : ∀ r : Fin n, rowPtr r.castSucc ≤ rowPtr r.succ
  stored_values_nonzero : ∀ k, val k ≠ 0

/-- The characteristic-polynomial value `det(λ I - A)` for the perturbed Jordan block. -/
def perturbedJordanCharpoly (M ε z : ℝ) : ℝ :=
  Matrix.det (z • (1 : Matrix (Fin 2) (Fin 2) ℝ) - !![1, M; ε, 1])

/-- The characteristic polynomial of `[[1,M],[ε,1]]` is `(λ-1)^2-Mε`. -/
@[book_ref "na-ex-7-1"]
theorem perturbedJordanCharpoly_eq (M ε z : ℝ) :
    perturbedJordanCharpoly M ε z = (z - 1) ^ 2 - M * ε := by
  rw [perturbedJordanCharpoly, Matrix.det_fin_two]
  simp [Matrix.smul_apply]
  ring

/-- The two stated eigenvalue candidates are roots when the real radicand is nonnegative. -/
@[book_ref "na-ex-7-1"]
theorem perturbedJordanCharpoly_roots (M ε : ℝ) (h : 0 ≤ M * ε) :
    perturbedJordanCharpoly M ε (1 + Real.sqrt (M * ε)) = 0 ∧
      perturbedJordanCharpoly M ε (1 - Real.sqrt (M * ε)) = 0 := by
  simp only [perturbedJordanCharpoly_eq]
  have hroot : Real.sqrt (M * ε) ^ 2 = M * ε := Real.sq_sqrt h
  constructor
  · have hplus : 1 + Real.sqrt (M * ε) - 1 = Real.sqrt (M * ε) := by ring
    rw [hplus]
    nlinarith [hroot]
  · have hminus : 1 - Real.sqrt (M * ε) - 1 = -Real.sqrt (M * ε) := by ring
    rw [hminus]
    nlinarith [hroot]

/-- The original upper-triangular Jordan block is not normal when `M` is nonzero. -/
@[book_ref "na-ex-7-1"]
theorem jordanBlock_not_normal (M : ℝ) (hM : M ≠ 0) :
    Matrix.transpose (!![1, M; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, M; 0, 1] ≠
      (!![1, M; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.transpose (!![1, M; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro heq
  have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ => X 0 0) heq
  simp [Matrix.mul_apply, Fin.sum_univ_succ] at h00
  nlinarith [sq_pos_of_ne_zero hM]

/-- The exercise's perturbation changes the lower-left Jordan-block entry. -/
@[book_ref "na-ex-7-1"]
theorem jordanPerturbation_changes_lower_left (ε : ℝ) :
    (!![1, 1; ε, 1] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = ε ∧
      (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
  norm_num

/-- In the numerical Jordan-block example, the characteristic roots are exactly `0` and `2`. -/
@[book_ref "na-ex-nonnormal"]
theorem tinyNonnormalPerturbation_roots :
    perturbedJordanCharpoly (10 ^ 8) ((1 : ℝ) / 10 ^ 8) 0 = 0 ∧
      perturbedJordanCharpoly (10 ^ 8) ((1 : ℝ) / 10 ^ 8) 2 = 0 ∧
      Matrix.transpose (!![1, (10 : ℝ) ^ 8; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
          !![1, (10 : ℝ) ^ 8; 0, 1] ≠
        (!![1, (10 : ℝ) ^ 8; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
          Matrix.transpose (!![1, (10 : ℝ) ^ 8; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) := by
  constructor
  · rw [perturbedJordanCharpoly_eq]
    norm_num
  constructor
  · rw [perturbedJordanCharpoly_eq]
    norm_num
  · exact jordanBlock_not_normal (10 ^ 8) (by norm_num)

/-- The CG geometric factor for condition number `9` is `1/2`, reaching `10⁻²` at step 7. -/
@[book_ref "na-ex-7-3"]
theorem cg_estimate_exercise :
    (Real.sqrt 9 - 1) / (Real.sqrt 9 + 1) = 1 / 2 ∧
      (1 / 2 : ℝ) ^ 7 ≤ 1 / 100 ∧
      ∀ k : ℕ, k < 7 → 1 / 100 < (1 / 2 : ℝ) ^ k := by
  constructor
  · norm_num
  constructor
  · norm_num
  · intro k hk
    interval_cases k <;> norm_num

/-- The pair-coordinate action and dot product for the example's matrix `[[4,1],[1,3]]`. -/
def cgMatrixAction (v : ℝ × ℝ) : ℝ × ℝ := (4 * v.1 + v.2, v.1 + 3 * v.2)

def cgDot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

structure CGPairStep where
  alpha : ℝ
  xNext : ℝ × ℝ
  rNext : ℝ × ℝ
  beta : ℝ
  pNext : ℝ × ℝ

/-- One exact CG recurrence step in pair coordinates for the hand example. -/
def cgPairStep (x r p : ℝ × ℝ) : CGPairStep :=
  let alpha := cgDot r r / cgDot p (cgMatrixAction p)
  let xNext := x + alpha • p
  let rNext := r - alpha • cgMatrixAction p
  let beta := cgDot rNext rNext / cgDot r r
  let pNext := rNext + beta • p
  ⟨alpha, xNext, rNext, beta, pNext⟩

/-- Both exact CG steps in the hand-computed two-dimensional SPD example. -/
@[book_ref "na-ex-cg-hand"]
theorem conjugateGradient_hand_example :
    let s₀ := cgPairStep (0, 0) (1, 2) (1, 2)
    let s₁ := cgPairStep s₀.xNext s₀.rNext s₀.pNext
    s₀.alpha = 1 / 4 ∧ s₀.xNext = (1 / 4, 1 / 2) ∧ s₀.rNext = (-(1 / 2), 1 / 4) ∧
      s₀.beta = 1 / 16 ∧ s₀.pNext = (-(7 / 16), 3 / 8) ∧ s₁.alpha = 4 / 11 ∧
      s₁.xNext = (1 / 11, 7 / 11) ∧ cgMatrixAction s₁.xNext = (1, 2) := by
  norm_num [cgPairStep, cgDot, cgMatrixAction]

/-- The scalar Chebyshev estimate used in the CG energy-norm convergence bound. -/
private theorem cg_chebyshev_condition_scalar_bound (κ : ℝ) (m : ℕ) (hκ : 1 < κ) :
    1 / (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval ((κ + 1) / (κ - 1)) ≤
      2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ m := by
  let s : ℝ := Real.sqrt κ
  let q : ℝ := (s - 1) / (s + 1)
  let c : ℝ := (κ + 1) / (κ - 1)
  have hk0 : 0 ≤ κ := by linarith
  have hs_sq : s ^ 2 = κ := by
    dsimp [s]
    exact Real.sq_sqrt hk0
  have hs_gt : 1 < s := by
    dsimp [s]
    nlinarith [hs_sq, Real.sqrt_nonneg κ]
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hs_m1 : s - 1 ≠ 0 := ne_of_gt (by linarith)
  have hs_p1 : s + 1 ≠ 0 := by linarith
  have hk_m1 : κ - 1 ≠ 0 := by linarith
  have hs2_m1 : s ^ 2 - 1 ≠ 0 := by rw [hs_sq]; linarith
  have hc_gt : 1 < c := by
    dsimp [c]
    rw [lt_div_iff₀ (by linarith : 0 < κ - 1)]
    nlinarith
  have hc_formula : c = (q + q⁻¹) / 2 := by
    dsimp [c, q]
    rw [← hs_sq]
    field_simp [hs_m1, hs_p1, hs2_m1]
    <;> ring
  have hcosh : Real.cosh (Real.log q⁻¹) = c := by
    rw [Real.cosh_log (inv_pos.mpr hq), inv_inv, hc_formula]
    ring
  have hT : (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval c =
      Real.cosh ((m : ℝ) * Real.log q⁻¹) := by
    calc
      (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval c =
          (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (Real.cosh (Real.log q⁻¹)) := by rw [hcosh]
      _ = Real.cosh ((m : ℝ) * Real.log q⁻¹) := by
        simpa using Polynomial.Chebyshev.T_real_cosh (Real.log q⁻¹) (m : ℤ)
  have hexp_nat : ∀ k : ℕ, ∀ x : ℝ,
      Real.exp ((k : ℝ) * x) = (Real.exp x) ^ k := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add, ih x, pow_succ]
  have hprod : q ^ m * Real.exp ((m : ℝ) * Real.log q⁻¹) = 1 := by
    rw [hexp_nat m (Real.log q⁻¹), Real.exp_log (inv_pos.mpr hq), ← mul_pow]
    simp [hq.ne']
  have hscale : 1 ≤ 2 * q ^ m * Real.cosh ((m : ℝ) * Real.log q⁻¹) := by
    rw [Real.cosh_eq]
    calc
      1 = q ^ m * Real.exp ((m : ℝ) * Real.log q⁻¹) := hprod.symm
      _ ≤ q ^ m * (Real.exp ((m : ℝ) * Real.log q⁻¹) +
          Real.exp (-((m : ℝ) * Real.log q⁻¹))) := by
        have hpow : 0 ≤ q ^ m := pow_nonneg hq.le _
        nlinarith [mul_nonneg hpow (Real.exp_pos (-((m : ℝ) * Real.log q⁻¹))).le]
      _ = 2 * q ^ m *
          ((Real.exp ((m : ℝ) * Real.log q⁻¹) +
            Real.exp (-((m : ℝ) * Real.log q⁻¹))) / 2) := by ring
  have hdenom : 0 < (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval c := by
    have hge : 1 ≤ (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval c :=
      Polynomial.Chebyshev.one_le_eval_T_real (m : ℤ) (x := c) hc_gt.le
    linarith
  have hscaled : 1 ≤ 2 * q ^ m *
      (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval c := by
    rw [hT]
    exact hscale
  have hbound : 1 / (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval c ≤ 2 * q ^ m :=
    (div_le_iff₀ hdenom).2 hscaled
  simpa [q, s, c] using hbound

private theorem polynomial_one_sub_factor_X {m : ℕ} (hm : 0 < m) (p : Polynomial ℝ)
    (hp0 : Polynomial.eval 0 p = 1) (hpdeg : p.natDegree ≤ m) :
    ∃ q : Polynomial ℝ, Polynomial.X * q = 1 - p ∧ q.natDegree < m := by
  have hp0coeff : p.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    exact hp0
  have hX : Polynomial.X ∣ 1 - p := by
    rw [Polynomial.X_dvd_iff]
    simp [hp0coeff]
  let q : Polynomial ℝ := (1 - p) /ₘ Polynomial.X
  have hmod : (1 - p) %ₘ Polynomial.X = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd Polynomial.monic_X).2 hX
  have hfactor : Polynomial.X * q = 1 - p := by
    have h := Polynomial.modByMonic_add_div (1 - p) Polynomial.X
    rw [hmod] at h
    simpa [q] using h
  have hfd : (1 - p).natDegree ≤ m := by
    exact (Polynomial.natDegree_sub_le 1 p).trans (max_le (by simp) hpdeg)
  have hqdeg : q.natDegree = (1 - p).natDegree - 1 := by
    have h := Polynomial.natDegree_divByMonic (1 - p) Polynomial.monic_X
    rw [Polynomial.natDegree_X] at h
    simpa [q] using h
  have hq_lt : q.natDegree < m := by
    rw [hqdeg]
    omega
  exact ⟨q, hfactor, hq_lt⟩

private theorem poly_aeval_matrix_coeff_sum {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (q : Polynomial ℝ) (hq : q.natDegree < m) :
    Polynomial.aeval A q = ∑ i ∈ Finset.range m, (q.coeff i) • A ^ i := by
  conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' q hq]
  simp [map_sum, Algebra.algebraMap_eq_smul_one]

private theorem poly_aeval_action_coeff_sum {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) (q : Polynomial ℝ) (hq : q.natDegree < m) :
    Matrix.mulVec (Polynomial.aeval A q) r =
      ∑ i ∈ Finset.range m, q.coeff i • Matrix.mulVec (A ^ i) r := by
  rw [poly_aeval_matrix_coeff_sum A q hq, Matrix.sum_mulVec]
  simp [Matrix.smul_mulVec]

private theorem poly_aeval_action_mem_krylov {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℝ) (q : Polynomial ℝ) (hq : q.natDegree < m) :
    Matrix.mulVec (Polynomial.aeval A q) r ∈ krylovSubspace A r m := by
  change Matrix.mulVec (Polynomial.aeval A q) r ∈
    Submodule.span ℝ (Set.range (fun k : Fin m => Matrix.mulVec (A ^ k.val) r))
  rw [poly_aeval_action_coeff_sum A r q hq]
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩

private theorem cg_polynomial_trial {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b xStar x0 xm : Fin n → ℝ}
    (hcg : IsCGIterate A b xStar x0 xm m)
    (p q : Polynomial ℝ) (hfac : Polynomial.X * q = 1 - p)
    (hq : q.natDegree < m) :
    ∃ y, y ∈ affineSubspace x0 (krylovSubspace A (b - Matrix.mulVec A x0) m) ∧
      xStar - y = Matrix.mulVec (Polynomial.aeval A p) (xStar - x0) := by
  let r0 : Fin n → ℝ := b - Matrix.mulVec A x0
  let qA : Matrix (Fin n) (Fin n) ℝ := Polynomial.aeval A q
  let pA : Matrix (Fin n) (Fin n) ℝ := Polynomial.aeval A p
  let y : Fin n → ℝ := x0 + Matrix.mulVec qA r0
  have hr0 : r0 = Matrix.mulVec A (xStar - x0) := by
    dsimp [r0]
    rw [← hcg.2.1, ← Matrix.mulVec_sub]
  have hcomm : qA * A = A * qA := by
    calc
      qA * A = Polynomial.aeval A (q * Polynomial.X) := by simp [qA]
      _ = Polynomial.aeval A (Polynomial.X * q) := by rw [mul_comm q Polynomial.X]
      _ = A * qA := by simp [qA]
  have hfacA : A * qA = (1 : Matrix (Fin n) (Fin n) ℝ) - pA := by
    have h := congrArg (Polynomial.aeval A) hfac
    simpa [qA, pA] using h
  have hqaA : qA * A = (1 : Matrix (Fin n) (Fin n) ℝ) - pA := hcomm.trans hfacA
  refine ⟨y, ?_, ?_⟩
  · change y ∈ affineSubspace x0 (krylovSubspace A r0 m)
    change ∃ z ∈ krylovSubspace A r0 m, y = x0 + z
    refine ⟨Matrix.mulVec qA r0, ?_, rfl⟩
    exact poly_aeval_action_mem_krylov A r0 q hq
  · dsimp [y, pA, qA]
    rw [hr0, Matrix.mulVec_mulVec, hqaA, Matrix.sub_mulVec, Matrix.one_mulVec]
    abel

private theorem cg_error_le_polynomial_error {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b xStar x0 xm : Fin n → ℝ} (hcg : IsCGIterate A b xStar x0 xm m)
    (p q : Polynomial ℝ) (hfac : Polynomial.X * q = 1 - p) (hq : q.natDegree < m) :
    energyNorm A (xStar - xm) ≤
      energyNorm A (Matrix.mulVec (Polynomial.aeval A p) (xStar - x0)) := by
  obtain ⟨y, hy, herror⟩ := cg_polynomial_trial hcg p q hfac hq
  calc
    energyNorm A (xStar - xm) ≤ energyNorm A (xStar - y) := hcg.2.2.2 y hy
    _ = energyNorm A (Matrix.mulVec (Polynomial.aeval A p) (xStar - x0)) := by rw [herror]

private theorem hermitian_energy_quadratic_eq_sum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : A.IsHermitian) (e : Fin n → ℝ) :
    dotProduct e (Matrix.mulVec A e) =
      ∑ i, hH.eigenvalues i * (inner ℝ (hH.eigenvectorBasis i)
        ((EuclideanSpace.equiv (Fin n) ℝ).symm e)) ^ 2 := by
  let b := hH.eigenvectorBasis
  let eE : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm e
  let c : Fin n → ℝ := fun i => inner ℝ (b i) eE
  let aE : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm (Matrix.mulVec A e)
  have hdecompE : (∑ i, c i • b i) = eE := by
    simpa [c] using b.sum_repr' eE
  have hAexp : Matrix.mulVec A e = ∑ i, (c i * hH.eigenvalues i) • (b i).ofLp := by
    have he : e = ∑ i, c i • (b i).ofLp := by
      have hh := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z.ofLp) hdecompE
      simpa [eE, c] using hh.symm
    rw [he, Matrix.mulVec_sum]
    dsimp [b]
    simp_rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis, smul_smul]
  have hAexpE : aE = ∑ i, (c i * hH.eigenvalues i) • b i := by
    apply (EuclideanSpace.equiv (Fin n) ℝ).injective
    dsimp [aE]
    simp only [map_sum, map_smul]
    exact hAexp
  calc
    dotProduct e (Matrix.mulVec A e) = inner ℝ eE aE := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [eE, aE, dotProduct_comm]
    _ = inner ℝ (∑ i, c i • b i) (∑ i, (c i * hH.eigenvalues i) • b i) := by
      rw [← hdecompE, hAexpE]
    _ = ∑ i, hH.eigenvalues i * c i ^ 2 := by
      rw [(b.orthonormal).inner_sum]
      simp [c, pow_two, mul_comm, mul_left_comm]
private theorem hermitian_eq_smul_one_of_eigenvalues_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : A.IsHermitian) (lam : ℝ)
    (he : ∀ i, hH.eigenvalues i = lam) : A = lam • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [hH.spectral_theorem]
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) = lam • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp [Matrix.diagonal, Function.comp_apply, he i, Matrix.one_apply]
  rw [hdiag]
  ext i j
  simp [Unitary.conjStarAlgAut_apply]

private theorem cg_iterate_zero_error_of_scalar {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b xStar x0 xm : Fin n → ℝ} {m : ℕ}
    (hcg : IsCGIterate A b xStar x0 xm m) (hm : 0 < m)
    (lam : ℝ) (hlam : 0 < lam) (hscalar : A = lam • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    energyNorm A (xStar - xm) = 0 := by
  let r0 : Fin n → ℝ := b - Matrix.mulVec A x0
  let K := krylovSubspace A r0 m
  have hr0 : r0 ∈ K := by
    change r0 ∈ Submodule.span ℝ (Set.range (fun k : Fin m => Matrix.mulVec (A ^ k.val) r0))
    apply Submodule.subset_span
    exact ⟨⟨0, by omega⟩, by simp⟩
  have hres : r0 = lam • (xStar - x0) := by
    dsimp [r0]
    rw [← hcg.2.1, ← Matrix.mulVec_sub, hscalar]
    simp [Matrix.smul_mulVec]
  have hcorr : xStar - x0 = lam⁻¹ • r0 := by
    rw [hres]
    simp [smul_smul, hlam.ne']
  have hy : xStar ∈ affineSubspace x0 K := by
    change ∃ q ∈ K, xStar = x0 + q
    refine ⟨lam⁻¹ • r0, Submodule.smul_mem K _ hr0, ?_⟩
    rw [← hcorr]
    abel
  have hmin := hcg.2.2.2 xStar hy
  have hle : energyNorm A (xStar - xm) ≤ 0 := by simpa [energyNorm] using hmin
  exact le_antisymm hle (Real.sqrt_nonneg _)

private theorem cg_kappa_one_zero_error {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b xStar x0 xm : Fin n → ℝ} {m : ℕ}
    (hcg : IsCGIterate A b xStar x0 xm m) (hm : 0 < m)
    (lamMin lamMax : ℝ) (hminPos : 0 < lamMin)
    (hBounds : ∀ i, lamMin ≤ (realSPD_toIsHermitian hcg.1).eigenvalues i ∧
      (realSPD_toIsHermitian hcg.1).eigenvalues i ≤ lamMax)
    (hκ : lamMax / lamMin = 1) : energyNorm A (xStar - xm) = 0 := by
  have hmaxeq : lamMax = lamMin := by
    have h := hκ
    field_simp [ne_of_gt hminPos] at h
    linarith
  have he : ∀ i, (realSPD_toIsHermitian hcg.1).eigenvalues i = lamMin := by
    intro i
    have ⟨hlo, hhi⟩ := hBounds i
    exact le_antisymm (hhi.trans_eq hmaxeq) hlo
  have hscalar : A = lamMin • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    hermitian_eq_smul_one_of_eigenvalues_eq (realSPD_toIsHermitian hcg.1) lamMin he
  exact cg_iterate_zero_error_of_scalar hcg hm lamMin hminPos hscalar

private theorem cg_kappa_one_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b xStar x0 xm : Fin n → ℝ} {m : ℕ}
    (hcg : IsCGIterate A b xStar x0 xm m)
    (lamMin lamMax : ℝ) (hminPos : 0 < lamMin)
    (hBounds : ∀ i, lamMin ≤ (realSPD_toIsHermitian hcg.1).eigenvalues i ∧
      (realSPD_toIsHermitian hcg.1).eigenvalues i ≤ lamMax)
    (hκ : lamMax / lamMin = 1) :
    energyNorm A (xStar - xm) ≤ 2 *
      ((Real.sqrt (lamMax / lamMin) - 1) / (Real.sqrt (lamMax / lamMin) + 1)) ^ m *
        energyNorm A (xStar - x0) := by
  by_cases hm : m = 0
  · subst m
    let r0 := b - Matrix.mulVec A x0
    let K := krylovSubspace A r0 0
    have hy0 : x0 ∈ affineSubspace x0 K := by
      change ∃ q ∈ K, x0 = x0 + q
      exact ⟨0, Submodule.zero_mem K, by simp⟩
    have hmin := hcg.2.2.2 x0 hy0
    have hnonneg : 0 ≤ energyNorm A (xStar - x0) := Real.sqrt_nonneg _
    have hbound : energyNorm A (xStar - xm) ≤ 2 * energyNorm A (xStar - x0) := by nlinarith
    simpa [hκ] using hbound
  · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hzero := cg_kappa_one_zero_error hcg hmpos lamMin lamMax hminPos hBounds hκ
    simpa [hκ, hm] using hzero.le
private theorem poly_matrix_eigenvector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (v : Fin n → ℝ) (heig : Matrix.mulVec A v = lam • v)
    (p : Polynomial ℝ) :
    Matrix.mulVec (Polynomial.aeval A p) v = (p.eval lam) • v := by
  have hpow : ∀ k : ℕ, Matrix.mulVec (A ^ k) v = lam ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul, ih]
      simp [smul_smul, pow_succ, mul_comm]
  have hact := poly_aeval_action_coeff_sum A v p (Nat.lt_succ_self p.natDegree)
  rw [hact]
  simp_rw [hpow, smul_smul]
  rw [← Finset.sum_smul, Polynomial.eval_eq_sum_range]

private theorem hermitian_poly_action_expansion {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : A.IsHermitian) (p : Polynomial ℝ) (e : Fin n → ℝ) :
    Matrix.mulVec (Polynomial.aeval A p) e =
      ∑ i, (inner ℝ (hH.eigenvectorBasis i)
        ((EuclideanSpace.equiv (Fin n) ℝ).symm e) * p.eval (hH.eigenvalues i)) •
          (hH.eigenvectorBasis i).ofLp := by
  let b := hH.eigenvectorBasis
  let eE : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm e
  let c : Fin n → ℝ := fun i => inner ℝ (b i) eE
  have hdecompE : (∑ i, c i • b i) = eE := by
    simpa [c] using b.sum_repr' eE
  have he : e = ∑ i, c i • (b i).ofLp := by
    have hh := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z.ofLp) hdecompE
    simpa [eE, c] using hh.symm
  have hPexp : Matrix.mulVec (Polynomial.aeval A p) e =
      ∑ i, (c i * p.eval (hH.eigenvalues i)) • (b i).ofLp := by
    rw [he, Matrix.mulVec_sum]
    simp_rw [Matrix.mulVec_smul]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [b]
    rw [poly_matrix_eigenvector A (hH.eigenvalues i) (hH.eigenvectorBasis i)
      (hH.mulVec_eigenvectorBasis i) p, smul_smul]
  simpa [b, c, eE] using hPexp

private theorem hermitian_poly_energy_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hH : A.IsHermitian) (hLam : ∀ i, 0 ≤ hH.eigenvalues i)
    (p : Polynomial ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hp : ∀ i, |p.eval (hH.eigenvalues i)| ≤ C) (e : Fin n → ℝ) :
    energyNorm A (Matrix.mulVec (Polynomial.aeval A p) e) ≤ C * energyNorm A e := by
  let b := hH.eigenvectorBasis
  let eE : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm e
  let pE : EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm (Matrix.mulVec (Polynomial.aeval A p) e)
  have hpE : pE = ∑ i,
      (inner ℝ (b i) eE * p.eval (hH.eigenvalues i)) • b i := by
    apply (EuclideanSpace.equiv (Fin n) ℝ).injective
    dsimp [pE]
    simp only [map_sum, map_smul]
    exact hermitian_poly_action_expansion hH p e
  have hcoord (i : Fin n) :
      inner ℝ (b i) pE = p.eval (hH.eigenvalues i) * inner ℝ (b i) eE := by
    rw [hpE, (b.orthonormal).inner_right_fintype]
    ring
  have hquad : dotProduct (Matrix.mulVec (Polynomial.aeval A p) e)
      (Matrix.mulVec A (Matrix.mulVec (Polynomial.aeval A p) e)) ≤
      C ^ 2 * dotProduct e (Matrix.mulVec A e) := by
    rw [hermitian_energy_quadratic_eq_sum hH (Matrix.mulVec (Polynomial.aeval A p) e),
      hermitian_energy_quadratic_eq_sum hH e]
    calc
      (∑ i, hH.eigenvalues i * (inner ℝ (b i) pE) ^ 2) =
          ∑ i, hH.eigenvalues i *
            (p.eval (hH.eigenvalues i) * inner ℝ (b i) eE) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hcoord i]
      _ ≤ ∑ i, C ^ 2 * (hH.eigenvalues i * (inner ℝ (b i) eE) ^ 2) := by
        apply Finset.sum_le_sum
        intro i hi
        have habs := abs_le.mp (hp i)
        have hsq : (p.eval (hH.eigenvalues i)) ^ 2 ≤ C ^ 2 := by
          rcases habs with ⟨hlo, hhi⟩
          have hprod := mul_nonneg (sub_nonneg.mpr hhi)
            (by linarith : 0 ≤ C + p.eval (hH.eigenvalues i))
          nlinarith
        have hnonneg : 0 ≤ hH.eigenvalues i * (inner ℝ (b i) eE) ^ 2 :=
          mul_nonneg (hLam i) (sq_nonneg _)
        calc
          hH.eigenvalues i * (p.eval (hH.eigenvalues i) * inner ℝ (b i) eE) ^ 2 =
              (hH.eigenvalues i * (inner ℝ (b i) eE) ^ 2) *
                (p.eval (hH.eigenvalues i)) ^ 2 := by ring
          _ ≤ (hH.eigenvalues i * (inner ℝ (b i) eE) ^ 2) * C ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hnonneg
          _ = C ^ 2 * (hH.eigenvalues i * (inner ℝ (b i) eE) ^ 2) := by ring
      _ = C ^ 2 * (∑ i, hH.eigenvalues i * (inner ℝ (b i) eE) ^ 2) := by
        rw [Finset.mul_sum]
  unfold energyNorm
  calc
    Real.sqrt (dotProduct (Matrix.mulVec (Polynomial.aeval A p) e)
      (Matrix.mulVec A (Matrix.mulVec (Polynomial.aeval A p) e))) ≤
      Real.sqrt (C ^ 2 * dotProduct e (Matrix.mulVec A e)) := Real.sqrt_le_sqrt hquad
    _ = C * Real.sqrt (dotProduct e (Matrix.mulVec A e)) := by
      rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq_eq_abs, abs_of_nonneg hC]
/-- Exact minimum and maximum eigenvalues of a positive-dimensional real SPD matrix, with attainment. -/
private theorem realSPD_spectral_extrema_attained {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsRealSPD A) (hn : 0 < n) :
    ∃ lamMin lamMax : ℝ, 0 < lamMin ∧ 1 ≤ lamMax / lamMin ∧
      (∀ i : Fin n, lamMin ≤ (realSPD_toIsHermitian hA).eigenvalues i ∧
        (realSPD_toIsHermitian hA).eigenvalues i ≤ lamMax) ∧
      (∃ i : Fin n, (realSPD_toIsHermitian hA).eigenvalues i = lamMin) ∧
      (∃ i : Fin n, (realSPD_toIsHermitian hA).eigenvalues i = lamMax) := by
  let hH := realSPD_toIsHermitian hA
  let S : Finset ℝ := Finset.univ.image hH.eigenvalues
  have hS : S.Nonempty := by
    refine ⟨hH.eigenvalues ⟨0, by omega⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  let lamMin : ℝ := S.min' hS
  let lamMax : ℝ := S.max' hS
  have hmin_mem : lamMin ∈ S := Finset.min'_mem S hS
  have hmax_mem : lamMax ∈ S := Finset.max'_mem S hS
  have hmin_pos : 0 < lamMin := by
    rcases Finset.mem_image.mp hmin_mem with ⟨i, -, hi⟩
    rw [← hi]
    simpa [hH] using realSPD_eigenvalue_pos hA i
  have hmin_le_max : lamMin ≤ lamMax := Finset.min'_le S lamMax hmax_mem
  have hκ : 1 ≤ lamMax / lamMin := (le_div_iff₀ hmin_pos).2 (by simpa using hmin_le_max)
  have hBounds : ∀ i : Fin n, lamMin ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ lamMax := by
    intro i
    constructor
    · exact Finset.min'_le S _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    · exact Finset.le_max' S _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hmin_att : ∃ i : Fin n, hH.eigenvalues i = lamMin := by
    rcases Finset.mem_image.mp hmin_mem with ⟨i, -, hi⟩
    exact ⟨i, hi⟩
  have hmax_att : ∃ i : Fin n, hH.eigenvalues i = lamMax := by
    rcases Finset.mem_image.mp hmax_mem with ⟨i, -, hi⟩
    exact ⟨i, hi⟩
  exact ⟨lamMin, lamMax, hmin_pos, hκ, hBounds, hmin_att, hmax_att⟩

/-- The exact-arithmetic CG energy bound using the attained SPD spectral endpoints. -/
@[book_ref "na-thm-cg-convergence"]
theorem cg_energy_norm_convergence {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b xStar x0 xm : Fin n → ℝ} {m : ℕ}
    (hcg : IsCGIterate A b xStar x0 xm m) (hn : 0 < n) :
    ∃ lamMin lamMax : ℝ, 0 < lamMin ∧ 1 ≤ lamMax / lamMin ∧
      (∀ i : Fin n, lamMin ≤ (realSPD_toIsHermitian hcg.1).eigenvalues i ∧
        (realSPD_toIsHermitian hcg.1).eigenvalues i ≤ lamMax) ∧
      (∃ i : Fin n, (realSPD_toIsHermitian hcg.1).eigenvalues i = lamMin) ∧
      (∃ i : Fin n, (realSPD_toIsHermitian hcg.1).eigenvalues i = lamMax) ∧
      xm ∈ affineSubspace x0 (krylovSubspace A (b - Matrix.mulVec A x0) m) ∧
      (∀ y ∈ affineSubspace x0 (krylovSubspace A (b - Matrix.mulVec A x0) m),
        energyNorm A (xStar - xm) ≤ energyNorm A (xStar - y)) ∧
      energyNorm A (xStar - xm) ≤ 2 *
        ((Real.sqrt (lamMax / lamMin) - 1) / (Real.sqrt (lamMax / lamMin) + 1)) ^ m *
          energyNorm A (xStar - x0) := by
  obtain ⟨lamMin, lamMax, hminPos, hκge, hBounds, hminAtt, hmaxAtt⟩ :=
    realSPD_spectral_extrema_attained hcg.1 hn
  refine ⟨lamMin, lamMax, hminPos, hκge, hBounds, hminAtt, hmaxAtt,
    hcg.2.2.1, hcg.2.2.2, ?_⟩
  let κ : ℝ := lamMax / lamMin
  have hκge' : 1 ≤ κ := by simpa [κ] using hκge
  rcases eq_or_lt_of_le hκge' with hκeq | hκgt
  · have hκeq' : lamMax / lamMin = 1 := by simpa [κ] using hκeq.symm
    simpa [κ] using cg_kappa_one_bound hcg lamMin lamMax hminPos hBounds hκeq'
  · by_cases hm : m = 0
    · subst m
      let K := krylovSubspace A (b - Matrix.mulVec A x0) 0
      have hx0 : x0 ∈ affineSubspace x0 K := by
        change ∃ q ∈ K, x0 = x0 + q
        exact ⟨0, Submodule.zero_mem K, by simp⟩
      have hmin := hcg.2.2.2 x0 hx0
      have hnonneg : 0 ≤ energyNorm A (xStar - x0) := Real.sqrt_nonneg _
      calc
        energyNorm A (xStar - xm) ≤ energyNorm A (xStar - x0) := hmin
        _ ≤ 2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ 0 *
              energyNorm A (xStar - x0) := by simp only [pow_zero]; nlinarith
    · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      let c : ℝ := (κ + 1) / (κ - 1)
      let d : ℝ := (2 / (κ - 1)) / lamMin
      let shift : Polynomial ℝ := Polynomial.C c - Polynomial.C d * Polynomial.X
      let T : Polynomial ℝ := Polynomial.Chebyshev.T ℝ (m : ℤ)
      let den : ℝ := T.eval c
      let p : Polynomial ℝ := Polynomial.C den⁻¹ * T.comp shift
      have hκden : 0 < κ - 1 := by linarith
      have hc_gt : 1 < c := by
        dsimp [c]
        rw [lt_div_iff₀ hκden]
        nlinarith
      have hden_ge : 1 ≤ den := by
        dsimp [den, T]
        exact Polynomial.Chebyshev.one_le_eval_T_real (m : ℤ) (x := c) hc_gt.le
      have hden : 0 < den := by linarith
      have hshift_eval (t : ℝ) :
          shift.eval t = (κ + 1 - 2 * (t / lamMin)) / (κ - 1) := by
        dsimp [shift, c, d]
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        field_simp [ne_of_gt hκden, ne_of_gt hminPos]
        <;> ring
      have hshiftdeg : shift.natDegree ≤ 1 := by
        dsimp [shift]
        calc
          _ ≤ max (Polynomial.C c).natDegree (Polynomial.C d * Polynomial.X).natDegree :=
            Polynomial.natDegree_sub_le _ _
          _ ≤ 1 := by
            calc
              max (Polynomial.C c).natDegree (Polynomial.C d * Polynomial.X).natDegree ≤
                  max 0 ((Polynomial.C d).natDegree + Polynomial.X.natDegree) :=
                max_le_max (by simp) Polynomial.natDegree_mul_le
              _ ≤ 1 := by simp
      have hscale : den⁻¹ ≠ 0 := inv_ne_zero hden.ne'
      have hpdeg : p.natDegree ≤ m := by
        dsimp [p]
        rw [Polynomial.natDegree_C_mul hscale]
        calc
          (T.comp shift).natDegree ≤ T.natDegree * shift.natDegree := Polynomial.natDegree_comp_le
          _ ≤ m * 1 := Nat.mul_le_mul (by simp [T, Polynomial.Chebyshev.natDegree_T]) hshiftdeg
          _ = m := Nat.mul_one m
      have hp_eval (t : ℝ) : p.eval t = den⁻¹ * T.eval (shift.eval t) := by
        simp [p, Polynomial.eval_comp]
      have hp0 : p.eval 0 = 1 := by
        have hcancel : den⁻¹ * den = 1 := inv_mul_cancel₀ hden.ne'
        rw [hp_eval 0, hshift_eval 0]
        simpa [den, c] using hcancel
      obtain ⟨q, hfac, hq⟩ := polynomial_one_sub_factor_X hmpos p hp0 hpdeg
      have hpoly_pointwise : ∀ i : Fin n, |p.eval ((realSPD_toIsHermitian hcg.1).eigenvalues i)| ≤ den⁻¹ := by
        intro i
        have ⟨hlo, hhi⟩ := hBounds i
        have huLo : 1 ≤ (realSPD_toIsHermitian hcg.1).eigenvalues i / lamMin := by
          rw [le_div_iff₀ hminPos]
          simpa using hlo
        have huHi : (realSPD_toIsHermitian hcg.1).eigenvalues i / lamMin ≤ κ := by
          rw [show κ = lamMax / lamMin by rfl]
          exact (div_le_div_iff₀ hminPos hminPos).2
            (mul_le_mul_of_nonneg_right hhi hminPos.le)
        have hshiftbound : |shift.eval ((realSPD_toIsHermitian hcg.1).eigenvalues i)| ≤ 1 := by
          rw [hshift_eval, abs_le]
          constructor
          · rw [le_div_iff₀ hκden]
            nlinarith [huHi]
          · rw [div_le_iff₀ hκden]
            nlinarith [huLo]
        have hTbound : |T.eval (shift.eval ((realSPD_toIsHermitian hcg.1).eigenvalues i))| ≤ 1 := by
          simpa [T] using Polynomial.Chebyshev.abs_eval_T_real_le_one (m : ℤ) hshiftbound
        calc
          |p.eval ((realSPD_toIsHermitian hcg.1).eigenvalues i)| =
              den⁻¹ * |T.eval (shift.eval ((realSPD_toIsHermitian hcg.1).eigenvalues i))| := by
            rw [hp_eval, abs_mul, abs_of_pos (inv_pos.mpr hden)]
          _ ≤ den⁻¹ * 1 := mul_le_mul_of_nonneg_left hTbound (le_of_lt (inv_pos.mpr hden))
          _ = den⁻¹ := by ring
      have hpoly_energy : energyNorm A (Matrix.mulVec (Polynomial.aeval A p) (xStar - x0)) ≤
          den⁻¹ * energyNorm A (xStar - x0) :=
        hermitian_poly_energy_bound (realSPD_toIsHermitian hcg.1)
          (fun i => (realSPD_eigenvalue_pos hcg.1 i).le) p den⁻¹
          (le_of_lt (inv_pos.mpr hden)) hpoly_pointwise (xStar - x0)
      have htrial : energyNorm A (xStar - xm) ≤
          energyNorm A (Matrix.mulVec (Polynomial.aeval A p) (xStar - x0)) :=
        cg_error_le_polynomial_error hcg p q hfac hq
      calc
        energyNorm A (xStar - xm) ≤
            energyNorm A (Matrix.mulVec (Polynomial.aeval A p) (xStar - x0)) := htrial
        _ ≤ den⁻¹ * energyNorm A (xStar - x0) := hpoly_energy
        _ ≤ 2 * ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ m *
              energyNorm A (xStar - x0) :=
          mul_le_mul_of_nonneg_right
            (by simpa [den, c] using cg_chebyshev_condition_scalar_bound κ m hκgt)
            (Real.sqrt_nonneg _)
private noncomputable def powerToEuc {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 x

private theorem powerNorm_toEuc {n : ℕ} (x : Fin n → ℝ) : ‖powerToEuc x‖ = vectorNorm2 x := by
  rw [EuclideanSpace.norm_eq]
  simp [powerToEuc, vectorNorm2, Real.norm_eq_abs]

private theorem powerToEuc_smul {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    powerToEuc (a • x) = a • powerToEuc x := by
  ext i
  rfl

private theorem powerVectorNorm2_smul {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    vectorNorm2 (a • x) = |a| * vectorNorm2 x := by
  rw [← powerNorm_toEuc, powerToEuc_smul, norm_smul, Real.norm_eq_abs, powerNorm_toEuc]

private theorem powerVectorNorm2_pos {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 < vectorNorm2 x := by
  rw [← powerNorm_toEuc]
  apply norm_pos_iff.mpr
  intro hzero
  apply hx
  funext i
  have hi := congrArg (fun y : EuclideanSpace ℝ (Fin n) => y.ofLp i) hzero
  simpa [powerToEuc] using hi

private theorem powerVectorNorm2_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ vectorNorm2 x := by
  unfold vectorNorm2
  exact Real.sqrt_nonneg _

private theorem powerVectorNorm2_sq {n : ℕ} (x : Fin n → ℝ) :
    vectorNorm2 x ^ 2 = dotProduct x x := by
  unfold vectorNorm2
  rw [Real.sq_sqrt]
  · unfold dotProduct
    apply Finset.sum_congr rfl
    intro i hi
    ring
  · apply Finset.sum_nonneg
    intro i hi
    exact sq_nonneg (x i)

private theorem powerToEuc_matrix_apply_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    ‖powerToEuc (Matrix.mulVec A x)‖ ≤ ‖A‖ * ‖powerToEuc x‖ := by
  calc
    ‖powerToEuc (Matrix.mulVec A x)‖ =
        ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A (powerToEuc x)‖ := by rfl
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A‖ * ‖powerToEuc x‖ :=
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A).le_opNorm _
    _ = ‖A‖ * ‖powerToEuc x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]

private theorem powerDotProduct_mulVec_l2_abs_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) :
    |dotProduct x (Matrix.mulVec A x)| ≤ ‖A‖ * dotProduct x x := by
  have hInner : dotProduct x (Matrix.mulVec A x) =
      inner ℝ (powerToEuc x) (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A (powerToEuc x)) := by
    rw [Matrix.inner_toEuclideanCLM]
    simp [powerToEuc, dotProduct_comm]
  have hInnerAbs : |dotProduct x (Matrix.mulVec A x)| ≤
      ‖powerToEuc x‖ * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A (powerToEuc x)‖ := by
    calc
      |dotProduct x (Matrix.mulVec A x)| =
          ‖inner ℝ (powerToEuc x) (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A (powerToEuc x))‖ := by
        rw [hInner, Real.norm_eq_abs]
      _ ≤ ‖powerToEuc x‖ *
          ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A (powerToEuc x)‖ := norm_inner_le_norm _ _
  have hMap := powerToEuc_matrix_apply_bound A x
  have hDotNonneg : 0 ≤ dotProduct x x := by
    rw [← powerVectorNorm2_sq]
    positivity
  calc
    |dotProduct x (Matrix.mulVec A x)| ≤
        ‖powerToEuc x‖ * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A (powerToEuc x)‖ := hInnerAbs
    _ ≤ ‖powerToEuc x‖ * (‖A‖ * ‖powerToEuc x‖) :=
      mul_le_mul_of_nonneg_left hMap (norm_nonneg _)
    _ = ‖A‖ * dotProduct x x := by
      rw [powerNorm_toEuc, ← powerVectorNorm2_sq]
      ring
private noncomputable def toEuc {n : ℕ} (x : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
private lemma norm_toEuc {n : ℕ} (x : Fin n → ℝ) : ‖toEuc x‖ = vectorNorm2 x := by rw [EuclideanSpace.norm_eq]; simp [toEuc, vectorNorm2, Real.norm_eq_abs]
private lemma toEuc_add {n : ℕ} (x y : Fin n → ℝ) : toEuc (x + y) = toEuc x + toEuc y := by ext i; rfl
private lemma toEuc_sub {n : ℕ} (x y : Fin n → ℝ) : toEuc (x - y) = toEuc x - toEuc y := by ext i; rfl
private lemma toEuc_smul {n : ℕ} (a : ℝ) (x : Fin n → ℝ) : toEuc (a • x) = a • toEuc x := by ext i; rfl
private lemma toEuc_sum {n : ℕ} (s : Finset (Fin n)) (f : Fin n → (Fin n → ℝ)) : toEuc (∑ i ∈ s, f i) = ∑ i ∈ s, toEuc (f i) := by ext j; simp [toEuc]
private lemma vectorNorm2_sum_smul_le {n : ℕ} (s : Finset (Fin n)) (a : Fin n → ℝ) (v : Fin n → (Fin n → ℝ)) (hunit : ∀ i ∈ s, vectorNorm2 (v i) = 1) : vectorNorm2 (∑ i ∈ s, a i • v i) ≤ ∑ i ∈ s, |a i| := by
  rw [← norm_toEuc, toEuc_sum]
  calc
    ‖∑ i ∈ s, toEuc (a i • v i)‖ ≤ ∑ i ∈ s, ‖toEuc (a i • v i)‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, |a i| := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [toEuc_smul, norm_smul, Real.norm_eq_abs, norm_toEuc, hunit i hi]
      ring
private lemma vectorNorm2_smul {n : ℕ} (a : ℝ) (x : Fin n → ℝ) : vectorNorm2 (a • x) = |a| * vectorNorm2 x := by rw [← norm_toEuc, toEuc_smul, norm_smul, Real.norm_eq_abs, norm_toEuc]
private lemma vectorNorm2_pos {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < vectorNorm2 x := by
  rw [← norm_toEuc]
  apply norm_pos_iff.mpr
  intro hzero
  apply hx
  funext i
  have hi := congrArg (fun y : EuclideanSpace ℝ (Fin n) => y.ofLp i) hzero
  simpa [toEuc] using hi
/-- Normalize a real coordinate vector by its Euclidean 2-norm. -/
noncomputable def normalized {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := (vectorNorm2 x)⁻¹ • x
private lemma normalized_scale {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) {d : ℝ} (hd : d ≠ 0) : normalized (d⁻¹ • x) = Real.sign d • normalized x := by
  have hr : 0 < vectorNorm2 x := vectorNorm2_pos hx
  have hcoef : ((|d|⁻¹ * vectorNorm2 x)⁻¹ * d⁻¹) = Real.sign d * (vectorNorm2 x)⁻¹ := by
    field_simp [hd, ne_of_gt hr]
    rcases lt_or_gt_of_ne hd with hn | hp
    · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
    · rw [Real.sign_of_pos hp, abs_of_pos hp]; ring
  unfold normalized
  rw [vectorNorm2_smul, abs_inv, smul_smul, smul_smul, hcoef]
private lemma normalized_add_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v r : E) (hv : ‖v‖ = 1) (hr : ‖r‖ ≤ 1 / 2) : ‖(‖v + r‖)⁻¹ • (v + r) - v‖ ≤ 4 * ‖r‖ := by
  let w : ℝ := ‖v + r‖
  have hvlower : (1 : ℝ) ≤ w + ‖r‖ := by
    have h := norm_sub_le (v + r) r
    have h' : ‖v‖ ≤ w + ‖r‖ := by simpa [w, sub_add_cancel] using h
    rw [hv] at h'
    exact h'
  have hwlower : (1 / 2 : ℝ) ≤ w := by dsimp [w]; linarith
  have hwpos : 0 < w := lt_of_lt_of_le (by norm_num) hwlower
  have hwinv : w⁻¹ ≤ 2 := by
    have h := one_div_le_one_div_of_le (a := (1 / 2 : ℝ)) (b := w) (by norm_num) hwlower
    simpa [one_div] using h
  have hdiff : |w - 1| ≤ ‖r‖ := by
    calc
      |w - 1| = |‖v + r‖ - ‖v‖| := by simp [w, hv]
      _ ≤ ‖(v + r) - v‖ := abs_norm_sub_norm_le _ _
      _ = ‖r‖ := by congr 1 <;> abel
  have hsubInv : |w⁻¹ - 1| ≤ 2 * ‖r‖ := by
    have hform : w⁻¹ - 1 = (1 - w) / w := by field_simp [ne_of_gt hwpos]
    rw [hform, abs_div, abs_sub_comm, abs_of_pos hwpos, div_eq_mul_inv]
    calc
      |w - 1| * w⁻¹ ≤ ‖r‖ * w⁻¹ := mul_le_mul_of_nonneg_right hdiff (inv_nonneg.mpr hwpos.le)
      _ ≤ ‖r‖ * 2 := by gcongr
      _ = 2 * ‖r‖ := by ring
  have hterm1 : ‖w⁻¹ • ((v + r) - v)‖ ≤ 2 * ‖r‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hwpos.le)]
    have hrv : ‖(v + r) - v‖ = ‖r‖ := by congr 1 <;> abel
    rw [hrv]
    exact mul_le_mul_of_nonneg_right hwinv (norm_nonneg r)
  have hterm2 : ‖(w⁻¹ - 1) • v‖ ≤ 2 * ‖r‖ := by
    rw [norm_smul, Real.norm_eq_abs, hv, mul_one]
    exact hsubInv
  have hdecomp : w⁻¹ • (v + r) - v = w⁻¹ • ((v + r) - v) + (w⁻¹ - 1) • v := by module
  calc
    ‖w⁻¹ • (v + r) - v‖ = ‖w⁻¹ • ((v + r) - v) + (w⁻¹ - 1) • v‖ := by rw [hdecomp]
    _ ≤ ‖w⁻¹ • ((v + r) - v)‖ + ‖(w⁻¹ - 1) • v‖ := norm_add_le _ _
    _ ≤ 2 * ‖r‖ + 2 * ‖r‖ := add_le_add hterm1 hterm2
    _ = 4 * ‖r‖ := by ring
private lemma vectorNorm2_normalized_add_bound {n : ℕ} (v r : Fin n → ℝ) (hv : vectorNorm2 v = 1) (hr : vectorNorm2 r ≤ 1 / 2) : vectorNorm2 (normalized (v + r) - v) ≤ 4 * vectorNorm2 r := by
  have hmap : toEuc (normalized (v + r) - v) = (‖toEuc v + toEuc r‖)⁻¹ • (toEuc v + toEuc r) - toEuc v := by
    unfold normalized
    rw [toEuc_sub, toEuc_smul, ← norm_toEuc, toEuc_add]
  have hv' : ‖toEuc v‖ = 1 := by rw [norm_toEuc, hv]
  have hr' : ‖toEuc r‖ ≤ 1 / 2 := by rw [norm_toEuc]; exact hr
  calc
    vectorNorm2 (normalized (v + r) - v) = ‖toEuc (normalized (v + r) - v)‖ := (norm_toEuc _).symm
    _ = ‖(‖toEuc v + toEuc r‖)⁻¹ • (toEuc v + toEuc r) - toEuc v‖ := by rw [hmap]
    _ ≤ 4 * ‖toEuc r‖ := normalized_add_lipschitz _ _ hv' hr'
    _ = 4 * vectorNorm2 r := by rw [norm_toEuc]
private noncomputable def rho {m : ℕ} (μ : Fin (m + 2) → ℝ) : ℝ := |μ 1| / |μ 0|
private noncomputable def remCoef {m : ℕ} (μ c : Fin (m + 2) → ℝ) (i : Fin (m + 2)) (k : ℕ) : ℝ := (c i / c 0) * (μ i / μ 0) ^ k
private noncomputable def remainder {m : ℕ} (μ c : Fin (m + 2) → ℝ) (b : Module.Basis (Fin (m + 2)) ℝ (Fin (m + 2) → ℝ)) (k : ℕ) : Fin (m + 2) → ℝ := ∑ i ∈ (Finset.univ.erase 0), remCoef μ c i k • b i
private noncomputable def remainderConst {m : ℕ} (c : Fin (m + 2) → ℝ) : ℝ := ∑ i ∈ (Finset.univ.erase 0), |c i / c 0|
/-- The unnormalized `k`-th matrix power applied to the initial vector. -/
noncomputable def rawIterate {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (x₀ : Fin (m + 2) → ℝ) (k : ℕ) : Fin (m + 2) → ℝ := ((Matrix.toLin' A : Module.End ℝ (Fin (m + 2) → ℝ)) ^ k) x₀
/-- The normalized power-form iterate, equivalent to repeated normalized updates when they do not break down. -/
noncomputable def powerVector {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (x₀ : Fin (m + 2) → ℝ) (k : ℕ) : Fin (m + 2) → ℝ := normalized (rawIterate A x₀ k)
private lemma eigen_pow_expansion {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (b : Module.Basis (Fin (m + 2)) ℝ (Fin (m + 2) → ℝ)) (μ c : Fin (m + 2) → ℝ) (x₀ : Fin (m + 2) → ℝ) (hEig : ∀ i, (Matrix.toLin' A) (b i) = μ i • b i) (hx₀ : x₀ = ∑ i, c i • b i) (k : ℕ) : rawIterate A x₀ k = ∑ i, (c i * μ i ^ k) • b i := by
  have heig (i : Fin (m + 2)) : Module.End.HasEigenvector (Matrix.toLin' A) (μ i) (b i) := ⟨Module.End.mem_eigenspace_iff.mpr (hEig i), b.ne_zero i⟩
  rw [rawIterate, hx₀, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [map_smul, (heig i).pow_apply k, smul_smul]
private lemma scaled_expansion {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (b : Module.Basis (Fin (m + 2)) ℝ (Fin (m + 2) → ℝ)) (μ c : Fin (m + 2) → ℝ) (x₀ : Fin (m + 2) → ℝ) (hEig : ∀ i, (Matrix.toLin' A) (b i) = μ i • b i) (hx₀ : x₀ = ∑ i, c i • b i) (hc : c 0 ≠ 0) (hGap : |μ 1| < |μ 0|) (k : ℕ) : (c 0 * μ 0 ^ k)⁻¹ • rawIterate A x₀ k = b 0 + ∑ i ∈ (Finset.univ.erase 0), remCoef μ c i k • b i := by
  have hμ0 : μ 0 ≠ 0 := by intro hzero; rw [hzero, abs_zero] at hGap; exact (not_lt_of_ge (abs_nonneg _)) hGap
  have hcoef (i : Fin (m + 2)) : (c 0 * μ 0 ^ k)⁻¹ * (c i * μ i ^ k) = remCoef μ c i k := by rw [remCoef, div_pow]; field_simp [hc, hμ0]
  rw [eigen_pow_expansion A b μ c x₀ hEig hx₀ k, Finset.smul_sum]
  simp_rw [smul_smul, hcoef]
  symm
  rw [← Finset.add_sum_erase (Finset.univ) (fun i => remCoef μ c i k • b i) (Finset.mem_univ 0)]
  simp [remCoef, hc, hμ0]
private lemma raw_iterate_ne_zero {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (b : Module.Basis (Fin (m + 2)) ℝ (Fin (m + 2) → ℝ)) (μ c : Fin (m + 2) → ℝ) (x₀ : Fin (m + 2) → ℝ) (hEig : ∀ i, (Matrix.toLin' A) (b i) = μ i • b i) (hx₀ : x₀ = ∑ i, c i • b i) (hc : c 0 ≠ 0) (hGap : |μ 1| < |μ 0|) (k : ℕ) : rawIterate A x₀ k ≠ 0 := by
  have hμ0 : μ 0 ≠ 0 := by intro hzero; rw [hzero, abs_zero] at hGap; exact (not_lt_of_ge (abs_nonneg _)) hGap
  have hcoord : (b.repr (rawIterate A x₀ k)) 0 = c 0 * μ 0 ^ k := by rw [eigen_pow_expansion A b μ c x₀ hEig hx₀ k, Module.Basis.repr_sum_self]
  intro hzero
  rw [hzero] at hcoord
  simp only [map_zero, Finsupp.zero_apply] at hcoord
  exact (mul_ne_zero hc (pow_ne_zero k hμ0)) hcoord.symm
private lemma abs_ratio_le_rho {m : ℕ} (μ : Fin (m + 2) → ℝ) (hOrder : ∀ i j, i.val < j.val → |μ j| ≤ |μ i|) (hGap : |μ 1| < |μ 0|) {i : Fin (m + 2)} (hi : i ≠ 0) : |μ i / μ 0| ≤ rho μ := by
  have hden : 0 < |μ 0| := lt_of_le_of_lt (abs_nonneg _) hGap
  have hposIndex : 1 ≤ i.val := by
    have hv : i.val ≠ 0 := by intro hval; apply hi; exact Fin.ext (by simpa using hval)
    omega
  have hmu : |μ i| ≤ |μ 1| := by
    by_cases h1 : i = 1
    · simp [h1]
    · have hindex : 1 < i.val := by
        have hnot : i.val ≠ 1 := by
          intro hv
          apply h1
          exact Fin.ext hv
        omega
      exact hOrder 1 i hindex
  rw [abs_div, rho]
  exact div_le_div_of_nonneg_right hmu hden.le
private lemma remCoef_bound {m : ℕ} (μ c : Fin (m + 2) → ℝ) (hOrder : ∀ i j, i.val < j.val → |μ j| ≤ |μ i|) (hGap : |μ 1| < |μ 0|) {i : Fin (m + 2)} (hi : i ≠ 0) (k : ℕ) : |remCoef μ c i k| ≤ |c i / c 0| * rho μ ^ k := by
  rw [remCoef, abs_mul, abs_pow]
  have hratio : |μ i / μ 0| ≤ rho μ := abs_ratio_le_rho μ hOrder hGap hi
  have hrho : 0 ≤ rho μ := div_nonneg (abs_nonneg _) (abs_nonneg _)
  calc
    |c i / c 0| * |μ i / μ 0| ^ k ≤ |c i / c 0| * rho μ ^ k := by gcongr
    _ = |c i / c 0| * rho μ ^ k := rfl
private lemma remainder_bound {m : ℕ} (μ c : Fin (m + 2) → ℝ) (b : Module.Basis (Fin (m + 2)) ℝ (Fin (m + 2) → ℝ)) (hUnit : ∀ i, vectorNorm2 (b i) = 1) (hOrder : ∀ i j, i.val < j.val → |μ j| ≤ |μ i|) (hGap : |μ 1| < |μ 0|) (k : ℕ) : vectorNorm2 (remainder μ c b k) ≤ remainderConst c * rho μ ^ k := by
  let s := Finset.univ.erase (0 : Fin (m + 2))
  calc
    vectorNorm2 (remainder μ c b k) ≤ ∑ i ∈ s, |remCoef μ c i k| := by
      apply vectorNorm2_sum_smul_le s (fun i => remCoef μ c i k) b
      intro i hi
      exact hUnit i
    _ ≤ ∑ i ∈ s, (|c i / c 0| * rho μ ^ k) := by
      apply Finset.sum_le_sum
      intro i hi
      have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
      exact remCoef_bound μ c hOrder hGap hne k
    _ = remainderConst c * rho μ ^ k := by rw [← Finset.sum_mul]; simp [remainderConst, s]

private lemma vectorNorm2_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ vectorNorm2 x := by unfold vectorNorm2; positivity
private theorem directional_bigO {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (b : Module.Basis (Fin (m + 2)) ℝ (Fin (m + 2) → ℝ)) (μ c : Fin (m + 2) → ℝ) (x₀ : Fin (m + 2) → ℝ) (hEig : ∀ i, (Matrix.toLin' A) (b i) = μ i • b i) (hx₀ : x₀ = ∑ i, c i • b i) (hc : c 0 ≠ 0) (hUnit : ∀ i, vectorNorm2 (b i) = 1) (hOrder : ∀ i j, i.val < j.val → |μ j| ≤ |μ i|) (hGap : |μ 1| < |μ 0|) : (fun k : ℕ => vectorNorm2 (Real.sign (c 0 * μ 0 ^ k) • powerVector A x₀ k - b 0)) =O[Filter.atTop] (fun k : ℕ => rho μ ^ k) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4 * remainderConst c, ?_⟩
  have hden : 0 < |μ 0| := lt_of_le_of_lt (abs_nonneg _) hGap
  have hμ0 : μ 0 ≠ 0 := by
    intro hzero
    have hz : |μ 0| = 0 := by simp [hzero]
    rw [hz] at hden
    exact (lt_irrefl 0) hden
  have hrho0 : 0 ≤ rho μ := div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hrho1 : rho μ < 1 := by rw [rho, div_lt_one hden]; exact hGap
  have hpow : Filter.Tendsto (fun k : ℕ => rho μ ^ k) Filter.atTop (nhds 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hrho0 hrho1
  have hCpow : Filter.Tendsto (fun k : ℕ => remainderConst c * rho μ ^ k) Filter.atTop (nhds 0) := by simpa using tendsto_const_nhds.mul hpow
  have hsmall : ∀ᶠ k : ℕ in Filter.atTop, remainderConst c * rho μ ^ k < 1 / 2 := hCpow.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hsmall] with k hk
  let d : ℝ := c 0 * μ 0 ^ k
  have hd : d ≠ 0 := mul_ne_zero hc (pow_ne_zero k hμ0)
  have hraw : rawIterate A x₀ k ≠ 0 := raw_iterate_ne_zero A b μ c x₀ hEig hx₀ hc hGap k
  have hscaled : Real.sign d • powerVector A x₀ k = normalized (b 0 + remainder μ c b k) := by
    calc
      Real.sign d • powerVector A x₀ k = normalized (d⁻¹ • rawIterate A x₀ k) := (normalized_scale hraw hd).symm
      _ = normalized (b 0 + remainder μ c b k) := by rw [scaled_expansion A b μ c x₀ hEig hx₀ hc hGap k]; rfl
  have hbound : vectorNorm2 (remainder μ c b k) ≤ remainderConst c * rho μ ^ k := remainder_bound μ c b hUnit hOrder hGap k
  have hrem : vectorNorm2 (remainder μ c b k) ≤ 1 / 2 := hbound.trans (le_of_lt hk)
  have herr : vectorNorm2 (Real.sign d • powerVector A x₀ k - b 0) ≤ 4 * vectorNorm2 (remainder μ c b k) := by
    rw [hscaled]
    exact vectorNorm2_normalized_add_bound (b 0) (remainder μ c b k) (hUnit 0) hrem
  have hnerr : 0 ≤ vectorNorm2 (Real.sign d • powerVector A x₀ k - b 0) := vectorNorm2_nonneg _
  calc
    ‖vectorNorm2 (Real.sign (c 0 * μ 0 ^ k) • powerVector A x₀ k - b 0)‖ = vectorNorm2 (Real.sign d • powerVector A x₀ k - b 0) := by
      rw [Real.norm_eq_abs, abs_of_nonneg hnerr]
    _ ≤ 4 * vectorNorm2 (remainder μ c b k) := herr
    _ ≤ 4 * (remainderConst c * rho μ ^ k) := mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = (4 * remainderConst c) * ‖rho μ ^ k‖ := by rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hrho0 k)]; ring
private theorem power_abs_eigenvalue_le_second {m : ℕ} (μ : Fin (m + 2) → ℝ)
    (hOrder : ∀ i j, i.val < j.val → |μ j| ≤ |μ i|)
    {i : Fin (m + 2)} (hi : i ≠ 0) : |μ i| ≤ |μ 1| := by
  have hposIndex : 1 ≤ i.val := by
    have hv : i.val ≠ 0 := by intro hval; apply hi; exact Fin.ext (by simpa using hval)
    omega
  have hmu : |μ i| ≤ |μ 1| := by
    by_cases h1 : i = 1
    · simp [h1]
    · have hindex : 1 < i.val := by
        have hnot : i.val ≠ 1 := by intro hv; apply h1; exact Fin.ext hv
        omega
      exact hOrder 1 i hindex
  exact hmu

private theorem power_leading_eigenvector_orthogonal {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (hSymm : A.transpose = A)
    (b : Module.Basis (Fin (m + 2)) ℝ (Fin (m + 2) → ℝ)) (μ : Fin (m + 2) → ℝ)
    (hEig : ∀ i, (Matrix.toLin' A) (b i) = μ i • b i)
    (hOrder : ∀ i j, i.val < j.val → |μ j| ≤ |μ i|) (hGap : |μ 1| < |μ 0|)
    {i : Fin (m + 2)} (hi : i ≠ 0) : dotProduct (b 0) (b i) = 0 := by
  have hASymm : A.IsSymm := by
    change A.transpose = A
    exact hSymm
  have hAbsLt : |μ i| < |μ 0| := (power_abs_eigenvalue_le_second μ hOrder hi).trans_lt hGap
  have hMuNe : μ i ≠ μ 0 := by
    intro heq
    have habs := congrArg abs heq
    linarith
  have hEigMul (j : Fin (m + 2)) : Matrix.mulVec A (b j) = μ j • b j := by
    simpa only [Matrix.toLin'_apply] using hEig j
  have hcomm := hASymm.dotProduct_mulVec_comm (x := b 0) (y := b i)
  have hscalar : μ i * dotProduct (b 0) (b i) = μ 0 * dotProduct (b 0) (b i) := by
    calc
      μ i * dotProduct (b 0) (b i) = dotProduct (b 0) (Matrix.mulVec A (b i)) := by
        rw [hEigMul i, dotProduct_smul, smul_eq_mul]
      _ = dotProduct (b i) (Matrix.mulVec A (b 0)) := hcomm
      _ = μ 0 * dotProduct (b i) (b 0) := by rw [hEigMul 0, dotProduct_smul, smul_eq_mul]
      _ = μ 0 * dotProduct (b 0) (b i) := by rw [dotProduct_comm]
  have hmul : (μ i - μ 0) * dotProduct (b 0) (b i) = 0 := by nlinarith [hscalar]
  rcases mul_eq_zero.mp hmul with hcoef | hdot
  · exact False.elim (hMuNe (sub_eq_zero.mp hcoef))
  · exact hdot

private theorem power_remainder_leading_orthogonal {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (hSymm : A.transpose = A)
    (b : Module.Basis (Fin (m + 2)) ℝ (Fin (m + 2) → ℝ)) (μ c : Fin (m + 2) → ℝ)
    (hEig : ∀ i, (Matrix.toLin' A) (b i) = μ i • b i)
    (hOrder : ∀ i j, i.val < j.val → |μ j| ≤ |μ i|) (hGap : |μ 1| < |μ 0|) (k : ℕ) :
    dotProduct (b 0) (remainder μ c b k) = 0 := by
  unfold remainder
  rw [dotProduct_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hie : i ≠ 0 := (Finset.mem_erase.mp hi).1
  rw [dotProduct_smul, power_leading_eigenvector_orthogonal A hSymm b μ hEig hOrder hGap hie]
  simp

private theorem powerA_remainder_leading_orthogonal {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (hSymm : A.transpose = A)
    (b : Module.Basis (Fin (m + 2)) ℝ (Fin (m + 2) → ℝ)) (μ c : Fin (m + 2) → ℝ)
    (hEig : ∀ i, (Matrix.toLin' A) (b i) = μ i • b i)
    (hOrder : ∀ i j, i.val < j.val → |μ j| ≤ |μ i|) (hGap : |μ 1| < |μ 0|) (k : ℕ) :
    dotProduct (b 0) (Matrix.mulVec A (remainder μ c b k)) = 0 := by
  unfold remainder
  rw [Matrix.mulVec_sum, dotProduct_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hie : i ≠ 0 := (Finset.mem_erase.mp hi).1
  have hEigMul (j : Fin (m + 2)) : Matrix.mulVec A (b j) = μ j • b j := by
    simpa only [Matrix.toLin'_apply] using hEig j
  simp [Matrix.mulVec_smul, hEigMul i, dotProduct_smul,
    power_leading_eigenvector_orthogonal A hSymm b μ hEig hOrder hGap hie]
private theorem normalized_norm_one {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    vectorNorm2 (normalized x) = 1 := by
  have hr : 0 < vectorNorm2 x := powerVectorNorm2_pos hx
  unfold normalized
  rw [powerVectorNorm2_smul, abs_of_pos (inv_pos.mpr hr)]
  exact inv_mul_cancel₀ hr.ne'

private theorem powerVector_ne_zero {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (x₀ : Fin (m + 2) → ℝ) (k : ℕ) (hraw : rawIterate A x₀ k ≠ 0) :
    powerVector A x₀ k ≠ 0 := by
  have hr : 0 < vectorNorm2 (rawIterate A x₀ k) := powerVectorNorm2_pos hraw
  unfold powerVector normalized
  intro hz
  rcases smul_eq_zero.mp hz with hinv | hzero
  · exact (inv_ne_zero hr.ne') hinv
  · exact hraw hzero

/-- Spectral data with a nonzero leading coefficient prevents power-iteration breakdown. -/
theorem powerVector_ne_zero_of_spectral_data {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (b : Module.Basis (Fin (m + 2)) ℝ (Fin (m + 2) → ℝ)) (μ c : Fin (m + 2) → ℝ)
    (x₀ : Fin (m + 2) → ℝ)
    (hEig : ∀ i, (Matrix.toLin' A) (b i) = μ i • b i)
    (hx₀ : x₀ = ∑ i, c i • b i) (hc : c 0 ≠ 0)
    (hGap : |μ 1| < |μ 0|) (k : ℕ) : powerVector A x₀ k ≠ 0 := by
  exact powerVector_ne_zero A x₀ k (raw_iterate_ne_zero A b μ c x₀ hEig hx₀ hc hGap k)

private theorem rayleighQuotient_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (hx : x ≠ 0) (c : ℝ) (hc : c ≠ 0) :
    rayleighQuotient A (c • x) (by
      intro hzero
      rcases smul_eq_zero.mp hzero with hc0 | hx0
      · exact hc hc0
      · exact hx hx0) = rayleighQuotient A x hx := by
  have hden : dotProduct x x ≠ 0 := by
    rw [← powerVectorNorm2_sq]
    exact pow_ne_zero 2 (ne_of_gt (powerVectorNorm2_pos hx))
  unfold rayleighQuotient
  simp_rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  field_simp [hc, hden]
private theorem power_rayleigh_quotient_sub {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (hSymm : A.transpose = A)
    (b : Module.Basis (Fin (m + 2)) ℝ (Fin (m + 2) → ℝ)) (μ c : Fin (m + 2) → ℝ)
    (hEig : ∀ i, (Matrix.toLin' A) (b i) = μ i • b i)
    (hUnit : ∀ i, vectorNorm2 (b i) = 1)
    (hOrder : ∀ i j, i.val < j.val → |μ j| ≤ |μ i|) (hGap : |μ 1| < |μ 0|)
    (k : ℕ) (hw : b 0 + remainder μ c b k ≠ 0) :
    rayleighQuotient A (b 0 + remainder μ c b k) hw - μ 0 =
      (dotProduct (remainder μ c b k) (Matrix.mulVec A (remainder μ c b k)) -
        μ 0 * dotProduct (remainder μ c b k) (remainder μ c b k)) /
        (1 + dotProduct (remainder μ c b k) (remainder μ c b k)) := by
  have hEigMul (i : Fin (m + 2)) : Matrix.mulVec A (b i) = μ i • b i := by
    simpa only [Matrix.toLin'_apply] using hEig i
  have hbase : dotProduct (b 0) (b 0) = 1 := by
    calc
      dotProduct (b 0) (b 0) = vectorNorm2 (b 0) ^ 2 := (powerVectorNorm2_sq _).symm
      _ = 1 := by rw [hUnit 0]; norm_num
  have hperp : dotProduct (b 0) (remainder μ c b k) = 0 :=
    power_remainder_leading_orthogonal A hSymm b μ c hEig hOrder hGap k
  have hperp' : dotProduct (remainder μ c b k) (b 0) = 0 := by
    rw [dotProduct_comm, hperp]
  have hperpA : dotProduct (b 0) (Matrix.mulVec A (remainder μ c b k)) = 0 :=
    powerA_remainder_leading_orthogonal A hSymm b μ c hEig hOrder hGap k
  have h11 : dotProduct (b 0) (Matrix.mulVec A (b 0)) = μ 0 := by
    calc
      dotProduct (b 0) (Matrix.mulVec A (b 0)) = dotProduct (b 0) (μ 0 • b 0) := by rw [hEigMul 0]
      _ = μ 0 * dotProduct (b 0) (b 0) := by rw [dotProduct_smul, smul_eq_mul]
      _ = μ 0 := by rw [hbase]; ring
  have h21 : dotProduct (remainder μ c b k) (Matrix.mulVec A (b 0)) = 0 := by
    calc
      dotProduct (remainder μ c b k) (Matrix.mulVec A (b 0)) =
          dotProduct (remainder μ c b k) (μ 0 • b 0) := by rw [hEigMul 0]
      _ = μ 0 * dotProduct (remainder μ c b k) (b 0) := by rw [dotProduct_smul, smul_eq_mul]
      _ = 0 := by rw [hperp']; ring
  have hNum : dotProduct (b 0 + remainder μ c b k)
      (Matrix.mulVec A (b 0 + remainder μ c b k)) =
      μ 0 + dotProduct (remainder μ c b k) (Matrix.mulVec A (remainder μ c b k)) := by
    rw [Matrix.mulVec_add]
    simp only [dotProduct_add, add_dotProduct]
    rw [h11, hperpA, h21]
    simp
  have hDen : dotProduct (b 0 + remainder μ c b k) (b 0 + remainder μ c b k) =
      1 + dotProduct (remainder μ c b k) (remainder μ c b k) := by
    simp only [dotProduct_add, add_dotProduct, hbase, hperp, hperp', zero_add, add_zero]
  have hrr : 0 ≤ dotProduct (remainder μ c b k) (remainder μ c b k) := by
    rw [← powerVectorNorm2_sq]
    positivity
  have hdenpos : 0 < 1 + dotProduct (remainder μ c b k) (remainder μ c b k) := by linarith
  unfold rayleighQuotient
  rw [hNum, hDen]
  field_simp [ne_of_gt hdenpos]
  ring

private theorem power_rayleigh_error_abs_bound {m : ℕ}
    (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (hSymm : A.transpose = A)
    (b : Module.Basis (Fin (m + 2)) ℝ (Fin (m + 2) → ℝ)) (μ c : Fin (m + 2) → ℝ)
    (hEig : ∀ i, (Matrix.toLin' A) (b i) = μ i • b i)
    (hUnit : ∀ i, vectorNorm2 (b i) = 1)
    (hOrder : ∀ i j, i.val < j.val → |μ j| ≤ |μ i|) (hGap : |μ 1| < |μ 0|)
    (k : ℕ) (hw : b 0 + remainder μ c b k ≠ 0) :
    |rayleighQuotient A (b 0 + remainder μ c b k) hw - μ 0| ≤
      (‖A‖ + |μ 0|) * dotProduct (remainder μ c b k) (remainder μ c b k) := by
  rw [power_rayleigh_quotient_sub A hSymm b μ c hEig hUnit hOrder hGap k hw]
  have hr : 0 ≤ dotProduct (remainder μ c b k) (remainder μ c b k) := by
    rw [← powerVectorNorm2_sq]
    positivity
  have hN : |dotProduct (remainder μ c b k) (Matrix.mulVec A (remainder μ c b k)) -
      μ 0 * dotProduct (remainder μ c b k) (remainder μ c b k)| ≤
      (‖A‖ + |μ 0|) * dotProduct (remainder μ c b k) (remainder μ c b k) := by
    have hA := powerDotProduct_mulVec_l2_abs_bound A (remainder μ c b k)
    have hμ : |μ 0 * dotProduct (remainder μ c b k) (remainder μ c b k)| =
        |μ 0| * dotProduct (remainder μ c b k) (remainder μ c b k) := by rw [abs_mul, abs_of_nonneg hr]
    calc
      |dotProduct (remainder μ c b k) (Matrix.mulVec A (remainder μ c b k)) -
          μ 0 * dotProduct (remainder μ c b k) (remainder μ c b k)| ≤
          |dotProduct (remainder μ c b k) (Matrix.mulVec A (remainder μ c b k))| +
            |μ 0 * dotProduct (remainder μ c b k) (remainder μ c b k)| := abs_sub _ _
      _ ≤ ‖A‖ * dotProduct (remainder μ c b k) (remainder μ c b k) +
            |μ 0| * dotProduct (remainder μ c b k) (remainder μ c b k) := add_le_add hA (le_of_eq hμ)
      _ = (‖A‖ + |μ 0|) * dotProduct (remainder μ c b k) (remainder μ c b k) := by ring
  have hC : 0 ≤ ‖A‖ + |μ 0| := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hdenpos : 0 < 1 + dotProduct (remainder μ c b k) (remainder μ c b k) := by linarith
  have hden : 1 ≤ 1 + dotProduct (remainder μ c b k) (remainder μ c b k) := by linarith
  calc
    |(dotProduct (remainder μ c b k) (Matrix.mulVec A (remainder μ c b k)) -
        μ 0 * dotProduct (remainder μ c b k) (remainder μ c b k)) /
        (1 + dotProduct (remainder μ c b k) (remainder μ c b k))| =
        |dotProduct (remainder μ c b k) (Matrix.mulVec A (remainder μ c b k)) -
          μ 0 * dotProduct (remainder μ c b k) (remainder μ c b k)| /
          (1 + dotProduct (remainder μ c b k) (remainder μ c b k)) := by
            rw [abs_div, abs_of_pos hdenpos]
    _ ≤ ((‖A‖ + |μ 0|) * dotProduct (remainder μ c b k) (remainder μ c b k)) /
        (1 + dotProduct (remainder μ c b k) (remainder μ c b k)) :=
          div_le_div_of_nonneg_right hN (le_of_lt hdenpos)
    _ ≤ (‖A‖ + |μ 0|) * dotProduct (remainder μ c b k) (remainder μ c b k) :=
          div_le_self (mul_nonneg hC hr) hden
private theorem power_rayleigh_bigO {m : ℕ} (A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ)
    (hSymm : A.transpose = A)
    (b : Module.Basis (Fin (m + 2)) ℝ (Fin (m + 2) → ℝ)) (μ c : Fin (m + 2) → ℝ)
    (x₀ : Fin (m + 2) → ℝ)
    (hEig : ∀ i, (Matrix.toLin' A) (b i) = μ i • b i)
    (hx₀ : x₀ = ∑ i, c i • b i) (hc : c 0 ≠ 0)
    (hUnit : ∀ i, vectorNorm2 (b i) = 1)
    (hOrder : ∀ i j, i.val < j.val → |μ j| ≤ |μ i|)
    (hGap : |μ 1| < |μ 0|) :
    (fun k => |rayleighQuotient A (powerVector A x₀ k)
      (powerVector_ne_zero A x₀ k (raw_iterate_ne_zero A b μ c x₀ hEig hx₀ hc hGap k)) - μ 0|) =O[Filter.atTop]
      (fun k => (μ 1 / μ 0) ^ (2 * k)) := by
  have hμ0 : μ 0 ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hGap
    exact (not_lt_of_ge (abs_nonneg _)) hGap
  have hC : 0 ≤ remainderConst c := by
    unfold remainderConst
    apply Finset.sum_nonneg
    intro i hi
    exact abs_nonneg _
  have hρ : 0 ≤ rho μ := by
    unfold rho
    exact div_nonneg (abs_nonneg _) (abs_nonneg _)
  have hRemainderSq : ∀ k, dotProduct (remainder μ c b k) (remainder μ c b k) ≤
      (remainderConst c) ^ 2 * rho μ ^ (2 * k) := by
    intro k
    have hNorm := remainder_bound μ c b hUnit hOrder hGap k
    have hleft : 0 ≤ vectorNorm2 (remainder μ c b k) := vectorNorm2_nonneg _
    have hright : 0 ≤ remainderConst c * rho μ ^ k := mul_nonneg hC (pow_nonneg hρ _)
    have hsquare : vectorNorm2 (remainder μ c b k) ^ 2 ≤ (remainderConst c * rho μ ^ k) ^ 2 :=
      (sq_le_sq₀ hleft hright).2 hNorm
    calc
      dotProduct (remainder μ c b k) (remainder μ c b k) =
          vectorNorm2 (remainder μ c b k) ^ 2 := (powerVectorNorm2_sq _).symm
      _ ≤ (remainderConst c * rho μ ^ k) ^ 2 := hsquare
      _ = (remainderConst c) ^ 2 * rho μ ^ (2 * k) := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]
  have hK : 0 ≤ ‖A‖ + |μ 0| := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hPoint : ∀ k, |rayleighQuotient A (powerVector A x₀ k)
      (powerVector_ne_zero A x₀ k (raw_iterate_ne_zero A b μ c x₀ hEig hx₀ hc hGap k)) - μ 0| ≤
      ((‖A‖ + |μ 0|) * (remainderConst c) ^ 2) * (μ 1 / μ 0) ^ (2 * k) := by
    intro k
    let d : ℝ := c 0 * μ 0 ^ k
    have hd : d ≠ 0 := by dsimp [d]; exact mul_ne_zero hc (pow_ne_zero k hμ0)
    have hraw : rawIterate A x₀ k ≠ 0 := raw_iterate_ne_zero A b μ c x₀ hEig hx₀ hc hGap k
    have hscaled : d⁻¹ • rawIterate A x₀ k = b 0 + remainder μ c b k := by
      simpa [d, remainder] using scaled_expansion A b μ c x₀ hEig hx₀ hc hGap k
    have hw : b 0 + remainder μ c b k ≠ 0 := by
      intro hz
      have hzero : d⁻¹ • rawIterate A x₀ k = 0 := by simpa [hz] using hscaled
      rcases smul_eq_zero.mp hzero with hcoef | hvec
      · exact (inv_ne_zero (mul_ne_zero hc (pow_ne_zero k hμ0))) hcoef
      · exact hraw hvec
    have hscale : b 0 + remainder μ c b k =
        (vectorNorm2 (b 0 + remainder μ c b k) * Real.sign d) • powerVector A x₀ k := by
      have hnormal : normalized (b 0 + remainder μ c b k) = Real.sign d • powerVector A x₀ k := by
        calc
          normalized (b 0 + remainder μ c b k) = normalized (d⁻¹ • rawIterate A x₀ k) :=
            congrArg normalized hscaled.symm
          _ = Real.sign d • normalized (rawIterate A x₀ k) := normalized_scale hraw hd
          _ = Real.sign d • powerVector A x₀ k := rfl
      have hnormpos : 0 < vectorNorm2 (b 0 + remainder μ c b k) := vectorNorm2_pos hw
      have hnormInv : vectorNorm2 (b 0 + remainder μ c b k) •
          normalized (b 0 + remainder μ c b k) = b 0 + remainder μ c b k := by
        change vectorNorm2 (b 0 + remainder μ c b k) •
          (vectorNorm2 (b 0 + remainder μ c b k))⁻¹ • (b 0 + remainder μ c b k) = _
        rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hnormpos), one_smul]
      calc
        b 0 + remainder μ c b k = vectorNorm2 (b 0 + remainder μ c b k) •
            normalized (b 0 + remainder μ c b k) := hnormInv.symm
        _ = vectorNorm2 (b 0 + remainder μ c b k) • (Real.sign d • powerVector A x₀ k) := by rw [hnormal]
        _ = (vectorNorm2 (b 0 + remainder μ c b k) * Real.sign d) • powerVector A x₀ k := by rw [smul_smul]
    have hscaleNe : vectorNorm2 (b 0 + remainder μ c b k) * Real.sign d ≠ 0 := by
      apply mul_ne_zero (ne_of_gt (vectorNorm2_pos hw))
      intro hs
      exact hd (Real.sign_eq_zero_iff.mp hs)
    have hpower : powerVector A x₀ k ≠ 0 := powerVector_ne_zero A x₀ k hraw
    have hq : rayleighQuotient A (b 0 + remainder μ c b k) hw =
        rayleighQuotient A (powerVector A x₀ k) hpower := by
      unfold rayleighQuotient
      rw [hscale]
      have hs := rayleighQuotient_smul A (powerVector A x₀ k) hpower
        (vectorNorm2 (b 0 + remainder μ c b k) * Real.sign d) hscaleNe
      simpa only [rayleighQuotient] using hs
    have hErr := power_rayleigh_error_abs_bound A hSymm b μ c hEig hUnit hOrder hGap k hw
    have hDot := hRemainderSq k
    have hBound : |rayleighQuotient A (powerVector A x₀ k) hpower - μ 0| ≤
        ((‖A‖ + |μ 0|) * (remainderConst c) ^ 2) * rho μ ^ (2 * k) := by
      rw [← hq]
      calc
        |rayleighQuotient A (b 0 + remainder μ c b k) hw - μ 0| ≤
            (‖A‖ + |μ 0|) * dotProduct (remainder μ c b k) (remainder μ c b k) := hErr
        _ ≤ (‖A‖ + |μ 0|) * ((remainderConst c) ^ 2 * rho μ ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left hDot hK
        _ = ((‖A‖ + |μ 0|) * (remainderConst c) ^ 2) * rho μ ^ (2 * k) := by ring
    have hRate : rho μ ^ (2 * k) = (μ 1 / μ 0) ^ (2 * k) := by
      have hrho : rho μ = |μ 1 / μ 0| := by simp [rho, abs_div]
      have hnonneg : 0 ≤ (μ 1 / μ 0) ^ (2 * k) := by
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg (μ 1 / μ 0)) k
      calc
        rho μ ^ (2 * k) = |μ 1 / μ 0| ^ (2 * k) := by rw [hrho]
        _ = |(μ 1 / μ 0) ^ (2 * k)| := by rw [← abs_pow]
        _ = (μ 1 / μ 0) ^ (2 * k) := abs_of_nonneg hnonneg
    have hBound' : |rayleighQuotient A (powerVector A x₀ k)
        (powerVector_ne_zero A x₀ k (raw_iterate_ne_zero A b μ c x₀ hEig hx₀ hc hGap k)) - μ 0| ≤
        ((‖A‖ + |μ 0|) * (remainderConst c) ^ 2) * (μ 1 / μ 0) ^ (2 * k) := by
      simpa [hRate] using hBound
    exact hBound'
  rw [Asymptotics.isBigO_iff]
  refine ⟨(‖A‖ + |μ 0|) * (remainderConst c) ^ 2, Filter.Eventually.of_forall ?_⟩
  intro k
  have hqnonneg : 0 ≤ (μ 1 / μ 0) ^ (2 * k) := by
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg (μ 1 / μ 0)) k
  simpa only [Real.norm_eq_abs, abs_abs, abs_of_nonneg hqnonneg] using hPoint k

/-- The directional and squared Rayleigh-quotient rates of power iteration. -/
@[book_ref "na-prop-power-conv"]
theorem power_iteration_convergence_rate {m : ℕ} {A : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ}
    {b : Module.Basis (Fin (m + 2)) ℝ (Fin (m + 2) → ℝ)} {μ c : Fin (m + 2) → ℝ}
    {x₀ : Fin (m + 2) → ℝ}
    (hEig : ∀ i, (Matrix.toLin' A) (b i) = μ i • b i)
    (hx₀ : x₀ = ∑ i, c i • b i) (hc : c 0 ≠ 0)
    (hUnit : ∀ i, vectorNorm2 (b i) = 1)
    (hOrder : ∀ i j, i.val < j.val → |μ j| ≤ |μ i|)
    (hGap : |μ 1| < |μ 0|) :
    (fun k : ℕ => vectorNorm2 (Real.sign (c 0 * μ 0 ^ k) • powerVector A x₀ k - b 0)) =O[Filter.atTop]
        (fun k => (|μ 1| / |μ 0|) ^ k) ∧
      (A.transpose = A →
        (fun k => |rayleighQuotient A (powerVector A x₀ k)
          (powerVector_ne_zero_of_spectral_data A b μ c x₀ hEig hx₀ hc hGap k) - μ 0|) =O[Filter.atTop]
          (fun k => (μ 1 / μ 0) ^ (2 * k))) := by
  constructor
  · simpa [rho] using directional_bigO A b μ c x₀ hEig hx₀ hc hUnit hOrder hGap
  · intro hSymm
    exact power_rayleigh_bigO A hSymm b μ c x₀ hEig hx₀ hc hUnit hOrder hGap

/-!
## Formalization boundaries

The declarations above formalize definitions, exact step identities, finite examples, and the full Bauer--Fike
and normal-matrix perturbation theorems for complex matrices with the induced Euclidean 2-operator norm.
Remaining omissions and formalization boundaries include:
* `na-prop-power-conv` is tagged on `power_iteration_convergence_rate`: the general unit-eigenbasis directional rate and, under symmetry, the squared Rayleigh rate are both proved. The Rayleigh argument uses only leading-vector orthogonality, not pairwise orthogonality of the remaining eigenvectors.
* `na-thm-cg-convergence` is now tagged on `cg_energy_norm_convergence`. `IsCGIterate` packages the energy-minimizing property; the theorem supplies attained minimum/maximum eigenvalues and proves the Chebyshev rate, including the κ=1 and m=0 cases, via the shifted polynomial, Krylov trial reduction, and Hermitian energy estimate.
* `na-ex-7-2`: GMRES termination through a minimal polynomial and Cayley--Hamilton is omitted.

Some tagged blocks are represented only in part: the QR module records the Hessenberg/tridiagonal
predicates and one-step identities but not Householder reduction or deflation; CSR stores the
three arrays but does not formalize asymptotic costs or fill-in; Arnoldi records its relation but
not the Gram--Schmidt construction or Lanczos recurrence; and the Krylov update data does not
formalize orthogonality and complexity estimates. The two spectral examples prove exact roots but
not perturbation 2-norm bounds; the power hand example records unnormalized powers and quotient
values, and the QR hand example records the factorization/update but not trace/determinant invariance.
-/

end

end NumericalAnalysis.SpectralAndKrylovMethods

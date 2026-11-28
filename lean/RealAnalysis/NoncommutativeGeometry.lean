module

public import Mathlib
public meta import WebMeta

@[expose] public section

/-!
# Finite and algebraic models for noncommutative geometry

The operator models use finite matrices or finite-dimensional spaces. The algebraic
range equivalence needs no finiteness; the Hochschild identities are pointwise low-degree formulas.
These models do not assert the bundle, smooth manifold, or infinite-dimensional index theorems.
-/

namespace RealAnalysis.NoncommutativeGeometry

open Matrix

noncomputable section

section Projections

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The two factors restrict to inverse linear maps between the idempotent images. -/
def idempotentRangeEquiv {p : V →ₗ[K] V} {q : W →ₗ[K] W}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (v : V →ₗ[K] W) (w : W →ₗ[K] V)
    (hP : w.comp v = p) (hQ : v.comp w = q) : p.range ≃ₗ[K] q.range where
  toLinearMap := (v.comp p.range.subtype).codRestrict q.range fun x => by
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp x.property
    refine LinearMap.mem_range.mpr ⟨v y, ?_⟩
    change q (v y) = v (x : V)
    rw [← hy, ← hP, ← hQ]
    rfl
  invFun x := ⟨w x, by
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp x.property
    refine LinearMap.mem_range.mpr ⟨w y, ?_⟩
    rw [← hy, ← hP, ← hQ]
    rfl⟩
  left_inv x := by
    apply Subtype.ext
    change (w.comp v) (x : V) = x
    rw [hP]
    exact (LinearMap.IsIdempotentElem.mem_range_iff hp).mp x.property
  right_inv x := by
    apply Subtype.ext
    change (v.comp w) (x : W) = x
    rw [hQ]
    exact (LinearMap.IsIdempotentElem.mem_range_iff hq).mp x.property

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Matrix multiplication transports idempotency to the corresponding linear map. -/
theorem matrix_mulVecLin_isIdempotent (p : Matrix n n ℂ) (hp : IsIdempotentElem p) :
    IsIdempotentElem p.mulVecLin := by
  change p.mulVecLin * p.mulVecLin = p.mulVecLin
  rw [Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul, show p * p = p from hp]

/-- A finite matrix partial isometry restricts to a linear equivalence of the two ranges. -/
@[book_ref "p6-ncg-op-def-kzero"]
def matrixProjectionRangeEquiv (v : Matrix m n ℂ) {p : Matrix n n ℂ} {q : Matrix m m ℂ}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hP : vᴴ * v = p) (hQ : v * vᴴ = q) :
    p.mulVecLin.range ≃ₗ[ℂ] q.mulVecLin.range :=
  idempotentRangeEquiv (matrix_mulVecLin_isIdempotent p hp) (matrix_mulVecLin_isIdempotent q hq)
    v.mulVecLin vᴴ.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, hP]) (by rw [← Matrix.mulVecLin_mul, hQ])

/-- The partial-isometry equivalence preserves rank, including between different matrix sizes. -/
@[book_ref "p6-ncg-op-def-kzero"]
theorem matrixProjection_rank_eq (v : Matrix m n ℂ) {p : Matrix n n ℂ} {q : Matrix m m ℂ}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hP : vᴴ * v = p) (hQ : v * vᴴ = q) :
    p.rank = q.rank :=
  (matrixProjectionRangeEquiv v hp hq hP hQ).finrank_eq

/-- Over a point, an idempotent splits the finite free module into its image and kernel. -/
@[book_ref "p6-ncg-op-thm-serre-swan"]
def matrixIdempotentRangeKerEquiv (p : Matrix n n ℂ) (hp : IsIdempotentElem p) :
    (p.mulVecLin.range × p.mulVecLin.ker) ≃ₗ[ℂ] (n → ℂ) :=
  Submodule.prodEquivOfIsCompl _ _
    (LinearMap.IsIdempotentElem.isCompl (matrix_mulVecLin_isIdempotent p hp))

/-- The ordinary matrix trace of a finite idempotent is the dimension of its image. -/
@[book_ref "p6-ncg-op-thm-serre-swan"]
theorem matrixIdempotent_trace_eq_finrank (p : Matrix n n ℂ) (hp : IsIdempotentElem p) :
    p.trace = (p.rank : ℂ) := by
  classical
  have h := (LinearMap.isProj_range_iff_isIdempotentElem _).mpr (matrix_mulVecLin_isIdempotent p hp)
  simpa only [Matrix.rank, ← Matrix.toLin'_apply' p, Matrix.trace_toLin'_eq] using h.trace

/-- The degree-zero matrix trace is invariant under the finite projection equivalence.
The trace is not divided by the ambient dimension, which can differ across the two sides. -/
@[book_ref "p6-ncg-ci-thm-chern-pairing"]
theorem matrixProjection_trace_eq (v : Matrix m n ℂ) {p : Matrix n n ℂ} {q : Matrix m m ℂ}
    (hP : vᴴ * v = p) (hQ : v * vᴴ = q) : p.trace = q.trace := by
  rw [← hP, ← hQ, Matrix.trace_mul_comm]

end Projections

section TwoPointMetric

open scoped Matrix.Norms.L2Operator

/-- On two points, the Dirac operator has off-diagonal entries `1 / r`. -/
def twoPointDirac (r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, (r⁻¹ : ℂ); (r⁻¹ : ℂ), 0]

/-- The Dirac commutator with the diagonal action of a real function on the two points. -/
def twoPointCommutator (r : ℝ) (f : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let a := Matrix.diagonal (fun i => (f i : ℂ))
  twoPointDirac r * a - a * twoPointDirac r

private def quarterTurn : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

private theorem norm_quarterTurn : ‖quarterTurn‖ = 1 := by
  have h : quarterTurnᴴ * quarterTurn = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [quarterTurn, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hnorm := Matrix.l2_opNorm_conjTranspose_mul_self quarterTurn
  rw [h, norm_one] at hnorm
  nlinarith [norm_nonneg quarterTurn]

/-- The commutator seminorm is the absolute difference divided by the point spacing. -/
@[book_ref "p6-ncg-op-thm-distance"]
theorem norm_twoPointCommutator (r : ℝ) (hr : 0 < r) (f : Fin 2 → ℝ) :
    ‖twoPointCommutator r f‖ = |f 0 - f 1| / r := by
  have h : twoPointCommutator r f = ((r : ℂ)⁻¹ * ((f 0 : ℂ) - f 1)) • quarterTurn := by
    ext i j
    simp only [twoPointCommutator, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp [twoPointDirac, quarterTurn] <;> ring
  rw [h, norm_smul, norm_quarterTurn, mul_one, norm_mul, norm_inv, ← Complex.ofReal_sub,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr,
    div_eq_mul_inv, mul_comm]

/-- The evaluation-state distance in the two-point model is attained and is equal to `r`. -/
@[book_ref "p6-ncg-op-thm-distance"]
theorem twoPointDistance_isGreatest (r : ℝ) (hr : 0 < r) :
    IsGreatest {d : ℝ | ∃ f : Fin 2 → ℝ, ‖twoPointCommutator r f‖ ≤ 1 ∧ d = |f 0 - f 1|} r := by
  constructor
  · refine ⟨![r, 0], ?_, ?_⟩
    · rw [norm_twoPointCommutator r hr]
      simp [abs_of_pos hr, hr.ne']
    · simp [abs_of_pos hr]
  · rintro d ⟨f, hf, rfl⟩
    rw [norm_twoPointCommutator r hr, div_le_iff₀ hr, one_mul] at hf
    exact hf

end TwoPointMetric

section MixedComplex

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Evaluation of the scalar Hochschild coboundary of a degree-zero cochain. -/
@[book_ref "p6-ncg-ci-def-mixed"]
def hochschildCoboundary₀ (φ : A →ₗ[K] K) (a₀ a₁ : A) : K :=
  φ (a₀ * a₁) - φ (a₁ * a₀)

/-- Evaluation of the scalar Hochschild coboundary of a degree-one cochain. -/
@[book_ref "p6-ncg-ci-def-mixed"]
def hochschildCoboundary₁ (φ : A → A → K) (a₀ a₁ a₂ : A) : K :=
  φ (a₀ * a₁) a₂ - φ a₀ (a₁ * a₂) + φ (a₂ * a₀) a₁

/-- The scalar Hochschild differential squares to zero from degree zero to degree two. -/
@[book_ref "p6-ncg-ci-prop-mixed"]
theorem hochschildCoboundary_sq_degree_zero (φ : A →ₗ[K] K) (a₀ a₁ a₂ : A) :
    hochschildCoboundary₁ (hochschildCoboundary₀ φ) a₀ a₁ a₂ = 0 := by
  simp only [hochschildCoboundary₁, hochschildCoboundary₀, mul_assoc]
  abel

/-- In degree one the Hochschild coboundary preserves normalization. -/
@[book_ref "p6-ncg-ci-def-mixed"]
theorem hochschildCoboundary_normalized_degree_one (φ : A →ₗ[K] A →ₗ[K] K) (hφ : ∀ a, φ a 1 = 0)
    (a b : A) :
    hochschildCoboundary₁ (fun x y => φ x y) a 1 b = 0 ∧
      hochschildCoboundary₁ (fun x y => φ x y) a b 1 = 0 := by
  simp [hochschildCoboundary₁, hφ]

/-- The identity `bB + Bb = 0` in degree one, evaluated on a pair of inputs.
For normalized cochains, `Bφ(a) = φ(1,a)` and `B(bφ)(a₀,a₁) = bφ(1,a₀,a₁) - bφ(1,a₁,a₀)`.
The pointwise cancellation holds even without a normalization hypothesis. -/
@[book_ref "p6-ncg-ci-prop-mixed"]
theorem hochschild_connes_anticommute_degree_one (φ : A →ₗ[K] A →ₗ[K] K) (a₀ a₁ : A) :
    hochschildCoboundary₀ (φ 1) a₀ a₁ +
      (hochschildCoboundary₁ (fun a b => φ a b) 1 a₀ a₁ -
        hochschildCoboundary₁ (fun a b => φ a b) 1 a₁ a₀) = 0 := by
  simp only [hochschildCoboundary₀, hochschildCoboundary₁, one_mul, mul_one]
  abel

end MixedComplex

/-- The finite-dimensional Fredholm index, with the cokernel expressed as a quotient. -/
@[book_ref "p6-ncg-ci-def-fredholm"]
def finiteFredholmIndex {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W] (T : V →ₗ[K] W) : ℤ :=
  (Module.finrank K T.ker : ℤ) - (Module.finrank K (W ⧸ T.range) : ℤ)

/-- Rank–nullity makes this index constant among all maps between fixed finite spaces. -/
@[book_ref "p6-ncg-ci-prop-index-homotopy"]
theorem finiteFredholmIndex_eq_finrank_sub {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W] (T : V →ₗ[K] W) :
    finiteFredholmIndex T = (Module.finrank K V : ℤ) - (Module.finrank K W : ℤ) := by
  have hV := T.finrank_range_add_finrank_ker
  have hW := T.range.finrank_quotient_add_finrank
  unfold finiteFredholmIndex
  omega

end

end RealAnalysis.NoncommutativeGeometry

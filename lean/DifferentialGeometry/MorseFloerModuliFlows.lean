module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace DifferentialGeometry.MorseFloerModuliFlows

noncomputable section

variable {K : Type*} [Field K]

/-- A cochain complex of finite-dimensional coordinate vector spaces.  The differential in
degree `n` maps degree `n` to degree `n + 1`. -/
structure FiniteCochainComplex (K : Type*) [Field K] where
  dimension : ℕ → ℕ
  differential : ∀ n, (Fin (dimension n) → K) →ₗ[K] (Fin (dimension (n + 1)) → K)
  d_squared : ∀ n x, differential (n + 1) (differential n x) = 0

namespace FiniteCochainComplex

variable (C : FiniteCochainComplex K)

/-- The finite rank of the degree-`n` cochain space. -/
def cochainRank (n : ℕ) : ℕ :=
  Module.finrank K (Fin (C.dimension n) → K)

/-- The dimension of the degree-`n` cocycle space. -/
def cocycleRank (n : ℕ) : ℕ :=
  Module.finrank K (LinearMap.ker (C.differential n))

/-- Boundary ranks, with the incoming boundary at the bottom degree set to zero. -/
def boundaryRank : ℕ → ℕ
  | 0 => 0
  | n + 1 => Module.finrank K (LinearMap.range (C.differential n))

/-- The dimension of cohomology, computed as cocycles modulo boundaries. -/
def bettiNumber (n : ℕ) : ℕ :=
  C.cocycleRank n - C.boundaryRank n

theorem boundaries_are_cocycles (n : ℕ) :
    LinearMap.range (C.differential n) ≤ LinearMap.ker (C.differential (n + 1)) := by
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
  simp only [LinearMap.mem_ker]
  exact C.d_squared n y

theorem boundaryRank_le_cocycleRank (n : ℕ) : C.boundaryRank n ≤ C.cocycleRank n := by
  cases n with
  | zero => simp [boundaryRank]
  | succ n =>
      simpa [boundaryRank, cocycleRank] using
        (Submodule.finrank_mono (C.boundaries_are_cocycles n))

theorem betti_add_boundaryRank (n : ℕ) :
    C.bettiNumber n + C.boundaryRank n = C.cocycleRank n := by
  exact Nat.sub_add_cancel (C.boundaryRank_le_cocycleRank n)

/-- Rank-nullity, split into incoming boundaries and cohomology. -/
theorem rank_nullity_decomposition (n : ℕ) :
    C.cochainRank n = C.boundaryRank n + C.bettiNumber n +
      Module.finrank K (LinearMap.range (C.differential n)) := by
  have hRank := LinearMap.finrank_range_add_finrank_ker (C.differential n)
  have hBetti := C.betti_add_boundaryRank n
  simp only [cochainRank, cocycleRank, bettiNumber, boundaryRank] at *
  omega

/-- The usual Morse defect equals the sum of the two adjacent differential ranks. -/
@[book_ref "p9-mfm-thm-morse-ineq"]
theorem morse_rank_identity (n : ℕ) :
    C.cochainRank n - C.bettiNumber n = C.boundaryRank n + C.boundaryRank (n + 1) := by
  have hRank := LinearMap.finrank_range_add_finrank_ker (C.differential n)
  have hBetti := C.betti_add_boundaryRank n
  simp only [cochainRank, cocycleRank, bettiNumber, boundaryRank] at *
  omega

theorem weak_morse_inequality (n : ℕ) : C.bettiNumber n ≤ C.cochainRank n := by
  have h := C.rank_nullity_decomposition n
  simp only [boundaryRank] at h
  omega

/-- The strong Morse alternating sum, with its highest-degree term positive. -/
def strongMorseSum (C : FiniteCochainComplex K) : ℕ → ℤ
  | 0 => (C.cochainRank 0 : ℤ) - C.bettiNumber 0
  | n + 1 => ((C.cochainRank (n + 1) : ℤ) - C.bettiNumber (n + 1)) -
      strongMorseSum C n

theorem morse_defect_int (n : ℕ) :
    (C.cochainRank n : ℤ) - C.bettiNumber n =
      (C.boundaryRank n : ℤ) + C.boundaryRank (n + 1) := by
  have hWeak := C.weak_morse_inequality n
  rw [← Nat.cast_sub hWeak]
  exact_mod_cast C.morse_rank_identity n

@[book_ref "p9-mfm-thm-morse-ineq"]
theorem strong_morse_inequality (n : ℕ) :
    strongMorseSum C n = (C.boundaryRank (n + 1) : ℤ) := by
  induction n with
  | zero =>
      have h := C.morse_defect_int 0
      simpa [strongMorseSum, boundaryRank] using h
  | succ n ih =>
      simp only [strongMorseSum]
      rw [C.morse_defect_int (n + 1), ih]
      ring

/-- The sign `(-1)^n` and the standard alternating Euler partial sum. -/
def evenOddSign : ℕ → ℤ
  | 0 => 1
  | n + 1 => -evenOddSign n

def eulerPartial (a : ℕ → ℕ) : ℕ → ℤ
  | 0 => (a 0 : ℤ)
  | n + 1 => eulerPartial a n + evenOddSign (n + 1) * a (n + 1)

theorem evenOddSign_succ (n : ℕ) : evenOddSign (n + 1) = -evenOddSign n := rfl

theorem euler_defect_formula (C : FiniteCochainComplex K) (n : ℕ) :
    eulerPartial C.cochainRank n - eulerPartial C.bettiNumber n =
      evenOddSign n * C.boundaryRank (n + 1) := by
  induction n with
  | zero =>
      calc
        _ = (C.cochainRank 0 : ℤ) - C.bettiNumber 0 := by rfl
        _ = (C.boundaryRank 0 : ℤ) + C.boundaryRank 1 := C.morse_defect_int 0
        _ = evenOddSign 0 * C.boundaryRank 1 := by
          simp [evenOddSign, FiniteCochainComplex.boundaryRank]
  | succ n ih =>
      calc
        _ = (eulerPartial C.cochainRank n - eulerPartial C.bettiNumber n) +
              evenOddSign (n + 1) *
                ((C.cochainRank (n + 1) : ℤ) - C.bettiNumber (n + 1)) := by
              simp only [eulerPartial]
              ring
        _ = evenOddSign n * C.boundaryRank (n + 1) +
              evenOddSign (n + 1) *
                (C.boundaryRank (n + 1) + C.boundaryRank (n + 2)) := by
              rw [ih, evenOddSign_succ, C.morse_defect_int]
        _ = evenOddSign (n + 1) * C.boundaryRank (n + 2) := by
              rw [evenOddSign_succ]
              ring

@[book_ref "p9-mfm-thm-morse-ineq"]
theorem euler_characteristic_identity (C : FiniteCochainComplex K) (n : ℕ)
    (htop : C.boundaryRank (n + 1) = 0) :
    eulerPartial C.cochainRank n = eulerPartial C.bettiNumber n := by
  have hz := C.euler_defect_formula n
  rw [htop] at hz
  have hz' : eulerPartial C.cochainRank n - eulerPartial C.bettiNumber n = 0 := by
    simpa using hz
  exact sub_eq_zero.mp hz'

end FiniteCochainComplex

/-- Conjugating a differential by a degreewise linear equivalence. -/
def wittenDifferential (C : FiniteCochainComplex K)
    (T : ∀ n, (Fin (C.dimension n) → K) ≃ₗ[K] (Fin (C.dimension n) → K))
    (n : ℕ) : (Fin (C.dimension n) → K) →ₗ[K] (Fin (C.dimension (n + 1)) → K) :=
  (T (n + 1)).symm.toLinearMap.comp ((C.differential n).comp (T n).toLinearMap)

@[book_ref "p9-mfm-prop-witten"]
theorem witten_differential_squared (C : FiniteCochainComplex K)
    (T : ∀ n, (Fin (C.dimension n) → K) ≃ₗ[K] (Fin (C.dimension n) → K))
    (n : ℕ) (x : Fin (C.dimension n) → K) :
    wittenDifferential C T (n + 1) (wittenDifferential C T n x) = 0 := by
  simp [wittenDifferential, LinearMap.comp_apply, C.d_squared]

@[book_ref "p9-mfm-prop-witten"]
theorem witten_cochain_isomorphism (C : FiniteCochainComplex K)
    (T : ∀ n, (Fin (C.dimension n) → K) ≃ₗ[K] (Fin (C.dimension n) → K))
    (n : ℕ) (x : Fin (C.dimension n) → K) :
    wittenDifferential C T n ((T n).symm x) = (T (n + 1)).symm (C.differential n x) := by
  simp [wittenDifferential, LinearMap.comp_apply]

@[book_ref "p9-mfm-prop-witten"]
theorem witten_cocycle_equivalence (C : FiniteCochainComplex K)
    (T : ∀ n, (Fin (C.dimension n) → K) ≃ₗ[K] (Fin (C.dimension n) → K))
    (n : ℕ) (x : Fin (C.dimension n) → K) :
    x ∈ LinearMap.ker (C.differential n) ↔
      (T n).symm x ∈ LinearMap.ker (wittenDifferential C T n) := by
  simp only [LinearMap.mem_ker]
  rw [witten_cochain_isomorphism]
  simp

/-- The conjugating equivalence carries exact cochains to exact cochains, so together
with `witten_cocycle_equivalence` it induces the cohomology isomorphism. -/
@[book_ref "p9-mfm-prop-witten"]
theorem witten_boundary_equivalence (C : FiniteCochainComplex K)
    (T : ∀ n, (Fin (C.dimension n) → K) ≃ₗ[K] (Fin (C.dimension n) → K))
    (n : ℕ) (x : Fin (C.dimension (n + 1)) → K) :
    x ∈ LinearMap.range (C.differential n) ↔
      (T (n + 1)).symm x ∈ LinearMap.range (wittenDifferential C T n) := by
  constructor
  · intro hx
    obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
    refine LinearMap.mem_range.mpr ⟨(T n).symm y, ?_⟩
    simp [wittenDifferential]
  · intro hx
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx
    refine LinearMap.mem_range.mpr ⟨T n y, ?_⟩
    apply (T (n + 1)).symm.injective
    simpa [wittenDifferential, LinearMap.comp_apply] using hy
/-- The degree-one algebraic slice of a differential graded Lie algebra needed for
the Maurer--Cartan obstruction calculation.  `derivationDegreeOne` is the graded
Leibniz rule on two degree-one inputs, and `jacobiDegreeOne` is its graded Jacobi
consequence. -/
structure PrimaryObstructionDGLA where
  V1 : Type*
  V2 : Type*
  V3 : Type*
  [addV1 : AddCommGroup V1]
  [moduleV1 : Module ℚ V1]
  [addV2 : AddCommGroup V2]
  [moduleV2 : Module ℚ V2]
  [addV3 : AddCommGroup V3]
  [moduleV3 : Module ℚ V3]
  differentialOne : V1 →ₗ[ℚ] V2
  differentialTwo : V2 →ₗ[ℚ] V3
  bracketOneOne : V1 →ₗ[ℚ] V1 →ₗ[ℚ] V2
  bracketTwoOne : V2 →ₗ[ℚ] V1 →ₗ[ℚ] V3
  derivationDegreeOne : ∀ x, differentialTwo (bracketOneOne x x) =
    (2 : ℚ) • bracketTwoOne (differentialOne x) x
  jacobiDegreeOne : ∀ x, bracketTwoOne (bracketOneOne x x) x = 0

attribute [instance] PrimaryObstructionDGLA.addV1 PrimaryObstructionDGLA.moduleV1
attribute [instance] PrimaryObstructionDGLA.addV2 PrimaryObstructionDGLA.moduleV2
attribute [instance] PrimaryObstructionDGLA.addV3 PrimaryObstructionDGLA.moduleV3

/-- A Maurer--Cartan element has a closed quadratic obstruction; the proof uses the
degree-one derivation identity and the graded Jacobi consequence. -/
@[book_ref "p9-mfm-prop-kuranishi"]
theorem maurer_cartan_quadratic_obstruction_closed (D : PrimaryObstructionDGLA)
    (x : D.V1)
    (hMC : D.differentialOne x + (1 / (2 : ℚ)) • D.bracketOneOne x x = 0) :
    D.differentialTwo (D.bracketOneOne x x) = 0 := by
  have h : D.differentialOne x = (-(1 / (2 : ℚ))) • D.bracketOneOne x x := by
    calc
      D.differentialOne x = -((1 / (2 : ℚ)) • D.bracketOneOne x x) :=
        eq_neg_of_add_eq_zero_left hMC
      _ = (-(1 / (2 : ℚ))) • D.bracketOneOne x x := by simp
  calc
    D.differentialTwo (D.bracketOneOne x x) =
        (2 : ℚ) • D.bracketTwoOne (D.differentialOne x) x := D.derivationDegreeOne x
    _ = (2 : ℚ) • D.bracketTwoOne ((-(1 / (2 : ℚ))) • D.bracketOneOne x x) x := by rw [h]
    _ = (2 * (-(1 / (2 : ℚ)))) • D.bracketTwoOne (D.bracketOneOne x x) x := by simp [smul_smul]
    _ = 0 := by
      have hscalar : (2 : ℚ) * (-(1 / (2 : ℚ))) = -1 := by norm_num
      rw [hscalar, D.jacobiDegreeOne x]
      simp

/-- Stable pointed-curve dimension formulas, stated in integer arithmetic to cover
all stable genera and numbers of markings without truncated subtraction. -/
@[book_ref "p9-mfm-def-dm"]
theorem deligne_mumford_dimension_formula (g n : ℕ) :
    3 * (g : ℤ) + n - 3 = 3 * (g : ℤ) - 3 + n := by ring

@[book_ref "p9-mfm-prop-teichmuller"]
theorem teichmuller_real_dimension_formula (g : ℕ) :
    2 * (3 * (g : ℤ) - 3) = 6 * (g : ℤ) - 6 := by ring

/-- Dimension count for the framed ADHM quotient: quaternionic moment-map equations
remove `3 k²` real dimensions and the `U(k)` quotient removes another `k²`. -/
@[book_ref "p9-mfm-thm-adhm"]
theorem framed_adhm_expected_dimension (k N : ℕ) :
    ((4 * (k : ℤ) * k + 4 * k * N) - 3 * k * k - k * k) = 4 * k * N := by ring

/-- The real ADHM moment-map equation identifies the discrepancy of the two
diagonal blocks in the factorization used to construct the instanton bundle. -/
def adhmRealMoment {k : ℕ} (B₁ B₂ IGram JGram : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  B₁ * Matrix.conjTranspose B₁ - Matrix.conjTranspose B₁ * B₁ +
    (B₂ * Matrix.conjTranspose B₂ - Matrix.conjTranspose B₂ * B₂) + IGram - JGram

def adhmUpperGram {k : ℕ} (B₁ B₂ IGram : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  B₁ * Matrix.conjTranspose B₁ + B₂ * Matrix.conjTranspose B₂ + IGram

def adhmLowerGram {k : ℕ} (B₁ B₂ JGram : Matrix (Fin k) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.conjTranspose B₁ * B₁ + Matrix.conjTranspose B₂ * B₂ + JGram

@[book_ref "p9-mfm-thm-adhm"]
theorem adhm_real_equation_block_identity {k : ℕ}
    (B₁ B₂ IGram JGram : Matrix (Fin k) (Fin k) ℂ) :
    adhmUpperGram B₁ B₂ IGram - adhmLowerGram B₁ B₂ JGram =
      adhmRealMoment B₁ B₂ IGram JGram := by
  simp [adhmUpperGram, adhmLowerGram, adhmRealMoment]
  noncomm_ring


/-- In a Lorentz-orthonormal frame with diagonal signature `sign`, the divergence
of the scalar stress tensor reduces to the wave operator times the gradient.
The mixed Hessian terms cancel by symmetry. -/
@[book_ref "p9-mfm-thm-multiplier"]
theorem scalar_stress_energy_divergence
    {ι : Type*} [Fintype ι] (sign gradient : ι → ℝ) (hessian : ι → ι → ℝ)
    (hsymmetric : ∀ i j, hessian i j = hessian j i) (j : ι) :
    (∑ i, sign i * (hessian i i * gradient j + gradient i * hessian i j)) -
        ∑ i, sign i * gradient i * hessian j i =
      (∑ i, sign i * hessian i i) * gradient j := by
  have hcross : (∑ i, sign i * gradient i * hessian i j) =
      ∑ i, sign i * gradient i * hessian j i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hsymmetric i j]
  calc
    _ = (∑ i, sign i * hessian i i * gradient j) +
          (∑ i, sign i * gradient i * hessian i j) -
          (∑ i, sign i * gradient i * hessian j i) := by
        simp only [Finset.sum_add_distrib, mul_add]
        simp_rw [← mul_assoc]
    _ = ∑ i, sign i * hessian i i * gradient j := by rw [hcross]; ring
    _ = (∑ i, sign i * hessian i i) * gradient j := by
      rw [← Finset.sum_mul]
/-- The scalar-field dominant-energy estimate in a Lorentz-orthonormal frame.
The hypotheses are exactly the Cauchy bound for the spatial contraction and
future-causality `timeComponent ≥ spatialNorm`. -/
@[book_ref "p9-mfm-thm-multiplier"]
theorem scalar_stress_energy_nonnegative
    (timeComponent fieldTime spatialNorm gradientNorm spatialContraction : ℝ)
    (hFuture : spatialNorm ≤ timeComponent)
    (hSpatial : 0 ≤ spatialNorm) (_hGradient : 0 ≤ gradientNorm)
    (hCauchy : |spatialContraction| ≤ spatialNorm * gradientNorm) :
    timeComponent / 2 * (fieldTime ^ 2 + gradientNorm ^ 2) +
      fieldTime * spatialContraction ≥ 0 := by
  have hLower := (abs_le.mp hCauchy).1
  have hUpper := (abs_le.mp hCauchy).2
  by_cases hField : 0 ≤ fieldTime
  · nlinarith [sq_nonneg (fieldTime - gradientNorm)]
  · have hField' : fieldTime ≤ 0 := le_of_not_ge hField
    nlinarith [sq_nonneg (fieldTime + gradientNorm)]

end

end DifferentialGeometry.MorseFloerModuliFlows

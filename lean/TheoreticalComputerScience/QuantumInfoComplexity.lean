module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace TheoreticalComputerScience.QuantumInfoComplexity

open Matrix
open Complex Real
open scoped BigOperators ComplexOrder InnerProductSpace Topology

/-- Finite-dimensional complex operators, represented in an orthonormal basis. -/
abbrev QuantumOperator (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- A density operator is positive semidefinite with unit trace. -/
@[book_ref "p16-qic-def-density"]
def IsDensityOperator {n : ℕ} (ρ : QuantumOperator n) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The operator-sum map associated to a finite family of rectangular Kraus operators. -/
def krausMap {m n r : ℕ} (E : Fin r → Matrix (Fin m) (Fin n) ℂ)
    (ρ : QuantumOperator n) : QuantumOperator m :=
  ∑ k, E k * ρ * (E k)ᴴ

/-- The Kraus completeness equation makes the operator-sum map trace preserving. -/
@[book_ref "p16-qic-thm-choi-kraus-stinespring"]
theorem krausMap_trace_preserving {m n r : ℕ} (E : Fin r → Matrix (Fin m) (Fin n) ℂ)
    (hTP : (∑ k, (E k)ᴴ * E k) = 1) (ρ : QuantumOperator n) :
    (krausMap E ρ).trace = ρ.trace := by
  calc
    (krausMap E ρ).trace = ∑ k, (E k * ρ * (E k)ᴴ).trace := by
      simp only [krausMap, Matrix.trace_sum]
    _ = ∑ k, ((E k)ᴴ * E k * ρ).trace := by
      apply Finset.sum_congr rfl
      intro k _
      exact Matrix.trace_mul_cycle (E k) ρ (E k)ᴴ
    _ = ((∑ k, (E k)ᴴ * E k) * ρ).trace := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = ρ.trace := by rw [hTP, one_mul]

/-- Kraus conjugation preserves positive semidefiniteness even without completeness. -/
@[book_ref "p16-qic-thm-choi-kraus-stinespring"]
theorem krausMap_preserves_positive {m n r : ℕ} (E : Fin r → Matrix (Fin m) (Fin n) ℂ)
    {ρ : QuantumOperator n} (hρ : ρ.PosSemidef) : (krausMap E ρ).PosSemidef := by
  exact Matrix.posSemidef_sum Finset.univ fun k _ => hρ.mul_mul_conjTranspose_same (E k)

@[book_ref "p16-qic-thm-choi-kraus-stinespring"]
theorem krausMap_preserves_density {m n r : ℕ} (E : Fin r → Matrix (Fin m) (Fin n) ℂ)
    (hTP : (∑ k, (E k)ᴴ * E k) = 1) {ρ : QuantumOperator n}
    (hρ : IsDensityOperator ρ) : IsDensityOperator (krausMap E ρ) :=
  ⟨krausMap_preserves_positive E hρ.1, (krausMap_trace_preserving E hTP ρ).trans hρ.2⟩

/-- The CHSH expression for deterministic real outputs. -/
@[book_ref "p16-qic-def-games"]
def classicalCHSH (a₀ a₁ b₀ b₁ : ℝ) : ℝ :=
  a₀ * b₀ + a₀ * b₁ + a₁ * b₀ - a₁ * b₁

/-- Classical ±1-valued outputs satisfy the Bell--CHSH inequality. -/
@[book_ref "p16-qic-thm-tsirelson"]
theorem classicalCHSH_bound (a₀ a₁ b₀ b₁ : ℝ)
    (ha₀ : a₀ ^ 2 = 1) (ha₁ : a₁ ^ 2 = 1)
    (hb₀ : b₀ ^ 2 = 1) (hb₁ : b₁ ^ 2 = 1) :
    |classicalCHSH a₀ a₁ b₀ b₁| ≤ 2 := by
  have hsign (x : ℝ) (hx : x ^ 2 = 1) : x = 1 ∨ x = -1 := by
    have hfac : (x - 1) * (x + 1) = 0 := by nlinarith [hx]
    rcases mul_eq_zero.mp hfac with h | h
    · left; linarith
    · right; linarith
  rcases hsign a₀ ha₀ with ha₀ | ha₀ <;>
    rcases hsign a₁ ha₁ with ha₁ | ha₁ <;>
    rcases hsign b₀ hb₀ with hb₀ | hb₀ <;>
    rcases hsign b₁ hb₁ with hb₁ | hb₁ <;>
    norm_num [classicalCHSH, ha₀, ha₁, hb₀, hb₁, abs]

/-- Kitaev's projection estimate for kernel subspaces with overlap bounded by `cos θ`.
The quadratic form of the sum of the complementary orthogonal projections is at least
`(1 - cos θ) ‖ψ‖²`. The overlap assumption is given in its homogeneous form. -/
@[book_ref "p16-qic-lem-geometric"]
theorem kitaev_geometric_lemma {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (K L : Submodule ℂ H) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
    (θ : ℝ) (hθ : 0 ≤ Real.cos θ)
    (hoverlap : ∀ u ∈ K, ∀ v ∈ L, ‖⟪u, v⟫_ℂ‖ ≤ Real.cos θ * ‖u‖ * ‖v‖)
    (ψ : H) :
    (1 - Real.cos θ) * ‖ψ‖ ^ 2 ≤
      ‖ψ - K.starProjection ψ‖ ^ 2 + ‖ψ - L.starProjection ψ‖ ^ 2 := by
  let u := K.starProjection ψ
  let v := L.starProjection ψ
  let s := ‖u‖ ^ 2 + ‖v‖ ^ 2
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hinner (S : Submodule ℂ H) [S.HasOrthogonalProjection] :
      ⟪S.starProjection ψ, ψ⟫_ℂ = ⟪S.starProjection ψ, S.starProjection ψ⟫_ℂ := by
    have hmem : S.starProjection ψ ∈ S := (S.orthogonalProjectionOnto ψ).property
    calc
      _ = ⟪S.starProjection (S.starProjection ψ), ψ⟫_ℂ := by
        rw [S.starProjection_eq_self_iff.mpr hmem]
      _ = _ := S.inner_starProjection_left_eq_right (S.starProjection ψ) ψ
  have hu : ⟪u, ψ⟫_ℂ = ⟪u, u⟫_ℂ := hinner K
  have hv : ⟪v, ψ⟫_ℂ = ⟪v, v⟫_ℂ := hinner L
  have hcs : s ≤ ‖u + v‖ * ‖ψ‖ := by
    calc
      s = (⟪u + v, ψ⟫_ℂ).re := by
        rw [inner_add_left, hu, hv, Complex.add_re]
        exact congrArg₂ (· + ·) (norm_sq_eq_re_inner (𝕜 := ℂ) u) (norm_sq_eq_re_inner (𝕜 := ℂ) v)
      _ ≤ ‖⟪u + v, ψ⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖u + v‖ * ‖ψ‖ := norm_inner_le_norm _ _
  have hsum : ‖u + v‖ ^ 2 ≤ (1 + Real.cos θ) * s := by
    have hcross : (⟪u, v⟫_ℂ).re ≤ Real.cos θ * ‖u‖ * ‖v‖ :=
      (Complex.re_le_norm _).trans (hoverlap u (K.orthogonalProjectionOnto ψ).property v (L.orthogonalProjectionOnto ψ).property)
    rw [norm_add_sq (𝕜 := ℂ)]
    change ‖u‖ ^ 2 + 2 * (⟪u, v⟫_ℂ).re + ‖v‖ ^ 2 ≤ (1 + Real.cos θ) * s
    dsimp [s]
    nlinarith [mul_nonneg hθ (sq_nonneg (‖u‖ - ‖v‖))]
  have hbound : s ≤ (1 + Real.cos θ) * ‖ψ‖ ^ 2 := by
    rcases hs.eq_or_lt with hzero | hpos
    · rw [← hzero]
      exact mul_nonneg (by linarith) (sq_nonneg _)
    · have hsq : s ^ 2 ≤ (‖u + v‖ * ‖ψ‖) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hcs)
          (add_nonneg (mul_nonneg (norm_nonneg (u + v)) (norm_nonneg ψ)) hs)]
      rw [mul_pow] at hsq
      have h := hsq.trans (mul_le_mul_of_nonneg_right hsum (sq_nonneg ‖ψ‖))
      apply (le_of_mul_le_mul_left _ hpos)
      simpa only [pow_two, mul_left_comm, mul_comm, mul_assoc] using h
  have hK' : Kᗮ.starProjection ψ = ψ - K.starProjection ψ := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact K.starProjection_add_starProjection_orthogonal ψ
  have hL' : Lᗮ.starProjection ψ = ψ - L.starProjection ψ := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact L.starProjection_add_starProjection_orthogonal ψ
  have hK := K.norm_sq_eq_add_norm_sq_starProjection ψ
  have hL := L.norm_sq_eq_add_norm_sq_starProjection ψ
  rw [hK'] at hK
  rw [hL'] at hL
  change ‖ψ‖ ^ 2 = ‖u‖ ^ 2 + ‖ψ - u‖ ^ 2 at hK
  change ‖ψ‖ ^ 2 = ‖v‖ ^ 2 + ‖ψ - v‖ ^ 2 at hL
  change (1 - Real.cos θ) * ‖ψ‖ ^ 2 ≤ ‖ψ - u‖ ^ 2 + ‖ψ - v‖ ^ 2
  dsimp [s] at hbound
  linarith

/-- Half-angle form of the same projection gap. -/
@[book_ref "p16-qic-lem-geometric"]
theorem kitaev_geometric_half_angle (θ : ℝ) : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
  have h := Real.cos_two_mul_eq_one_sub (x := θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  linarith

/-- A Hermitian observable with outcomes in `{−1,1}`. -/
def IsHermitianInvolution {n : ℕ} (A : QuantumOperator n) : Prop :=
  A.IsHermitian ∧ A * A = 1

/-- The CHSH operator for two pairs of cross-commuting observables. -/
def chshOperator {n : ℕ} (A₀ A₁ B₀ B₁ : QuantumOperator n) : QuantumOperator n :=
  A₀ * (B₀ + B₁) + A₁ * (B₀ - B₁)

private theorem sub_smul_square {n : ℕ} (A D : QuantumOperator n)
    (q : ℝ) (h : A * D = D * A) :
    (A - q • D) ^ 2 = A * A - (2 * q) • (A * D) + (q * q) • (D * D) := by
  simp only [pow_two, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← h]
  module

/-- Exact Tsirelson sum-of-squares identity. There is no commutation assumption within
either party's pair of observables. -/
@[book_ref "p16-qic-thm-tsirelson"]
theorem tsirelson_sum_of_squares_identity {n : ℕ}
    (A₀ A₁ B₀ B₁ : QuantumOperator n)
    (hA₀ : IsHermitianInvolution A₀) (hA₁ : IsHermitianInvolution A₁)
    (hB₀ : IsHermitianInvolution B₀) (hB₁ : IsHermitianInvolution B₁)
    (h₀₀ : Commute A₀ B₀) (h₀₁ : Commute A₀ B₁)
    (h₁₀ : Commute A₁ B₀) (h₁₁ : Commute A₁ B₁) :
    (2 * Real.sqrt 2) • (1 : QuantumOperator n) - chshOperator A₀ A₁ B₀ B₁ =
      (Real.sqrt 2)⁻¹ • ((A₀ - (Real.sqrt 2)⁻¹ • (B₀ + B₁)) ^ 2 +
        (A₁ - (Real.sqrt 2)⁻¹ • (B₀ - B₁)) ^ 2) := by
  let q : ℝ := (Real.sqrt 2)⁻¹
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs₂ : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    simpa only [pow_two] using Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hq : q * q = (2 : ℝ)⁻¹ := by
    dsimp [q]
    rw [← mul_inv, hs₂]
  have hlinear : q * (2 * q) = 1 := by nlinarith [show q * q = 1 / 2 by simpa using hq]
  have hconstant : q * 4 = 2 * Real.sqrt 2 := by
    dsimp [q]
    field_simp [ne_of_gt hs]
    nlinarith [hs₂]
  have hB : (B₀ + B₁) * (B₀ + B₁) + (B₀ - B₁) * (B₀ - B₁) =
      (4 : ℝ) • (1 : QuantumOperator n) := by
    calc
      _ = B₀ * B₀ + B₁ * B₁ + (B₀ * B₀ + B₁ * B₁) := by noncomm_ring
      _ = _ := by rw [hB₀.2, hB₁.2]; module
  change (2 * Real.sqrt 2) • (1 : QuantumOperator n) - chshOperator A₀ A₁ B₀ B₁ =
    q • ((A₀ - q • (B₀ + B₁)) ^ 2 + (A₁ - q • (B₀ - B₁)) ^ 2)
  rw [sub_smul_square _ _ q (h₀₀.add_right h₀₁).eq,
    sub_smul_square _ _ q (h₁₀.sub_right h₁₁).eq, hA₀.2, hA₁.2]
  calc
    _ = (q * 4) • (1 : QuantumOperator n) - (q * (2 * q)) • chshOperator A₀ A₁ B₀ B₁ := by
      rw [hconstant, hlinear, one_smul]
    _ = q • ((2 : ℝ) • (1 : QuantumOperator n) - (2 * q) • chshOperator A₀ A₁ B₀ B₁ +
        (q * q) • ((B₀ + B₁) * (B₀ + B₁) + (B₀ - B₁) * (B₀ - B₁))) := by
      rw [hB, hq]
      module
    _ = _ := by unfold chshOperator; module

/-- The CHSH operator lies below `2√2 I` in the positive-semidefinite order. -/
@[book_ref "p16-qic-thm-tsirelson"]
theorem tsirelson_bound {n : ℕ}
    (A₀ A₁ B₀ B₁ : QuantumOperator n)
    (hA₀ : IsHermitianInvolution A₀) (hA₁ : IsHermitianInvolution A₁)
    (hB₀ : IsHermitianInvolution B₀) (hB₁ : IsHermitianInvolution B₁)
    (h₀₀ : Commute A₀ B₀) (h₀₁ : Commute A₀ B₁)
    (h₁₀ : Commute A₁ B₀) (h₁₁ : Commute A₁ B₁) :
    ((2 * Real.sqrt 2) • (1 : QuantumOperator n) - chshOperator A₀ A₁ B₀ B₁).PosSemidef := by
  rw [tsirelson_sum_of_squares_identity A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ h₀₀ h₀₁ h₁₀ h₁₁]
  have square_pos {S : QuantumOperator n} (hS : S.IsHermitian) : (S ^ 2).PosSemidef := by
    simpa only [hS.eq, pow_two] using Matrix.posSemidef_conjTranspose_mul_self S
  have hS₀ : (A₀ - (Real.sqrt 2)⁻¹ • (B₀ + B₁)).IsHermitian :=
    hA₀.1.sub (IsSelfAdjoint.smul (IsSelfAdjoint.all _) (hB₀.1.add hB₁.1))
  have hS₁ : (A₁ - (Real.sqrt 2)⁻¹ • (B₀ - B₁)).IsHermitian :=
    hA₁.1.sub (IsSelfAdjoint.smul (IsSelfAdjoint.all _) (hB₀.1.sub hB₁.1))
  exact ((square_pos hS₀).add (square_pos hS₁)).smul (inv_nonneg.mpr (Real.sqrt_nonneg 2))

/-- Every unit vector has CHSH expectation of absolute value at most `2√2`. -/
@[book_ref "p16-qic-thm-tsirelson"]
theorem tsirelson_expectation_bound {n : ℕ}
    (A₀ A₁ B₀ B₁ : QuantumOperator n)
    (hA₀ : IsHermitianInvolution A₀) (hA₁ : IsHermitianInvolution A₁)
    (hB₀ : IsHermitianInvolution B₀) (hB₁ : IsHermitianInvolution B₁)
    (h₀₀ : Commute A₀ B₀) (h₀₁ : Commute A₀ B₁)
    (h₁₀ : Commute A₁ B₀) (h₁₁ : Commute A₁ B₁)
    (ψ : Fin n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    |(star ψ ⬝ᵥ (chshOperator A₀ A₁ B₀ B₁ *ᵥ ψ)).re| ≤ 2 * Real.sqrt 2 := by
  have hneg {A : QuantumOperator n} (hA : IsHermitianInvolution A) :
      IsHermitianInvolution (-A) := ⟨hA.1.neg, by simp [hA.2]⟩
  have hCneg : chshOperator (-A₀) (-A₁) B₀ B₁ = -chshOperator A₀ A₁ B₀ B₁ := by
    simp only [chshOperator, neg_mul, neg_add]
  have hupper := tsirelson_bound A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ h₀₀ h₀₁ h₁₀ h₁₁
  have hlower := tsirelson_bound (-A₀) (-A₁) B₀ B₁ (hneg hA₀) (hneg hA₁) hB₀ hB₁
    h₀₀.neg_left h₀₁.neg_left h₁₀.neg_left h₁₁.neg_left
  have evaluate {C : QuantumOperator n}
      (h : ((2 * Real.sqrt 2) • (1 : QuantumOperator n) - C).PosSemidef) :
      (star ψ ⬝ᵥ (C *ᵥ ψ)).re ≤ 2 * Real.sqrt 2 := by
    have h' := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg ψ)).1
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
      hψ] at h'
    change 0 ≤ (((2 * Real.sqrt 2 : ℝ) : ℂ) * 1 - star ψ ⬝ᵥ (C *ᵥ ψ)).re at h'
    simpa only [mul_one, Complex.sub_re, Complex.ofReal_re, sub_nonneg] using h'
  refine abs_le.mpr ⟨?_, evaluate hupper⟩
  have h := evaluate hlower
  rw [hCneg, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re] at h
  exact (neg_le.mp h)

/-- The concatenated-code recursion `pₖ₊₁ ≤ c pₖ²` yields the closed doubly
exponential estimate `pₖ ≤ (c p₀)^(2^k) / c`. -/
@[book_ref "p16-qic-thm-threshold"]
theorem concatenated_threshold_recursion_bound (c : ℝ) (p : ℕ → ℝ)
    (hc : 0 < c) (hp : ∀ k, 0 ≤ p k)
    (hrec : ∀ k, p (k + 1) ≤ c * (p k) ^ 2) :
    ∀ k, p k ≤ (c * p 0) ^ (2 ^ k) / c := by
  intro k
  induction k with
  | zero =>
      have hbase : (c * p 0) / c = p 0 := by field_simp [ne_of_gt hc]
      simp [hbase]
  | succ k ih =>
      have hq : 0 ≤ c * p 0 := mul_nonneg hc.le (hp 0)
      have hb : 0 ≤ (c * p 0) ^ (2 ^ k) / c :=
        div_nonneg (pow_nonneg hq _) hc.le
      have hsq : (p k) ^ 2 ≤ ((c * p 0) ^ (2 ^ k) / c) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr ih) (add_nonneg hb (hp k))]
      calc
        p (k + 1) ≤ c * (p k) ^ 2 := hrec k
        _ ≤ c * ((c * p 0) ^ (2 ^ k) / c) ^ 2 := mul_le_mul_of_nonneg_left hsq hc.le
        _ = (c * p 0) ^ (2 ^ (k + 1)) / c := by
          rw [Nat.pow_succ, pow_mul]
          field_simp [ne_of_gt hc]

/-- Below threshold, the doubly exponential majorant tends to zero. -/
@[book_ref "p16-qic-thm-threshold"]
theorem concatenated_threshold_tendsto_zero (c : ℝ) (p : ℕ → ℝ)
    (hc : 0 < c) (hp : ∀ k, 0 ≤ p k)
    (hrec : ∀ k, p (k + 1) ≤ c * (p k) ^ 2) (hbelow : c * p 0 < 1) :
    Filter.Tendsto p Filter.atTop (𝓝 0) := by
  have hpow : Filter.Tendsto (fun k : ℕ => (2 : ℕ) ^ k) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hbase := tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hc.le (hp 0)) hbelow
  have hlim : Filter.Tendsto (fun k : ℕ => (c * p 0) ^ (2 ^ k) / c) Filter.atTop (𝓝 0) := by
    simpa only [zero_div, Function.comp_def] using (hbase.comp hpow).div_const c
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim hp
    (concatenated_threshold_recursion_bound c p hc hp hrec)

end TheoreticalComputerScience.QuantumInfoComplexity

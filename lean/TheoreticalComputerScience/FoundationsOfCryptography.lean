module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace TheoreticalComputerScience.FoundationsOfCryptography

/-- Natural-exponent formulation of negligibility: for every requested polynomial
degree, the nonnegative function is eventually bounded by the next inverse power of `n+1`.
This is equivalent to the usual real-exponent definition and avoids boundary issues at `n=0`. -/
@[book_ref "tcs-u8-def-indist"]
def Negligible (mu : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, ∃ N, ∀ n, N ≤ n → 0 ≤ mu n ∧ mu n ≤ 1 / ((n : ℝ) + 1) ^ (d + 1)

/-- Eventual polynomial growth with eventual nonnegativity. Any fixed polynomial with a
nonnegative leading behavior admits such a degree bound after increasing the threshold. -/
def PolynomiallyBounded (p : ℕ → ℝ) : Prop :=
  ∃ d N, ∀ n, N ≤ n → 0 ≤ p n ∧ p n ≤ ((n : ℝ) + 1) ^ d

private theorem two_div_pow_le (x : ℝ) (d : ℕ) (hx : 2 ≤ x) :
    2 / x ^ (d + 2) ≤ 1 / x ^ (d + 1) := by
  have hxpos : 0 < x := by linarith
  have hpow : 0 < x ^ (d + 1) := pow_pos hxpos _
  have hexp : x ^ (d + 2) = x ^ (d + 1) * x := by
    rw [show d + 2 = d + 1 + 1 by omega, pow_succ]
  rw [hexp]
  apply (div_le_iff₀ (mul_pos hpow hxpos)).2
  have hcancel : (1 / x ^ (d + 1)) * (x ^ (d + 1) * x) = x := by
    field_simp [ne_of_gt hpow]
  rw [hcancel]
  exact hx

/-- Negligible functions are closed under addition. -/
@[book_ref "tcs-u8-exer-negl"]
theorem negligible_add {mu nu : ℕ → ℝ} (hmu : Negligible mu) (hnu : Negligible nu) :
    Negligible (fun n => mu n + nu n) := by
  intro d
  obtain ⟨N₁, h₁⟩ := hmu (d + 1)
  obtain ⟨N₂, h₂⟩ := hnu (d + 1)
  refine ⟨max (max N₁ N₂) 1, ?_⟩
  intro n hn
  have hN₁ : N₁ ≤ n := by
    exact le_trans (le_trans (Nat.le_max_left N₁ N₂) (Nat.le_max_left (max N₁ N₂) 1)) hn
  have hN₂ : N₂ ≤ n := by
    exact le_trans (le_trans (Nat.le_max_right N₁ N₂) (Nat.le_max_left (max N₁ N₂) 1)) hn
  have hnpos : 1 ≤ n := le_trans (Nat.le_max_right (max N₁ N₂) 1) hn
  have hx : 2 ≤ (n : ℝ) + 1 := by exact_mod_cast (show 2 ≤ n + 1 by omega)
  have h₁n := h₁ n hN₁
  have h₂n := h₂ n hN₂
  have h₁bound : mu n ≤ 1 / ((n : ℝ) + 1) ^ (d + 2) := by simpa using h₁n.2
  have h₂bound : nu n ≤ 1 / ((n : ℝ) + 1) ^ (d + 2) := by simpa using h₂n.2
  constructor
  · linarith [h₁n.1, h₂n.1]
  · calc
      mu n + nu n ≤ 1 / ((n : ℝ) + 1) ^ (d + 2) + 1 / ((n : ℝ) + 1) ^ (d + 2) :=
        add_le_add h₁bound h₂bound
      _ = 2 / ((n : ℝ) + 1) ^ (d + 2) := by ring
      _ ≤ 1 / ((n : ℝ) + 1) ^ (d + 1) := two_div_pow_le _ d hx

/-- Multiplying a negligible function by any eventually nonnegative polynomial-growth
factor preserves negligibility. -/
@[book_ref "tcs-u8-exer-negl"]
theorem negligible_mul_polynomial {mu p : ℕ → ℝ} (hmu : Negligible mu)
    (hp : PolynomiallyBounded p) : Negligible (fun n => p n * mu n) := by
  rcases hp with ⟨d, Np, hpoly⟩
  intro k
  obtain ⟨Nmu, hmuBound⟩ := hmu (k + d)
  refine ⟨max Np Nmu, ?_⟩
  intro n hn
  have hnP : Np ≤ n := le_trans (Nat.le_max_left Np Nmu) hn
  have hnMu : Nmu ≤ n := le_trans (Nat.le_max_right Np Nmu) hn
  have hpN := hpoly n hnP
  have hmuN := hmuBound n hnMu
  let x : ℝ := (n : ℝ) + 1
  have hxpos : 0 < x := by dsimp [x]; positivity
  have hxpow : 0 ≤ x ^ d := pow_nonneg (le_of_lt hxpos) _
  have hmuCast : mu n ≤ 1 / x ^ (k + d + 1) := by simpa [x] using hmuN.2
  have hpolyCast : p n ≤ x ^ d := by simpa [x] using hpN.2
  have hprod₁ : p n * mu n ≤ x ^ d * mu n :=
    mul_le_mul_of_nonneg_right hpolyCast hmuN.1
  have hprod₂ : x ^ d * mu n ≤ x ^ d * (1 / x ^ (k + d + 1)) :=
    mul_le_mul_of_nonneg_left hmuCast hxpow
  have hexp : k + d + 1 = d + (k + 1) := by omega
  have hcancel : x ^ d * (1 / x ^ (k + d + 1)) = 1 / x ^ (k + 1) := by
    rw [hexp, pow_add]
    field_simp [ne_of_gt (pow_pos hxpos d), ne_of_gt (pow_pos hxpos (k + 1))]
  constructor
  · exact mul_nonneg hpN.1 hmuN.1
  · calc
      p n * mu n ≤ x ^ d * mu n := hprod₁
      _ ≤ x ^ d * (1 / x ^ (k + d + 1)) := hprod₂
      _ = 1 / x ^ (k + 1) := hcancel

/-- Computational indistinguishability in an abstract PPT-distinguisher interface: every
distinguisher's nonnegative advantage profile is negligible. -/
@[book_ref "tcs-u8-def-indist"]
def ComputationallyIndistinguishable {D : Type*} (advantage : D → ℕ → ℝ) : Prop :=
  ∀ distinguisher, Negligible (advantage distinguisher)

/-- The hybrid lemma's quantitative part: endpoint distinguishing advantage is bounded by
the sum of all adjacent hybrid advantages. -/
@[book_ref "tcs-u8-lem-hybrid"]
theorem hybrid_telescoping_triangle (m : ℕ) (probability : ℕ → ℝ) :
    |probability 0 - probability m| ≤
      ∑ i ∈ Finset.range m, |probability i - probability (i + 1)| := by
  have htel : (∑ i ∈ Finset.range m, (probability i - probability (i + 1))) =
      probability 0 - probability m := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
  rw [← htel]
  exact Finset.abs_sum_le_sum_abs _ _

/-- If every adjacent hybrid has advantage at most `epsilon`, the endpoint advantage is at
most `m * epsilon`. -/
@[book_ref "tcs-u8-lem-hybrid"]
theorem hybrid_uniform_bound (m : ℕ) (probability : ℕ → ℝ) (epsilon : ℝ)
    (hstep : ∀ i ∈ Finset.range m, |probability i - probability (i + 1)| ≤ epsilon) :
    |probability 0 - probability m| ≤ (m : ℝ) * epsilon := by
  calc
    |probability 0 - probability m| ≤
        ∑ i ∈ Finset.range m, |probability i - probability (i + 1)| :=
          hybrid_telescoping_triangle m probability
    _ ≤ ∑ _i ∈ Finset.range m, epsilon :=
          Finset.sum_le_sum (by intro i hi; exact hstep i hi)
    _ = (m : ℝ) * epsilon := by simp [Finset.sum_const, nsmul_eq_mul]

/-- A Goldreich--Levin mask is the XOR (addition in `ZMod 2`) of a subset of independent
uniform masks. -/
abbrev BitVector (n : ℕ) := Fin n → ZMod 2

@[book_ref "tcs-u8-thm-goldreich-levin"]
def glInnerProduct {n : ℕ} (x y : BitVector n) : ZMod 2 := ∑ i, x i * y i

@[book_ref "tcs-u8-thm-goldreich-levin"]
def glXorSubspace {k n : ℕ} (masks : Fin k → BitVector n) (S : Finset (Fin k)) : BitVector n :=
  fun i => ∑ j ∈ S, masks j i

/-- Inner product is linear across the XOR-subspace mask `r_S`. -/
@[book_ref "tcs-u8-thm-goldreich-levin"]
theorem gl_xorSubspace_inner_linear {k n : ℕ} (x : BitVector n)
    (masks : Fin k → BitVector n) (S : Finset (Fin k)) :
    glInnerProduct x (glXorSubspace masks S) = ∑ j ∈ S, glInnerProduct x (masks j) := by
  classical
  unfold glInnerProduct glXorSubspace
  calc
    (∑ i, x i * (∑ j ∈ S, masks j i)) = ∑ i, ∑ j ∈ S, x i * masks j i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
    _ = ∑ j ∈ S, ∑ i, x i * masks j i := by rw [Finset.sum_comm]

/-- Variance decomposition for a sum of pairwise-indicator votes: diagonal Bernoulli variances plus off-diagonal covariances. -/
@[book_ref "tcs-u8-thm-goldreich-levin"]
def glPairwiseVoteVariance {m : ℕ} (mean : Fin m → ℝ) (covariance : Fin m → Fin m → ℝ) : ℝ :=
  (∑ i, mean i * (1 - mean i)) + ∑ i, ∑ j, if i ≠ j then covariance i j else 0

/-- If off-diagonal covariances vanish, the sum of Bernoulli votes has variance at most `m/4`. -/
@[book_ref "tcs-u8-thm-goldreich-levin"]
theorem gl_pairwiseIndependent_variance_bound {m : ℕ} (mean : Fin m → ℝ)
    (covariance : Fin m → Fin m → ℝ)
    (hcov : ∀ i j, i ≠ j → covariance i j = 0) :
    glPairwiseVoteVariance mean covariance ≤ (m : ℝ) / 4 := by
  classical
  have hcross : (∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ) else covariance i j) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, hcov i j hij]
  have hdiag : (∑ i : Fin m, mean i * (1 - mean i)) ≤ ∑ i : Fin m, (1 : ℝ) / 4 :=
    Finset.sum_le_sum (by intro i hi; nlinarith [sq_nonneg (mean i - 1 / 2)])
  calc
    glPairwiseVoteVariance mean covariance = ∑ i : Fin m, mean i * (1 - mean i) := by
      simp [glPairwiseVoteVariance, hcross]
    _ ≤ ∑ i : Fin m, (1 : ℝ) / 4 := hdiag
    _ = (m : ℝ) / 4 := by simp; ring


/-- The Goldreich--Levin pairwise-vote tail calculation: once the pairwise-independence
variance bound and Chebyshev estimate are established, majority failure is at most
`1/(m epsilon^2)`. -/
@[book_ref "tcs-u8-thm-goldreich-levin"]
theorem gl_pairwise_vote_chebyshev_bound (m : ℕ) (epsilon variance failure : ℝ)
    (hm : 0 < m) (hε : 0 < epsilon)
    (hvar : variance ≤ (m : ℝ) / 4)
    (hcheb : failure ≤ variance / ((m * epsilon / 2) ^ 2)) :
    failure ≤ 1 / (m * epsilon ^ 2) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hden : 0 < (m * epsilon / 2) ^ 2 := sq_pos_of_pos (by positivity)
  have hbound : variance / ((m * epsilon / 2) ^ 2) ≤
      ((m : ℝ) / 4) / ((m * epsilon / 2) ^ 2) :=
    div_le_div_of_nonneg_right hvar (le_of_lt hden)
  calc
    failure ≤ variance / ((m * epsilon / 2) ^ 2) := hcheb
    _ ≤ ((m : ℝ) / 4) / ((m * epsilon / 2) ^ 2) := hbound
    _ = 1 / (m * epsilon ^ 2) := by field_simp [ne_of_gt hmR, ne_of_gt hε]; ring

/-- Abstract carrier of probabilistic polynomial-time adversaries in the security-game
definitions below; their game-success functions are supplied explicitly. -/
@[book_ref "tcs-u8-def-owf"]
def OneWayFunction {A : Type*} (inversionSuccess : A → ℕ → ℝ) : Prop :=
  ∀ adversary, Negligible (inversionSuccess adversary)

/-- Hardcore-predicate security: no predictor succeeds with more than a half plus negligible
advantage. -/
@[book_ref "tcs-u8-def-owf"]
def HardcorePredicate {B : Type*} (predictionSuccess : B → ℕ → ℝ) : Prop :=
  ∀ predictor, ∃ mu, Negligible mu ∧ ∀ n, predictionSuccess predictor n ≤ (1 : ℝ) / 2 + mu n

/-- Length extension's hybrid core: replacing one output bit at each step with a uniform
bit costs at most `epsilon` per position, so the total distinguishing advantage is at most
the output length times `epsilon`. -/
@[book_ref "tcs-u8-thm-prg-extension"]
theorem prg_length_extension_hybrid_bound (m : ℕ) (hybridProbability : ℕ → ℝ)
    (epsilon : ℝ)
    (hstep : ∀ i ∈ Finset.range m, |hybridProbability i - hybridProbability (i + 1)| ≤ epsilon) :
    |hybridProbability 0 - hybridProbability m| ≤ (m : ℝ) * epsilon :=
  hybrid_uniform_bound m hybridProbability epsilon hstep

/-- Correctness of a deterministic symmetric encryption scheme. -/
@[book_ref "tcs-u8-exer-det-cpa"]
def CorrectEncryption {K M C : Type*} (encrypt : K → M → C) (decrypt : K → C → M) : Prop :=
  ∀ key message, decrypt key (encrypt key message) = message

/-- For a fixed key, a correct deterministic encryption map is injective on messages. -/
@[book_ref "tcs-u8-exer-det-cpa"]
theorem deterministicEncryption_injective {K M C : Type*} (encrypt : K → M → C)
    (decrypt : K → C → M) (hcorrect : CorrectEncryption encrypt decrypt) (key : K)
    {m₀ m₁ : M} (hct : encrypt key m₀ = encrypt key m₁) : m₀ = m₁ := by
  calc
    m₀ = decrypt key (encrypt key m₀) := (hcorrect key m₀).symm
    _ = decrypt key (encrypt key m₁) := by rw [hct]
    _ = m₁ := hcorrect key m₁

/-- The CPA distinguisher stores one encryption of `m₀` and tests the challenge ciphertext
against it. Correctness and determinism make the test exact for two distinct messages. -/
@[book_ref "tcs-u8-exer-det-cpa"]
theorem deterministicEncryption_cpa_test {K M C : Type*} [DecidableEq C]
    (encrypt : K → M → C) (decrypt : K → C → M)
    (hcorrect : CorrectEncryption encrypt decrypt) (key : K) {m₀ m₁ : M} (hne : m₀ ≠ m₁) :
    decide (encrypt key m₀ = encrypt key m₀) = true ∧
      decide (encrypt key m₁ = encrypt key m₀) = false := by
  have hsep : encrypt key m₀ ≠ encrypt key m₁ := by
    intro h
    exact hne (deterministicEncryption_injective encrypt decrypt hcorrect key h)
  simp [hsep.symm]

/-- Perfect secrecy for a uniform finite key space, expressed as equality of the ciphertext
fiber counts for every message pair and ciphertext. -/
@[book_ref "tcs-u8-exer-shannon-otp"]
def PerfectSecrecy {K M C : Type*} [Fintype K] [DecidableEq K] [DecidableEq C]
    (encrypt : K → M → C) : Prop :=
  ∀ m₀ m₁ c,
    (Finset.univ.filter (fun k : K => encrypt k m₀ = c)).card =
      (Finset.univ.filter (fun k : K => encrypt k m₁ = c)).card

/-- Shannon's counting theorem: perfect secrecy plus correctness injects messages into keys,
so the key space is at least as large as the message space. -/
@[book_ref "tcs-u8-exer-shannon-otp"]
theorem shannon_perfectSecrecy_keySpace_ge_messages {K M C : Type*}
    [Fintype K] [DecidableEq K] [Nonempty K] [Fintype M] [DecidableEq M] [Nonempty M]
    [DecidableEq C] (encrypt : K → M → C) (decrypt : K → C → M)
    (hcorrect : CorrectEncryption encrypt decrypt) (hsecret : PerfectSecrecy encrypt) :
    Fintype.card M ≤ Fintype.card K := by
  classical
  let m₀ : M := Classical.choice inferInstance
  let k₀ : K := Classical.choice inferInstance
  let c₀ : C := encrypt k₀ m₀
  have hk₀ : k₀ ∈ Finset.univ.filter (fun k : K => encrypt k m₀ = c₀) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hpos₀ : 0 < (Finset.univ.filter (fun k : K => encrypt k m₀ = c₀)).card :=
    Finset.card_pos.mpr ⟨k₀, hk₀⟩
  have hkey : ∀ m : M, ∃ k : K, encrypt k m = c₀ := by
    intro m
    have hcounts := hsecret m₀ m c₀
    have hpos : 0 < (Finset.univ.filter (fun k : K => encrypt k m = c₀)).card := by
      rw [← hcounts]
      exact hpos₀
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
    exact ⟨k, (Finset.mem_filter.mp hk).2⟩
  let keyFor : M → K := fun m => Classical.choose (hkey m)
  have hkeyFor (m : M) : encrypt (keyFor m) m = c₀ := Classical.choose_spec (hkey m)
  have hinj : Function.Injective keyFor := by
    intro m₁ m₂ heq
    calc
      m₁ = decrypt (keyFor m₁) (encrypt (keyFor m₁) m₁) := (hcorrect (keyFor m₁) m₁).symm
      _ = decrypt (keyFor m₁) c₀ := by rw [hkeyFor m₁]
      _ = decrypt (keyFor m₂) c₀ := by rw [heq]
      _ = decrypt (keyFor m₂) (encrypt (keyFor m₂) m₂) := by rw [hkeyFor m₂]
      _ = m₂ := hcorrect (keyFor m₂) m₂
  exact Fintype.card_le_of_injective keyFor hinj

end TheoreticalComputerScience.FoundationsOfCryptography

end

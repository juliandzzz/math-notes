module

public import Mathlib
public meta import WebMeta

@[expose] public section
namespace AsymptoticMethods.BorelResurgence

open MeasureTheory Set

/-- A sequence has Gevrey-1 growth when its coefficients are bounded by a factorial times an exponential. -/
@[book_ref "p15-br-def-gevrey"]
def IsGevrey1 (a : ℕ → ℂ) : Prop :=
  ∃ C A : ℝ, 0 < C ∧ 0 < A ∧ ∀ n, ‖a n‖ ≤ C * A ^ n * (n.factorial : ℝ)

/-- Gevrey-1 sequences are closed under addition. -/
@[book_ref "p15-br-def-gevrey"]
theorem isGevrey1_add {a b : ℕ → ℂ} (ha : IsGevrey1 a) (hb : IsGevrey1 b) :
    IsGevrey1 (fun n => a n + b n) := by
  obtain ⟨Ca, Aa, hCa, hAa, hboundA⟩ := ha
  obtain ⟨Cb, Ab, hCb, hAb, hboundB⟩ := hb
  let A := max Aa Ab
  have hAa' : Aa ≤ A := le_max_left _ _
  have hAb' : Ab ≤ A := le_max_right _ _
  refine ⟨Ca + Cb, A, add_pos hCa hCb, lt_of_lt_of_le hAb hAb', ?_⟩
  intro n
  have hA : 0 < A := lt_of_lt_of_le hAa hAa'
  calc
    ‖a n + b n‖ ≤ ‖a n‖ + ‖b n‖ := norm_add_le _ _
    _ ≤ Ca * A ^ n * (n.factorial : ℝ) + Cb * A ^ n * (n.factorial : ℝ) := by
      apply add_le_add
      · calc
          ‖a n‖ ≤ Ca * Aa ^ n * (n.factorial : ℝ) := hboundA n
          _ ≤ Ca * A ^ n * (n.factorial : ℝ) := by gcongr
      · calc
          ‖b n‖ ≤ Cb * Ab ^ n * (n.factorial : ℝ) := hboundB n
          _ ≤ Cb * A ^ n * (n.factorial : ℝ) := by gcongr
    _ = (Ca + Cb) * A ^ n * (n.factorial : ℝ) := by ring

/-- The coefficient convolution used by multiplication of formal power series. -/
def cauchyProduct (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), a k * b (n - k)

/-- The Cauchy product of Gevrey-1 sequences is Gevrey-1. -/
@[book_ref "p15-br-def-gevrey"]
theorem isGevrey1_cauchyProduct {a b : ℕ → ℂ} (ha : IsGevrey1 a) (hb : IsGevrey1 b) :
    IsGevrey1 (cauchyProduct a b) := by
  obtain ⟨Ca, Aa, hCa, hAa, hboundA⟩ := ha
  obtain ⟨Cb, Ab, hCb, hAb, hboundB⟩ := hb
  let A := max Aa Ab
  have hAa' : Aa ≤ A := le_max_left _ _
  have hAb' : Ab ≤ A := le_max_right _ _
  refine ⟨2 * Ca * Cb, 2 * A, by positivity, by positivity, ?_⟩
  have hcount : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
        have hn : (0 : ℝ) ≤ n := by positivity
        calc
          ((n + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; nlinarith
          _ ≤ 2 * (2 : ℝ) ^ (n + 1) := by gcongr
          _ = (2 : ℝ) ^ ((n + 1) + 1) := by rw [pow_succ]; ring
  have hterm (n k : ℕ) (hk : k ≤ n) :
      ‖a k * b (n - k)‖ ≤ Ca * Cb * A ^ n * (n.factorial : ℝ) := by
    have hj : k + (n - k) = n := Nat.add_sub_of_le hk
    have hfacDvd : k.factorial * (n - k).factorial ∣ n.factorial := by
      have h := Nat.factorial_mul_factorial_dvd_factorial_add k (n - k)
      rw [hj] at h
      exact h
    have hfac : (k.factorial : ℝ) * ((n - k).factorial : ℝ) ≤ (n.factorial : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) hfacDvd
    have hpow : Aa ^ k * Ab ^ (n - k) ≤ A ^ n := by
      calc
        Aa ^ k * Ab ^ (n - k) ≤ A ^ k * A ^ (n - k) := by gcongr
        _ = A ^ (k + (n - k)) := by rw [← pow_add]
        _ = A ^ n := by rw [hj]
    calc
      ‖a k * b (n - k)‖ = ‖a k‖ * ‖b (n - k)‖ := norm_mul _ _
      _ ≤ (Ca * Aa ^ k * (k.factorial : ℝ)) * (Cb * Ab ^ (n - k) * ((n - k).factorial : ℝ)) := by
        exact mul_le_mul (hboundA k) (hboundB (n - k)) (norm_nonneg _) (by positivity)
      _ = (Ca * Cb) * (Aa ^ k * Ab ^ (n - k)) *
          ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by ring
      _ ≤ (Ca * Cb) * A ^ n * (n.factorial : ℝ) := by gcongr
  intro n
  have hsum : ‖cauchyProduct a b n‖ ≤
      ∑ k ∈ Finset.range (n + 1), (Ca * Cb * A ^ n * (n.factorial : ℝ)) := by
    rw [cauchyProduct]
    calc
      ‖∑ k ∈ Finset.range (n + 1), a k * b (n - k)‖ ≤
          ∑ k ∈ Finset.range (n + 1), ‖a k * b (n - k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), Ca * Cb * A ^ n * (n.factorial : ℝ) :=
          Finset.sum_le_sum fun k hk => hterm n k (by have := Finset.mem_range.mp hk; omega)
  calc
    ‖cauchyProduct a b n‖ ≤
        ∑ k ∈ Finset.range (n + 1), Ca * Cb * A ^ n * (n.factorial : ℝ) := hsum
    _ = ((n + 1 : ℕ) : ℝ) * (Ca * Cb * A ^ n * (n.factorial : ℝ)) := by simp
    _ ≤ (2 * (2 : ℝ) ^ n) * (Ca * Cb * A ^ n * (n.factorial : ℝ)) := by
      apply mul_le_mul_of_nonneg_right
      · have hc := hcount n
        simpa [pow_succ, mul_comm] using hc
      · positivity
    _ = (2 * Ca * Cb) * (2 * A) ^ n * (n.factorial : ℝ) := by rw [mul_pow]; ring


/-- Gevrey-1 power-series coefficients are closed under addition. -/
@[book_ref "p15-br-def-gevrey"]
theorem isGevrey1_powerSeries_add {f g : PowerSeries ℂ}
    (hf : IsGevrey1 (fun n => PowerSeries.coeff n f))
    (hg : IsGevrey1 (fun n => PowerSeries.coeff n g)) :
    IsGevrey1 (fun n => PowerSeries.coeff n (f + g)) := by
  simpa only [map_add] using isGevrey1_add hf hg

/-- Gevrey-1 power-series coefficients are closed under Cauchy multiplication. -/
@[book_ref "p15-br-def-gevrey"]
theorem isGevrey1_powerSeries_mul {f g : PowerSeries ℂ}
    (hf : IsGevrey1 (fun n => PowerSeries.coeff n f))
    (hg : IsGevrey1 (fun n => PowerSeries.coeff n g)) :
    IsGevrey1 (fun n => PowerSeries.coeff n (f * g)) := by
  have hconv := isGevrey1_cauchyProduct hf hg
  obtain ⟨C, A, hC, hA, hbound⟩ := hconv
  have hcoeff (n : ℕ) : cauchyProduct (fun k => PowerSeries.coeff k f)
      (fun k => PowerSeries.coeff k g) n = PowerSeries.coeff n (f * g) := by
    rw [cauchyProduct, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n]
  refine ⟨C, A, hC, hA, ?_⟩
  intro n
  change ‖PowerSeries.coeff n (f * g)‖ ≤ C * A ^ n * (n.factorial : ℝ)
  rw [← hcoeff n]
  exact hbound n



/-- The formal minor Borel transform, with the constant coefficient removed. -/
@[book_ref "p15-br-def-borel-laplace"]
noncomputable def borelTransform (f : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + 1) f / (n.factorial : ℂ)

/-- A polynomially weighted geometric series converges when its ratio is less than one. -/
private theorem summable_succ_mul_geometric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * q ^ n) := by
  have hg : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one hq0 hq1
  have hqnorm : ‖q‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hq0] using hq1
  have hng : Summable (fun n : ℕ => (n : ℝ) * q ^ n) := by
    simpa [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1 (r := q) hqnorm)
  convert hng.add hg using 1
  ext n
  rw [Nat.cast_succ]
  ring

/-- Gevrey bounds imply absolute convergence of the minor Borel series inside its disk. -/
@[book_ref "p15-br-def-borel-laplace"]
theorem borelTransform_summable_of_bound (f : PowerSeries ℂ) {C A : ℝ}
    (hC : 0 < C) (hA : 0 < A)
    (hf : ∀ n, ‖PowerSeries.coeff n f‖ ≤ C * A ^ n * (n.factorial : ℝ))
    (ζ : ℂ) (hζ : ‖ζ‖ < A⁻¹) :
    Summable (fun n => ‖PowerSeries.coeff n (borelTransform f) * ζ ^ n‖) := by
  let q := A * ‖ζ‖
  have hq0 : 0 ≤ q := mul_nonneg (le_of_lt hA) (norm_nonneg _) 
  have hq1 : q < 1 := by
    dsimp [q]
    calc
      A * ‖ζ‖ < A * A⁻¹ := mul_lt_mul_of_pos_left hζ hA
      _ = 1 := by field_simp
  have hmajor : Summable (fun n : ℕ => C * A * (((n + 1 : ℕ) : ℝ) * q ^ n)) :=
    (summable_succ_mul_geometric hq0 hq1).mul_left (C * A)
  apply hmajor.of_nonneg_of_le
  · intro n
    exact norm_nonneg _
  · intro n
    have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hnorm : ‖PowerSeries.coeff n (borelTransform f) * ζ ^ n‖ =
        ‖PowerSeries.coeff (n + 1) f‖ * ‖ζ‖ ^ n / (n.factorial : ℝ) := by
      simp [borelTransform, PowerSeries.coeff_mk, norm_pow]
      field_simp [hfac.ne']
    rw [hnorm]
    calc
      ‖PowerSeries.coeff (n + 1) f‖ * ‖ζ‖ ^ n / (n.factorial : ℝ) ≤
          (C * A ^ (n + 1) * ((n + 1).factorial : ℝ)) * ‖ζ‖ ^ n / (n.factorial : ℝ) := by
            apply div_le_div_of_nonneg_right
            · exact mul_le_mul_of_nonneg_right (hf (n + 1)) (pow_nonneg (norm_nonneg _) n)
            · exact le_of_lt hfac
      _ = C * A * ((n + 1 : ℕ) : ℝ) * q ^ n := by
            dsimp [q]
            rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
            field_simp [hfac.ne']
            rw [mul_pow]
      _ = C * A * (((n + 1 : ℕ) : ℝ) * q ^ n) := by ring
  
/-- The Borel transform of a Gevrey-1 series converges absolutely on some open disk. -/
@[book_ref "p15-br-def-borel-laplace"]
theorem borelTransform_summable_of_isGevrey1 {f : PowerSeries ℂ}
    (hf : IsGevrey1 (fun n => PowerSeries.coeff n f)) :
    ∃ C A : ℝ, 0 < C ∧ 0 < A ∧
      (∀ n, ‖PowerSeries.coeff n f‖ ≤ C * A ^ n * (n.factorial : ℝ)) ∧
      ∀ ζ : ℂ, ‖ζ‖ < A⁻¹ →
        Summable (fun n => ‖PowerSeries.coeff n (borelTransform f) * ζ ^ n‖) := by
  obtain ⟨C, A, hC, hA, hf⟩ := hf
  refine ⟨C, A, hC, hA, hf, ?_⟩
  intro ζ hζ
  exact borelTransform_summable_of_bound f hC hA hf ζ hζ


/-- The formal Borel-plane convolution; coefficients are the beta-weighted Cauchy sums. -/
noncomputable def borelConv (φ ψ : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range n,
      (((k.factorial : ℂ) * ((n - 1 - k).factorial : ℂ) / (n.factorial : ℂ)) *
        PowerSeries.coeff k φ * PowerSeries.coeff (n - 1 - k) ψ)

private theorem complex_betaIntegral_nat (j k : ℕ) :
    Complex.betaIntegral ((j + 1 : ℕ) : ℂ) ((k + 1 : ℕ) : ℂ) =
      (j.factorial : ℂ) * (k.factorial : ℂ) / ((j + k + 1).factorial : ℂ) := by
  have hs : 0 < (((j + 1 : ℕ) : ℂ).re) := by
    rw [Complex.natCast_re]
    exact_mod_cast Nat.zero_lt_succ j
  have ht : 0 < (((k + 1 : ℕ) : ℂ).re) := by
    rw [Complex.natCast_re]
    exact_mod_cast Nat.zero_lt_succ k
  have hgamma := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (s := ((j + 1 : ℕ) : ℂ)) (t := ((k + 1 : ℕ) : ℂ)) hs ht
  have hjs : ((j + 1 : ℕ) : ℂ) = (j : ℂ) + 1 := by push_cast; ring
  have hks : ((k + 1 : ℕ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
  rw [hjs, hks] at hgamma
  rw [Complex.Gamma_nat_eq_factorial j, Complex.Gamma_nat_eq_factorial k] at hgamma
  have hsum : (j : ℂ) + 1 + ((k : ℂ) + 1) = ((j + k + 1 : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [hsum, Complex.Gamma_nat_eq_factorial (j + k + 1)] at hgamma
  rw [← hjs, ← hks] at hgamma
  have hden : ((j + k + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (j + k + 1)
  calc
    Complex.betaIntegral ((j + 1 : ℕ) : ℂ) ((k + 1 : ℕ) : ℂ) =
        ((j + k + 1).factorial : ℂ)⁻¹ *
          (((j + k + 1).factorial : ℂ) * Complex.betaIntegral ((j + 1 : ℕ) : ℂ) ((k + 1 : ℕ) : ℂ)) := by
            field_simp [hden]
    _ = ((j + k + 1).factorial : ℂ)⁻¹ * ((j.factorial : ℂ) * (k.factorial : ℂ)) := by rw [← hgamma]
    _ = (j.factorial : ℂ) * (k.factorial : ℂ) / ((j + k + 1).factorial : ℂ) := by ring

/-- The real Beta integral for nonnegative integer exponents. -/
@[book_ref "p15-br-exer-beta"]
theorem real_beta_integral (j k : ℕ) :
    (∫ x in (0 : ℝ)..1, x ^ j * (1 - x) ^ k) =
      (j.factorial : ℝ) * (k.factorial : ℝ) / ((j + k + 1).factorial : ℝ) := by
  have hcast : Complex.betaIntegral ((j + 1 : ℕ) : ℂ) ((k + 1 : ℕ) : ℂ) =
      ((∫ x in (0 : ℝ)..1, x ^ j * (1 - x) ^ k : ℝ) : ℂ) := by
    rw [Complex.betaIntegral]
    rw [show ((j + 1 : ℕ) : ℂ) - 1 = (j : ℂ) by push_cast; ring,
      show ((k + 1 : ℕ) : ℂ) - 1 = (k : ℂ) by push_cast; ring]
    simp only [Complex.cpow_natCast]
    rw [← intervalIntegral.integral_ofReal]
    congr 1
    funext x
    push_cast
    ring
  apply Complex.ofReal_injective
  calc
    ((∫ x in (0 : ℝ)..1, x ^ j * (1 - x) ^ k : ℝ) : ℂ) =
        Complex.betaIntegral ((j + 1 : ℕ) : ℂ) ((k + 1 : ℕ) : ℂ) := hcast.symm
    _ = (j.factorial : ℂ) * (k.factorial : ℂ) / ((j + k + 1).factorial : ℂ) :=
        complex_betaIntegral_nat j k
    _ = Complex.ofReal ((j.factorial : ℝ) * (k.factorial : ℝ) / ((j + k + 1).factorial : ℝ)) := by
      simp

/-- The polynomial Beta integral scales to every real endpoint. -/
@[book_ref "p15-br-exer-beta"]
theorem beta_integral (j k : ℕ) (ζ : ℝ) :
    (∫ w in (0 : ℝ)..ζ, w ^ j * (ζ - w) ^ k) =
      ζ ^ (j + k + 1) * ((j.factorial : ℝ) * (k.factorial : ℝ) / ((j + k + 1).factorial : ℝ)) := by
  by_cases hζ : ζ = 0
  · subst ζ
    simp
  have hscale := intervalIntegral.smul_integral_comp_mul_left
    (f := fun w : ℝ => w ^ j * (ζ - w) ^ k) (a := 0) (b := 1) ζ
  have hscaled : (∫ w in (0 : ℝ)..ζ, w ^ j * (ζ - w) ^ k) =
      ζ * ∫ x in (0 : ℝ)..1, (ζ * x) ^ j * (ζ - ζ * x) ^ k := by
    symm
    simpa [smul_eq_mul] using hscale
  rw [hscaled]
  rw [show (fun x : ℝ => (ζ * x) ^ j * (ζ - ζ * x) ^ k) =
      fun x => ζ ^ (j + k) * (x ^ j * (1 - x) ^ k) by
        funext x; rw [show ζ - ζ * x = ζ * (1 - x) by ring, mul_pow, mul_pow]; ring]
  rw [intervalIntegral.integral_const_mul, real_beta_integral]
  rw [pow_succ]
  ring


/-- The Borel transform turns products of series with zero constant terms into convolution. -/
@[book_ref "p15-br-thm-borel-summability"]
theorem borelTransform_mul (f g : PowerSeries ℂ)
    (hf0 : PowerSeries.constantCoeff f = 0) (hg0 : PowerSeries.constantCoeff g = 0) :
    borelTransform (f * g) = borelConv (borelTransform f) (borelTransform g) := by
  have hf0c : PowerSeries.coeff 0 f = 0 := by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hf0
  have hg0c : PowerSeries.coeff 0 g = 0 := by simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hg0
  have hcoeff (m : ℕ) : PowerSeries.coeff (m + 1) (f * g) =
      ∑ k ∈ Finset.range m, PowerSeries.coeff (k + 1) f * PowerSeries.coeff (m - k) g := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) (m + 1), Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [hf0c, hg0c, zero_mul, Nat.sub_self, mul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    rw [show m + 1 - (k + 1) = m - k by omega]
  ext n
  simp only [borelTransform, PowerSeries.coeff_mk]
  cases n with
  | zero =>
      rw [hcoeff 0]
      simp [borelConv]
  | succ n =>
      change PowerSeries.coeff (n + 2) (f * g) / ((n + 1).factorial : ℂ) =
        PowerSeries.coeff (n + 1) (borelConv (borelTransform f) (borelTransform g))
      rw [hcoeff (n + 1)]
      rw [borelConv, PowerSeries.coeff_mk, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n := by have h := Finset.mem_range.mp hk; omega
      have hidx : n + 1 - k = (n - k) + 1 := by omega
      have hidx' : n + 1 - 1 - k = n - k := by omega
      rw [hidx, hidx', borelTransform, PowerSeries.coeff_mk, borelTransform, PowerSeries.coeff_mk]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1)), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k), Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))]


/-- Multiplication by `X²` followed by formal differentiation becomes multiplication by `X`. -/
@[book_ref "p15-br-thm-borel-summability"]
theorem borelTransform_X_sq_derivative (f : PowerSeries ℂ) :
    borelTransform ((PowerSeries.X : PowerSeries ℂ) ^ 2 * PowerSeries.derivative f) =
      PowerSeries.X * borelTransform f := by
  ext n
  simp only [borelTransform, PowerSeries.coeff_mk]
  cases n with
  | zero => simp [PowerSeries.coeff_X_pow_mul']
  | succ n =>
      rw [show n + 1 + 1 = n + 2 by omega]
      rw [PowerSeries.coeff_X_pow_mul (PowerSeries.derivative f) 2 n]
      rw [PowerSeries.coeff_derivative]
      rw [PowerSeries.coeff_succ_X_mul n
        (PowerSeries.mk fun k => PowerSeries.coeff (k + 1) f / (k.factorial : ℂ))]
      simp only [PowerSeries.coeff_mk]
      rw [Nat.factorial_succ]
      push_cast
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

/-- The Euler formal solution of `X² y' + y = X`. -/
@[book_ref "p15-br-ex-euler-series"]
def eulerSeries : PowerSeries ℂ :=
  PowerSeries.mk fun n => match n with
    | 0 => 0
    | k + 1 => (-1 : ℂ) ^ k * (k.factorial : ℂ)

/-- Euler's factorially divergent series is Gevrey-1. -/
@[book_ref "p15-br-ex-euler-series"]
theorem eulerSeries_isGevrey1 :
    IsGevrey1 (fun n => PowerSeries.coeff n eulerSeries) := by
  refine ⟨1, 1, by norm_num, by norm_num, ?_⟩
  intro n
  cases n with
  | zero => simp [eulerSeries]
  | succ n =>
      have hnat : n.factorial ≤ (n + 1).factorial := Nat.factorial_le (Nat.le_succ n)
      have hreal : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by exact_mod_cast hnat
      simpa [eulerSeries] using hreal


@[book_ref "p15-br-ex-euler-series"]
theorem borelTransform_eulerSeries :
    borelTransform eulerSeries = PowerSeries.mk fun n => (-1 : ℂ) ^ n := by
  ext n
  simp only [borelTransform, PowerSeries.coeff_mk]
  cases n with
  | zero => simp [eulerSeries]
  | succ n =>
      simp [eulerSeries]
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))]

@[book_ref "p15-br-ex-euler-series"]
theorem eulerSeries_ode :
    (PowerSeries.X : PowerSeries ℂ) ^ 2 * PowerSeries.derivative eulerSeries +
      eulerSeries = PowerSeries.X := by
  ext n
  cases n with
  | zero =>
      simp only [map_add]
      rw [PowerSeries.coeff_X_pow_mul' (PowerSeries.derivative eulerSeries) 2 0]
      simp [eulerSeries]
  | succ n =>
      cases n with
      | zero =>
          simp only [map_add]
          rw [PowerSeries.coeff_X_pow_mul' (PowerSeries.derivative eulerSeries) 2 1]
          simp [eulerSeries]
      | succ n =>
          simp only [map_add]
          rw [show n + 1 + 1 = n + 2 by omega]
          rw [PowerSeries.coeff_X_pow_mul' (PowerSeries.derivative eulerSeries) 2 (n + 2)]
          have hle : 2 ≤ n + 2 := by omega
          simp [hle]
          rw [PowerSeries.coeff_derivative]
          simp [eulerSeries, Nat.factorial_succ, Nat.cast_mul, pow_succ, PowerSeries.coeff_X]
          ring

@[book_ref "p15-br-ex-euler-series"]
theorem eulerSeries_borel_geometric :
    (1 + (PowerSeries.X : PowerSeries ℂ)) * borelTransform eulerSeries = 1 := by
  rw [borelTransform_eulerSeries, add_mul, one_mul]
  ext n
  cases n with
  | zero => simp
  | succ n =>
      simp only [map_add]
      rw [PowerSeries.coeff_succ_X_mul n (PowerSeries.mk fun k => (-1 : ℂ) ^ k)]
      simp [PowerSeries.coeff_mk, pow_succ]

@[book_ref "p15-br-thm-borel-summability"]
theorem termwise_borel_laplace (n : ℕ) (z : ℝ) (hz : 0 < z) :
    (∫ ζ in Set.Ioi (0 : ℝ), Real.exp (-ζ / z) * (ζ ^ n / (n.factorial : ℝ))) =
      z ^ (n + 1) := by
  have hn : (-1 : ℝ) < (n : ℝ) := by
    have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast Nat.zero_le n
    linarith
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := (n : ℝ))
    (b := z⁻¹) (by norm_num) hn (by positivity)
  have hmain : (∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-z⁻¹ * x)) =
      (z⁻¹) ^ (-((n : ℝ) + 1)) * Real.Gamma ((n : ℝ) + 1) := by
    simpa [Real.rpow_natCast, Real.rpow_one] using h
  have hpower : (z⁻¹) ^ (-((n : ℝ) + 1)) = z ^ (n + 1) := by
    rw [Real.rpow_neg]
    · rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by norm_num]
      rw [Real.rpow_natCast]
      simp [inv_pow]
    · positivity
  have hmain' : (∫ x in Ioi (0 : ℝ), x ^ n * Real.exp (-z⁻¹ * x)) =
      z ^ (n + 1) * (n.factorial : ℝ) := by
    calc
      _ = (z⁻¹) ^ (-((n : ℝ) + 1)) * Real.Gamma ((n : ℝ) + 1) := hmain
      _ = z ^ (n + 1) * (n.factorial : ℝ) := by
        rw [hpower, Real.Gamma_nat_eq_factorial]
  have hfun : (fun x : ℝ => Real.exp (-x / z) * (x ^ n / (n.factorial : ℝ))) =
      fun x => (1 / (n.factorial : ℝ)) * (x ^ n * Real.exp (-z⁻¹ * x)) := by
    funext x
    simp only [div_eq_mul_inv]
    rw [show -x * z⁻¹ = -z⁻¹ * x by ring]
    ring
  rw [hfun, integral_const_mul, hmain']
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

end AsymptoticMethods.BorelResurgence

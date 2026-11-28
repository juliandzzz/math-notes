module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace NumericalAnalysis.FloatingPointArithmetic

/-- The representable real values in a normalized binary system with subnormals.

Normal values have an integer significand in `[2^(p-1), 2^p)`, and subnormal values
use the fixed exponent `emin`. -/
@[book_ref "na-def-float"]
def binaryFloatSystem (p : ℕ) (emin emax : ℤ) (_hp : 1 ≤ p) (_he : emin ≤ emax) : Set ℝ :=
  {0} ∪
    {x | ∃ s : Bool, ∃ e : ℤ, emin ≤ e ∧ e ≤ emax ∧ ∃ m : ℕ,
      2 ^ (p - 1) ≤ m ∧ m < 2 ^ p ∧
        x = (if s then -1 else 1) * (m : ℝ) * (2 : ℝ) ^ (e - (p : ℤ) + 1)} ∪
    {x | ∃ s : Bool, ∃ m : ℕ, 1 ≤ m ∧ m < 2 ^ (p - 1) ∧
      x = (if s then -1 else 1) * (m : ℝ) * (2 : ℝ) ^ (emin - (p : ℤ) + 1)}

private theorem two_zpow_add_one (a : ℤ) :
    (2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ a * 2 := by
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]

private theorem binaryFloat_scale_mem
    {p : ℕ} {emin emax : ℤ} (hp : 1 ≤ p) (he : emin ≤ emax)
    (d : ℕ) (hd : emin + (d : ℤ) ≤ emax)
    (m : ℕ) (hm0 : 1 ≤ m) (hm : m < 2 ^ p) :
    (m : ℝ) * (2 : ℝ) ^ (emin + (d : ℤ) - (p : ℤ) + 1) ∈
      binaryFloatSystem p emin emax hp he := by
  induction d generalizing m with
  | zero =>
      by_cases hnorm : 2 ^ (p - 1) ≤ m
      · simp only [binaryFloatSystem, Set.mem_union, Set.mem_setOf_eq]
        exact Or.inl (Or.inr ⟨false, emin, le_rfl, by simpa using hd, m, hnorm, hm, by simp⟩)
      · simp only [binaryFloatSystem, Set.mem_union, Set.mem_setOf_eq]
        exact Or.inr ⟨false, m, hm0, by simpa using hnorm, by simp⟩
  | succ d ih =>
      by_cases hnorm : 2 ^ (p - 1) ≤ m
      · simp only [binaryFloatSystem, Set.mem_union, Set.mem_setOf_eq]
        exact Or.inl (Or.inr ⟨false, emin + ((d + 1 : ℕ) : ℤ), by omega, hd, m, hnorm, hm, by simp⟩)
      · have hpow : 2 ^ (p - 1) * 2 = 2 ^ p := by
          calc
            2 ^ (p - 1) * 2 = 2 ^ (p - 1 + 1) := by rw [Nat.pow_succ]
            _ = 2 ^ p := by rw [Nat.sub_add_cancel hp]
        have hm'0 : 1 ≤ 2 * m := by omega
        have hm' : 2 * m < 2 ^ p := by
          have hlow : m < 2 ^ (p - 1) := by omega
          have hdouble : 2 * m < 2 * 2 ^ (p - 1) := by omega
          have heq : 2 * 2 ^ (p - 1) = 2 ^ (p - 1) * 2 := by omega
          rw [heq, hpow] at hdouble
          exact hdouble
        have hd' : emin + (d : ℤ) ≤ emax := by omega
        have hmem := ih hd' (2 * m) hm'0 hm'
        have hexp : emin + ((d + 1 : ℕ) : ℤ) - (p : ℤ) + 1 =
            (emin + (d : ℤ) - (p : ℤ) + 1) + 1 := by omega
        have hval : (m : ℝ) * (2 : ℝ) ^ (emin + ((d + 1 : ℕ) : ℤ) - (p : ℤ) + 1) =
            (2 * m : ℕ) * (2 : ℝ) ^ (emin + (d : ℤ) - (p : ℤ) + 1) := by
          rw [hexp, two_zpow_add_one]
          push_cast
          ring
        rw [hval]
        exact hmem

private theorem binaryFloat_positive_repr
    {p : ℕ} {emin emax : ℤ} (hp : 1 ≤ p) (he : emin ≤ emax) {z : ℝ}
    (hz : z ∈ binaryFloatSystem p emin emax hp he) (hzpos : 0 < z) :
    ∃ d : ℕ, emin + (d : ℤ) ≤ emax ∧ ∃ m : ℕ, 1 ≤ m ∧ m < 2 ^ p ∧
      (2 ^ (p - 1) ≤ m ∨ d = 0) ∧
      z = (m : ℝ) * (2 : ℝ) ^ (emin + (d : ℤ) - (p : ℤ) + 1) := by
  simp only [binaryFloatSystem, Set.mem_union, Set.mem_setOf_eq] at hz
  rcases hz with hz | hz
  · rcases hz with hz0 | hn
    · simp at hz0
      linarith
    · rcases hn with ⟨s, e, hemin, hemax, m, hmlo, hmhi, hzeq⟩
      cases s with
      | false =>
          simp at hzeq
          have hm0 : 1 ≤ m := by
            have hpow : 1 ≤ 2 ^ (p - 1) := by
              have hpos : 0 < 2 ^ (p - 1) := by positivity
              omega
            exact le_trans hpow hmlo
          let d := (e - emin).toNat
          have hdcast : (d : ℤ) = e - emin := by
            dsimp [d]
            exact Int.toNat_of_nonneg (by omega)
          have hdbound : emin + (d : ℤ) ≤ emax := by omega
          refine ⟨d, hdbound, m, hm0, hmhi, Or.inl hmlo, ?_⟩
          simpa [hdcast] using hzeq
      | true =>
          simp at hzeq
          have hmpos : (0 : ℝ) < (m : ℝ) := by
            exact_mod_cast (lt_of_lt_of_le (by positivity : 0 < 2 ^ (p - 1)) hmlo)
          have hpow : 0 < (2 : ℝ) ^ (e - (p : ℤ) + 1) := by positivity
          have hprod : 0 < (m : ℝ) * (2 : ℝ) ^ (e - (p : ℤ) + 1) := mul_pos hmpos hpow
          linarith
  · rcases hz with ⟨s, m, hmlo, hmhi, hzeq⟩
    cases s with
    | false =>
        simp at hzeq
        have hpow : 2 ^ (p - 1) * 2 = 2 ^ p := by
          calc
            2 ^ (p - 1) * 2 = 2 ^ (p - 1 + 1) := by rw [Nat.pow_succ]
            _ = 2 ^ p := by rw [Nat.sub_add_cancel hp]
        have hpowlt : 2 ^ (p - 1) < 2 ^ p := by
          rw [← hpow]
          have hpos : 0 < 2 ^ (p - 1) := by positivity
          omega
        refine ⟨0, by simpa using he, m, hmlo, lt_trans hmhi hpowlt, Or.inr rfl, ?_⟩
        simpa using hzeq
    | true =>
        simp at hzeq
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmlo
        have hpow : 0 < (2 : ℝ) ^ (emin - (p : ℤ) + 1) := by positivity
        have hprod : 0 < (m : ℝ) * (2 : ℝ) ^ (emin - (p : ℤ) + 1) := mul_pos hmpos hpow
        linarith

private theorem binaryFloat_neg_mem
    {p : ℕ} {emin emax : ℤ} (hp : 1 ≤ p) (he : emin ≤ emax) {z : ℝ}
    (hz : z ∈ binaryFloatSystem p emin emax hp he) :
    -z ∈ binaryFloatSystem p emin emax hp he := by
  simp only [binaryFloatSystem, Set.mem_union, Set.mem_setOf_eq] at hz ⊢
  rcases hz with (hz0 | hn) | hs
  · left
    have hzEq : z = 0 := by simpa using hz0
    left
    simpa [hzEq]
  · rcases hn with ⟨s, e, hemin, hemax, m, hmlo, hmhi, hzeq⟩
    cases s with
    | false =>
        apply Or.inl
        apply Or.inr
        refine ⟨true, e, hemin, hemax, m, hmlo, hmhi, ?_⟩
        simpa [hzeq]
    | true =>
        apply Or.inl
        apply Or.inr
        refine ⟨false, e, hemin, hemax, m, hmlo, hmhi, ?_⟩
        simpa [hzeq]
  · rcases hs with ⟨s, m, hmlo, hmhi, hzeq⟩
    cases s with
    | false =>
        apply Or.inr
        refine ⟨true, m, hmlo, hmhi, ?_⟩
        simpa [hzeq]
    | true =>
        apply Or.inr
        refine ⟨false, m, hmlo, hmhi, ?_⟩
        simpa [hzeq]

private theorem binaryFloat_value_quantum (p : ℕ) (emin : ℤ) (d m : ℕ) :
    (m : ℝ) * (2 : ℝ) ^ (emin + (d : ℤ) - (p : ℤ) + 1) =
      ((m * 2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ (emin - (p : ℤ) + 1) := by
  have hexp : emin + (d : ℤ) - (p : ℤ) + 1 = (emin - (p : ℤ) + 1) + (d : ℤ) := by omega
  rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [zpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

private theorem nat_two_pow_mono (a b : ℕ) (hab : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction b generalizing a with
  | zero =>
      have : a = 0 := by omega
      subst a
      simp
  | succ b ih =>
      by_cases ha : a ≤ b
      · calc
          2 ^ a ≤ 2 ^ b := ih a ha
          _ ≤ 2 ^ b * 2 := by
            have hpos : 0 < 2 ^ b := by positivity
            omega
          _ = 2 ^ (b + 1) := by rw [Nat.pow_succ]
      · have heq : a = b + 1 := by omega
        subst a
        rfl

private theorem nat_two_pow_strict (a b : ℕ) (hab : a < b) : 2 ^ a < 2 ^ b := by
  have hnext : a + 1 ≤ b := by omega
  have hstep : 2 ^ a < 2 ^ (a + 1) := by
    rw [Nat.pow_succ]
    have hpos : 0 < 2 ^ a := by positivity
    omega
  exact hstep.trans_le (nat_two_pow_mono (a + 1) b hnext)

private theorem binaryFloat_close_sub_mem
    {p : ℕ} {emin emax : ℤ} (hp : 1 ≤ p) (he : emin ≤ emax)
    {a b : ℝ} (haF : a ∈ binaryFloatSystem p emin emax hp he)
    (hbF : b ∈ binaryFloatSystem p emin emax hp he)
    (haPos : 0 < a) (hbPos : 0 < b) (hba : b ≤ a) (hab : a ≤ 2 * b) :
    a - b ∈ binaryFloatSystem p emin emax hp he := by
  rcases binaryFloat_positive_repr hp he haF haPos with
    ⟨da, hda, ma, hma0, hmaLt, hmaNorm, haeq⟩
  rcases binaryFloat_positive_repr hp he hbF hbPos with
    ⟨db, hdb, mb, hmb0, hmbLt, hmbNorm, hbeq⟩
  let A : ℕ := ma * 2 ^ da
  let B : ℕ := mb * 2 ^ db
  let q : ℝ := (2 : ℝ) ^ (emin - (p : ℤ) + 1)
  have hqpos : 0 < q := by positivity
  have hAeq : a = (A : ℝ) * q := by
    dsimp [A, q]
    rw [haeq, binaryFloat_value_quantum]
  have hBeq : b = (B : ℝ) * q := by
    dsimp [B, q]
    rw [hbeq, binaryFloat_value_quantum]
  have hBLeAReal : (B : ℝ) ≤ (A : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hqpos).mp
    calc
      (B : ℝ) * q = b := hBeq.symm
      _ ≤ a := hba
      _ = (A : ℝ) * q := hAeq
  have hBLeA : B ≤ A := by exact_mod_cast hBLeAReal
  have hA2BReal : (A : ℝ) ≤ 2 * (B : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hqpos).mp
    calc
      (A : ℝ) * q = a := hAeq.symm
      _ ≤ 2 * b := hab
      _ = (2 * (B : ℝ)) * q := by rw [hBeq]; ring
  have hA2B : A ≤ 2 * B := by exact_mod_cast hA2BReal
  have hdbLeDa : db ≤ da := by
    by_contra hnot
    have hlt : da < db := by omega
    have hmbNorm : 2 ^ (p - 1) ≤ mb := by
      rcases hmbNorm with hnorm | hzero
      · exact hnorm
      · subst db
        omega
    have hpow : 2 ^ (da + 1) ≤ 2 ^ db :=
      nat_two_pow_mono (da + 1) db (by omega)
    have hP : 2 ^ (p - 1) * 2 = 2 ^ p := by
      calc
        2 ^ (p - 1) * 2 = 2 ^ (p - 1 + 1) := by rw [Nat.pow_succ]
        _ = 2 ^ p := by rw [Nat.sub_add_cancel hp]
    have hAupper : A < 2 ^ p * 2 ^ da := by
      dsimp [A]
      exact Nat.mul_lt_mul_of_pos_right hmaLt (by positivity)
    have hBbase : 2 ^ (p - 1) * 2 ^ (da + 1) ≤ B := by
      dsimp [B]
      exact Nat.mul_le_mul hmbNorm hpow
    have hpredprod : 2 ^ (p - 1) * 2 ^ (da + 1) = 2 ^ p * 2 ^ da := by
      calc
        2 ^ (p - 1) * 2 ^ (da + 1) = (2 ^ (p - 1) * 2) * 2 ^ da := by rw [Nat.pow_succ]; ring
        _ = 2 ^ p * 2 ^ da := by rw [hP]
    have hBlower : 2 ^ p * 2 ^ da ≤ B := by
      rw [← hpredprod]
      exact hBbase
    have : A < B := lt_of_lt_of_le hAupper hBlower
    omega
  have hdaLeDbSucc : da ≤ db + 1 := by
    by_contra hnot
    have hgap : db + 2 ≤ da := by omega
    have hmaNorm : 2 ^ (p - 1) ≤ ma := by
      rcases hmaNorm with hnorm | hzero
      · exact hnorm
      · subst da
        omega
    have hpow : 2 ^ (db + 2) ≤ 2 ^ da := nat_two_pow_mono (db + 2) da hgap
    have hP : 2 ^ (p - 1) * 2 = 2 ^ p := by
      calc
        2 ^ (p - 1) * 2 = 2 ^ (p - 1 + 1) := by rw [Nat.pow_succ]
        _ = 2 ^ p := by rw [Nat.sub_add_cancel hp]
    have hPplus : 2 ^ (p - 1) * 4 = 2 ^ (p + 1) := by
      calc
        2 ^ (p - 1) * 4 = (2 ^ (p - 1) * 2) * 2 := by ring
        _ = 2 ^ p * 2 := by rw [hP]
        _ = 2 ^ (p + 1) := by rw [Nat.pow_succ]
    have hAbase : 2 ^ (p - 1) * 2 ^ (db + 2) ≤ A := by
      dsimp [A]
      exact Nat.mul_le_mul hmaNorm hpow
    have hpredprod : 2 ^ (p - 1) * 2 ^ (db + 2) = 2 ^ (p + 1) * 2 ^ db := by
      calc
        2 ^ (p - 1) * 2 ^ (db + 2) = (2 ^ (p - 1) * 4) * 2 ^ db := by rw [Nat.pow_add]; norm_num; ring
        _ = 2 ^ (p + 1) * 2 ^ db := by rw [hPplus]
    have hAlower : 2 ^ (p + 1) * 2 ^ db ≤ A := by
      rw [← hpredprod]
      exact hAbase
    have hmul : 2 * mb < 2 * 2 ^ p := by omega
    have hmul' : (2 * mb) * 2 ^ db < (2 * 2 ^ p) * 2 ^ db :=
      Nat.mul_lt_mul_of_pos_right hmul (by positivity)
    have hBupper : 2 * B < 2 ^ (p + 1) * 2 ^ db := by
      calc
        2 * B = (2 * mb) * 2 ^ db := by dsimp [B]; ring
        _ < (2 * 2 ^ p) * 2 ^ db := hmul'
        _ = 2 ^ (p + 1) * 2 ^ db := by rw [Nat.pow_succ]; ring
    have : 2 * B < A := hBupper.trans_le hAlower
    omega
  have hBform : (B : ℝ) = (mb : ℝ) * (2 : ℝ) ^ db := by simp [B, Nat.cast_mul, Nat.cast_pow]
  by_cases hsame : da = db
  · have hAform : (A : ℝ) = (ma : ℝ) * (2 : ℝ) ^ db := by simp [A, hsame, Nat.cast_mul, Nat.cast_pow]
    have hpowpos : 0 < (2 : ℝ) ^ db := by positivity
    have hcoeff : (mb : ℝ) ≤ (ma : ℝ) := by
      apply (mul_le_mul_iff_of_pos_right hpowpos).mp
      calc
        (mb : ℝ) * (2 : ℝ) ^ db = (B : ℝ) := hBform.symm
        _ ≤ (A : ℝ) := hBLeAReal
        _ = (ma : ℝ) * (2 : ℝ) ^ db := hAform
    have hmbLeMa : mb ≤ ma := by exact_mod_cast hcoeff
    let c : ℕ := ma - mb
    have hc0 : 0 ≤ c := by dsimp [c]; omega
    have hcLt : c < 2 ^ p := by dsimp [c]; omega
    have hcCast : (c : ℝ) = (ma : ℝ) - (mb : ℝ) := by
      simp [c, Nat.cast_sub hmbLeMa]
    have hdelta : a - b = (c : ℝ) * (2 : ℝ) ^ (emin + (db : ℤ) - (p : ℤ) + 1) := by
      calc
        a - b = (ma : ℝ) * (2 : ℝ) ^ (emin + (da : ℤ) - (p : ℤ) + 1) -
            (mb : ℝ) * (2 : ℝ) ^ (emin + (db : ℤ) - (p : ℤ) + 1) := by rw [haeq, hbeq]
        _ = ((ma : ℝ) - (mb : ℝ)) * (2 : ℝ) ^ (emin + (db : ℤ) - (p : ℤ) + 1) := by rw [hsame]; ring
        _ = (c : ℝ) * (2 : ℝ) ^ (emin + (db : ℤ) - (p : ℤ) + 1) := by rw [hcCast]
    rw [hdelta]
    by_cases hczero : c = 0
    · rw [hczero]
      simp [binaryFloatSystem]
    · have hcPos : 1 ≤ c := by omega
      exact binaryFloat_scale_mem hp he db hdb c hcPos hcLt
  · have hsucc : da = db + 1 := by omega
    have hAform : (A : ℝ) = (2 * (ma : ℝ)) * (2 : ℝ) ^ db := by
      simp [A, hsucc, Nat.cast_mul, Nat.cast_pow, Nat.pow_succ]
      ring
    have hpowpos : 0 < (2 : ℝ) ^ db := by positivity
    have hcoeffLower : (mb : ℝ) ≤ 2 * (ma : ℝ) := by
      apply (mul_le_mul_iff_of_pos_right hpowpos).mp
      calc
        (mb : ℝ) * (2 : ℝ) ^ db = (B : ℝ) := hBform.symm
        _ ≤ (A : ℝ) := hBLeAReal
        _ = (2 * (ma : ℝ)) * (2 : ℝ) ^ db := hAform
    have hmbLe2ma : mb ≤ 2 * ma := by exact_mod_cast hcoeffLower
    have hcoeffUpper : 2 * (ma : ℝ) ≤ 2 * (mb : ℝ) := by
      apply (mul_le_mul_iff_of_pos_right hpowpos).mp
      calc
        (2 * (ma : ℝ)) * (2 : ℝ) ^ db = (A : ℝ) := hAform.symm
        _ ≤ 2 * (B : ℝ) := hA2BReal
        _ = (2 * (mb : ℝ)) * (2 : ℝ) ^ db := by rw [hBform]; ring
    have hmaLe : ma ≤ mb := by exact_mod_cast (show (ma : ℝ) ≤ (mb : ℝ) by linarith)
    let c : ℕ := 2 * ma - mb
    have hc0 : 0 ≤ c := by dsimp [c]; omega
    have hcLt : c < 2 ^ p := by dsimp [c]; omega
    have hcCast : (c : ℝ) = 2 * (ma : ℝ) - (mb : ℝ) := by
      simp [c, Nat.cast_sub hmbLe2ma]
    have hscaleSucc : (2 : ℝ) ^ (emin + ((db + 1 : ℕ) : ℤ) - (p : ℤ) + 1) =
        (2 : ℝ) ^ (emin + (db : ℤ) - (p : ℤ) + 1) * 2 := by
      rw [show emin + ((db + 1 : ℕ) : ℤ) - (p : ℤ) + 1 =
        (emin + (db : ℤ) - (p : ℤ) + 1) + 1 by omega, two_zpow_add_one]
    have hdelta : a - b = (c : ℝ) * (2 : ℝ) ^ (emin + (db : ℤ) - (p : ℤ) + 1) := by
      calc
        a - b = (ma : ℝ) * (2 : ℝ) ^ (emin + (da : ℤ) - (p : ℤ) + 1) -
            (mb : ℝ) * (2 : ℝ) ^ (emin + (db : ℤ) - (p : ℤ) + 1) := by rw [haeq, hbeq]
        _ = (2 * (ma : ℝ) - (mb : ℝ)) * (2 : ℝ) ^ (emin + (db : ℤ) - (p : ℤ) + 1) := by
          rw [hsucc, hscaleSucc]
          ring
        _ = (c : ℝ) * (2 : ℝ) ^ (emin + (db : ℤ) - (p : ℤ) + 1) := by rw [hcCast]
    rw [hdelta]
    by_cases hczero : c = 0
    · rw [hczero]
      simp [binaryFloatSystem]
    · have hcPos : 1 ≤ c := by omega
      exact binaryFloat_scale_mem hp he db hdb c hcPos hcLt

/-- If two positive represented numbers differ by at most a factor of two, their
subtraction is represented exactly; any rounding map that fixes represented values
therefore leaves the subtraction unchanged. -/
@[book_ref "na-lem-sterbenz"]
theorem sterbenz_exact_subtraction {p : ℕ} {emin emax : ℤ}
    (hp : 1 ≤ p) (he : emin ≤ emax) {x y : ℝ}
    (hx : x ∈ binaryFloatSystem p emin emax hp he)
    (hy : y ∈ binaryFloatSystem p emin emax hp he)
    (hpositive : 0 < y / 2) (hcloseLower : y / 2 ≤ x) (hcloseUpper : x ≤ 2 * y) :
    x - y ∈ binaryFloatSystem p emin emax hp he := by
  have hypos : 0 < y := by linarith
  have hxpos : 0 < x := by linarith
  have hyLe2x : y ≤ 2 * x := by linarith
  by_cases hyx : y ≤ x
  · exact binaryFloat_close_sub_mem hp he hx hy hxpos hypos hyx hcloseUpper
  · have hxy : x ≤ y := by linarith
    have hclose : y ≤ 2 * x := hyLe2x
    have hmem := binaryFloat_close_sub_mem hp he hy hx hypos hxpos hxy hclose
    have hsub : x - y = -(y - x) := by ring
    rw [hsub]
    exact binaryFloat_neg_mem hp he hmem

/-- Exact rounding fixes the Sterbenz subtraction because the exact difference is
represented in the same binary system. -/
@[book_ref "na-lem-sterbenz"]
theorem sterbenz_exact_subtraction_rounding {p : ℕ} {emin emax : ℤ}
    (hp : 1 ≤ p) (he : emin ≤ emax) {fl : ℝ → ℝ}
    (hfl : ∀ z, z ∈ binaryFloatSystem p emin emax hp he → fl z = z)
    {x y : ℝ} (hx : x ∈ binaryFloatSystem p emin emax hp he)
    (hy : y ∈ binaryFloatSystem p emin emax hp he)
    (hpositive : 0 < y / 2) (hcloseLower : y / 2 ≤ x) (hcloseUpper : x ≤ 2 * y) :
    fl (x - y) = x - y := by
  exact hfl (x - y)
    (sterbenz_exact_subtraction hp he hx hy hpositive hcloseLower hcloseUpper)

/-- The unit roundoff for a precision of `p` binary significand bits. -/
@[book_ref "na-def-float"]
noncomputable def unitRoundoff (p : ℕ) : ℝ := (2 : ℝ) ^ (-(p : ℤ))

/-- The distance from one to the next larger normalized binary value. -/
@[book_ref "na-def-float"]
noncomputable def machineEpsilon (p : ℕ) : ℝ := (2 : ℝ) ^ (1 - (p : ℤ))

/-- The toy system has precision three, unit roundoff `1/8`, and machine epsilon `1/4`. -/
@[book_ref "na-ex-toy-float"]
theorem toy_precision_values : unitRoundoff 3 = 1 / 8 ∧ machineEpsilon 3 = 1 / 4 := by
  norm_num [unitRoundoff, machineEpsilon]

/-- The binary64 precision gives unit roundoff `2^-53` and epsilon `2^-52`. -/
@[book_ref "na-ex-toy-float"]
theorem binary64_precision_values :
    unitRoundoff 53 = 1 / (2 ^ 53 : ℝ) ∧ machineEpsilon 53 = 1 / (2 ^ 52 : ℝ) := by
  norm_num [unitRoundoff, machineEpsilon]

/-- The toy example's two stated distances and its normal-range relative error. -/
@[book_ref "na-ex-toy-float"]
theorem toy_rounding_error_arithmetic :
    |(11 : ℝ) / 10 - 1| = 1 / 10 ∧
      |(11 : ℝ) / 10 - 5 / 4| = 3 / 20 ∧
      |1 - (11 : ℝ) / 10| / |(11 : ℝ) / 10| = 1 / 11 ∧
      1 / 11 < unitRoundoff 3 := by
  norm_num [unitRoundoff]

/-- Absolute forward error between an exact target and its computed approximation. -/
@[book_ref "na-def-forward-error"]
def absoluteForwardError (x xhat : ℝ) : ℝ := |xhat - x|

/-- Relative forward error, defined only for a nonzero exact target. -/
@[book_ref "na-def-forward-error"]
noncomputable def relativeForwardError (x xhat : ℝ) (_hx : x ≠ 0) : ℝ := |xhat - x| / |x|

/-- The mixed absolute-relative accuracy test stated in the chapter. -/
@[book_ref "na-def-forward-error"]
def meetsMixedTolerance (x xhat tauAbs tauRel : ℝ) : Prop :=
  |xhat - x| ≤ tauAbs + tauRel * |x|

/-- The four basic arithmetic operations used by the standard floating-point model. -/
inductive BasicOperation where
  | add
  | sub
  | mul
  | div
  deriving DecidableEq

namespace BasicOperation

/-- Interpret one of the four basic operations on real operands. -/
noncomputable def apply : BasicOperation → ℝ → ℝ → ℝ
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .div, x, y => x / y

end BasicOperation

/-- Each in-range basic operation admits forward and reciprocal relative perturbations
bounded by the unit roundoff, and square root admits the forward form. -/
@[book_ref "na-def-standard-model"]
def standardModel (F : Set ℝ) (Nmin Nmax u : ℝ) (fl : ℝ → ℝ) : Prop :=
  (∀ x ∈ F, ∀ y ∈ F, ∀ op : BasicOperation,
    (op ≠ .div ∨ y ≠ 0) →
    (op.apply x y = 0 ∨ Nmin ≤ |op.apply x y| ∧ |op.apply x y| ≤ Nmax) →
      (∃ δ : ℝ, |δ| ≤ u ∧ fl (op.apply x y) = op.apply x y * (1 + δ)) ∧
        ∃ θ : ℝ, |θ| ≤ u ∧ fl (op.apply x y) = op.apply x y / (1 + θ)) ∧
  (∀ x ∈ F, (x = 0 ∨ Nmin ≤ x ∧ x ≤ Nmax) →
      ∃ δ : ℝ, |δ| ≤ u ∧ fl (Real.sqrt x) = Real.sqrt x * (1 + δ))

/-- The gamma factor used in the accumulation and summation bounds. -/
@[book_ref "na-lem-gamma"]
noncomputable def gamma (k : ℕ) (u : ℝ) : ℝ := ((k : ℝ) * u) / (1 - (k : ℝ) * u)

/-- For binary64 and one thousand terms, `gamma_999` lies in the displayed narrow
interval around `1.11 × 10^-13`. -/
@[book_ref "na-ex-1-1"]
theorem binary64_gamma_999_estimate :
    11 / (10 : ℝ) ^ 14 < gamma 999 (unitRoundoff 53) ∧
      gamma 999 (unitRoundoff 53) < 112 / (10 : ℝ) ^ 15 := by
  norm_num [gamma, unitRoundoff]

/-- The exact relative-error identity for subtracting perturbed inputs when their
subtraction is itself exact. -/
@[book_ref "na-def-cancellation"]
theorem cancellation_relative_error_identity {a b ah bh flDiff δa δb : ℝ}
    (ha : ah = a * (1 + δa)) (hb : bh = b * (1 + δb))
    (hfl : flDiff = ah - bh) (hab : a ≠ b) :
    (flDiff - (a - b)) / (a - b) = (a * δa - b * δb) / (a - b) := by
  rw [hfl, ha, hb]
  have hdiff : a - b ≠ 0 := sub_ne_zero.mpr hab
  field_simp [hdiff]
  ring

/-- The Kahan update on values in a representable set, with every arithmetic result
rounded back into that set by `fl`. -/
@[book_ref "na-def-kahan"]
def kahanStep {F : Set ℝ} (fl : ℝ → {x : ℝ // x ∈ F})
    (x : {x : ℝ // x ∈ F}) (state : {x : ℝ // x ∈ F} × {x : ℝ // x ∈ F}) :
    {x : ℝ // x ∈ F} × {x : ℝ // x ∈ F} :=
  let y := fl (x.val - state.2.val)
  let t := fl (state.1.val + y.val)
  let c := fl ((fl (t.val - state.1.val)).val - y.val)
  (t, c)

/-- Run Kahan compensated summation from zero sum and zero compensation. -/
@[book_ref "na-def-kahan"]
def kahanSummation {F : Set ℝ} (fl : ℝ → {x : ℝ // x ∈ F})
    (hzero : (0 : ℝ) ∈ F) (xs : List {x : ℝ // x ∈ F}) :
    {x : ℝ // x ∈ F} × {x : ℝ // x ∈ F} :=
  xs.foldl (fun state x => kahanStep fl x state) (⟨0, hzero⟩, ⟨0, hzero⟩)

/-- The two parenthesizations in the example have the same exact real sum. -/
@[book_ref "na-ex-sum-order" "na-ex-1-3"]
theorem exact_real_sum_order_example :
    ((10 : ℝ) ^ 16 + (-(10 : ℝ) ^ 16)) + 1 = 1 ∧
      (10 : ℝ) ^ 16 + ((-(10 : ℝ) ^ 16) + 1) = 1 := by
  constructor <;> ring

/-- The Vieta-based reconstruction has exact product `c/a` whenever `a` and `q` are nonzero. -/
@[book_ref "na-ex-quadratic"]
theorem stable_quadratic_roots_product {a c q : ℝ} (ha : a ≠ 0) (hq : q ≠ 0) :
    (q / a) * (c / q) = c / a := by
  field_simp [ha, hq]

/-- The displayed large and small roots in the example multiply to one exactly. -/
@[book_ref "na-ex-quadratic" "na-ex-1-2"]
theorem displayed_quadratic_roots_product :
    (-(10 : ℝ) ^ 16) * (-(10 : ℝ) ^ 16)⁻¹ = 1 := by
  field_simp

/-- Rationalizing a difference of square roots gives the exact algebraic identity in
the cancellation-avoidance example. -/
@[book_ref "na-ex-identities"]
theorem rationalized_sqrt_difference (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (x + 1) - Real.sqrt x = 1 / (Real.sqrt (x + 1) + Real.sqrt x) := by
  have hx1 : 0 ≤ x + 1 := by linarith
  have hx1pos : 0 < x + 1 := by linarith
  have hsum : Real.sqrt (x + 1) + Real.sqrt x ≠ 0 := by
    have hsqrtpos : 0 < Real.sqrt (x + 1) := Real.sqrt_pos.2 hx1pos
    have hsqrtnonneg : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
    linarith [hsqrtnonneg]
  field_simp [hsum]
  nlinarith [Real.sq_sqrt hx1, Real.sq_sqrt hx]

/-- The half-angle identity replaces `1 - cos θ` with a square and is exact over the
real numbers. -/
@[book_ref "na-ex-identities"]
theorem one_sub_cos_half_angle (θ : ℝ) :
    1 - Real.cos θ = 2 * (Real.sin (θ / 2)) ^ 2 := by
  have h := Real.cos_two_mul_eq_one_sub (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  linarith

/-- A one-step identity used to close the standard summation-error induction. -/
private theorem gamma_succ_bound {k : ℕ} {u : ℝ} (hu : 0 ≤ u)
    (hnext : (((k + 1 : ℕ) : ℝ) * u) < 1) :
    gamma k u + u * (1 + gamma k u) ≤ gamma (k + 1) u ∧
      u ≤ gamma (k + 1) u := by
  have hkcast : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
  have hk : (k : ℝ) * u < 1 := by
    exact (mul_le_mul_of_nonneg_right hkcast hu).trans_lt hnext
  have hden : 0 < 1 - (k : ℝ) * u := by linarith
  have hdenNext : 0 < 1 - ((k + 1 : ℕ) : ℝ) * u := by linarith
  have hrec : gamma k u + u * (1 + gamma k u) =
      (((k + 1 : ℕ) : ℝ) * u) / (1 - (k : ℝ) * u) := by
    dsimp [gamma]
    push_cast
    field_simp [ne_of_gt hden]
    ring
  have hnextEq : gamma (k + 1) u =
      (((k + 1 : ℕ) : ℝ) * u) / (1 - ((k + 1 : ℕ) : ℝ) * u) := by rfl
  have hnum : 0 ≤ ((k + 1 : ℕ) : ℝ) * u := mul_nonneg (by positivity) hu
  have hdenOrder : 1 - ((k + 1 : ℕ) : ℝ) * u ≤ 1 - (k : ℝ) * u := by
    have hmul : (k : ℝ) * u ≤ ((k + 1 : ℕ) : ℝ) * u := mul_le_mul_of_nonneg_right hkcast hu
    linarith
  have hratio : (((k + 1 : ℕ) : ℝ) * u) / (1 - (k : ℝ) * u) ≤
      (((k + 1 : ℕ) : ℝ) * u) / (1 - ((k + 1 : ℕ) : ℝ) * u) := by
    rw [div_le_div_iff₀ hden hdenNext]
    exact mul_le_mul_of_nonneg_left hdenOrder hnum
  have hscale : 1 ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  have huLe : u ≤ ((k + 1 : ℕ) : ℝ) * u := by simpa using mul_le_mul_of_nonneg_right hscale hu
  have hdenLeOne : 1 - ((k + 1 : ℕ) : ℝ) * u ≤ 1 := by linarith [mul_nonneg (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ)) hu]
  have huRatio : u ≤ (((k + 1 : ℕ) : ℝ) * u) / (1 - ((k + 1 : ℕ) : ℝ) * u) := by
    rw [le_div_iff₀ hdenNext]
    exact (mul_le_mul_of_nonneg_left hdenLeOne hu).trans (by simpa using huLe)
  constructor
  · rw [hrec, hnextEq]
    exact hratio
  · rw [hnextEq]
    exact huRatio

/-- Sequential left-to-right summation satisfies the standard `gamma_(n-1)` error bound. -/
@[book_ref "na-thm-sum"]
theorem sequential_summation_error_bound {F : Set ℝ} {Nmin Nmax u : ℝ} {fl : ℝ → ℝ}
    (hmodel : standardModel F Nmin Nmax u fl) (n : ℕ) (hn : 1 ≤ n)
    (x s : ℕ → ℝ) (hu : 0 ≤ u)
    (hxF : ∀ i, i < n → x i ∈ F)
    (hsF : ∀ k, 1 ≤ k → k ≤ n → s k ∈ F)
    (hbase : s 1 = x 0)
    (hstep : ∀ k, 1 ≤ k → k < n →
      s (k + 1) = fl (s k + x k) ∧
        (s k + x k = 0 ∨ Nmin ≤ |s k + x k| ∧ |s k + x k| ≤ Nmax))
    (hnu : (((n - 1 : ℕ) : ℝ) * u) < 1) :
    |s n - (∑ i ∈ Finset.range n, x i)| ≤
      gamma (n - 1) u * (∑ i ∈ Finset.range n, |x i|) := by
  let S : ℕ → ℝ := fun m => ∑ i ∈ Finset.range m, x i
  let A : ℕ → ℝ := fun m => ∑ i ∈ Finset.range m, |x i|
  have hAn (m : ℕ) : 0 ≤ A m := by
    dsimp [A]
    exact Finset.sum_nonneg fun i hi => abs_nonneg _
  have hSabs (m : ℕ) : |S m| ≤ A m := by
    dsimp [S, A]
    exact Finset.abs_sum_le_sum_abs _ _
  have hSsucc (m : ℕ) : S (m + 1) = S m + x m := by
    simp [S, Finset.sum_range_succ]
  have hAsucc (m : ℕ) : A (m + 1) = A m + |x m| := by
    simp [A, Finset.sum_range_succ]
  have hboundInd : ∀ k, k + 1 ≤ n →
      |s (k + 1) - S (k + 1)| ≤ gamma k u * A (k + 1) := by
    intro k
    induction k with
    | zero =>
        intro hk
        simp [S, A, hbase, gamma]
    | succ k ih =>
        intro hk
        have hkfinal : k + 2 ≤ n := by omega
        have hprev : |s (k + 1) - S (k + 1)| ≤ gamma k u * A (k + 1) := ih (by omega)
        have hround := hstep (k + 1) (by omega) (by omega)
        have hstateF : s (k + 1) ∈ F := hsF (k + 1) (by omega) (by omega)
        have hxFnext : x (k + 1) ∈ F := hxF (k + 1) (by omega)
        have hrange : BasicOperation.add.apply (s (k + 1)) (x (k + 1)) = 0 ∨
            Nmin ≤ |BasicOperation.add.apply (s (k + 1)) (x (k + 1))| ∧
              |BasicOperation.add.apply (s (k + 1)) (x (k + 1))| ≤ Nmax := by
          simpa [BasicOperation.apply] using hround.2
        have hmodelStep := hmodel.1 (s (k + 1)) hstateF (x (k + 1)) hxFnext
          BasicOperation.add (Or.inl (by decide)) hrange
        rcases hmodelStep.1 with ⟨δ, hδ, hfl⟩
        have hfl' : fl (s (k + 1) + x (k + 1)) =
            (s (k + 1) + x (k + 1)) * (1 + δ) := by
          simpa [BasicOperation.apply] using hfl
        have hArec : A (k + 2) = A (k + 1) + |x (k + 1)| := by
          simpa using hAsucc (k + 1)
        have hSrec : S (k + 2) = S (k + 1) + x (k + 1) := by
          simpa using hSsucc (k + 1)
        have hstateBound : |s (k + 1)| ≤ (1 + gamma k u) * A (k + 1) := by
          calc
            |s (k + 1)| = |(s (k + 1) - S (k + 1)) + S (k + 1)| := by congr 1 <;> ring
            _ ≤ |s (k + 1) - S (k + 1)| + |S (k + 1)| := abs_add_le _ _
            _ ≤ gamma k u * A (k + 1) + A (k + 1) := add_le_add hprev (hSabs _)
            _ = (1 + gamma k u) * A (k + 1) := by ring
        have herrorId : s (k + 2) - S (k + 2) =
            (s (k + 1) - S (k + 1)) + δ * (s (k + 1) + x (k + 1)) := by
          rw [hround.1, hfl', hSrec]
          ring
        have hnextGamma : (((k + 1 : ℕ) : ℝ) * u) < 1 := by
          have hkNat : k + 1 ≤ n - 1 := by omega
          have hkReal : ((k + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hkNat
          exact (mul_le_mul_of_nonneg_right hkReal hu).trans_lt hnu
        have hgamma := gamma_succ_bound hu hnextGamma
        have hnew : |s (k + 2) - S (k + 2)| ≤ gamma (k + 1) u * A (k + 2) := by
          calc
            |s (k + 2) - S (k + 2)| = |(s (k + 1) - S (k + 1)) + δ * (s (k + 1) + x (k + 1))| := by rw [herrorId]
            _ ≤ |s (k + 1) - S (k + 1)| + |δ * (s (k + 1) + x (k + 1))| := abs_add_le _ _
            _ ≤ |s (k + 1) - S (k + 1)| + u * |s (k + 1) + x (k + 1)| := by
              rw [abs_mul]
              exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hδ (abs_nonneg _))
            _ ≤ gamma k u * A (k + 1) + u * (|s (k + 1)| + |x (k + 1)|) := by
              apply add_le_add hprev
              exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hu
            _ ≤ gamma k u * A (k + 1) + u * ((1 + gamma k u) * A (k + 1) + |x (k + 1)|) := by
              exact add_le_add (le_refl _)
                (mul_le_mul_of_nonneg_left (add_le_add hstateBound (le_refl _)) hu)
            _ = (gamma k u + u * (1 + gamma k u)) * A (k + 1) + u * |x (k + 1)| := by ring
            _ ≤ gamma (k + 1) u * A (k + 1) + gamma (k + 1) u * |x (k + 1)| := by
              exact add_le_add
                (mul_le_mul_of_nonneg_right hgamma.1 (hAn (k + 1)))
                (mul_le_mul_of_nonneg_right hgamma.2 (abs_nonneg _))
            _ = gamma (k + 1) u * (A (k + 1) + |x (k + 1)|) := by ring
            _ = gamma (k + 1) u * A (k + 2) := by rw [← hArec]
        simpa using hnew
  have hfinal : |s ((n - 1) + 1) - S ((n - 1) + 1)| ≤
      gamma (n - 1) u * A ((n - 1) + 1) := hboundInd (n - 1) (by omega)
  simpa [S, A, Nat.sub_add_cancel hn] using hfinal

end NumericalAnalysis.FloatingPointArithmetic

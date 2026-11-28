module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace TheoreticalComputerScience.ModernCryptoSNARKsMPCPairings

open Polynomial
open scoped BigOperators

/-- Algebraic laws needed from a bilinear pairing; cryptographic hardness is kept separate. -/
structure BilinearPairing (G1 G2 GT : Type*) [Group G1] [Group G2] [Group GT] where
  pairing : G1 → G2 → GT
  pairing_zpow_left : ∀ (x : G1) (y : G2) (n : ℤ), pairing (x ^ n) y = pairing x y ^ n
  pairing_zpow_right : ∀ (x : G1) (y : G2) (n : ℤ), pairing x (y ^ n) = pairing x y ^ n

/-- BLS signatures verify by bilinearity: `e(H(m)^sk,g₂)=e(H(m),g₂^sk)`. -/
@[book_ref "p16-mcr-thm-bls"]
theorem bls_signature_completeness {G1 G2 GT : Type*} [Group G1] [Group G2] [Group GT]
    (P : BilinearPairing G1 G2 GT) (h : G1) (g2 : G2) (sk : ℤ) :
    P.pairing (h ^ sk) g2 = P.pairing h (g2 ^ sk) := by
  rw [P.pairing_zpow_left, P.pairing_zpow_right]

/-- The two Boneh--Franklin encapsulations derive the same pairing key. -/
theorem bonehFranklin_shared_secret {G1 G2 GT : Type*} [Group G1] [Group G2] [Group GT]
    (P : BilinearPairing G1 G2 GT) (h : G1) (g2 : G2) (s t : ℤ) :
    P.pairing (h ^ s) (g2 ^ t) = (P.pairing h (g2 ^ s)) ^ t := by
  calc
    P.pairing (h ^ s) (g2 ^ t) = (P.pairing h (g2 ^ t)) ^ s :=
      P.pairing_zpow_left h (g2 ^ t) s
    _ = ((P.pairing h g2) ^ t) ^ s := by rw [P.pairing_zpow_right]
    _ = (P.pairing h g2) ^ (t * s) := by rw [← zpow_mul]
    _ = (P.pairing h g2) ^ (s * t) := by rw [Int.mul_comm t s]
    _ = (P.pairing h (g2 ^ s)) ^ t := by rw [P.pairing_zpow_right, ← zpow_mul]

/-- BasicIdent decryption recovers every bit because its two masks coincide. -/
@[book_ref "p16-mcr-thm-bf-ibe"]
theorem bonehFranklin_ibe_correct {G1 G2 GT : Type*} [Group G1] [Group G2] [Group GT]
    {ell : ℕ} (P : BilinearPairing G1 G2 GT) (H1 : G1) (g2 : G2)
    (s t : ℤ) (H2 : GT → Fin ell → ZMod 2) (message : Fin ell → ZMod 2) :
    (fun i => (message i + H2 ((P.pairing H1 (g2 ^ s)) ^ t) i) +
      H2 (P.pairing (H1 ^ s) (g2 ^ t)) i) = message := by
  have hkey := bonehFranklin_shared_secret P H1 g2 s t
  have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
  funext i
  rw [hkey]
  calc
    (message i + H2 ((P.pairing H1 (g2 ^ s)) ^ t) i) +
        H2 ((P.pairing H1 (g2 ^ s)) ^ t) i =
        message i + (2 : ZMod 2) * H2 ((P.pairing H1 (g2 ^ s)) ^ t) i := by ring
    _ = message i := by rw [htwo]; simp

/-- KZG opening completeness: the evaluation difference has the required linear factor. -/
@[book_ref "p16-mcr-thm-kzg"]
theorem kzg_polynomial_opening_quotient {F : Type*} [Field F] (f : Polynomial F) (z : F) :
    ∃ q : Polynomial F, f - C (f.eval z) = (X - C z) * q := by
  have hdiv : X - C z ∣ f - C (f.eval z) := Polynomial.X_sub_C_dvd_sub_C_eval (p := f) (a := z)
  rcases hdiv with ⟨q, hq⟩
  exact ⟨q, hq⟩

/-- Two distinct valid KZG openings reveal the toxic evaluation point algebraically. -/
@[book_ref "p16-mcr-thm-kzg"]
theorem kzg_evaluation_binding_extraction {F : Type*} [Field F]
    (s z c y y' w w' : F)
    (hvalid : c - y = w * (s - z))
    (hvalid' : c - y' = w' * (s - z)) (hy : y ≠ y') :
    w' ≠ w ∧ s = z + (y - y') / (w' - w) := by
  have hrel : y - y' = (w' - w) * (s - z) := by linear_combination hvalid' - hvalid
  have hden : w' - w ≠ 0 := by
    intro hzero
    apply hy
    apply sub_eq_zero.mp
    rw [hrel, hzero]
    simp
  constructor
  · exact sub_ne_zero.mp hden
  · have hquot : (y - y') / (w' - w) = s - z := by
      field_simp [hden]
      exact hrel
    calc
      s = z + (s - z) := by ring
      _ = z + (y - y') / (w' - w) := by rw [← hquot]

/-- Distinct valid KZG opening pairs either force `s = z` or expose the trapdoor relation. -/
@[book_ref "p16-mcr-thm-kzg"]
theorem kzg_distinct_openings_extraction {F : Type*} [Field F]
    (s z c y y' w w' : F)
    (hvalid : c - y = w * (s - z))
    (hvalid' : c - y' = w' * (s - z))
    (hdistinct : y ≠ y' ∨ w ≠ w') :
    s = z ∨ (y ≠ y' ∧ w' ≠ w ∧ s = z + (y - y') / (w' - w)) := by
  have hrel : y - y' = (w' - w) * (s - z) := by linear_combination hvalid' - hvalid
  by_cases hy : y = y'
  · left
    have hw : w' ≠ w := by
      intro heq
      rcases hdistinct with hne | hne
      · exact hne hy
      · exact hne heq.symm
    have hprod : (w' - w) * (s - z) = 0 := by
      rw [← hrel, hy]
      simp
    have hs : s - z = 0 := by
      rcases mul_eq_zero.mp hprod with hzero | hzero
      · exact False.elim (hw (sub_eq_zero.mp hzero))
      · exact hzero
    exact sub_eq_zero.mp hs
  · right
    obtain ⟨hw, hextract⟩ := kzg_evaluation_binding_extraction s z c y y' w w' hvalid hvalid' hy
    exact ⟨hy, hw, hextract⟩

/-- The even and odd coefficient contractions of a polynomial give its FRI split. -/
noncomputable def friEvenPart {F : Type*} [CommSemiring F] (f : Polynomial F) : Polynomial F :=
  Polynomial.contract 2 f

noncomputable def friOddPart {F : Type*} [CommSemiring F] (f : Polynomial F) : Polynomial F :=
  Polynomial.contract 2 f.divX

private theorem coeff_expand_friEvenPart {F : Type*} [CommSemiring F] (f : Polynomial F) (n : ℕ) :
    (Polynomial.expand F 2 (friEvenPart f)).coeff n = if 2 ∣ n then f.coeff n else 0 := by
  rw [Polynomial.coeff_expand (by decide)]
  split_ifs with h
  · rw [friEvenPart, Polynomial.coeff_contract (by decide), Nat.div_mul_cancel h]
  · rfl

private theorem coeff_expand_friOddPart {F : Type*} [CommSemiring F] (f : Polynomial F) (n : ℕ) :
    (Polynomial.expand F 2 (friOddPart f)).coeff n = if 2 ∣ n then f.coeff (n + 1) else 0 := by
  rw [Polynomial.coeff_expand (by decide)]
  split_ifs with h
  · rw [friOddPart, Polynomial.coeff_contract (by decide), Polynomial.coeff_divX, Nat.div_mul_cancel h]
  · rfl

/-- Every polynomial is uniquely split into its even and odd powers. -/
@[book_ref "p16-mcr-prop-fri-folding"]
theorem fri_even_odd_decomposition {F : Type*} [Field F] (f : Polynomial F) :
    f = Polynomial.expand F 2 (friEvenPart f) + X * Polynomial.expand F 2 (friOddPart f) := by
  ext n
  cases n with
  | zero =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero]
      rw [coeff_expand_friEvenPart]
      simp
  | succ n =>
      rw [Polynomial.coeff_add, Polynomial.coeff_X_mul]
      by_cases h : 2 ∣ n + 1
      · have h' : ¬ 2 ∣ n := by omega
        simp [coeff_expand_friEvenPart, coeff_expand_friOddPart, h, h']
      · have h' : 2 ∣ n := by omega
        simp [coeff_expand_friEvenPart, coeff_expand_friOddPart, h, h']

/-- Each half of the FRI decomposition has at most half the input degree. -/
@[book_ref "p16-mcr-prop-fri-folding"]
theorem fri_even_odd_degree_halving {F : Type*} [Field F] (f : Polynomial F) :
    (friEvenPart f).natDegree ≤ f.natDegree / 2 ∧
      (friOddPart f).natDegree ≤ f.natDegree / 2 := by
  constructor
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [friEvenPart, Polynomial.coeff_contract (by decide)]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [friOddPart, Polynomial.coeff_contract (by decide), Polynomial.coeff_divX]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    omega

/-- The exact local FRI fold identity for paired evaluations at `x` and `-x`. -/
@[book_ref "p16-mcr-prop-fri-folding"]
theorem fri_two_point_folding_identity {F : Type*} [Field F]
    (f even odd : Polynomial F) (x alpha : F)
    (hdecomp : f = even.comp (X ^ 2) + X * odd.comp (X ^ 2))
    (hx : x ≠ 0) (h2 : (2 : F) ≠ 0) :
    (f.eval x + f.eval (-x)) / 2 + alpha * (f.eval x - f.eval (-x)) / (2 * x) =
      even.eval (x ^ 2) + alpha * odd.eval (x ^ 2) := by
  have hplus : f.eval x = even.eval (x ^ 2) + x * odd.eval (x ^ 2) := by
    rw [hdecomp]
    simp [Polynomial.eval_comp]
  have hminus : f.eval (-x) = even.eval (x ^ 2) - x * odd.eval (x ^ 2) := by
    rw [hdecomp]
    simp [Polynomial.eval_comp]
    ring
  rw [hplus, hminus]
  field_simp [hx, h2]
  ring

/-- A folded polynomial has no greater degree than either half, hence at most half `deg f`. -/
@[book_ref "p16-mcr-prop-fri-folding"]
theorem fri_folded_degree_halving {F : Type*} [Field F] (f : Polynomial F) (alpha : F) :
    (friEvenPart f + C alpha * friOddPart f).natDegree ≤ f.natDegree / 2 := by
  obtain ⟨he, ho⟩ := fri_even_odd_degree_halving f
  calc
    (friEvenPart f + C alpha * friOddPart f).natDegree ≤
        max (friEvenPart f).natDegree (C alpha * friOddPart f).natDegree := Polynomial.natDegree_add_le _ _
    _ ≤ f.natDegree / 2 := max_le he (by
      calc
        (C alpha * friOddPart f).natDegree ≤ (C alpha).natDegree + (friOddPart f).natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ 0 + f.natDegree / 2 := Nat.add_le_add (by simp) ho
        _ = f.natDegree / 2 := by simp)

/-- Permuting the wire indices leaves Plonk's grand-product factor unchanged. -/
@[book_ref "p16-mcr-prop-groth16-plonk"]
theorem plonk_grand_product_permutation_identity {F ι : Type*} [Field F] [Fintype ι]
    (sigma : Equiv.Perm ι) (wire : ι → F) (point : ι → F) (beta gamma : F) :
    (Finset.univ.prod fun i : ι => wire i + beta * point i + gamma) =
      Finset.univ.prod (fun i : ι => wire (sigma i) + beta * point (sigma i) + gamma) := by
  let factor : ι → F := fun i => wire i + beta * point i + gamma
  change (Finset.univ.prod fun i : ι => factor i) =
    Finset.univ.prod (fun i : ι => factor (sigma i))
  exact (Function.Bijective.prod_comp sigma.bijective factor).symm

/-- Any `t + 1` distinct Shamir evaluation points determine a degree-`≤ t` polynomial. -/
@[book_ref "p16-mcr-thm-shamir"]
theorem shamir_reconstruction_unique {F : Type*} [Field F] {t : ℕ}
    (alpha : Fin (t + 1) → F) (hinj : Function.Injective alpha)
    (f g : Polynomial F) (hf : f.natDegree ≤ t) (hg : g.natDegree ≤ t)
    (hvalues : ∀ i, f.eval (alpha i) = g.eval (alpha i)) : f = g := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq f g hinj hvalues
  simpa using Nat.lt_succ_of_le (max_le hf hg)


end TheoreticalComputerScience.ModernCryptoSNARKsMPCPairings

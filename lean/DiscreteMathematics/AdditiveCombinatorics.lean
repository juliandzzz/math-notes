module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace DiscreteMathematics.AdditiveCombinatorics

open Finset
open scoped Pointwise

/-- The sumset of two finite subsets of an additive group. -/
@[book_ref "p12-ac-def-sumsets"]
def sumset {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) : Finset G :=
  A + B

/-- The difference set of two finite subsets of an additive group. -/
@[book_ref "p12-ac-def-sumsets"]
def differenceSet {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) : Finset G :=
  A - B

/-- The doubling constant, as a nonnegative rational. -/
@[book_ref "p12-ac-def-sumsets"]
def doublingConstant {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) : ℚ≥0 :=
  ((sumset A A).card : ℚ≥0) / A.card

/-- The number of additive quadruples in `A × A × B × B`. -/
@[book_ref "p12-ac-def-sumsets"]
def additiveEnergy {G : Type*} [Add G] [DecidableEq G] (A B : Finset G) : ℕ :=
  Finset.addEnergy A B

/-- The representation function counts pairs with a prescribed sum. -/
@[book_ref "p12-ac-def-sumsets"]
def representationCount {G : Type*} [AddGroup G] [DecidableEq G]
    (A B : Finset G) (x : G) : ℕ :=
  #{ab ∈ A ×ˢ B | ab.1 + ab.2 = x}

/-- Additive energy is the sum of squares of the representation function. -/
@[book_ref "p12-ac-def-sumsets"]
theorem additiveEnergy_eq_sum_representation_sq {G : Type*} [AddGroup G] [DecidableEq G]
    (A B : Finset G) :
    additiveEnergy A B = ∑ x ∈ A + B, representationCount A B x ^ 2 := by
  simpa [additiveEnergy, representationCount] using Finset.addEnergy_eq_sum_sq' A B

/-- Cauchy–Schwarz bounds the energy below in terms of the sumset. -/
@[book_ref "p12-ac-lem-ruzsa"]
theorem energy_sumset_bound {G : Type*} [Add G] [DecidableEq G] (A B : Finset G) :
    A.card ^ 2 * B.card ^ 2 ≤ (A + B).card * additiveEnergy A B := by
  simpa [additiveEnergy] using Finset.le_card_add_mul_addEnergy A B

/-- The representation function sums to the number of ordered pairs. -/
@[book_ref "p12-ac-def-sumsets"]
private theorem sum_representationCount {G : Type*} [AddGroup G] [DecidableEq G]
    (A B : Finset G) :
    (∑ x ∈ A + B, representationCount A B x) = A.card * B.card := by
  calc
    (∑ x ∈ A + B, representationCount A B x) =
        #{ab ∈ A ×ˢ B | ab.1 + ab.2 ∈ A + B} := by
      simpa [representationCount, Finset.addConvolution] using
        (Finset.sum_card_fiberwise_eq_card_filter (A ×ˢ B) (A + B)
          (fun ab : G × G => ab.1 + ab.2))
    _ = A.card * B.card := by
      have hfilter : (A ×ˢ B).filter (fun ab : G × G => ab.1 + ab.2 ∈ A + B) = A ×ˢ B := by
        ext ab
        simp only [Finset.mem_filter, Finset.mem_product]
        constructor
        · exact fun h => h.1
        · intro hab
          exact ⟨hab, Finset.add_mem_add hab.1 hab.2⟩
      simp [hfilter]

/-- Each representation multiplicity is at most either set's size. -/
@[book_ref "p12-ac-lem-ruzsa"]
theorem energy_upper_bound {G : Type*} [AddGroup G] [DecidableEq G]
    (A B : Finset G) :
    additiveEnergy A B ≤ A.card * B.card * min A.card B.card := by
  rw [additiveEnergy_eq_sum_representation_sq]
  calc
    (∑ x ∈ A + B, representationCount A B x ^ 2) ≤
        ∑ x ∈ A + B, representationCount A B x * min A.card B.card := by
      apply Finset.sum_le_sum
      intro x _
      have hrep : representationCount A B x = Finset.addConvolution A B x := rfl
      have hr : representationCount A B x ≤ min A.card B.card := by
        rw [hrep]
        exact le_min Finset.addConvolution_le_card_left Finset.addConvolution_le_card_right
      simpa [pow_two] using Nat.mul_le_mul_left (representationCount A B x) hr
    _ = (∑ x ∈ A + B, representationCount A B x) * min A.card B.card := by
      rw [Finset.sum_mul]
    _ = A.card * B.card * min A.card B.card := by
      rw [sum_representationCount]

/-- Ruzsa's triangle inequality for finite subsets of an abelian group. -/
@[book_ref "p12-ac-lem-ruzsa"]
theorem ruzsa_triangle_inequality {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B C : Finset G) :
    A.card * (B - C).card ≤ (A - B).card * (A - C).card := by
  have hBA : (B - A).card = (A - B).card := by
    have hsets : B - A = -(A - B) := by
      ext x
      simp only [Finset.mem_sub, Finset.mem_neg]
      constructor
      · rintro ⟨b, hb, a, ha, h⟩
        refine ⟨a - b, ⟨a, ha, b, hb, rfl⟩, ?_⟩
        calc
          -(a - b) = b - a := by abel
          _ = x := h
      · rintro ⟨d, ⟨a, ha, b, hb, hab⟩, h⟩
        refine ⟨b, hb, a, ha, ?_⟩
        calc
          b - a = -(a - b) := by abel
          _ = x := by simpa [hab] using h
    rw [hsets]
    exact Finset.card_neg _
  have hCA : (C - A).card = (A - C).card := by
    have hsets : C - A = -(A - C) := by
      ext x
      simp only [Finset.mem_sub, Finset.mem_neg]
      constructor
      · rintro ⟨c, hc, a, ha, h⟩
        refine ⟨a - c, ⟨a, ha, c, hc, rfl⟩, ?_⟩
        calc
          -(a - c) = c - a := by abel
          _ = x := h
      · rintro ⟨d, ⟨a, ha, c, hc, had⟩, h⟩
        refine ⟨c, hc, a, ha, ?_⟩
        calc
          c - a = -(a - c) := by abel
          _ = x := by simpa [had] using h
    rw [hsets]
    exact Finset.card_neg _
  simpa [mul_comm, hBA, hCA] using (Finset.ruzsa_triangle_inequality_sub_sub_sub B A C)

/-- The Plünnecke–Ruzsa bound, using the normalized doubling ratio as `K`. -/
@[book_ref "p12-ac-thm-plunnecke"]
theorem pluennecke_ruzsa_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (K : ℚ≥0)
    (hAB : ((A + B).card : ℚ≥0) ≤ K * A.card) (m n : ℕ) :
    ((m • B - n • B).card : ℚ≥0) ≤ K ^ (m + n) * A.card := by
  have hratio : ((A + B).card : ℚ≥0) / A.card ≤ K :=
    (div_le_iff₀ (by exact_mod_cast hA.card_pos)).2 hAB
  calc
    ((m • B - n • B).card : ℚ≥0) ≤
        (((A + B).card : ℚ≥0) / A.card) ^ (m + n) * A.card :=
      Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hA B m n
    _ ≤ K ^ (m + n) * A.card := by gcongr

/-- Petridis's lemma: a minimizing subset controls every further sumset. -/
@[book_ref "p12-ac-thm-plunnecke"]
theorem petridis_lemma {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (hA : A.Nonempty) (K : ℚ≥0)
    (hAB : ((A + B).card : ℚ≥0) ≤ K * A.card) :
    ∃ X : Finset G, X.Nonempty ∧ X ⊆ A ∧
      ∀ C : Finset G, ((X + B + C).card : ℚ≥0) ≤ K * (X + C).card := by
  have hA' : A ∈ A.powerset.erase ∅ :=
    Finset.mem_erase_of_ne_of_mem hA.ne_empty (Finset.mem_powerset_self A)
  obtain ⟨X, hX, hXmin⟩ :=
    Finset.exists_min_image (A.powerset.erase ∅)
      (fun Y ↦ ((Y + B).card : ℚ≥0) / Y.card : _ → ℚ≥0) ⟨A, hA'⟩
  rw [Finset.mem_erase, Finset.mem_powerset, ← Finset.nonempty_iff_ne_empty] at hX
  obtain ⟨hXne, hXA⟩ := hX
  have hXratio : ((X + B).card : ℚ≥0) / X.card ≤ K := by
    calc
      ((X + B).card : ℚ≥0) / X.card ≤ ((A + B).card : ℚ≥0) / A.card := hXmin A hA'
      _ ≤ K := (div_le_iff₀ (by exact_mod_cast hA.card_pos)).2 hAB
  refine ⟨X, hXne, hXA, ?_⟩
  intro C
  have hminimal : ∀ Y ⊆ X, (X + B).card * Y.card ≤ (Y + B).card * X.card := by
    intro Y hYX
    obtain rfl | hYne := Y.eq_empty_or_nonempty
    · simp
    have hYA : Y ∈ A.powerset.erase ∅ :=
      Finset.mem_erase_of_ne_of_mem hYne.ne_empty
        (Finset.mem_powerset.mpr (hYX.trans hXA))
    have hcross := (div_le_div_iff₀ (by exact_mod_cast hXne.card_pos)
      (by exact_mod_cast hYne.card_pos)).1 (hXmin Y hYA)
    exact_mod_cast hcross
  have hP := Finset.pluennecke_petridis_inequality_add (A := X) (B := B) C hminimal
  have hP' : ((X + B + C).card : ℚ≥0) * X.card ≤
      ((X + B).card : ℚ≥0) * (X + C).card := by
    exact_mod_cast (by simpa [add_assoc, add_comm, add_left_comm] using hP)
  calc
    ((X + B + C).card : ℚ≥0) ≤ ((X + B).card : ℚ≥0) * (X + C).card / X.card :=
      (le_div_iff₀ (by exact_mod_cast hXne.card_pos)).2 hP'
    _ = (((X + B).card : ℚ≥0) / X.card) * (X + C).card := by ring
    _ ≤ K * (X + C).card := by gcongr

/-- Alon's Combinatorial Nullstellensatz in finite-coordinate notation. -/
@[book_ref "p12-ac-thm-nullstellensatz"]
theorem combinatorial_nullstellensatz {σ R : Type*} [Fintype σ] [Field R] [DecidableEq R]
    (f : MvPolynomial σ R) (t : σ →₀ ℕ) (hcoeff : f.coeff t ≠ 0)
    (hdegree : f.totalDegree = t.degree) (S : σ → Finset R)
    (hsize : ∀ i, t i < (S i).card) :
    ∃ s : σ → R, (∀ i, s i ∈ S i) ∧ MvPolynomial.eval s f ≠ 0 := by
  exact MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero f t hcoeff hdegree S hsize

/-- Cauchy–Davenport in the cyclic group of prime order. -/
@[book_ref "p12-ac-cor-cauchy-davenport"]
theorem cauchy_davenport {p : ℕ} (hp : p.Prime) {A B : Finset (ZMod p)}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    min p (A.card + B.card - 1) ≤ (A + B).card := by
  exact ZMod.cauchy_davenport hp hA hB

/-- The unnormalized Fourier transform indexed by complex additive characters. -/
@[book_ref "p12-ac-prop-fourier-3ap"]
noncomputable def fourierTransform {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  ∑ x : G, f x * χ (-x)

/-- Character orthogonality for the finite Pontryagin dual. -/
@[book_ref "p12-ac-prop-fourier-3ap"]
theorem sum_character_orthogonality {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x y : G) :
    (∑ χ : AddChar G ℂ, χ x * (χ y)⁻¹) =
      if x = y then (Fintype.card G : ℂ) else 0 := by
  classical
  have hmap (χ : AddChar G ℂ) : χ x * (χ y)⁻¹ = χ (x - y) := by
    calc
      χ x * (χ y)⁻¹ = χ x / χ y := by simp [div_eq_mul_inv]
      _ = χ (x - y) := (AddChar.map_sub_eq_div χ x y).symm
  simp_rw [hmap]
  simpa [sub_eq_zero] using AddChar.sum_apply_eq_ite (x - y)

/-- Parseval's identity in inverse-character form. -/
@[book_ref "p12-ac-prop-fourier-3ap"]
theorem fourier_parseval_bilinear {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (f g : G → ℂ) :
    (∑ χ : AddChar G ℂ, fourierTransform f χ * fourierTransform g χ⁻¹) =
      (Fintype.card G : ℂ) * ∑ x : G, f x * g x := by
  classical
  have hcombine (χ : AddChar G ℂ) (x y : G) :
      χ (-x) * χ y = χ (y - x) := by
    calc
      χ (-x) * χ y = χ (-x + y) := (AddChar.map_add_eq_mul χ (-x) y).symm
      _ = χ (y - x) := by congr 1; abel
  calc
    (∑ χ : AddChar G ℂ, fourierTransform f χ * fourierTransform g χ⁻¹) =
        ∑ χ : AddChar G ℂ, ∑ x : G, ∑ y : G, f x * χ (-x) * (g y * χ y) := by
      apply Finset.sum_congr rfl
      intro χ _
      simp [fourierTransform, Finset.sum_mul_sum, AddChar.inv_apply, neg_neg]
    _ = ∑ x : G, ∑ χ : AddChar G ℂ, ∑ y : G, f x * χ (-x) * (g y * χ y) := by
      simpa using (Finset.sum_comm
        (s := (Finset.univ : Finset (AddChar G ℂ))) (t := (Finset.univ : Finset G))
        (f := fun χ x => ∑ y : G, f x * χ (-x) * (g y * χ y)))
    _ = ∑ x : G, ∑ y : G, ∑ χ : AddChar G ℂ, f x * χ (-x) * (g y * χ y) := by
      apply Finset.sum_congr rfl
      intro x _
      simpa using (Finset.sum_comm
        (s := (Finset.univ : Finset (AddChar G ℂ))) (t := (Finset.univ : Finset G))
        (f := fun χ y => f x * χ (-x) * (g y * χ y)))
    _ = ∑ x : G, ∑ y : G, (f x * g y) * ∑ χ : AddChar G ℂ, χ (y - x) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      calc
        ∑ χ : AddChar G ℂ, f x * χ (-x) * (g y * χ y) =
            ∑ χ : AddChar G ℂ, (f x * g y) * χ (y - x) := by
          apply Finset.sum_congr rfl
          intro χ _
          rw [show f x * χ (-x) * (g y * χ y) = (f x * g y) * (χ (-x) * χ y) by ring]
          rw [hcombine]
        _ = (f x * g y) * ∑ χ : AddChar G ℂ, χ (y - x) := (Finset.mul_sum _ _ _).symm
    _ = ∑ x : G, f x * (g x * (Fintype.card G : ℂ)) := by
      simp_rw [AddChar.sum_apply_eq_ite]
      simp [sub_eq_zero, eq_comm, mul_assoc]
    _ = (Fintype.card G : ℂ) * ∑ x : G, f x * g x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring

open Asymptotics Filter

/-- Roth's qualitative finite-group density consequence. -/
@[book_ref "p12-ac-thm-roth"]
theorem roth_finite_density_consequence {G : Type*} [AddCommGroup G] [Fintype G]
    (ε : ℝ) (hε : 0 < ε) (hG : cornersTheoremBound ε ≤ Fintype.card G)
    (A : Finset G) (hA : ε * Fintype.card G ≤ A.card) :
    ¬ ThreeAPFree (A : Set G) :=
  roth_3ap_theorem ε hε hG A hA

/-- The maximal 3-AP-free subset of `[0,N)` has asymptotic density zero. -/
@[book_ref "p12-ac-thm-roth"]
theorem roth_number_is_little_o :
    IsLittleO atTop (fun N ↦ (rothNumberNat N : ℝ)) (fun N ↦ (N : ℝ)) :=
  rothNumberNat_isLittleO_id
end DiscreteMathematics.AdditiveCombinatorics

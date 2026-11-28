module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace AlgebraicGeometryAndNumberTheory.ClassGroupsAndUnits

open Module NumberField InfinitePlace Ideal Nat
open scoped nonZeroDivisors NumberField Real

/-- Every class in the ideal class group of a number field has a nonzero integral ideal representative. -/
@[book_ref "ant5-def-class-group"]
theorem exists_integral_ideal_representative (K : Type*) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C := by
  exact ClassGroup.mk0_surjective C

/-- Triviality of the ideal class group is equivalent to principality of all ideals,
and for the ring of integers this is equivalent to unique factorization of elements. -/
@[book_ref "ant5-thm-ideal-factorization"]
theorem class_number_one_iff_principal (K : Type*) [Field K] [NumberField K] :
    NumberField.classNumber K = 1 ↔ IsPrincipalIdealRing (𝓞 K) :=
  NumberField.classNumber_eq_one_iff

/-- The Minkowski ideal-class bound, in the explicit degree and signature notation. -/
@[book_ref "ant5-thm-minkowski"]
theorem exists_ideal_class_representative_of_minkowski_bound (K : Type*) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) :
    ∃ I : (Ideal (𝓞 K))⁰, ClassGroup.mk0 I = C ∧
      absNorm (I : Ideal (𝓞 K)) ≤
        (4 / π) ^ nrComplexPlaces K *
          ((finrank ℚ K)! / (finrank ℚ K) ^ (finrank ℚ K) * √|discr K|) := by
  exact NumberField.exists_ideal_in_class_of_norm_le C

/-- The ideal class group of the ring of integers of a number field is finite. -/
@[book_ref "ant5-thm-class-finite"]
theorem class_group_finite (K : Type*) [Field K] [NumberField K] :
    Finite (ClassGroup (𝓞 K)) := by
  infer_instance

/-- An element is a unit exactly when it has a multiplicative inverse in the ring. -/
@[book_ref "ant5-def-unit"]
theorem isUnit_iff_exists_inverse (K : Type*) [Field K] [NumberField K] (u : 𝓞 K) :
    IsUnit u ↔ ∃ v : 𝓞 K, u * v = 1 := by
  constructor
  · intro hu
    obtain ⟨v, hv, _⟩ := isUnit_iff_exists.mp hu
    exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩
    exact isUnit_iff_exists.mpr ⟨v, hv, by simpa [mul_comm] using hv⟩

/-- The roots of unity form the torsion subgroup of the unit group. -/
@[book_ref "ant5-def-unit"]
def unitTorsionSubgroup (K : Type*) [Field K] [NumberField K] : Subgroup (Units (𝓞 K)) where
  carrier := {u | IsOfFinOrder u}
  one_mem' := IsOfFinOrder.one
  mul_mem' := fun hu hv => hu.mul hv
  inv_mem' := fun hu => IsOfFinOrder.inv hu

/-- Membership in the torsion subgroup means being a root of unity. -/
@[book_ref "ant5-def-unit"]
theorem mem_unitTorsionSubgroup_iff (K : Type*) [Field K] [NumberField K]
    (u : Units (𝓞 K)) :
    u ∈ unitTorsionSubgroup K ↔ ∃ m : ℕ, 0 < m ∧ u ^ m = 1 := by
  simp [unitTorsionSubgroup, isOfFinOrder_iff_pow_eq_one]

/-- The units of a number field are finitely generated of rank `r₁ + r₂ - 1`; their torsion subgroup is finite. -/
@[book_ref "ant5-thm-dirichlet"]
theorem dirichlet_unit_theorem (K : Type*) [Field K] [NumberField K] :
    Monoid.FG (𝓞 K)ˣ ∧
      Module.finrank ℤ (Additive (𝓞 K)ˣ) = nrRealPlaces K + nrComplexPlaces K - 1 ∧
        Finite (NumberField.Units.torsion K) := by
  refine ⟨inferInstance, ?_⟩
  refine ⟨?_, inferInstance⟩
  rw [NumberField.Units.finrank_eq, NumberField.Units.rank,
    InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]

abbrev NegFiveIntegers := Zsqrtd (-5 : ℤ)

/-- The square root generator in `ℤ[√−5]`. -/
def negFiveRoot : NegFiveIntegers := Zsqrtd.sqrtd

def negFiveNorm (x : NegFiveIntegers) : ℕ := x.norm.natAbs

lemma negFiveNorm_cast (x : NegFiveIntegers) : (negFiveNorm x : ℤ) = x.norm :=
  Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by norm_num : (-5 : ℤ) ≤ 0) x)

lemma negFive_norm_mod_two (x : NegFiveIntegers) :
    (x.norm : ZMod 2) = (x.re : ZMod 2) + (x.im : ZMod 2) := by
  rw [Zsqrtd.norm_def]
  push_cast
  have hneg : (-5 : ZMod 2) = 1 := by
    change ((-5 : ℤ) : ZMod 2) = ((1 : ℤ) : ZMod 2)
    rw [ZMod.intCast_eq_intCast_iff']
    norm_num
  have hsqre : (x.re : ZMod 2) * (x.re : ZMod 2) = (x.re : ZMod 2) := by
    simpa [pow_two] using (ZMod.pow_card (x.re : ZMod 2))
  have hsqim : (x.im : ZMod 2) * (x.im : ZMod 2) = (x.im : ZMod 2) := by
    simpa [pow_two] using (ZMod.pow_card (x.im : ZMod 2))
  rw [hneg, one_mul, hsqre, hsqim]
  have hnegim : -(x.im : ZMod 2) = (x.im : ZMod 2) := CharTwo.neg_eq _
  rw [sub_eq_add_neg, hnegim]


lemma negFiveNorm_mul (x y : NegFiveIntegers) : negFiveNorm (x * y) = negFiveNorm x * negFiveNorm y := by
  simp [negFiveNorm, Zsqrtd.norm_mul, Int.natAbs_mul]

lemma negFiveNorm_pos {x : NegFiveIntegers} (hx : x ≠ 0) : 0 < negFiveNorm x := by
  have hn : x.norm ≠ 0 := by
    intro h
    exact hx ((Zsqrtd.norm_eq_zero_iff (by norm_num : (-5 : ℤ) < 0) x).mp h)
  have hp : 0 < x.norm := lt_of_le_of_ne (Zsqrtd.norm_nonneg (by norm_num : (-5 : ℤ) ≤ 0) x) (Ne.symm hn)
  exact_mod_cast (negFiveNorm_cast x).symm ▸ hp

lemma negFiveNorm_eq_one_iff (x : NegFiveIntegers) : negFiveNorm x = 1 ↔ IsUnit x := by
  simpa [negFiveNorm] using (Zsqrtd.norm_eq_one_iff (x := x))

lemma negFiveNorm_ne_two (x : NegFiveIntegers) : negFiveNorm x ≠ 2 := by
  intro h
  have hi : x.norm = 2 := by
    have h' : (negFiveNorm x : ℤ) = 2 := by exact_mod_cast h
    rw [negFiveNorm_cast] at h'
    exact h'
  rw [Zsqrtd.norm_def] at hi
  norm_num at hi
  by_cases hb : x.im = 0
  · simp [hb] at hi
    have hlo : -2 < x.re := by nlinarith [sq_nonneg (x.re + 2)]
    have hhi : x.re < 2 := by nlinarith [sq_nonneg (x.re - 2)]
    interval_cases x.re <;> norm_num at hi
  · have hb2 : 1 ≤ x.im * x.im := by
      have h := (one_le_sq_iff_one_le_abs x.im).2 (Int.one_le_abs hb)
      nlinarith
    nlinarith [sq_nonneg x.re]

lemma negFiveNorm_ne_three (x : NegFiveIntegers) : negFiveNorm x ≠ 3 := by
  intro h
  have hi : x.norm = 3 := by
    have h' : (negFiveNorm x : ℤ) = 3 := by exact_mod_cast h
    rw [negFiveNorm_cast] at h'
    exact h'
  rw [Zsqrtd.norm_def] at hi
  norm_num at hi
  by_cases hb : x.im = 0
  · simp [hb] at hi
    have hlo : -2 < x.re := by nlinarith [sq_nonneg (x.re + 2)]
    have hhi : x.re < 2 := by nlinarith [sq_nonneg (x.re - 2)]
    interval_cases x.re <;> norm_num at hi
  · have hb2 : 1 ≤ x.im * x.im := by
      have h := (one_le_sq_iff_one_le_abs x.im).2 (Int.one_le_abs hb)
      nlinarith
    nlinarith [sq_nonneg x.re]

lemma negFiveNorm_gt_one_of_nonunit {x : NegFiveIntegers} (hx : x ≠ 0) (hu : ¬ IsUnit x) :
    1 < negFiveNorm x := by
  have hp := negFiveNorm_pos hx
  have hne : negFiveNorm x ≠ 1 := by
    intro h
    exact hu ((negFiveNorm_eq_one_iff x).mp h)
  omega

lemma negFive_irreducible_of_norm {x : NegFiveIntegers}
    (hN : negFiveNorm x = 4 ∨ negFiveNorm x = 6 ∨ negFiveNorm x = 9) : Irreducible x := by
  have hx0 : x ≠ 0 := by
    intro hx
    subst x
    rcases hN with h | h | h <;> norm_num [negFiveNorm] at h
  have hunit : ¬ IsUnit x := by
    intro hu
    have h1 := (negFiveNorm_eq_one_iff x).2 hu
    rcases hN with h | h | h <;> omega
  refine irreducible_iff.mpr ⟨hunit, ?_⟩
  intro a b hab
  by_contra h
  push_neg at h
  have ha0 : a ≠ 0 := by
    intro ha
    exact hx0 (by simpa [ha] using hab)
  have hb0 : b ≠ 0 := by
    intro hb
    exact hx0 (by simpa [hb] using hab)
  have haN := negFiveNorm_gt_one_of_nonunit ha0 h.1
  have hbN := negFiveNorm_gt_one_of_nonunit hb0 h.2
  have hmul : negFiveNorm a * negFiveNorm b = negFiveNorm x := by
    calc
      negFiveNorm a * negFiveNorm b = negFiveNorm (a * b) := (negFiveNorm_mul a b).symm
      _ = negFiveNorm x := congrArg negFiveNorm hab.symm
  have hmulLe : negFiveNorm a * negFiveNorm b ≤ 9 := by
    rw [hmul]
    rcases hN with h | h | h <;> omega
  have haBound : negFiveNorm a ≤ 4 := by
    have hle := Nat.mul_le_mul_left (negFiveNorm a) (show 2 ≤ negFiveNorm b by omega)
    omega
  rcases hN with h4 | h6 | h9
  · have hmul4 : negFiveNorm a * negFiveNorm b = 4 := by omega
    have haLe : negFiveNorm a ≤ 2 := by
      have hle := Nat.mul_le_mul_left (negFiveNorm a) (show 2 ≤ negFiveNorm b by omega)
      omega
    have haEq : negFiveNorm a = 2 := by omega
    exact (negFiveNorm_ne_two a) haEq
  · have hmul6 : negFiveNorm a * negFiveNorm b = 6 := by omega
    have haLe : negFiveNorm a ≤ 3 := by
      have hle := Nat.mul_le_mul_left (negFiveNorm a) (show 2 ≤ negFiveNorm b by omega)
      omega
    have haCases : negFiveNorm a = 2 ∨ negFiveNorm a = 3 := by omega
    rcases haCases with haEq | haEq
    · exact (negFiveNorm_ne_two a) haEq
    · exact (negFiveNorm_ne_three a) haEq
  · have hmul9 : negFiveNorm a * negFiveNorm b = 9 := by omega
    have haCases : negFiveNorm a = 2 ∨ negFiveNorm a = 3 ∨ negFiveNorm a = 4 := by omega
    rcases haCases with haEq | haEq | haEq
    · rw [haEq] at hmul9
      omega
    · exact (negFiveNorm_ne_three a) haEq
    · rw [haEq] at hmul9
      omega

lemma negFiveNorm_two : negFiveNorm (2 : NegFiveIntegers) = 4 := by
  norm_num [negFiveNorm, Zsqrtd.norm]

lemma negFiveNorm_three : negFiveNorm (3 : NegFiveIntegers) = 9 := by
  norm_num [negFiveNorm, Zsqrtd.norm]

lemma negFiveNorm_one_add_root : negFiveNorm (1 + negFiveRoot) = 6 := by
  norm_num [negFiveNorm, negFiveRoot, Zsqrtd.norm, Zsqrtd.sqrtd]

lemma negFiveNorm_one_sub_root : negFiveNorm (1 - negFiveRoot) = 6 := by
  norm_num [negFiveNorm, negFiveRoot, Zsqrtd.norm, Zsqrtd.sqrtd]

lemma negFiveNorm_eq_of_associated {x y : NegFiveIntegers} (h : Associated x y) :
    negFiveNorm x = negFiveNorm y := by
  unfold negFiveNorm
  rw [Zsqrtd.norm_eq_of_associated (by norm_num : (-5 : ℤ) ≤ 0) h]

lemma negFive_not_associated_of_norm_ne {x y : NegFiveIntegers}
    (hxy : negFiveNorm x ≠ negFiveNorm y) : ¬ Associated x y := by
  intro h
  exact hxy (negFiveNorm_eq_of_associated h)

lemma negFive_factorization_left : (6 : NegFiveIntegers) = 2 * 3 := by
  norm_num

lemma negFive_factorization_right :
    (6 : NegFiveIntegers) = (1 + negFiveRoot) * (1 - negFiveRoot) := by
  have hroot : negFiveRoot * negFiveRoot = (-5 : NegFiveIntegers) := by
    simpa [negFiveRoot] using (Zsqrtd.dmuld (d := (-5 : ℤ)))
  calc
    (6 : NegFiveIntegers) = 1 - (-5) := by norm_num
    _ = 1 - negFiveRoot * negFiveRoot := by rw [← hroot]
    _ = (1 + negFiveRoot) * (1 - negFiveRoot) := by ring

/-- In `ℤ[√−5]`, the two displayed factorizations of six are irreducible and have no associate factors across the two sides. -/
@[book_ref "ant5-prop-six"]
theorem two_irreducible_factorizations_of_six :
    (6 : NegFiveIntegers) = 2 * 3 ∧
      (6 : NegFiveIntegers) = (1 + negFiveRoot) * (1 - negFiveRoot) ∧
        Irreducible (2 : NegFiveIntegers) ∧ Irreducible (3 : NegFiveIntegers) ∧
          Irreducible (1 + negFiveRoot) ∧ Irreducible (1 - negFiveRoot) ∧
            ¬ Associated (2 : NegFiveIntegers) (1 + negFiveRoot) ∧
              ¬ Associated (2 : NegFiveIntegers) (1 - negFiveRoot) ∧
                ¬ Associated (3 : NegFiveIntegers) (1 + negFiveRoot) ∧
                  ¬ Associated (3 : NegFiveIntegers) (1 - negFiveRoot) := by
  refine ⟨negFive_factorization_left, negFive_factorization_right, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact negFive_irreducible_of_norm (Or.inl negFiveNorm_two)
  · exact negFive_irreducible_of_norm (Or.inr (Or.inr negFiveNorm_three))
  · exact negFive_irreducible_of_norm (Or.inr (Or.inl negFiveNorm_one_add_root))
  · exact negFive_irreducible_of_norm (Or.inr (Or.inl negFiveNorm_one_sub_root))
  · exact negFive_not_associated_of_norm_ne (by rw [negFiveNorm_two, negFiveNorm_one_add_root]; norm_num)
  · exact negFive_not_associated_of_norm_ne (by rw [negFiveNorm_two, negFiveNorm_one_sub_root]; norm_num)
  · exact negFive_not_associated_of_norm_ne (by rw [negFiveNorm_three, negFiveNorm_one_add_root]; norm_num)
  · exact negFive_not_associated_of_norm_ne (by rw [negFiveNorm_three, negFiveNorm_one_sub_root]; norm_num)


/-- The ideal `(2, 1 + √−5)` in `ℤ[√−5]`. -/
def negFivePrimeAboveTwo : Ideal NegFiveIntegers :=
  Ideal.span ({(2 : NegFiveIntegers), 1 + negFiveRoot} : Set NegFiveIntegers)

def negFiveModTwo : NegFiveIntegers →+* ZMod 2 :=
  Zsqrtd.lift ⟨1, by
    simpa using (ZMod.intCast_eq_intCast_iff' (1 : ℤ) (-5) 2).2 (by norm_num)⟩

lemma negFiveModTwo_apply (x : NegFiveIntegers) :
    negFiveModTwo x = (x.re : ZMod 2) + (x.im : ZMod 2) := by
  simp [negFiveModTwo, Zsqrtd.lift]

lemma negFiveModTwo_surjective : Function.Surjective negFiveModTwo := by
  intro z
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective z
  refine ⟨(n : NegFiveIntegers), ?_⟩
  simp [negFiveModTwo]

lemma negFiveModTwo_two : negFiveModTwo (2 : NegFiveIntegers) = 0 := by
  rw [negFiveModTwo_apply]
  change (2 : ZMod 2) = 0
  exact ZMod.natCast_self 2

lemma negFiveModTwo_one_add_root : negFiveModTwo (1 + negFiveRoot) = 0 := by
  rw [negFiveModTwo_apply]
  simp [negFiveRoot, Zsqrtd.sqrtd]
  calc
    (1 : ZMod 2) + 1 = (2 : ZMod 2) := by norm_num
    _ = 0 := ZMod.natCast_self 2

lemma negFivePrimeAboveTwo_eq_ker :
    negFivePrimeAboveTwo = RingHom.ker negFiveModTwo := by
  ext x
  rw [RingHom.mem_ker, negFivePrimeAboveTwo]
  constructor
  · intro hx
    rcases Ideal.mem_span_pair.mp hx with ⟨a, b, h⟩
    rw [← h, map_add, map_mul]
    simp only [map_add, map_mul, negFiveModTwo_two, zero_mul, mul_zero, add_zero]
    rw [← map_add, negFiveModTwo_one_add_root]
    simp
  · intro hx
    have heven : Even (x.re + x.im) := by
      rw [← ZMod.intCast_eq_zero_iff_even]
      simpa [negFiveModTwo_apply] using hx
    rcases heven with ⟨k, hk⟩
    apply Ideal.mem_span_pair.mpr
    refine ⟨k - x.im, x.im, ?_⟩
    ext <;> simp [negFiveRoot, Zsqrtd.sqrtd] <;> omega

lemma negFivePrimeAboveTwo_quotient_card :
    Nat.card (NegFiveIntegers ⧸ negFivePrimeAboveTwo) = 2 := by
  rw [negFivePrimeAboveTwo_eq_ker]
  calc
    Nat.card (NegFiveIntegers ⧸ RingHom.ker negFiveModTwo) = Nat.card (ZMod 2) :=
      Nat.card_congr (RingHom.quotientKerEquivOfSurjective negFiveModTwo_surjective).toEquiv
    _ = 2 := Nat.card_zmod 2

lemma negFivePrimeAboveTwo_sq :
    negFivePrimeAboveTwo ^ 2 = Ideal.span ({(2 : NegFiveIntegers)} : Set NegFiveIntegers) := by
  have hroot : negFiveRoot * negFiveRoot = (-5 : NegFiveIntegers) := by
    simpa [negFiveRoot] using (Zsqrtd.dmuld (d := (-5 : ℤ)))
  have hsquare : (negFiveRoot - 2) * 2 = (1 + negFiveRoot) * (1 + negFiveRoot) := by
    calc
      (negFiveRoot - 2) * 2 = 2 * negFiveRoot - 4 := by ring
      _ = negFiveRoot * negFiveRoot + 2 * negFiveRoot + 1 := by rw [hroot]; ring
      _ = (1 + negFiveRoot) * (1 + negFiveRoot) := by ring
  have htwo : (2 : NegFiveIntegers) ∈ negFivePrimeAboveTwo := by
    apply Ideal.subset_span
    simp [negFivePrimeAboveTwo]
  have hone : (1 + negFiveRoot) ∈ negFivePrimeAboveTwo := by
    apply Ideal.subset_span
    simp [negFivePrimeAboveTwo]
  have h22 : (2 : NegFiveIntegers) * 2 ∈ negFivePrimeAboveTwo * negFivePrimeAboveTwo :=
    Ideal.mul_mem_mul htwo htwo
  have h2s : (2 : NegFiveIntegers) * (1 + negFiveRoot) ∈
      negFivePrimeAboveTwo * negFivePrimeAboveTwo := Ideal.mul_mem_mul htwo hone
  have hss : (1 + negFiveRoot) * (1 + negFiveRoot) ∈
      negFivePrimeAboveTwo * negFivePrimeAboveTwo := Ideal.mul_mem_mul hone hone
  have h8 : (2 : NegFiveIntegers) * (2 * 2) ∈
      negFivePrimeAboveTwo * negFivePrimeAboveTwo :=
    (negFivePrimeAboveTwo * negFivePrimeAboveTwo).mul_mem_left 2 h22
  have hadd : (2 : NegFiveIntegers) * (2 * 2) + (1 + negFiveRoot) * (1 + negFiveRoot) ∈
      negFivePrimeAboveTwo * negFivePrimeAboveTwo :=
    (negFivePrimeAboveTwo * negFivePrimeAboveTwo).add_mem h8 hss
  have hsumEq : (2 : NegFiveIntegers) =
      2 * (2 * 2) + (1 + negFiveRoot) * (1 + negFiveRoot) - 2 * (1 + negFiveRoot) := by
    rw [← hsquare]
    ring
  have h2mem : (2 : NegFiveIntegers) ∈ negFivePrimeAboveTwo * negFivePrimeAboveTwo := by
    rw [hsumEq]
    exact (negFivePrimeAboveTwo * negFivePrimeAboveTwo).sub_mem hadd h2s
  rw [pow_two]
  refine le_antisymm ?_ ?_
  · rw [negFivePrimeAboveTwo, Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with hz | hz | hz | hz
    · subst z
      exact Ideal.mem_span_singleton'.mpr ⟨2, by ring⟩
    · subst z
      exact Ideal.mem_span_singleton'.mpr ⟨1 + negFiveRoot, by ring⟩
    · subst z
      exact Ideal.mem_span_singleton'.mpr ⟨1 + negFiveRoot, by ring⟩
    · subst z
      exact Ideal.mem_span_singleton'.mpr ⟨negFiveRoot - 2, hsquare⟩
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_singleton_iff] at hz
    rw [hz]
    exact h2mem

/-- The ideal above two has norm two and square `(2)` in `ℤ[√−5]`. -/
@[book_ref "ant5-lem-p"]
theorem negFive_prime_above_two :
    Nat.card (NegFiveIntegers ⧸ negFivePrimeAboveTwo) = 2 ∧
      negFivePrimeAboveTwo ^ 2 = Ideal.span ({(2 : NegFiveIntegers)} : Set NegFiveIntegers) := by
  exact ⟨negFivePrimeAboveTwo_quotient_card, negFivePrimeAboveTwo_sq⟩

/-- The norm-two ideal in `ℤ[√−5]` is not principal. -/
@[book_ref "ant5-lem-p-nonprincipal"]
theorem negFive_prime_above_two_not_principal :
    ¬ ∃ a : NegFiveIntegers, negFivePrimeAboveTwo = Ideal.span ({a} : Set NegFiveIntegers) := by
  intro hp
  obtain ⟨a, ha⟩ := hp
  have htwo : (2 : NegFiveIntegers) ∈ negFivePrimeAboveTwo := by
    apply Ideal.subset_span
    simp [negFivePrimeAboveTwo]
  have hone : (1 + negFiveRoot) ∈ negFivePrimeAboveTwo := by
    apply Ideal.subset_span
    simp [negFivePrimeAboveTwo]
  have htwoSpan : (2 : NegFiveIntegers) ∈ Ideal.span ({a} : Set NegFiveIntegers) := by
    rw [← ha]
    exact htwo
  have honeSpan : (1 + negFiveRoot) ∈ Ideal.span ({a} : Set NegFiveIntegers) := by
    rw [← ha]
    exact hone
  have ha0 : a ≠ 0 := by
    intro ha0
    have hzero : (2 : NegFiveIntegers) = 0 := by simpa [ha0] using htwoSpan
    norm_num at hzero
  have hdiv4 : negFiveNorm a ∣ 4 := by
    rcases Ideal.mem_span_singleton'.mp htwoSpan with ⟨b, hb⟩
    refine ⟨negFiveNorm b, ?_⟩
    calc
      4 = negFiveNorm (2 : NegFiveIntegers) := negFiveNorm_two.symm
      _ = negFiveNorm (b * a) := by rw [hb]
      _ = negFiveNorm b * negFiveNorm a := negFiveNorm_mul b a
      _ = negFiveNorm a * negFiveNorm b := Nat.mul_comm _ _
  have hdiv6 : negFiveNorm a ∣ 6 := by
    rcases Ideal.mem_span_singleton'.mp honeSpan with ⟨b, hb⟩
    refine ⟨negFiveNorm b, ?_⟩
    calc
      6 = negFiveNorm (1 + negFiveRoot) := negFiveNorm_one_add_root.symm
      _ = negFiveNorm (b * a) := by rw [hb]
      _ = negFiveNorm b * negFiveNorm a := negFiveNorm_mul b a
      _ = negFiveNorm a * negFiveNorm b := Nat.mul_comm _ _
  have ha_mem : a ∈ negFivePrimeAboveTwo := by
    rw [ha]
    exact Ideal.subset_span (by simp)
  have hmemker : a ∈ RingHom.ker negFiveModTwo := by
    rw [← negFivePrimeAboveTwo_eq_ker]
    exact ha_mem
  have hmap : negFiveModTwo a = 0 := RingHom.mem_ker.mp hmemker
  have hcoeffEven : Even (a.re + a.im) := by
    rw [← ZMod.intCast_eq_zero_iff_even]
    simpa [negFiveModTwo_apply] using hmap
  have hnormMod : (a.norm : ZMod 2) = 0 := by
    rw [negFive_norm_mod_two]
    simpa [negFiveModTwo_apply] using hmap
  have hnormModNat : (negFiveNorm a : ZMod 2) = 0 := by
    have hcast := congrArg (fun n : ℤ => (n : ZMod 2)) (negFiveNorm_cast a)
    have hcast' : (negFiveNorm a : ZMod 2) = (a.norm : ZMod 2) := by simpa using hcast
    exact hcast'.trans hnormMod
  have hnormEven : Even (negFiveNorm a) := ZMod.natCast_eq_zero_iff_even.mp hnormModNat
  have hdiv2 : negFiveNorm a ∣ 2 := by
    have hgcd : negFiveNorm a ∣ Nat.gcd 4 6 := Nat.dvd_gcd hdiv4 hdiv6
    simpa using hgcd
  have hpositive : 0 < negFiveNorm a := negFiveNorm_pos ha0
  have hle : negFiveNorm a ≤ 2 := Nat.le_of_dvd (by norm_num) hdiv2
  have hne1 : negFiveNorm a ≠ 1 := by
    intro h
    have hodd : Even 1 := by simpa [h] using hnormEven
    norm_num at hodd
  have hnorm2 : negFiveNorm a = 2 := by omega
  exact negFiveNorm_ne_two a hnorm2

/-- For signature `(1,1)`, the degree-three Minkowski factor is `8 / (9π)`. -/
@[book_ref "ant5-ex-cubic-bound"]
theorem minkowski_bound_cubic_signature {K : Type*} [Field K] [NumberField K]
    (hdeg : finrank ℚ K = 3) (hcomplex : nrComplexPlaces K = 1) :
    (4 / π) ^ nrComplexPlaces K *
        ((finrank ℚ K)! / (finrank ℚ K) ^ (finrank ℚ K) * √|discr K|) =
      (8 / (9 * π)) * √|discr K| := by
  rw [hcomplex, hdeg]
  norm_num [Nat.factorial]
  field_simp [Real.pi_ne_zero]
  ring

/-- The quadratic field model for `ℚ(√−5)`, as a quadratic algebra over `ℚ`. -/
abbrev NegFiveField := QuadraticAlgebra ℚ (-5) 0

/-- The quadratic field model for `ℚ(√5)`, as a quadratic algebra over `ℚ`. -/
abbrev GoldenField := QuadraticAlgebra ℚ 5 0

instance negFiveFieldDiscriminantNotSquare :
    Fact (¬ IsSquare (QuadraticAlgebra.discr (-5 : ℚ) 0)) := by
  constructor
  rw [QuadraticAlgebra.discr_def]
  norm_num

instance goldenFieldDiscriminantNotSquare :
    Fact (¬ IsSquare (QuadraticAlgebra.discr (5 : ℚ) 0)) := by
  constructor
  rw [QuadraticAlgebra.discr_def]
  norm_num

instance negFiveFieldNumberField : NumberField NegFiveField :=
  NumberField.of_module_finite ℚ NegFiveField

instance goldenFieldNumberField : NumberField GoldenField :=
  NumberField.of_module_finite ℚ GoldenField

/-- The field trace on `ℚ(√−5)` in the quadratic-algebra coordinates. -/
lemma negFiveField_trace_formula (x : NegFiveField) :
    Algebra.trace ℚ NegFiveField x = 2 * x.re := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis (-5 : ℚ) 0) x]
  rw [Matrix.trace_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, QuadraticAlgebra.basis_repr_apply]
  ring

/-- The field norm on `ℚ(√−5)` in the quadratic-algebra coordinates. -/
lemma negFiveField_norm_formula (x : NegFiveField) :
    Algebra.norm ℚ x = x.re ^ 2 + 5 * x.im ^ 2 := by
  rw [Algebra.norm_eq_matrix_det (QuadraticAlgebra.basis (-5 : ℚ) 0) x]
  rw [Matrix.det_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, QuadraticAlgebra.basis_repr_apply]
  ring

lemma rational_integral_to_int (q : ℚ) (h : IsIntegral ℤ q) :
    ∃ z : ℤ, (z : ℚ) = q := by
  exact h.mem_range_ratCast_iff.mp ⟨q, rfl⟩

/-- If `5 q²` is an integer, then the rational number `q` is an integer. -/
lemma rational_int_of_five_sq (q : ℚ) (h : IsIntegral ℤ (5 * q ^ 2)) :
    ∃ z : ℤ, (z : ℚ) = q := by
  obtain ⟨z, hz⟩ := rational_integral_to_int (5 * q ^ 2) h
  have hq2 : q ^ 2 = (z : ℚ) / 5 := by
    calc
      q ^ 2 = (5 * q ^ 2) / 5 := by field_simp
      _ = (z : ℚ) / 5 := by rw [hz]
  have hdiv : (q ^ 2).den ∣ 5 := by
    have hden : ((Rat.divInt z 5).den : ℤ) ∣ 5 := Rat.den_dvd z 5
    have heq : Rat.divInt z 5 = (z : ℚ) / 5 := Rat.divInt_eq_div z 5
    rw [hq2, ← heq]
    exact_mod_cast hden
  have hsq : IsSquare (q ^ 2) := ⟨q, by ring⟩
  obtain ⟨d, hd⟩ := (Rat.isSquare_iff.mp hsq).2
  have hdvd : d * d ∣ 5 := by simpa [hd] using hdiv
  have hdle : d ≤ 2 := by
    have hle := Nat.le_of_dvd (by norm_num : 0 < 5) hdvd
    by_contra hnot
    have hge : 3 ≤ d := by omega
    nlinarith
  have hd1 : d = 1 := by
    interval_cases d
    all_goals norm_num at hdvd
    all_goals norm_num
  have hden1 : (q ^ 2).den = 1 := by simpa [hd1] using hd
  have hmulden : q.den * q.den = 1 := by
    calc
      q.den * q.den = (q * q).den := (Rat.mul_self_den q).symm
      _ = (q ^ 2).den := by rw [pow_two]
      _ = 1 := hden1
  have hqden : q.den = 1 := Nat.eq_one_of_mul_eq_one_left hmulden
  exact ⟨q.num, Rat.coe_int_num_of_den_eq_one hqden⟩

lemma even_both_of_quadratic_sum (t s n : ℤ)
    (h : t ^ 2 + 5 * s ^ 2 = 4 * n) : Even t ∧ Even s := by
  have hmod : (t ^ 2 + 5 * s ^ 2) % 4 = 0 := by rw [h]; norm_num
  have hmod2 : (t ^ 2 + 5 * s ^ 2) % 4 = (t % 2 + s % 2) % 4 := by
    rw [Int.add_emod, Int.sq_emod_four, Int.mul_emod, Int.sq_emod_four]
    norm_num
  rw [hmod2] at hmod
  have ht : t % 2 = 0 := by omega
  have hs : s % 2 = 0 := by omega
  exact ⟨Int.even_iff.mpr ht, Int.even_iff.mpr hs⟩

def negFiveIntegerMap : NegFiveIntegers →+* NegFiveField :=
  Zsqrtd.lift ⟨QuadraticAlgebra.omega, by
    simpa using (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (a := (-5 : ℚ)) (b := (0 : ℚ)))⟩

instance negFiveIntegersAlgebra : Algebra NegFiveIntegers NegFiveField :=
  negFiveIntegerMap.toAlgebra

instance negFiveIntegersTower : IsScalarTower ℤ NegFiveIntegers NegFiveField := by
  apply IsScalarTower.of_algebraMap_eq'
  apply RingHom.ext
  intro n
  simp [negFiveIntegerMap]

lemma negFiveField_root_integral :
    IsIntegral ℤ (QuadraticAlgebra.omega : NegFiveField) := by
  apply IsIntegral.of_pow (R := ℤ) (n := 2) (x := (QuadraticAlgebra.omega : NegFiveField)) (by norm_num)
  rw [show (QuadraticAlgebra.omega : NegFiveField) ^ 2 = (-5 : NegFiveField) by
    simpa [pow_two] using
      (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (a := (-5 : ℚ)) (b := (0 : ℚ)))]
  exact isIntegral_intCast (-5 : ℤ)

lemma negFiveIntegerMap_integral (y : NegFiveIntegers) :
    IsIntegral ℤ (negFiveIntegerMap y) := by
  change IsIntegral ℤ ((y.re : NegFiveField) + (y.im : NegFiveField) * QuadraticAlgebra.omega)
  exact (isIntegral_intCast y.re).add
    ((isIntegral_intCast y.im).mul negFiveField_root_integral)

/-- The explicit model `ℤ[√−5]` is the full ring of integers of `NegFiveField`. -/
instance negFiveField_isIntegralClosure :
    IsIntegralClosure NegFiveIntegers ℤ NegFiveField where
  algebraMap_injective := by
    apply Zsqrtd.lift_injective
    intro n h
    nlinarith [sq_nonneg n]
  isIntegral_iff := by
    intro x
    constructor
    · intro hx
      have htrace : IsIntegral ℤ (2 * x.re) := by
        have h := Algebra.isIntegral_trace (L := ℚ) hx
        simpa only [negFiveField_trace_formula] using h
      have hnorm : IsIntegral ℤ (x.re ^ 2 + 5 * x.im ^ 2) := by
        have h := Algebra.isIntegral_norm ℚ hx
        simpa only [negFiveField_norm_formula] using h
      obtain ⟨t, ht⟩ := rational_integral_to_int (2 * x.re) htrace
      obtain ⟨n, hn⟩ := rational_integral_to_int (x.re ^ 2 + 5 * x.im ^ 2) hnorm
      have hfive : IsIntegral ℤ (5 * (2 * x.im) ^ 2) := by
        have heq : 5 * (2 * x.im) ^ 2 = (4 * n - t ^ 2 : ℤ) := by
          push_cast
          rw [ht, hn]
          ring
        rw [heq]
        exact isIntegral_intCast (4 * n - t ^ 2)
      obtain ⟨s, hs⟩ := rational_int_of_five_sq (2 * x.im) hfive
      have hquad : t ^ 2 + 5 * s ^ 2 = 4 * n := by
        have hq : (t ^ 2 + 5 * s ^ 2 : ℚ) = 4 * n := by rw [ht, hs, hn]; ring
        exact_mod_cast hq
      obtain ⟨a, ha⟩ := (even_both_of_quadratic_sum t s n hquad).1
      obtain ⟨b, hb⟩ := (even_both_of_quadratic_sum t s n hquad).2
      have haq : (a : ℚ) = x.re := by
        have hta : (t : ℚ) = 2 * a := by
          have h := congrArg (fun z : ℤ => (z : ℚ)) ha
          push_cast at h
          nlinarith
        linarith [ht, hta]
      have hbq : (b : ℚ) = x.im := by
        have hsb : (s : ℚ) = 2 * b := by
          have h := congrArg (fun z : ℤ => (z : ℚ)) hb
          push_cast at h
          nlinarith
        linarith [hs, hsb]
      refine ⟨⟨a, b⟩, ?_⟩
      change negFiveIntegerMap ⟨a, b⟩ = x
      ext <;> simp [negFiveIntegerMap, Zsqrtd.lift_apply_apply, haq, hbq]
    · rintro ⟨y, hy⟩
      change negFiveIntegerMap y = x at hy
      rw [← hy]
      exact negFiveIntegerMap_integral y

/-- The coordinates of an integer in `ℤ[√−5]` as a vector over `ℤ`. -/
noncomputable def negFiveIntegerCoordinates :
    NegFiveIntegers ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun x i := if i = 0 then x.re else x.im
  invFun f := ⟨f 0, f 1⟩
  left_inv x := by ext <;> simp
  right_inv f := by funext i; fin_cases i <;> simp
  map_add' x y := by funext i; fin_cases i <;> simp
  map_smul' c x := by funext i; fin_cases i <;> simp

/-- The standard `ℤ`-basis of the full ring of integers of `ℚ(√−5)`. -/
noncomputable def negFiveIntegerBasis : Module.Basis (Fin 2) ℤ NegFiveIntegers :=
  (Pi.basisFun ℤ (Fin 2)).map negFiveIntegerCoordinates.symm

lemma negFiveInteger_trace_formula (x : NegFiveIntegers) :
    Algebra.trace ℤ NegFiveIntegers x = 2 * x.re := by
  rw [Algebra.trace_eq_matrix_trace negFiveIntegerBasis x]
  rw [Matrix.trace_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, negFiveIntegerBasis,
    negFiveIntegerCoordinates, Pi.basisFun_apply]
  ring

lemma negFiveInteger_discriminant :
    Algebra.discr ℤ (⇑negFiveIntegerBasis) = -20 := by
  rw [Algebra.discr_def, Matrix.det_fin_two]
  simp [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
    negFiveInteger_trace_formula, negFiveIntegerBasis,
    negFiveIntegerCoordinates, Pi.basisFun_apply]

/-- The full ring of integers isomorphism identifies `𝓞 K` with `ℤ[√−5]`. -/
noncomputable def negFiveRingOfIntegersEquiv :
    𝓞 NegFiveField ≃+* NegFiveIntegers :=
  RingOfIntegers.equiv NegFiveIntegers

/-- The standard integral basis transported to the number-field ring of integers. -/
noncomputable def negFiveRingOfIntegersBasis :
    Module.Basis (Fin 2) ℤ (𝓞 NegFiveField) :=
  negFiveIntegerBasis.map
    negFiveRingOfIntegersEquiv.symm.toAddEquiv.toIntLinearEquiv

noncomputable def negFiveRingOfIntegersAlgEquiv :
    (𝓞 NegFiveField) ≃ₐ[ℤ] NegFiveIntegers :=
  AlgEquiv.ofRingEquiv (f := negFiveRingOfIntegersEquiv) (by intro z; simp)

/-- The number-field discriminant of `ℚ(√−5)` is `−20`. -/
theorem negFiveField_discriminant : NumberField.discr NegFiveField = -20 := by
  rw [← NumberField.discr_eq_discr NegFiveField negFiveRingOfIntegersBasis]
  calc
    Algebra.discr ℤ (⇑negFiveRingOfIntegersBasis) =
        Algebra.discr ℤ (negFiveRingOfIntegersAlgEquiv ∘ ⇑negFiveRingOfIntegersBasis) :=
      Algebra.discr_eq_discr_of_algEquiv _ negFiveRingOfIntegersAlgEquiv
    _ = Algebra.discr ℤ (⇑negFiveIntegerBasis) := by
      congr 1
      funext i
      simp [negFiveRingOfIntegersBasis, negFiveRingOfIntegersAlgEquiv]
    _ = -20 := negFiveInteger_discriminant

lemma negFiveField_finrank : Module.finrank ℚ NegFiveField = 2 := by
  rw [Module.finrank_eq_card_basis (QuadraticAlgebra.basis (-5 : ℚ) 0)]
  simp

lemma negFiveField_nrComplexPlaces : nrComplexPlaces NegFiveField = 1 := by
  have hdegree : nrRealPlaces NegFiveField + 2 * nrComplexPlaces NegFiveField = 2 := by
    simpa [negFiveField_finrank] using
      InfinitePlace.card_add_two_mul_card_eq_rank NegFiveField
  have hsign : (-1 : ℤ) = (-1 : ℤ) ^ nrComplexPlaces NegFiveField := by
    calc
      (-1 : ℤ) = (NumberField.discr NegFiveField).sign := by
        rw [negFiveField_discriminant, Int.sign_neg,
          Int.sign_eq_one_of_pos (by norm_num : 0 < (20 : ℤ))]
      _ = (-1 : ℤ) ^ nrComplexPlaces NegFiveField := NumberField.sign_discr NegFiveField
  have hbound : nrComplexPlaces NegFiveField ≤ 1 := by omega
  have hcases : nrComplexPlaces NegFiveField = 0 ∨
      nrComplexPlaces NegFiveField = 1 := by omega
  rcases hcases with hzero | hone
  · rw [hzero] at hsign
    norm_num at hsign
  · exact hone

lemma negFiveField_nrRealPlaces : nrRealPlaces NegFiveField = 0 := by
  have hdegree : nrRealPlaces NegFiveField + 2 * nrComplexPlaces NegFiveField = 2 := by
    simpa [negFiveField_finrank] using
      InfinitePlace.card_add_two_mul_card_eq_rank NegFiveField
  rw [negFiveField_nrComplexPlaces] at hdegree
  omega

/-- The Minkowski bound for `ℚ(√−5)` is strictly below `3`. -/
lemma negFive_minkowski_bound_lt_three :
    (4 / π) ^ nrComplexPlaces NegFiveField *
      (Module.finrank ℚ NegFiveField)! /
        (Module.finrank ℚ NegFiveField) ^ (Module.finrank ℚ NegFiveField) *
        √|NumberField.discr NegFiveField| < 3 := by
  rw [negFiveField_nrComplexPlaces, negFiveField_finrank,
    negFiveField_discriminant]
  norm_num [Nat.factorial]
  have hsqrt : Real.sqrt 20 < (9 : ℝ) / 2 := by
    have hroot := Real.sq_sqrt (show (0 : ℝ) ≤ 20 by norm_num)
    nlinarith
  rw [show (4 : ℝ) / π * 2 / 4 * Real.sqrt 20 =
    2 * Real.sqrt 20 / π by field_simp [Real.pi_ne_zero]]
  apply (div_lt_iff₀ Real.pi_pos).2
  nlinarith [Real.pi_gt_three]

lemma negFive_quotient_card_two_nonzero_eq_one (I : Ideal NegFiveIntegers)
    (hcard : Nat.card (NegFiveIntegers ⧸ I) = 2) (hproper : I ≠ ⊤)
    {x : NegFiveIntegers ⧸ I} (hx : x ≠ 0) : x = 1 := by
  have h1 : (1 : NegFiveIntegers ⧸ I) ≠ 0 := by
    intro h
    have hone : (1 : NegFiveIntegers) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h
    exact hproper ((Ideal.eq_top_iff_one I).mpr hone)
  obtain ⟨y, hy, hyuniq⟩ := (Nat.card_eq_two_iff' (0 : NegFiveIntegers ⧸ I)).mp hcard
  have hxy : x = y := hyuniq x hx
  have h1y : (1 : NegFiveIntegers ⧸ I) = y := hyuniq 1 h1
  exact hxy.trans h1y.symm

lemma negFive_quotient_card_two_two_eq_zero (I : Ideal NegFiveIntegers)
    (hcard : Nat.card (NegFiveIntegers ⧸ I) = 2) (hproper : I ≠ ⊤) :
    (2 : NegFiveIntegers ⧸ I) = 0 := by
  have h1 : (1 : NegFiveIntegers ⧸ I) ≠ 0 := by
    intro h
    have hone : (1 : NegFiveIntegers) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h
    exact hproper ((Ideal.eq_top_iff_one I).mpr hone)
  by_contra h2
  have h21 := negFive_quotient_card_two_nonzero_eq_one I hcard hproper h2
  have hbad : (1 : NegFiveIntegers ⧸ I) = 0 := by
    calc
      (1 : NegFiveIntegers ⧸ I) = (2 : NegFiveIntegers ⧸ I) - 1 := by ring
      _ = 1 - 1 := by rw [h21]
      _ = 0 := sub_self 1
  exact h1 hbad

/-- Every ideal with quotient cardinality two in `ℤ[√−5]` is the prime above two. -/
lemma negFive_ideal_eq_prime_of_quotient_card_eq_two (I : Ideal NegFiveIntegers)
    (hcard : Nat.card (NegFiveIntegers ⧸ I) = 2) : I = negFivePrimeAboveTwo := by
  have hproper : I ≠ ⊤ := by
    intro h
    rw [h] at hcard
    norm_num at hcard
  have htwoQ := negFive_quotient_card_two_two_eq_zero I hcard hproper
  have htwo : (2 : NegFiveIntegers) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa only [map_ofNat] using htwoQ
  have hroot : negFiveRoot * negFiveRoot = (-5 : NegFiveIntegers) := by
    simpa [negFiveRoot] using (Zsqrtd.dmuld (d := (-5 : ℤ)))
  have hroot_pow : negFiveRoot ^ 2 = (-5 : NegFiveIntegers) := by
    simpa [pow_two] using hroot
  have hrootQ : (Ideal.Quotient.mk I negFiveRoot) ^ 2 = (-5 : NegFiveIntegers ⧸ I) := by
    rw [← map_pow, hroot_pow]
    norm_num [map_ofNat]
  have hnegone : (-1 : NegFiveIntegers ⧸ I) = 1 := by
    calc
      (-1 : NegFiveIntegers ⧸ I) = 1 - 2 := by ring
      _ = 1 := by rw [htwoQ]; ring
  have hminus5 : (-5 : NegFiveIntegers ⧸ I) = 1 := by
    calc
      (-5 : NegFiveIntegers ⧸ I) = -((2 : NegFiveIntegers ⧸ I) * 2 + 1) := by norm_num
      _ = -1 := by rw [htwoQ]; ring
      _ = 1 := hnegone
  have hroot_ne : Ideal.Quotient.mk I negFiveRoot ≠ 0 := by
    intro hzero
    have hone : (1 : NegFiveIntegers ⧸ I) ≠ 0 := by
      intro h
      have honeI : (1 : NegFiveIntegers) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp h
      exact hproper ((Ideal.eq_top_iff_one I).mpr honeI)
    have hzero5 : (-5 : NegFiveIntegers ⧸ I) = 0 := by
      calc
        (-5 : NegFiveIntegers ⧸ I) = (Ideal.Quotient.mk I negFiveRoot) ^ 2 := hrootQ.symm
        _ = 0 := by rw [hzero]; simp
    exact hone (hminus5.symm.trans hzero5)
  have hroot_one := negFive_quotient_card_two_nonzero_eq_one I hcard hproper hroot_ne
  have hone_add_one : (1 : NegFiveIntegers ⧸ I) + 1 = 0 := by
    calc
      (1 : NegFiveIntegers ⧸ I) + 1 = (2 : NegFiveIntegers ⧸ I) := by norm_num
      _ = 0 := htwoQ
  have hplus : (1 + negFiveRoot) ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_add, map_one, hroot_one]
    exact hone_add_one
  have hpI : negFivePrimeAboveTwo ≤ I := by
    rw [negFivePrimeAboveTwo]
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx | hx
    · rw [hx]
      exact htwo
    · rw [hx]
      exact hplus
  apply le_antisymm ?_ hpI
  by_contra hne
  have hnot : ¬ I ≤ negFivePrimeAboveTwo := by
    intro hle
    exact hne hle
  have hex : ∃ x, x ∈ I ∧ x ∉ negFivePrimeAboveTwo := by
    change ¬ (∀ x, x ∈ I → x ∈ negFivePrimeAboveTwo) at hnot
    by_contra h
    apply hnot
    intro x hxI
    by_contra hxp
    exact h ⟨x, hxI, hxp⟩
  obtain ⟨x, hxI, hxp⟩ := hex
  have hpcard : Nat.card (NegFiveIntegers ⧸ negFivePrimeAboveTwo) = 2 :=
    negFivePrimeAboveTwo_quotient_card
  have hpproper : negFivePrimeAboveTwo ≠ ⊤ := by
    intro h
    rw [h] at hpcard
    norm_num at hpcard
  have hxpQ : Ideal.Quotient.mk negFivePrimeAboveTwo x ≠ 0 := by
    intro h
    exact hxp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hxQ := negFive_quotient_card_two_nonzero_eq_one negFivePrimeAboveTwo
    hpcard hpproper hxpQ
  have hdiff : x - 1 ∈ negFivePrimeAboveTwo := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simp [map_sub, hxQ]
  have honeI : (1 : NegFiveIntegers) ∈ I := by
    have hdiffI : x - 1 ∈ I := hpI hdiff
    have hsub := I.sub_mem hxI hdiffI
    simpa using hsub
  exact hproper ((Ideal.eq_top_iff_one I).mpr honeI)

/-- The prime above two transported to the number-field ring of integers. -/
noncomputable def negFivePrimeAboveTwoInO : Ideal (𝓞 NegFiveField) :=
  Ideal.map (negFiveRingOfIntegersEquiv.symm :
    NegFiveIntegers →+* 𝓞 NegFiveField) negFivePrimeAboveTwo

lemma negFivePrimeAboveTwoInO_map :
    Ideal.map (negFiveRingOfIntegersEquiv : 𝓞 NegFiveField →+* NegFiveIntegers)
      negFivePrimeAboveTwoInO = negFivePrimeAboveTwo := by
  change Ideal.map (negFiveRingOfIntegersEquiv :
    𝓞 NegFiveField →+* NegFiveIntegers)
    (Ideal.map negFiveRingOfIntegersEquiv.symm negFivePrimeAboveTwo) =
      negFivePrimeAboveTwo
  exact Ideal.map_of_equiv (I := negFivePrimeAboveTwo)
    (f := negFiveRingOfIntegersEquiv.symm)

lemma negFive_quotient_card_map (I : Ideal (𝓞 NegFiveField)) :
    Nat.card (NegFiveIntegers ⧸ Ideal.map
      (negFiveRingOfIntegersEquiv : 𝓞 NegFiveField →+* NegFiveIntegers) I) =
      Nat.card (𝓞 NegFiveField ⧸ I) := by
  exact (Nat.card_congr
    (Ideal.quotientEquiv I
      (Ideal.map (negFiveRingOfIntegersEquiv : 𝓞 NegFiveField →+* NegFiveIntegers) I)
      negFiveRingOfIntegersEquiv rfl).toEquiv).symm

lemma negFivePrimeAboveTwoInO_quotient_card :
    Nat.card (𝓞 NegFiveField ⧸ negFivePrimeAboveTwoInO) = 2 := by
  calc
    Nat.card (𝓞 NegFiveField ⧸ negFivePrimeAboveTwoInO) =
        Nat.card (NegFiveIntegers ⧸ Ideal.map
          (negFiveRingOfIntegersEquiv : 𝓞 NegFiveField →+* NegFiveIntegers)
          negFivePrimeAboveTwoInO) := (negFive_quotient_card_map _).symm
    _ = Nat.card (NegFiveIntegers ⧸ negFivePrimeAboveTwo) := by
      rw [negFivePrimeAboveTwoInO_map]
    _ = 2 := negFivePrimeAboveTwo_quotient_card

lemma negFivePrimeAboveTwoInO_absNorm :
    Ideal.absNorm negFivePrimeAboveTwoInO = 2 := by
  calc
    Ideal.absNorm negFivePrimeAboveTwoInO =
        Nat.card (𝓞 NegFiveField ⧸ negFivePrimeAboveTwoInO) := by
      simp [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    _ = 2 := negFivePrimeAboveTwoInO_quotient_card

lemma negFivePrimeAboveTwo_ne_bot : negFivePrimeAboveTwo ≠ ⊥ := by
  intro h
  have htwo : (2 : NegFiveIntegers) ∈ negFivePrimeAboveTwo :=
    Ideal.subset_span (by simp [negFivePrimeAboveTwo])
  rw [h] at htwo
  norm_num at htwo

lemma negFivePrimeAboveTwoInO_ne_bot : negFivePrimeAboveTwoInO ≠ ⊥ := by
  intro h
  have hmap : Ideal.map
      (negFiveRingOfIntegersEquiv : 𝓞 NegFiveField →+* NegFiveIntegers)
      negFivePrimeAboveTwoInO = ⊥ := by
    rw [h]
    simp
  rw [negFivePrimeAboveTwoInO_map] at hmap
  exact negFivePrimeAboveTwo_ne_bot hmap

lemma negFivePrimeAboveTwoInO_nonzero :
    negFivePrimeAboveTwoInO ∈ nonZeroDivisors (Ideal (𝓞 NegFiveField)) :=
  mem_nonZeroDivisors_iff_ne_zero.mpr negFivePrimeAboveTwoInO_ne_bot

noncomputable def negFivePrimeAboveTwoClass : ClassGroup (𝓞 NegFiveField) :=
  ClassGroup.mk0 ⟨negFivePrimeAboveTwoInO, negFivePrimeAboveTwoInO_nonzero⟩

lemma negFivePrimeAboveTwoInO_not_principal :
    ¬ Submodule.IsPrincipal negFivePrimeAboveTwoInO := by
  intro hprin
  obtain ⟨a, ha⟩ := (Submodule.isPrincipal_iff negFivePrimeAboveTwoInO).mp hprin
  have hp : negFivePrimeAboveTwo =
      Ideal.span ({negFiveRingOfIntegersEquiv a} : Set NegFiveIntegers) := by
    calc
      negFivePrimeAboveTwo = Ideal.map
          (negFiveRingOfIntegersEquiv : 𝓞 NegFiveField →+* NegFiveIntegers)
          negFivePrimeAboveTwoInO := negFivePrimeAboveTwoInO_map.symm
      _ = Ideal.map
          (negFiveRingOfIntegersEquiv : 𝓞 NegFiveField →+* NegFiveIntegers)
          (Ideal.span ({a} : Set (𝓞 NegFiveField))) := by
        rw [ha]
      _ = Ideal.span ({negFiveRingOfIntegersEquiv a} : Set NegFiveIntegers) := by
        rw [Ideal.map_span]
        simp
  exact negFive_prime_above_two_not_principal ⟨negFiveRingOfIntegersEquiv a, hp⟩

lemma negFive_class_eq_one_or_prime (C : ClassGroup (𝓞 NegFiveField)) :
    C = 1 ∨ C = negFivePrimeAboveTwoClass := by
  obtain ⟨I, hclass, hbound⟩ :=
    exists_ideal_class_representative_of_minkowski_bound NegFiveField C
  have hnorm_pos : 0 < Ideal.absNorm (I : Ideal (𝓞 NegFiveField)) :=
    Ideal.absNorm_pos_of_nonZeroDivisors I
  have hminkowski_lt :
      (4 / π) ^ nrComplexPlaces NegFiveField *
        ((Module.finrank ℚ NegFiveField)! /
          (Module.finrank ℚ NegFiveField) ^ (Module.finrank ℚ NegFiveField) *
          √|NumberField.discr NegFiveField|) < 3 := by
    convert negFive_minkowski_bound_lt_three using 1 <;> ring
  have hnorm_lt_real :
      (Ideal.absNorm (I : Ideal (𝓞 NegFiveField)) : ℝ) < 3 :=
    lt_of_le_of_lt hbound hminkowski_lt
  have hnorm_lt : Ideal.absNorm (I : Ideal (𝓞 NegFiveField)) < 3 := by
    exact_mod_cast hnorm_lt_real
  have hnorm_cases : Ideal.absNorm (I : Ideal (𝓞 NegFiveField)) = 1 ∨
      Ideal.absNorm (I : Ideal (𝓞 NegFiveField)) = 2 := by omega
  let J : Ideal NegFiveIntegers := Ideal.map
    (negFiveRingOfIntegersEquiv : 𝓞 NegFiveField →+* NegFiveIntegers)
    (I : Ideal (𝓞 NegFiveField))
  have hcard : Nat.card (NegFiveIntegers ⧸ J) =
      Ideal.absNorm (I : Ideal (𝓞 NegFiveField)) := by
    calc
      Nat.card (NegFiveIntegers ⧸ J) =
          Nat.card (𝓞 NegFiveField ⧸ (I : Ideal (𝓞 NegFiveField))) :=
        negFive_quotient_card_map (I : Ideal (𝓞 NegFiveField))
      _ = Ideal.absNorm (I : Ideal (𝓞 NegFiveField)) := by
        simp [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hback : Ideal.map negFiveRingOfIntegersEquiv.symm J =
      (I : Ideal (𝓞 NegFiveField)) := by
    change (Ideal.map
      (negFiveRingOfIntegersEquiv : 𝓞 NegFiveField →+* NegFiveIntegers)
      (I : Ideal (𝓞 NegFiveField))).map negFiveRingOfIntegersEquiv.symm = _
    exact Ideal.map_of_equiv (I := (I : Ideal (𝓞 NegFiveField)))
      (f := negFiveRingOfIntegersEquiv)
  rcases hnorm_cases with hnorm_one | hnorm_two
  · have hcard_one : Nat.card (NegFiveIntegers ⧸ J) = 1 := by
      rw [hcard, hnorm_one]
    have hJtop : J = ⊤ := by
      apply (Ideal.eq_top_iff_one J).mpr
      haveI : Subsingleton (NegFiveIntegers ⧸ J) :=
        (Nat.card_eq_one_iff_unique.mp hcard_one).1
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact Subsingleton.elim _ _
    have hItop : (I : Ideal (𝓞 NegFiveField)) = ⊤ := by
      calc
        (I : Ideal (𝓞 NegFiveField)) = Ideal.map negFiveRingOfIntegersEquiv.symm J :=
          hback.symm
        _ = ⊤ := by rw [hJtop]; simp
    have hprincipal : Submodule.IsPrincipal (I : Ideal (𝓞 NegFiveField)) := by
      rw [hItop]
      apply (Submodule.isPrincipal_iff (⊤ : Ideal (𝓞 NegFiveField))).2
      exact ⟨1, by simp⟩
    left
    calc
      C = ClassGroup.mk0 I := hclass.symm
      _ = 1 := (ClassGroup.mk0_eq_one_iff I.2).2 hprincipal
  · have hcard_two : Nat.card (NegFiveIntegers ⧸ J) = 2 := by
      rw [hcard, hnorm_two]
    have hJprime : J = negFivePrimeAboveTwo :=
      negFive_ideal_eq_prime_of_quotient_card_eq_two J hcard_two
    have hIprime : (I : Ideal (𝓞 NegFiveField)) = negFivePrimeAboveTwoInO := by
      calc
        (I : Ideal (𝓞 NegFiveField)) = Ideal.map negFiveRingOfIntegersEquiv.symm J :=
          hback.symm
        _ = Ideal.map negFiveRingOfIntegersEquiv.symm negFivePrimeAboveTwo := by
          rw [hJprime]
        _ = negFivePrimeAboveTwoInO := rfl
    have hIclass : I = ⟨negFivePrimeAboveTwoInO, negFivePrimeAboveTwoInO_nonzero⟩ :=
      Subtype.ext hIprime
    right
    calc
      C = ClassGroup.mk0 I := hclass.symm
      _ = negFivePrimeAboveTwoClass := by
        rw [hIclass, negFivePrimeAboveTwoClass]

lemma negFive_class_group_card :
    Nat.card (ClassGroup (𝓞 NegFiveField)) = 2 := by
  apply (Nat.card_eq_two_iff' (1 : ClassGroup (𝓞 NegFiveField))).2
  refine ⟨negFivePrimeAboveTwoClass, ?_, ?_⟩
  · intro h
    have hprincipal : Submodule.IsPrincipal negFivePrimeAboveTwoInO :=
      (ClassGroup.mk0_eq_one_iff negFivePrimeAboveTwoInO_nonzero).mp h
    exact negFivePrimeAboveTwoInO_not_principal hprincipal
  · intro C hC
    rcases negFive_class_eq_one_or_prime C with hone | hprime
    · exact (hC hone).elim
    · exact hprime

noncomputable def negFiveClassGroupEquiv :
    ClassGroup (𝓞 NegFiveField) ≃* Multiplicative (ZMod 2) := by
  haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  exact mulEquivOfPrimeCardEq (p := 2) negFive_class_group_card
    (by simpa using (Nat.card_zmod 2))

lemma negFive_class_number_eq_two : NumberField.classNumber NegFiveField = 2 := by
  calc
    NumberField.classNumber NegFiveField = Fintype.card (ClassGroup (𝓞 NegFiveField)) := rfl
    _ = Nat.card (ClassGroup (𝓞 NegFiveField)) := Nat.card_eq_fintype_card.symm
    _ = 2 := negFive_class_group_card

/-- `Cl(ℚ(√−5))` is cyclic of order two, with its nontrivial class represented by the prime above two. -/
@[book_ref "ant5-thm-class-number-two"]
theorem negFive_class_number_two :
    ∃ e : ClassGroup (𝓞 NegFiveField) ≃* Multiplicative (ZMod 2),
      e negFivePrimeAboveTwoClass = Multiplicative.ofAdd 1 ∧
        NumberField.classNumber NegFiveField = 2 ∧ negFivePrimeAboveTwoClass ≠ 1 := by
  refine ⟨negFiveClassGroupEquiv, ?_, negFive_class_number_eq_two, ?_⟩
  · have hpclass : negFivePrimeAboveTwoClass ≠ 1 := by
      intro h
      have hprincipal : Submodule.IsPrincipal negFivePrimeAboveTwoInO :=
        (ClassGroup.mk0_eq_one_iff negFivePrimeAboveTwoInO_nonzero).mp h
      exact negFivePrimeAboveTwoInO_not_principal hprincipal
    have himage : negFiveClassGroupEquiv negFivePrimeAboveTwoClass ≠ 1 := by
      intro h
      apply hpclass
      apply negFiveClassGroupEquiv.injective
      simpa using h
    have htarget : Nat.card (Multiplicative (ZMod 2)) = 2 := by
      simpa using (Nat.card_zmod 2)
    obtain ⟨y, hy, hyuniq⟩ :=
      (Nat.card_eq_two_iff' (1 : Multiplicative (ZMod 2))).mp htarget
    have hone : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
      intro h
      have hzero : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
      norm_num at hzero
    calc
      negFiveClassGroupEquiv negFivePrimeAboveTwoClass = y :=
        hyuniq _ himage
      _ = Multiplicative.ofAdd (1 : ZMod 2) := (hyuniq _ hone).symm
  · intro h
    have hprincipal : Submodule.IsPrincipal negFivePrimeAboveTwoInO :=
      (ClassGroup.mk0_eq_one_iff negFivePrimeAboveTwoInO_nonzero).mp h
    exact negFivePrimeAboveTwoInO_not_principal hprincipal

/-!
The golden-ratio quadratic order is represented by the integral quadratic algebra
`QuadraticAlgebra ℤ 1 1`; its generator satisfies `ω² = ω + 1`. -/
abbrev GoldenIntegers := QuadraticAlgebra ℤ 1 1

def goldenOmegaField : GoldenField :=
  algebraMap ℚ GoldenField (1 / 2) +
    algebraMap ℚ GoldenField (1 / 2) * QuadraticAlgebra.omega

lemma goldenOmegaField_sq : goldenOmegaField ^ 2 = goldenOmegaField + 1 := by
  have hω : (QuadraticAlgebra.omega : GoldenField) ^ 2 = (5 : GoldenField) := by
    simpa [pow_two] using
      (QuadraticAlgebra.omega_mul_omega_eq_algebraMap (a := (5 : ℚ)) (b := (0 : ℚ)))
  have hhalf : (algebraMap ℚ GoldenField (1 / 2) : GoldenField) = (1 / 2 : GoldenField) := by
    norm_num
  unfold goldenOmegaField
  rw [hhalf]
  field_simp
  ring_nf
  rw [hω]
  ring

lemma goldenOmegaField_re : goldenOmegaField.re = (1 / 2 : ℚ) := by
  simp only [goldenOmegaField, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,
    QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, zero_mul, mul_zero, add_zero]

lemma goldenOmegaField_im : goldenOmegaField.im = (1 / 2 : ℚ) := by
  simp only [goldenOmegaField, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,
    QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, mul_one, zero_mul,
    zero_add, add_zero]

def goldenIntegerMap : GoldenIntegers →+* GoldenField :=
  (QuadraticAlgebra.lift (R := ℤ) (a := (1 : ℤ)) (b := (1 : ℤ)) (A := GoldenField)
    ⟨goldenOmegaField, by
      simpa [pow_two, add_comm] using goldenOmegaField_sq⟩).toRingHom

lemma goldenIntegerMap_apply (y : GoldenIntegers) :
    goldenIntegerMap y = (y.re : GoldenField) + (y.im : GoldenField) * goldenOmegaField := by
  simp [goldenIntegerMap, QuadraticAlgebra.lift, Algebra.algebraMap_eq_smul_one]

lemma goldenIntegerMap_re (y : GoldenIntegers) :
    (goldenIntegerMap y).re = (y.re : ℚ) + (y.im : ℚ) / 2 := by
  rw [goldenIntegerMap_apply]
  rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, goldenOmegaField_re]
  simp <;> field_simp

lemma goldenIntegerMap_im (y : GoldenIntegers) :
    (goldenIntegerMap y).im = (y.im : ℚ) / 2 := by
  rw [goldenIntegerMap_apply]
  rw [QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul, goldenOmegaField_im]
  simp <;> field_simp

instance goldenIntegersAlgebra : Algebra GoldenIntegers GoldenField :=
  goldenIntegerMap.toAlgebra

instance goldenIntegersTower : IsScalarTower ℤ GoldenIntegers GoldenField := by
  apply IsScalarTower.of_algebraMap_eq'
  apply RingHom.ext
  intro n
  simp [goldenIntegerMap]

lemma goldenIntegerMap_injective : Function.Injective goldenIntegerMap := by
  intro x y h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  have him' : (x.im : ℚ) = (y.im : ℚ) := by
    have h' : (x.im : ℚ) / 2 = (y.im : ℚ) / 2 := by
      simpa only [goldenIntegerMap_im] using him
    linarith
  have hre' : (x.re : ℚ) = (y.re : ℚ) := by
    have h' : (x.re : ℚ) + (x.im : ℚ) / 2 = (y.re : ℚ) + (y.im : ℚ) / 2 := by
      simpa only [goldenIntegerMap_re] using hre
    rw [him'] at h'
    linarith
  have hreal : x.re = y.re := by exact_mod_cast hre'
  have himag : x.im = y.im := by exact_mod_cast him'
  ext <;> assumption

lemma goldenField_trace_formula (x : GoldenField) :
    Algebra.trace ℚ GoldenField x = 2 * x.re := by
  rw [Algebra.trace_eq_matrix_trace (QuadraticAlgebra.basis 5 0) x]
  rw [Matrix.trace_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, QuadraticAlgebra.basis_repr_apply]
  ring

lemma goldenField_norm_formula (x : GoldenField) :
    Algebra.norm ℚ x = x.re ^ 2 - 5 * x.im ^ 2 := by
  rw [Algebra.norm_eq_matrix_det (QuadraticAlgebra.basis 5 0) x]
  rw [Matrix.det_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, QuadraticAlgebra.basis_repr_apply]
  ring

lemma goldenField_omega_integral : IsIntegral ℤ goldenOmegaField := by
  refine ⟨Polynomial.X ^ 2 - (Polynomial.X + Polynomial.C (1 : ℤ)), ?_, ?_⟩
  · apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X_add_C]
    norm_num
  · simp [Polynomial.aeval_def, goldenOmegaField_sq]

lemma goldenIntegerMap_integral (y : GoldenIntegers) :
    IsIntegral ℤ (goldenIntegerMap y) := by
  rw [goldenIntegerMap_apply]
  exact (isIntegral_intCast y.re).add
    ((isIntegral_intCast y.im).mul goldenField_omega_integral)

lemma even_sub_of_golden_quadratic_relation (t s n : ℤ)
    (h : t ^ 2 - 5 * s ^ 2 = 4 * n) : Even (t - s) := by
  have hmod : (t ^ 2 - 5 * s ^ 2) % 4 = 0 := by rw [h]; norm_num
  have hmod2 : (t ^ 2 - 5 * s ^ 2) % 4 = (t % 2 - s % 2) % 4 := by
    rw [Int.sub_emod, Int.sq_emod_four, Int.mul_emod, Int.sq_emod_four]
    norm_num
  rw [hmod2] at hmod
  have hpar : t % 2 = s % 2 := by omega
  have hsub : (t - s) % 2 = 0 := by rw [Int.sub_emod]; omega
  exact Int.even_iff.mpr hsub

/-- The model `ℤ[(1 + √5)/2]` is the full ring of integers of `GoldenField`. -/
instance goldenField_isIntegralClosure :
    IsIntegralClosure GoldenIntegers ℤ GoldenField where
  algebraMap_injective := by
    change Function.Injective goldenIntegerMap
    exact goldenIntegerMap_injective
  isIntegral_iff := by
    intro x
    constructor
    · intro hx
      have htrace : IsIntegral ℤ (2 * x.re) := by
        have h := Algebra.isIntegral_trace (L := ℚ) hx
        simpa only [goldenField_trace_formula] using h
      have hnorm : IsIntegral ℤ (x.re ^ 2 - 5 * x.im ^ 2) := by
        have h := Algebra.isIntegral_norm ℚ hx
        simpa only [goldenField_norm_formula] using h
      obtain ⟨t, ht⟩ := rational_integral_to_int (2 * x.re) htrace
      obtain ⟨n, hn⟩ :=
        rational_integral_to_int (x.re ^ 2 - 5 * x.im ^ 2) hnorm
      have hfive : IsIntegral ℤ (5 * (2 * x.im) ^ 2) := by
        have heq : 5 * (2 * x.im) ^ 2 = (t ^ 2 - 4 * n : ℤ) := by
          push_cast
          rw [ht, hn]
          ring
        rw [heq]
        exact isIntegral_intCast (t ^ 2 - 4 * n)
      obtain ⟨s, hs⟩ := rational_int_of_five_sq (2 * x.im) hfive
      have hquad : t ^ 2 - 5 * s ^ 2 = 4 * n := by
        have hq : (t ^ 2 - 5 * s ^ 2 : ℚ) = 4 * n := by rw [ht, hs, hn]; ring
        exact_mod_cast hq
      obtain ⟨k, hk⟩ := even_sub_of_golden_quadratic_relation t s n hquad
      refine ⟨(⟨k, s⟩ : GoldenIntegers), ?_⟩
      change goldenIntegerMap ⟨k, s⟩ = x
      apply QuadraticAlgebra.ext
      · rw [goldenIntegerMap_re]
        have hkq : (t : ℚ) - s = 2 * k := by
          have hk' := congrArg (fun z : ℤ => (z : ℚ)) hk
          push_cast at hk'
          nlinarith
        linarith [ht, hs]
      · rw [goldenIntegerMap_im]
        linarith [hs]
    · rintro ⟨y, hy⟩
      change goldenIntegerMap y = x at hy
      rw [← hy]
      exact goldenIntegerMap_integral y

noncomputable def goldenRealAlgHom : GoldenField →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨Real.sqrt 5, by
    simpa [pow_two] using (Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num))⟩

noncomputable def goldenConjugateAlgHom : GoldenField →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨-Real.sqrt 5, by
    simp [pow_two, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]⟩

lemma goldenRealAlgHom_omega :
    goldenRealAlgHom (QuadraticAlgebra.omega : GoldenField) = Real.sqrt 5 := by
  simp [goldenRealAlgHom, QuadraticAlgebra.lift]

lemma goldenConjugateAlgHom_omega :
    goldenConjugateAlgHom (QuadraticAlgebra.omega : GoldenField) = -Real.sqrt 5 := by
  simp [goldenConjugateAlgHom, QuadraticAlgebra.lift]

lemma goldenRealAlgHom_goldenOmegaField :
    goldenRealAlgHom goldenOmegaField = Real.goldenRatio := by
  unfold goldenOmegaField
  simp only [map_add, map_mul, AlgHom.commutes, goldenRealAlgHom_omega]
  norm_num [Real.goldenRatio] <;> ring

lemma goldenConjugateAlgHom_goldenOmegaField :
    goldenConjugateAlgHom goldenOmegaField = Real.goldenConj := by
  unfold goldenOmegaField
  simp only [map_add, map_mul, AlgHom.commutes, goldenConjugateAlgHom_omega]
  norm_num [Real.goldenConj] <;> ring

noncomputable def goldenRealMap : GoldenIntegers →+* ℝ :=
  goldenRealAlgHom.toRingHom.comp goldenIntegerMap

noncomputable def goldenConjugateMap : GoldenIntegers →+* ℝ :=
  goldenConjugateAlgHom.toRingHom.comp goldenIntegerMap

lemma goldenRealMap_apply (x : GoldenIntegers) :
    goldenRealMap x = (x.re : ℝ) + (x.im : ℝ) * Real.goldenRatio := by
  simp [goldenRealMap, goldenIntegerMap_apply, goldenRealAlgHom_goldenOmegaField]

lemma goldenConjugateMap_apply (x : GoldenIntegers) :
    goldenConjugateMap x = (x.re : ℝ) + (x.im : ℝ) * Real.goldenConj := by
  simp [goldenConjugateMap, goldenIntegerMap_apply, goldenConjugateAlgHom_goldenOmegaField]

lemma goldenEmbeddings_add (x : GoldenIntegers) :
    goldenRealMap x + goldenConjugateMap x = ((2 * x.re + x.im : ℤ) : ℝ) := by
  rw [goldenRealMap_apply, goldenConjugateMap_apply]
  push_cast
  calc
    _ = (x.re : ℝ) + x.re + x.im *
        (Real.goldenRatio + Real.goldenConj) := by ring
    _ = _ := by rw [Real.goldenRatio_add_goldenConj]; ring

lemma goldenEmbeddings_mul (x : GoldenIntegers) :
    goldenRealMap x * goldenConjugateMap x = (x.norm : ℝ) := by
  rw [goldenRealMap_apply, goldenConjugateMap_apply, QuadraticAlgebra.norm_def]
  push_cast
  calc
    _ = (x.re : ℝ) ^ 2 + (x.re : ℝ) * x.im *
        (Real.goldenRatio + Real.goldenConj) +
          (x.im : ℝ) ^ 2 * (Real.goldenRatio * Real.goldenConj) := by ring
    _ = _ := by rw [Real.goldenRatio_add_goldenConj, Real.goldenRatio_mul_goldenConj]; ring

lemma goldenRealAlgHom_injective : Function.Injective goldenRealAlgHom := by
  intro x y h
  have h0 : goldenRealAlgHom (x - y) = 0 := by simp [map_sub, h]
  by_contra hxy
  have hx : IsUnit (x - y) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hxy)
  have hunit : IsUnit (goldenRealAlgHom (x - y)) := hx.map goldenRealAlgHom.toRingHom
  exact (isUnit_iff_ne_zero.mp hunit) h0

lemma goldenRealMap_injective : Function.Injective goldenRealMap := by
  intro x y h
  apply goldenIntegerMap_injective
  apply goldenRealAlgHom_injective
  simpa [goldenRealMap] using h

lemma goldenOmegaOrder_isUnit : IsUnit (QuadraticAlgebra.omega : GoldenIntegers) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
  norm_num [QuadraticAlgebra.norm_def]

noncomputable def goldenOmegaOrderUnit : GoldenIntegersˣ := goldenOmegaOrder_isUnit.unit

lemma goldenOmegaOrderUnit_val :
    (goldenOmegaOrderUnit : GoldenIntegers) = QuadraticAlgebra.omega :=
  goldenOmegaOrder_isUnit.unit_spec

noncomputable def goldenRealUnitsMap : GoldenIntegersˣ →* ℝˣ :=
  Units.map goldenRealMap.toMonoidHom

lemma goldenRealUnitsMap_val (u : GoldenIntegersˣ) :
    (goldenRealUnitsMap u : ℝ) = goldenRealMap u := rfl

lemma goldenRealUnitsMap_goldenOmegaOrderUnit :
    (goldenRealUnitsMap goldenOmegaOrderUnit : ℝˣ) =
      (Units.mk0 Real.goldenRatio Real.goldenRatio_ne_zero) := by
  apply Units.ext
  change goldenRealMap (goldenOmegaOrderUnit : GoldenIntegers) = Real.goldenRatio
  rw [goldenOmegaOrderUnit_val, goldenRealMap_apply]
  simp

lemma int_isUnit_eq_one_or_neg_one {z : ℤ} (hz : IsUnit z) : z = 1 ∨ z = -1 := by
  have hnat : z.natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp hz
  cases z with
  | ofNat n =>
    simp at hnat
    have hn : n = 1 := by omega
    subst n
    exact Or.inl rfl
  | negSucc n =>
    simp at hnat
    have hn : n = 0 := by omega
    subst n
    exact Or.inr rfl

lemma goldenOrderUnit_norm_eq_one_or_neg_one (u : GoldenIntegersˣ) :
    u.val.norm = 1 ∨ u.val.norm = -1 :=
  int_isUnit_eq_one_or_neg_one ((QuadraticAlgebra.isUnit_iff_norm_isUnit).mp u.isUnit)

noncomputable def goldenOrderEquivRingOfIntegers :
    GoldenIntegers ≃ₐ[ℤ] 𝓞 GoldenField :=
  IsIntegralClosure.equiv ℤ GoldenIntegers GoldenField (𝓞 GoldenField)

noncomputable def goldenOrderUnitsEquiv : GoldenIntegersˣ ≃* (𝓞 GoldenField)ˣ :=
  Units.mapEquiv goldenOrderEquivRingOfIntegers.toMulEquiv

noncomputable def goldenOmegaUnit : (𝓞 GoldenField)ˣ :=
  goldenOrderUnitsEquiv goldenOmegaOrderUnit

lemma goldenMinusOneOrder_isUnit : IsUnit (-1 : GoldenIntegers) :=
  IsUnit.neg isUnit_one

noncomputable def goldenMinusOneOrderUnit : GoldenIntegersˣ :=
  goldenMinusOneOrder_isUnit.unit

lemma goldenMinusOneOrderUnit_val :
    (goldenMinusOneOrderUnit : GoldenIntegers) = -1 :=
  goldenMinusOneOrder_isUnit.unit_spec

noncomputable def goldenMinusOneUnit : (𝓞 GoldenField)ˣ :=
  goldenOrderUnitsEquiv goldenMinusOneOrderUnit

lemma exists_int_mul_golden_power_interval (r : ℝ) (hr : 0 < r) :
    ∃ n : ℤ, 1 ≤ r * Real.goldenRatio ^ n ∧
      r * Real.goldenRatio ^ n < Real.goldenRatio := by
  let q : ℝ := Real.log r / Real.log Real.goldenRatio
  let m : ℤ := Int.floor q
  have hlogφ : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hqlog : Real.log Real.goldenRatio * q = Real.log r := by
    dsimp [q]
    field_simp [hlogφ.ne']
  have hrpow : Real.goldenRatio ^ q = r := by
    rw [Real.rpow_def_of_pos Real.goldenRatio_pos, hqlog, Real.exp_log hr]
  have hqlo : (m : ℝ) ≤ q := by
    exact Int.floor_le q
  have hqhi : q < (m : ℝ) + 1 := by
    exact Int.lt_floor_add_one q
  have hdifflo : 0 ≤ q - (m : ℝ) := by linarith
  have hdiffhi : q - (m : ℝ) < 1 := by linarith
  have hratio : r * Real.goldenRatio ^ (-m : ℤ) =
      Real.goldenRatio ^ (q - (m : ℝ)) := by
    calc
      r * Real.goldenRatio ^ (-m : ℤ) =
          Real.goldenRatio ^ q * Real.goldenRatio ^ (-m : ℤ) := by rw [hrpow]
      _ = Real.goldenRatio ^ (q + (-m : ℤ)) :=
        (Real.rpow_add_intCast Real.goldenRatio_ne_zero q (-m)).symm
      _ = Real.goldenRatio ^ (q - (m : ℝ)) := by congr 1 <;> push_cast <;> ring
  refine ⟨-m, ?_, ?_⟩
  · rw [hratio]
    simpa using
      (Real.rpow_le_rpow_of_exponent_le (le_of_lt Real.one_lt_goldenRatio) hdifflo)
  · rw [hratio]
    simpa using
      (Real.rpow_lt_rpow_of_exponent_lt Real.one_lt_goldenRatio hdiffhi)

lemma reciprocal_add_gt_two {x : ℝ} (hx : 1 < x) : 2 < x + x⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hfactor : x + x⁻¹ - 2 = (x - 1) ^ 2 / x := by
    field_simp [hx0.ne']
    ring
  have hpos : 0 < (x - 1) ^ 2 / x :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt hx))) hx0
  linarith

lemma reciprocal_add_lt_of_lt {x y : ℝ} (hx : 1 < x) (hy : 1 < y) (hxy : x < y) :
    x + x⁻¹ < y + y⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hxy0 : 0 < y - x := sub_pos.mpr hxy
  have hxyProd : 0 < x * y := mul_pos hx0 hy0
  have hcross2 : 0 < x * y - 1 := by
    nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)]
  have hcross : 0 < (y - x) * (x * y - 1) := mul_pos hxy0 hcross2
  have hfactor : y + y⁻¹ - (x + x⁻¹) =
      ((y - x) * (x * y - 1)) / (x * y) := by
    field_simp [hx0.ne', hy0.ne']
    ring
  have hpos : 0 < y + y⁻¹ - (x + x⁻¹) := by
    rw [hfactor]
    exact div_pos hcross hxyProd
  linarith

lemma reciprocal_sub_pos {x : ℝ} (hx : 1 < x) : 0 < x - x⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hix : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
  linarith

lemma reciprocal_sub_lt_of_lt {x y : ℝ} (hx : 1 < x) (hy : 1 < y) (hxy : x < y) :
    x - x⁻¹ < y - y⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hxy0 : 0 < y - x := sub_pos.mpr hxy
  have hxyProd : 0 < x * y := mul_pos hx0 hy0
  have hcross2 : 0 < x * y + 1 := by positivity
  have hcross : 0 < (y - x) * (x * y + 1) := mul_pos hxy0 hcross2
  have hfactor : (y - y⁻¹) - (x - x⁻¹) =
      ((y - x) * (x * y + 1)) / (x * y) := by
    field_simp [hx0.ne', hy0.ne']
    ring
  have hpos : 0 < (y - y⁻¹) - (x - x⁻¹) := by
    rw [hfactor]
    exact div_pos hcross hxyProd
  linarith

lemma no_golden_order_unit_between_one_and_phi (u : GoldenIntegersˣ)
    (hlo : 1 < goldenRealMap u.val) (hhi : goldenRealMap u.val < Real.goldenRatio) : False := by
  let r : ℝ := goldenRealMap u.val
  let c : ℝ := goldenConjugateMap u.val
  let t : ℤ := 2 * u.val.re + u.val.im
  have hr : 1 < r := hlo
  have hrpos : 0 < r := lt_trans zero_lt_one hr
  have hsum : r + c = (t : ℝ) := by
    dsimp [r, c, t]
    exact goldenEmbeddings_add u.val
  have hprod : r * c = (u.val.norm : ℝ) := by
    dsimp [r, c]
    exact goldenEmbeddings_mul u.val
  have hphiInv : 0 < Real.goldenRatio⁻¹ := inv_pos.mpr Real.goldenRatio_pos
  have hphiInvLt : Real.goldenRatio⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio
  rcases goldenOrderUnit_norm_eq_one_or_neg_one u with hnorm | hnorm
  · have hprod1 : r * c = 1 := by simpa [hnorm] using hprod
    have hc : c = r⁻¹ := by
      dsimp [c]
      field_simp [hrpos.ne']
      simpa [c, mul_comm] using hprod1
    have htlo : 2 < (t : ℝ) := by
      rw [← hsum, hc]
      exact reciprocal_add_gt_two hr
    have hthi : (t : ℝ) < 3 := by
      calc
        (t : ℝ) = r + r⁻¹ := by rw [← hsum, hc]
        _ < Real.goldenRatio + Real.goldenRatio⁻¹ :=
          reciprocal_add_lt_of_lt hr Real.one_lt_goldenRatio hhi
        _ < 3 := by linarith [Real.goldenRatio_lt_two, hphiInvLt]
    have htlo' : 2 < t := by exact_mod_cast htlo
    have hthi' : t < 3 := by exact_mod_cast hthi
    omega
  · have hprodNeg : r * c = -1 := by simpa [hnorm] using hprod
    have hc : c = -r⁻¹ := by
      dsimp [c]
      field_simp [hrpos.ne']
      simpa [c, mul_comm] using hprodNeg
    have hphiDiff : Real.goldenRatio - Real.goldenRatio⁻¹ = 1 := by
      rw [Real.inv_goldenRatio]
      linarith [Real.goldenRatio_add_goldenConj]
    have htlo : 0 < (t : ℝ) := by
      rw [← hsum, hc]
      exact reciprocal_sub_pos hr
    have hthi : (t : ℝ) < 1 := by
      calc
        (t : ℝ) = r - r⁻¹ := by rw [← hsum, hc]; ring
        _ < Real.goldenRatio - Real.goldenRatio⁻¹ :=
          reciprocal_sub_lt_of_lt hr Real.one_lt_goldenRatio hhi
        _ = 1 := hphiDiff
    have htlo' : 0 < t := by exact_mod_cast htlo
    have hthi' : t < 1 := by exact_mod_cast hthi
    omega

lemma goldenRealMap_orderUnit_zpow (n : ℤ) :
    goldenRealMap ((goldenOmegaOrderUnit ^ n : GoldenIntegersˣ) : GoldenIntegers) =
      Real.goldenRatio ^ n := by
  calc
    goldenRealMap ((goldenOmegaOrderUnit ^ n : GoldenIntegersˣ) : GoldenIntegers) =
        (goldenRealUnitsMap (goldenOmegaOrderUnit ^ n) : ℝ) :=
      (goldenRealUnitsMap_val _).symm
    _ = ((goldenRealUnitsMap goldenOmegaOrderUnit) ^ n : ℝ) := by simp
    _ = Real.goldenRatio ^ n := by
      rw [goldenRealUnitsMap_goldenOmegaOrderUnit]
      simp

lemma goldenRealMap_mul_orderUnit_zpow (u : GoldenIntegersˣ) (n : ℤ) :
    goldenRealMap ((u * goldenOmegaOrderUnit ^ n : GoldenIntegersˣ) : GoldenIntegers) =
      goldenRealMap (u : GoldenIntegers) * Real.goldenRatio ^ n := by
  calc
    goldenRealMap ((u * goldenOmegaOrderUnit ^ n : GoldenIntegersˣ) : GoldenIntegers) =
        (goldenRealUnitsMap (u * goldenOmegaOrderUnit ^ n) : ℝ) :=
      (goldenRealUnitsMap_val _).symm
    _ = (goldenRealUnitsMap u : ℝ) *
        (goldenRealUnitsMap (goldenOmegaOrderUnit ^ n) : ℝ) := by
      rw [map_mul]
      simp only [Units.val_mul]
    _ = goldenRealMap (u : GoldenIntegers) * Real.goldenRatio ^ n := by
      rw [goldenRealUnitsMap_val (goldenOmegaOrderUnit ^ n),
        goldenRealMap_orderUnit_zpow, goldenRealUnitsMap_val u]

lemma positive_golden_order_unit_is_zpow (u : GoldenIntegersˣ)
    (hu : 0 < goldenRealMap (u : GoldenIntegers)) :
    ∃ n : ℤ, u = goldenOmegaOrderUnit ^ n := by
  obtain ⟨n, hnlo, hnhi⟩ :=
    exists_int_mul_golden_power_interval (goldenRealMap (u : GoldenIntegers)) hu
  let v : GoldenIntegersˣ := u * goldenOmegaOrderUnit ^ n
  have hv : goldenRealMap (v : GoldenIntegers) =
      goldenRealMap (u : GoldenIntegers) * Real.goldenRatio ^ n := by
    simpa [v] using goldenRealMap_mul_orderUnit_zpow u n
  have hvlo : 1 ≤ goldenRealMap (v : GoldenIntegers) := by rw [hv]; exact hnlo
  have hvhi : goldenRealMap (v : GoldenIntegers) < Real.goldenRatio := by
    rw [hv]
    exact hnhi
  have hvone : goldenRealMap (v : GoldenIntegers) = 1 := by
    by_contra hne
    have hgt : 1 < goldenRealMap (v : GoldenIntegers) := lt_of_le_of_ne hvlo (Ne.symm hne)
    exact (no_golden_order_unit_between_one_and_phi v hgt hvhi).elim
  have hvval : (v : GoldenIntegers) = 1 := by
    apply goldenRealMap_injective
    simpa using hvone
  have hvunit : v = 1 := Units.ext hvval
  have hvunit' : u * goldenOmegaOrderUnit ^ n = 1 := by simpa [v] using hvunit
  refine ⟨-n, ?_⟩
  calc
    u = (u * goldenOmegaOrderUnit ^ n) * goldenOmegaOrderUnit ^ (-n) := by group
    _ = 1 * goldenOmegaOrderUnit ^ (-n) := by rw [hvunit']
    _ = goldenOmegaOrderUnit ^ (-n) := one_mul _

lemma goldenMinusOneOrderUnit_sq : goldenMinusOneOrderUnit ^ 2 = 1 := by
  apply Units.ext
  simp [goldenMinusOneOrderUnit_val]

lemma goldenRealMap_minusOneOrderUnit :
    goldenRealMap (goldenMinusOneOrderUnit : GoldenIntegers) = -1 := by
  rw [goldenMinusOneOrderUnit_val]
  simp

theorem golden_order_units_classification (u : GoldenIntegersˣ) :
    ∃ n : ℤ, u = goldenOmegaOrderUnit ^ n ∨
      u = goldenMinusOneOrderUnit * goldenOmegaOrderUnit ^ n := by
  by_cases hu : 0 < goldenRealMap (u : GoldenIntegers)
  · obtain ⟨n, hn⟩ := positive_golden_order_unit_is_zpow u hu
    exact ⟨n, Or.inl hn⟩
  · have hrealUnit : IsUnit (goldenRealMap (u : GoldenIntegers)) := by
      rw [← goldenRealUnitsMap_val u]
      exact (goldenRealUnitsMap u).isUnit
    have hrealNe : goldenRealMap (u : GoldenIntegers) ≠ 0 :=
      isUnit_iff_ne_zero.mp hrealUnit
    have hneg : goldenRealMap (u : GoldenIntegers) < 0 :=
      lt_of_le_of_ne (le_of_not_gt hu) hrealNe
    let v : GoldenIntegersˣ := goldenMinusOneOrderUnit * u
    have hvpos : 0 < goldenRealMap (v : GoldenIntegers) := by
      change 0 < goldenRealMap
        ((goldenMinusOneOrderUnit : GoldenIntegers) * (u : GoldenIntegers))
      rw [map_mul, goldenRealMap_minusOneOrderUnit]
      simpa using neg_pos.mpr hneg
    obtain ⟨n, hn⟩ := positive_golden_order_unit_is_zpow v hvpos
    have hu' : u = goldenMinusOneOrderUnit * goldenOmegaOrderUnit ^ n := by
      calc
        u = goldenMinusOneOrderUnit *
            (goldenMinusOneOrderUnit * u) := by
              symm
              calc
                goldenMinusOneOrderUnit *
                    (goldenMinusOneOrderUnit * u) =
                  (goldenMinusOneOrderUnit * goldenMinusOneOrderUnit) * u := by
                    rw [← mul_assoc]
                _ = u := by rw [← sq, goldenMinusOneOrderUnit_sq]; simp
        _ = goldenMinusOneOrderUnit * goldenOmegaOrderUnit ^ n := by
          simpa [v] using congrArg
            (fun z : GoldenIntegersˣ => goldenMinusOneOrderUnit * z) hn
    exact ⟨n, Or.inr hu'⟩

@[book_ref "ant5-thm-golden-units"]
theorem golden_units (u : (𝓞 GoldenField)ˣ) :
    ∃ n : ℤ, u = goldenOmegaUnit ^ n ∨
      u = goldenMinusOneUnit * goldenOmegaUnit ^ n := by
  let v : GoldenIntegersˣ := goldenOrderUnitsEquiv.symm u
  obtain ⟨n, hu | hu⟩ := golden_order_units_classification v
  · refine ⟨n, Or.inl ?_⟩
    simpa [v, goldenOmegaUnit] using congrArg goldenOrderUnitsEquiv hu
  · refine ⟨n, Or.inr ?_⟩
    simpa [v, goldenOmegaUnit, goldenMinusOneUnit] using
      congrArg goldenOrderUnitsEquiv hu


/-!
Honest gaps: the ideal-factorization remark is formalized only for its class-number-one/PID equivalence; unique prime-ideal factorization and its equivalence with element unique factorization are not separately proved here. The textbook states `O_{ℚ(√−5)} = ℤ[√−5]`; this file models the explicit ring by `Zsqrtd (-5)`, and the norm-two ideal's quotient cardinality, square, nonprincipality, and the two irreducible factorizations of 6 are formalized above.
The full Dirichlet unit theorem is formalized above using Mathlib's number-field unit API. The low-degree unit-rank examples remain open. The golden unit theorem is proved and tagged: `GoldenIntegers = QuadraticAlgebra ℤ 1 1` is identified with the full ring of integers of `GoldenField`, and every unit is a signed integral power of the image of `(1 + √5)/2`. The logarithmic-rank exercise also depends on explicit field embeddings and the Dirichlet logarithm map. The cubic-bound exercise is formalized only for its requested numerical constant; listing ideal norms would additionally require a specified numerical value of the discriminant.
-/

end AlgebraicGeometryAndNumberTheory.ClassGroupsAndUnits

module

public import Mathlib
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Data.Nat.Choose.Multinomial
public meta import WebMeta


/-
Copyright: Part V notes.
-/


@[expose]
public section

/-!
# Combinatorics: Vandermonde, Burnside, derangements

Checked companions to Chapter V.2.  Each declaration is an exact restatement
of a mathlib theorem in the notation of the chapter, so the chapter can display
the statement it actually uses instead of a paraphrase.

Regions displayed in the chapter:

* `p5-comb-binomial` — Vandermonde's identity and the binomial sum;
* `p5-comb-burnside` — Burnside's orbit-counting lemma;
* `p5-comb-derangements` — the alternating sum for derangements.
-/

namespace DiscreteMathematics.Combinatorics

open Finset

/-! ## Binomial coefficients -/

-- BEGIN: p5-comb-binomial

/-- Vandermonde's identity: choosing `k` objects from a disjoint union of an
`m`-element and an `n`-element set splits according to how many are chosen from
the first part.  The sum is over the antidiagonal of `k`, the pairs
`(i, j)` with `i + j = k`. -/
theorem vandermonde (m n k : ℕ) :
    (m + n).choose k
      = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
          m.choose ij.1 * n.choose ij.2 :=
  Nat.add_choose_eq m n k

/-- The rows of Pascal's triangle sum to a power of two: a set with `n`
elements has `2 ^ n` subsets, counted by size. -/
theorem sum_choose (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), n.choose k = 2 ^ n :=
  Nat.sum_range_choose n

-- END: p5-comb-binomial

/-! ## Burnside's lemma -/

-- BEGIN: p5-comb-burnside

/-- Burnside's lemma: the sum of the numbers of points fixed by the elements of
a finite group equals the number of orbits times the order of the group.  A
group action, finiteness of the group, and finiteness of each fixed-point set
are hypotheses; the orbit quotient must be finite as well. -/
theorem burnside (G X : Type*) [Group G] [MulAction G X] [Fintype G]
    [∀ g : G, Fintype (MulAction.fixedBy X g)]
    [Fintype (Quotient (MulAction.orbitRel G X))] :
    ∑ g : G, Fintype.card (MulAction.fixedBy X g)
      = Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G :=
  MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X

-- END: p5-comb-burnside

/-! ## Derangements -/

-- BEGIN: p5-comb-derangements

/-- The number of derangements of an `n`-element set, as an alternating sum of
falling factorials, in the integer form in which the cancellation is visible. -/
theorem derangements_sum (n : ℕ) :
    (numDerangements n : ℤ)
      = ∑ k ∈ Finset.range (n + 1),
          (-1) ^ k * ((k + 1).ascFactorial (n - k) : ℤ) :=
  numDerangements_sum n

-- END: p5-comb-derangements

end DiscreteMathematics.Combinatorics



@[expose] public section

namespace DiscreteMathematics.Combinatorics

open Finset
open scoped BigOperators

/-- A type is finite exactly when it is equivalent to an initial segment. -/
@[book_ref "dm-c-def-cardinality"]
def IsFiniteSet (α : Type*) : Prop := ∃ n : ℕ, Nonempty (α ≃ Fin n)

/-- Equinumerosity is the existence of a bijection. -/
@[book_ref "dm-c-def-cardinality"]
def Equinumerous (α β : Type*) : Prop := Nonempty (α ≃ β)

/-- The unique initial-segment size of a finite type. -/
@[book_ref "dm-c-def-cardinality"]
noncomputable def cardinality (α : Type*) (h : IsFiniteSet α) : ℕ := Classical.choose h

theorem cardinality_spec (α : Type*) (h : IsFiniteSet α) :
    Nonempty (α ≃ Fin (cardinality α h)) := Classical.choose_spec h

/-- An injection from a larger initial segment into a smaller one cannot exist. -/
@[book_ref "dm-c-lem-no-injection"]
theorem no_injection_from_larger_initial_segment {m n : ℕ} (h : m > n) :
    ¬ ∃ f : Fin m → Fin n, Function.Injective f := by
  rintro ⟨f, hf⟩
  have hcard : Fintype.card (Fin m) ≤ Fintype.card (Fin n) :=
    Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hcard
  omega

/-- Two initial segments equivalent to the same set have equal lengths. -/
@[book_ref "dm-c-lem-cardinality-unique"]
theorem cardinality_unique {α : Type*} {m n : ℕ}
    (hm : Nonempty (α ≃ Fin m)) (hn : Nonempty (α ≃ Fin n)) : m = n := by
  rcases hm with ⟨em⟩
  rcases hn with ⟨en⟩
  have h := Fintype.card_congr (em.symm.trans en)
  simpa using h

/-- Equinumerosity is an equivalence relation. -/
@[book_ref "dm-c-lem-bijection"]
theorem equinumerous_equivalence : Equivalence (@Equinumerous) := by
  constructor
  · intro α
    exact ⟨Equiv.refl α⟩
  · intro α β h
    rcases h with ⟨e⟩
    exact ⟨e.symm⟩
  · intro α β γ h₁ h₂
    rcases h₁ with ⟨e₁⟩
    rcases h₂ with ⟨e₂⟩
    exact ⟨e₁.trans e₂⟩

/-- Cardinality is invariant under a bijection between finite types. -/
@[book_ref "dm-c-lem-bijection"]
theorem bijection_preserves_cardinality {α β : Type*} (e : α ≃ β)
    (hα : IsFiniteSet α) (hβ : IsFiniteSet β) :
    cardinality α hα = cardinality β hβ := by
  rcases cardinality_spec α hα with ⟨eα⟩
  rcases cardinality_spec β hβ with ⟨eβ⟩
  have h := Fintype.card_congr (eα.symm.trans (e.trans eβ))
  simpa using h

/-- Bijections preserve finiteness and the cardinality defined by initial segments. -/
@[book_ref "dm-c-lem-bijection"]
theorem bijection_rule {α β : Type*} (e : α ≃ β) :
    (IsFiniteSet α ↔ IsFiniteSet β) ∧
      (∀ hα : IsFiniteSet α, ∀ hβ : IsFiniteSet β,
        cardinality α hα = cardinality β hβ) := by
  constructor
  · constructor
    · rintro ⟨n, ⟨en⟩⟩
      exact ⟨n, ⟨e.symm.trans en⟩⟩
    · rintro ⟨n, ⟨en⟩⟩
      exact ⟨n, ⟨e.trans en⟩⟩
  · intro hα hβ
    exact bijection_preserves_cardinality e hα hβ

/-- A finite set represented by a `Finset` has its usual finset cardinality. -/
@[book_ref "dm-c-def-cardinality"]
def finsetCardinality {α : Type*} (s : Finset α) : ℕ := s.card

/-- The two-set and fiberwise forms of the finite sum rule. -/
@[book_ref "dm-c-lem-sum-rule"]
theorem sum_rule {α β : Type*} [DecidableEq α] (A B : Finset α) (hAB : Disjoint A B) :
    (A ∪ B).card = A.card + B.card ∧
      ∀ (S : Finset β) (blocks : β → Finset α),
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (blocks i) (blocks j)) →
        (S.biUnion blocks).card = ∑ i ∈ S, (blocks i).card := by
  constructor
  · exact Finset.card_union_of_disjoint hAB
  · intro S blocks hdisj
    rw [Finset.card_biUnion hdisj]

/-- Cartesian products and finite disjoint unions of fibers obey the product rule. -/
@[book_ref "dm-c-lem-product-rule"]
theorem product_rule {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) :
    (A ×ˢ B).card = A.card * B.card ∧
      ∀ (S : Finset α) (fibers : α → Finset β),
        Fintype.card (Σ s : {x // x ∈ S}, {b // b ∈ fibers s.1}) =
          ∑ s : {x // x ∈ S}, Fintype.card {b // b ∈ fibers s.1} ∧
        ∀ q : ℕ, (∀ s : {x // x ∈ S}, Fintype.card {b // b ∈ fibers s.1} = q) →
          (∑ s : {x // x ∈ S}, Fintype.card {b // b ∈ fibers s.1}) = S.card * q := by
  classical
  constructor
  · exact Finset.card_product A B
  · intro S fibers
    constructor
    · exact Fintype.card_sigma
    · intro q hq
      simp [hq]

/-- The cardinality of all ordered `k`-permutations of an `n`-element set. -/
@[book_ref "dm-c-def-perm"]
def kPermutations (α : Type*) (k : ℕ) := Fin k ↪ α

/-- The cardinality of the set of `k`-subsets of a finite type. -/
@[book_ref "dm-c-def-perm"]
def kCombinations (α : Type*) (k : ℕ) := {s : Finset α // s.card = k}

/-- The falling factorial notation used for ordered selections. -/
@[book_ref "dm-c-def-perm"]
def fallingFactorial (n k : ℕ) : ℕ := n.descFactorial k

/-- A permutation of a type is an equivalence from the type to itself. -/
@[book_ref "dm-c-def-perm"]
def Permutations (α : Type*) := Equiv.Perm α

/-- The number of ordered k-permutations of an n-element set. -/
@[book_ref "dm-c-def-perm"]
theorem card_kPermutations_fin (n k : ℕ) :
    Nat.card (kPermutations (Fin n) k) = n.descFactorial k := by
  classical
  simp [kPermutations, Nat.card_eq_fintype_card]

/-- The number of k-combinations of an n-element set. -/
@[book_ref "dm-c-def-perm"]
theorem card_kCombinations_fin (n k : ℕ) :
    Nat.card (kCombinations (Fin n) k) = Nat.choose n k := by
  classical
  simp [kCombinations, Nat.card_eq_fintype_card]

/-- Complementation exchanges two-subsets and four-subsets of a six-element set. -/
def complementTwoFour : kCombinations (Fin 6) 2 ≃ kCombinations (Fin 6) 4 where
  toFun s := ⟨Finset.univ \ s.1, by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s.1)]
    simp [s.2]⟩
  invFun s := ⟨Finset.univ \ s.1, by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s.1)]
    simp [s.2]⟩
  left_inv s := by
    apply Subtype.ext
    ext x
    simp
  right_inv s := by
    apply Subtype.ext
    ext x
    simp

/-- The foundational counting exercise, with all requested finite counts. -/
@[book_ref "dm-c-exer-foundational"]
theorem foundational_counting_exercise :
    Nat.card (Fin 6 → Fin 4) = 4096 ∧
      Nat.card (kPermutations (Fin 4) 6) = 0 ∧
      Nat.card (kPermutations (Fin 6) 4) = 360 ∧
      Nat.card (kCombinations (Fin 6) 2) = 15 ∧
      Nat.card (kCombinations (Fin 6) 3) = 20 ∧
      Nonempty (kCombinations (Fin 6) 2 ≃ kCombinations (Fin 6) 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨complementTwoFour⟩⟩
  · norm_num
  · rw [card_kPermutations_fin]
    norm_num [kPermutations]
  · rw [card_kPermutations_fin]
    norm_num [kPermutations, Nat.descFactorial]
  · rw [card_kCombinations_fin]
    decide
  · rw [card_kCombinations_fin]
    decide

/-- Symmetry of binomial coefficients. -/
@[book_ref "dm-c-lem-binom-sym"]
theorem binomial_symmetry {n k : ℕ} (hk : k ≤ n) :
    Nat.choose n k = Nat.choose n (n - k) := by
  exact (Nat.choose_symm hk).symm

/-- Pascal's identity in the interior of a row of the binomial coefficients. -/
@[book_ref "dm-c-lem-pascal"]
theorem pascal_identity {n k : ℕ} (hk₀ : 1 ≤ k) (hkn : k ≤ n - 1) :
    Nat.choose n k = Nat.choose (n - 1) (k - 1) + Nat.choose (n - 1) k := by
  have hn : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hk : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  simpa [hn, hk] using Nat.choose_succ_succ' (n - 1) (k - 1)

/-- The binomial theorem over a commutative ring. -/
@[book_ref "dm-c-thm-binomial"]
theorem binomial_theorem {R : Type*} [CommRing R] (a b : R) (n : ℕ) :
    (a + b) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * a ^ k * b ^ (n - k) := by
  simpa [mul_comm, mul_left_comm, mul_assoc] using (add_pow a b n)

/-- The multinomial theorem for a finite family in a commutative ring. -/
@[book_ref "dm-c-thm-multinomial"]
theorem multinomial_theorem {α R : Type*} [DecidableEq α] [CommRing R]
    (s : Finset α) (x : α → R) (n : ℕ) :
    (∑ i ∈ s, x i) ^ n =
      ∑ k ∈ Finset.piAntidiag s n,
        (Nat.multinomial s k : R) * ∏ i ∈ s, x i ^ k i := by
  have hc : (s : Set α).Pairwise (fun i j => Commute (x i) (x j)) := by
    intro i hi j hj hij
    exact Commute.all _ _
  rw [Finset.sum_pow_eq_sum_piAntidiag_of_commute s x hc n]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.noncommProd_eq_prod]

/-- Vandermonde's identity in the textbook's range-sum form. -/
@[book_ref "dm-c-thm-vandermonde"]
theorem vandermonde_range (m n k : ℕ) :
    (m + n).choose k =
      ∑ i ∈ Finset.range (k + 1), m.choose i * n.choose (k - i) := by
  rw [Nat.add_choose_eq]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => m.choose i * n.choose j) k

/-- The hockey-stick identity for binomial coefficients. -/
@[book_ref "dm-c-thm-hockey-stick"]
theorem hockey_stick (n k : ℕ) :
    ∑ i ∈ Finset.Icc k n, Nat.choose i k = Nat.choose (n + 1) (k + 1) :=
  Nat.sum_Icc_choose n k

/-- The finite pigeonhole principle, including the average fiber-size bound. -/
@[book_ref "dm-c-thm-pigeonhole"]
theorem pigeonhole_bound {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty β] (f : α → β) :
    (Fintype.card α > Fintype.card β → ∃ y : β, 2 ≤ #{x | f x = y}) ∧
      ∃ y : β, Fintype.card α ⌈/⌉ Fintype.card β ≤ #{x | f x = y} := by
  constructor
  · intro hcard
    have hmul : Fintype.card β * 1 < Fintype.card α := by omega
    obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := f) (n := 1) hmul
    exact ⟨y, by omega⟩
  · by_cases hzero : Fintype.card α = 0
    · obtain ⟨y⟩ := ‹Nonempty β›
      exact ⟨y, by simp [hzero]⟩
    · let q := Fintype.card α ⌈/⌉ Fintype.card β
      have hβ : 0 < Fintype.card β := Fintype.card_pos_iff.mpr ‹Nonempty β›
      have hq : 0 < q := by
        have hle : Fintype.card α ≤ Fintype.card β * q := by
          simpa [q, nsmul_eq_mul] using
            (le_smul_ceilDiv (a := Fintype.card β) hβ (b := Fintype.card α))
        by_contra hq0
        have hqeq : q = 0 := Nat.eq_zero_of_not_pos hq0
        rw [hqeq, mul_zero] at hle
        omega
      have hmul : Fintype.card β * (q - 1) < Fintype.card α := by
        by_contra hnot
        have hle : q ≤ q - 1 := by
          change Fintype.card α ⌈/⌉ Fintype.card β ≤ q - 1
          exact (ceilDiv_le_iff_le_mul (a := Fintype.card β) hβ).2 (by omega)
        omega
      obtain ⟨y, hy⟩ :=
        Fintype.exists_lt_card_fiber_of_mul_lt_card (f := f) (n := q - 1) hmul
      exact ⟨y, by omega⟩

/-- Binary strings of length eight with no adjacent ones have cardinality 55. -/
def noAdjacentOnes {n : ℕ} (s : Fin n → Bool) : Prop :=
  ∀ i : Fin n, ∀ h : (i : ℕ) + 1 < n,
    ¬ (s i = true ∧ s ⟨(i : ℕ) + 1, h⟩ = true)

instance {n : ℕ} : DecidablePred (@noAdjacentOnes n) := fun s => by
  unfold noAdjacentOnes
  infer_instance

@[book_ref "dm-c-ex-strings"]
theorem binary_strings_length_eight_count :
    Fintype.card {s : Fin 8 → Bool // noAdjacentOnes s} = 55 := by
  decide

/-- Explicit distributions attaining the pigeonhole bounds for seven and six objects. -/
def sevenObjectsThreeBoxes (i : Fin 7) : Fin 3 :=
  if i.val < 3 then 0 else if i.val < 5 then 1 else 2

def sixObjectsThreeBoxes (i : Fin 6) : Fin 3 :=
  if i.val < 2 then 0 else if i.val < 4 then 1 else 2

@[book_ref "dm-c-ex-pigeonhole"]
theorem pigeonhole_bound_is_sharp :
    Fintype.card {i : Fin 7 // sevenObjectsThreeBoxes i = 0} = 3 ∧
      Fintype.card {i : Fin 7 // sevenObjectsThreeBoxes i = 1} = 2 ∧
      Fintype.card {i : Fin 7 // sevenObjectsThreeBoxes i = 2} = 2 ∧
      Fintype.card {i : Fin 6 // sixObjectsThreeBoxes i = 0} = 2 ∧
      Fintype.card {i : Fin 6 // sixObjectsThreeBoxes i = 1} = 2 ∧
      Fintype.card {i : Fin 6 // sixObjectsThreeBoxes i = 2} = 2 := by
  decide

/-- The binomial row, alternating row sum, and sample multinomial coefficient. -/
@[book_ref "dm-c-ex-rows"]
theorem row_sums_and_multinomial_example :
    (∑ k ∈ Finset.range 6, Nat.choose 5 k) = 32 ∧
      (∑ k ∈ Finset.range 6, (-1 : ℤ) ^ k * (Nat.choose 5 k : ℤ)) = 0 ∧
      Nat.multinomial Finset.univ ![2, 2, 1] = 30 ∧ Nat.choose 8 3 = 56 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using Nat.sum_range_choose 5
  · exact Int.alternating_sum_range_choose_of_ne (n := 5) (by decide)
  · rw [Nat.multinomial_univ_three]
    norm_num
  · decide

/-- Euler's totient product formula and its value at 360. -/
@[book_ref "dm-c-ex-euler-phi"]
theorem euler_totient_example :
    (Nat.totient 360 : ℚ) =
        360 * ∏ p ∈ Nat.primeFactors 360, (1 - (p : ℚ)⁻¹) ∧
      Nat.totient 360 = 96 := by
  constructor
  · exact Nat.totient_eq_mul_prod_factors 360
  · norm_num [Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors]

/-- An ordinary generating function as a formal power series over the rationals. -/
@[book_ref "dm-c-def-ogf"]
def ordinaryGeneratingFunction (a : ℕ → ℚ) : PowerSeries ℚ := PowerSeries.mk a

/-- The coefficient of degree n in a formal power series. -/
@[book_ref "dm-c-def-ogf"]
noncomputable def ordinaryCoefficient (A : PowerSeries ℚ) (n : ℕ) : ℚ := PowerSeries.coeff n A

/-- The coefficients of the ordinary generating function recover the sequence. -/
@[book_ref "dm-c-def-ogf"]
theorem ordinary_coefficient_mk (a : ℕ → ℚ) (n : ℕ) :
    ordinaryCoefficient (ordinaryGeneratingFunction a) n = a n := by
  simp [ordinaryCoefficient, ordinaryGeneratingFunction]

theorem fibonacci_series_product_identity :
    (1 - PowerSeries.X - PowerSeries.X ^ 2) *
        ordinaryGeneratingFunction (fun n => (Nat.fib n : ℚ)) = PowerSeries.X := by
  let A := ordinaryGeneratingFunction (fun n => (Nat.fib n : ℚ))
  have h : (1 - PowerSeries.X - PowerSeries.X ^ 2) * A =
      A - PowerSeries.X * A - PowerSeries.X ^ 2 * A := by ring
  rw [h]
  ext n
  cases n with
  | zero => simp [A, ordinaryGeneratingFunction]
  | succ n =>
    cases n with
    | zero => simp [A, ordinaryGeneratingFunction, PowerSeries.coeff_X_pow_mul']
    | succ n =>
      simp [A, ordinaryGeneratingFunction, PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_X, Nat.fib_add_two]

/-- The Fibonacci ordinary generating function is X divided by 1 - X - X squared. -/
@[book_ref "dm-c-thm-fib-gf"]
theorem fibonacci_generating_function :
    ordinaryGeneratingFunction (fun n => (Nat.fib n : ℚ)) =
      PowerSeries.X * (1 - PowerSeries.X - PowerSeries.X ^ 2)⁻¹ := by
  have hden : PowerSeries.constantCoeff ((1 : PowerSeries ℚ) - PowerSeries.X - PowerSeries.X ^ 2) ≠ 0 := by simp
  apply (PowerSeries.eq_mul_inv_iff_mul_eq hden).2
  calc
    ordinaryGeneratingFunction (fun n => (Nat.fib n : ℚ)) *
        (1 - PowerSeries.X - PowerSeries.X ^ 2) =
          (1 - PowerSeries.X - PowerSeries.X ^ 2) *
            ordinaryGeneratingFunction (fun n => (Nat.fib n : ℚ)) := by ring
    _ = PowerSeries.X := fibonacci_series_product_identity

/-- An exponential generating function as a formal power series over the rationals. -/
@[book_ref "dm-c-def-egf"]
def exponentialGeneratingFunction (a : ℕ → ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => a n / (Nat.factorial n : ℚ))

/-- The incidence-algebra Möbius function of a finite poset, with integer values. -/
@[book_ref "dm-c-def-mobius"]
noncomputable def posetMobius (P : Type*) [PartialOrder P] [Fintype P]
    [LocallyFiniteOrder P] [DecidableEq P]
    (x y : P) : ℤ := IncidenceAlgebra.mu ℤ x y

/-- The recursive interval formula defining the poset Möbius function. -/
@[book_ref "dm-c-def-mobius"]
theorem posetMobius_recursion {P : Type*} [PartialOrder P] [Fintype P]
    [LocallyFiniteOrder P] [DecidableEq P]
    (x y : P) :
    posetMobius P x y =
      if x = y then 1 else -∑ z ∈ Finset.Ico x y, posetMobius P x z := by
  simpa [posetMobius] using (IncidenceAlgebra.mu_apply (𝕜 := ℤ) x y)

/-- Inclusion-exclusion for the cardinality of a finite union. -/
@[book_ref "dm-c-thm-ie"]
theorem inclusion_exclusion_union {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (S : Finset ι) (A : ι → Finset α) :
    (S.biUnion A).card =
      ∑ t : S.powerset.filter (·.Nonempty),
        (-1 : ℤ) ^ (t.1.card + 1) * (t.1.inf' (Finset.mem_filter.1 t.2).2 A).card :=
  Finset.inclusion_exclusion_card_biUnion S A

/-- Inclusion-exclusion for the complement of a finite union. -/
@[book_ref "dm-c-thm-ie"]
theorem inclusion_exclusion_complement {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (A : Fin n → Finset α) :
    (Finset.univ.inf fun i => (A i)ᶜ).card =
      ∑ t ∈ Finset.univ.powerset, (-1 : ℤ) ^ t.card * (t.inf A).card :=
  Finset.inclusion_exclusion_card_inf_compl Finset.univ A

/-- A chapter-style linear recurrence with the final coefficient nonzero. -/
@[book_ref "dm-c-def-recurrence"]
structure BookLinearRecurrence where
  order : ℕ
  order_pos : 0 < order
  coefficients : Fin order → ℚ
  last_coefficient_ne_zero : coefficients ⟨order - 1, by omega⟩ ≠ 0

/-- The homogeneous recurrence equation attached to a linear recurrence. -/
@[book_ref "dm-c-def-recurrence"]
def BookLinearRecurrence.IsSolution (r : BookLinearRecurrence) (a : ℕ → ℚ) : Prop :=
  ∀ n, r.order ≤ n →
    a n = ∑ i : Fin r.order, r.coefficients i * a (n - ((i : ℕ) + 1))

/-- The nonhomogeneous recurrence equation with prescribed forcing sequence b. -/
@[book_ref "dm-c-def-recurrence"]
def BookLinearRecurrence.IsNonhomogeneousSolution
    (r : BookLinearRecurrence) (a b : ℕ → ℚ) : Prop :=
  ∀ n, r.order ≤ n →
    a n = b n + ∑ i : Fin r.order, r.coefficients i * a (n - ((i : ℕ) + 1))

/-- The characteristic polynomial for the lag-indexed recurrence coefficients. -/
@[book_ref "dm-c-def-recurrence"]
noncomputable def BookLinearRecurrence.characteristicPolynomial
    (r : BookLinearRecurrence) : Polynomial ℚ :=
  Polynomial.X ^ r.order -
    ∑ i : Fin r.order, Polynomial.C (r.coefficients i) * Polynomial.X ^ (r.order - (i : ℕ) - 1)

/-- Binet's formula for the Fibonacci sequence. -/
@[book_ref "dm-c-thm-binet"]
theorem binet_formula (n : ℕ) :
    (Nat.fib n : ℝ) =
      (Real.goldenRatio ^ n - Real.goldenConj ^ n) / Real.sqrt 5 := by
  simpa [Real.goldenRatio, Real.goldenConj] using Real.coe_fib_eq n

/-- Derangement counts, their alternating factorial formula, and their first-order recurrence. -/
@[book_ref "dm-c-thm-derangements"]
theorem derangement_formula (n : ℕ) :
    Fintype.card (derangements (Fin n)) = numDerangements n ∧
      (numDerangements n : ℚ) =
        (Nat.factorial n : ℚ) *
          ∑ k ∈ Finset.range (n + 1), (-1 : ℚ) ^ k / (Nat.factorial k : ℚ) ∧
      ∀ m : ℕ, 1 ≤ m →
        (numDerangements m : ℤ) =
          (m : ℤ) * (numDerangements (m - 1) : ℤ) + (-1 : ℤ) ^ m := by
  refine ⟨card_derangements_fin_eq_numDerangements, ?_, ?_⟩
  · have hsum : (numDerangements n : ℚ) =
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ k * (Nat.ascFactorial (k + 1) (n - k) : ℚ) := by
      exact_mod_cast DiscreteMathematics.Combinatorics.derangements_sum n
    rw [hsum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk_le : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hfacNat : Nat.factorial k * Nat.ascFactorial (k + 1) (n - k) =
        Nat.factorial n := by
      simpa [Nat.add_sub_of_le hk_le] using Nat.factorial_mul_ascFactorial k (n - k)
    have hfacQ : (Nat.factorial k : ℚ) *
        (Nat.ascFactorial (k + 1) (n - k) : ℚ) = Nat.factorial n := by
      exact_mod_cast hfacNat
    have hfact_ne : (Nat.factorial k : ℚ) ≠ 0 := by positivity
    have hterm : (Nat.ascFactorial (k + 1) (n - k) : ℚ) =
        (Nat.factorial n : ℚ) / Nat.factorial k := by
      field_simp [hfact_ne]
      simpa [mul_comm] using hfacQ
    rw [hterm]
    ring
  · intro m hm
    have hrec := numDerangements_succ (m - 1)
    have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have hsubInt : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by exact_mod_cast hsub
    rw [hsubInt] at hrec
    calc
      (numDerangements m : ℤ) =
          (m : ℤ) * (numDerangements (m - 1) : ℤ) - (-1 : ℤ) ^ (m - 1) := by
        simpa [hsub] using hrec
      _ = (m : ℤ) * (numDerangements (m - 1) : ℤ) + (-1 : ℤ) ^ m := by
        have hpow : (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m - 1 + 1) :=
          congrArg (fun t : ℕ => (-1 : ℤ) ^ t) hsub.symm
        rw [hpow, pow_succ]
        ring

/-- The derangement recurrence in the chapter's indexing. -/
@[book_ref "dm-c-thm-derangement-rec"]
theorem derangement_recurrence {n : ℕ} (hn : 2 ≤ n) :
    numDerangements n =
      (n - 1) * (numDerangements (n - 1) + numDerangements (n - 2)) := by
  have h := numDerangements_add_two (n - 2)
  have h₁ : n - 2 + 2 = n := by omega
  have h₂ : n - 2 + 1 = n - 1 := by omega
  simpa [h₁, h₂, Nat.add_comm] using h

/-- Frobenius for a commutative ring of prime characteristic. -/
@[book_ref "dm-c-prop-frobenius"]
theorem frobenius {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (a b : R) : (a + b) ^ p = a ^ p + b ^ p :=
  add_pow_char a b p

/-- The characteristic-six counterexample to the prime-characteristic identity. -/
@[book_ref "dm-c-ex-bad-char"]
theorem frobenius_fails_in_characteristic_six :
    ((1 + 1 : ZMod 6) ^ 6) = 4 ∧
      ((1 : ZMod 6) ^ 6 + 1 ^ 6) = 2 ∧ (4 : ZMod 6) ≠ 2 := by
  decide

/-- The coloring type on a finite position set with a finite set of colors. -/
@[book_ref "dm-c-def-action"]
def Colorings (Ω Q : Type*) [Fintype Ω] [Fintype Q] := Ω → Q

/-- The left action on colorings induced by an action on positions. -/
@[book_ref "dm-c-def-action"]
def coloringAction {G Ω Q : Type*} [Group G] [MulAction G Ω]
    (g : G) (c : Ω → Q) : Ω → Q := fun ω => c (g⁻¹ • ω)

theorem coloringAction_one {G Ω Q : Type*} [Group G] [MulAction G Ω] (c : Ω → Q) :
    coloringAction (1 : G) c = c := by
  funext ω
  simp [coloringAction]

theorem coloringAction_mul {G Ω Q : Type*} [Group G] [MulAction G Ω]
    (g h : G) (c : Ω → Q) : coloringAction (g * h) c = coloringAction g (coloringAction h c) := by
  funext ω
  simp [coloringAction, mul_smul]

/-- A fiber over a point in an orbit is in bijection with the stabilizer coset. -/
@[book_ref "dm-c-lem-orbit-stab"]
def orbitFiberEquivStabilizer {G X : Type*} [Group G] [MulAction G X]
    (x : X) (h : G) : {g : G // g • x = h • x} ≃ {g : G // g • x = x} where
  toFun g := ⟨h⁻¹ * g.1, by
    have hg := congrArg (fun y => h⁻¹ • y) g.2
    simpa [mul_smul] using hg⟩
  invFun s := ⟨h * s.1, by simp [mul_smul, s.2]⟩
  left_inv g := by
    apply Subtype.ext
    simp
  right_inv s := by
    apply Subtype.ext
    simp

/-- Burnside's lemma for the number of orbits of a finite group action. -/
@[book_ref "dm-c-thm-burnside"]
theorem burnside_lemma (G X : Type*) [Group G] [MulAction G X] [Fintype G] [Fintype X]
    [∀ g : G, Fintype (MulAction.fixedBy X g)]
    [Fintype (Quotient (MulAction.orbitRel G X))] :
    (Fintype.card (Quotient (MulAction.orbitRel G X)) : ℚ) =
      (∑ g : G, (Fintype.card (MulAction.fixedBy X g) : ℚ)) / Fintype.card G := by
  have hgroup : (Fintype.card G : ℚ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨1⟩))
  have hsum : (∑ g : G, (Fintype.card (MulAction.fixedBy X g) : ℚ)) =
      (Fintype.card (Quotient (MulAction.orbitRel G X)) : ℚ) * Fintype.card G := by
    exact_mod_cast DiscreteMathematics.Combinatorics.burnside G X
  calc
    (Fintype.card (Quotient (MulAction.orbitRel G X)) : ℚ) =
        (Fintype.card (Quotient (MulAction.orbitRel G X)) : ℚ) * Fintype.card G /
          Fintype.card G := by field_simp [hgroup]
    _ = (∑ g : G, (Fintype.card (MulAction.fixedBy X g) : ℚ)) / Fintype.card G := by
      rw [← hsum]

end DiscreteMathematics.Combinatorics

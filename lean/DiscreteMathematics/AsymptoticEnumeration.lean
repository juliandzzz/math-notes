module

public import Mathlib
public import DiscreteMathematics.Combinatorics
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public meta import WebMeta



@[expose] public section

namespace DiscreteMathematics.AsymptoticEnumeration

open Filter
open scoped Topology Asymptotics

/-- Positive integer indices, so every term satisfies the chapter's positivity
hypothesis without an exception at zero. -/
abbrev PositiveIndex := {n : ℕ // 0 < n}

/-- A sequence of positive real numbers indexed by the positive integers. -/
def IsPositiveSequence (a : PositiveIndex → ℝ) : Prop := ∀ n, 0 < a n

/-- Eventual constant-factor upper bound on positive real sequences. -/
@[book_ref "dm-a-def-asymptotics"]
def BigO (a b : PositiveIndex → ℝ) : Prop := IsPositiveSequence a ∧ IsPositiveSequence b ∧ ∃ C > 0, ∃ n₀ : PositiveIndex, ∀ n ≥ n₀, a n ≤ C * b n

/-- `a = Ω(b)` means `b = O(a)`. -/
@[book_ref "dm-a-def-asymptotics"]
def Omega (a b : PositiveIndex → ℝ) : Prop := BigO b a

/-- Two positive sequences have the same order of growth. -/
@[book_ref "dm-a-def-asymptotics"]
def Theta (a b : PositiveIndex → ℝ) : Prop := BigO a b ∧ BigO b a

/-- The quotient of two positive sequences tends to zero. -/
@[book_ref "dm-a-def-asymptotics"]
def LittleO (a b : PositiveIndex → ℝ) : Prop := IsPositiveSequence a ∧ IsPositiveSequence b ∧ Tendsto (fun n => a n / b n) atTop (𝓝 0)

/-- The quotient of two positive sequences tends to one. -/
@[book_ref "dm-a-def-asymptotics"]
def AsymptoticEquivalent (a b : PositiveIndex → ℝ) : Prop := IsPositiveSequence a ∧ IsPositiveSequence b ∧ Tendsto (fun n => a n / b n) atTop (𝓝 1)

def polynomialSequence (n : PositiveIndex) : ℝ := 2 * (n.1 : ℝ)^2 + 5 * n.1 + 1
def squareSequence (n : PositiveIndex) : ℝ := (n.1 : ℝ)^2

private theorem polynomialSequence_positive : IsPositiveSequence polynomialSequence := by
  intro n
  dsimp [polynomialSequence]
  positivity

private theorem squareSequence_positive : IsPositiveSequence squareSequence := by
  intro n
  change 0 < (n.1 : ℝ) ^ 2
  exact pow_pos (by exact_mod_cast n.2) _

/-- The displayed polynomial has quadratic growth. -/
@[book_ref "dm-a-ex-growth-scales"]
theorem polynomial_has_quadratic_growth : BigO polynomialSequence squareSequence ∧ BigO squareSequence polynomialSequence ∧ Theta polynomialSequence squareSequence := by
  have hpos := polynomialSequence_positive
  have hsqpos := squareSequence_positive
  have hupper : ∃ C > 0, ∃ n₀ : PositiveIndex, ∀ n ≥ n₀, polynomialSequence n ≤ C * squareSequence n := by
    refine ⟨8, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro n _
    have hnR : (1 : ℝ) ≤ n.1 := by exact_mod_cast n.2
    have hnSq : (n.1 : ℝ) ≤ (n.1 : ℝ)^2 := by nlinarith [sq_nonneg ((n.1 : ℝ) - 1)]
    have hone : (1 : ℝ) ≤ (n.1 : ℝ)^2 := by nlinarith [sq_nonneg ((n.1 : ℝ) - 1)]
    dsimp [polynomialSequence, squareSequence]
    nlinarith
  have hlower : ∃ C > 0, ∃ n₀ : PositiveIndex, ∀ n ≥ n₀, squareSequence n ≤ C * polynomialSequence n := by
    refine ⟨1, by norm_num, ⟨1, by norm_num⟩, ?_⟩
    intro n _
    dsimp [polynomialSequence, squareSequence]
    nlinarith [sq_nonneg (n.1 : ℝ)]
  refine ⟨⟨hpos, hsqpos, hupper⟩, ⟨hsqpos, hpos, hlower⟩, ?_⟩
  exact ⟨⟨hpos, hsqpos, hupper⟩, ⟨hsqpos, hpos, hlower⟩⟩

/-- Stirling's formula in Mathlib's asymptotic-equivalence notation. -/
@[book_ref "dm-a-thm-stirling"]
theorem factorial_isEquivalent_stirling : (fun n : ℕ => (Nat.factorial n : ℝ)) ~[atTop] (fun n => Real.sqrt (2 * Real.pi * n) * (n / Real.exp 1)^n) := by
  convert Stirling.factorial_isEquivalent_stirling using 1
  ext n
  congr 2
  ring

/-- Uniform upper bound on binomial coefficients for `1 ≤ k ≤ n`. -/
@[book_ref "dm-a-lem-binomial-bound"]
theorem binomial_uniform_upper_bound {n k : ℕ} (hk : 1 ≤ k) (_hkn : k ≤ n) : (n.choose k : ℝ) ≤ (Real.exp 1 * n / k)^k := by
  have hk0 : k ≠ 0 := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
  have hkRone : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hrad : (1 : ℝ) ≤ 2 * Real.pi * k := by
    calc
      1 ≤ 2 * 3 * 1 := by norm_num
      _ ≤ 2 * Real.pi * k := by gcongr
  have hroot : 1 ≤ Real.sqrt (2 * Real.pi * k) := Real.one_le_sqrt.mpr hrad
  have hstirling := Stirling.le_factorial_stirling k
  have hpow_nonneg : 0 ≤ ((k : ℝ) / Real.exp 1)^k := by positivity
  have hfactorial : ((k : ℝ) / Real.exp 1)^k ≤ (Nat.factorial k : ℝ) := by
    calc
      ((k : ℝ) / Real.exp 1)^k ≤ Real.sqrt (2 * Real.pi * k) * ((k : ℝ) / Real.exp 1)^k := by nlinarith [mul_nonneg (sub_nonneg.mpr hroot) hpow_nonneg]
      _ ≤ (Nat.factorial k : ℝ) := hstirling
  have hchoose := Nat.choose_le_pow_div (α := ℝ) k n
  have hfactor : (n : ℝ)^k = (Real.exp 1 * n / k)^k * ((k : ℝ) / Real.exp 1)^k := by
    rw [div_pow, div_pow]
    field_simp
    ring
  have hpower : (n : ℝ)^k ≤ (Real.exp 1 * n / k)^k * (Nat.factorial k : ℝ) := by
    rw [hfactor]
    exact mul_le_mul_of_nonneg_left hfactorial (by positivity)
  calc
    (n.choose k : ℝ) ≤ (n : ℝ)^k / (Nat.factorial k : ℝ) := hchoose
    _ ≤ (Real.exp 1 * n / k)^k := (div_le_iff₀ (by positivity)).2 hpower

/-- Rooted ordered full binary trees. -/
@[book_ref "dm-a-def-catalan"]
abbrev RootedOrderedFullBinaryTree := BinaryTree Unit
/-- The trees with exactly `n` internal vertices. -/
@[book_ref "dm-a-def-catalan"]
def rootedOrderedFullBinaryTrees (n : ℕ) : Finset RootedOrderedFullBinaryTree := BinaryTree.treesOfNumNodesEq n
/-- The number of rooted ordered full binary trees with `n` internal vertices. -/
@[book_ref "dm-a-def-catalan"]
def catalanNumber (n : ℕ) : ℕ := (rootedOrderedFullBinaryTrees n).card

theorem catalanNumber_eq_mathlib (n : ℕ) : catalanNumber n = catalan n := by
  simp [catalanNumber, rootedOrderedFullBinaryTrees, BinaryTree.treesOfNumNodesEq_card_eq_catalan]
theorem catalanNumber_eq_centralBinom (n : ℕ) : catalanNumber n = Nat.centralBinom n / (n + 1) := by
  rw [catalanNumber_eq_mathlib, catalan_eq_centralBinom_div]

private theorem catalan_four : catalan 4 = 14 := by
  rw [show 4 = 3 + 1 by rfl, catalan_succ]
  norm_num [Fin.sum_univ_succ, catalan_zero, catalan_one, catalan_two, catalan_three]

private theorem catalan_five : catalan 5 = 42 := by
  rw [show 5 = 4 + 1 by rfl, catalan_succ]
  norm_num [Fin.sum_univ_succ, catalan_zero, catalan_one, catalan_two,
    catalan_three, catalan_four]

/-- The first Catalan numbers, obtained by counting the corresponding trees. -/
@[book_ref "dm-a-ex-catalan-small"]
theorem catalan_small_values : catalanNumber 0 = 1 ∧ catalanNumber 1 = 1 ∧ catalanNumber 2 = 2 ∧ catalanNumber 3 = 5 ∧ catalanNumber 4 = 14 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [catalanNumber_eq_mathlib]
  · simp [catalanNumber_eq_mathlib]
  · simpa [catalanNumber_eq_mathlib] using catalan_two
  · simpa [catalanNumber_eq_mathlib] using catalan_three
  · simpa [catalanNumber_eq_mathlib] using catalan_four

@[book_ref "dm-a-exer-catalan"]
theorem catalan_recurrence (n : ℕ) : catalan (n + 1) = ∑ i : Fin (n + 1), catalan i * catalan (n - i) := catalan_succ n
/-- Catalan values through `C₅`, as requested in the structure exercise. -/
@[book_ref "dm-a-exer-catalan"]
theorem catalan_values_through_five : catalan 0 = 1 ∧ catalan 1 = 1 ∧ catalan 2 = 2 ∧ catalan 3 = 5 ∧ catalan 4 = 14 ∧ catalan 5 = 42 := by
  exact ⟨catalan_zero, catalan_one, catalan_two, catalan_three, catalan_four, catalan_five⟩

def catalanOrdinaryGeneratingFunction : PowerSeries ℚ := DiscreteMathematics.Combinatorics.ordinaryGeneratingFunction (fun n => (catalan n : ℚ))
theorem catalan_ogf_coeff (n : ℕ) : DiscreteMathematics.Combinatorics.ordinaryCoefficient catalanOrdinaryGeneratingFunction n = (catalan n : ℚ) := by
  exact DiscreteMathematics.Combinatorics.ordinary_coefficient_mk _ n

/-! ## A rational generating function -/

private def geometricSeries : PowerSeries ℚ := PowerSeries.mk 1
private noncomputable def doubledGeometricSeries : PowerSeries ℚ := PowerSeries.rescale 2 geometricSeries

/-- The rational generating function from the pole exercise, as a formal power series. -/
noncomputable def poleGeneratingFunction : PowerSeries ℚ :=
  ((1 - PowerSeries.X) * (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X))⁻¹

private theorem geometricSeries_mul_one_sub_X :
    geometricSeries * (1 - PowerSeries.X) = 1 := by
  simpa [geometricSeries] using PowerSeries.mk_one_mul_one_sub_eq_one ℚ

private theorem doubledGeometricSeries_mul_one_sub_two_X :
    doubledGeometricSeries * (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X) = 1 := by
  have h := congrArg (PowerSeries.rescale (2 : ℚ))
    (PowerSeries.mk_one_mul_one_sub_eq_one ℚ)
  simpa [doubledGeometricSeries, geometricSeries, PowerSeries.rescale_mk,
    PowerSeries.rescale_X] using h

private theorem poleGeneratingFunction_eq_geometric_product :
    poleGeneratingFunction = doubledGeometricSeries * geometricSeries := by
  have hden : PowerSeries.constantCoeff
      ((1 - PowerSeries.X) * (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X)) ≠ 0 := by
    simp
  apply (PowerSeries.inv_eq_iff_mul_eq_one hden).2
  calc
    (doubledGeometricSeries * geometricSeries) *
        ((1 - PowerSeries.X) * (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X)) =
        (doubledGeometricSeries * (1 - PowerSeries.C (2 : ℚ) * PowerSeries.X)) *
          (geometricSeries * (1 - PowerSeries.X)) := by ring
    _ = 1 := by rw [doubledGeometricSeries_mul_one_sub_two_X,
      geometricSeries_mul_one_sub_X]; ring

private theorem geometric_sum_two (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (2 : ℚ) ^ i) = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- The coefficient of the rational pole series is the exact geometric sum. -/
@[book_ref "dm-a-exer-pole"]
theorem pole_coefficient (n : ℕ) :
    PowerSeries.coeff n poleGeneratingFunction = (2 : ℚ) ^ (n + 1) - 1 := by
  rw [poleGeneratingFunction_eq_geometric_product, PowerSeries.coeff_mul]
  simp [doubledGeometricSeries, geometricSeries, PowerSeries.rescale_mk, PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j : ℕ => (2 : ℚ) ^ i) n]
  exact geometric_sum_two n

/-- The exact coefficients are asymptotic to the dominant exponential term. -/
@[book_ref "dm-a-exer-pole"]
theorem pole_coefficient_asymptotic :
    (fun n : ℕ => PowerSeries.coeff n poleGeneratingFunction) ~[atTop]
      (fun n => (2 : ℚ) ^ (n + 1)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℚ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hdecay : Tendsto (fun n : ℕ => (1 / 2 : ℚ) ^ (n + 1)) atTop (𝓝 0) :=
    hpow.comp (tendsto_add_atTop_nat 1)
  have hratio : (fun n : ℕ => PowerSeries.coeff n poleGeneratingFunction /
      (2 : ℚ) ^ (n + 1)) = (fun n => 1 - (1 / 2 : ℚ) ^ (n + 1)) := by
    funext n
    rw [pole_coefficient]
    have hpow : (1 / 2 : ℚ) ^ (n + 1) = ((2 : ℚ) ^ (n + 1))⁻¹ := by
      rw [div_pow, one_pow]
      simp [div_eq_mul_inv]
    rw [hpow]
    have hne : (2 : ℚ) ^ (n + 1) ≠ 0 := by positivity
    field_simp
  change Tendsto (fun n : ℕ => PowerSeries.coeff n poleGeneratingFunction /
    (2 : ℚ) ^ (n + 1)) atTop (𝓝 1)
  rw [hratio]
  simpa using tendsto_const_nhds.sub hdecay

/-! The second rational example in the chapter has two simple poles; its exact
coefficient sequence is the difference of the two geometric contributions. -/
private noncomputable def tripleGeometricSeries : PowerSeries ℚ :=
  PowerSeries.rescale 3 geometricSeries

noncomputable def rationalExampleGeneratingFunction : PowerSeries ℚ :=
  ((1 - PowerSeries.X) * (1 - PowerSeries.C (3 : ℚ) * PowerSeries.X))⁻¹

private theorem tripleGeometricSeries_mul_one_sub_three_X :
    tripleGeometricSeries * (1 - PowerSeries.C (3 : ℚ) * PowerSeries.X) = 1 := by
  have h := congrArg (PowerSeries.rescale (3 : ℚ))
    (PowerSeries.mk_one_mul_one_sub_eq_one ℚ)
  simpa [tripleGeometricSeries, geometricSeries, PowerSeries.rescale_mk,
    PowerSeries.rescale_X] using h

private theorem rationalExample_eq_geometricProduct :
    rationalExampleGeneratingFunction = tripleGeometricSeries * geometricSeries := by
  have hden : PowerSeries.constantCoeff
      ((1 - PowerSeries.X) * (1 - PowerSeries.C (3 : ℚ) * PowerSeries.X)) ≠ 0 := by simp
  apply (PowerSeries.inv_eq_iff_mul_eq_one hden).2
  calc
    (tripleGeometricSeries * geometricSeries) *
        ((1 - PowerSeries.X) * (1 - PowerSeries.C (3 : ℚ) * PowerSeries.X)) =
        (tripleGeometricSeries * (1 - PowerSeries.C (3 : ℚ) * PowerSeries.X)) *
          (geometricSeries * (1 - PowerSeries.X)) := by ring
    _ = 1 := by rw [tripleGeometricSeries_mul_one_sub_three_X,
      geometricSeries_mul_one_sub_X]; ring

private theorem geometric_sum_three (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (3 : ℚ) ^ i) = (3 ^ (n + 1) - 1) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- The nearest-pole rational example has exact coefficient `(3^(n+1)-1)/2`. -/
@[book_ref "dm-a-ex-rational"]
theorem rational_example_coefficient (n : ℕ) :
    PowerSeries.coeff n rationalExampleGeneratingFunction = (3 : ℚ) ^ (n + 1) / 2 - 1 / 2 := by
  rw [rationalExample_eq_geometricProduct, PowerSeries.coeff_mul]
  simp [tripleGeometricSeries, geometricSeries, PowerSeries.rescale_mk, PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j : ℕ => (3 : ℚ) ^ i) n]
  rw [geometric_sum_three]
  ring

/-- Integer partitions of `n` as multisets of positive parts with sum `n`. -/
@[book_ref "dm-a-def-partition"]
abbrev IntegerPartition := Nat.Partition
/-- The partition function, including `p(0) = 1`. -/
@[book_ref "dm-a-def-partition"]
noncomputable def partitionNumber (n : ℕ) : ℕ := Fintype.card (IntegerPartition n)

/-- The empty partition and the unique partition of one. -/
@[book_ref "dm-a-ex-partitions-small"]
theorem partition_numbers_zero_and_one : partitionNumber 0 = 1 ∧ partitionNumber 1 = 1 := by
  constructor <;> simp [partitionNumber, IntegerPartition]

def bellNumber (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k
/-- The initial Bell numbers, checking the first coefficients of the set-partition EGF. -/
@[book_ref "dm-a-exer-bell"]
theorem bell_numbers_zero_through_four : bellNumber 0 = 1 ∧ bellNumber 1 = 1 ∧ bellNumber 2 = 2 ∧ bellNumber 3 = 5 ∧ bellNumber 4 = 15 := by
  decide

/-! Honest remaining gaps: `dm-a-def-dominant-singularity` needs a formal analytic-continuation and Delta-domain API. `dm-a-thm-transfer` and `dm-a-thm-delta-transfer` require complex contour estimates. `dm-a-thm-catalan` still needs the central-binomial Stirling ratio calculation, and `dm-a-thm-partition-asymptotic` requires saddle-point or modular-form analysis. The exact entropy estimate in `dm-a-ex-binomial-scales` and the labeled-tree-versus-graph comparison in `dm-a-ex-growth-scales` are not derived here. For `dm-a-ex-rational`, the nearest-pole coefficient is proved, but the double-pole asymptotic and periodic cancellation from competing singularities remain. For `dm-a-ex-partitions-small`, only `p(0)` and `p(1)` are proved; computing the remaining listed values requires an explicit finite enumeration of Mathlib's noncomputable partition type. The `C₂₀` numerical estimate in `dm-a-exer-catalan`, the EGF identity in `dm-a-exer-bell`, and the remaining growth, pole-location, and Hardy--Ramanujan comparison conclusions of exercises 384, 385, and 388 are not claimed. -/

end DiscreteMathematics.AsymptoticEnumeration

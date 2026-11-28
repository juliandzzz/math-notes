module

public import Mathlib
public meta import WebMeta



@[expose]
public section

/-!
# Discrete mathematics: finite probabilistic combinatorics

This module represents finite probability spaces by normalized point masses and
formalizes finite-sum expectation, union-bound, moment, and concentration results,
as well as the finite-graph independent-set degree bound and the finite Local Lemma
with its hypergraph two-coloring application.  It uses finite sample spaces rather than
measure-theoretic probability.
-/

namespace DiscreteMathematics.ProbabilisticCombinatorics

-- BEGIN: dm-first-moment-zero

/-- If a nonnegative integer-valued statistic has total sum strictly less than
its finite sample-set cardinality, then it vanishes at some sample point.  On a
nonempty uniform finite space this is the integer-sum form of `E[X] < 1`. -/
theorem exists_zero_of_sum_lt_card {α : Type*} [DecidableEq α]
    (Ω : Finset α) (X : α → ℕ)
    (h : Ω.sum X < Ω.card) : ∃ ω ∈ Ω, X ω = 0 := by
  by_contra hnone
  have hpositive : ∀ ω ∈ Ω, 1 ≤ X ω := by
    intro ω hω
    by_contra hnot
    have hzero : X ω = 0 := by omega
    exact hnone ⟨ω, hω, hzero⟩
  have hcard : Ω.card ≤ Ω.sum X := by
    calc
      Ω.card = Ω.sum (fun _ => 1) := by simp
      _ ≤ Ω.sum X := Finset.sum_le_sum hpositive
  omega

-- END: dm-first-moment-zero

end DiscreteMathematics.ProbabilisticCombinatorics



@[expose] public section

/-!
# Probabilistic combinatorics

A finite probability space is represented by a finite nonempty type with normalized
nonnegative point masses.  The elementary expectation and event-probability results
below use only finite sums; no independence is assumed for linearity or Boole's
inequality.
-/

namespace DiscreteMathematics.ProbabilisticCombinatorics

universe u v

/-- A finite probability space: a nonempty finite sample type with point masses
in `[0,1]` whose total mass is one. -/
@[book_ref "dm-p-def-space"]
structure FiniteProbabilitySpace (Ω : Type u) [Fintype Ω] [Nonempty Ω] where
  weight : Ω → ℝ
  weight_nonneg : ∀ ω, 0 ≤ weight ω
  weight_le_one : ∀ ω, weight ω ≤ 1
  weight_sum : ∑ ω, weight ω = 1

namespace FiniteProbabilitySpace

variable {Ω : Type u} [Fintype Ω] [Nonempty Ω]
variable (P : FiniteProbabilitySpace Ω)

/-- A real-valued random variable is a function on the finite sample space. -/
@[book_ref "dm-p-def-space"]
abbrev RandomVariable (Ω : Type u) := Ω → ℝ

/-- A finite probability space is uniform when every outcome has mass `1 / |Ω|`. -/
@[book_ref "dm-p-def-space"]
def IsUniform : Prop := ∀ ω, P.weight ω = 1 / (Fintype.card Ω : ℝ)

/-- An event on a finite probability space. -/
abbrev Event (Ω : Type u) := Ω → Prop

/-- The indicator random variable of an event. -/
noncomputable def indicator (A : Event Ω) : Ω → ℝ := by
  classical
  exact fun ω => if A ω then 1 else 0

/-- Expectation is the point-mass-weighted finite sum. -/
def expectation (X : Ω → ℝ) : ℝ := ∑ ω, P.weight ω * X ω

/-- Event probability is the sum of the masses of its outcomes. -/
noncomputable def probability (A : Event Ω) : ℝ := by
  classical
  exact ∑ ω, if A ω then P.weight ω else 0

theorem expectation_const (c : ℝ) : expectation P (fun _ : Ω => c) = c := by
  unfold expectation
  calc
    (∑ ω, P.weight ω * c) = (∑ ω, P.weight ω) * c := by rw [Finset.sum_mul]
    _ = c := by rw [P.weight_sum]; ring

theorem expectation_add (X Y : Ω → ℝ) :
    expectation P (fun ω => X ω + Y ω) = expectation P X + expectation P Y := by
  unfold expectation
  simp only [mul_add, Finset.sum_add_distrib]

theorem expectation_smul (c : ℝ) (X : Ω → ℝ) :
    expectation P (fun ω => c * X ω) = c * expectation P X := by
  unfold expectation
  calc
    (∑ ω, P.weight ω * (c * X ω)) = ∑ ω, c * (P.weight ω * X ω) := by
      apply Finset.sum_congr rfl
      intro ω hω
      ring
    _ = c * ∑ ω, P.weight ω * X ω := by rw [Finset.mul_sum]

theorem expectation_neg (X : Ω → ℝ) :
    expectation P (fun ω => -X ω) = -expectation P X := by
  calc
    expectation P (fun ω => -X ω) = expectation P (fun ω => (-1 : ℝ) * X ω) := by
      congr 1
      funext ω
      ring
    _ = (-1) * expectation P X := expectation_smul P (-1) X
    _ = -expectation P X := by ring

theorem expectation_sub (X Y : Ω → ℝ) :
    expectation P (fun ω => X ω - Y ω) = expectation P X - expectation P Y := by
  calc
    expectation P (fun ω => X ω - Y ω) = expectation P (fun ω => X ω + -Y ω) := by rfl
    _ = expectation P X + expectation P (fun ω => -Y ω) := expectation_add P X (fun ω => -Y ω)
    _ = expectation P X - expectation P Y := by rw [expectation_neg]; ring

theorem expectation_sum {ι : Type v} (s : Finset ι) (X : ι → Ω → ℝ) :
    expectation P (fun ω => ∑ i ∈ s, X i ω) = ∑ i ∈ s, expectation P (X i) := by
  unfold expectation
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

theorem expectation_linear_combination {ι : Type v} (s : Finset ι)
    (a : ι → ℝ) (X : ι → Ω → ℝ) :
    expectation P (fun ω => ∑ i ∈ s, a i * X i ω) =
      ∑ i ∈ s, a i * expectation P (X i) := by
  rw [expectation_sum P s (fun i ω => a i * X i ω)]
  apply Finset.sum_congr rfl
  intro i hi
  exact expectation_smul P (a i) (X i)

theorem probability_eq_expectation_indicator (A : Event Ω) :
    probability P A = expectation P (indicator A) := by
  classical
  unfold probability expectation indicator
  simp [mul_ite]

theorem probability_univ : probability P (fun _ => True) = 1 := by
  classical
  simp [probability, P.weight_sum]

theorem probability_compl (A : Event Ω) :
    probability P (fun ω => ¬ A ω) + probability P A = 1 := by
  classical
  rw [probability_eq_expectation_indicator, probability_eq_expectation_indicator]
  calc
    expectation P (indicator (fun ω => ¬ A ω)) + expectation P (indicator A) =
        expectation P (fun ω => indicator (fun ω => ¬ A ω) ω + indicator A ω) :=
      (expectation_add P _ _).symm
    _ = expectation P (fun _ => 1) := by
      congr 1
      funext ω
      by_cases h : A ω <;> simp [indicator, h]
    _ = 1 := expectation_const P 1

theorem probability_pos_iff_exists (A : Event Ω) (hA : 0 < probability P A) :
    ∃ ω, A ω := by
  classical
  by_contra hnone
  have hzero : probability P A = 0 := by
    have hnot : ∀ ω, ¬ A ω := by
      intro ω h
      exact hnone ⟨ω, h⟩
    rw [probability_eq_expectation_indicator]
    simp [expectation, indicator, hnot]
  linarith

end FiniteProbabilitySpace

open FiniteProbabilitySpace

/-- Indicators have expectation equal to event probability, and expectation is
linear for every finite linear combination; no independence hypothesis is needed. -/
@[book_ref "dm-p-lem-linearity"]
theorem indicator_expectation_and_linearity {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) (A : Event Ω) {ι : Type v} (s : Finset ι)
    (a : ι → ℝ) (X : ι → Ω → ℝ) :
    expectation P (indicator A) = probability P A ∧
      expectation P (fun ω => ∑ i ∈ s, a i * X i ω) =
        ∑ i ∈ s, a i * expectation P (X i) := by
  exact ⟨(probability_eq_expectation_indicator P A).symm, expectation_linear_combination P s a X⟩

private theorem indicator_union_le_sum {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    {ι : Type v} (s : Finset ι) (A : ι → Event Ω) (ω : Ω) :
    indicator (fun ω => ∃ i ∈ s, A i ω) ω ≤ ∑ i ∈ s, indicator (A i) ω := by
  classical
  by_cases hu : ∃ i ∈ s, A i ω
  · obtain ⟨i, his, hi⟩ := hu
    have hnonneg : ∀ j ∈ s, 0 ≤ indicator (A j) ω := by
      intro j hj
      by_cases h : A j ω <;> simp [indicator, h]
    have hsingle := Finset.single_le_sum (f := fun j => indicator (A j) ω) hnonneg his
    have hUnion : ∃ j ∈ s, A j ω := ⟨i, his, hi⟩
    calc
      indicator (fun ω => ∃ j ∈ s, A j ω) ω = 1 := by simp [indicator, hUnion]
      _ = indicator (A i) ω := by simp [indicator, hi]
      _ ≤ ∑ j ∈ s, indicator (A j) ω := hsingle
  · have hnot : ∀ i ∈ s, ¬ A i ω := by
      intro i his hai
      exact hu ⟨i, his, hai⟩
    have hleft : indicator (fun ω => ∃ i ∈ s, A i ω) ω = 0 := by
      simp [indicator, hu]
    have hsum : (∑ i ∈ s, indicator (A i) ω) = 0 := by
      apply Finset.sum_eq_zero
      intro i his
      simp [indicator, hnot i his]
    rw [hleft, hsum]

/-- Boole's union bound for any finite family of events. -/
@[book_ref "dm-p-thm-union-bound"]
theorem union_bound {Ω : Type u} [Fintype Ω] [Nonempty Ω] (P : FiniteProbabilitySpace Ω)
    {ι : Type v} (s : Finset ι) (A : ι → Event Ω) :
    probability P (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, probability P (A i) := by
  calc
    probability P (fun ω => ∃ i ∈ s, A i ω) =
        expectation P (indicator (fun ω => ∃ i ∈ s, A i ω)) :=
      probability_eq_expectation_indicator P _
    _ ≤ expectation P (fun ω => ∑ i ∈ s, indicator (A i) ω) := by
      unfold expectation
      apply Finset.sum_le_sum
      intro ω hω
      exact mul_le_mul_of_nonneg_left (indicator_union_le_sum s A ω) (P.weight_nonneg ω)
    _ = ∑ i ∈ s, probability P (A i) := by
      rw [expectation_sum P s (fun i ω => indicator (A i) ω)]
      apply Finset.sum_congr rfl
      intro i hi
      exact (probability_eq_expectation_indicator P (A i)).symm

/-- Markov's inequality for a nonnegative real random variable on a finite
probability space. -/
@[book_ref "dm-p-thm-markov"]
theorem markov_inequality {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω)
    (t : ℝ) (ht : 0 < t) :
    probability P (fun ω => t ≤ X ω) ≤ expectation P X / t := by
  classical
  have hpoint (ω : Ω) : t * indicator (fun ω => t ≤ X ω) ω ≤ X ω := by
    by_cases h : t ≤ X ω
    · simp [indicator, h]
    · simp [indicator, h]
      exact hX ω
  have hweighted : t * probability P (fun ω => t ≤ X ω) ≤ expectation P X := by
    rw [probability_eq_expectation_indicator]
    unfold expectation
    calc
      t * (∑ ω, P.weight ω * indicator (fun ω => t ≤ X ω) ω) =
          ∑ ω, P.weight ω * (t * indicator (fun ω => t ≤ X ω) ω) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ω hω
        ring
      _ ≤ ∑ ω, P.weight ω * X ω := Finset.sum_le_sum fun ω hω =>
        mul_le_mul_of_nonneg_left (hpoint ω) (P.weight_nonneg ω)
  apply (le_div_iff₀ ht).2
  nlinarith

/-- The first-moment existence consequence for nonnegative integer-valued
statistics. -/
@[book_ref "dm-p-thm-markov"]
theorem first_moment_exists_zero {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) (X : Ω → ℕ)
    (hX : expectation P (fun ω => (X ω : ℝ)) < 1) :
    0 < probability P (fun ω => X ω = 0) ∧ ∃ ω, X ω = 0 := by
  have hmarkov : probability P (fun ω => 1 ≤ (X ω : ℝ)) ≤
      expectation P (fun ω => (X ω : ℝ)) := by
    simpa using markov_inequality P (fun ω => (X ω : ℝ))
      (fun ω => Nat.cast_nonneg (X ω)) 1 (by norm_num)
  have hcomplement := probability_compl P (fun ω => 1 ≤ (X ω : ℝ))
  have hzero_event : (fun ω => X ω = 0) = (fun ω => ¬ 1 ≤ (X ω : ℝ)) := by
    funext ω
    apply propext
    constructor
    · intro hzero
      simp [hzero]
    · intro hnot
      by_contra hne
      have hpos : 1 ≤ X ω := Nat.one_le_iff_ne_zero.mpr hne
      exact hnot (by exact_mod_cast hpos)
  have hzero_pos : 0 < probability P (fun ω => X ω = 0) := by
    rw [hzero_event]
    linarith
  exact ⟨hzero_pos, probability_pos_iff_exists P (fun ω => X ω = 0) hzero_pos⟩

/-- Variance is the expectation of the squared centered variable; the second
moment is the expectation of its square. -/
@[book_ref "dm-p-def-variance"]
def variance {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) (X : Ω → ℝ) : ℝ :=
  expectation P (fun ω => (X ω - expectation P X) ^ 2)

def secondMoment {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) (X : Ω → ℝ) : ℝ :=
  expectation P (fun ω => X ω ^ 2)

theorem variance_identity {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) (X : Ω → ℝ) :
    variance P X = secondMoment P X - (expectation P X) ^ 2 := by
  have hfun : (fun ω => (X ω - expectation P X) ^ 2) =
      fun ω => X ω ^ 2 + (-2 * expectation P X) * X ω + (expectation P X) ^ 2 := by
    funext ω
    ring
  unfold variance secondMoment
  rw [hfun, expectation_add, expectation_add, expectation_smul, expectation_const]
  ring

private theorem indicator_sq {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (A : Event Ω) (ω : Ω) : indicator A ω ^ 2 = indicator A ω := by
  classical
  by_cases h : A ω <;> simp [indicator, h]

/-- The second-moment lower bound for the probability that a nonnegative random
variable is positive. -/
@[book_ref "dm-p-thm-second-moment"]
theorem second_moment_inequality {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω)
    (h₂ : 0 < secondMoment P X) :
    (expectation P X) ^ 2 / secondMoment P X ≤ probability P (fun ω => 0 < X ω) := by
  classical
  let I : Ω → ℝ := fun ω => indicator (fun ω => 0 < X ω) ω
  let f : Ω → ℝ := fun ω => Real.sqrt (P.weight ω) * X ω
  let g : Ω → ℝ := fun ω => Real.sqrt (P.weight ω) * I ω
  have hfactor (ω : Ω) : X ω * I ω = X ω := by
    by_cases hx : 0 < X ω
    · simp [I, indicator, hx]
    · have hz : X ω = 0 := le_antisymm (le_of_not_gt hx) (hX ω)
      simp [I, indicator, hz]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hleft : (∑ ω, f ω * g ω) = expectation P X := by
    change (∑ ω, (Real.sqrt (P.weight ω) * X ω) *
      (Real.sqrt (P.weight ω) * I ω)) = expectation P X
    calc
      (∑ ω, (Real.sqrt (P.weight ω) * X ω) *
          (Real.sqrt (P.weight ω) * I ω)) =
          ∑ ω, P.weight ω * (X ω * I ω) := by
        apply Finset.sum_congr rfl
        intro ω hω
        calc
          (Real.sqrt (P.weight ω) * X ω) *
              (Real.sqrt (P.weight ω) * I ω) =
              (Real.sqrt (P.weight ω)) ^ 2 * (X ω * I ω) := by ring
          _ = P.weight ω * (X ω * I ω) := by
            rw [Real.sq_sqrt (P.weight_nonneg ω)]
      _ = expectation P X := by
        unfold expectation
        apply Finset.sum_congr rfl
        intro ω hω
        rw [hfactor ω]
  have hsecond : (∑ ω, f ω ^ 2) = secondMoment P X := by
    change (∑ ω, (Real.sqrt (P.weight ω) * X ω) ^ 2) = secondMoment P X
    unfold secondMoment expectation
    apply Finset.sum_congr rfl
    intro ω hω
    rw [mul_pow, Real.sq_sqrt (P.weight_nonneg ω)]
  have hprob : (∑ ω, g ω ^ 2) = probability P (fun ω => 0 < X ω) := by
    change (∑ ω, (Real.sqrt (P.weight ω) * I ω) ^ 2) =
      probability P (fun ω => 0 < X ω)
    calc
      (∑ ω, (Real.sqrt (P.weight ω) * I ω) ^ 2) =
          ∑ ω, P.weight ω * I ω := by
        apply Finset.sum_congr rfl
        intro ω hω
        rw [mul_pow, Real.sq_sqrt (P.weight_nonneg ω), indicator_sq]
      _ = expectation P I := rfl
      _ = probability P (fun ω => 0 < X ω) :=
        (probability_eq_expectation_indicator P _).symm
  rw [hleft, hsecond, hprob] at hcs
  apply (div_le_iff₀ h₂).2
  simpa [mul_comm] using hcs

/-- Chebyshev's inequality for a real-valued random variable on a finite space. -/
@[book_ref "dm-p-thm-chebyshev"]
theorem chebyshev_inequality {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) (X : Ω → ℝ) (t : ℝ) (ht : 0 < t) :
    probability P (fun ω => t ≤ |X ω - expectation P X|) ≤
      variance P X / t ^ 2 := by
  classical
  let Y : Ω → ℝ := fun ω => (X ω - expectation P X) ^ 2
  have hevent : (fun ω => t ≤ |X ω - expectation P X|) =
      (fun ω => t ^ 2 ≤ Y ω) := by
    funext ω
    apply propext
    change t ≤ |X ω - expectation P X| ↔
      t ^ 2 ≤ (X ω - expectation P X) ^ 2
    have habs := sq_le_sq₀ ht.le (abs_nonneg (X ω - expectation P X))
    constructor
    · intro h
      simpa only [sq_abs] using habs.mpr h
    · intro h
      apply habs.mp
      simpa only [sq_abs] using h
  have ht₂ : 0 < t ^ 2 := sq_pos_of_pos ht
  have hmarkov := markov_inequality P Y (fun _ => sq_nonneg _) (t ^ 2) ht₂
  rw [hevent]
  calc
    probability P (fun ω => t ^ 2 ≤ Y ω) ≤ expectation P Y / t ^ 2 := hmarkov
    _ = variance P X / t ^ 2 := by rfl

/-- A one-point space carrying its unique outcome with probability one. -/
def pointProbability : FiniteProbabilitySpace Unit where
  weight _ := 1
  weight_nonneg _ := by norm_num
  weight_le_one _ := by norm_num
  weight_sum := by simp

/-- At mean one there need not be a zero outcome: the one-point random variable
identically equal to one is the sharp boundary case for the strict first-moment
existence conclusion. -/
@[book_ref "dm-p-exer-threshold"]
theorem first_moment_threshold_boundary {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) (X : Ω → ℕ) :
    probability P (fun ω => 1 ≤ (X ω : ℝ)) ≤ expectation P (fun ω => (X ω : ℝ)) ∧
      (expectation pointProbability (fun _ : Unit => (1 : ℕ)) = 1 ∧
        ¬ ∃ _ω : Unit, (1 : ℕ) = 0) := by
  refine ⟨?_, ?_⟩
  · simpa using markov_inequality P (fun ω => (X ω : ℝ))
      (fun ω => Nat.cast_nonneg (X ω)) 1 (by norm_num)
  · constructor
    · norm_num [expectation, pointProbability]
    · simp

/-- A two-outcome distribution with masses `q` and `1-q`. -/
def twoPointProbability (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    FiniteProbabilitySpace Bool where
  weight b := if b then q else 1 - q
  weight_nonneg := by
    intro b
    cases b <;> simp <;> linarith
  weight_le_one := by
    intro b
    cases b <;> simp <;> linarith
  weight_sum := by
    simp

/-- The random variable which is `m` on the outcome of probability `q` and zero
otherwise. -/
def twoPointVariable (m : ℝ) : Bool → ℝ := fun b => if b then m else 0

/-- Exact moments for a two-point nonnegative random variable, including the
second-moment positivity bound and Chebyshev's inequality at threshold `m/2`. -/
@[book_ref "dm-p-exer-moments"]
theorem two_point_moment_exercise (q m : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hm : 0 < m) :
    let P := twoPointProbability q (le_of_lt hq0) (le_of_lt hq1)
    let X := twoPointVariable m
    expectation P X = q * m ∧
      secondMoment P X = q * m ^ 2 ∧
      variance P X = q * (1 - q) * m ^ 2 ∧
      (expectation P X) ^ 2 / secondMoment P X = q ∧
      probability P (fun b => 0 < X b) = q ∧
      probability P (fun b => m / 2 ≤ |X b - expectation P X|) ≤
        variance P X / (m / 2) ^ 2 := by
  dsimp
  let P := twoPointProbability q (le_of_lt hq0) (le_of_lt hq1)
  let X := twoPointVariable m
  have hmean : expectation P X = q * m := by
    simp [P, X, twoPointProbability, twoPointVariable, expectation]
  have hsecond : secondMoment P X = q * m ^ 2 := by
    simp [P, X, twoPointProbability, twoPointVariable, secondMoment, expectation]
  have hvariance : variance P X = q * (1 - q) * m ^ 2 := by
    rw [variance_identity, hmean, hsecond]
    ring
  have hratio : (expectation P X) ^ 2 / secondMoment P X = q := by
    rw [hmean, hsecond]
    field_simp [ne_of_gt hq0, ne_of_gt hm]
  have hpositive : probability P (fun b => 0 < X b) = q := by
    simp [P, X, twoPointProbability, twoPointVariable, probability, hm]
  refine ⟨hmean, hsecond, hvariance, hratio, hpositive, ?_⟩
  exact chebyshev_inequality P X (m / 2) (by linarith)

/-- The rare-spike space with probability `1/n` on the exceptional outcome. -/
noncomputable def rareSpikeProbability (n : ℕ) (hn : 2 ≤ n) : FiniteProbabilitySpace Bool :=
  twoPointProbability (1 / (n : ℝ)) (by
    have hnPos : 0 < n := by omega
    have hpos : (0 : ℝ) < n := by exact_mod_cast hnPos
    positivity) (by
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : (0 : ℝ) < n := by linarith
    have hq : (1 / (n : ℝ)) < 1 := by
      rw [div_lt_iff₀ hpos]
      linarith
    exact le_of_lt hq)

/-- Pointwise formulas for the rare-spike construction at sample size `n`. -/
theorem rare_spike_exact_moments (n : ℕ) (hn : 2 ≤ n) :
    expectation (rareSpikeProbability n hn) (twoPointVariable ((n : ℝ) ^ 2)) = n ∧
      probability (rareSpikeProbability n hn) (fun ω => 0 < twoPointVariable ((n : ℝ) ^ 2) ω) = 1 / n ∧
      secondMoment (rareSpikeProbability n hn) (twoPointVariable ((n : ℝ) ^ 2)) = n ^ 3 ∧
      (expectation (rareSpikeProbability n hn) (twoPointVariable ((n : ℝ) ^ 2))) ^ 2 /
        secondMoment (rareSpikeProbability n hn) (twoPointVariable ((n : ℝ) ^ 2)) = 1 / n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) := by linarith
  have hq : 0 < (1 / (n : ℝ)) := by positivity
  have hq_lt : (1 / (n : ℝ)) < 1 := by
    rw [div_lt_iff₀ hpos]
    linarith
  have hm : 0 < (n : ℝ) ^ 2 := by positivity
  let P := rareSpikeProbability n hn
  let X := twoPointVariable ((n : ℝ) ^ 2)
  rcases two_point_moment_exercise (1 / (n : ℝ)) ((n : ℝ) ^ 2) hq hq_lt hm with
    ⟨hmean, hsecond, _hvariance, hratio, hpositive, _hcheb⟩
  have hmean' : expectation P X = n := by
    calc
      expectation P X = (1 / (n : ℝ)) * (n : ℝ) ^ 2 := hmean
      _ = n := by field_simp [ne_of_gt hpos]
  have hsecond' : secondMoment P X = n ^ 3 := by
    calc
      secondMoment P X = (1 / (n : ℝ)) * ((n : ℝ) ^ 2) ^ 2 := hsecond
      _ = n ^ 3 := by field_simp [ne_of_gt hpos]
  exact ⟨hmean', hpositive, hsecond', hratio⟩

/-- Probability masses supported on a finite space give a witnessing outcome
whenever an event has positive probability. -/
theorem exists_of_positive_probability {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) (A : Event Ω)
    (hA : 0 < probability P A) : ∃ ω, A ω :=
  FiniteProbabilitySpace.probability_pos_iff_exists P A hA

/-- If a finite family has total event probability below one, some outcome avoids
all of its events; no independence assumption occurs. -/
@[book_ref "dm-p-exer-bad-events"]
theorem exists_avoiding_events_of_sum_lt_one {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) {ι : Type v} (s : Finset ι) (A : ι → Event Ω)
    (h : (∑ i ∈ s, probability P (A i)) < 1) :
    ∃ ω, ∀ i ∈ s, ¬ A i ω := by
  have havoid : 0 < probability P (fun ω => ¬ ∃ i ∈ s, A i ω) := by
    have hcompl := probability_compl P (fun ω => ∃ i ∈ s, A i ω)
    have hbound := union_bound P s A
    linarith
  obtain ⟨ω, hω⟩ := exists_of_positive_probability P (fun ω => ¬ ∃ i ∈ s, A i ω) havoid
  exact ⟨ω, fun i hi hai => hω ⟨i, hi, hai⟩⟩

/-- Two independent fair bits used to exhibit pairwise, but not joint, independence. -/
noncomputable def coinPairProbability : FiniteProbabilitySpace (Bool × Bool) where
  weight _ := 1 / 4
  weight_nonneg _ := by norm_num
  weight_le_one _ := by norm_num
  weight_sum := by
    rw [Fintype.sum_prod_type]
    norm_num

def coinEventFirst : Event (Bool × Bool) := fun ω => ω.1 = true
def coinEventSecond : Event (Bool × Bool) := fun ω => ω.2 = true
def coinEventEqual : Event (Bool × Bool) := fun ω => ω.1 = ω.2

/-- The three events determined by two independent fair coins are pairwise
independent, but the equality event is not independent of the conjunction of the
other two events. -/
@[book_ref "dm-p-ex-pairwise-vs-joint"]
theorem pairwise_independence_not_joint :
    probability coinPairProbability coinEventFirst = 1 / 2 ∧
      probability coinPairProbability coinEventSecond = 1 / 2 ∧
      probability coinPairProbability coinEventEqual = 1 / 2 ∧
      probability coinPairProbability (fun ω => coinEventFirst ω ∧ coinEventSecond ω) = 1 / 4 ∧
      probability coinPairProbability (fun ω => coinEventFirst ω ∧ coinEventEqual ω) = 1 / 4 ∧
      probability coinPairProbability (fun ω => coinEventSecond ω ∧ coinEventEqual ω) = 1 / 4 ∧
      probability coinPairProbability (fun ω => coinEventEqual ω ∧ coinEventFirst ω ∧ coinEventSecond ω) ≠
        probability coinPairProbability coinEventEqual *
          probability coinPairProbability (fun ω => coinEventFirst ω ∧ coinEventSecond ω) ∧
      probability coinPairProbability (fun ω => ¬ coinEventFirst ω ∧ ¬ coinEventSecond ω ∧
        ¬ coinEventEqual ω) = 0 := by
  classical
  norm_num [probability, coinPairProbability, coinEventFirst, coinEventSecond, coinEventEqual,
    Fintype.sum_prod_type]

/-- A dependency graph requires every event to be independent of each complete
Boolean atom generated by all of its non-neighbors, not merely of each such event
separately. -/
@[book_ref "dm-p-def-dependency"]
noncomputable def IsDependencyGraph {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) {ι : Type v} [Fintype ι]
    (A : ι → Event Ω) (G : SimpleGraph ι) : Prop := by
  classical
  exact ∀ i : ι, ∀ ε : {j : ι // j ≠ i ∧ ¬ G.Adj i j} → Bool,
    probability P (fun ω => A i ω ∧ ∀ j, if ε j then A j.1 ω else ¬ A j.1 ω) =
    probability P (A i) *
      probability P (fun ω => ∀ j, if ε j then A j.1 ω else ¬ A j.1 ω)

/-- Avoid all events indexed by a finite set. -/
def avoidsEvents {Ω : Type u} {ι : Type v} (A : ι → Event Ω)
    (s : Finset ι) : Event Ω := fun ω => ∀ i ∈ s, ¬ A i ω

private theorem probability_nonneg {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) (E : Event Ω) : 0 ≤ probability P E := by
  classical
  unfold probability
  refine Finset.sum_nonneg fun ω hω => ?_
  by_cases h : E ω
  · simpa [h] using P.weight_nonneg ω
  · simp [h]

private theorem probability_mono {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) {E F : Event Ω} (h : ∀ ω, E ω → F ω) :
    probability P E ≤ probability P F := by
  classical
  unfold probability
  apply Finset.sum_le_sum
  intro ω hω
  by_cases hE : E ω
  · have hF := h ω hE
    simp [hE, hF]
  · by_cases hF : F ω
    · simpa [hE, hF] using P.weight_nonneg ω
    · simp [hE, hF]

private theorem probability_add_of_disjoint {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) (E F : Event Ω)
    (hdisjoint : ∀ ω, E ω → ¬ F ω) :
    probability P (fun ω => E ω ∨ F ω) = probability P E + probability P F := by
  classical
  unfold probability
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ω hω
  by_cases hE : E ω
  · have hF : ¬ F ω := hdisjoint ω hE
    simp [hE, hF]
  · by_cases hF : F ω <;> simp [hE, hF]

private theorem probability_avoid_insert_eq {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) {ι : Type v} [DecidableEq ι] (A : ι → Event Ω)
    (s : Finset ι) (j : ι) :
    probability P (avoidsEvents A s) =
      probability P (fun ω => A j ω ∧ avoidsEvents A s ω) +
        probability P (avoidsEvents A (insert j s)) := by
  classical
  have heq : avoidsEvents A s =
      (fun ω => A j ω ∧ avoidsEvents A s ω ∨ avoidsEvents A (insert j s) ω) := by
    funext ω
    by_cases hAj : A j ω <;> simp [avoidsEvents, hAj]
  have hdisjoint : ∀ ω, (A j ω ∧ avoidsEvents A s ω) → ¬ avoidsEvents A (insert j s) ω := by
    intro ω h hAvoid
    exact hAvoid j (by simp) h.1
  calc
    probability P (avoidsEvents A s) =
        probability P (fun ω => A j ω ∧ avoidsEvents A s ω ∨ avoidsEvents A (insert j s) ω) :=
      congrArg (probability P) heq
    _ = probability P (fun ω => A j ω ∧ avoidsEvents A s ω) +
          probability P (avoidsEvents A (insert j s)) :=
      probability_add_of_disjoint P _ _ hdisjoint

private theorem probability_avoid_insert_lower {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) {ι : Type v} [DecidableEq ι] (A : ι → Event Ω)
    (s : Finset ι) (j : ι) (x : ℝ) (hbound :
      probability P (fun ω => A j ω ∧ avoidsEvents A s ω) ≤ x * probability P (avoidsEvents A s)) :
    (1 - x) * probability P (avoidsEvents A s) ≤ probability P (avoidsEvents A (insert j s)) := by
  have hdec := probability_avoid_insert_eq P A s j
  nlinarith

private theorem prod_one_sub_antitone_subset {ι : Type v} [DecidableEq ι]
    (x : ι → ℝ) (s t : Finset ι) (hst : s ⊆ t)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1) :
    (∏ i ∈ t, (1 - x i)) ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  calc
    (∏ i ∈ t, (1 - x i)) =
        (∏ i ∈ t ∩ s, (1 - x i)) * ∏ i ∈ t \ s, (1 - x i) :=
      (Finset.prod_inter_mul_prod_sdiff t s (fun i => 1 - x i)).symm
    _ = (∏ i ∈ s, (1 - x i)) * ∏ i ∈ t \ s, (1 - x i) := by
      rw [Finset.inter_eq_right.mpr hst]
    _ ≤ (∏ i ∈ s, (1 - x i)) * 1 := by
      have hrestNonneg : ∀ i ∈ t \ s, 0 ≤ 1 - x i := by
        intro i hi
        linarith [hx1 i]
      have hrestLeOne : ∀ i ∈ t \ s, 1 - x i ≤ 1 := by
        intro i hi
        linarith [hx0 i]
      have hprodLeOne := Finset.prod_le_one₀ hrestNonneg hrestLeOne
      have hprodNonneg : 0 ≤ ∏ i ∈ s, (1 - x i) :=
        Finset.prod_nonneg fun i hi => by linarith [hx1 i]
      exact mul_le_mul_of_nonneg_left hprodLeOne hprodNonneg
    _ = ∏ i ∈ s, (1 - x i) := by simp

 /-- Independence from every full Boolean atom of the non-neighbors implies
independence from the event that any selected subfamily of them all fails. -/
private theorem dependency_independent_of_avoids {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) {ι : Type v} [Fintype ι] [DecidableEq ι]
    (A : ι → Event Ω) (G : SimpleGraph ι)
    (hdep : IsDependencyGraph P A G) (i : ι) (T : Finset ι)
    (hT : ∀ j ∈ T, j ≠ i ∧ ¬ G.Adj i j) :
    probability P (fun ω => A i ω ∧ avoidsEvents A T ω) =
      probability P (A i) * probability P (avoidsEvents A T) := by
  classical
  let J : Type v := {j : ι // j ≠ i ∧ ¬ G.Adj i j}
  let patternEvent (ε : J → Bool) : Event Ω :=
    fun ω => ∀ j, if ε j then A j.1 ω else ¬ A j.1 ω
  let assignment (ω : Ω) : J → Bool := fun j => decide (A j.1 ω)
  let good : Finset (J → Bool) := Finset.univ.filter fun ε =>
    ∀ j, ∀ hj : j ∈ T, ε ⟨j, hT j hj⟩ = false
  have hgood (ω : Ω) : assignment ω ∈ good ↔ avoidsEvents A T ω := by
    simp [good, assignment, avoidsEvents, hT]
  have hpattern (ω : Ω) (ε : J → Bool) :
      patternEvent ε ω ↔ ε = assignment ω := by
    constructor
    · intro h
      funext j
      have hj := h j
      by_cases hAj : A j.1 ω
      · have hε : ε j = true := by
          cases hε : ε j <;> simp_all [patternEvent, hAj]
        simp [assignment, hAj, hε]
      · have hε : ε j = false := by
          cases hε : ε j <;> simp_all [patternEvent, hAj]
        simp [assignment, hAj, hε]
    · intro hε
      subst ε
      intro j
      by_cases hAj : A j.1 ω <;> simp [patternEvent, assignment, hAj]
  have hpointAvoid (ω : Ω) :
      indicator (avoidsEvents A T) ω =
        ∑ ε ∈ good, indicator (patternEvent ε) ω := by
    have hterm (ε : J → Bool) :
        indicator (patternEvent ε) ω = if ε = assignment ω then (1 : ℝ) else 0 := by
      simp [indicator, hpattern]
    have hred : (∑ ε ∈ good, indicator (patternEvent ε) ω) =
        if assignment ω ∈ good then (1 : ℝ) else 0 := by
      calc
        (∑ ε ∈ good, indicator (patternEvent ε) ω) =
            ∑ ε ∈ good, if ε = assignment ω then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro ε hε
          exact hterm ε
        _ = if assignment ω ∈ good then (1 : ℝ) else 0 :=
            Finset.sum_ite_eq' good (assignment ω) (fun _ => (1 : ℝ))
    have hleft : indicator (avoidsEvents A T) ω =
        if assignment ω ∈ good then (1 : ℝ) else 0 := by
      by_cases hAvoid : avoidsEvents A T ω
      · have hMember := (hgood ω).2 hAvoid
        simp [indicator, hAvoid, hMember]
      · have hNoMember : assignment ω ∉ good := fun hmem => hAvoid ((hgood ω).1 hmem)
        simp [indicator, hAvoid, hNoMember]
    exact hleft.trans hred.symm
  have hpointPair (ω : Ω) :
      indicator (fun ω => A i ω ∧ avoidsEvents A T ω) ω =
        ∑ ε ∈ good, indicator (fun ω => A i ω ∧ patternEvent ε ω) ω := by
    have hterm (ε : J → Bool) :
        indicator (fun ω => A i ω ∧ patternEvent ε ω) ω =
          if ε = assignment ω then indicator (A i) ω else 0 := by
      by_cases hEq : ε = assignment ω
      · subst ε
        by_cases hA : A i ω <;> simp [indicator, patternEvent, assignment, hA]
      · by_cases hA : A i ω <;> simp [indicator, hpattern, hEq, hA]
    have hred : (∑ ε ∈ good, indicator (fun ω => A i ω ∧ patternEvent ε ω) ω) =
        if assignment ω ∈ good then indicator (A i) ω else 0 := by
      calc
        (∑ ε ∈ good, indicator (fun ω => A i ω ∧ patternEvent ε ω) ω) =
            ∑ ε ∈ good, if ε = assignment ω then indicator (A i) ω else 0 := by
          apply Finset.sum_congr rfl
          intro ε hε
          exact hterm ε
        _ = if assignment ω ∈ good then indicator (A i) ω else 0 :=
          Finset.sum_ite_eq' good (assignment ω) (fun _ => indicator (A i) ω)
    have hleft : indicator (fun ω => A i ω ∧ avoidsEvents A T ω) ω =
        if assignment ω ∈ good then indicator (A i) ω else 0 := by
      by_cases hA : A i ω
      · by_cases hAvoid : avoidsEvents A T ω
        · have hMember := (hgood ω).2 hAvoid
          simp [indicator, hA, hAvoid, hMember]
        · have hNoMember : assignment ω ∉ good := fun hmem => hAvoid ((hgood ω).1 hmem)
          simp [indicator, hA, hAvoid, hNoMember]
      · simp [indicator, hA]
    exact hleft.trans hred.symm
  have havoidFun : indicator (avoidsEvents A T) =
      fun ω => ∑ ε ∈ good, indicator (patternEvent ε) ω := by
    funext ω
    exact hpointAvoid ω
  have hpairFun : indicator (fun ω => A i ω ∧ avoidsEvents A T ω) =
      fun ω => ∑ ε ∈ good, indicator (fun ω => A i ω ∧ patternEvent ε ω) ω := by
    funext ω
    exact hpointPair ω
  have havoidProb : probability P (avoidsEvents A T) =
      ∑ ε ∈ good, probability P (patternEvent ε) := by
    calc
      probability P (avoidsEvents A T) = expectation P (indicator (avoidsEvents A T)) :=
        probability_eq_expectation_indicator P _
      _ = ∑ ε ∈ good, expectation P (indicator (patternEvent ε)) := by
        rw [havoidFun, expectation_sum P good (fun ε ω => indicator (patternEvent ε) ω)]
      _ = ∑ ε ∈ good, probability P (patternEvent ε) := by
        apply Finset.sum_congr rfl
        intro ε hε
        exact (probability_eq_expectation_indicator P _).symm
  have hpairProb : probability P (fun ω => A i ω ∧ avoidsEvents A T ω) =
      ∑ ε ∈ good, probability P (fun ω => A i ω ∧ patternEvent ε ω) := by
    calc
      probability P (fun ω => A i ω ∧ avoidsEvents A T ω) =
          expectation P (indicator (fun ω => A i ω ∧ avoidsEvents A T ω)) :=
        probability_eq_expectation_indicator P _
      _ = ∑ ε ∈ good, expectation P (indicator (fun ω => A i ω ∧ patternEvent ε ω)) := by
        rw [hpairFun, expectation_sum P good
          (fun ε ω => indicator (fun ω => A i ω ∧ patternEvent ε ω) ω)]
      _ = ∑ ε ∈ good, probability P (fun ω => A i ω ∧ patternEvent ε ω) := by
        apply Finset.sum_congr rfl
        intro ε hε
        exact (probability_eq_expectation_indicator P _).symm
  calc
    probability P (fun ω => A i ω ∧ avoidsEvents A T ω) =
        ∑ ε ∈ good, probability P (fun ω => A i ω ∧ patternEvent ε ω) := hpairProb
    _ = ∑ ε ∈ good, probability P (A i) * probability P (patternEvent ε) := by
      apply Finset.sum_congr rfl
      intro ε hε
      exact hdep i ε
    _ = probability P (A i) * probability P (avoidsEvents A T) := by
      rw [← Finset.mul_sum, havoidProb]

/-- The asymmetric Lovász Local Lemma for a finite probability space with a dependency graph.
The lower bound is the product of the event-avoidance weights. -/
@[book_ref "dm-p-thm-lll-asym"]
theorem asymmetric_lovasz_local_lemma {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) {ι : Type v} [Fintype ι] [DecidableEq ι]
    (A : ι → Event Ω) (G : SimpleGraph ι) [DecidableRel G.Adj]
    (hdep : IsDependencyGraph P A G) (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i < 1)
    (hprob : ∀ i, probability P (A i) ≤
      x i * ∏ j ∈ G.neighborFinset i, (1 - x j)) :
    probability P (avoidsEvents A Finset.univ) ≥ ∏ i, (1 - x i) ∧
      0 < ∏ i, (1 - x i) := by
  classical
  let invariant (s : Finset ι) : Prop :=
    (∏ j ∈ s, (1 - x j)) ≤ probability P (avoidsEvents A s) ∧
      ∀ i, i ∉ s → probability P (fun ω => A i ω ∧ avoidsEvents A s ω) ≤
        x i * probability P (avoidsEvents A s)
  have hsize : ∀ n : ℕ, ∀ s : Finset ι, s.card = n → invariant s := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hs
      by_cases hempty : s = ∅
      · subst s
        have hAvoid : probability P (avoidsEvents A (∅ : Finset ι)) = 1 := by
          have hevent : avoidsEvents A (∅ : Finset ι) = (fun _ => True) := by
            funext ω
            simp [avoidsEvents]
          rw [hevent, probability_univ]
        constructor
        · simpa [hAvoid]
        · intro i hi
          have hprodLe : (∏ k ∈ G.neighborFinset i, (1 - x k)) ≤ 1 := by
            apply Finset.prod_le_one₀
            · intro k hk
              linarith [(hx k).2]
            · intro k hk
              linarith [(hx k).1]
          have hlocal : probability P (A i) ≤ x i := by
            calc
              probability P (A i) ≤ x i * ∏ k ∈ G.neighborFinset i, (1 - x k) := hprob i
              _ ≤ x i := by
                calc
                  x i * ∏ k ∈ G.neighborFinset i, (1 - x k) ≤ x i * 1 :=
                    mul_le_mul_of_nonneg_left hprodLe (hx i).1
                  _ = x i := by ring
          simpa [avoidsEvents, hAvoid] using hlocal
      · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
        obtain ⟨j, hj⟩ := hne
        let t := s.erase j
        have hjt : j ∉ t := by simp [t]
        have hst : insert j t = s := by simp [t, hj]
        have htc : t.card < n := by
          rw [← hs]
          simpa [t] using Finset.card_erase_lt_of_mem hj
        have ht := ih t.card htc t rfl
        refine ⟨?_, ?_⟩
        · have hbj := ht.2 j hjt
          have hlow := probability_avoid_insert_lower P A t j (x j) hbj
          have hfac : 0 ≤ 1 - x j := by linarith [(hx j).2]
          calc
            (∏ k ∈ s, (1 - x k)) = (1 - x j) * ∏ k ∈ t, (1 - x k) := by
              rw [← hst, Finset.prod_insert hjt]
            _ ≤ (1 - x j) * probability P (avoidsEvents A t) :=
              mul_le_mul_of_nonneg_left ht.1 hfac
            _ ≤ probability P (avoidsEvents A (insert j t)) := hlow
            _ = probability P (avoidsEvents A s) := by rw [hst]
        · intro i hi
          let nbh := G.neighborFinset i
          let s₁ := s ∩ nbh
          let s₂ := s \ nbh
          have hsSplit : s₁ ∪ s₂ = s := by
            ext k
            by_cases hkn : k ∈ nbh <;> simp [s₁, s₂, hkn]
          have hs₁s : s₁ ⊆ s := Finset.inter_subset_left
          have hs₁n : s₁ ⊆ nbh := Finset.inter_subset_right
          have hs₂s : s₂ ⊆ s := Finset.sdiff_subset
          have hT : ∀ k ∈ s₂, k ≠ i ∧ ¬ G.Adj i k := by
            intro k hk
            have hks : k ∈ s := (Finset.mem_sdiff.mp hk).1
            have hkn : k ∉ nbh := (Finset.mem_sdiff.mp hk).2
            refine ⟨?_, ?_⟩
            · intro hki
              subst k
              exact hi hks
            · intro hadj
              exact hkn (by simpa [nbh] using hadj)
          have hS2Avoid : ∀ ω, avoidsEvents A s ω → avoidsEvents A s₂ ω := by
            intro ω ha k hk
            exact ha k (hs₂s hk)
          have hnum : probability P (fun ω => A i ω ∧ avoidsEvents A s ω) ≤
              probability P (fun ω => A i ω ∧ avoidsEvents A s₂ ω) := by
            apply probability_mono P
            intro ω hω
            exact ⟨hω.1, hS2Avoid ω hω.2⟩
          have hIndep := dependency_independent_of_avoids P A G hdep i s₂ hT
          have hs₁n : s₁ ⊆ G.neighborFinset i := by simpa [nbh] using hs₁n
          have hprod := prod_one_sub_antitone_subset x s₁ (G.neighborFinset i) hs₁n
            (fun k => (hx k).1) (fun k => (hx k).2)
          have hcoeff : x i * (∏ k ∈ G.neighborFinset i, (1 - x k)) ≤
              x i * (∏ k ∈ s₁, (1 - x k)) := mul_le_mul_of_nonneg_left hprod (hx i).1
          have hprob2 : 0 ≤ probability P (avoidsEvents A s₂) :=
            probability_nonneg P _
          have hmul := mul_le_mul_of_nonneg_right hcoeff hprob2
          have hfactorAux : ∀ r : Finset ι, r ⊆ s₁ →
              (∏ k ∈ r, (1 - x k)) * probability P (avoidsEvents A s₂) ≤
                probability P (avoidsEvents A (s₂ ∪ r)) := by
            intro r
            induction r using Finset.induction_on with
            | empty =>
                intro hr
                simp [avoidsEvents]
            | @insert k r hkr ihr =>
                intro hr
                have hrs₁ : r ⊆ s₁ := fun z hz => hr (Finset.mem_insert_of_mem hz)
                have hks₁ : k ∈ s₁ := hr (Finset.mem_insert_self k r)
                have hknbh : k ∈ G.neighborFinset i := hs₁n hks₁
                have hknot2 : k ∉ s₂ := by
                  intro hk2
                  exact (Finset.mem_sdiff.mp hk2).2 (by simpa [nbh] using hknbh)
                have hknotT : k ∉ s₂ ∪ r := by
                  intro hk
                  rcases Finset.mem_union.mp hk with hk₂ | hkr'
                  · exact hknot2 hk₂
                  · exact hkr hkr'
                have hks : k ∈ s := hs₁s hks₁
                have htSub : s₂ ∪ r ⊆ s := by
                  intro z hz
                  rcases Finset.mem_union.mp hz with hz₂ | hzr
                  · exact (Finset.mem_sdiff.mp hz₂).1
                  · exact hs₁s (hrs₁ hzr)
                have htNe : s₂ ∪ r ≠ s := by
                  intro heq
                  apply hknotT
                  rw [← heq] at hks
                  exact hks
                have htlt : (s₂ ∪ r).card < n := by
                  exact (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨htSub, htNe⟩)).trans_eq hs
                have hsubInv := ih (s₂ ∪ r).card htlt (s₂ ∪ r) rfl
                have hB := hsubInv.2 k hknotT
                have hlow := probability_avoid_insert_lower P A (s₂ ∪ r) k (x k) hB
                have hkfac : 0 ≤ 1 - x k := by linarith [(hx k).2]
                have hscaled := mul_le_mul_of_nonneg_left (ihr hrs₁) hkfac
                have hset : insert k (s₂ ∪ r) = s₂ ∪ insert k r := by
                  ext z
                  simp [hknot2]
                calc
                  (∏ z ∈ insert k r, (1 - x z)) * probability P (avoidsEvents A s₂) =
                      (1 - x k) * ((∏ z ∈ r, (1 - x z)) * probability P (avoidsEvents A s₂)) := by
                    rw [Finset.prod_insert hkr]
                    ring
                  _ ≤ (1 - x k) * probability P (avoidsEvents A (s₂ ∪ r)) := hscaled
                  _ ≤ probability P (avoidsEvents A (insert k (s₂ ∪ r))) := hlow
                  _ = probability P (avoidsEvents A (s₂ ∪ insert k r)) := by rw [hset]
          have hSsum : s₂ ∪ s₁ = s := by simpa [Finset.union_comm] using hsSplit
          have hfactor : (∏ k ∈ s₁, (1 - x k)) * probability P (avoidsEvents A s₂) ≤
              probability P (avoidsEvents A s) := by
            simpa [hSsum] using hfactorAux s₁ (Finset.Subset.rfl)
          calc
            probability P (fun ω => A i ω ∧ avoidsEvents A s ω) ≤
                probability P (fun ω => A i ω ∧ avoidsEvents A s₂ ω) := hnum
            _ = probability P (A i) * probability P (avoidsEvents A s₂) := hIndep
            _ ≤ (x i * ∏ k ∈ G.neighborFinset i, (1 - x k)) * probability P (avoidsEvents A s₂) :=
              mul_le_mul_of_nonneg_right (hprob i) hprob2
            _ ≤ (x i * ∏ k ∈ s₁, (1 - x k)) * probability P (avoidsEvents A s₂) := hmul
            _ = x i * ((∏ k ∈ s₁, (1 - x k)) * probability P (avoidsEvents A s₂)) := by ring
            _ ≤ x i * probability P (avoidsEvents A s) :=
              mul_le_mul_of_nonneg_left hfactor (hx i).1
  have hfinal := hsize Finset.univ.card Finset.univ rfl
  constructor
  · simpa using hfinal.1
  · simpa using (Finset.prod_pos fun i hi => sub_pos.mpr (hx i).2)

@[book_ref "dm-p-thm-lll-sym"]
theorem symmetric_lovasz_local_lemma {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) {ι : Type v} [Fintype ι] [DecidableEq ι]
    (A : ι → Event Ω) (G : SimpleGraph ι) [DecidableRel G.Adj]
    (hdep : IsDependencyGraph P A G) (d : ℕ) (p : ℝ)
    (hdegree : G.maxDegree ≤ d) (hprob : ∀ i, probability P (A i) ≤ p)
    (hp : p ≤ 1 / (Real.exp 1 * ((d : ℝ) + 1))) :
    0 < probability P (avoidsEvents A Finset.univ) := by
  classical
  by_cases hd0 : d = 0
  · have hdegree0 : G.maxDegree ≤ 0 := by simpa [hd0] using hdegree
    have hNempty (i : ι) : G.neighborFinset i = ∅ := by
      apply Finset.card_eq_zero.mp
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact Nat.eq_zero_of_le_zero ((G.degree_le_maxDegree i).trans hdegree0)
    have he2 : (2 : ℝ) < Real.exp 1 := by
      have h := Real.exp_one_gt_d9
      norm_num at h
      linarith
    have hepos : 0 < Real.exp 1 := Real.exp_pos 1
    have hrecip : 1 / Real.exp 1 < (1 / 2 : ℝ) := by
      rw [div_lt_iff₀ hepos]
      nlinarith [he2]
    have hpE : p ≤ 1 / Real.exp 1 := by simpa [hd0] using hp
    have hpHalf : p < (1 / 2 : ℝ) := lt_of_le_of_lt hpE hrecip
    let x : ι → ℝ := fun _ => 1 / 2
    have hx : ∀ i, 0 ≤ x i ∧ x i < 1 := by intro i; simp [x]; norm_num
    have hlocal : ∀ i, probability P (A i) ≤
        x i * ∏ j ∈ G.neighborFinset i, (1 - x j) := by
      intro i
      have hpi : probability P (A i) ≤ (1 / 2 : ℝ) := (hprob i).trans hpHalf.le
      simpa [x, hNempty i] using hpi
    have hlll := asymmetric_lovasz_local_lemma P A G hdep x hx hlocal
    exact lt_of_lt_of_le hlll.2 hlll.1
  · have hdNat : 0 < d := Nat.pos_of_ne_zero hd0
    have hdOneNat : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    have hdReal : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hdNat
    have hdOne : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdOneNat
    have hdDen : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hdDenGt : (1 : ℝ) < (d : ℝ) + 1 := by linarith
    let x : ι → ℝ := fun _ => 1 / ((d : ℝ) + 1)
    let q : ℝ := (d : ℝ) / ((d : ℝ) + 1)
    have hx : ∀ i, 0 ≤ x i ∧ x i < 1 := by
      intro i
      constructor
      · dsimp [x]; positivity
      · dsimp [x]
        rw [div_lt_iff₀ hdDen]
        simpa using hdDenGt
    have hqfactor : ∀ i, 1 - x i = q := by
      intro i
      dsimp [x, q]
      field_simp [ne_of_gt hdReal]
      <;> ring
    have hqnonneg : 0 ≤ q := by dsimp [q]; positivity
    have hqle : q ≤ 1 := by
      dsimp [q]
      rw [div_le_iff₀ hdDen]
      linarith
    have hbasic : 1 / (Real.exp 1 * ((d : ℝ) + 1)) ≤
        (1 / ((d : ℝ) + 1)) * q ^ d := by
      let b : ℝ := 1 + 1 / (d : ℝ)
      have hbpos : 0 < b := by dsimp [b]; positivity
      have hbexp : b ≤ Real.exp (1 / (d : ℝ)) := by
        dsimp [b]
        simpa [add_comm] using Real.add_one_le_exp (1 / (d : ℝ))
      have hbpow : b ^ d ≤ Real.exp 1 := by
        have hpow : b ^ d ≤ (Real.exp (1 / (d : ℝ))) ^ d :=
          pow_le_pow_left₀ (by positivity) hbexp d
        have hexpPow : (Real.exp (1 / (d : ℝ))) ^ d = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp [ne_of_gt hdReal]
        exact hpow.trans_eq hexpPow
      have hqinv : q = b⁻¹ := by
        dsimp [q, b]
        field_simp [ne_of_gt hdReal]
      have hbPowPos : 0 < b ^ d := pow_pos hbpos d
      have hrec : Real.exp (-1) ≤ 1 / (b ^ d) := by
        rw [le_div_iff₀ hbPowPos]
        calc
          Real.exp (-1) * b ^ d ≤ Real.exp (-1) * Real.exp 1 :=
            mul_le_mul_of_nonneg_left hbpow (Real.exp_nonneg _)
          _ = 1 := by rw [← Real.exp_add]; norm_num
      have hqexp : Real.exp (-1) ≤ q ^ d := by
        rw [hqinv]
        simpa [one_div, inv_pow] using hrec
      have heq : 1 / (Real.exp 1 * ((d : ℝ) + 1)) =
          (1 / ((d : ℝ) + 1)) * Real.exp (-1) := by
        rw [Real.exp_neg]
        field_simp [(Real.exp_pos 1).ne', ne_of_gt hdDen]
      calc
        1 / (Real.exp 1 * ((d : ℝ) + 1)) =
            (1 / ((d : ℝ) + 1)) * Real.exp (-1) := heq
        _ ≤ (1 / ((d : ℝ) + 1)) * q ^ d :=
          mul_le_mul_of_nonneg_left hqexp (by positivity)
    have hprobability : ∀ i, probability P (A i) ≤
        x i * ∏ j ∈ G.neighborFinset i, (1 - x j) := by
      intro i
      have hcard : (G.neighborFinset i).card ≤ d := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact (G.degree_le_maxDegree i).trans hdegree
      have hpow : q ^ d ≤ q ^ (G.neighborFinset i).card := by
        have hdecomp : (G.neighborFinset i).card + (d - (G.neighborFinset i).card) = d :=
          Nat.add_sub_of_le hcard
        calc
          q ^ d = q ^ ((G.neighborFinset i).card + (d - (G.neighborFinset i).card)) := by rw [hdecomp]
          _ = q ^ (G.neighborFinset i).card * q ^ (d - (G.neighborFinset i).card) := by rw [pow_add]
          _ ≤ q ^ (G.neighborFinset i).card * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hqnonneg hqle) (pow_nonneg hqnonneg _)
          _ = q ^ (G.neighborFinset i).card := by ring
      have hconst : (∏ j ∈ G.neighborFinset i, (1 - x j)) = q ^ (G.neighborFinset i).card := by
        calc
          (∏ j ∈ G.neighborFinset i, (1 - x j)) = ∏ j ∈ G.neighborFinset i, q := by
            apply Finset.prod_congr rfl
            intro j hj
            exact hqfactor j
          _ = q ^ (G.neighborFinset i).card := by simp
      calc
        probability P (A i) ≤ p := hprob i
        _ ≤ 1 / (Real.exp 1 * ((d : ℝ) + 1)) := hp
        _ ≤ (1 / ((d : ℝ) + 1)) * q ^ d := hbasic
        _ ≤ x i * ∏ j ∈ G.neighborFinset i, (1 - x j) := by
          dsimp [x]
          rw [hconst]
          exact mul_le_mul_of_nonneg_left hpow (by positivity)
    have hlll := asymmetric_lovasz_local_lemma P A G hdep x hx hprobability
    exact lt_of_lt_of_le hlll.2 hlll.1

/-- The two colors used for proper hypergraph coloring. -/
inductive TwoColor where
  | red
  | blue
  deriving DecidableEq
private def twoColorEquivBool : Bool ≃ TwoColor where
  toFun b := if b then TwoColor.red else TwoColor.blue
  invFun c := match c with | TwoColor.red => true | TwoColor.blue => false
  left_inv := by intro b; cases b <;> rfl
  right_inv := by intro c; cases c <;> rfl

private instance instFintypeTwoColor : Fintype TwoColor := Fintype.ofEquiv Bool twoColorEquivBool

private instance nonemptyColorings {V : Type u} [Fintype V] : Nonempty (V → TwoColor) :=
  ⟨fun _ => TwoColor.red⟩

private noncomputable def coloringProbability {V : Type u} [Fintype V] [DecidableEq V] :
    FiniteProbabilitySpace (V → TwoColor) := by
  classical
  refine {
    weight := fun _ => 1 / (Fintype.card (V → TwoColor) : ℝ)
    weight_nonneg := ?_
    weight_le_one := ?_
    weight_sum := ?_ }
  · intro c
    positivity
  · intro c
    have hcardNat : 1 ≤ Fintype.card (V → TwoColor) :=
      Nat.succ_le_iff.mpr Fintype.card_pos
    have hcard : (1 : ℝ) ≤ (Fintype.card (V → TwoColor) : ℝ) := by exact_mod_cast hcardNat
    have hpos : (0 : ℝ) < (Fintype.card (V → TwoColor) : ℝ) := by positivity
    rw [div_le_one hpos]
    exact hcard
  · have hpos : (0 : ℝ) < (Fintype.card (V → TwoColor) : ℝ) := by positivity
    calc
      (∑ c : V → TwoColor, 1 / (Fintype.card (V → TwoColor) : ℝ)) =
          (Fintype.card (V → TwoColor) : ℝ) * (1 / (Fintype.card (V → TwoColor) : ℝ)) := by simp
      _ = 1 := by field_simp [ne_of_gt hpos]

private theorem uniform_probability_eq_card_div_card {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (P : FiniteProbabilitySpace Ω) (hP : ∀ ω, P.weight ω = 1 / (Fintype.card Ω : ℝ))
    (E : Event Ω) [Fintype {ω // E ω}] :
    probability P E = (Fintype.card {ω // E ω} : ℝ) / (Fintype.card Ω : ℝ) := by
  classical
  have hcard : Fintype.card {ω // E ω} = (Finset.univ.filter E).card := by
    rw [Fintype.card_subtype]
  calc
    probability P E = ∑ ω ∈ Finset.univ.filter E, P.weight ω := by
      unfold probability
      rw [← Finset.sum_filter]
    _ = ∑ ω ∈ Finset.univ.filter E, 1 / (Fintype.card Ω : ℝ) := by
      apply Finset.sum_congr rfl
      intro ω hω
      exact hP ω
    _ = (Fintype.card {ω // E ω} : ℝ) / (Fintype.card Ω : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [hcard]
      ring

private noncomputable def coloringSplitEquiv {V : Type u} [DecidableEq V] (s : Finset V) :
    (V → TwoColor) ≃ (({v // v ∈ s} → TwoColor) × ({v // v ∉ s} → TwoColor)) := by
  classical
  exact {
    toFun := fun c => (fun v => c v.1, fun v => c v.1)
    invFun := fun p v => if h : v ∈ s then p.1 ⟨v, h⟩ else p.2 ⟨v, h⟩
    left_inv := by
      intro c
      funext v
      by_cases h : v ∈ s <;> simp [h]
    right_inv := by
      rintro ⟨l, r⟩
      apply Prod.ext
      · funext v
        simp [v.property]
      · funext v
        by_cases hv : (v : V) ∈ s
        · exact (v.property hv).elim
        · simp [hv]
  }

private theorem card_subtype_split {α : Type u} {β : Type v} {Ω : Type w}
    [Fintype α] [Fintype β] [Fintype Ω]
    (e : Ω ≃ α × β) (E : Ω → Prop) (P : α → Prop) (Q : β → Prop)
    [DecidablePred E] [DecidablePred P] [DecidablePred Q]
    (h : ∀ ω, E ω ↔ P (e ω).1 ∧ Q (e ω).2) :
    Fintype.card {ω // E ω} = Fintype.card {a // P a} * Fintype.card {b // Q b} := by
  classical
  calc
    Fintype.card {ω // E ω} =
        Fintype.card {z : α × β // P z.1 ∧ Q z.2} := Fintype.card_congr (e.subtypeEquiv h)
    _ = Fintype.card ({a // P a} × {b // Q b}) :=
      Fintype.card_congr Equiv.subtypeProdEquivProd
    _ = Fintype.card {a // P a} * Fintype.card {b // Q b} := by simp

private def monochromaticOn {V : Type u} [DecidableEq V] (e : Finset V) (c : V → TwoColor) : Prop :=
  ∀ u ∈ e, ∀ v ∈ e, c u = c v

private def monochromaticOnSubtype {V : Type u} [DecidableEq V] (e : Finset V)
    (c : {v // v ∈ e} → TwoColor) : Prop := ∀ u v, c u = c v

private theorem monochromaticOnSubtype_card {V : Type u} [Fintype V] [DecidableEq V]
    (e : Finset V) (he : e.Nonempty)
    [Fintype {c : {v // v ∈ e} → TwoColor // monochromaticOnSubtype e c}] :
    Fintype.card {c : {v // v ∈ e} → TwoColor // monochromaticOnSubtype e c} = 2 := by
  classical
  obtain ⟨v, hv⟩ := he
  let eColor : {c : {v // v ∈ e} → TwoColor // monochromaticOnSubtype e c} ≃ TwoColor := {
    toFun := fun c => c.1 ⟨v, hv⟩
    invFun := fun b => ⟨fun _ => b, by intro u w; rfl⟩
    left_inv := by
      intro c
      apply Subtype.ext
      funext w
      exact (c.2 w ⟨v, hv⟩).symm
    right_inv := by intro b; rfl
  }
  rw [Fintype.card_congr eColor]
  calc
    Fintype.card TwoColor = Fintype.card Bool := (Fintype.card_congr twoColorEquivBool).symm
    _ = 2 := by simp

private theorem coloringProbability_monochromatic {V : Type u} [Fintype V] [DecidableEq V]
    (e : Finset V) (he : e.Nonempty) :
    probability coloringProbability (monochromaticOn e) = (2 : ℝ) / (2 : ℝ) ^ e.card := by
  classical
  let S := coloringSplitEquiv e
  let Left := {v // v ∈ e}
  let Right := {v // v ∉ e}
  let P : FiniteProbabilitySpace (V → TwoColor) := coloringProbability
  have hprob := uniform_probability_eq_card_div_card P (by intro c; rfl) (monochromaticOn e)
  have hsplit : Fintype.card {c // monochromaticOn e c} =
      Fintype.card {c : Left → TwoColor // monochromaticOnSubtype e c} *
        Fintype.card (Right → TwoColor) := by
    calc
      Fintype.card {c // monochromaticOn e c} =
          Fintype.card {c : Left → TwoColor // monochromaticOnSubtype e c} *
            Fintype.card {b : Right → TwoColor // True} := by
        apply card_subtype_split S (monochromaticOn e) (monochromaticOnSubtype e)
          (fun _ : Right → TwoColor => True)
        intro c
        constructor
        · intro h
          constructor
          · intro u v
            exact h u.1 u.2 v.1 v.2
          · trivial
        · rintro ⟨h, _⟩ u hu v hv
          exact h ⟨u, hu⟩ ⟨v, hv⟩
      _ = _ := by simp
  have hspace : Fintype.card (V → TwoColor) =
      Fintype.card (Left → TwoColor) * Fintype.card (Right → TwoColor) := by
    calc
      Fintype.card (V → TwoColor) = Fintype.card ((Left → TwoColor) × (Right → TwoColor)) :=
        Fintype.card_congr S
      _ = _ := by simp
  have htwo : Fintype.card TwoColor = 2 := by
    calc
      Fintype.card TwoColor = Fintype.card Bool := (Fintype.card_congr twoColorEquivBool).symm
      _ = 2 := by simp
  have hleft : Fintype.card (Left → TwoColor) = 2 ^ e.card := by
    simp [Left, htwo]
  have hmono : Fintype.card {c : Left → TwoColor // monochromaticOnSubtype e c} = 2 :=
    monochromaticOnSubtype_card e he
  rw [hprob, hsplit, hspace, hleft, hmono]
  have hright : (0 : ℝ) < (Fintype.card (Right → TwoColor) : ℝ) := by positivity
  push_cast
  field_simp [ne_of_gt hright]

private theorem probability_split_factor {V : Type u} [Fintype V] [DecidableEq V]
    (e : Finset V) (E : Event (V → TwoColor))
    (P : ({v // v ∈ e} → TwoColor) → Prop)
    (Q : ({v // v ∉ e} → TwoColor) → Prop)
    (h : ∀ c, E c ↔ P (coloringSplitEquiv e c).1 ∧ Q (coloringSplitEquiv e c).2) :
    probability coloringProbability E =
      probability coloringProbability (fun c => P (coloringSplitEquiv e c).1) *
        probability coloringProbability (fun c => Q (coloringSplitEquiv e c).2) := by
  classical
  let S := coloringSplitEquiv e
  let Left := {v // v ∈ e}
  let Right := {v // v ∉ e}
  let leftEvent : Event (V → TwoColor) := fun c => P (S c).1
  let rightEvent : Event (V → TwoColor) := fun c => Q (S c).2
  have hEcard : Fintype.card {c // E c} = Fintype.card {a // P a} * Fintype.card {b // Q b} :=
    card_subtype_split S E P Q h
  have hLeftCard : Fintype.card {c // leftEvent c} =
      Fintype.card {a // P a} * Fintype.card (Right → TwoColor) := by
    calc
      Fintype.card {c // leftEvent c} =
          Fintype.card {a // P a} * Fintype.card {b : Right → TwoColor // True} := by
        apply card_subtype_split S leftEvent P (fun _ : Right → TwoColor => True)
        intro c
        simp [leftEvent]
      _ = _ := by simp
  have hRightCard : Fintype.card {c // rightEvent c} =
      Fintype.card (Left → TwoColor) * Fintype.card {b // Q b} := by
    calc
      Fintype.card {c // rightEvent c} =
          Fintype.card {a : Left → TwoColor // True} * Fintype.card {b // Q b} := by
        apply card_subtype_split S rightEvent (fun _ : Left → TwoColor => True) Q
        intro c
        simp [rightEvent]
      _ = _ := by simp
  have hSpaceCard : Fintype.card (V → TwoColor) =
      Fintype.card (Left → TwoColor) * Fintype.card (Right → TwoColor) := by
    calc
      Fintype.card (V → TwoColor) =
          Fintype.card ((Left → TwoColor) × (Right → TwoColor)) := Fintype.card_congr S
      _ = _ := by simp
  have hunif (c : V → TwoColor) :
      coloringProbability.weight c = 1 / (Fintype.card (V → TwoColor) : ℝ) := rfl
  have hEprob := uniform_probability_eq_card_div_card coloringProbability hunif E
  have hLeftprob := uniform_probability_eq_card_div_card coloringProbability hunif leftEvent
  have hRightprob := uniform_probability_eq_card_div_card coloringProbability hunif rightEvent
  rw [hEprob, hLeftprob, hRightprob, hEcard, hLeftCard, hRightCard, hSpaceCard]
  have hLeftPos : (0 : ℝ) < (Fintype.card (Left → TwoColor) : ℝ) := by positivity
  have hRightPos : (0 : ℝ) < (Fintype.card (Right → TwoColor) : ℝ) := by positivity
  push_cast
  field_simp [ne_of_gt hLeftPos, ne_of_gt hRightPos]


/-- A finite hypergraph is a finite family of nonempty subsets of a finite vertex
set. -/
@[book_ref "dm-p-def-hypergraph"]
structure FiniteHypergraph (V : Type u) [Fintype V] where
  edges : Finset (Finset V)
  edges_nonempty : ∀ e ∈ edges, e.Nonempty

/-- The overlap graph has one vertex for each hyperedge and joins distinct edges that intersect. -/
def FiniteHypergraph.overlapGraph {V : Type u} [Fintype V] [DecidableEq V]
    (H : FiniteHypergraph V) : SimpleGraph {e // e ∈ H.edges} where
  Adj e f := e.1 ≠ f.1 ∧ ¬ Disjoint e.1 f.1
  symm := {
    symm := by
      intro e f h
      exact ⟨h.1.symm, fun hdisj => h.2 hdisj.symm⟩
  }
  loopless := {
    irrefl := by
      intro e h
      exact h.1 rfl
  }

private def extendColoringFromOutside {V : Type u} [DecidableEq V] (e : Finset V)
    (q : {v // v ∉ e} → TwoColor) : V → TwoColor :=
  fun v => if h : v ∈ e then TwoColor.red else q ⟨v, h⟩
private theorem hypergraphColoring_dependency {V : Type u} [Fintype V] [DecidableEq V]
    (H : FiniteHypergraph V) :
    IsDependencyGraph coloringProbability
      (fun i : {e // e ∈ H.edges} => monochromaticOn i.1) H.overlapGraph := by
  classical
  let EdgeIndex := {e // e ∈ H.edges}
  let A : EdgeIndex → Event (V → TwoColor) := fun i c => monochromaticOn i.1 c
  let G := H.overlapGraph
  change IsDependencyGraph coloringProbability A G
  unfold IsDependencyGraph
  intro i ε
  let e := i.1
  let S := coloringSplitEquiv e
  let Left := {v // v ∈ e}
  let Right := {v // v ∉ e}
  let atom : Event (V → TwoColor) := fun c =>
    ∀ j, if ε j then A j.1 c else ¬ A j.1 c
  let event : Event (V → TwoColor) := fun c => A i c ∧ atom c
  let Pleft : (Left → TwoColor) → Prop := monochromaticOnSubtype e
  let Qright : (Right → TwoColor) → Prop := fun q =>
    ∀ j, if ε j then monochromaticOn j.1 (extendColoringFromOutside e q)
      else ¬ monochromaticOn j.1 (extendColoringFromOutside e q)
  have hleft (c : V → TwoColor) : A i c ↔ Pleft (S c).1 := by
    constructor
    · intro h u v
      exact h u.1 u.2 v.1 v.2
    · intro h u hu v hv
      exact h ⟨u, hu⟩ ⟨v, hv⟩
  have hatom (c : V → TwoColor) : atom c ↔ Qright (S c).2 := by
    dsimp [atom, Qright, A]
    have hmono (j : {j : EdgeIndex // j ≠ i ∧ ¬ G.Adj i j}) :
        monochromaticOn j.1 c ↔
          monochromaticOn j.1 (extendColoringFromOutside e (S c).2) := by
      have hne : i.1 ≠ j.1 := by
        intro heq
        exact j.property.1 (Subtype.ext heq.symm)
      have hdisj : Disjoint e j.1 := by
        by_contra hndisj
        apply j.property.2
        change i.1 ≠ j.1 ∧ ¬ Disjoint i.1 j.1
        exact ⟨hne, hndisj⟩
      have hcolor (x : V) (hx : x ∉ e) :
          extendColoringFromOutside e (S c).2 x = c x := by
        simp [extendColoringFromOutside, hx, S, coloringSplitEquiv]
      unfold monochromaticOn
      constructor
      · intro hm u hu v hv
        have huout : u ∉ e := (Finset.disjoint_left.mp hdisj.symm) hu
        have hvout : v ∉ e := (Finset.disjoint_left.mp hdisj.symm) hv
        calc
          extendColoringFromOutside e (S c).2 u = c u := hcolor u huout
          _ = c v := hm u hu v hv
          _ = extendColoringFromOutside e (S c).2 v := (hcolor v hvout).symm
      · intro hm u hu v hv
        have huout : u ∉ e := (Finset.disjoint_left.mp hdisj.symm) hu
        have hvout : v ∉ e := (Finset.disjoint_left.mp hdisj.symm) hv
        calc
          c u = extendColoringFromOutside e (S c).2 u := (hcolor u huout).symm
          _ = extendColoringFromOutside e (S c).2 v := hm u hu v hv
          _ = c v := hcolor v hvout
    constructor
    · intro h j
      by_cases hε : ε j
      · simpa [hε, hmono j] using h j
      · simpa [hε, hmono j] using h j
    · intro h j
      by_cases hε : ε j
      · simpa [hε, hmono j] using h j
      · simpa [hε, hmono j] using h j
  have hfactor (c : V → TwoColor) :
      event c ↔ Pleft (S c).1 ∧ Qright (S c).2 := by
    dsimp [event]
    constructor
    · rintro ⟨hi, hrest⟩
      exact ⟨(hleft c).mp hi, (hatom c).mp hrest⟩
    · rintro ⟨hi, hrest⟩
      exact ⟨(hleft c).mpr hi, (hatom c).mpr hrest⟩
  have hfactorProb := probability_split_factor e event Pleft Qright hfactor
  have hleftEvent : (fun c => Pleft (S c).1) = A i := by
    funext c
    exact propext (hleft c).symm
  have hatomEvent : (fun c => Qright (S c).2) = atom := by
    funext c
    exact propext (hatom c).symm
  calc
    probability coloringProbability (fun c => A i c ∧ atom c) =
        probability coloringProbability event := rfl
    _ = probability coloringProbability (fun c => Pleft (S c).1) *
          probability coloringProbability (fun c => Qright (S c).2) := hfactorProb
    _ = probability coloringProbability (A i) * probability coloringProbability atom := by
          rw [hleftEvent, hatomEvent]


/-- A proper red-blue coloring gives two distinct colors in every hyperedge. -/
@[book_ref "dm-p-def-hypergraph"]
def IsProperTwoColoring {V : Type u} [Fintype V] (H : FiniteHypergraph V)
    (c : V → TwoColor) : Prop :=
  ∀ e ∈ H.edges, ∃ u ∈ e, ∃ v ∈ e, c u ≠ c v

/-- If every edge has at least `k` vertices and its overlap graph has maximum degree at most `D`,
then the symmetric Local Lemma criterion guarantees a proper red-blue coloring.  The hypothesis
`2 / 2^k ≤ 1 / (exp 1 * (D + 1))` is the exact finite-exponent form of the textbook
condition `2^(1-k) ≤ 1 / (e (D+1))`. -/
@[book_ref "dm-p-thm-hypergraph-color"]
theorem hypergraph_two_coloring_criterion {V : Type u} [Fintype V] [DecidableEq V]
    (H : FiniteHypergraph V) [DecidableRel H.overlapGraph.Adj] (k D : ℕ) (_hk : 1 ≤ k)
    (hsize : ∀ e ∈ H.edges, k ≤ e.card)
    (hdegree : H.overlapGraph.maxDegree ≤ D)
    (hcriterion : (2 : ℝ) / (2 : ℝ) ^ k ≤
      1 / (Real.exp 1 * ((D : ℝ) + 1))) :
    ∃ c : V → TwoColor, IsProperTwoColoring H c := by
  classical
  let Index := {e // e ∈ H.edges}
  let A : Index → Event (V → TwoColor) := fun i c => monochromaticOn i.1 c
  let G := H.overlapGraph
  have hdep : IsDependencyGraph coloringProbability A G := by
    exact hypergraphColoring_dependency H
  let p : ℝ := (2 : ℝ) / (2 : ℝ) ^ k
  have hprob : ∀ i, probability coloringProbability (A i) ≤ p := by
    intro i
    have hki : k ≤ i.1.card := hsize i.1 i.2
    have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ i.1.card :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hki
    have hratio : (2 : ℝ) / (2 : ℝ) ^ i.1.card ≤ (2 : ℝ) / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
    calc
      probability coloringProbability (A i) = (2 : ℝ) / (2 : ℝ) ^ i.1.card := by
        simpa [A] using coloringProbability_monochromatic i.1 (H.edges_nonempty i.1 i.2)
      _ ≤ p := by simpa [p] using hratio
  have hp : p ≤ 1 / (Real.exp 1 * ((D : ℝ) + 1)) := by
    simpa [p] using hcriterion
  have havoid : 0 < probability coloringProbability (avoidsEvents A Finset.univ) :=
    symmetric_lovasz_local_lemma coloringProbability A G hdep D p hdegree hprob hp
  obtain ⟨c, hc⟩ := exists_of_positive_probability coloringProbability
    (avoidsEvents A Finset.univ) havoid
  refine ⟨c, ?_⟩
  intro e he
  let i : Index := ⟨e, he⟩
  have hnotmono : ¬ monochromaticOn e c := by
    simpa [A, i] using hc i (Finset.mem_univ i)
  by_contra hbad
  apply hnotmono
  intro u hu v hv
  by_contra hne
  exact hbad ⟨u, hu, v, hv, hne⟩


/-- Every nonempty finite simple graph has an independent set whose size is at least
the number of vertices divided by one plus the maximum degree.  The proof takes a
maximum-cardinality independent set and counts its closed neighborhoods. -/
@[book_ref "dm-p-thm-independent"]
theorem exists_independent_set_of_maxDegree {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ s : Finset V,
      (∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v) ∧
        (Fintype.card V : ℝ) / ((G.maxDegree : ℝ) + 1) ≤ (s.card : ℝ) := by
  classical
  let independent : Finset V → Prop := fun s =>
    ∀ u ∈ s, ∀ v ∈ s, ¬ G.Adj u v
  let candidates : Finset (Finset V) := Finset.univ.filter independent
  have hcandidates : candidates.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [candidates, independent]
  obtain ⟨s, hs, hsmax⟩ := Finset.exists_max_image candidates Finset.card hcandidates
  have hsind : independent s := (Finset.mem_filter.mp hs).2
  have hmaximal : ∀ v, v ∉ s → ∃ u ∈ s, G.Adj u v := by
    intro v hv
    by_contra h
    push Not at h
    have hinsert : independent (insert v s) := by
      intro a ha b hb hab
      simp only [Finset.mem_insert] at ha hb
      rcases ha with ha | ha'
      · subst a
        rcases hb with hb | hb'
        · subst b
          exact G.loopless.irrefl _ hab
        · exact h b hb' ((G.adj_comm v b).mp hab)
      · rcases hb with hb | hb'
        · subst b
          exact h a ha' hab
        · exact hsind a ha' b hb' hab
    have hinsertmem : insert v s ∈ candidates := by
      simp [candidates, hinsert]
    have hcard := hsmax (insert v s) hinsertmem
    have hcard' : (insert v s).card = s.card + 1 := Finset.card_insert_of_notMem hv
    omega
  let closedNeighborhood : V → Finset V := fun v => insert v (G.neighborFinset v)
  have hcover : (Finset.univ : Finset V) ⊆ s.biUnion closedNeighborhood := by
    intro v hv
    by_cases hvs : v ∈ s
    · exact Finset.mem_biUnion.mpr ⟨v, hvs, Finset.mem_insert_self v _⟩
    · obtain ⟨u, hu, huv⟩ := hmaximal v hvs
      refine Finset.mem_biUnion.mpr ⟨u, hu, ?_⟩
      simp [closedNeighborhood, SimpleGraph.mem_neighborFinset, huv]
  have hcard : Fintype.card V ≤ s.card * (G.maxDegree + 1) := by
    have hcoverCard := Finset.card_le_card hcover
    have hunion := Finset.card_biUnion_le (s := s) (t := closedNeighborhood)
    have hclosed : ∀ v, (closedNeighborhood v).card ≤ G.maxDegree + 1 := by
      intro v
      have hvnot : v ∉ G.neighborFinset v := by simp
      change (insert v (G.neighborFinset v)).card ≤ G.maxDegree + 1
      rw [Finset.card_insert_of_notMem hvnot,
        SimpleGraph.card_neighborFinset_eq_degree]
      exact Nat.add_le_add_right (G.degree_le_maxDegree v) 1
    have hsum : (∑ v ∈ s, (closedNeighborhood v).card) ≤
        ∑ v ∈ s, (G.maxDegree + 1) :=
      Finset.sum_le_sum (fun v hv => hclosed v)
    calc
      Fintype.card V = (Finset.univ : Finset V).card := by simp
      _ ≤ (s.biUnion closedNeighborhood).card := hcoverCard
      _ ≤ ∑ v ∈ s, (closedNeighborhood v).card := hunion
      _ ≤ ∑ _v ∈ s, (G.maxDegree + 1) := hsum
      _ = s.card * (G.maxDegree + 1) := by simp
  refine ⟨s, hsind, ?_⟩
  have hcardReal : (Fintype.card V : ℝ) ≤
      (s.card : ℝ) * ((G.maxDegree : ℝ) + 1) := by exact_mod_cast hcard
  rw [div_le_iff₀ (by positivity : 0 < ((G.maxDegree : ℝ) + 1))]
  nlinarith

end DiscreteMathematics.ProbabilisticCombinatorics

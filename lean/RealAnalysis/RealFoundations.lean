module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.UniformSpace.Real
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib
public meta import WebMeta



@[expose]
public section

/-!
# Foundations of real analysis

Checked companions for introductory real analysis. These statements make the basic relationships
between convergence, Cauchy sequences, completeness, and compactness explicit. The convergence-to-
Cauchy result displays the epsilon/2 and triangle-inequality argument; limit uniqueness,
completeness of the reals, and compact-domain uniform continuity invoke general mathlib results.
-/

namespace RealAnalysis.RealFoundations

open scoped Topology

/-! ## Convergence and Cauchy sequences -/

-- BEGIN: ra-sequences
/-- In a metric space, every convergent sequence is Cauchy. The proof uses convergence with
radius `ε / 2` and then the triangle inequality to bound the distance between two late terms. -/
@[book_ref "ra-u01-thm-conv-cauchy"]
theorem convergent_sequence_is_cauchy {X : Type*} [MetricSpace X]
    (u : ℕ → X) {x : X} (h : Filter.Tendsto u Filter.atTop (𝓝 x)) : CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hhalf : ∀ᶠ n in Filter.atTop, dist (u n) x < ε / 2 :=
    (Metric.tendsto_nhds.mp h) (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hhalf
  refine ⟨N, fun m hm n hn => ?_⟩
  calc
    dist (u m) (u n) ≤ dist (u m) x + dist x (u n) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hN m hm) (by simpa [dist_comm] using hN n hn)
    _ = ε := by ring

/-- A sequence in a metric space has at most one limit. This follows from uniqueness of limits
in a Hausdorff space, since every metric space is Hausdorff. -/
theorem limit_unique {X : Type*} [MetricSpace X] (u : ℕ → X) {x y : X}
    (hx : Filter.Tendsto u Filter.atTop (𝓝 x)) (hy : Filter.Tendsto u Filter.atTop (𝓝 y)) : x = y := by
  exact tendsto_nhds_unique hx hy
-- END: ra-sequences

/-! ## Completeness of the real numbers -/

-- BEGIN: ra-completeness
/-- Every Cauchy sequence of real numbers converges. The real numbers carry mathlib's
`CompleteSpace ℝ` instance, so this is the complete-space Cauchy convergence theorem specialized
to `ℝ`. -/
theorem cauchy_real_sequence_converges (u : ℕ → ℝ) (h : CauchySeq u) :
    ∃ x : ℝ, Filter.Tendsto u Filter.atTop (𝓝 x) := by
  exact cauchySeq_tendsto_of_complete h
-- END: ra-completeness

/-! ## Uniform continuity on compact spaces -/

-- BEGIN: ra-uniform-continuity
/-- A continuous real-valued function on a compact metric space is uniformly continuous. This is
mathlib's compact-domain uniform continuity theorem. -/
theorem continuous_real_uniformContinuous_on_compact {X : Type*} [MetricSpace X]
    [CompactSpace X] (f : X → ℝ) (hf : Continuous f) : UniformContinuous f := by
  exact CompactSpace.uniformContinuous_of_continuous hf
-- END: ra-uniform-continuity

end RealAnalysis.RealFoundations



@[expose] public section

namespace RealAnalysis.RealFoundations

open Filter
open scoped Topology

/-- The two defining clauses for a real supremum. -/
@[book_ref "ra-u01-def-complete"]
def IsRealLeastUpperBound (A : Set ℝ) (s : ℝ) : Prop :=
  (∀ a ∈ A, a ≤ s) ∧ ∀ t, t < s → ∃ a ∈ A, t < a

/-- Every nonempty, bounded-above subset of the reals has a least upper bound. -/
@[book_ref "ra-u01-def-complete"]
def RealOrderComplete : Prop :=
  ∀ A : Set ℝ, A.Nonempty → BddAbove A → ∃ s : ℝ, IsRealLeastUpperBound A s

theorem real_order_complete : RealOrderComplete := by
  intro A hne hb
  refine ⟨sSup A, ?_⟩
  constructor
  · intro a ha
    exact le_csSup hb ha
  · intro t ht
    by_contra hnone
    have ht_upper : ∀ a ∈ A, a ≤ t := by
      intro a ha
      by_contra hnot
      exact hnone ⟨a, ha, lt_of_not_ge hnot⟩
    have hs : sSup A ≤ t := csSup_le hne ht_upper
    exact (not_le_of_gt ht) hs

theorem real_least_upper_bound_unique {A : Set ℝ} {s t : ℝ}
    (hs : IsRealLeastUpperBound A s) (ht : IsRealLeastUpperBound A t) : s = t := by
  apply le_antisymm
  · by_contra hst
    obtain ⟨a, ha, hsa⟩ := hs.2 t (lt_of_not_ge hst)
    exact (not_lt_of_ge (ht.1 a ha)) hsa
  · by_contra hts
    obtain ⟨a, ha, hta⟩ := ht.2 s (lt_of_not_ge hts)
    exact (not_lt_of_ge (hs.1 a ha)) hta

theorem half_open_unit_interval_has_supremum :
    IsRealLeastUpperBound (Set.Ico (0 : ℝ) 1) 1 ∧ 1 ∉ Set.Ico (0 : ℝ) 1 := by
  constructor
  · constructor
    · intro a ha
      exact ha.2.le
    · intro t ht
      rcases lt_or_ge t 0 with ht0 | ht0
      · exact ⟨0, ⟨le_rfl, by norm_num⟩, ht0⟩
      · refine ⟨(t + 1) / 2, ⟨?_, ?_⟩, ?_⟩
        · linarith
        · linarith
        · linarith
  · simp

def rationalLowerSqrtTwo : Set ℚ := {q | 0 < q ∧ (q : ℝ) ^ 2 < 2}

def rationalLowerSqrtTwoReal : Set ℝ := {x | ∃ q ∈ rationalLowerSqrtTwo, (q : ℝ) = x}

theorem sqrt_two_is_lub_of_rational_cut :
    IsRealLeastUpperBound rationalLowerSqrtTwoReal (Real.sqrt 2) := by
  constructor
  · rintro x ⟨q, hq, rfl⟩
    have hqpos : 0 ≤ (q : ℝ) := by exact_mod_cast hq.1.le
    have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrtpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    have hqle : (q : ℝ) ≤ Real.sqrt 2 := by nlinarith [hq.2]
    exact hqle
  · intro t ht
    have hzero : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hmax : max t 0 < Real.sqrt 2 := max_lt_iff.mpr ⟨ht, hzero⟩
    obtain ⟨q, hqleft, hqright⟩ := exists_rat_btwn hmax
    have hqpos : 0 < (q : ℝ) := lt_of_le_of_lt (le_max_right t 0) hqleft
    have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hqsq : (q : ℝ) ^ 2 < 2 := by nlinarith
    have hqpos' : 0 < q := by exact_mod_cast hqpos
    refine ⟨(q : ℝ), ⟨q, ⟨hqpos', hqsq⟩, rfl⟩, ?_⟩
    exact (le_max_left t 0).trans_lt hqleft

@[book_ref "ra-u01-ex-supremum"]
theorem supremum_examples_inside_and_outside :
    (IsRealLeastUpperBound (Set.Ico (0 : ℝ) 1) 1 ∧ 1 ∉ Set.Ico (0 : ℝ) 1) ∧
      (rationalLowerSqrtTwo.Nonempty ∧ BddAbove rationalLowerSqrtTwo ∧
        IsRealLeastUpperBound rationalLowerSqrtTwoReal (Real.sqrt 2) ∧
        ¬ ∃ q : ℚ, IsLUB rationalLowerSqrtTwo q) := by
  refine ⟨half_open_unit_interval_has_supremum, ?_⟩
  refine ⟨?_, ?_, sqrt_two_is_lub_of_rational_cut, ?_⟩
  · exact ⟨1, by norm_num [rationalLowerSqrtTwo]⟩
  · refine ⟨2, ?_⟩
    intro q hq
    have hqpos : 0 ≤ (q : ℝ) := by exact_mod_cast hq.1.le
    have hq_lt : (q : ℝ) < 2 := by nlinarith [hq.2]
    exact_mod_cast hq_lt.le
  · intro hq
    rcases hq with ⟨q, hq⟩
    have hcast : IsRealLeastUpperBound rationalLowerSqrtTwoReal (q : ℝ) := by
      constructor
      · rintro x ⟨r, hr, rfl⟩
        exact_mod_cast hq.1 hr
      · intro t ht
        obtain ⟨p, htp, hpq⟩ := exists_rat_btwn ht
        have hp_not_upper : p ∉ upperBounds rationalLowerSqrtTwo := by
          intro hp
          have hqp : q ≤ p := hq.2 hp
          have hqp' : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hqp
          exact (not_le_of_gt hpq) hqp'
        have hex : ∃ r ∈ rationalLowerSqrtTwo, p < r := by
          by_contra hn
          apply hp_not_upper
          intro r hr
          by_contra hnot
          exact hn ⟨r, hr, lt_of_not_ge hnot⟩
        rcases hex with ⟨r, hr, hpr⟩
        refine ⟨(r : ℝ), ⟨r, hr, rfl⟩, ?_⟩
        exact htp.trans (by exact_mod_cast hpr)
    have hqeq : (q : ℝ) = Real.sqrt 2 :=
      real_least_upper_bound_unique hcast sqrt_two_is_lub_of_rational_cut
    have hirr : Irrational (Real.sqrt 2) := by simpa using irrational_sqrt_two
    exact hirr ⟨q, hqeq⟩

@[book_ref "ra-u01-lem-archimedean"]
theorem archimedean_property_and_rational_density :
    (∀ x : ℝ, ∃ n : ℕ, x < n) ∧ ∀ a b : ℝ, a < b → ∃ q : ℚ, a < q ∧ (q : ℝ) < b := by
  constructor
  · intro x
    exact exists_nat_gt x
  · intro a b hab
    exact exists_rat_btwn hab

@[book_ref "ra-u01-thm-monotone"]
theorem monotone_real_sequence_converges (u : ℕ → ℝ) :
    (Monotone u → BddAbove (Set.range u) → Tendsto u atTop (𝓝 (sSup (Set.range u)))) ∧
    (Antitone u → BddBelow (Set.range u) → Tendsto u atTop (𝓝 (sInf (Set.range u)))) := by
  constructor
  · intro hu hb
    exact tendsto_atTop_ciSup hu hb
  · intro hu hb
    exact tendsto_atTop_ciInf hu hb

@[book_ref "ra-u01-def-cauchy"]
def MetricSequenceConverges {X : Type*} [PseudoMetricSpace X] (u : ℕ → X) (x : X) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (u n) x < ε

@[book_ref "ra-u01-def-cauchy"]
def MetricSequenceIsCauchy {X : Type*} [PseudoMetricSpace X] (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < ε

@[book_ref "ra-u01-def-cauchy"]
def MetricSpaceIsComplete (X : Type*) [MetricSpace X] : Prop :=
  ∀ u : ℕ → X, CauchySeq u → ∃ x : X, Tendsto u atTop (𝓝 x)

@[book_ref "ra-u01-ex-cauchy-vs-adjacent"]
theorem adjacent_difference_example :
    let reciprocal : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    let harmonic : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) : ℝ)
    Tendsto reciprocal atTop (𝓝 0) ∧ CauchySeq reciprocal ∧
      (∀ n, harmonic (n + 1) - harmonic n = 1 / ((n : ℝ) + 1)) ∧
      Tendsto harmonic atTop atTop ∧ ¬ CauchySeq harmonic := by
  dsimp
  have hrec : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hharm : Tendsto
      (fun n : ℕ => ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) : ℝ)) atTop atTop := by
    simpa using Real.tendsto_sum_range_one_div_nat_succ_atTop
  refine ⟨hrec, hrec.cauchySeq, ?_, hharm, ?_⟩
  · intro n
    simp [Finset.sum_range_succ, add_comm, add_assoc, sub_eq_add_neg]
  · intro hc
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hc
    have hlarge : ∀ᶠ n : ℕ in atTop, l + 1 <
        (∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) : ℝ)) :=
      hharm.eventually (Ioi_mem_atTop (l + 1))
    have hnear : ∀ᶠ n : ℕ in atTop, dist
        (∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) : ℝ)) l < 1 :=
      (Metric.tendsto_nhds.mp hl) 1 zero_lt_one
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlarge.and hnear)
    have hN' := hN N le_rfl
    have hdist : |(∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) : ℝ)) - l| < 1 := by
      simpa [Real.dist_eq] using hN'.2
    have hsum_lt :
        (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1) : ℝ)) - l < 1 :=
      (abs_lt.mp hdist).2
    linarith



@[book_ref "ra-u01-thm-cauchy-criterion"]
theorem real_cauchy_criterion (u : ℕ → ℝ) :
    CauchySeq u ↔ ∃ x : ℝ, Tendsto u atTop (𝓝 x) := by
  constructor
  · intro h
    exact cauchySeq_tendsto_of_complete h
  · rintro ⟨x, hx⟩
    exact hx.cauchySeq

@[book_ref "ra-u01-thm-limit-unique-squeeze"]
theorem limit_unique_and_squeeze_real :
    (∀ {X : Type*} [MetricSpace X] (u : ℕ → X) {x y : X},
      Tendsto u atTop (𝓝 x) → Tendsto u atTop (𝓝 y) → x = y) ∧
    (∀ (x y z : ℕ → ℝ) (L : ℝ),
      (∀ᶠ n : ℕ in atTop, x n ≤ y n) → (∀ᶠ n : ℕ in atTop, y n ≤ z n) →
      Tendsto x atTop (𝓝 L) → Tendsto z atTop (𝓝 L) → Tendsto y atTop (𝓝 L)) := by
  constructor
  · intro X _ u x y hx hy
    exact tendsto_nhds_unique hx hy
  · intro x y z L hxy hyz hx hz
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hx hz hxy hyz

@[book_ref "ra-u01-def-limsup"]
noncomputable def RealSequenceLimsup (u : ℕ → ℝ) : EReal :=
  Filter.limsup (fun n => (u n : EReal)) atTop

@[book_ref "ra-u01-def-limsup"]
noncomputable def RealSequenceLiminf (u : ℕ → ℝ) : EReal :=
  Filter.liminf (fun n => (u n : EReal)) atTop

@[book_ref "ra-u01-def-series"]
def RealSeriesConverges (a : ℕ → ℝ) : Prop := ∃ s : ℝ, HasSum a s

@[book_ref "ra-u01-def-series"]
def RealSeriesConvergesAbsolutely (a : ℕ → ℝ) : Prop :=
  RealSeriesConverges (fun n => |a n|)

@[book_ref "ra-u01-thm-absolute"]
theorem absolute_convergence_implies_convergence {a : ℕ → ℝ}
    (h : RealSeriesConvergesAbsolutely a) : RealSeriesConverges a := by
  rcases h with ⟨s, hs⟩
  have habs : Summable (fun n => |a n|) := hs.summable
  have hsum : Summable a := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs] using habs
  exact ⟨_, hsum.hasSum⟩

@[book_ref "ra-u01-ex-geometric"]
theorem geometric_and_harmonic_series_example :
    (∀ r : ℝ, |r| < 1 → HasSum (fun n : ℕ => r ^ n) (1 - r)⁻¹) ∧
    (∀ r : ℝ, 1 ≤ |r| → ¬ Summable (fun n : ℕ => r ^ n)) ∧
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) : ℝ)) atTop atTop ∧
    (∀ a : ℕ → ℝ, ∀ s : ℝ, HasSum a s → Tendsto a atTop (𝓝 0)) := by
  constructor
  · intro r hr
    exact hasSum_geometric_of_abs_lt_one hr
  constructor
  · intro r hr hs
    have hnorm : ‖r‖ < 1 := (summable_geometric_iff_norm_lt_one).1 hs
    have hnorm_abs : 1 ≤ ‖r‖ := by simpa [Real.norm_eq_abs] using hr
    exact (not_lt_of_ge hnorm_abs) hnorm
  constructor
  · simpa using Real.tendsto_sum_range_one_div_nat_succ_atTop
  · intro a s hs
    exact hs.summable.tendsto_atTop_zero

@[book_ref "ra-u01-ex-nested"]
theorem nested_closed_intervals_unique_point (a b : ℕ → ℝ)
    (hnonempty : ∀ n, a n ≤ b n)
    (hnested : ∀ n, Set.Icc (a (n + 1)) (b (n + 1)) ⊆ Set.Icc (a n) (b n))
    (hwidth : Tendsto (fun n => b n - a n) atTop (𝓝 0)) :
    ∃! x : ℝ, ∀ n, x ∈ Set.Icc (a n) (b n) := by
  have hendpoint : ∀ n, a n ≤ a (n + 1) ∧ b (n + 1) ≤ b n := by
    intro n
    have ha := hnested n (show a (n + 1) ∈ Set.Icc (a (n + 1)) (b (n + 1)) from
      ⟨le_rfl, hnonempty (n + 1)⟩)
    have hb := hnested n (show b (n + 1) ∈ Set.Icc (a (n + 1)) (b (n + 1)) from
      ⟨hnonempty (n + 1), le_rfl⟩)
    exact ⟨ha.1, hb.2⟩
  have hmono : Monotone a := monotone_nat_of_le_succ fun n => (hendpoint n).1
  have hsubset : ∀ k n, k ≤ n → Set.Icc (a n) (b n) ⊆ Set.Icc (a k) (b k) := by
    intro k n hkn
    induction hkn with
    | refl => intro x hx; exact hx
    | @step n _ ih => intro x hx; exact ih (hnested n hx)
  have hupper : ∀ k n, a n ≤ b k := by
    intro k n
    by_cases hkn : k ≤ n
    · have hx := hsubset k n hkn (show a n ∈ Set.Icc (a n) (b n) from
        ⟨le_rfl, hnonempty n⟩)
      exact hx.2
    · have hnk : n ≤ k := Nat.le_of_lt (Nat.lt_of_not_ge hkn)
      exact (hmono hnk).trans (hnonempty k)
  let x := sSup (Set.range a)
  have hbdd (k : ℕ) : BddAbove (Set.range a) := ⟨b k, by
    rintro y ⟨n, rfl⟩
    exact hupper k n⟩
  have hx_mem (k : ℕ) : x ∈ Set.Icc (a k) (b k) := by
    constructor
    · exact le_csSup (hbdd k) ⟨k, rfl⟩
    · exact csSup_le (Set.range_nonempty a) (by rintro y ⟨n, rfl⟩; exact hupper k n)
  refine ⟨x, hx_mem, ?_⟩
  intro y hy
  by_contra hxy
  have hne : x ≠ y := fun h => hxy h.symm
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hev := (tendsto_order.1 hwidth).2 |x - y| hpos
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hgap : b N - a N < |x - y| := hN N le_rfl
  have hbound : |x - y| ≤ b N - a N := by
    rcases hx_mem N with ⟨hax, hxb⟩
    rcases hy N with ⟨hay, hyb⟩
    apply abs_le.mpr
    constructor <;> linarith
  exact (not_lt_of_ge hbound) hgap

noncomputable def rationalApproximation (x : ℝ) (n : ℕ) : ℚ :=
  Classical.choose (exists_rat_btwn (show x - 1 / ((n : ℝ) + 1) < x + 1 / ((n : ℝ) + 1) by
    have hpos : 0 < (1 / ((n : ℝ) + 1) : ℝ) := by positivity
    linarith))

theorem rationalApproximation_spec (x : ℝ) (n : ℕ) :
    x - 1 / ((n : ℝ) + 1) < (rationalApproximation x n : ℝ) ∧
      (rationalApproximation x n : ℝ) < x + 1 / ((n : ℝ) + 1) :=
  Classical.choose_spec (exists_rat_btwn (show x - 1 / ((n : ℝ) + 1) < x + 1 / ((n : ℝ) + 1) by
    have hpos : 0 < (1 / ((n : ℝ) + 1) : ℝ) := by positivity
    linarith))

theorem rationalApproximation_tendsto (x : ℝ) :
    Tendsto (fun n => (rationalApproximation x n : ℝ)) atTop (𝓝 x) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < ε :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hε)
  filter_upwards [hsmall] with n hn
  have hb := rationalApproximation_spec x n
  have habs : |(rationalApproximation x n : ℝ) - x| < 1 / ((n : ℝ) + 1) := by
    rw [abs_lt]
    constructor <;> linarith
  rw [Real.dist_eq]
  exact lt_trans habs hn

theorem rationalApproximation_cauchy (x : ℝ) :
    CauchySeq (fun n => rationalApproximation x n) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hhalf : ∀ᶠ n : ℕ in atTop, dist (rationalApproximation x n : ℝ) x < ε / 2 :=
    (Metric.tendsto_nhds.mp (rationalApproximation_tendsto x)) (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hhalf
  refine ⟨N, fun m hm n hn => ?_⟩
  have hreal : dist (rationalApproximation x m : ℝ) (rationalApproximation x n : ℝ) < ε := by
    calc
      dist (rationalApproximation x m : ℝ) (rationalApproximation x n : ℝ) ≤
          dist (rationalApproximation x m : ℝ) x +
            dist x (rationalApproximation x n : ℝ) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 :=
        add_lt_add (hN m hm) (by simpa [dist_comm] using hN n hn)
      _ = ε := by ring
  simpa [Rat.dist_eq] using hreal

theorem rationalApproximation_sqrt_three_has_no_rational_limit :
    ¬ ∃ q : ℚ, Tendsto (fun n => rationalApproximation (Real.sqrt 3) n) atTop (𝓝 q) := by
  rintro ⟨q, hq⟩
  have hcast :
      Tendsto (fun n => (rationalApproximation (Real.sqrt 3) n : ℝ)) atTop (𝓝 (q : ℝ)) :=
    Rat.continuous_coe_real.tendsto q |>.comp hq
  have hlimit := rationalApproximation_tendsto (Real.sqrt 3)
  have hq_eq : (q : ℝ) = Real.sqrt 3 := tendsto_nhds_unique hcast hlimit
  have hirr : Irrational (Real.sqrt 3) := by
    simpa using Nat.prime_three.irrational_sqrt
  exact hirr ⟨q, hq_eq⟩

@[book_ref "ra-u01-ex-sqrt3"]
theorem sqrt_three_has_a_cauchy_rational_approximation_without_rational_limit :
    CauchySeq (fun n => rationalApproximation (Real.sqrt 3) n) ∧
      ¬ ∃ q : ℚ, Tendsto (fun n => rationalApproximation (Real.sqrt 3) n) atTop (𝓝 q) :=
  ⟨rationalApproximation_cauchy _, rationalApproximation_sqrt_three_has_no_rational_limit⟩

@[book_ref "ra-u01-ex-series"]
theorem geometric_plus_square_series_converges {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ => r ^ (n + 1) + 1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hr : ‖r‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hr0] using hr1
  have hgeom : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_norm_lt_one hr
  have hgeom' : Summable (fun n : ℕ => r ^ (n + 1)) := by
    simpa using (summable_nat_add_iff (f := fun n : ℕ => r ^ n) 1).mpr hgeom
  have hsquare : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow).2 (by norm_num)
  have hsquare' : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    simpa using (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr hsquare
  exact hgeom'.add hsquare'

end RealAnalysis.RealFoundations

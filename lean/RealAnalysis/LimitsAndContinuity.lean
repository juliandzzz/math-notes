module

public import Mathlib
public meta import WebMeta



@[expose] public section

/-! # Limits, continuity, and compactness

This chapter records metric-space convergence and the compactness results used in real analysis.
The statements below use Mathlib's open-cover, metric, and uniform-space interfaces directly.
The explicit quadratic contraction example and the closed unit ball of `C[0, 1]` are left
unformalized; their precise analytic gaps are reported with the module delivery.
-/

namespace RealAnalysis.LimitsAndContinuity

open Filter Set Topology

universe u

/-! ## Metric spaces and continuity -/

/-- The open ball of radius `r` about `x` in a metric space. -/
@[book_ref "ra-u02-def-metric"]
def openBall {X : Type*} [MetricSpace X] (x : X) (r : ℝ) : Set X :=
  Metric.ball x r

@[simp] theorem openBall_eq_metric_ball {X : Type*} [MetricSpace X] (x : X) (r : ℝ) :
    openBall x r = Metric.ball x r := rfl

/-- The punctured metric epsilon-delta condition for a limit. -/
@[book_ref "ra-u02-def-limit"]
def MetricLimitAt {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (a : X) (L : Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, 0 < dist x a → dist x a < δ → dist (f x) L < ε

/-- The epsilon-delta condition for continuity at a point of a metric space. -/
@[book_ref "ra-u02-def-limit"]
def MetricContinuousAt {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (a : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, dist x a < δ → dist (f x) (f a) < ε

/-- Continuity on a metric space means continuity at every point. -/
@[book_ref "ra-u02-def-limit"]
def MetricContinuous {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  ∀ a, MetricContinuousAt f a

theorem metricContinuousAt_iff {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (a : X) : MetricContinuousAt f a ↔ ContinuousAt f a := by
  rw [MetricContinuousAt, Metric.continuousAt_iff]

@[book_ref "ra-u02-prop-sequential"]
theorem continuousAt_iff_sequential {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) (a : X) :
    ContinuousAt f a ↔ ∀ u : ℕ → X, Tendsto u atTop (𝓝 a) →
      Tendsto (fun n => f (u n)) atTop (𝓝 (f a)) := by
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  simp [Function.comp_def]

def unitPower (n : ℕ) (x : Set.Icc (0 : ℝ) 1) : ℝ := (x : ℝ) ^ n

noncomputable def unitPowerLimitReal (x : ℝ) : ℝ := if x = 1 then 1 else 0

noncomputable def unitPowerLimit (x : Set.Icc (0 : ℝ) 1) : ℝ :=
  unitPowerLimitReal x

@[book_ref "ra-u02-example-powers"]
theorem pointwise_power_limit_is_discontinuous :
    (∀ n, Continuous (unitPower n)) ∧
      (∀ x, Tendsto (fun n => unitPower n x) atTop (𝓝 (unitPowerLimit x))) ∧
      ¬ Continuous unitPowerLimit := by
  refine ⟨fun n => ?_, ?_, ?_⟩
  · change Continuous (fun x : Set.Icc (0 : ℝ) 1 => (x : ℝ) ^ n)
    fun_prop
  · intro x
    by_cases hx : (x : ℝ) = 1
    · have hx' : x = (⟨1, by constructor <;> norm_num⟩ : Set.Icc (0 : ℝ) 1) := by
        apply Subtype.ext
        exact hx
      subst x
      simp [unitPower, unitPowerLimit, unitPowerLimitReal]
    · have hx0 : 0 ≤ (x : ℝ) := x.property.1
      have hx1 : (x : ℝ) < 1 :=
        lt_of_le_of_ne x.property.2 (by intro heq; exact hx heq)
      have hlim : unitPowerLimit x = 0 := by
        simp [unitPowerLimit, unitPowerLimitReal, hx]
      rw [hlim]
      simpa [unitPower] using tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1
  · intro hcontinuous
    let top : Set.Icc (0 : ℝ) 1 := ⟨1, by constructor <;> norm_num⟩
    have hcontAt : ContinuousAt unitPowerLimit top := hcontinuous.continuousAt
    obtain ⟨δ, hδ, hlocal⟩ :=
      (Metric.continuousAt_iff.mp hcontAt) (1 / 2 : ℝ) (by norm_num)
    let r : ℝ := min (δ / 2) (1 / 2)
    have hr : 0 < r := lt_min (by positivity) (by norm_num)
    have hrδ : r ≤ δ / 2 := min_le_left _ _
    let x : Set.Icc (0 : ℝ) 1 := ⟨1 - r, by constructor <;> nlinarith [hr, min_le_right (δ / 2) (1 / 2)]⟩
    have hdist : dist x top < δ := by
      change dist (x : ℝ) (1 : ℝ) < δ
      rw [Real.dist_eq, abs_of_nonpos (by dsimp [x]; linarith)]
      dsimp [x]
      linarith [hrδ, hδ]
    have hsmall := hlocal hdist
    have hxlt : (x : ℝ) < 1 := by dsimp [x]; linarith [hr]
    have hzero : unitPowerLimit x = 0 := by simp [unitPowerLimit, unitPowerLimitReal, ne_of_lt hxlt]
    have hone : unitPowerLimit top = 1 := by simp [unitPowerLimit, unitPowerLimitReal, top]
    rw [hzero, hone] at hsmall
    norm_num at hsmall

theorem powers_not_uniformly_convergent_on_unit :
    ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x ^ n) unitPowerLimitReal atTop (Set.Icc 0 1) := by
  intro h
  have hcontOn : ContinuousOn unitPowerLimitReal (Set.Icc 0 1) :=
    h.continuousOn (Frequently.of_forall fun n => continuousOn_id.pow n)
  have hcont : Continuous unitPowerLimit := by
    have h := continuousOn_iff_continuous_domRestrict.mp hcontOn
    convert h using 1
    ext x
    rfl
  exact pointwise_power_limit_is_discontinuous.2.2 hcont

@[book_ref "ra-u02-ex-powers"]
theorem powers_uniformly_converge_away_from_one :
    (¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x ^ n) unitPowerLimitReal atTop (Set.Icc 0 1)) ∧
      (∀ r : ℝ, 0 < r → r < 1 →
        TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x ^ n) (fun _ => 0) atTop (Set.Icc 0 r)) := by
  refine ⟨powers_not_uniformly_convergent_on_unit, ?_⟩
  intro r hr0 hr1
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hpow : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hr0) hr1
  have hevDist : ∀ᶠ n in atTop, dist (r ^ n) 0 < ε := (Metric.tendsto_nhds.mp hpow) ε hε
  have hev : ∀ᶠ n in atTop, r ^ n < ε := by
    filter_upwards [hevDist] with n hn
    have hrpow : 0 ≤ r ^ n := pow_nonneg hr0.le _
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hrpow] using hn
  filter_upwards [hev] with n hn
  intro x hx
  have hpowlt := hn
  have hle : x ^ n ≤ r ^ n := pow_le_pow_left₀ hx.1 hx.2 n
  have hnonneg : 0 ≤ x ^ n := pow_nonneg hx.1 _
  simpa only [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnonneg] using
    lt_of_le_of_lt hle hpowlt

noncomputable def rationalShrinkingSequence (n : ℕ) (x : ℝ) : ℝ :=
  x / (1 + (n : ℝ) * x ^ 2)

theorem rational_shrinking_bound (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    |rationalShrinkingSequence n x| ≤ (Real.sqrt (n : ℝ))⁻¹ * (1 / 2 : ℝ) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
  have hsqrt_sq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn0.le
  have hden : 0 < 1 + (n : ℝ) * x ^ 2 := by positivity
  have hineq : 2 * Real.sqrt (n : ℝ) * |x| ≤ 1 + (n : ℝ) * x ^ 2 := by
    have hnonneg := sq_nonneg (Real.sqrt (n : ℝ) * |x| - 1)
    have habs : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith [hsqrt_sq]
  have hratio : |x| / (1 + (n : ℝ) * x ^ 2) ≤ 1 / (2 * Real.sqrt (n : ℝ)) := by
    apply (div_le_iff₀ hden).2
    calc
      |x| ≤ (1 + (n : ℝ) * x ^ 2) / (2 * Real.sqrt (n : ℝ)) :=
        (le_div_iff₀ (by positivity)).2 (by nlinarith [hineq])
      _ = (1 / (2 * Real.sqrt (n : ℝ))) * (1 + (n : ℝ) * x ^ 2) := by ring
  calc
    |rationalShrinkingSequence n x| = |x| / (1 + (n : ℝ) * x ^ 2) := by
      rw [rationalShrinkingSequence, abs_div, abs_of_pos hden]
    _ ≤ 1 / (2 * Real.sqrt (n : ℝ)) := hratio
    _ = (Real.sqrt (n : ℝ))⁻¹ * (1 / 2 : ℝ) := by field_simp

@[book_ref "ra-u02-ex-uniform-conv"]
theorem uniform_convergence_examples :
    TendstoUniformly rationalShrinkingSequence (fun _ => 0) atTop ∧
      ¬ TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => x ^ n) unitPowerLimitReal atTop (Set.Icc 0 1) := by
  constructor
  · rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt
    have hq : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹ * (1 / 2 : ℝ)) atTop (𝓝 0) := by
      rw [← zero_mul (1 / 2 : ℝ)]
      exact hinv.mul_const (1 / 2 : ℝ)
    have hev : ∀ᶠ n : ℕ in atTop, (Real.sqrt (n : ℝ))⁻¹ * (1 / 2 : ℝ) < ε := by
      exact (tendsto_order.1 hq).2 ε hε
    filter_upwards [hev, eventually_atTop.2 ⟨(1 : ℕ), fun n hn => hn⟩] with n hq hn
    intro x
    have hbound := rational_shrinking_bound n hn x
    have hlt : |rationalShrinkingSequence n x| < ε := lt_of_le_of_lt hbound hq
    simpa only [Real.dist_eq, zero_sub, abs_neg] using hlt
  · exact powers_not_uniformly_convergent_on_unit

/-! ## Compactness -/

@[book_ref "co3-def-compact"]
theorem compactSpace_iff_compact_univ {X : Type*} [TopologicalSpace X] :
    CompactSpace X ↔ IsCompact (Set.univ : Set X) := isCompact_univ_iff.symm

@[book_ref "co3-ex-compact-examples"]
theorem finite_subset_is_compact {X : Type*} [TopologicalSpace X] (s : Set X)
    (hs : s.Finite) : IsCompact s := hs.isCompact

@[book_ref "co3-lem-compact-base"]
theorem compact_of_basis_finite_subcovers {X : Type u} [TopologicalSpace X]
    {B : Set (Set X)} (hB : TopologicalSpace.IsTopologicalBasis B)
    (hfinite : ∀ {ι : Type u} (U : ι → Set X), (∀ i, U i ∈ B) →
      (∀ x, ∃ i, x ∈ U i) → ∃ t : Finset ι, ∀ x, ∃ i, i ∈ t ∧ x ∈ U i) :
    IsCompact (Set.univ : Set X) := by
  classical
  rw [isCompact_iff_finite_subcover]
  intro ι U hUopen hUcover
  have hcover : ∀ x : X, ∃ j : ι, x ∈ U j := fun x =>
    Set.mem_iUnion.1 (hUcover (Set.mem_univ x))
  choose i hi using hcover
  choose V hV hxV hVsub using fun x => hB.exists_subset_of_mem_open (hi x) (hUopen (i x))
  obtain ⟨t, ht⟩ := hfinite (ι := X) V hV (fun x => ⟨x, hxV x⟩)
  refine ⟨t.image i, ?_⟩
  intro x _
  obtain ⟨y, hy, hxy⟩ := ht x
  refine mem_iUnion.2 ⟨i y, mem_iUnion.2 ⟨Finset.mem_image.mpr ⟨y, hy, rfl⟩, ?_⟩⟩
  exact hVsub y hxy

@[book_ref "co3-ex-compact-examples"]
theorem compactness_examples :
    IsCompact (Set.Icc (0 : ℝ) 1) ∧ ¬ IsCompact (Set.Ioo (0 : ℝ) 1) ∧
      ¬ IsCompact (Set.univ : Set ℝ) := by
  refine ⟨isCompact_Icc, ?_, ?_⟩
  · rw [isCompact_Ioo_iff]; norm_num
  · intro h
    obtain ⟨r, hr⟩ := h.isBounded.subset_closedBall (0 : ℝ)
    obtain ⟨x, hx⟩ := exists_gt r
    have hxball : x ∈ Metric.closedBall (0 : ℝ) r := hr (Set.mem_univ x)
    have hxle : dist x 0 ≤ r := Metric.mem_closedBall.mp hxball
    rw [dist_zero_right] at hxle
    have : x ≤ r := le_trans (le_abs_self x) hxle
    linarith

@[book_ref "co3-ex-compact-examples"]
theorem discrete_compact_iff_finite {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    (s : Set X) : IsCompact s ↔ s.Finite := isCompact_iff_finite

@[book_ref "co3-thm-compact-image"]
theorem compact_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} (hs : IsCompact s) {f : X → Y} (hf : Continuous f) :
    IsCompact (f '' s) := hs.image hf

@[book_ref "co3-thm-closed-in-compact"]
theorem closed_subset_of_compact {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsCompact s) (ht : IsClosed t) (hts : t ⊆ s) : IsCompact t :=
  hs.of_isClosed_subset ht hts

@[book_ref "ra-u02-ex-closed"]
theorem closed_subspaces_and_continuous_images_exercise {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {s t : Set X}
    (hs : IsCompact s) (ht : IsClosed t) (hts : t ⊆ s)
    (f : X → Y) (hf : Continuous f) :
    IsCompact t ∧ IsCompact (f '' s) :=
  ⟨closed_subset_of_compact hs ht hts, compact_image hs hf⟩

@[book_ref "co3-thm-compact-hausdorff-closed"]
theorem compact_is_closed_in_hausdorff {X : Type*} [TopologicalSpace X] [T2Space X]
    {s : Set X} (hs : IsCompact s) : IsClosed s := hs.isClosed

@[book_ref "co3-cor-compact-hausdorff-bijection"]
theorem compact_hausdorff_bijection_isHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] (hX : IsCompact (Set.univ : Set X))
    {f : X → Y} (hf : Continuous f) (hbij : Function.Bijective f) : IsHomeomorph f := by
  rw [isHomeomorph_iff_continuous_isClosedMap_bijective]
  refine ⟨hf, ?_, hbij⟩
  intro s hs
  have hsc : IsCompact s := hX.of_isClosed_subset hs (subset_univ s)
  exact (hsc.image hf).isClosed

@[book_ref "co3-thm-finite-products-compact"]
theorem compact_product {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} (hs : IsCompact s) (ht : IsCompact t) :
    IsCompact (s ×ˢ t) := hs.prod ht

@[book_ref "co3-cor-compact-boxes"]
theorem compact_box {ι : Type*} [Finite ι] (a b : ι → ℝ) :
    IsCompact (Set.pi Set.univ fun i => Set.Icc (a i) (b i)) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

@[book_ref "co3-ex-bounded-not-compact"]
theorem infinite_discrete_metric_not_compact {X : Type*} [MetricSpace X] [DiscreteTopology X]
    [Infinite X] (hdist : ∀ x y : X, dist x y ≤ 1) :
    IsClosed (Set.univ : Set X) ∧ Bornology.IsBounded (Set.univ : Set X) ∧
      ¬ IsCompact (Set.univ : Set X) := by
  refine ⟨isClosed_univ, ?_, ?_⟩
  · rw [Metric.isBounded_iff]
    exact ⟨1, fun _ _ _ _ => hdist _ _⟩
  · rw [isCompact_iff_finite]
    simpa using (Set.infinite_univ : Set.Infinite (Set.univ : Set X))

@[book_ref "co3-thm-extreme-value"]
theorem extreme_value_on_compact {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsCompact s) (hne : s.Nonempty) (f : X → ℝ) (hf : ContinuousOn f s) :
    ∃ xmin ∈ s, ∃ xmax ∈ s, ∀ x ∈ s, f xmin ≤ f x ∧ f x ≤ f xmax := by
  obtain ⟨xmin, hxmin, hmin⟩ := hs.exists_isMinOn hne hf
  obtain ⟨xmax, hxmax, hmax⟩ := hs.exists_isMaxOn hne hf
  exact ⟨xmin, hxmin, xmax, hxmax, fun x hx => ⟨hmin hx, hmax hx⟩⟩

@[book_ref "ra-u02-ex-noncompact-evt"]
theorem extreme_value_can_fail_on_open_interval :
    ContinuousOn (fun x : ℝ => x⁻¹) (Set.Ioo 0 1) ∧
      (∀ M : ℝ, ∃ x ∈ Set.Ioo 0 1, M < x⁻¹) ∧
      ContinuousOn (fun x : ℝ => x) (Set.Ioo (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, |x| ≤ 1) ∧
      ¬ (∃ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, x ≤ y) ∧
      ¬ (∃ x ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Set.Ioo (0 : ℝ) 1, y ≤ x) := by
  refine ⟨?_, ?_, continuousOn_id, ?_, ?_, ?_⟩
  · exact continuousOn_id.inv₀ fun x hx => ne_of_gt hx.1
  · intro M
    refine ⟨(|M| + 2)⁻¹, ?_, ?_⟩
    · constructor
      · positivity
      · have hden : 1 < |M| + 2 := by linarith [abs_nonneg M]
        exact inv_lt_one_of_one_lt₀ hden
    · rw [inv_inv]
      linarith [le_abs_self M]
  · intro x hx
    rw [abs_of_pos hx.1]
    exact le_of_lt hx.2
  · rintro ⟨x, hx, hmin⟩
    have hy : x / 2 ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> nlinarith [hx.1, hx.2]
    have hxy := hmin (x / 2) hy
    linarith [hx.1]
  · rintro ⟨x, hx, hmax⟩
    have hy : (x + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> nlinarith [hx.1, hx.2]
    have hxy := hmax ((x + 1) / 2) hy
    linarith [hx.2]

@[book_ref "co3-thm-heine-borel"]
theorem heine_borel_euclidean {ι : Type*} [Fintype ι] (s : Set (ι → ℝ)) :
    IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s :=
  Metric.isCompact_iff_isClosed_bounded

@[book_ref "ra-u02-def-compact"]
def SequentiallyCompact {X : Type*} [TopologicalSpace X] (s : Set X) : Prop :=
  ∀ u : ℕ → X, (∀ n, u n ∈ s) →
    ∃ x ∈ s, ∃ v : ℕ → ℕ, StrictMono v ∧ Tendsto (u ∘ v) atTop (𝓝 x)

@[book_ref "ra-u02-prop-compact-equivalence"]
theorem compact_iff_sequentially_compact {X : Type*} [MetricSpace X] (s : Set X) :
    IsCompact s ↔ SequentiallyCompact s := by
  rw [isCompact_iff_isSeqCompact]
  rfl

@[book_ref "ra-u02-thm-heine-borel"]
theorem heine_borel_metric {ι : Type*} [Fintype ι] (s : Set (ι → ℝ)) :
    SequentiallyCompact s ↔ IsClosed s ∧ Bornology.IsBounded s := by
  rw [← compact_iff_sequentially_compact, heine_borel_euclidean]

@[book_ref "ra-u02-thm-ivt"]
theorem intermediate_value_strict {a b c : ℝ} (hab : a < b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc a b)) (hfa : f a < c) (hfb : c < f b) :
    ∃ x ∈ Set.Ioo a b, f x = c := by
  have hval : c ∈ Set.Icc (f a) (f b) := ⟨le_of_lt hfa, le_of_lt hfb⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab.le hf hval
  refine ⟨x, ?_, hfx⟩
  simp only [Set.mem_Ioo]
  refine ⟨?_, ?_⟩
  · by_contra h
    have hxa : x = a := le_antisymm (le_of_not_gt h) hx.1
    subst x
    linarith
  · by_contra h
    have hxb : x = b := le_antisymm hx.2 (le_of_not_gt h)
    subst x
    linarith

@[book_ref "ra-u02-thm-extreme"]
theorem metric_extreme_value {X : Type*} [MetricSpace X] {s : Set X}
    (hs : IsCompact s) (hne : s.Nonempty) (f : X → ℝ) (hf : ContinuousOn f s) :
    ∃ xmin ∈ s, ∃ xmax ∈ s, ∀ x ∈ s, f xmin ≤ f x ∧ f x ≤ f xmax :=
  extreme_value_on_compact hs hne f hf

/-! ## Uniform continuity and uniform limits -/

@[book_ref "ra-u02-def-uniform"]
def UniformlyContinuousOnMetric {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (f : X → Y) : Prop := UniformContinuous f

@[book_ref "ra-u02-thm-heine-cantor"]
theorem heine_cantor {X Y : Type*} [MetricSpace X] [MetricSpace Y] {s : Set X}
    (hs : IsCompact s) {f : X → Y} (hf : ContinuousOn f s) : UniformContinuousOn f s :=
  hs.uniformContinuousOn_of_continuous hf

@[book_ref "ra-u02-ex-not-uniform"]
theorem square_is_continuous_not_uniformly_continuous :
    Continuous (fun x : ℝ => x ^ 2) ∧ ¬ UniformContinuous (fun x : ℝ => x ^ 2) := by
  refine ⟨by fun_prop, ?_⟩
  intro h
  rw [Metric.uniformContinuous_iff] at h
  obtain ⟨δ, hδ, hbound⟩ := h 1 zero_lt_one
  let x : ℝ := δ⁻¹
  let y : ℝ := x + δ / 2
  have hxpos : 0 < x := by dsimp [x]; positivity
  have hxy : x < y := by dsimp [y]; linarith
  have hdist : dist x y < δ := by
    calc
      dist x y = |x - y| := Real.dist_eq x y
      _ = δ / 2 := by rw [abs_of_neg (by dsimp [y]; linarith)]; dsimp [y]; ring
      _ < δ := by linarith
  have hsqdiff : y ^ 2 - x ^ 2 = 1 + δ ^ 2 / 4 := by
    dsimp [x, y]
    field_simp
    ring
  have hsq : dist (x ^ 2) (y ^ 2) = 1 + δ ^ 2 / 4 := by
    calc
      dist (x ^ 2) (y ^ 2) = |x ^ 2 - y ^ 2| := Real.dist_eq _ _
      _ = y ^ 2 - x ^ 2 := by rw [abs_of_nonpos (by nlinarith [hxy, hxpos])]; ring
      _ = 1 + δ ^ 2 / 4 := hsqdiff
  have hout : 1 < dist (x ^ 2) (y ^ 2) := by rw [hsq]; nlinarith [sq_pos_of_pos hδ]
  exact (not_lt_of_ge (le_of_lt hout)) (hbound hdist)

@[book_ref "ra-u02-def-uniform-conv"]
def UniformlyConverges {X Y : Type*} [MetricSpace Y] (f : ℕ → X → Y)
    (g : X → Y) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x, dist (f n x) (g x) < ε

@[book_ref "ra-u02-thm-uniform-limit"]
theorem uniform_limit_preserves_continuity {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    (F : ℕ → X → Y) (f : X → Y) (hF : TendstoUniformly F f atTop)
    (hcont : ∀ n, Continuous (F n)) : Continuous f := by
  exact hF.continuous (Frequently.of_forall hcont)

@[book_ref "ra-u02-prop-ck-complete" "ra-u02-ex-ck"]
theorem compact_continuous_function_space_complete {K : Type*} [MetricSpace K]
    [CompactSpace K] [Nonempty K] : CompleteSpace (BoundedContinuousFunction K ℝ) := by
  infer_instance

noncomputable def compactContinuousMapEquivBounded {K : Type*} [TopologicalSpace K]
    [CompactSpace K] : ContinuousMap K ℝ ≃ BoundedContinuousFunction K ℝ where
  toFun := BoundedContinuousFunction.mkOfCompact
  invFun := fun f => f.toContinuousMap
  left_inv := by intro f; ext x; rfl
  right_inv := by intro f; ext x; rfl

theorem continuous_map_on_compact_is_bounded {K : Type*} [TopologicalSpace K]
    [CompactSpace K] (f : K → ℝ) (hf : Continuous f) :
    Bornology.IsBounded (Set.range f) := by
  have heq : Set.range f = f '' (Set.univ : Set K) := by ext y; simp
  rw [heq]
  exact (isCompact_univ.image hf).isBounded

/-! ## Contractions -/

@[book_ref "ra-u02-def-contraction"]
def IsContractionWith {X : Type*} [EMetricSpace X] (q : NNReal) (f : X → X) : Prop :=
  q < 1 ∧ LipschitzWith q f

@[book_ref "ra-u02-thm-banach-contraction"]
theorem banach_contraction {X : Type*} [MetricSpace X] [CompleteSpace X]
    (f : X → X) (q : NNReal) (hf : IsContractionWith q f) (x₀ : X) :
    ∃ xstar, Function.IsFixedPt f xstar ∧ Tendsto (fun n => f^[n] x₀) atTop (𝓝 xstar) ∧
      ∀ n : ℕ, edist (f^[n] x₀) xstar ≤
        edist x₀ (f x₀) * (q : ENNReal) ^ n / (1 - q) := by
  exact ContractingWith.exists_fixedPoint hf x₀ (by simp)

end RealAnalysis.LimitsAndContinuity

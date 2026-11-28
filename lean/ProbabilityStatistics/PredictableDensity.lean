module

public import Mathlib
public import Mathlib.MeasureTheory.Measure.Trim
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory Filter
open scoped NNReal ENNReal symmDiff Topology

namespace ProbabilityStatistics

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The predictable sigma-algebra is a sub-sigma-algebra of the ambient product space.
This inclusion lets an ambient product measure be trimmed to the predictable space. -/
theorem predictable_le_product (𝓕 : Filtration NNReal ‹MeasurableSpace Ω›) :
    𝓕.predictable ≤ (inferInstance : MeasurableSpace (NNReal × Ω)) := by
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA
    simpa using (measurableSet_singleton (0 : NNReal)).prod (𝓕.le 0 A hA)
  · intro i A hA
    exact measurableSet_Ioi.prod (𝓕.le i A hA)

/-- The finite time strip on which the measure is supported. -/
def predictableHorizon (T : NNReal) : Set (NNReal × Ω) :=
  Set.Ioc 0 T ×ˢ Set.univ

/-- The generators in Mathlib's definition of the predictable sigma-algebra. -/
private def predictableGenerators (𝓕 : Filtration NNReal ‹MeasurableSpace Ω›) :
    Set (Set (NNReal × Ω)) :=
  {s | ∃ A, MeasurableSet[𝓕 0] A ∧ s = {0} ×ˢ A} ∪
  {s | ∃ t A, MeasurableSet[𝓕 t] A ∧ s = Set.Ioi t ×ˢ A}

private theorem predictableGenerators_isPiSystem
    (𝓕 : Filtration NNReal ‹MeasurableSpace Ω›) :
    IsPiSystem (predictableGenerators 𝓕) := by
  intro s hs t ht hst
  rcases hs with ⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩
  · rcases ht with ⟨B, hB, rfl⟩ | ⟨j, B, hB, rfl⟩
    · left
      refine ⟨A ∩ B, hA.inter hB, ?_⟩
      ext x
      rcases x with ⟨r, ω⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hr, hA'⟩, ⟨_, hB'⟩⟩
        exact ⟨hr, hA', hB'⟩
      · rintro ⟨hr, hA', hB'⟩
        exact ⟨⟨hr, hA'⟩, ⟨hr, hB'⟩⟩
    · exfalso
      rcases hst with ⟨⟨r, ω⟩, hx⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioi] at hx
      rcases hx with ⟨⟨hr, _⟩, ⟨hjr, _⟩⟩
      subst r
      exact (not_lt_of_ge (bot_le : (0 : NNReal) ≤ j)) hjr
  · rcases ht with ⟨B, hB, rfl⟩ | ⟨j, B, hB, rfl⟩
    · exfalso
      rcases hst with ⟨⟨r, ω⟩, hx⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Ioi] at hx
      rcases hx with ⟨⟨hir, _⟩, ⟨hr, _⟩⟩
      subst r
      exact (not_lt_of_ge (bot_le : (0 : NNReal) ≤ i)) hir
    · right
      let k := max i j
      have hA' : MeasurableSet[𝓕 k] A := 𝓕.mono (le_max_left i j) A hA
      have hB' : MeasurableSet[𝓕 k] B := 𝓕.mono (le_max_right i j) B hB
      refine ⟨k, A ∩ B, hA'.inter hB', ?_⟩
      ext x
      rcases x with ⟨r, ω⟩
      simp [k, Set.mem_prod, Set.mem_Ioi, max_lt_iff, and_assoc, and_left_comm]

/-- Predictable `L²`, using a measure whose measurable space is `𝓕.predictable`. -/
abbrev PredictableLp (𝓕 : Filtration NNReal ‹MeasurableSpace Ω›)
    (ν : @Measure (NNReal × Ω) 𝓕.predictable) :=
  @Lp (NNReal × Ω) ℝ 𝓕.predictable inferInstance 2 (by exact ν)

/-- Rectangle indicators `(s,t] × A`, with `A ∈ 𝓕 s`; `c` is the constant coefficient. -/
noncomputable def predictableRectangleIndicators
    (𝓕 : Filtration NNReal ‹MeasurableSpace Ω›)
    (ν : @Measure (NNReal × Ω) 𝓕.predictable) [IsFiniteMeasure ν] :
    Set (PredictableLp 𝓕 ν) := by
  letI : MeasurableSpace (NNReal × Ω) := 𝓕.predictable
  exact {f | ∃ (s t : NNReal) (A : Set Ω) (hA : MeasurableSet[𝓕 s] A) (c : ℝ),
    f = indicatorConstLp 2 (measurableSet_predictable_Ioc_prod s t hA)
      (measure_ne_top ν (Set.Ioc s t ×ˢ A)) c}

/-- Every set with indicator measure zero is almost everywhere empty in `L²`. -/
private theorem indicatorConstLp_congr_ae {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {p : ℝ≥0∞} {μ : Measure X} {s t : Set X}
    {hs : MeasurableSet s} {ht : MeasurableSet t} {hμs : μ s ≠ ∞} {hμt : μ t ≠ ∞}
    (c : E) (hst : s =ᵐ[μ] t) :
    indicatorConstLp p hs hμs c = indicatorConstLp p ht hμt c := by
  apply Lp.ext
  filter_upwards [hst, indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := c),
    indicatorConstLp_coeFn (p := p) (hs := ht) (hμs := hμt) (c := c)] with x hst hx₁ hx₂
  rw [hx₁, hx₂]
  by_cases hx : x ∈ s
  · have hxt : x ∈ t := hst.mp hx
    simp [Set.indicator, hx, hxt]
  · have hxt : x ∉ t := fun hxt => hx (hst.mpr hxt)
    simp [Set.indicator, hx, hxt]

/-- On a finite measure space, an indicator of `s \ t` is the difference of indicators
when `t ⊆ s`. -/
private theorem indicatorConstLp_sdiff {X : Type*} [MeasurableSpace X] {p : ℝ≥0∞}
    {μ : Measure X} {s t : Set X}
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hμs : μ s ≠ ∞)
    (hμt : μ t ≠ ∞) (hμst : μ (s \ t) ≠ ∞) (hts : t ⊆ s) (c : ℝ) :
    indicatorConstLp p (hs.diff ht) hμst c =
      indicatorConstLp p hs hμs c - indicatorConstLp p ht hμt c := by
  apply Lp.ext
  filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hs.diff ht) (hμs := hμst) (c := c),
    indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := c),
    indicatorConstLp_coeFn (p := p) (hs := ht) (hμs := hμt) (c := c),
    Lp.coeFn_sub (indicatorConstLp p hs hμs c) (indicatorConstLp p ht hμt c)]
    with x hdiff hs' ht' hsub
  rw [hsub, hdiff]
  by_cases hxS : x ∈ s
  · by_cases hxT : x ∈ t
    · simp [Set.indicator, Set.mem_sdiff, hs', ht', hxS, hxT]
    · simp [Set.indicator, Set.mem_sdiff, hs', ht', hxS, hxT]
  · have hxT : x ∉ t := fun hxt => hxS (hts hxt)
    simp [Set.indicator, Set.mem_sdiff, hs', ht', hxS, hxT]
/-- Support on `(0,T] × Ω` makes the predictable time-zero generator null. -/
theorem measure_predictable_zero_time
    (μ : Measure (NNReal × Ω)) (T : NNReal)
    (h_support : μ (predictableHorizon T)ᶜ = 0) (A : Set Ω) :
    μ ({0} ×ˢ A) = 0 := by
  apply measure_mono_null ?_ h_support
  intro x hx
  rcases x with ⟨t, ω⟩
  simp only [Set.mem_prod, Set.mem_singleton_iff] at hx
  simp [predictableHorizon, hx.1]

private theorem ae_eq_of_eq_on_horizon
    (μ : Measure (NNReal × Ω)) (T : NNReal)
    (h_support : μ (predictableHorizon T)ᶜ = 0) {s t : Set (NNReal × Ω)}
    (h : ∀ x, x ∈ predictableHorizon T → (x ∈ s ↔ x ∈ t)) : s =ᵐ[μ] t := by
  have h_mem : ∀ᵐ x ∂μ, x ∈ predictableHorizon T := by
    have h_not := (measure_eq_zero_iff_ae_notMem (μ := μ)
      (s := (predictableHorizon T)ᶜ)).1 h_support
    filter_upwards [h_not] with x hx
    simpa using hx
  filter_upwards [h_mem] with x hx
  exact propext (h x hx)

/-- Every predictable `L²` class is in the closure of the span of finite predictable
rectangle indicators on a finite horizon. The measure may be any finite measure supported on
`(0,T] × Ω`; no Brownian-motion structure is needed. -/
theorem predictableRectangleSpan_dense_of_measure
    (𝓕 : Filtration NNReal ‹MeasurableSpace Ω›) (ν : @Measure (NNReal × Ω) 𝓕.predictable)
    [IsFiniteMeasure ν] (T : NNReal)
    (h_support : ν (predictableHorizon T)ᶜ = 0) :
    (Submodule.span ℝ (predictableRectangleIndicators 𝓕 ν)).topologicalClosure = ⊤ := by
  letI : MeasurableSpace (NNReal × Ω) := 𝓕.predictable
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let R : Set (PredictableLp 𝓕 ν) := predictableRectangleIndicators 𝓕 ν
  let V : Submodule ℝ (PredictableLp 𝓕 ν) := Submodule.span ℝ R
  let S : Set (NNReal × Ω) := predictableHorizon T
  have hS_meas : MeasurableSet S := measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ
  have hS_mem (c : ℝ) : indicatorConstLp (μ := ν) 2 hS_meas (measure_ne_top ν S) c ∈ V.topologicalClosure := by
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨0, T, Set.univ, MeasurableSet.univ, c, rfl⟩
  let C : ∀ s : Set (NNReal × Ω), MeasurableSet[𝓕.predictable] s → Prop :=
    fun s hs => ∀ c : ℝ,
      indicatorConstLp (μ := ν) 2 (hS_meas.inter hs)
        (measure_ne_top ν (S ∩ s)) c ∈ V.topologicalClosure
  have h_gen : 𝓕.predictable = MeasurableSpace.generateFrom (predictableGenerators 𝓕) := rfl
  have h_ind : ∀ s (hs : MeasurableSet[𝓕.predictable] s), C s hs := by
    refine MeasurableSpace.induction_on_inter h_gen (predictableGenerators_isPiSystem 𝓕) ?_ ?_ ?_ ?_
    · intro c
      simp [indicatorConstLp_empty]
    · intro s hs c
      rcases hs with ⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩
      · have hbot : S ∩ ({0} ×ˢ A) = (∅ : Set (NNReal × Ω)) := by
          ext x
          rcases x with ⟨t, ω⟩
          simp [S, predictableHorizon, Set.mem_prod, Set.mem_Ioc]
          intro h0t _ ht0 _
          subst t
          exact (lt_irrefl 0) h0t
        have hbot_ae : (S ∩ ({0} ×ˢ A)) =ᵐ[ν] (∅ : Set (NNReal × Ω)) := by
          filter_upwards [] with x
          simp [hbot]
        have hEq : indicatorConstLp (μ := ν) 2
            (hS_meas.inter (measurableSet_predictable_singleton_bot_prod hA))
            (measure_ne_top ν (S ∩ ({0} ×ˢ A))) c =
            indicatorConstLp (μ := ν) 2 MeasurableSet.empty (measure_ne_top ν ∅) c := by
          exact indicatorConstLp_congr_ae (p := (2 : ℝ≥0∞)) (μ := ν) (c := c) hbot_ae
        rw [hEq]
        simp [indicatorConstLp_empty]
      · have hrect : S ∩ (Set.Ioi i ×ˢ A) = Set.Ioc i T ×ˢ A := by
          ext x
          rcases x with ⟨t, ω⟩
          simp only [S, predictableHorizon, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc,
            Set.mem_Ioi, Set.mem_univ, and_true]
          constructor
          · rintro ⟨⟨_, htT⟩, ⟨hit, hA'⟩⟩
            exact ⟨⟨hit, htT⟩, hA'⟩
          · rintro ⟨⟨hit, htT⟩, hA'⟩
            exact ⟨⟨lt_of_le_of_lt bot_le hit, htT⟩, ⟨hit, hA'⟩⟩
        have hrect_ae : (S ∩ (Set.Ioi i ×ˢ A)) =ᵐ[ν] (Set.Ioc i T ×ˢ A) := by
          filter_upwards [] with x
          rw [hrect]
        have hEq : indicatorConstLp (μ := ν) 2
            (hS_meas.inter (measurableSet_predictable_Ioi_prod hA))
            (measure_ne_top ν (S ∩ (Set.Ioi i ×ˢ A))) c =
            indicatorConstLp (μ := ν) 2 (measurableSet_predictable_Ioc_prod i T hA)
              (measure_ne_top ν (Set.Ioc i T ×ˢ A)) c := by
          exact indicatorConstLp_congr_ae (p := (2 : ℝ≥0∞)) (μ := ν) (c := c) hrect_ae
        rw [hEq]
        apply Submodule.le_topologicalClosure
        apply Submodule.subset_span
        exact ⟨i, T, A, hA, c, rfl⟩
    · intro s hs ih c
      let A := S ∩ s
      have hA_meas : MeasurableSet A := hS_meas.inter hs
      have hAc_meas : MeasurableSet (S ∩ sᶜ) := hS_meas.inter hs.compl
      have hA_sub : A ⊆ S := Set.inter_subset_left
      have hset : S ∩ sᶜ = S \ A := by
        ext x
        simp [A, Set.mem_inter_iff, Set.mem_sdiff]
      have hset_ae : (S ∩ sᶜ) =ᵐ[ν] (S \ A) := by
        filter_upwards [] with x
        rw [hset]
      have hdiff : indicatorConstLp (μ := ν) 2 hAc_meas
          (measure_ne_top ν (S ∩ sᶜ)) c =
          indicatorConstLp (μ := ν) 2 hS_meas (measure_ne_top ν S) c -
          indicatorConstLp (μ := ν) 2 hA_meas (measure_ne_top ν A) c := by
        have hEq : indicatorConstLp (μ := ν) 2 hAc_meas
            (measure_ne_top ν (S ∩ sᶜ)) c =
            indicatorConstLp (μ := ν) 2 (hS_meas.diff hA_meas)
              (measure_ne_top ν (S \ A)) c := by
          exact indicatorConstLp_congr_ae (p := (2 : ℝ≥0∞)) (μ := ν) (c := c) hset_ae
        rw [hEq]
        exact indicatorConstLp_sdiff hS_meas hA_meas (measure_ne_top ν S)
          (measure_ne_top ν A) (measure_ne_top ν (S \ A)) hA_sub c
      rw [hdiff]
      exact V.topologicalClosure.sub_mem (hS_mem c) (ih c)
    · intro f hdisj hfm hf c
      let g : ℕ → Set (NNReal × Ω) := fun n => S ∩ f n
      let u : ℕ → Set (NNReal × Ω) := Set.accumulate g
      let U : Set (NNReal × Ω) := ⋃ n, g n
      have hg_meas (n : ℕ) : MeasurableSet (g n) := hS_meas.inter (hfm n)
      have hU_meas : MeasurableSet U := MeasurableSet.iUnion hg_meas
      have hg_disj : Pairwise (fun i j => Disjoint (g i) (g j)) := by
        intro i j hij
        exact (hdisj hij).mono Set.inter_subset_right Set.inter_subset_right
      have hu_meas (n : ℕ) : MeasurableSet (u n) := by
        change MeasurableSet (Set.accumulate g n)
        rw [Set.accumulate_def]
        exact MeasurableSet.biUnion (Set.finite_Iic n).countable (fun i hi => hg_meas i)
      have hu_sub_U (n : ℕ) : u n ⊆ U := by
        calc
          u n ⊆ ⋃ i, g i := Set.accumulate_subset_iUnion n
          _ = U := rfl
      have hu_member : ∀ n c,
          indicatorConstLp (μ := ν) 2 (hu_meas n) (measure_ne_top ν (u n)) c ∈ V.topologicalClosure := by
        intro n
        induction n with
        | zero =>
          intro c
          simpa [u, g, Set.accumulate_zero_nat] using hf 0 c
        | succ n ih =>
          intro c
          have h_union : u (n + 1) = u n ∪ g (n + 1) := by
            change Set.accumulate g (n + 1) = Set.accumulate g n ∪ g (n + 1)
            exact Set.accumulate_succ g n
          have h_union_ae : u (n + 1) =ᵐ[ν] (u n ∪ g (n + 1)) := by
            filter_upwards [] with x
            rw [h_union]
          have hEq : indicatorConstLp (μ := ν) 2 (hu_meas (n + 1))
              (measure_ne_top ν (u (n + 1))) c =
              indicatorConstLp (μ := ν) 2 ((hu_meas n).union (hg_meas (n + 1)))
                (measure_ne_top ν (u n ∪ g (n + 1))) c := by
            exact indicatorConstLp_congr_ae (p := (2 : ℝ≥0∞)) (μ := ν) (c := c) h_union_ae
          rw [hEq]
          have hdisj' : Disjoint (u n) (g (n + 1)) :=
            Set.disjoint_accumulate hg_disj (by omega)
          rw [indicatorConstLp_disjoint_union (hu_meas n) (hg_meas (n + 1))
            (measure_ne_top ν (u n)) (measure_ne_top ν (g (n + 1))) hdisj' c]
          exact V.topologicalClosure.add_mem (ih c) (hf (n + 1) c)
      have h_inter : (⋂ n, U \ (u n)) = (∅ : Set (NNReal × Ω)) := by
        ext x
        constructor
        · intro hx
          have hxU : x ∈ U := ((Set.mem_iInter.mp hx) 0).1
          rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
          have hxi_acc : x ∈ u i := by
            change x ∈ Set.accumulate g i
            exact Set.subset_accumulate hxi
          exact ((Set.mem_iInter.mp hx) i).2 hxi_acc
        · simp
      have h_antitone : Antitone (fun n => U \ (u n)) := by
        intro i j hij x hx
        exact ⟨hx.1, fun hxj => hx.2 (Set.accumulate_subset_accumulate hij hxj)⟩
      have h_measure : Filter.Tendsto (fun n => ν (U \ (u n))) atTop (𝓝 0) := by
        have h := tendsto_measure_iInter_atTop (μ := ν) (s := fun n => U \ (u n))
          (fun n => (hU_meas.diff (hu_meas n)).nullMeasurableSet) h_antitone
          ⟨0, measure_ne_top ν (U \ (u 0))⟩
        have hfun : (ν ∘ fun n => U \ (u n)) = fun n => ν (U \ (u n)) := by
          funext n
          rfl
        rw [hfun] at h
        simpa [h_inter] using h
      have h_symm (n : ℕ) : u n ∆ U = U \ (u n) := by
        ext x
        simp only [Set.symmDiff_def, Set.mem_union, Set.mem_sdiff]
        constructor
        · rintro (h | h)
          · exact False.elim (h.2 (hu_sub_U n h.1))
          · exact h
        · intro h
          exact Or.inr h
      have h_measure_symm : Filter.Tendsto (fun n => ν (u n ∆ U)) atTop (𝓝 0) := by
        have hfun : (fun n => ν (u n ∆ U)) = fun n => ν (U \ (u n)) := by
          funext n
          rw [h_symm n]
        rw [hfun]
        exact h_measure
      have h_limit := tendsto_indicatorConstLp_set (p := (2 : ℝ≥0∞))
        (μ := ν) (s := U) (hs := hU_meas) (hμs := measure_ne_top ν U) (c := c)
        (t := u) (ht := hu_meas) (hμt := fun n => measure_ne_top ν (u n))
        (by norm_num) h_measure_symm
      have hU_member : indicatorConstLp (μ := ν) 2 hU_meas (measure_ne_top ν U) c ∈ V.topologicalClosure :=
        (Submodule.isClosed_topologicalClosure V).mem_of_tendsto h_limit
          (Filter.Eventually.of_forall (fun n => hu_member n c))
      have hU_eq : U = S ∩ ⋃ n, f n := by
        ext x
        simp [U, g, Set.mem_inter_iff]
      have h_eq_indicator : indicatorConstLp (μ := ν) 2 hU_meas
          (measure_ne_top ν U) c =
          indicatorConstLp (μ := ν) 2 (hS_meas.inter (MeasurableSet.iUnion hfm))
            (measure_ne_top ν (S ∩ ⋃ n, f n)) c := by
        apply indicatorConstLp_congr_ae (p := (2 : ℝ≥0∞)) (μ := ν) (c := c)
        filter_upwards [] with x
        rw [hU_eq]
      rw [← h_eq_indicator]
      exact hU_member
  have hspan : ∀ f : PredictableLp 𝓕 ν, f ∈ V.topologicalClosure := by
    intro f
    exact Lp.induction (p := (2 : ℝ≥0∞)) (by norm_num)
      (fun f => f ∈ V.topologicalClosure)
       (by
         intro c s hs hνs
         have hclip : s =ᵐ[ν] (S ∩ s) := by
          have h_mem : ∀ᵐ x ∂ν, x ∈ S := by
            have h_not := (measure_eq_zero_iff_ae_notMem (μ := ν) (s := Sᶜ)).1
              (by simpa [S] using h_support)
            filter_upwards [h_not] with x hx
            simpa using hx
          filter_upwards [h_mem] with x hx
          exact propext (by simp [hx])
         have hEq : indicatorConstLp (μ := ν) 2 hs hνs.ne c =
             indicatorConstLp (μ := ν) 2 (hS_meas.inter hs)
               (measure_ne_top ν (S ∩ s)) c := by
           exact indicatorConstLp_congr_ae (p := (2 : ℝ≥0∞)) (μ := ν) (c := c) hclip
         have hmember : indicatorConstLp (μ := ν) 2 hs hνs.ne c ∈ V.topologicalClosure := by
           rw [hEq]
           exact h_ind s hs c
         simpa only [Lp.simpleFunc.coe_indicatorConst] using hmember)
      (by
        intro f g hf hg hdisj hf_mem hg_mem
        exact V.topologicalClosure.add_mem hf_mem hg_mem)
      (Submodule.isClosed_topologicalClosure V) f
  apply Submodule.eq_top_iff'.2
  exact hspan


/-- Density for a finite ambient product measure, interpreted on the predictable sigma-algebra by
trimming the measure. -/
theorem predictableRectangleSpan_dense
    (𝓕 : Filtration NNReal ‹MeasurableSpace Ω›) (μ : Measure (NNReal × Ω))
    [IsFiniteMeasure μ] (T : NNReal)
    (h_support : μ (predictableHorizon T)ᶜ = 0) :
    (Submodule.span ℝ (predictableRectangleIndicators 𝓕
      (μ.trim (predictable_le_product 𝓕)))).topologicalClosure = ⊤ := by
  letI : MeasurableSpace (NNReal × Ω) := 𝓕.predictable
  let hle := predictable_le_product 𝓕
  letI : IsFiniteMeasure (μ.trim hle) := isFiniteMeasure_trim hle
  have hS_meas : MeasurableSet[𝓕.predictable] (predictableHorizon T) :=
    measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ
  have h_support' : (μ.trim hle) (predictableHorizon T)ᶜ = 0 := by
    rw [trim_measurableSet_eq hle hS_meas.compl]
    exact h_support
  exact predictableRectangleSpan_dense_of_measure 𝓕 (μ.trim hle) T h_support'
end ProbabilityStatistics

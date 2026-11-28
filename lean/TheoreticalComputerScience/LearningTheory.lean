module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace TheoreticalComputerScience.LearningTheory

open MeasureTheory
open scoped NNReal ENNReal

noncomputable section

/-- A binary hypothesis class on a domain `X`, represented as a set of classifiers. -/
@[book_ref "p16-lt-def-pac"]
def HypothesisClass (X : Type*) : Type _ := Set (X → Bool)

/-- Distributional error under `μ`; for a probability measure and measurable disagreement set,
this is the probability that `h` disagrees with the target `c`. -/
@[book_ref "p16-lt-def-pac"]
def trueError {X : Type*} [MeasurableSpace X] (μ : Measure X) (h c : X → Bool) : ℝ≥0∞ :=
  μ {x | h x ≠ c x}

/-- Empirical 0-1 error on a sample of size `m`. For `m > 0` this is the usual
misclassified fraction; the empty-sample value is defined to be zero by real division. -/
@[book_ref "p16-lt-def-pac"]
def empiricalError {X : Type*} {m : ℕ} (S : Fin m → X) (h c : X → Bool) : ℝ :=
  (∑ i : Fin m, if h (S i) ≠ c (S i) then (1 : ℝ) else 0) / (m : ℝ)

/-- A sample is consistent with a binary target when every observed label is predicted correctly. -/
@[book_ref "p16-lt-def-pac"]
def sampleConsistent {X : Type*} {m : ℕ} (h c : X → Bool) (S : Fin m → X) : Prop :=
  ∀ i, h (S i) = c (S i)

/-- Under the iid product measure, a fixed classifier is consistent exactly when all draws
fall in its agreement set. This identity assumes the disagreement set is measurable. -/
@[book_ref "p16-lt-prop-occam"]
theorem iid_sample_agreement_probability {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (h c : X → Bool) (m : ℕ)
    (hDisagreement : MeasurableSet {x | h x ≠ c x}) :
    (Measure.pi (fun _ : Fin m => μ)) {S : Fin m → X | sampleConsistent h c S} =
      (1 - trueError μ h c) ^ m := by
  have hComplement : {x | h x = c x} = ({x | h x ≠ c x})ᶜ := by
    ext x
    simp
  have hAgreementMeasure : μ {x | h x = c x} = 1 - trueError μ h c := by
    rw [hComplement, measure_compl hDisagreement (measure_lt_top μ _).ne, measure_univ]
    simp [trueError]
  have hSampleSet :
      {S : Fin m → X | sampleConsistent h c S} =
        Set.univ.pi (fun _ : Fin m => {x | h x = c x}) := by
    ext S
    simp [sampleConsistent]
  rw [hSampleSet, Measure.pi_pi]
  simp [hAgreementMeasure]

/-- For a hypothesis whose true error exceeds `ε`, the iid consistency probability is at most
`(1-ε)^m`. This is the fixed-hypothesis step used by the finite Occam union bound. -/
@[book_ref "p16-lt-prop-occam"]
theorem iid_bad_hypothesis_consistent_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (h c : X → Bool) (ε : ℝ) (m : ℕ)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hBad : ENNReal.ofReal ε < trueError μ h c)
    (hDisagreement : MeasurableSet {x | h x ≠ c x}) :
    (Measure.pi (fun _ : Fin m => μ)) {S : Fin m → X | sampleConsistent h c S} ≤
      ENNReal.ofReal ((1 - ε) ^ m) := by
  rw [iid_sample_agreement_probability μ h c m hDisagreement]
  have hBase : (1 : ℝ≥0∞) - ENNReal.ofReal ε = ENNReal.ofReal (1 - ε) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hε₀]
  have hSub : 1 - trueError μ h c ≤ 1 - ENNReal.ofReal ε :=
    tsub_le_tsub_left hBad.le 1
  calc
    (1 - trueError μ h c) ^ m ≤ (1 - ENNReal.ofReal ε) ^ m :=
      ENNReal.pow_le_pow_left hSub
    _ = ENNReal.ofReal ((1 - ε) ^ m) := by
      rw [hBase]
      exact (ENNReal.ofReal_pow (by linarith [hε₁]) m).symm

/-- The PAC guarantee for a learner that receives labeled iid examples. `sampleComplexity` is
uniform over probability measures and realizable targets in `H`; this definition does not
assert an efficiency bound. Measurability of both risk sets and the learner's success event is
required explicitly so the displayed measures are genuine event probabilities. -/
@[book_ref "p16-lt-def-pac"]
def IsPACLearnable {X : Type*} [MeasurableSpace X] (H : HypothesisClass X)
    (learner : ∀ m : ℕ, (Fin m → X × Bool) → X → Bool)
    (sampleComplexity : ℝ≥0 → ℝ≥0 → ℕ) : Prop :=
  ∀ ε δ : ℝ≥0, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
    ∀ (μ : Measure X), IsProbabilityMeasure μ →
      ∀ c : X → Bool, H c →
        (∀ h, H h → MeasurableSet {x | h x ≠ c x}) →
          ∀ m : ℕ, sampleComplexity ε δ ≤ m →
            (∀ S : Fin m → X, H (learner m (fun i => (S i, c (S i))) )) ∧
            MeasurableSet
              {S : Fin m → X |
                trueError μ (learner m (fun i => (S i, c (S i)))) c ≤ (ε : ℝ≥0∞)} ∧
            (Measure.pi (fun _ : Fin m => μ))
                {S : Fin m → X |
                  trueError μ (learner m (fun i => (S i, c (S i)))) c ≤ (ε : ℝ≥0∞)} ≥
              1 - (δ : ℝ≥0∞)

/-- The elementary exponential estimate used in the finite-class Occam bound. -/
@[book_ref "p16-lt-prop-occam"]
theorem one_sub_pow_le_exp {ε : ℝ} (hε₁ : ε ≤ 1) (m : ℕ) :
    (1 - ε) ^ m ≤ Real.exp (-(ε * (m : ℝ))) := by
  have hbase₀ : 0 ≤ 1 - ε := by linarith
  have hbase : 1 - ε ≤ Real.exp (-ε) := by
    have h := Real.add_one_le_exp (-ε)
    linarith
  have hpow : ∀ n : ℕ, Real.exp (-ε) ^ n = Real.exp (-ε * (n : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, ih, ← Real.exp_add]
        congr 1
        push_cast
        ring_nf
  calc
    (1 - ε) ^ m ≤ Real.exp (-ε) ^ m := pow_le_pow_left₀ hbase₀ hbase m
    _ = Real.exp (-ε * (m : ℝ)) := hpow m
    _ = Real.exp (-(ε * (m : ℝ))) := by congr 1; ring_nf

/-- Finite Occam union bound for iid samples. The preceding theorem derives the fixed-bad-
classifier consistency estimate from product-measure independence and measurable disagreement sets;
this theorem applies that estimate and proves the finite union step and exponential relaxation. -/
@[book_ref "p16-lt-prop-occam"]
theorem bad_consistent_probability_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (H : Finset (X → Bool))
    (c : X → Bool) (ε : ℝ) (m : ℕ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hMeasurable : ∀ h ∈ H, MeasurableSet {x | h x ≠ c x}) :
    (Measure.pi (fun _ : Fin m => μ))
        {S : Fin m → X |
          ∃ h ∈ H, ENNReal.ofReal ε < trueError μ h c ∧ sampleConsistent h c S} ≤
      (H.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(ε * (m : ℝ)))) := by
  have hPower := one_sub_pow_le_exp hε₁ m
  calc
    (Measure.pi (fun _ : Fin m => μ))
        {S : Fin m → X |
          ∃ h ∈ H, ENNReal.ofReal ε < trueError μ h c ∧ sampleConsistent h c S} =
      (Measure.pi (fun _ : Fin m => μ))
        (⋃ h ∈ H, {S : Fin m → X | ENNReal.ofReal ε < trueError μ h c ∧ sampleConsistent h c S}) := by
          congr 1
          ext S
          simp [and_assoc, and_comm]
    _ ≤ ∑ h ∈ H, (Measure.pi (fun _ : Fin m => μ))
          {S : Fin m → X | ENNReal.ofReal ε < trueError μ h c ∧ sampleConsistent h c S} :=
        measure_biUnion_finset_le H _
    _ ≤ ∑ h ∈ H, ENNReal.ofReal ((1 - ε) ^ m) := by
      apply Finset.sum_le_sum
      intro h hh
      by_cases hbad : ENNReal.ofReal ε < trueError μ h c
      · calc
          (Measure.pi (fun _ : Fin m => μ))
              {S : Fin m → X | ENNReal.ofReal ε < trueError μ h c ∧ sampleConsistent h c S} ≤
            (Measure.pi (fun _ : Fin m => μ)) {S : Fin m → X | sampleConsistent h c S} := by
              apply measure_mono
              intro S hS
              exact hS.2
          _ ≤ ENNReal.ofReal ((1 - ε) ^ m) :=
            iid_bad_hypothesis_consistent_bound μ h c ε m hε₀ hε₁ hbad (hMeasurable h hh)
      · have hEmpty :
            {S : Fin m → X | ENNReal.ofReal ε < trueError μ h c ∧ sampleConsistent h c S} = ∅ := by
          ext S
          simp [hbad]
        simp [hEmpty]
    _ = (H.card : ℝ≥0∞) * ENNReal.ofReal ((1 - ε) ^ m) := by simp
    _ ≤ (H.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(ε * (m : ℝ)))) := by
      gcongr

/-- Restricting a set-family classifier class to a finite set means intersecting every
classifier with that set; subsets encode Boolean labeling patterns. -/
@[book_ref "p16-lt-def-vc"]
def restriction {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (C : Finset α) :
    Finset (Finset α) :=
  F.image fun A => C ∩ A

/-- Mathlib's shattering predicate: every subset of `C` occurs as a restriction of a member of `F`. -/
@[book_ref "p16-lt-def-vc"]
def shatters {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (C : Finset α) : Prop :=
  F.Shatters C

/-- Number of distinct binary patterns induced by `F` on the finite ground subset `C`. -/
@[book_ref "p16-lt-def-vc"]
def growthOn {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (C : Finset α) : ℕ :=
  (restriction F C).card

/-- Growth function on a finite ground type: the maximum number of restrictions over all
subsets of cardinality `m` (zero if there is no such subset). -/
@[book_ref "p16-lt-def-vc"]
noncomputable def growthFunction {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (m : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset α)).filter (fun C => C.card = m)).sup (growthOn F)

/-- The maximum cardinality of a finite ground subset shattered by `F`, Mathlib's VC dimension. -/
@[book_ref "p16-lt-def-vc"]
def vcDimension {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : ℕ :=
  F.vcDim

/-- The Sauer–Shelah bound for a finite family of binary patterns on a finite `m`-element
ground set. The first inequality is Pajor's strengthening `|F| ≤ #shattered subsets`; the
second counts the shattered subsets by their sizes, assuming the VC dimension is at most `d`. -/
@[book_ref "p16-lt-lem-sauer-shelah"]
theorem sauer_shelah_bound {α : Type*} [Fintype α] [DecidableEq α]
    (F : Finset (Finset α)) (d : ℕ) (hvc : F.vcDim ≤ d) :
    F.card ≤ F.shatterer.card ∧
      F.shatterer.card ≤ ∑ i ∈ Finset.Iic d, Nat.choose (Fintype.card α) i := by
  constructor
  · exact Finset.card_le_card_shatterer F
  · calc
      F.shatterer.card ≤
          ∑ i ∈ Finset.Iic F.vcDim, Nat.choose (Fintype.card α) i :=
        Finset.card_shatterer_le_sum_vcDim
      _ ≤ ∑ i ∈ Finset.Iic d, Nat.choose (Fintype.card α) i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.Iic_subset_Iic.mpr hvc
        · intro i hi hnot
          exact Nat.zero_le _

/-- The normalized 0–1 training error associated with signed margins: nonpositive margin,
including a zero tie, is counted as a mistake. -/
@[book_ref "p16-lt-thm-adaboost"]
def adaBoostTrainingError {m : ℕ} (margin : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, if margin i ≤ 0 then (1 : ℝ) else 0) / (m : ℝ)

/-- A round's nonnegative weights sum to one, hence define a probability distribution on the finite training set. -/
@[book_ref "p16-lt-thm-adaboost"]
def IsProbabilityWeightVector {m : ℕ} (D : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ D i) ∧ ∑ i, D i = 1

/-- The coefficient prescribed by AdaBoost from a weighted error `ε`. The hypothesis `0 < ε < 1`
is needed for its finite real value. -/
@[book_ref "p16-lt-thm-adaboost"]
noncomputable def adaBoostCoefficient (ε : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 - ε) / ε)

/-- Signed training margin after `T` rounds, `∑ₜ αₜ yᵢ hₜ(xᵢ)`, for a finite training set. -/
@[book_ref "p16-lt-thm-adaboost"]
def adaBoostMargin {m : ℕ} (T : ℕ) (ε : ℕ → ℝ) (label : Fin m → ℝ)
    (weakPrediction : ℕ → Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ t ∈ Finset.range T, adaBoostCoefficient (ε t) * label i * weakPrediction t i

private theorem adaBoost_weight_unroll {m T : ℕ}
    (D : ℕ → Fin m → ℝ) (ε : ℕ → ℝ) (label : Fin m → ℝ)
    (weakPrediction : ℕ → Fin m → ℝ) (Z : ℕ → ℝ)
    (hInitial : ∀ i, D 0 i = 1 / (m : ℝ))
    (hZpos : ∀ t, t < T → 0 < Z t)
    (hUpdate : ∀ t, t < T → ∀ i,
      D (t + 1) i = D t i * Real.exp (-(adaBoostCoefficient (ε t) * label i * weakPrediction t i)) / Z t) :
    ∀ n, n ≤ T → ∀ i,
      D n i * ∏ t ∈ Finset.range n, Z t =
        (1 / (m : ℝ)) * Real.exp
          (-(∑ t ∈ Finset.range n, adaBoostCoefficient (ε t) * label i * weakPrediction t i)) := by
  intro n
  induction n with
  | zero =>
      intro hn i
      rw [hInitial i]
      simp
  | succ n ih =>
      intro hn i
      have hnlt : n < T := by omega
      have hcross :
          D (n + 1) i * Z n =
            D n i * Real.exp (-(adaBoostCoefficient (ε n) * label i * weakPrediction n i)) := by
        rw [hUpdate n hnlt i]
        field_simp [ne_of_gt (hZpos n hnlt)]
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      calc
        D (n + 1) i * ((∏ t ∈ Finset.range n, Z t) * Z n) =
            (D (n + 1) i * Z n) * (∏ t ∈ Finset.range n, Z t) := by ring_nf
        _ = (D n i * Real.exp (-(adaBoostCoefficient (ε n) * label i * weakPrediction n i))) *
              ∏ t ∈ Finset.range n, Z t := by rw [hcross]
        _ = (D n i * ∏ t ∈ Finset.range n, Z t) *
              Real.exp (-(adaBoostCoefficient (ε n) * label i * weakPrediction n i)) := by ring_nf
        _ = (1 / (m : ℝ)) *
              Real.exp (-(∑ t ∈ Finset.range n, adaBoostCoefficient (ε t) * label i * weakPrediction t i)) *
              Real.exp (-(adaBoostCoefficient (ε n) * label i * weakPrediction n i)) := by rw [ih (by omega) i]
        _ = (1 / (m : ℝ)) *
              (Real.exp (-(∑ t ∈ Finset.range n, adaBoostCoefficient (ε t) * label i * weakPrediction t i)) *
                Real.exp (-(adaBoostCoefficient (ε n) * label i * weakPrediction n i))) := by rw [mul_assoc]
        _ = (1 / (m : ℝ)) * Real.exp
              (-(∑ t ∈ Finset.range n, adaBoostCoefficient (ε t) * label i * weakPrediction t i +
                adaBoostCoefficient (ε n) * label i * weakPrediction n i)) := by
              rw [← Real.exp_add]
              congr 1
              have hsumComm :
                  (∑ t ∈ Finset.range n, adaBoostCoefficient (ε t) * label i * weakPrediction t i) =
                    ∑ t ∈ Finset.range n, label i * adaBoostCoefficient (ε t) * weakPrediction t i := by
                apply Finset.sum_congr rfl
                intro t ht
                ring_nf
              rw [hsumComm]
              ring_nf

private theorem adaBoost_weight_is_probability {m T : ℕ}
    (D : ℕ → Fin m → ℝ) (ε : ℕ → ℝ) (label : Fin m → ℝ)
    (weakPrediction : ℕ → Fin m → ℝ) (Z : ℕ → ℝ)
    (hm : 0 < m)
    (hInitial : ∀ i, D 0 i = 1 / (m : ℝ))
    (hZpos : ∀ t, t < T → 0 < Z t)
    (hZsum : ∀ t, t < T → Z t =
      ∑ i : Fin m, D t i * Real.exp (-(adaBoostCoefficient (ε t) * label i * weakPrediction t i)))
    (hUpdate : ∀ t, t < T → ∀ i,
      D (t + 1) i = D t i * Real.exp (-(adaBoostCoefficient (ε t) * label i * weakPrediction t i)) / Z t) :
    ∀ n, n ≤ T → IsProbabilityWeightVector (D n) := by
  intro n
  induction n with
  | zero =>
      intro hn
      constructor
      · intro i
        rw [hInitial i]
        positivity
      · calc
          (∑ i : Fin m, D 0 i) = ∑ i : Fin m, (1 / (m : ℝ)) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hInitial i]
          _ = (m : ℝ) * (1 / (m : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = 1 := by
            have hmReal : 0 < (m : ℝ) := by exact_mod_cast hm
            field_simp [ne_of_gt hmReal]
  | succ n ih =>
      intro hn
      have hnlt : n < T := by omega
      have hnle : n ≤ T := by omega
      constructor
      · intro i
        have hDnonneg : 0 ≤ D n i := (ih hnle).1 i
        rw [hUpdate n hnlt i]
        exact div_nonneg (mul_nonneg hDnonneg (Real.exp_nonneg _)) (hZpos n hnlt).le
      · calc
          (∑ i : Fin m, D (n + 1) i) =
              ∑ i : Fin m, D n i * Real.exp (-(adaBoostCoefficient (ε n) * label i * weakPrediction n i)) / Z n := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hUpdate n hnlt i]
          _ = (∑ i : Fin m, D n i * Real.exp (-(adaBoostCoefficient (ε n) * label i * weakPrediction n i))) / Z n := by
            rw [Finset.sum_div]
          _ = Z n / Z n := by rw [← hZsum n hnlt]
          _ = 1 := by field_simp [ne_of_gt (hZpos n hnlt)]

private theorem adaBoost_potential_identity {m T : ℕ}
    (D : ℕ → Fin m → ℝ) (ε : ℕ → ℝ) (label : Fin m → ℝ)
    (weakPrediction : ℕ → Fin m → ℝ) (Z : ℕ → ℝ)
    (hm : 0 < m)
    (hInitial : ∀ i, D 0 i = 1 / (m : ℝ))
    (hZpos : ∀ t, t < T → 0 < Z t)
    (hZsum : ∀ t, t < T → Z t =
      ∑ i : Fin m, D t i * Real.exp (-(adaBoostCoefficient (ε t) * label i * weakPrediction t i)))
    (hUpdate : ∀ t, t < T → ∀ i,
      D (t + 1) i = D t i * Real.exp (-(adaBoostCoefficient (ε t) * label i * weakPrediction t i)) / Z t) :
    (∑ i : Fin m, Real.exp (-(adaBoostMargin T ε label weakPrediction i))) =
      (m : ℝ) * ∏ t ∈ Finset.range T, Z t := by
  have hDistribution := adaBoost_weight_is_probability D ε label weakPrediction Z hm hInitial hZpos hZsum hUpdate
  have hUnroll := adaBoost_weight_unroll D ε label weakPrediction Z hInitial hZpos hUpdate
  have hFinalMass : ∑ i : Fin m, D T i = 1 := (hDistribution T le_rfl).2
  have hSum :
      (∑ i : Fin m, D T i * (∏ t ∈ Finset.range T, Z t)) =
        ∑ i : Fin m, (1 / (m : ℝ)) * Real.exp (-(adaBoostMargin T ε label weakPrediction i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    simpa [adaBoostMargin] using hUnroll T le_rfl i
  have hFactor :
      (1 / (m : ℝ)) * (∑ i : Fin m, Real.exp (-(adaBoostMargin T ε label weakPrediction i))) =
        ∏ t ∈ Finset.range T, Z t := by
    calc
      (1 / (m : ℝ)) * (∑ i : Fin m, Real.exp (-(adaBoostMargin T ε label weakPrediction i))) =
          ∑ i : Fin m, (1 / (m : ℝ)) * Real.exp (-(adaBoostMargin T ε label weakPrediction i)) := by rw [Finset.mul_sum]
      _ = ∑ i : Fin m, D T i * (∏ t ∈ Finset.range T, Z t) := hSum.symm
      _ = (∑ i : Fin m, D T i) * (∏ t ∈ Finset.range T, Z t) := by rw [Finset.sum_mul]
      _ = ∏ t ∈ Finset.range T, Z t := by rw [hFinalMass]; norm_num
  have hmReal : 0 < (m : ℝ) := by exact_mod_cast hm
  calc
    (∑ i : Fin m, Real.exp (-(adaBoostMargin T ε label weakPrediction i))) =
        (m : ℝ) * ((1 / (m : ℝ)) *
          (∑ i : Fin m, Real.exp (-(adaBoostMargin T ε label weakPrediction i)))) := by field_simp [ne_of_gt hmReal]
    _ = (m : ℝ) * ∏ t ∈ Finset.range T, Z t := by rw [hFactor]
private theorem real_exp_pow_nat (x : ℝ) (n : ℕ) :
    Real.exp x ^ n = Real.exp (x * (n : ℝ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, ← Real.exp_add]
      congr 1
      push_cast
      ring_nf

/-- AdaBoost training-error decay with normalized weights and the round-by-round exponential update.
The model assumes `0 < εₜ ≤ 1/2-γ`, the standard coefficient `αₜ = 1/2 log((1-εₜ)/εₜ)`,
the normalizer formula `Zₜ = 2√(εₜ(1-εₜ))`, and the exact update and normalizer equations.
It proves `Zₜ > 0`, proves each weight vector remains a probability distribution, derives the
unrolled potential identity from the update, and concludes `Lhat ≤ ∏ Zₜ ≤ exp(-2γ²T)`. The
normalizer formula is an explicit hypothesis: this scalar abstraction does not separately encode
the weighted misclassification sum or derive the formula from that sum and the coefficient. -/
@[book_ref "p16-lt-thm-adaboost"]
theorem adaBoost_training_error_decay {m T : ℕ} (γ : ℝ)
    (ε Z : ℕ → ℝ) (label : Fin m → ℝ) (weakPrediction : ℕ → Fin m → ℝ)
    (D : ℕ → Fin m → ℝ)
    (hm : 0 < m) (hγ₀ : 0 ≤ γ) (hγhalf : γ ≤ 1 / 2)
    (hWeak : ∀ t, t < T → 0 < ε t ∧ ε t ≤ 1 / 2 - γ)
    (hNormalizer : ∀ t, t < T → Z t = 2 * Real.sqrt (ε t * (1 - ε t)))
    (hInitial : ∀ i, D 0 i = 1 / (m : ℝ))
    (hZsum : ∀ t, t < T → Z t =
      ∑ i : Fin m, D t i * Real.exp (-(adaBoostCoefficient (ε t) * label i * weakPrediction t i)))
    (hUpdate : ∀ t, t < T → ∀ i,
      D (t + 1) i = D t i * Real.exp (-(adaBoostCoefficient (ε t) * label i * weakPrediction t i)) / Z t) :
    adaBoostTrainingError (adaBoostMargin T ε label weakPrediction) ≤
        ∏ t ∈ Finset.range T, Z t ∧
      (∏ t ∈ Finset.range T, Z t) ≤ Real.exp (-(2 * γ ^ 2 * (T : ℝ))) := by
  have hmReal : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmRealNonneg : 0 ≤ (m : ℝ) := hmReal.le
  have hZpos : ∀ t, t < T → 0 < Z t := by
    intro t ht
    obtain ⟨hεpos, hεupper⟩ := hWeak t ht
    have hεhalf : ε t ≤ 1 / 2 := by linarith [hγ₀]
    have hsubpos : 0 < 1 - ε t := by linarith
    have hqpos : 0 < ε t * (1 - ε t) := mul_pos hεpos hsubpos
    rw [hNormalizer t ht]
    positivity
  have hPotential := adaBoost_potential_identity D ε label weakPrediction Z hm hInitial hZpos hZsum hUpdate
  have hTrainSum :
      (∑ i : Fin m, if adaBoostMargin T ε label weakPrediction i ≤ 0 then (1 : ℝ) else 0) ≤
        ∑ i : Fin m, Real.exp (-(adaBoostMargin T ε label weakPrediction i)) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hmargin : adaBoostMargin T ε label weakPrediction i ≤ 0
    · simp [hmargin]
    · simp [hmargin]
      positivity
  have hTrain : adaBoostTrainingError (adaBoostMargin T ε label weakPrediction) ≤
      ∏ t ∈ Finset.range T, Z t := by
    unfold adaBoostTrainingError
    calc
      (∑ i : Fin m, if adaBoostMargin T ε label weakPrediction i ≤ 0 then (1 : ℝ) else 0) / (m : ℝ) ≤
          (∑ i : Fin m, Real.exp (-(adaBoostMargin T ε label weakPrediction i))) / (m : ℝ) :=
        div_le_div_of_nonneg_right hTrainSum hmRealNonneg
      _ = ∏ t ∈ Finset.range T, Z t := by
        rw [hPotential]
        field_simp
  have hStep : ∀ t, t < T → 0 ≤ Z t ∧ Z t ≤ Real.exp (-(2 * γ ^ 2)) := by
    intro t ht
    obtain ⟨hε₀, hεupper⟩ := hWeak t ht
    have hεhalf : ε t ≤ 1 / 2 := by linarith [hγ₀]
    have hsubnonneg : 0 ≤ 1 - ε t := by linarith
    have hqnonneg : 0 ≤ ε t * (1 - ε t) := mul_nonneg hε₀.le hsubnonneg
    let b : ℝ := 1 / 2 - γ
    have hb0 : 0 ≤ b := by dsimp [b]; exact sub_nonneg.mpr hγhalf
    have hbhalf : b ≤ 1 / 2 := by dsimp [b]; linarith [hγ₀]
    have hba : ε t ≤ b := by dsimp [b]; exact hεupper
    have hsum : 0 ≤ 1 - (ε t + b) := by
      have := hεhalf
      linarith [hb0, hba]
    have hProduct : ε t * (1 - ε t) ≤ b * (1 - b) := by
      have hdiff := mul_nonneg (show 0 ≤ b - ε t by linarith) hsum
      nlinarith [hdiff]
    have hRadicand : 4 * (ε t * (1 - ε t)) ≤ 1 - 4 * γ ^ 2 := by
      dsimp [b] at hProduct
      nlinarith [hProduct]
    have hExpSquare : Real.exp (-(2 * γ ^ 2)) ^ 2 = Real.exp (-(4 * γ ^ 2)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring_nf
    have hExpLinear : 1 - 4 * γ ^ 2 ≤ Real.exp (-(4 * γ ^ 2)) := by
      have h := Real.add_one_le_exp (-(4 * γ ^ 2))
      linarith
    have hSqrtExp : Real.sqrt (1 - 4 * γ ^ 2) ≤ Real.exp (-(2 * γ ^ 2)) := by
      rw [Real.sqrt_le_left (Real.exp_nonneg _)]
      rw [hExpSquare]
      exact hExpLinear
    have hZnonneg : 0 ≤ Z t := (hZpos t ht).le
    have hZbound : Z t ≤ Real.exp (-(2 * γ ^ 2)) := by
      rw [hNormalizer t ht]
      calc
        2 * Real.sqrt (ε t * (1 - ε t)) =
            Real.sqrt (4 * (ε t * (1 - ε t))) := by
          calc
            2 * Real.sqrt (ε t * (1 - ε t)) =
                Real.sqrt (4 : ℝ) * Real.sqrt (ε t * (1 - ε t)) := by norm_num
            _ = Real.sqrt (4 * (ε t * (1 - ε t))) := by
              rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        _ ≤ Real.sqrt (1 - 4 * γ ^ 2) := Real.sqrt_le_sqrt hRadicand
        _ ≤ Real.exp (-(2 * γ ^ 2)) := hSqrtExp
    exact ⟨hZnonneg, hZbound⟩
  have hProductBound :
      (∏ t ∈ Finset.range T, Z t) ≤ ∏ t ∈ Finset.range T, Real.exp (-(2 * γ ^ 2)) := by
    apply Finset.prod_le_prod₀
    · intro t ht
      exact (hStep t (Finset.mem_range.mp ht)).1
    · intro t ht
      exact (hStep t (Finset.mem_range.mp ht)).2
  have hConstantProduct :
      (∏ t ∈ Finset.range T, Real.exp (-(2 * γ ^ 2))) =
        Real.exp (-(2 * γ ^ 2 * (T : ℝ))) := by
    calc
      (∏ t ∈ Finset.range T, Real.exp (-(2 * γ ^ 2))) =
          Real.exp (-(2 * γ ^ 2)) ^ T := by simp
      _ = Real.exp (-(2 * γ ^ 2) * (T : ℝ)) := real_exp_pow_nat _ _
      _ = Real.exp (-(2 * γ ^ 2 * (T : ℝ))) := by congr 1; ring_nf
  exact ⟨hTrain, hProductBound.trans_eq hConstantProduct⟩

end



end TheoreticalComputerScience.LearningTheory

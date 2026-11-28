module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib
public meta import WebMeta



@[expose]
public section

namespace ProbabilityStatistics.ProbabilitySpaces

-- BEGIN: ps-prob-finite
/-- A probability mass function on a finite type, expressed as nonnegative real
weights whose sum over the whole type is one. -/
structure FiniteProbability (α : Type*) [Fintype α] where
  weight : α → ℝ
  weight_nonneg : ∀ a, 0 ≤ weight a
  total_one : ∑ a, weight a = 1

namespace FiniteProbability

variable {α : Type*} [Fintype α]

/-- Probability assigned by a finite probability mass function to an event. -/
noncomputable def eventProbability (p : FiniteProbability α) (s : Finset α) : ℝ := by
  classical
  exact ∑ a, if a ∈ s then p.weight a else 0

/-- Every event has nonnegative probability. -/
theorem eventProbability_nonneg (p : FiniteProbability α) (s : Finset α) :
    0 ≤ p.eventProbability s := by
  classical
  unfold eventProbability
  apply Finset.sum_nonneg
  intro a _
  split_ifs with h
  · exact p.weight_nonneg a
  · exact le_rfl

/-- Event probability is at most one, by comparison with the total mass. -/
theorem eventProbability_le_one (p : FiniteProbability α) (s : Finset α) :
    p.eventProbability s ≤ 1 := by
  classical
  unfold eventProbability
  calc
    (∑ a, if a ∈ s then p.weight a else 0) ≤ ∑ a, p.weight a := by
      apply Finset.sum_le_sum
      intro a _
      split_ifs with h
      · exact le_rfl
      · exact p.weight_nonneg a
    _ = 1 := p.total_one

end FiniteProbability
-- END: ps-prob-finite

end ProbabilityStatistics.ProbabilitySpaces



@[expose] public section

namespace ProbabilityStatistics.ProbabilitySpaces

open MeasureTheory
open Filter
open scoped ENNReal Topology MeasureTheory ProbabilityTheory

/-- A measurable space equipped with a probability measure. -/
@[book_ref "ps-u1-def-space"]
abbrev ProbabilitySpace (Ω : Type*) [MeasurableSpace Ω] := MeasureTheory.ProbabilityMeasure Ω

/-- A random variable is a measurable map into its stated measurable target. -/
@[book_ref "ps-u1-def-rv"]
def RandomVariable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (X : Ω → S) : Prop := Measurable X

/-- Equality of measurable random variables outside a probability-zero event. -/
@[book_ref "ps-u1-def-rv"]
def AlmostSurelyEqual {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : ProbabilitySpace Ω) (X Y : Ω → S) (_hX : Measurable X) (_hY : Measurable Y) : Prop :=
  X =ᵐ[(P : Measure Ω)] Y

/-- The distribution of a measurable random variable, as a probability measure. -/
@[book_ref "ps-u1-def-law"]
noncomputable def distribution {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : ProbabilitySpace Ω) (X : Ω → S) (_hX : Measurable X) : ProbabilitySpace S :=
  ⟨Measure.map X (P : Measure Ω), inferInstance⟩

/-- The joint law of two measurable random variables. -/
@[book_ref "ps-u1-def-law"]
noncomputable def jointLaw {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] (P : ProbabilitySpace Ω) (X : Ω → S) (Y : Ω → T)
    (_hX : Measurable X) (_hY : Measurable Y) : ProbabilitySpace (S × T) :=
  ⟨Measure.map (fun ω => (X ω, Y ω)) (P : Measure Ω), inferInstance⟩

/-- Pushforward of an interval-supported density through an injective branch, expressed using its inverse derivative. -/
theorem map_withDensity_interval_inverse_deriv {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J)
    (g h f f' : ℝ → ℝ) (hg : Measurable g) (hMaps : ∀ x ∈ I, g x ∈ J)
    (hInvRange : ∀ y ∈ J, h y ∈ I)
    (hInvLeft : ∀ x ∈ I, h (g x) = x) (hInvRight : ∀ y ∈ J, g (h y) = y)
    (hfNonneg : ∀ x ∈ I, 0 ≤ f x)
    (hDeriv : ∀ y ∈ J, HasDerivWithinAt h (f' y) J y) :
    Measure.map g (volume.withDensity (I.indicator fun x => ENNReal.ofReal (f x))) =
      volume.withDensity (J.indicator fun y => ENNReal.ofReal (f (h y) * |f' y|)) := by
  classical
  refine Measure.ext fun B hB => ?_
  rw [Measure.map_apply_of_aemeasurable hg.aemeasurable hB]
  rw [withDensity_apply _ (hg hB), withDensity_apply _ hB]
  rw [MeasureTheory.setLIntegral_indicator hI, MeasureTheory.setLIntegral_indicator hJ]
  have hImage : h '' (J ∩ B) = I ∩ g ⁻¹' B := by
    ext x
    constructor
    · rintro ⟨y, ⟨hyJ, hyB⟩, rfl⟩
      exact ⟨hInvRange y hyJ, by simpa [hInvRight y hyJ] using hyB⟩
    · rintro ⟨hxI, hxB⟩
      exact ⟨g x, ⟨hMaps x hxI, hxB⟩, hInvLeft x hxI⟩
  rw [← hImage]
  have hInjective : Set.InjOn h (J ∩ B) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have h := congrArg g hEq
    simpa [hInvRight y₁ hy₁.1, hInvRight y₂ hy₂.1] using h
  calc
    ∫⁻ x in h '' (J ∩ B), ENNReal.ofReal (f x) ∂volume =
        ∫⁻ y in J ∩ B, ENNReal.ofReal |f' y| * ENNReal.ofReal (f (h y)) ∂volume :=
      MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul (hJ.inter hB)
        (fun y hy => (hDeriv y hy.1).mono Set.inter_subset_left) hInjective _
    _ = ∫⁻ y in J ∩ B, ENNReal.ofReal (f (h y) * |f' y|) ∂volume := by
      apply MeasureTheory.setLIntegral_congr_fun (hJ.inter hB)
      intro y hy
      calc
        ENNReal.ofReal |f' y| * ENNReal.ofReal (f (h y)) =
            ENNReal.ofReal (f (h y)) * ENNReal.ofReal |f' y| := mul_comm _ _
        _ = ENNReal.ofReal (f (h y) * |f' y|) :=
          (ENNReal.ofReal_mul (p := f (h y)) (q := |f' y|)
            (hfNonneg (h y) (hInvRange y hy.1))).symm

/-- Split an interval density almost everywhere across finitely many disjoint measurable branches. -/
theorem indicator_eq_sum_of_finite_partition_ae {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Set ℝ) (S : ι → Set ℝ) (f : ℝ → ℝ≥0∞)
    (hSubset : ∀ i, S i ⊆ I)
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hCover : volume (I \ ⋃ i, S i) = 0) :
    I.indicator f =ᵐ[volume] (fun x => ∑ i, (S i).indicator f x) := by
  classical
  have hGood : ∀ᵐ x ∂volume, x ∉ I \ ⋃ i, S i := by
    simpa only [ae_iff, Set.mem_ofPred_eq, not_not, Set.ofPred_mem_eq] using hCover
  filter_upwards [hGood] with x hx
  by_cases hxI : x ∈ I
  · have hxUnion : x ∈ ⋃ i, S i := by
      by_contra hNot
      exact hx ⟨hxI, hNot⟩
    rcases Set.mem_iUnion.mp hxUnion with ⟨k, hk⟩
    have hSum : (∑ j, (S j).indicator f x) = f x := by
      calc
        (∑ j, (S j).indicator f x) = ∑ j, if j = k then f x else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hjk : j = k
          · subst j
            simp [hk]
          · have hxj : x ∉ S j := by
              intro hmem
              exact (Set.disjoint_left.mp (hDisjoint j k hjk)) hmem hk
            simp [hxj, hjk]
        _ = f x := by simp
    simp [hxI, hSum]
  · have hxBranches : ∀ i, x ∉ S i := by
      intro i hi
      exact hxI (hSubset i hi)
    simp [hxI, hxBranches]

/-- A total inverse of `g` on `J`, chosen arbitrarily off its range interval. -/
noncomputable def intervalInverse {I J : Set ℝ} (g : ℝ → ℝ) (hBij : Set.BijOn g I J) : ℝ → ℝ := by
  classical
  exact fun y => if hy : y ∈ J then Classical.choose (hBij.surjOn hy) else 0

theorem intervalInverse_mem {I J : Set ℝ} (g : ℝ → ℝ) (hBij : Set.BijOn g I J)
    {y : ℝ} (hy : y ∈ J) : intervalInverse g hBij y ∈ I := by
  simp only [intervalInverse, dite_eq_left hy]
  exact (Classical.choose_spec (hBij.surjOn hy)).1

theorem intervalInverse_right_inv {I J : Set ℝ} (g : ℝ → ℝ) (hBij : Set.BijOn g I J)
    {y : ℝ} (hy : y ∈ J) : g (intervalInverse g hBij y) = y := by
  simp only [intervalInverse, dite_eq_left hy]
  exact (Classical.choose_spec (hBij.surjOn hy)).2

theorem intervalInverse_left_inv {I J : Set ℝ} (g : ℝ → ℝ) (hBij : Set.BijOn g I J)
    {x : ℝ} (hx : x ∈ I) : intervalInverse g hBij (g x) = x := by
  have hy : g x ∈ J := hBij.mapsTo hx
  simp only [intervalInverse, dite_eq_left hy]
  have hspec := Classical.choose_spec (hBij.surjOn hy)
  exact hBij.injOn hspec.1 hx hspec.2

/-- On an open source interval, the inverse of a `C¹` bijection with nonzero derivative has the reciprocal derivative. -/
theorem intervalInverse_hasDerivAt {I J : Set ℝ} (g : ℝ → ℝ) (hBij : Set.BijOn g I J)
    (hI : IsOpen I) (hC1 : ContDiffOn ℝ 1 g I) (hD : ∀ x ∈ I, deriv g x ≠ 0) :
    ∀ y ∈ J, HasDerivAt (intervalInverse g hBij)
      ((deriv g (intervalInverse g hBij y))⁻¹) y := by
  intro y hy
  let h := intervalInverse g hBij
  let x := h y
  have hxI : x ∈ I := intervalInverse_mem g hBij hy
  have hxy : g x = y := intervalInverse_right_inv g hBij hy
  have hLocal : ∀ᶠ z in 𝓝 x, h (g z) = z := by
    filter_upwards [hI.mem_nhds hxI] with z hz
    exact intervalInverse_left_inv g hBij hz
  have hStrict : HasStrictDerivAt g (deriv g x) x :=
    (hC1 x hxI).contDiffAt (hI.mem_nhds hxI) |>.hasStrictDerivAt one_ne_zero
  have hInverseStrict : HasStrictDerivAt h (deriv g x)⁻¹ (g x) :=
    hStrict.to_local_left_inverse (g := h) (hD x hxI) hLocal
  have hInverseDeriv : HasDerivAt h (deriv g x)⁻¹ (g x) := hInverseStrict.hasDerivAt
  rw [hxy] at hInverseDeriv
  simpa [h, x] using hInverseDeriv

/-- The inverse Jacobian is the reciprocal of the original derivative in absolute value. -/
theorem intervalInverse_abs_deriv_eq_inv {I J : Set ℝ} (g : ℝ → ℝ)
    (hBij : Set.BijOn g I J) (hI : IsOpen I) (hC1 : ContDiffOn ℝ 1 g I)
    (hD : ∀ x ∈ I, deriv g x ≠ 0) {y : ℝ} (hy : y ∈ J) :
    |deriv (intervalInverse g hBij) y| =
      (|deriv g (intervalInverse g hBij y)|)⁻¹ := by
  rw [(intervalInverse_hasDerivAt g hBij hI hC1 hD y hy).deriv, abs_inv]

/-- The chosen inverse is measurable when it is differentiable throughout its measurable target. -/
theorem intervalInverse_measurable {I J : Set ℝ} (g : ℝ → ℝ) (hBij : Set.BijOn g I J)
    (hJ : MeasurableSet J) (d : ℝ → ℝ) (hDeriv : ∀ y ∈ J, HasDerivAt (intervalInverse g hBij) (d y) y) :
    Measurable (intervalInverse g hBij) := by
  classical
  let h := intervalInverse g hBij
  have hContinuous : ContinuousOn h J := fun y hy => (hDeriv y hy).continuousAt.continuousWithinAt
  have hPiecewise : J.piecewise h 0 = h := by
    funext y
    by_cases hy : y ∈ J
    · simp [hy, h]
    · simp [hy, h, intervalInverse]
  change Measurable h
  rw [← hPiecewise]
  exact hContinuous.measurable_piecewise continuousOn_const hJ

/-- A measurable one-to-one `C¹` change of variables sends an interval density to the inverse-Jacobian density. -/
@[book_ref "ps-u1-prop-change-variable"]
theorem changeOfVariables_density_bijective {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilitySpace Ω) (X : Ω → ℝ) (hX : Measurable X)
    (I J : Set ℝ) (hI : IsOpen I) (hJ : IsOpen J)
    (g : ℝ → ℝ) (hg : Measurable g) (hBij : Set.BijOn g I J)
    (hC1 : ContDiffOn ℝ 1 g I) (hD : ∀ x ∈ I, deriv g x ≠ 0)
    (f : ℝ → ℝ) (hf : Measurable f) (hfNonneg : ∀ x ∈ I, 0 ≤ f x)
    (hLaw : Measure.map X (P : Measure Ω) =
      volume.withDensity (I.indicator fun x => ENNReal.ofReal (f x))) :
    Measurable (J.indicator fun y => ENNReal.ofReal
      (f (intervalInverse g hBij y) * |deriv (intervalInverse g hBij) y|)) ∧
    Measure.map (g ∘ X) (P : Measure Ω) = volume.withDensity (J.indicator fun y => ENNReal.ofReal
      (f (intervalInverse g hBij y) * |deriv (intervalInverse g hBij) y|)) := by
  let h := intervalInverse g hBij
  have hDerivAt : ∀ y ∈ J, HasDerivAt h ((deriv g (h y))⁻¹) y := by
    intro y hy
    exact intervalInverse_hasDerivAt g hBij hI hC1 hD y hy
  have hMeas : Measurable h :=
    intervalInverse_measurable g hBij hJ.measurableSet (fun y => (deriv g (h y))⁻¹) hDerivAt
  have hDerivWithin : ∀ y ∈ J, HasDerivWithinAt h (deriv h y) J y := by
    intro y hy
    have hAt := hDerivAt y hy
    have hDerivEq : deriv h y = (deriv g (h y))⁻¹ := hAt.deriv
    rw [hDerivEq]
    exact hAt.hasDerivWithinAt
  have hDensityMeas : Measurable (J.indicator fun y => ENNReal.ofReal
      (f (h y) * |deriv h y|)) := by
    apply Measurable.indicator
    · fun_prop
    · exact hJ.measurableSet
  constructor
  · simpa [h] using hDensityMeas
  · calc
      Measure.map (g ∘ X) (P : Measure Ω) = Measure.map g (Measure.map X (P : Measure Ω)) :=
        (Measure.map_map hg hX).symm
      _ = Measure.map g (volume.withDensity (I.indicator fun x => ENNReal.ofReal (f x))) := by
        rw [hLaw]
      _ = volume.withDensity (J.indicator fun y => ENNReal.ofReal (f (h y) * |deriv h y|)) :=
        map_withDensity_interval_inverse_deriv hI.measurableSet hJ.measurableSet g h f (deriv h)
          hg (fun x hx => hBij.mapsTo hx) (fun y hy => intervalInverse_mem g hBij hy)
          (fun x hx => intervalInverse_left_inv g hBij hx)
          (fun y hy => intervalInverse_right_inv g hBij hy) hfNonneg hDerivWithin

/-- A finite measurable partition into injective `C¹` branches transforms a density into the sum
of the branchwise inverse-Jacobian densities. The source partition may omit a volume-null set. -/
theorem changeOfVariables_density_finite_branches {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilitySpace Ω) (X : Ω → ℝ) (hX : Measurable X)
    (I : Set ℝ) (g : ℝ → ℝ) (hg : Measurable g)
    (f : ℝ → ℝ) (hf : Measurable f) (hfNonneg : ∀ x ∈ I, 0 ≤ f x)
    (hLaw : Measure.map X (P : Measure Ω) =
      volume.withDensity (I.indicator fun x => ENNReal.ofReal (f x)))
    (m : ℕ) (S J : Fin m → Set ℝ)
    (hSOpen : ∀ k, IsOpen (S k)) (hJOpen : ∀ k, IsOpen (J k))
    (hSubset : ∀ k, S k ⊆ I)
    (hDisjoint : ∀ k l, k ≠ l → Disjoint (S k) (S l))
    (hCover : volume (I \ ⋃ k, S k) = 0)
    (hBij : ∀ k, Set.BijOn g (S k) (J k))
    (hC1 : ∀ k, ContDiffOn ℝ 1 g (S k))
    (hD : ∀ k x, x ∈ S k → deriv g x ≠ 0) :
    Measurable (fun y : ℝ => ∑ k : Fin m, (J k).indicator (fun z => ENNReal.ofReal
      (f (intervalInverse g (hBij k) z) * |deriv (intervalInverse g (hBij k)) z|)) y) ∧
    Measure.map (g ∘ X) (P : Measure Ω) = volume.withDensity (fun y : ℝ => ∑ k : Fin m,
      (J k).indicator (fun z => ENNReal.ofReal
        (f (intervalInverse g (hBij k) z) * |deriv (intervalInverse g (hBij k)) z|)) y) := by
  classical
  let q : Fin m → ℝ → ℝ≥0∞ := fun k y => (J k).indicator (fun z => ENNReal.ofReal
    (f (intervalInverse g (hBij k) z) * |deriv (intervalInverse g (hBij k)) z|)) y
  let qsrc : Fin m → ℝ → ℝ≥0∞ := fun k x =>
    (S k).indicator (fun x => ENNReal.ofReal (f x)) x
  have hQMeas (k : Fin m) : Measurable (q k) := by
    let h := intervalInverse g (hBij k)
    have hDerivAt : ∀ y ∈ J k, HasDerivAt h ((deriv g (h y))⁻¹) y := by
      intro y hy
      exact intervalInverse_hasDerivAt g (hBij k) (hSOpen k) (hC1 k) (hD k) y hy
    have hMeas : Measurable h :=
      intervalInverse_measurable g (hBij k) (hJOpen k).measurableSet
        (fun y => (deriv g (h y))⁻¹) hDerivAt
    have hDerivWithin : ∀ y ∈ J k, HasDerivWithinAt h (deriv h y) (J k) y := by
      intro y hy
      have hAt := hDerivAt y hy
      have hDerivEq : deriv h y = (deriv g (h y))⁻¹ := hAt.deriv
      rw [hDerivEq]
      exact hAt.hasDerivWithinAt
    have hDensityMeas : Measurable ((J k).indicator fun y => ENNReal.ofReal
        (f (h y) * |deriv h y|)) := by
      apply Measurable.indicator
      · fun_prop
      · exact (hJOpen k).measurableSet
    simpa [q, h] using hDensityMeas
  have hQSrcMeas (k : Fin m) : Measurable (qsrc k) := by
    apply Measurable.indicator
    · fun_prop
    · exact (hSOpen k).measurableSet
  have hPartition := indicator_eq_sum_of_finite_partition_ae I S
    (fun x => ENNReal.ofReal (f x)) hSubset hDisjoint hCover
  have hPartitionTsum : (I.indicator fun x => ENNReal.ofReal (f x)) =ᵐ[volume]
      (fun x => ∑' k : Fin m, qsrc k x) := by
    filter_upwards [hPartition] with x hx
    calc
      I.indicator (fun x => ENNReal.ofReal (f x)) x =
          ∑ k : Fin m, (S k).indicator (fun x => ENNReal.ofReal (f x)) x := hx
      _ = ∑' k : Fin m, qsrc k x := by
        simpa only [qsrc] using
          (tsum_fintype (fun k : Fin m => (S k).indicator (fun x => ENNReal.ofReal (f x)) x)).symm
  have hSource : volume.withDensity (I.indicator fun x => ENNReal.ofReal (f x)) =
      Measure.sum (fun k : Fin m => volume.withDensity (qsrc k)) := by
    calc
      volume.withDensity (I.indicator fun x => ENNReal.ofReal (f x)) =
          volume.withDensity (fun x => ∑' k : Fin m, qsrc k x) :=
        withDensity_congr_ae hPartitionTsum
      _ = volume.withDensity (∑' k : Fin m, qsrc k) := by
        congr 1
        funext x
        exact (Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable)).symm
      _ = Measure.sum (fun k : Fin m => volume.withDensity (qsrc k)) :=
        withDensity_tsum (μ := volume) (f := qsrc) hQSrcMeas
  have hBranchMap (k : Fin m) :
      Measure.map g (volume.withDensity (qsrc k)) = volume.withDensity (q k) := by
    let h := intervalInverse g (hBij k)
    have hDerivAt : ∀ y ∈ J k, HasDerivAt h ((deriv g (h y))⁻¹) y := by
      intro y hy
      exact intervalInverse_hasDerivAt g (hBij k) (hSOpen k) (hC1 k) (hD k) y hy
    have hDerivWithin : ∀ y ∈ J k, HasDerivWithinAt h (deriv h y) (J k) y := by
      intro y hy
      have hAt := hDerivAt y hy
      have hDerivEq : deriv h y = (deriv g (h y))⁻¹ := hAt.deriv
      rw [hDerivEq]
      exact hAt.hasDerivWithinAt
    change Measure.map g (volume.withDensity
        ((S k).indicator fun x => ENNReal.ofReal (f x))) =
      volume.withDensity ((J k).indicator fun y => ENNReal.ofReal
        (f (h y) * |deriv h y|))
    exact map_withDensity_interval_inverse_deriv (hSOpen k).measurableSet
        (hJOpen k).measurableSet g h f (deriv h) hg
        (fun x hx => (hBij k).mapsTo hx)
        (fun y hy => intervalInverse_mem g (hBij k) hy)
        (fun x hx => intervalInverse_left_inv g (hBij k) hx)
        (fun y hy => intervalInverse_right_inv g (hBij k) hy)
        (fun x hx => hfNonneg x (hSubset k hx)) hDerivWithin
  have hOutputMeas : Measurable (fun y : ℝ => ∑ k : Fin m, q k y) :=
    Finset.measurable_sum Finset.univ (fun k hk => hQMeas k)
  have hMapDensity : Measure.map g (volume.withDensity (I.indicator fun x => ENNReal.ofReal (f x))) =
      volume.withDensity (fun y : ℝ => ∑ k : Fin m, q k y) := by
    calc
      Measure.map g (volume.withDensity (I.indicator fun x => ENNReal.ofReal (f x))) =
          Measure.map g (Measure.sum (fun k : Fin m => volume.withDensity (qsrc k))) :=
        congrArg (Measure.map g) hSource
      _ = Measure.sum (fun k : Fin m => Measure.map g (volume.withDensity (qsrc k))) :=
        Measure.map_sum hg.aemeasurable
      _ = Measure.sum (fun k : Fin m => volume.withDensity (q k)) := by
        congr 1
        funext k
        exact hBranchMap k
      _ = volume.withDensity (∑' k : Fin m, q k) :=
        (withDensity_tsum (μ := volume) (f := q) hQMeas).symm
      _ = volume.withDensity (fun y => ∑' k : Fin m, q k y) := by
        congr 1
        funext y
        exact Pi.tsum_apply (Pi.summable.2 fun _ => ENNReal.summable)
      _ = volume.withDensity (fun y => ∑ k : Fin m, q k y) := by
        congr 1
        funext y
        exact tsum_fintype (fun k : Fin m => q k y)
  constructor
  · simpa [q] using hOutputMeas
  · calc
      Measure.map (g ∘ X) (P : Measure Ω) = Measure.map g (Measure.map X (P : Measure Ω)) :=
        (Measure.map_map hg hX).symm
      _ = Measure.map g (volume.withDensity (I.indicator fun x => ENNReal.ofReal (f x))) := by
        rw [hLaw]
      _ = volume.withDensity (fun y : ℝ => ∑ k : Fin m, q k y) := hMapDensity

/-- The fiber on the covered source branches is exactly the finite set of active inverse-branch
values. -/
noncomputable def finiteBranchActiveFinset {m : ℕ} (J : Fin m → Set ℝ) (y : ℝ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun k => y ∈ J k

noncomputable def finiteBranchFiberFinset {m : ℕ} (g : ℝ → ℝ) (S J : Fin m → Set ℝ)
    (hBij : ∀ k, Set.BijOn g (S k) (J k)) (y : ℝ) : Finset ℝ := by
  classical
  exact (finiteBranchActiveFinset J y).image
    (fun k => intervalInverse g (hBij k) y)

/-- The full fiber inside `I`, including the finite exceptional endpoint set. -/
noncomputable def finiteBranchFullFiberFinset {m : ℕ} (g : ℝ → ℝ)
    (S J : Fin m → Set ℝ) (hBij : ∀ k, Set.BijOn g (S k) (J k))
    (E : Set ℝ) (hEfinite : E.Finite) (y : ℝ) : Finset ℝ := by
  classical
  exact finiteBranchFiberFinset g S J hBij y ∪
    (hEfinite.subset (Set.inter_subset_left : (E ∩ g ⁻¹' {y}) ⊆ E)).toFinset

theorem finiteBranches_fiber_eq_image {m : ℕ} (g : ℝ → ℝ) (S J : Fin m → Set ℝ)
    (hBij : ∀ k, Set.BijOn g (S k) (J k)) (y : ℝ) :
    {x : ℝ | g x = y ∧ x ∈ ⋃ k, S k} =
      (finiteBranchFiberFinset g S J hBij y : Set ℝ) := by
  classical
  change {x : ℝ | g x = y ∧ x ∈ ⋃ k, S k} =
    ((finiteBranchActiveFinset J y).image
      (fun k => intervalInverse g (hBij k) y) : Finset ℝ)
  ext x
  constructor
  · rintro ⟨hgy, hxS⟩
    rcases Set.mem_iUnion.mp hxS with ⟨k, hxk⟩
    have hy : y ∈ J k := by
      rw [← hgy]
      exact (hBij k).mapsTo hxk
    have hinv : intervalInverse g (hBij k) y = x := by
      rw [← hgy]
      exact intervalInverse_left_inv g (hBij k) hxk
    exact Finset.mem_image.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hy⟩, hinv⟩
  · intro hx
    rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    rcases Finset.mem_filter.mp hk with ⟨_, hy⟩
    exact ⟨intervalInverse_right_inv g (hBij k) hy,
      Set.mem_iUnion.mpr ⟨k, intervalInverse_mem g (hBij k) hy⟩⟩

/-- Under a finite exceptional endpoint set covering the omitted source points, the full fiber in
`I` is finite and is represented by the regular branch points together with the endpoint points. -/
theorem finiteBranches_full_fiber_eq {m : ℕ} (g : ℝ → ℝ) (I : Set ℝ)
    (S J : Fin m → Set ℝ) (hSubset : ∀ k, S k ⊆ I)
    (hBij : ∀ k, Set.BijOn g (S k) (J k))
    (E : Set ℝ) (hESubset : E ⊆ I) (hRemainder : I \ ⋃ k, S k ⊆ E)
    (hEfinite : E.Finite) (y : ℝ) :
    {x : ℝ | g x = y ∧ x ∈ I} =
      (finiteBranchFullFiberFinset g S J hBij E hEfinite y : Set ℝ) := by
  classical
  ext x
  constructor
  · rintro ⟨hgy, hxI⟩
    by_cases hxS : x ∈ ⋃ k, S k
    · have hxBranch : x ∈ (finiteBranchFiberFinset g S J hBij y : Set ℝ) := by
        rw [← finiteBranches_fiber_eq_image g S J hBij y]
        exact ⟨hgy, hxS⟩
      simp [finiteBranchFullFiberFinset, hxBranch]
    · have hxE : x ∈ E := hRemainder ⟨hxI, hxS⟩
      have hxException : x ∈ E ∩ g ⁻¹' {y} := ⟨hxE, by simp [hgy]⟩
      simp [finiteBranchFullFiberFinset, hxException]
  · intro hx
    change x ∈ finiteBranchFullFiberFinset g S J hBij E hEfinite y at hx
    simp [finiteBranchFullFiberFinset] at hx
    rcases hx with hxBranch | hxRemainder
    · have hxFiber : x ∈ {x : ℝ | g x = y ∧ x ∈ ⋃ k, S k} := by
        rw [finiteBranches_fiber_eq_image g S J hBij y]
        exact hxBranch
      rcases hxFiber with ⟨hgy, hxS⟩
      rcases Set.mem_iUnion.mp hxS with ⟨k, hxk⟩
      exact ⟨hgy, hSubset k hxk⟩
    · rcases hxRemainder with ⟨hxE, hgy⟩
      exact ⟨hgy, hESubset hxE⟩

/-- Summing a branchwise Jacobian contribution over active branches is the same finite sum over
the corresponding fiber points. -/
theorem finiteBranches_fiber_sum_eq {m : ℕ} (g f : ℝ → ℝ) (S J : Fin m → Set ℝ)
    (hBij : ∀ k, Set.BijOn g (S k) (J k))
    (hDisjoint : ∀ k l, k ≠ l → Disjoint (S k) (S l)) (y : ℝ) :
    ∑ x ∈ finiteBranchFiberFinset g S J hBij y,
      ENNReal.ofReal (f x / |deriv g x|) =
    ∑ k : Fin m, (J k).indicator (fun z => ENNReal.ofReal
      (f (intervalInverse g (hBij k) z) / |deriv g (intervalInverse g (hBij k) z)|)) y := by
  classical
  let active := finiteBranchActiveFinset J y
  let inv : Fin m → ℝ := fun k => intervalInverse g (hBij k) y
  have hInj : Set.InjOn inv (active : Set (Fin m)) := by
    intro k hk l hl hEq
    rcases Finset.mem_filter.mp hk with ⟨_, hyK⟩
    rcases Finset.mem_filter.mp hl with ⟨_, hyL⟩
    change intervalInverse g (hBij k) y = intervalInverse g (hBij l) y at hEq
    by_contra hne
    have hxK : intervalInverse g (hBij k) y ∈ S k := intervalInverse_mem g (hBij k) hyK
    have hxL : intervalInverse g (hBij l) y ∈ S l := intervalInverse_mem g (hBij l) hyL
    exact (Set.disjoint_left.mp (hDisjoint k l hne)) hxK (hEq ▸ hxL)
  change (∑ x ∈ active.image inv, ENNReal.ofReal (f x / |deriv g x|)) = _
  rw [Finset.sum_image hInj]
  simp [active, inv, finiteBranchActiveFinset, Set.indicator, Finset.sum_filter]

/-- The finite-branch density is the sum of Jacobian contributions over the covered fiber. The
fiber is restricted to the source branches, so omitted null endpoints do not introduce undefined
critical-point quotients. -/
theorem changeOfVariables_density_finite_fiber_branches {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilitySpace Ω) (X : Ω → ℝ) (hX : Measurable X)
    (I : Set ℝ) (g : ℝ → ℝ) (hg : Measurable g)
    (f : ℝ → ℝ) (hf : Measurable f) (hfNonneg : ∀ x ∈ I, 0 ≤ f x)
    (hLaw : Measure.map X (P : Measure Ω) =
      volume.withDensity (I.indicator fun x => ENNReal.ofReal (f x)))
    (m : ℕ) (S J : Fin m → Set ℝ)
    (hSOpen : ∀ k, IsOpen (S k)) (hJOpen : ∀ k, IsOpen (J k))
    (hSubset : ∀ k, S k ⊆ I)
    (hDisjoint : ∀ k l, k ≠ l → Disjoint (S k) (S l))
    (hCover : volume (I \ ⋃ k, S k) = 0)
    (hBij : ∀ k, Set.BijOn g (S k) (J k))
    (hC1 : ∀ k, ContDiffOn ℝ 1 g (S k))
    (hD : ∀ k x, x ∈ S k → deriv g x ≠ 0) :
    Measurable (fun y : ℝ => ∑ x ∈ finiteBranchFiberFinset g S J hBij y,
      ENNReal.ofReal (f x / |deriv g x|)) ∧
    Measure.map (g ∘ X) (P : Measure Ω) = volume.withDensity (fun y : ℝ =>
      ∑ x ∈ finiteBranchFiberFinset g S J hBij y, ENNReal.ofReal (f x / |deriv g x|)) := by
  classical
  let qInv : Fin m → ℝ → ℝ≥0∞ := fun k y => (J k).indicator (fun z => ENNReal.ofReal
    (f (intervalInverse g (hBij k) z) * |deriv (intervalInverse g (hBij k)) z|)) y
  have hBase := changeOfVariables_density_finite_branches P X hX I g hg f hf hfNonneg
    hLaw m S J hSOpen hJOpen hSubset hDisjoint hCover hBij hC1 hD
  have hTerm (k : Fin m) {y : ℝ} (hy : y ∈ J k) :
      f (intervalInverse g (hBij k) y) * |deriv (intervalInverse g (hBij k)) y| =
        f (intervalInverse g (hBij k) y) /
          |deriv g (intervalInverse g (hBij k) y)| := by
    rw [intervalInverse_abs_deriv_eq_inv g (hBij k) (hSOpen k) (hC1 k) (hD k) hy]
    simp [div_eq_mul_inv]
  have hFormulaEq : (fun y : ℝ => ∑ k : Fin m, qInv k y) =
      (fun y : ℝ => ∑ x ∈ finiteBranchFiberFinset g S J hBij y,
        ENNReal.ofReal (f x / |deriv g x|)) := by
    funext y
    calc
      (∑ k : Fin m, qInv k y) = ∑ k : Fin m, (J k).indicator (fun z => ENNReal.ofReal
          (f (intervalInverse g (hBij k) z) /
            |deriv g (intervalInverse g (hBij k) z)|)) y := by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hy : y ∈ J k
        · simp [qInv, hy, hTerm k hy]
        · simp [qInv, hy]
      _ = ∑ x ∈ finiteBranchFiberFinset g S J hBij y,
          ENNReal.ofReal (f x / |deriv g x|) :=
        (finiteBranches_fiber_sum_eq g f S J hBij hDisjoint y).symm
  constructor
  · rw [← hFormulaEq]
    exact hBase.1
  · calc
      Measure.map (g ∘ X) (P : Measure Ω) =
          volume.withDensity (fun y : ℝ => ∑ k : Fin m, qInv k y) := by
        simpa [qInv] using hBase.2
      _ = volume.withDensity (fun y : ℝ =>
          ∑ x ∈ finiteBranchFiberFinset g S J hBij y, ENNReal.ofReal (f x / |deriv g x|)) := by
        rw [hFormulaEq]

/-- With a finite exceptional endpoint set `E`, the full fiber in `I` has the Jacobian-sum
density almost everywhere; endpoint images form only a finite, hence null, exceptional set. -/
@[book_ref "ps-u1-prop-change-variable"]
theorem changeOfVariables_density_finite_full_fiber {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilitySpace Ω) (X : Ω → ℝ) (hX : Measurable X)
    (I : Set ℝ) (g : ℝ → ℝ) (hg : Measurable g)
    (f : ℝ → ℝ) (hf : Measurable f) (hfNonneg : ∀ x ∈ I, 0 ≤ f x)
    (hLaw : Measure.map X (P : Measure Ω) =
      volume.withDensity (I.indicator fun x => ENNReal.ofReal (f x)))
    (m : ℕ) (S J : Fin m → Set ℝ)
    (hSOpen : ∀ k, IsOpen (S k)) (hJOpen : ∀ k, IsOpen (J k))
    (hSubset : ∀ k, S k ⊆ I)
    (hDisjoint : ∀ k l, k ≠ l → Disjoint (S k) (S l))
    (E : Set ℝ) (hESubset : E ⊆ I) (hRemainder : I \ ⋃ k, S k ⊆ E)
    (hEfinite : E.Finite)
    (hBij : ∀ k, Set.BijOn g (S k) (J k))
    (hC1 : ∀ k, ContDiffOn ℝ 1 g (S k))
    (hD : ∀ k x, x ∈ S k → deriv g x ≠ 0) :
    (∀ y : ℝ, {x : ℝ | g x = y ∧ x ∈ I} =
      (finiteBranchFullFiberFinset g S J hBij E hEfinite y : Set ℝ)) ∧
    (∀ᵐ y ∂volume,
      (∑ x ∈ finiteBranchFullFiberFinset g S J hBij E hEfinite y,
        ENNReal.ofReal (f x / |deriv g x|)) =
      (∑ x ∈ finiteBranchFiberFinset g S J hBij y,
        ENNReal.ofReal (f x / |deriv g x|))) ∧
    AEMeasurable (fun y : ℝ => ∑ x ∈ finiteBranchFullFiberFinset g S J hBij E hEfinite y,
      ENNReal.ofReal (f x / |deriv g x|)) volume ∧
    Measurable (fun y : ℝ => ∑ x ∈ finiteBranchFiberFinset g S J hBij y,
      ENNReal.ofReal (f x / |deriv g x|)) ∧
    Measure.map (g ∘ X) (P : Measure Ω) = volume.withDensity (fun y : ℝ =>
      ∑ x ∈ finiteBranchFiberFinset g S J hBij y, ENNReal.ofReal (f x / |deriv g x|)) := by
  classical
  have hRemainderFinite : (I \ ⋃ k, S k).Finite := hEfinite.subset hRemainder
  have hCover : volume (I \ ⋃ k, S k) = 0 := hRemainderFinite.measure_zero volume
  have hBase := changeOfVariables_density_finite_fiber_branches P X hX I g hg f hf hfNonneg
    hLaw m S J hSOpen hJOpen hSubset hDisjoint hCover hBij hC1 hD
  have hOutside : ∀ᵐ y ∂volume, y ∉ g '' E := by
    simpa only [ae_iff, Set.mem_ofPred_eq, not_not, Set.ofPred_mem_eq] using
      (hEfinite.image g).measure_zero volume
  have hFiberFinsetEq (y : ℝ) (hy : y ∉ g '' E) :
      finiteBranchFullFiberFinset g S J hBij E hEfinite y =
        finiteBranchFiberFinset g S J hBij y := by
    apply Finset.ext
    intro x
    change x ∈ (finiteBranchFiberFinset g S J hBij y ∪
      (hEfinite.subset (Set.inter_subset_left : (E ∩ g ⁻¹' {y}) ⊆ E)).toFinset) ↔
        x ∈ finiteBranchFiberFinset g S J hBij y
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hxBranch | hxException
      · exact hxBranch
      · have hxE : x ∈ E ∩ g ⁻¹' {y} :=
          (hEfinite.subset (Set.inter_subset_left : (E ∩ g ⁻¹' {y}) ⊆ E)).mem_toFinset.mp
            hxException
        have hyImage : y ∈ g '' E := by
          refine ⟨x, hxE.1, ?_⟩
          simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hxE.2
        exact (hy hyImage).elim
    · intro hxBranch
      exact Finset.mem_union.mpr (Or.inl hxBranch)
  have hFiberAE :
      (fun y : ℝ => ∑ x ∈ finiteBranchFullFiberFinset g S J hBij E hEfinite y,
        ENNReal.ofReal (f x / |deriv g x|)) =ᵐ[volume]
      (fun y : ℝ => ∑ x ∈ finiteBranchFiberFinset g S J hBij y,
        ENNReal.ofReal (f x / |deriv g x|)) := by
    filter_upwards [hOutside] with y hy
    rw [hFiberFinsetEq y hy]
  refine ⟨?_, hFiberAE, ?_⟩
  · intro y
    exact finiteBranches_full_fiber_eq g I S J hSubset hBij E hESubset hRemainder hEfinite y
  · exact ⟨hBase.1.aemeasurable.congr hFiberAE.symm, ⟨hBase.1, hBase.2⟩⟩

/-- The CDF is the probability of the corresponding lower half-line. -/
@[book_ref "ps-u1-prop-cdf-properties"]
noncomputable def cdf {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilitySpace Ω)
    (X : Ω → ℝ) (_hX : Measurable X) (x : ℝ) : ℝ :=
  (P : Measure Ω).real {ω | X ω ≤ x}

/-- The transformed random variable has the CDF given by pulling back its lower half-line. -/
@[book_ref "ps-u1-prop-change-variable"]
theorem cdf_comp {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilitySpace Ω)
    (X : Ω → ℝ) (hX : Measurable X) (g : ℝ → ℝ) (hg : Measurable g) (y : ℝ) :
    cdf P (g ∘ X) (hg.comp hX) y = (P : Measure Ω).real {ω | g (X ω) ≤ y} := by
  rfl

/-- The CDF of a real random variable is nondecreasing. -/
@[book_ref "ps-u1-prop-cdf-properties"]
theorem cdf_mono {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilitySpace Ω)
    (X : Ω → ℝ) (hX : Measurable X) {x y : ℝ} (hxy : x ≤ y) :
    cdf P X hX x ≤ cdf P X hX y := by
  unfold cdf
  apply MeasureTheory.measureReal_mono (h₂ := by finiteness)
  intro ω hω
  exact hω.trans hxy

/-- Expectation of an integrable real-valued random variable. -/
@[book_ref "ps-u1-def-expectation"]
noncomputable def expectation {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilitySpace Ω)
    (X : Ω → ℝ) (_hX : Integrable X (P : Measure Ω)) : ℝ :=
  ∫ ω, X ω ∂(P : Measure Ω)

/-- Expectation is linear for sums of integrable random variables. -/
@[book_ref "ps-u1-prop-exp-identities"]
theorem expectation_add {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilitySpace Ω)
    (X Y : Ω → ℝ) (hX : Integrable X (P : Measure Ω))
    (hY : Integrable Y (P : Measure Ω)) :
    expectation P (fun ω => X ω + Y ω) (hX.add hY) =
      expectation P X hX + expectation P Y hY := by
  exact MeasureTheory.integral_add hX hY

/-- The Bernoulli law on `{0,1}` has mean p. -/
@[book_ref "ps-u1-ex-bernoulli"]
theorem bernoulli_mean (p : unitInterval) :
    ∫ z : ℝ, z ∂ProbabilityTheory.bernoulliMeasure 1 0 p = (p : ℝ) := by
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  simp

/-- The second moment of a Bernoulli variable equals its mean. -/
@[book_ref "ps-u1-ex-bernoulli"]
theorem bernoulli_secondMoment (p : unitInterval) :
    ∫ z : ℝ, z ^ 2 ∂ProbabilityTheory.bernoulliMeasure 1 0 p = (p : ℝ) := by
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  simp

/-- The Bernoulli law on `{0,1}` has variance p(1-p). -/
@[book_ref "ps-u1-ex-bernoulli"]
theorem bernoulli_variance (p : unitInterval) :
    ∫ z : ℝ, (z - (p : ℝ)) ^ 2 ∂ProbabilityTheory.bernoulliMeasure 1 0 p =
      (p : ℝ) * (1 - (p : ℝ)) := by
  rw [ProbabilityTheory.integral_bernoulliMeasure]
  simp
  ring

/-- LOTUS for integrable real functions, expressed as equality of Bochner integrals. -/
@[book_ref "ps-u1-thm-lotus"]
theorem lotus_integrable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (P : ProbabilitySpace Ω) (X : Ω → S) (hX : Measurable X) (g : S → ℝ)
    (hg : Measurable g) (_hgInt : Integrable g (Measure.map X (P : Measure Ω))) :
    ∫ y, g y ∂Measure.map X (P : Measure Ω) = ∫ ω, g (X ω) ∂(P : Measure Ω) := by
  exact MeasureTheory.integral_map hX.aemeasurable hg.aestronglyMeasurable

/-- The defining integral characterization of conditional expectation. -/
@[book_ref "ps-u1-def-condexp"]
def IsConditionalExpectation {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (𝓖 : MeasurableSpace Ω) (_h𝓖 : 𝓖 ≤ mΩ) (P : ProbabilitySpace Ω)
    (X Y : Ω → ℝ) : Prop :=
  Integrable X (P : Measure Ω) ∧ Measurable[𝓖] Y ∧ Integrable Y (P : Measure Ω) ∧
    ∀ G : Set Ω, MeasurableSet[𝓖] G →
      ∫ ω in G, Y ω ∂(P : Measure Ω) = ∫ ω in G, X ω ∂(P : Measure Ω)

/-- Independence of two sigma-algebras, with respect to a common measure. -/
@[book_ref "ps-u1-def-independence"]
abbrev IndependentSigmaAlgebras {Ω : Type*} (𝓖 𝓗 : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (_h𝓖 : 𝓖 ≤ mΩ) (_h𝓗 : 𝓗 ≤ mΩ)
    (P : ProbabilitySpace Ω) : Prop :=
  ProbabilityTheory.Indep 𝓖 𝓗 (P : Measure Ω)

/-- Mutual independence of a family of sigma-algebras. -/
@[book_ref "ps-u1-def-independence"]
abbrev MutuallyIndependentSigmaAlgebras {Ω ι : Type*} (𝓖 : ι → MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (_h𝓖 : ∀ i, 𝓖 i ≤ mΩ) (P : ProbabilitySpace Ω) : Prop :=
  ProbabilityTheory.iIndep 𝓖 (P : Measure Ω)

/-- Almost-sure convergence, expressed by pointwise convergence almost everywhere. -/
@[book_ref "ps-u1-def-convergence"]
def ConvergesAlmostSurely {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilitySpace Ω)
    (Xn : ℕ → Ω → ℝ) (_hXn : ∀ n, Measurable (Xn n))
    (X : Ω → ℝ) (_hX : Measurable X) : Prop :=
  ∀ᵐ ω ∂(P : Measure Ω), Tendsto (fun n => Xn n ω) atTop (𝓝 (X ω))

/-- Convergence in probability, using the probability of a strict error event. -/
@[book_ref "ps-u1-def-convergence"]
def ConvergesInProbability {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilitySpace Ω) (Xn : ℕ → Ω → ℝ) (_hXn : ∀ n, Measurable (Xn n))
    (X : Ω → ℝ) (_hX : Measurable X) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => (P : Measure Ω).real {ω | ε < |Xn n ω - X ω|}) atTop (𝓝 0)

/-- Convergence in Lᵖ for real p ≥ 1, encoded by the p-th absolute moment. -/
@[book_ref "ps-u1-def-convergence"]
def ConvergesInLp {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilitySpace Ω) (p : ℝ) (Xn : ℕ → Ω → ℝ) (_hXn : ∀ n, Measurable (Xn n))
    (X : Ω → ℝ) (_hX : Measurable X) : Prop :=
  1 ≤ p ∧ Tendsto
    (fun n => ∫⁻ ω, ENNReal.ofReal (Real.rpow |Xn n ω - X ω| p) ∂(P : Measure Ω))
      atTop (𝓝 0)

/-- Convergence in distribution, by CDF convergence at continuity points. -/
@[book_ref "ps-u1-def-convergence"]
def ConvergesInDistribution {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilitySpace Ω) (Xn : ℕ → Ω → ℝ) (hXn : ∀ n, Measurable (Xn n))
    (X : Ω → ℝ) (hX : Measurable X) : Prop :=
  ∀ x : ℝ, ContinuousAt (cdf P X hX) x →
    Tendsto (fun n => cdf P (Xn n) (hXn n) x) atTop (𝓝 (cdf P X hX x))

/-- The event that infinitely many events in a sequence occur. -/
@[book_ref "ps-u1-def-limsup"]
def eventLimsup {Ω : Type*} (A : ℕ → Set Ω) : Set Ω := Filter.limsup A atTop

/-- First Borel–Cantelli lemma: a finite sum of event probabilities gives a null limsup. -/
@[book_ref "ps-u1-thm-bc"]
theorem borelCantelli_first {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilitySpace Ω)
    (A : ℕ → Set Ω) (_hMeas : ∀ n, MeasurableSet (A n))
    (hSum : (∑' n, (P : Measure Ω) (A n)) < ∞) :
    (P : Measure Ω) (eventLimsup A) = 0 := by
  simpa [eventLimsup] using
    MeasureTheory.measure_limsup_atTop_eq_zero (ne_of_lt hSum)

/-- Second Borel–Cantelli lemma for mutually independent measurable events. -/
@[book_ref "ps-u1-thm-bc"]
theorem borelCantelli_second {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilitySpace Ω)
    (A : ℕ → Set Ω) (hMeas : ∀ n, MeasurableSet (A n))
    (hIndep : ProbabilityTheory.iIndepSet A (P : Measure Ω))
    (hSum : (∑' n, (P : Measure Ω) (A n)) = ∞) :
    (P : Measure Ω) (eventLimsup A) = 1 := by
  simpa [eventLimsup] using ProbabilityTheory.measure_limsup_eq_one hMeas hIndep hSum

/-- Markov's inequality for an integrable nonnegative random variable. -/
@[book_ref "ps-u1-thm-markov"]
theorem markov_inequality {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilitySpace Ω)
    (Y : Ω → ℝ) (hY : 0 ≤ᵐ[(P : Measure Ω)] Y) (hYInt : Integrable Y (P : Measure Ω))
    (t : ℝ) (ht : 0 < t) :
    (P : Measure Ω).real {ω | t ≤ Y ω} ≤ (∫ ω, Y ω ∂(P : Measure Ω)) / t := by
  rw [le_div_iff₀ ht]
  simpa [mul_comm] using
    MeasureTheory.mul_meas_ge_le_integral_of_nonneg hY hYInt t

/-- Chebyshev's inequality for a square-integrable real random variable. -/
@[book_ref "ps-u1-thm-markov"]
theorem chebyshev_inequality {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilitySpace Ω)
    (X : Ω → ℝ) (m : ℝ) (_hX : Integrable X (P : Measure Ω))
    (_hMean : m = ∫ ω, X ω ∂(P : Measure Ω))
    (hVar : Integrable (fun ω => (X ω - m) ^ 2) (P : Measure Ω))
    (t : ℝ) (ht : 0 < t) :
    (P : Measure Ω).real {ω | t ≤ |X ω - m|} ≤
      (∫ ω, (X ω - m) ^ 2 ∂(P : Measure Ω)) / t ^ 2 := by
  have hMarkov := markov_inequality P (fun ω => (X ω - m) ^ 2)
    (ae_of_all _ fun ω => sq_nonneg (X ω - m)) hVar (t ^ 2) (sq_pos_of_pos ht)
  have hEvents : {ω | t ≤ |X ω - m|} = {ω | t ^ 2 ≤ (X ω - m) ^ 2} := by
    ext ω
    simpa only [Set.mem_ofPred_eq, sq_abs] using
      (sq_le_sq₀ ht.le (abs_nonneg (X ω - m))).symm
  rw [hEvents.symm] at hMarkov
  exact hMarkov

/-- The iid strong law under integrability, as a.s. convergence of sample means. -/
@[book_ref "ps-u1-thm-slln"]
theorem strongLaw_iid {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilitySpace Ω)
    (X : ℕ → Ω → ℝ) (hInt : Integrable (X 0) (P : Measure Ω))
    (hIndep : ProbabilityTheory.iIndepFun X (P : Measure Ω))
    (hIdent : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0)
      (P : Measure Ω) (P : Measure Ω)) :
    ∀ᵐ ω ∂(P : Measure Ω),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω) atTop
        (𝓝 (∫ ω, X 0 ω ∂(P : Measure Ω))) := by
  have h := ProbabilityTheory.strong_law_ae X hInt
    (fun i j hij => hIndep.indepFun hij) hIdent
  simpa [smul_eq_mul] using h

/-- Slutsky's joint weak-convergence conclusion. -/
@[book_ref "ps-u1-thm-slutsky-cmt"]
theorem slutsky_joint {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : ProbabilitySpace Ω) (P' : Measure Ω') [IsProbabilityMeasure P']
    (Xn Yn : ℕ → Ω → ℝ) (X : Ω' → ℝ) (c : ℝ)
    (hX : MeasureTheory.TendstoInDistribution Xn atTop X
      (fun _ => (P : Measure Ω)) P')
    (hY : MeasureTheory.TendstoInMeasure (P : Measure Ω) Yn atTop (fun _ => c))
    (hYm : ∀ n, AEMeasurable (Yn n) (P : Measure Ω)) :
    MeasureTheory.TendstoInDistribution (fun n ω => (Xn n ω, Yn n ω)) atTop
      (fun ω => (X ω, c)) (fun _ => (P : Measure Ω)) P' := by
  exact hX.prodMk_of_tendstoInMeasure_const Xn Yn X hY hYm

/-- The continuous mapping theorem applied to Slutsky's joint limit. -/
@[book_ref "ps-u1-thm-slutsky-cmt"]
theorem slutsky_continuous_mapping {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] (P : ProbabilitySpace Ω)
    (P' : Measure Ω') [IsProbabilityMeasure P'] (Xn Yn : ℕ → Ω → ℝ)
    (X : Ω' → ℝ) (c : ℝ)
    (g : ℝ × ℝ → ℝ) (hg : Continuous g)
    (hX : MeasureTheory.TendstoInDistribution Xn atTop X
      (fun _ => (P : Measure Ω)) P')
    (hY : MeasureTheory.TendstoInMeasure (P : Measure Ω) Yn atTop (fun _ => c))
    (hYm : ∀ n, AEMeasurable (Yn n) (P : Measure Ω)) :
    MeasureTheory.TendstoInDistribution (fun n ω => g (Xn n ω, Yn n ω)) atTop
      (fun ω => g (X ω, c)) (fun _ => (P : Measure Ω)) P' := by
  exact hX.continuous_comp_prodMk_of_tendstoInMeasure_const hg hY hYm

/-- Hoeffding's lemma for a centered random variable in a bounded interval. -/
@[book_ref "ps-u1-lem-hoeffding"]
theorem hoeffding_lemma {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilitySpace Ω)
    {a b : ℝ} (hab : a ≤ b) (Y : Ω → ℝ)
    (hY : AEMeasurable Y (P : Measure Ω))
    (hBounds : ∀ᵐ ω ∂(P : Measure Ω), Y ω ∈ Set.Icc a b)
    (hMean : ∫ ω, Y ω ∂(P : Measure Ω) = 0) (t : ℝ) :
    ProbabilityTheory.mgf Y (P : Measure Ω) t ≤
      Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := by
  have hSub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    hY hBounds hMean
  calc
    ProbabilityTheory.mgf Y (P : Measure Ω) t ≤
        Real.exp ((((‖b - a‖₊ / 2 : ℝ) ^ 2) * t ^ 2) / 2) := hSub.mgf_le t
    _ = Real.exp (t ^ 2 * (b - a) ^ 2 / 8) := by
      congr 1
      simp [Real.nnnorm_of_nonneg (sub_nonneg.mpr hab)]
      ring

/-- The conditional-variance decomposition of total variance. -/
@[book_ref "ps-u1-prop-total-variance"]
theorem lawOfTotalVariance {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (m : MeasurableSpace Ω)
    (hm : m ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 P) :
    P[ProbabilityTheory.condVar m X P] +
      ProbabilityTheory.variance (P[X | m]) P = ProbabilityTheory.variance X P := by
  exact ProbabilityTheory.integral_condVar_add_variance_condExp hm hX

/-- The variance of a finite sum is the sum of all ordered covariances; by symmetry this is the usual diagonal-plus-twice-the-upper-triangle formula. -/
@[book_ref "ps-u1-prop-var-cov"]
theorem variance_covariance_sum {Ω ι : Type*} [MeasurableSpace Ω]
    (P : ProbabilitySpace Ω) (s : Finset ι) (X : ι → Ω → ℝ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 (P : Measure Ω)) :
    ProbabilityTheory.variance (fun ω => ∑ i ∈ s, X i ω) (P : Measure Ω) =
      ∑ i ∈ s, ∑ j ∈ s, ProbabilityTheory.covariance (X i) (X j) (P : Measure Ω) := by
  exact ProbabilityTheory.variance_fun_sum' hX

/-- Pairwise independent square-integrable summands have additive variances. -/
theorem variance_sum_of_pairwise_independent {Ω ι : Type*} [MeasurableSpace Ω]
    (P : ProbabilitySpace Ω) (s : Finset ι) (X : ι → Ω → ℝ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 (P : Measure Ω))
    (hIndep : Set.Pairwise (↑s : Set ι) fun i j =>
      ProbabilityTheory.IndepFun (X i) (X j) (P : Measure Ω)) :
    ProbabilityTheory.variance (∑ i ∈ s, X i) (P : Measure Ω) =
      ∑ i ∈ s, ProbabilityTheory.variance (X i) (P : Measure Ω) := by
  simpa [Finset.sum_apply] using ProbabilityTheory.IndepFun.variance_sum hX hIndep

/-- Tower, total-expectation, and pull-out identities for conditional expectation. -/
@[book_ref "ps-u1-prop-condexp-calculus"]
theorem conditionalExpectation_calculus {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (mG mH : MeasurableSpace Ω)
    (hGH : mG ≤ mH) (hH : mH ≤ mΩ) (X : Ω → ℝ) (hX : Integrable X μ) :
    (μ[μ[X | mH] | mG] =ᵐ[μ] μ[X | mG]) ∧
    (∫ ω, (μ[X | mH]) ω ∂μ = ∫ ω, X ω ∂μ) ∧
    (∀ Y : Ω → ℝ, AEStronglyMeasurable[mG] Y μ → Integrable (Y * X) μ →
      μ[Y * X | mG] =ᵐ[μ] Y * μ[X | mG]) := by
  refine ⟨?_, ?_, ?_⟩
  · exact MeasureTheory.condExp_condExp_of_le hGH hH
  · exact MeasureTheory.integral_condExp hH
  · intro Y hY hYX
    exact MeasureTheory.condExp_mul_of_aestronglyMeasurable_left hY hYX hX

/-- Conditional expectation is the orthogonal projection onto the `L²` subspace of `m`-measurable functions. -/
@[book_ref "ps-u1-thm-projection"]
theorem conditionalExpectation_is_orthogonal_projection {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω)
    (hm : m ≤ mΩ) (X : Ω → ℝ) (hX : MemLp X 2 μ) :
    ∃ Y : Lp ℝ 2 μ,
      Y = (MeasureTheory.condExpL2 ℝ ℝ hm hX.toLp : Lp ℝ 2 μ) ∧
      AEStronglyMeasurable[m] Y μ ∧
      (Y =ᵐ[μ] μ[X | m]) ∧
      (∀ Z : Lp ℝ 2 μ, AEStronglyMeasurable[m] Z μ →
        inner ℝ (hX.toLp - Y) Z = 0) := by
  refine ⟨(MeasureTheory.condExpL2 ℝ ℝ hm hX.toLp : Lp ℝ 2 μ), rfl, ?_, ?_, ?_⟩
  · exact MeasureTheory.aestronglyMeasurable_condExpL2 hm hX.toLp
  · exact hX.condExpL2_ae_eq_condExp hm
  · intro Z hZ
    have hInner := MeasureTheory.inner_condExpL2_eq_inner_fun
      (𝕜 := ℝ) hm hX.toLp Z hZ
    rw [inner_sub_left, hInner, sub_self]

/-- Almost-sure convergence of measurable real random variables implies convergence in probability. -/
theorem convergesAlmostSurely_implies_convergesInProbability {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilitySpace Ω) (Xn : ℕ → Ω → ℝ) (hXn : ∀ n, Measurable (Xn n))
    (X : Ω → ℝ) (hX : Measurable X)
    (h : ConvergesAlmostSurely P Xn hXn X hX) :
    ConvergesInProbability P Xn hXn X hX := by
  have hMeasure : MeasureTheory.TendstoInMeasure (P : Measure Ω) Xn atTop X :=
    MeasureTheory.tendstoInMeasure_of_tendsto_ae
      (fun n => (hXn n).aestronglyMeasurable) h
  intro ε hε
  have hHalf := (MeasureTheory.tendstoInMeasure_iff_measureReal_dist.mp hMeasure)
    (ε / 2) (by linarith)
  have hle (n : ℕ) :
      (P : Measure Ω).real {ω | ε < |Xn n ω - X ω|} ≤
        (P : Measure Ω).real {ω | ε / 2 ≤ dist (Xn n ω) (X ω)} := by
    apply MeasureTheory.measureReal_mono (h₂ := by finiteness)
    intro ω hω
    change ε < |Xn n ω - X ω| at hω
    change ε / 2 ≤ dist (Xn n ω) (X ω)
    rw [dist_eq_norm, Real.norm_eq_abs]
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hHalf
    (fun n => MeasureTheory.measureReal_nonneg) hle

/-- Convergence in the textbook's real-exponent `Lᵖ` moment definition implies convergence in probability. -/
theorem convergesInLp_implies_convergesInProbability {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilitySpace Ω) (p : ℝ) (Xn : ℕ → Ω → ℝ)
    (hXn : ∀ n, Measurable (Xn n)) (X : Ω → ℝ) (hX : Measurable X)
    (hLp : ConvergesInLp P p Xn hXn X hX) :
    ConvergesInProbability P Xn hXn X hX := by
  change 1 ≤ p ∧ Tendsto
    (fun n => ∫⁻ ω, ENNReal.ofReal (Real.rpow |Xn n ω - X ω| p) ∂(P : Measure Ω))
    atTop (𝓝 0) at hLp
  rcases hLp with ⟨hp, hMoment⟩
  let μ : Measure Ω := (P : Measure Ω)
  let M : ℕ → ENNReal := fun n =>
    ∫⁻ ω, ENNReal.ofReal (Real.rpow |Xn n ω - X ω| p) ∂μ
  have hM : Tendsto M atTop (𝓝 0) := by simpa [M, μ] using hMoment
  have hMlt : ∀ᶠ n in atTop, M n < 1 := by
    have h := hM
    rw [ENNReal.tendsto_nhds_zero] at h
    have hhalf := h (1 / 2) (by norm_num)
    filter_upwards [hhalf] with n hn
    exact lt_of_le_of_lt hn (by norm_num)
  have hFinite : ∀ᶠ n in atTop, M n ≠ ∞ := by
    filter_upwards [hMlt] with n hn
    exact ne_of_lt (lt_trans hn (by simp))
  have hp0 : 0 ≤ p := le_trans (by norm_num) hp
  intro ε hε
  have hPpow : 0 < Real.rpow ε p := Real.rpow_pos_of_pos hε p
  let q : ENNReal := ENNReal.ofReal (Real.rpow ε p)
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hPpow).ne'
  have hqtop : q ≠ ∞ := ENNReal.ofReal_ne_top
  let f : ℕ → Ω → ENNReal := fun n ω =>
    ENNReal.ofReal (Real.rpow |Xn n ω - X ω| p)
  have hFmeas (n : ℕ) : AEMeasurable (f n) μ := by
    dsimp [f]
    fun_prop
  have hMeasureMarkov (n : ℕ) : μ {ω | q ≤ f n ω} ≤ M n / q := by
    simpa [M, f, μ] using
      (MeasureTheory.meas_ge_le_lintegral_div (hFmeas n) hq0 hqtop)
  have hSubset (n : ℕ) :
      {ω | ε < |Xn n ω - X ω|} ⊆ {ω | q ≤ f n ω} := by
    intro ω hω
    change ε < |Xn n ω - X ω| at hω
    change ENNReal.ofReal (Real.rpow ε p) ≤
      ENNReal.ofReal (Real.rpow |Xn n ω - X ω| p)
    apply ENNReal.ofReal_le_ofReal
    exact Real.rpow_le_rpow hε.le (le_of_lt hω) hp0
  have hRealMarkov (n : ℕ) (hn : M n ≠ ∞) :
      μ.real {ω | ε < |Xn n ω - X ω|} ≤ (M n / q).toReal := by
    have hRatio : M n / q ≠ ∞ := ENNReal.div_ne_top hn hq0
    change (μ {ω | ε < |Xn n ω - X ω|}).toReal ≤ (M n / q).toReal
    exact ENNReal.toReal_mono hRatio
      ((measure_mono (hSubset n)).trans (hMeasureMarkov n))
  have hRatioT : Tendsto (fun n => M n / q) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul (a := q⁻¹) hM
    have hInv : q⁻¹ ≠ ∞ := by simp [hq0]
    simpa [div_eq_mul_inv, mul_comm] using h (Or.inr hInv)
  have hRatioReal : Tendsto (fun n => (M n / q).toReal) atTop (𝓝 0) := by
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hRatioT
  have hBound : ∀ᶠ n in atTop,
      μ.real {ω | ε < |Xn n ω - X ω|} ≤ (M n / q).toReal := by
    filter_upwards [hFinite] with n hn
    exact hRealMarkov n hn
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRatioReal
    (Filter.Eventually.of_forall fun n => MeasureTheory.measureReal_nonneg) hBound

/-- Convergence in probability implies CDF convergence at continuity points. -/
theorem convergesInProbability_implies_convergesInDistribution {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilitySpace Ω) (Xn : ℕ → Ω → ℝ) (hXn : ∀ n, Measurable (Xn n))
    (X : Ω → ℝ) (hX : Measurable X)
    (hProb : ConvergesInProbability P Xn hXn X hX) :
    ConvergesInDistribution P Xn hXn X hX := by
  intro x hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  rcases (Metric.continuousAt_iff.mp hx) (ε / 3) (by linarith)
    with ⟨δ, hδ, hcont⟩
  let η : ℝ := δ / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hηlt : η < δ := by dsimp [η]; linarith
  have hplusDist : dist (x + η) x < δ := by
    rw [dist_eq_norm, Real.norm_eq_abs]
    have hEq : (x + η) - x = η := by ring
    rw [hEq, abs_of_pos hη]
    exact hηlt
  have hminusDist : dist (x - η) x < δ := by
    rw [dist_eq_norm, Real.norm_eq_abs]
    have hEq : (x - η) - x = -η := by ring
    have hneg : -η < 0 := by linarith
    rw [hEq, abs_of_neg hneg]
    simpa using hηlt
  let F : ℝ := cdf P X hX x
  have hFplus : |cdf P X hX (x + η) - F| < ε / 3 := by
    have h := hcont hplusDist
    simpa [F, dist_eq_norm, Real.norm_eq_abs] using h
  have hFminus : |cdf P X hX (x - η) - F| < ε / 3 := by
    have h := hcont hminusDist
    simpa [F, dist_eq_norm, Real.norm_eq_abs] using h
  let err : ℕ → ℝ := fun n => (P : Measure Ω).real
    {ω | η < |Xn n ω - X ω|}
  have hErr : Tendsto err atTop (𝓝 0) := hProb η hη
  have hErrSmall : ∀ᶠ n in atTop, err n < ε / 3 := by
    have h := (Metric.tendsto_nhds.mp hErr) (ε / 3) (by linarith)
    filter_upwards [h] with n hn
    have hnonneg : 0 ≤ err n := MeasureTheory.measureReal_nonneg
    simpa [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg hnonneg] using hn
  have hCDFUpper (n : ℕ) :
      cdf P (Xn n) (hXn n) x ≤ cdf P X hX (x + η) + err n := by
    unfold cdf
    calc
      (P : Measure Ω).real {ω | Xn n ω ≤ x} ≤
          (P : Measure Ω).real ({ω | X ω ≤ x + η} ∪ {ω | η < |Xn n ω - X ω|}) := by
        apply MeasureTheory.measureReal_mono (h₂ := by finiteness)
        intro ω hω
        change Xn n ω ≤ x at hω
        by_cases he : η < |Xn n ω - X ω|
        · exact Or.inr he
        · have hAbs : |Xn n ω - X ω| ≤ η := le_of_not_gt he
          rcases abs_le.mp hAbs with ⟨hlo, hhi⟩
          apply Or.inl
          change X ω ≤ x + η
          linarith
      _ ≤ (P : Measure Ω).real {ω | X ω ≤ x + η} +
          (P : Measure Ω).real {ω | η < |Xn n ω - X ω|} :=
            MeasureTheory.measureReal_union_le _ _
  have hCDFLower (n : ℕ) :
      cdf P X hX (x - η) ≤ cdf P (Xn n) (hXn n) x + err n := by
    unfold cdf
    calc
      (P : Measure Ω).real {ω | X ω ≤ x - η} ≤
          (P : Measure Ω).real ({ω | Xn n ω ≤ x} ∪ {ω | η < |Xn n ω - X ω|}) := by
        apply MeasureTheory.measureReal_mono (h₂ := by finiteness)
        intro ω hω
        change X ω ≤ x - η at hω
        by_cases he : η < |Xn n ω - X ω|
        · exact Or.inr he
        · have hAbs : |Xn n ω - X ω| ≤ η := le_of_not_gt he
          rcases abs_le.mp hAbs with ⟨hlo, hhi⟩
          apply Or.inl
          change Xn n ω ≤ x
          linarith
      _ ≤ (P : Measure Ω).real {ω | Xn n ω ≤ x} +
          (P : Measure Ω).real {ω | η < |Xn n ω - X ω|} :=
            MeasureTheory.measureReal_union_le _ _
  have hFplusUp : cdf P X hX (x + η) < F + ε / 3 := by
    have h := abs_lt.mp hFplus
    dsimp [F] at h ⊢
    linarith
  have hFminusLo : F - ε / 3 < cdf P X hX (x - η) := by
    have h := abs_lt.mp hFminus
    dsimp [F] at h ⊢
    linarith
  filter_upwards [hErrSmall] with n hn
  have hUp := hCDFUpper n
  have hLo := hCDFLower n
  rw [dist_eq_norm, Real.norm_eq_abs]
  rw [abs_lt]
  constructor
  · linarith
  · calc
      cdf P (Xn n) (hXn n) x - F ≤ cdf P X hX (x + η) + err n - F := by linarith
      _ < (F + ε / 3 + ε / 3) - F := by
        have h := add_lt_add_of_le_of_lt (le_of_lt hFplusUp) hn
        linarith
      _ < ε := by linarith

/-- The standard implications among convergence in moment, probability, and distribution. -/
@[book_ref "ps-u1-prop-conv-implications"]
theorem convergenceModeImplications {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilitySpace Ω) (Xn : ℕ → Ω → ℝ) (hXn : ∀ n, Measurable (Xn n))
    (X : Ω → ℝ) (hX : Measurable X) :
    (∀ p : ℝ, ConvergesInLp P p Xn hXn X hX → ConvergesInProbability P Xn hXn X hX) ∧
    (ConvergesAlmostSurely P Xn hXn X hX → ConvergesInProbability P Xn hXn X hX) ∧
    (ConvergesInProbability P Xn hXn X hX → ConvergesInDistribution P Xn hXn X hX) := by
  constructor
  · intro p hLp
    exact convergesInLp_implies_convergesInProbability P p Xn hXn X hX hLp
  constructor
  · intro hAlmostSurely
    exact convergesAlmostSurely_implies_convergesInProbability P Xn hXn X hX hAlmostSurely
  · intro hProbability
    exact convergesInProbability_implies_convergesInDistribution P Xn hXn X hX hProbability

/-- The empirical mean of the first `n` terms, using the usual zero convention at `n = 0`. -/
noncomputable def empiricalMean {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  fun ω => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, X i ω

/-- The weak law for i.i.d. square-integrable real random variables. -/
@[book_ref "ps-u1-thm-wlln"]
theorem weakLaw_iid_finiteVariance {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilitySpace Ω) (X : ℕ → Ω → ℝ) (hMeas : ∀ i, Measurable (X i))
    (hX : MemLp (X 0) 2 (P : Measure Ω))
    (hIndep : ProbabilityTheory.iIndepFun X (P : Measure Ω))
    (hIdent : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0)
      (P : Measure Ω) (P : Measure Ω)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => (P : Measure Ω).real {ω | ε ≤ |empiricalMean X n ω -
        ∫ ω, X 0 ω ∂(P : Measure Ω)|}) atTop (𝓝 0) := by
  have hInt : Integrable (X 0) (P : Measure Ω) :=
    memLp_one_iff_integrable.1 (hX.mono_exponent one_le_two)
  have hMeanMeas : ∀ n, Measurable (empiricalMean X n) := by
    intro n
    unfold empiricalMean
    fun_prop
  have hLimitMeas : Measurable (fun _ : Ω => ∫ ω, X 0 ω ∂(P : Measure Ω)) := measurable_const
  have hStrong : ConvergesAlmostSurely P (empiricalMean X) hMeanMeas
      (fun _ => ∫ ω, X 0 ω ∂(P : Measure Ω)) hLimitMeas := by
    exact strongLaw_iid P X hInt hIndep hIdent
  have hProbability := convergesAlmostSurely_implies_convergesInProbability
    P (empiricalMean X) hMeanMeas (fun _ => ∫ ω, X 0 ω ∂(P : Measure Ω)) hLimitMeas hStrong
  intro ε hε
  have hHalf := hProbability (ε / 2) (by linarith)
  have hle (n : ℕ) :
      (P : Measure Ω).real {ω | ε ≤ |empiricalMean X n ω - ∫ ω, X 0 ω ∂(P : Measure Ω)|} ≤
        (P : Measure Ω).real {ω | ε / 2 < |empiricalMean X n ω - ∫ ω, X 0 ω ∂(P : Measure Ω)|} := by
    apply MeasureTheory.measureReal_mono (h₂ := by finiteness)
    intro ω hω
    change ε ≤ |empiricalMean X n ω - ∫ ω, X 0 ω ∂(P : Measure Ω)| at hω
    have hε' : ε / 2 < ε := by linarith
    exact hε'.trans_le hω
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hHalf
    (fun n => MeasureTheory.measureReal_nonneg) hle

/-- A fourth-moment strong law, obtained from the integrable i.i.d. strong law. -/
@[book_ref "ps-u1-prop-fourth-moment-slln"]
theorem fourthMomentStrongLaw_iid {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilitySpace Ω) (X : ℕ → Ω → ℝ)
    (hX4 : MemLp (X 0) 4 (P : Measure Ω))
    (hIndep : ProbabilityTheory.iIndepFun X (P : Measure Ω))
    (hIdent : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0)
      (P : Measure Ω) (P : Measure Ω)) :
    ∀ᵐ ω ∂(P : Measure Ω),
      Tendsto (fun n => empiricalMean X n ω) atTop
        (𝓝 (∫ ω, X 0 ω ∂(P : Measure Ω))) := by
  have hInt : Integrable (X 0) (P : Measure Ω) :=
    memLp_one_iff_integrable.1 (hX4.mono_exponent (by norm_num))
  simpa [empiricalMean] using strongLaw_iid P X hInt hIndep hIdent

/-- The classical i.i.d. finite-positive-variance central limit theorem. The displayed sequence is the equivalent normalized-sum form of the standardized sample-mean sequence. -/
@[book_ref "ps-u1-thm-clt"]
theorem classical_iid_central_limit {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : ProbabilitySpace Ω) (P' : Measure Ω') [IsProbabilityMeasure P']
    (X : ℕ → Ω → ℝ) (Y : Ω' → ℝ)
    (hY : ProbabilityTheory.HasLaw Y (ProbabilityTheory.gaussianReal 0 1) P')
    (hVar : 0 < ProbabilityTheory.variance (X 0) (P : Measure Ω))
    (hX : MemLp (X 0) 2 (P : Measure Ω))
    (hIndep : ProbabilityTheory.iIndepFun X (P : Measure Ω))
    (hIdent : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0)
      (P : Measure Ω) (P : Measure Ω)) :
    MeasureTheory.TendstoInDistribution
      (fun (n : ℕ) (ω : Ω) => ((Real.sqrt (n : ℝ))⁻¹ *
        (∑ i ∈ Finset.range n, X i ω - (n : ℝ) * ∫ ω, X 0 ω ∂(P : Measure Ω))) /
        Real.sqrt (ProbabilityTheory.variance (X 0) (P : Measure Ω)))
      atTop Y (fun _ => (P : Measure Ω)) P' := by
  let v := ProbabilityTheory.variance (X 0) (P : Measure Ω)
  let σ := Real.sqrt v
  have hσpos : 0 < σ := by
    dsimp [σ, v]
    exact Real.sqrt_pos.2 hVar
  have hσne : σ ≠ 0 := hσpos.ne'
  have hvnonneg : 0 ≤ v := by
    dsimp [v]
    exact ProbabilityTheory.variance_nonneg _ _
  have hσsq : σ ^ 2 = v := by
    dsimp [σ]
    exact Real.sq_sqrt hvnonneg
  have hNN : Real.toNNReal (σ ^ 2) = v.toNNReal := by
    rw [hσsq]
  have hScaled : ProbabilityTheory.HasLaw (fun ω => σ * Y ω)
      (ProbabilityTheory.gaussianReal 0 v.toNNReal) P' := by
    rw [← hNN, Real.toNNReal_of_nonneg (sq_nonneg σ)]
    simpa only [mul_zero, mul_one] using
      ProbabilityTheory.gaussianReal_const_mul hY σ
  have hCLT := ProbabilityTheory.tendstoInDistribution_inv_sqrt_mul_sum_sub
    hScaled hX hIndep hIdent
  have hStd := hCLT.continuous_comp (g := fun z : ℝ => z / σ) (by fun_prop)
  have hTarget : (fun ω => σ * Y ω / σ) = Y := by
    funext ω
    field_simp [hσne]
  apply hStd.congr
  · intro n
    filter_upwards with ω
    dsimp [Function.comp, σ, v]
  · filter_upwards with ω
    exact congrFun hTarget ω

/-- Sum of squared interval widths for a finite sample. -/
noncomputable def hoeffdingRangeSquareSum (n : ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, (b i - a i) ^ 2

/-- One-sided Hoeffding bound, obtained from Mathlib's bounded-variable sub-Gaussian theorem. -/
theorem hoeffding_upper_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (X : ℕ → Ω → ℝ)
    (a b : ℕ → ℝ) (hAB : ∀ i < n, a i ≤ b i)
    (hMeas : ∀ i < n, AEMeasurable (X i) μ)
    (hBounds : ∀ i < n, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    (hIndep : ProbabilityTheory.iIndepFun X μ)
    (t : ℝ) (ht : 0 < t) (hD : 0 < hoeffdingRangeSquareSum n a b) :
    μ.real {ω | t ≤ ∑ i ∈ Finset.range n, (X i ω - μ[X i])} ≤
      Real.exp (-2 * t ^ 2 / hoeffdingRangeSquareSum n a b) := by
  let Z : ℕ → Ω → ℝ := fun i ω => X i ω - μ[X i]
  let c : ℕ → NNReal := fun i => (‖b i - a i‖₊ / (2 : NNReal)) ^ (2 : ℕ)
  have hZIndep : ProbabilityTheory.iIndepFun Z μ := by
    dsimp [Z]
    exact hIndep.comp (fun i x => x - μ[X i]) (by fun_prop)
  have hSub : ∀ i ∈ Finset.range n, ProbabilityTheory.HasSubgaussianMGF (Z i) (c i) μ := by
    intro i hi
    have hIn : i < n := Finset.mem_range.mp hi
    dsimp [Z, c]
    exact ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hMeas i hIn) (hBounds i hIn)
  have hcSum : (∑ i ∈ Finset.range n, (c i : ℝ)) =
      hoeffdingRangeSquareSum n a b / 4 := by
    rw [hoeffdingRangeSquareSum]
    calc
      ∑ i ∈ Finset.range n, (c i : ℝ) =
          ∑ i ∈ Finset.range n, ((b i - a i) ^ 2 / 4) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hab := hAB i (Finset.mem_range.mp hi)
        simp [c, Real.nnnorm_of_nonneg (sub_nonneg.mpr hab)]
        ring
      _ = (∑ i ∈ Finset.range n, (b i - a i) ^ 2) / 4 := by
        rw [Finset.sum_div]
  have hRaw := ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hZIndep hSub ht.le
  have hExp : Real.exp (-t ^ 2 / (2 * (∑ i ∈ Finset.range n, (c i : ℝ)))) =
      Real.exp (-2 * t ^ 2 / hoeffdingRangeSquareSum n a b) := by
    congr 1
    rw [hcSum]
    field_simp [ne_of_gt hD]
    ring
  calc
    μ.real {ω | t ≤ ∑ i ∈ Finset.range n, (X i ω - μ[X i])} =
        μ.real {ω | t ≤ ∑ i ∈ Finset.range n, Z i ω} := by rfl
    _ ≤ Real.exp (-t ^ 2 / (2 * (∑ i ∈ Finset.range n, (c i : ℝ)))) := by
      simpa only [NNReal.coe_sum] using hRaw
    _ = Real.exp (-2 * t ^ 2 / hoeffdingRangeSquareSum n a b) := hExp

/-- The lower-tail Hoeffding bound follows by applying the upper-tail bound to negated variables. -/
theorem hoeffding_lower_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (X : ℕ → Ω → ℝ)
    (a b : ℕ → ℝ) (hAB : ∀ i < n, a i ≤ b i)
    (hMeas : ∀ i < n, AEMeasurable (X i) μ)
    (hBounds : ∀ i < n, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    (hIndep : ProbabilityTheory.iIndepFun X μ)
    (t : ℝ) (ht : 0 < t) (hD : 0 < hoeffdingRangeSquareSum n a b) :
    μ.real {ω | ∑ i ∈ Finset.range n, (X i ω - μ[X i]) ≤ -t} ≤
      Real.exp (-2 * t ^ 2 / hoeffdingRangeSquareSum n a b) := by
  let Xneg : ℕ → Ω → ℝ := fun i ω => -X i ω
  have hABneg : ∀ i < n, -b i ≤ -a i := by
    intro i hi
    exact neg_le_neg (hAB i hi)
  have hMeasNeg : ∀ i < n, AEMeasurable (Xneg i) μ := by
    intro i hi
    change AEMeasurable (fun ω => -X i ω) μ
    exact (hMeas i hi).neg
  have hBoundsNeg : ∀ i < n, ∀ᵐ ω ∂μ, Xneg i ω ∈ Set.Icc (-b i) (-a i) := by
    intro i hi
    filter_upwards [hBounds i hi] with ω hω
    rcases hω with ⟨hlo, hhi⟩
    constructor
    · simpa [Xneg] using neg_le_neg hhi
    · simpa [Xneg] using neg_le_neg hlo
  have hIndepNeg : ProbabilityTheory.iIndepFun Xneg μ := by
    dsimp [Xneg]
    exact hIndep.comp (fun _ x => -x) (by fun_prop)
  have hDen : hoeffdingRangeSquareSum n (fun i => -b i) (fun i => -a i) =
      hoeffdingRangeSquareSum n a b := by
    unfold hoeffdingRangeSquareSum
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hDneg : 0 < hoeffdingRangeSquareSum n (fun i => -b i) (fun i => -a i) := by
    rw [hDen]
    exact hD
  have hUpper := hoeffding_upper_tail_bound μ n Xneg (fun i => -b i) (fun i => -a i)
    hABneg hMeasNeg hBoundsNeg hIndepNeg t ht hDneg
  have hMeanNeg (i : ℕ) : μ[Xneg i] = -μ[X i] := by
    simp [Xneg, integral_neg]
  have hNegSum (ω : Ω) :
      (∑ i ∈ Finset.range n, (Xneg i ω - μ[Xneg i])) =
        -(∑ i ∈ Finset.range n, (X i ω - μ[X i])) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [Xneg]
    rw [hMeanNeg i]
    ring
  have hNegSet :
      {ω | t ≤ ∑ i ∈ Finset.range n, (Xneg i ω - μ[Xneg i])} =
        {ω | ∑ i ∈ Finset.range n, (X i ω - μ[X i]) ≤ -t} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [hNegSum ω]
    constructor <;> intro h <;> linarith
  calc
    μ.real {ω | ∑ i ∈ Finset.range n, (X i ω - μ[X i]) ≤ -t} =
        μ.real {ω | t ≤ ∑ i ∈ Finset.range n, (Xneg i ω - μ[Xneg i])} := by
      rw [← hNegSet]
    _ ≤ Real.exp (-2 * t ^ 2 / hoeffdingRangeSquareSum n a b) := by
      simpa [hDen] using hUpper

/-- Two-sided Hoeffding inequality for independent bounded variables. -/
theorem hoeffding_two_sided_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (X : ℕ → Ω → ℝ)
    (a b : ℕ → ℝ) (hAB : ∀ i < n, a i ≤ b i)
    (hMeas : ∀ i < n, AEMeasurable (X i) μ)
    (hBounds : ∀ i < n, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    (hIndep : ProbabilityTheory.iIndepFun X μ)
    (t : ℝ) (ht : 0 < t) (hD : 0 < hoeffdingRangeSquareSum n a b) :
    μ.real {ω | t ≤ |∑ i ∈ Finset.range n, (X i ω - μ[X i])|} ≤
      2 * Real.exp (-2 * t ^ 2 / hoeffdingRangeSquareSum n a b) := by
  have hUpper := hoeffding_upper_tail_bound μ n X a b hAB hMeas hBounds hIndep t ht hD
  have hLower := hoeffding_lower_tail_bound μ n X a b hAB hMeas hBounds hIndep t ht hD
  let S : Ω → ℝ := fun ω => ∑ i ∈ Finset.range n, (X i ω - μ[X i])
  have hSplit : {ω | t ≤ |S ω|} =
      {ω | t ≤ S ω} ∪ {ω | S ω ≤ -t} := by
    ext ω
    change (t ≤ |S ω|) ↔ (t ≤ S ω ∨ S ω ≤ -t)
    by_cases hS : 0 ≤ S ω
    · rw [abs_of_nonneg hS]
      constructor
      · intro h
        exact Or.inl h
      · rintro (h | h)
        · exact h
        · have hneg : -t < 0 := by linarith
          linarith
    · have hS' : S ω ≤ 0 := le_of_not_ge hS
      rw [abs_of_nonpos hS']
      constructor
      · intro h
        exact Or.inr (by linarith)
      · rintro (h | h)
        · linarith
        · linarith
  calc
    μ.real {ω | t ≤ |S ω|} = μ.real ({ω | t ≤ S ω} ∪ {ω | S ω ≤ -t}) := by
      rw [hSplit]
    _ ≤ μ.real {ω | t ≤ S ω} + μ.real {ω | S ω ≤ -t} :=
      MeasureTheory.measureReal_union_le _ _
    _ ≤ Real.exp (-2 * t ^ 2 / hoeffdingRangeSquareSum n a b) +
        Real.exp (-2 * t ^ 2 / hoeffdingRangeSquareSum n a b) := add_le_add hUpper hLower
    _ = 2 * Real.exp (-2 * t ^ 2 / hoeffdingRangeSquareSum n a b) := by ring

/-- If the sum of squared interval widths is zero, every variable is almost surely its interval endpoint. -/
theorem hoeffding_zero_range {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (X : ℕ → Ω → ℝ)
    (a b : ℕ → ℝ) (hAB : ∀ i < n, a i ≤ b i)
    (hMeas : ∀ i < n, AEMeasurable (X i) μ)
    (hBounds : ∀ i < n, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    (hD : hoeffdingRangeSquareSum n a b = 0) :
    (∀ i < n, X i =ᵐ[μ] fun _ => a i) ∧
    (∀ t : ℝ, 0 < t →
      μ.real {ω | t ≤ ∑ i ∈ Finset.range n, (X i ω - μ[X i])} = 0 ∧
      μ.real {ω | ∑ i ∈ Finset.range n, (X i ω - μ[X i]) ≤ -t} = 0 ∧
      μ.real {ω | t ≤ |∑ i ∈ Finset.range n, (X i ω - μ[X i])|} = 0) := by
  have hwidth (i : ℕ) (hi : i < n) : (b i - a i) ^ 2 = 0 := by
    have hle : (b i - a i) ^ 2 ≤ hoeffdingRangeSquareSum n a b := by
      unfold hoeffdingRangeSquareSum
      exact Finset.single_le_sum (fun j hj => sq_nonneg (b j - a j))
        (Finset.mem_range.mpr hi)
    rw [hD] at hle
    nlinarith [sq_nonneg (b i - a i)]
  have hEndpoints (i : ℕ) (hi : i < n) : b i = a i := by
    have h := hwidth i hi
    nlinarith
  have hXi (i : ℕ) (hi : i < n) : X i =ᵐ[μ] fun _ => a i := by
    filter_upwards [hBounds i hi] with ω hω
    rcases hω with ⟨hlo, hhi⟩
    have hEq : X i ω = a i := le_antisymm (by simpa [hEndpoints i hi] using hhi) hlo
    exact hEq
  have hMean (i : ℕ) (hi : i < n) : μ[X i] = a i := by
    calc
      μ[X i] = ∫ ω, (fun _ : Ω => a i) ω ∂μ := integral_congr_ae (hXi i hi)
      _ = a i := by simp
  have hCenter (i : ℕ) (hi : i < n) : (fun ω => X i ω - μ[X i]) =ᵐ[μ] 0 := by
    filter_upwards [hXi i hi] with ω hω
    change X i ω = a i at hω
    simp [hω, hMean i hi]
  have hAll : ∀ᵐ ω ∂μ, ∀ i ∈ Finset.range n, X i ω - μ[X i] = 0 := by
    exact (eventually_all_finset (Finset.range n)).mpr
      (fun i hi => hCenter i (Finset.mem_range.mp hi))
  have hSumZero : (fun ω => ∑ i ∈ Finset.range n, (X i ω - μ[X i])) =ᵐ[μ] 0 := by
    filter_upwards [hAll] with ω hω
    exact Finset.sum_eq_zero (fun i hi => hω i hi)
  have hNull : μ {ω | ∑ i ∈ Finset.range n, (X i ω - μ[X i]) ≠ 0} = 0 := by
    have hAE : ∀ᵐ ω ∂μ, ∑ i ∈ Finset.range n, (X i ω - μ[X i]) = 0 := hSumZero
    simpa using (ae_iff.mp hAE)
  have hUpperNull (t : ℝ) (ht : 0 < t) :
      μ {ω | t ≤ ∑ i ∈ Finset.range n, (X i ω - μ[X i])} = 0 := by
    apply measure_mono_null
    · intro ω hω
      change t ≤ ∑ i ∈ Finset.range n, (X i ω - μ[X i]) at hω
      change ∑ i ∈ Finset.range n, (X i ω - μ[X i]) ≠ 0
      intro hz
      rw [hz] at hω
      linarith
    · exact hNull
  have hLowerNull (t : ℝ) (ht : 0 < t) :
      μ {ω | ∑ i ∈ Finset.range n, (X i ω - μ[X i]) ≤ -t} = 0 := by
    apply measure_mono_null
    · intro ω hω
      change ∑ i ∈ Finset.range n, (X i ω - μ[X i]) ≤ -t at hω
      change ∑ i ∈ Finset.range n, (X i ω - μ[X i]) ≠ 0
      intro hz
      rw [hz] at hω
      linarith
    · exact hNull
  have hAbsNull (t : ℝ) (ht : 0 < t) :
      μ {ω | t ≤ |∑ i ∈ Finset.range n, (X i ω - μ[X i])|} = 0 := by
    apply measure_mono_null
    · intro ω hω
      change t ≤ |∑ i ∈ Finset.range n, (X i ω - μ[X i])| at hω
      change ∑ i ∈ Finset.range n, (X i ω - μ[X i]) ≠ 0
      intro hz
      rw [hz] at hω
      simp at hω
      linarith
    · exact hNull
  refine ⟨?_, ?_⟩
  · intro i hi
    exact hXi i hi
  · intro t ht
    exact ⟨(MeasureTheory.measureReal_eq_zero_iff).2 (hUpperNull t ht),
      (MeasureTheory.measureReal_eq_zero_iff).2 (hLowerNull t ht),
      (MeasureTheory.measureReal_eq_zero_iff).2 (hAbsNull t ht)⟩

/-- Hoeffding's inequality for independent variables in bounded intervals, including both tails and the unit-range sample-mean corollary. -/
@[book_ref "ps-u1-thm-hoeffding"]
theorem hoeffding_inequality {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (X : ℕ → Ω → ℝ)
    (a b : ℕ → ℝ) (hAB : ∀ i < n, a i ≤ b i)
    (hMeas : ∀ i < n, AEMeasurable (X i) μ)
    (hBounds : ∀ i < n, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    (hIndep : ProbabilityTheory.iIndepFun X μ) :
    (hoeffdingRangeSquareSum n a b = 0 →
      (∀ i < n, X i =ᵐ[μ] fun _ => a i) ∧
      (∀ t : ℝ, 0 < t →
        μ.real {ω | t ≤ ∑ i ∈ Finset.range n, (X i ω - μ[X i])} = 0 ∧
        μ.real {ω | ∑ i ∈ Finset.range n, (X i ω - μ[X i]) ≤ -t} = 0 ∧
        μ.real {ω | t ≤ |∑ i ∈ Finset.range n, (X i ω - μ[X i])|} = 0)) ∧
    (0 < hoeffdingRangeSquareSum n a b →
      ∀ t : ℝ, 0 < t →
        μ.real {ω | t ≤ ∑ i ∈ Finset.range n, (X i ω - μ[X i])} ≤
          Real.exp (-2 * t ^ 2 / hoeffdingRangeSquareSum n a b) ∧
        μ.real {ω | ∑ i ∈ Finset.range n, (X i ω - μ[X i]) ≤ -t} ≤
          Real.exp (-2 * t ^ 2 / hoeffdingRangeSquareSum n a b) ∧
        μ.real {ω | t ≤ |∑ i ∈ Finset.range n, (X i ω - μ[X i])|} ≤
          2 * Real.exp (-2 * t ^ 2 / hoeffdingRangeSquareSum n a b)) ∧
    (∀ ε : ℝ, 0 < ε → 0 < n → (∀ i < n, b i - a i ≤ 1) →
      μ.real {ω | (n : ℝ) * ε ≤ |∑ i ∈ Finset.range n, (X i ω - μ[X i])|} ≤
        2 * Real.exp (-2 * (n : ℝ) * ε ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hD0
    exact hoeffding_zero_range μ n X a b hAB hMeas hBounds hD0
  · intro hD t ht
    exact ⟨hoeffding_upper_tail_bound μ n X a b hAB hMeas hBounds hIndep t ht hD,
      hoeffding_lower_tail_bound μ n X a b hAB hMeas hBounds hIndep t ht hD,
      hoeffding_two_sided_tail_bound μ n X a b hAB hMeas hBounds hIndep t ht hD⟩
  · intro ε hε hn hLen
    have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
    let t : ℝ := (n : ℝ) * ε
    have ht : 0 < t := by dsimp [t]; exact mul_pos hnR hε
    have hDle : hoeffdingRangeSquareSum n a b ≤ (n : ℝ) := by
      unfold hoeffdingRangeSquareSum
      calc
        (∑ i ∈ Finset.range n, (b i - a i) ^ 2) ≤
            ∑ i ∈ Finset.range n, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          have h0 : 0 ≤ b i - a i := sub_nonneg.mpr (hAB i (Finset.mem_range.mp hi))
          have h1 := hLen i (Finset.mem_range.mp hi)
          nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
        _ = (n : ℝ) := by simp
    by_cases hD0 : hoeffdingRangeSquareSum n a b = 0
    · have hZero := hoeffding_zero_range μ n X a b hAB hMeas hBounds hD0
      have hAbs := (hZero.2 t ht).2.2
      calc
        μ.real {ω | t ≤ |∑ i ∈ Finset.range n, (X i ω - μ[X i])|} = 0 := hAbs
        _ ≤ 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2) := by positivity
    · have hDpos : 0 < hoeffdingRangeSquareSum n a b :=
        lt_of_le_of_ne (by unfold hoeffdingRangeSquareSum; positivity) (Ne.symm hD0)
      have hTwo := hoeffding_two_sided_tail_bound μ n X a b hAB hMeas hBounds hIndep t ht hDpos
      have hExpArg : -2 * t ^ 2 / hoeffdingRangeSquareSum n a b ≤
          -2 * (n : ℝ) * ε ^ 2 := by
        rw [div_le_iff₀ hDpos]
        have hmul := mul_le_mul_of_nonneg_right hDle (by positivity : 0 ≤ 2 * (n : ℝ) * ε ^ 2)
        dsimp [t] at *
        nlinarith [hmul]
      calc
        μ.real {ω | (n : ℝ) * ε ≤ |∑ i ∈ Finset.range n, (X i ω - μ[X i])|} ≤
            2 * Real.exp (-2 * t ^ 2 / hoeffdingRangeSquareSum n a b) := by simpa [t] using hTwo
        _ ≤ 2 * Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExpArg) (by positivity)

end ProbabilityStatistics.ProbabilitySpaces

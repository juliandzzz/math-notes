module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace RealAnalysis.Convergence

open Filter Set
open scoped Topology ENNReal MeasureTheory

/-- Pointwise convergence of a real-valued sequence of functions. -/
@[book_ref "ra-extA-def-pointwise"]
def PointwiseConverges {Ω : Type*} (f : ℕ → Ω → ℝ) (g : Ω → ℝ) : Prop :=
  ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))

/-- Almost-everywhere pointwise convergence of a real-valued sequence. -/
@[book_ref "ra-extA-def-pointwise"]
def AlmostEverywhereConverges {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) : Prop :=
  ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))

/-- Convergence in measure, using Mathlib's equivalent extended-distance definition. -/
@[book_ref "ra-extA-def-in-measure"]
abbrev ConvergesInMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) : Prop :=
  MeasureTheory.TendstoInMeasure μ f atTop g

/-- The Cauchy criterion in measure: for each positive error and measure tolerance,
eventually every pair of terms has an exceptional set of measure below that tolerance. -/
@[book_ref "ra-extA-def-cauchy-measure"]
def CauchyInMeasure {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
    μ {x | ε ≤ |f n x - f m x|} < ENNReal.ofReal δ

/-- Uniform convergence on a measure space gives pointwise and almost-everywhere convergence. -/
@[book_ref "ra-extA-prop-implications"]
theorem uniform_implies_pointwise_and_ae {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (h : TendstoUniformly f g atTop) :
    PointwiseConverges f g ∧ AlmostEverywhereConverges μ f g := by
  have hpt : PointwiseConverges f g := by
    intro x
    exact h.tendstoUniformlyOnFilter.tendsto_at le_top
  exact ⟨hpt, Filter.Eventually.of_forall hpt⟩

/-- Uniform convergence implies convergence in measure on every measure space. -/
@[book_ref "ra-extA-prop-implications"]
theorem uniform_implies_in_measure {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (h : TendstoUniformly f g atTop) :
    ConvergesInMeasure μ f g := by
  change MeasureTheory.TendstoInMeasure μ f atTop g
  rw [MeasureTheory.tendstoInMeasure_iff_norm]
  intro ε hε
  have hsmall : ∀ᶠ n : ℕ in atTop, ∀ x, ‖f n x - g x‖ < ε := by
    have hdist :=
      (Filter.HasBasis.tendstoUniformly_iff_of_uniformity Metric.uniformity_basis_dist).mp h ε hε
    filter_upwards [hdist] with n hn x
    simpa [dist_eq_norm, norm_sub_rev] using hn x
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  refine ⟨N, fun n hn => ?_⟩
  have hempty : {x | ε ≤ |f n x - g x|} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_le_of_gt (by simpa [Real.norm_eq_abs] using hN n hn x)
  simp [hempty]

/-- On a finite measure space, almost-everywhere convergence implies convergence in measure. -/
@[book_ref "ra-extA-prop-implications"]
theorem ae_implies_in_measure {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsFiniteMeasure μ] (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, Measurable (f n)) (hg : Measurable g)
    (hfg : AlmostEverywhereConverges μ f g) : ConvergesInMeasure μ f g := by
  change MeasureTheory.TendstoInMeasure μ f atTop g
  exact MeasureTheory.tendstoInMeasure_of_tendsto_ae_of_measurable_edist
    (fun n => (hf n).edist hg) hfg

/-- Convergence in measure has a subsequence converging almost everywhere to the same limit. -/
@[book_ref "ra-extA-prop-implications"]
theorem in_measure_has_ae_subsequence {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (h : ConvergesInMeasure μ f g) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ AlmostEverywhereConverges μ (fun k => f (ns k)) g := by
  exact h.exists_seq_tendsto_ae

/-- Egorov's theorem on a finite measure space: uniform convergence outside a set of
arbitrarily small measure. -/
@[book_ref "ra-extA-thm-egorov"]
theorem egorov {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsFiniteMeasure μ]
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (hf : ∀ n, Measurable (f n))
    (hg : Measurable g) (hfg : AlmostEverywhereConverges μ f g)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ E, MeasurableSet E ∧ μ E < ENNReal.ofReal δ ∧ TendstoUniformlyOn f g atTop Eᶜ := by
  have hδ' : 0 < ENNReal.ofReal (δ / 2) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨E, hE, hmass, hunif⟩ :=
    MeasureTheory.tendstoUniformlyOn_of_ae_tendsto_of_measurable_edist'
      (fun n => (hf n).edist hg) hfg hδ'
  refine ⟨E, hE, ?_, hunif⟩
  exact lt_of_le_of_lt hmass ((ENNReal.ofReal_lt_ofReal_iff hδ).2 (by linarith))

/-- Uniform integrability on a finite measure space, in Mathlib's equivalent probability-theory
formulation at exponent one. Its API identifies this with uniformly vanishing integral tails. -/
@[book_ref "ra-extA-def-ui"]
abbrev UniformlyIntegrable {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ]
    (f : ℕ → Ω → ℝ) : Prop :=
  MeasureTheory.UniformIntegrable f (1 : ℝ≥0∞) μ

/-- The explicit subsequence conclusion requested in the exercise. -/
@[book_ref "ra-extA-ex-subsequence"]
theorem exercise_subsequence {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (h : ConvergesInMeasure μ f g) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ AlmostEverywhereConverges μ (fun k => f (ns k)) g := by
  exact h.exists_seq_tendsto_ae

end RealAnalysis.Convergence

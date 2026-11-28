module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace RealAnalysis.LebesgueIntegration

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

/-!
# Lebesgue integration

This module records the parts of the chapter whose hypotheses and conclusions are
available directly in Mathlib's Lebesgue and Bochner integral APIs. Results requiring
the construction of the rectangle premeasure, the Darboux-to-Lebesgue bridge, or
specific interval computations are intentionally left as gaps rather than replaced
by weaker proxy statements.
-/

section SimpleFunctions

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Mathlib's canonical simple-function integral, represented as the sum over
the measurable level sets of a nonnegative simple function. -/
@[book_ref "ra-u06-lem-simple-integral"]
noncomputable def simpleLebesgueIntegral (φ : SimpleFunc Ω ENNReal) : ENNReal := φ.lintegral μ

/-- The simple-function integral is additive. -/
@[book_ref "ra-u06-lem-simple-integral"]
theorem simpleLebesgueIntegral_add (φ ψ : SimpleFunc Ω ENNReal) :
    simpleLebesgueIntegral μ (φ + ψ) = simpleLebesgueIntegral μ φ + simpleLebesgueIntegral μ ψ := by
  exact SimpleFunc.add_lintegral φ ψ

/-- The simple-function integral is positively homogeneous. -/
@[book_ref "ra-u06-lem-simple-integral"]
theorem simpleLebesgueIntegral_const_mul (c : ENNReal) (φ : SimpleFunc Ω ENNReal) :
    simpleLebesgueIntegral μ (SimpleFunc.const Ω c * φ) =
      c * simpleLebesgueIntegral μ φ := by
  exact SimpleFunc.const_mul_lintegral φ c

/-- The simple-function integral preserves pointwise order. -/
@[book_ref "ra-u06-lem-simple-integral"]
theorem simpleLebesgueIntegral_mono {φ ψ : SimpleFunc Ω ENNReal} (h : φ ≤ ψ) :
    simpleLebesgueIntegral μ φ ≤ simpleLebesgueIntegral μ ψ := by
  exact SimpleFunc.lintegral_mono_fun h

end SimpleFunctions

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The nonnegative Lebesgue integral, using Mathlib's supremum-over-simple-functions
definition of `lintegral`. -/
@[book_ref "ra-u06-def-integral"]
noncomputable abbrev nonnegativeLebesgueIntegral (μ : Measure Ω) (f : Ω → ℝ≥0∞)
    (_hf : Measurable f) : ℝ≥0∞ :=
  ∫⁻ x, f x ∂μ

/-- Integrability of a real-valued function means finite integral of its absolute value,
as in the chapter; this is Mathlib's `Integrable` predicate on `ℝ`. -/
@[book_ref "ra-u06-def-integral"]
abbrev realLebesgueIntegrable (μ : Measure Ω) (f : Ω → ℝ) : Prop := Integrable f μ

/-- The real Lebesgue integral of an integrable function is the Bochner integral. -/
@[book_ref "ra-u06-def-integral"]
noncomputable abbrev realLebesgueIntegral (μ : Measure Ω) (f : Ω → ℝ)
    (_hf : Integrable f μ) : ℝ :=
  ∫ x, f x ∂μ

end Definitions

section Examples

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Integration against a Dirac measure evaluates a measurable nonnegative function
at the atom. -/
@[book_ref "ra-u06-ex-dirichlet-and-dirac"]
theorem lintegral_dirac_evaluation (x : Ω) (f : Ω → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂Measure.dirac x = f x := by
  exact MeasureTheory.lintegral_dirac' x hf

end Examples

section NonnegativeProperties

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Monotonicity of the nonnegative Lebesgue integral. -/
@[book_ref "ra-u06-prop-basic"]
theorem nonnegative_integral_mono {f g : Ω → ℝ≥0∞} (_hf : Measurable f) (_hg : Measurable g)
    (hfg : f ≤ g) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, g x ∂μ :=
  MeasureTheory.lintegral_mono hfg

/-- Positive homogeneity for a finite nonnegative scalar. -/
@[book_ref "ra-u06-prop-basic"]
theorem nonnegative_integral_smul (c : NNReal) {f : Ω → ENNReal} (hf : Measurable f) :
    ∫⁻ x, (c : ENNReal) * f x ∂μ = (c : ENNReal) * ∫⁻ x, f x ∂μ := by
  exact MeasureTheory.lintegral_const_mul (c : ENNReal) hf

/-- Additivity for nonnegative measurable functions. -/
@[book_ref "ra-u06-prop-basic"]
theorem nonnegative_integral_add {f g : Ω → ENNReal} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, f x + g x ∂μ = (∫⁻ x, f x ∂μ) + ∫⁻ x, g x ∂μ := by
  exact MeasureTheory.lintegral_add_aux hf hg

/-- The integral of an indicator is the measure of its measurable set. -/
@[book_ref "ra-u06-prop-basic"]
theorem nonnegative_integral_indicator {E : Set Ω} (hE : MeasurableSet E) :
    ∫⁻ x, E.indicator (fun _ : Ω => (1 : ℝ≥0∞)) x ∂μ = μ E := by
  exact MeasureTheory.lintegral_indicator_one hE

end NonnegativeProperties

section SignedProperties

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Integrable real functions are closed under real linear combinations, with the
corresponding linearity of their integrals. -/
@[book_ref "ra-u06-prop-signed-integral"]
theorem real_integral_linear_combination {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (α β : ℝ) :
    Integrable (fun x => α * f x + β * g x) μ ∧
      (∫ x, α * f x + β * g x ∂μ) = α * (∫ x, f x ∂μ) + β * (∫ x, g x ∂μ) := by
  have hα : Integrable (fun x => α * f x) μ := hf.const_mul α
  have hβ : Integrable (fun x => β * g x) μ := hg.const_mul β
  refine ⟨hα.add hβ, ?_⟩
  rw [integral_add hα hβ, integral_const_mul, integral_const_mul]

/-- The absolute value of an integrable real integral is bounded by the integral
of the absolute value. -/
@[book_ref "ra-u06-prop-signed-integral"]
theorem abs_integral_le_lintegral_abs {f : Ω → ℝ} (_hf : Integrable f μ) :
    |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
  exact MeasureTheory.abs_integral_le_integral_abs

/-- Almost-everywhere equal integrable functions have the same integral. -/
@[book_ref "ra-u06-prop-signed-integral"]
theorem integral_congr_ae {f g : Ω → ℝ} (_hf : Integrable f μ) (_hg : Integrable g μ)
    (hfg : f =ᵐ[μ] g) :
    ∫ x, f x ∂μ = ∫ x, g x ∂μ := by
  exact MeasureTheory.integral_congr_ae hfg

end SignedProperties

section ConvergenceTheorems

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Monotone convergence for a pointwise increasing sequence of measurable
nonnegative functions. -/
@[book_ref "ra-u06-thm-mct"]
theorem monotone_convergence {f : ℕ → Ω → ℝ≥0∞} {F : Ω → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hmono : ∀ n x, f n x ≤ f (n + 1) x)
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x))) :
    Measurable F ∧ Tendsto (fun n => ∫⁻ x, f n x ∂μ) atTop (𝓝 (∫⁻ x, F x ∂μ)) := by
  have hmono' : ∀ᵐ x ∂μ, Monotone (fun n => f n x) := by
    filter_upwards [] with x
    exact monotone_nat_of_le_succ (fun n => hmono n x)
  have hlim' : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)) :=
    Filter.Eventually.of_forall hlim
  have hF : Measurable F := measurable_of_tendsto_metrizable hf (tendsto_pi_nhds.2 hlim)
  refine ⟨hF, ?_⟩
  exact MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone
    (fun n => (hf n).aemeasurable) hmono' hlim'

/-- Beppo--Levi: a nonnegative measurable series can be integrated term by term. -/
@[book_ref "ra-u06-cor-beppo-levi"]
theorem lintegral_tsum {f : ℕ+ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    ∫⁻ x, ∑' n, f n x ∂μ = ∑' n, ∫⁻ x, f n x ∂μ := by
  exact MeasureTheory.lintegral_tsum (fun n => (hf n).aemeasurable)

/-- Fatou's lemma for a sequence of nonnegative measurable functions. -/
@[book_ref "ra-u06-thm-fatou"]
theorem fatou_lemma {f : ℕ → Ω → ℝ≥0∞} (hf : ∀ n, Measurable (f n)) :
    ∫⁻ x, liminf (fun n => f n x) atTop ∂μ ≤
      Filter.liminf (fun n => ∫⁻ x, f n x ∂μ) atTop := by
  exact MeasureTheory.lintegral_liminf_le (u := atTop) hf

/-- Dominated convergence for integrable real functions, including integrability of
the limit and convergence in the `L¹` seminorm (expressed as a nonnegative integral). -/
@[book_ref "ra-u06-thm-dct"]
theorem dominated_convergence {f : ℕ → Ω → ℝ} {F g : Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) (hF : Measurable F) (hg : Integrable g μ)
    (hg_nonneg : ∀ x, 0 ≤ g x)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ g x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x))) :
    Integrable F μ ∧
      Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) ∧
    Tendsto (fun n => ∫⁻ x, ENNReal.ofReal ‖f n x - F x‖ ∂μ) atTop (𝓝 0) := by
  have hg_abs : Integrable (fun x => |g x|) μ := by
    simpa only [abs_of_nonneg (hg_nonneg _)] using hg
  have hbound_abs : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ |g x| := by
    intro n
    filter_upwards [hbound n] with x hx
    simpa only [abs_of_nonneg (hg_nonneg x)] using hx
  have hf' : ∀ n, AEStronglyMeasurable (f n) μ := fun n => (hf n).aestronglyMeasurable
  have hFmeas : AEStronglyMeasurable F μ := hF.aestronglyMeasurable
  have hFfinite : HasFiniteIntegral F μ :=
    hasFiniteIntegral_of_dominated_convergence hg_abs.hasFiniteIntegral hbound_abs hlim
  have hFint : Integrable F μ := ⟨hFmeas, hFfinite⟩
  refine ⟨hFint, ?_, ?_⟩
  · exact tendsto_integral_of_dominated_convergence g hf' hg hbound hlim
  · exact tendsto_lintegral_norm_of_dominated_convergence hf' hg_abs.hasFiniteIntegral hbound_abs hlim

/-- Bounded convergence on a finite measure space. -/
@[book_ref "ra-u06-cor-bounded"]
theorem bounded_convergence [IsFiniteMeasure μ] {f : ℕ → Ω → ℝ} {F : Ω → ℝ} (M : ℝ)
    (hf : ∀ n, Measurable (f n)) (_hF : Measurable F)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ M)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x))) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) := by
  exact tendsto_integral_filter_of_norm_le_const (l := atTop)
    (Filter.Eventually.of_forall fun n => (hf n).aestronglyMeasurable)
    ⟨M, Filter.Eventually.of_forall hbound⟩ hlim

end ConvergenceTheorems

section Pushforward

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- Change of variables for push-forward measures and nonnegative measurable
functions. -/
@[book_ref "ra-u06-prop-pushforward"]
theorem pushforward_lintegral (μ : Measure Ω) (T : Ω → Y) (hT : Measurable T)
    (g : Y → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ y, g y ∂Measure.map T μ = ∫⁻ x, g (T x) ∂μ := by
  exact MeasureTheory.lintegral_map hg hT

end Pushforward

section Products

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y}

/-- Tonelli's theorem for a nonnegative measurable function on a sigma-finite
product space, in both integration orders. -/
@[book_ref "ra-u06-thm-tonelli"]
theorem tonelli_lintegral [SigmaFinite μ] [SigmaFinite ν] (f : X × Y → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ z, f z ∂μ.prod ν = ∫⁻ x, ∫⁻ y, f (x, y) ∂ν ∂μ) ∧
      (∫⁻ z, f z ∂μ.prod ν = ∫⁻ y, ∫⁻ x, f (x, y) ∂μ ∂ν) := by
  constructor
  · exact MeasureTheory.lintegral_prod f hf.aemeasurable
  · exact MeasureTheory.lintegral_prod_symm f hf.aemeasurable

/-- Fubini's theorem for an absolutely integrable real-valued function on a
sigma-finite product space. -/
@[book_ref "ra-u06-thm-fubini"]
theorem fubini_integrable [SigmaFinite μ] [SigmaFinite ν] (f : X × Y → ℝ)
    (hf : Integrable f (μ.prod ν)) :
    Integrable (fun x => ∫ y, f (x, y) ∂ν) μ ∧
      (∀ᵐ x ∂μ, Integrable (fun y => f (x, y)) ν) ∧
      Integrable (fun y => ∫ x, f (x, y) ∂μ) ν ∧
      (∫ z, f z ∂μ.prod ν = ∫ x, ∫ y, f (x, y) ∂ν ∂μ) ∧
      (∫ z, f z ∂μ.prod ν = ∫ y, ∫ x, f (x, y) ∂μ ∂ν) := by
  refine ⟨hf.integral_prod_left, hf.prod_right_ae, hf.integral_prod_right, ?_, ?_⟩
  · exact MeasureTheory.integral_prod f hf
  · exact MeasureTheory.integral_prod_symm f hf

/-- The area of a measurable subset of the plane is the integral of its vertical
section indicators. -/
@[book_ref "ra-u06-ex-area"]
theorem area_by_vertical_sections (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) :
    (volume.prod volume) s = ∫⁻ x, volume (Prod.mk x ⁻¹' s) ∂volume := by
  exact MeasureTheory.Measure.prod_apply hs

end Products

section Exercises

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- A measurable nonnegative function has integral zero exactly when it vanishes
almost everywhere. -/
@[book_ref "ra-u06-ex-zero"]
theorem zero_lintegral_iff_ae_zero {f : Ω → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂μ = 0) ↔ f =ᵐ[μ] 0 := by
  exact MeasureTheory.lintegral_eq_zero_iff hf

/-- Fatou's lemma implies that an almost-everywhere limit has finite integral when
the integrals of the sequence have a finite supremum. -/
@[book_ref "ra-u06-ex-fatou"]
theorem fatou_finite_integral {f : ℕ → Ω → ℝ≥0∞} {F : Ω → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n))
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (F x)))
    (hsup : (⨆ n, ∫⁻ x, f n x ∂μ) < ∞) :
    ∫⁻ x, F x ∂μ < ∞ := by
  have h_eq : (fun x => liminf (fun n => f n x) atTop) =ᵐ[μ] F :=
    hlim.mono fun _ hx => hx.liminf_eq
  have h_liminf_le :
      Filter.liminf (fun n => ∫⁻ x, f n x ∂μ) atTop ≤ ⨆ n, ∫⁻ x, f n x ∂μ :=
    Filter.liminf_le_of_frequently_le' <|
      Frequently.of_forall fun n => le_iSup (fun n => ∫⁻ x, f n x ∂μ) n
  calc
    ∫⁻ x, F x ∂μ = ∫⁻ x, liminf (fun n => f n x) atTop ∂μ :=
      (MeasureTheory.lintegral_congr_ae h_eq).symm
    _ ≤ Filter.liminf (fun n => ∫⁻ x, f n x ∂μ) atTop :=
      MeasureTheory.lintegral_liminf_le (u := atTop) hf
    _ ≤ ⨆ n, ∫⁻ x, f n x ∂μ := h_liminf_le
    _ < ∞ := hsup

end Exercises

end RealAnalysis.LebesgueIntegration

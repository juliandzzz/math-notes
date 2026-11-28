module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace RealAnalysis.LpAndRadonNikodym

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

/-!
# Lp spaces, signed measures, and Radon–Nikodym

The declarations below reuse Mathlib's quotient `Lp` spaces, extended-Lp seminorms,
signed measures, and measure decompositions. Statements are tagged only when they
formalize the corresponding textbook assertion (or an explicit part of a bundled
assertion); the remaining constructions and examples are listed as gaps in the
companion report.
-/

section Lp

/-- The textbook `L^p(μ)` quotient for an exponent in `[1,∞]`.
Mathlib's `Lp` consists of a.e.-equivalence classes with finite extended `Lp` norm;
the exponent bound supplies the normed-space range used in the chapter. -/
@[book_ref "ra-u07-def-lp"]
abbrev LpSpace {Ω : Type*} [MeasurableSpace Ω] (K : Type*) [RCLike K]
    (μ : Measure Ω) (p : ℝ≥0∞) (_hp : 1 ≤ p) :=
  MeasureTheory.Lp K p μ

/-- The finite-exponent part of density of simple functions in `L^p`.
For finite `p`, an integrable finite-valued simple function has finite-measure
nonzero support; the separate `p = ∞` approximation clause is not asserted here. -/
@[book_ref "ra-u07-thm-simple-density"]
theorem simpleFunctions_dense_finite {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (K : Type*) [RCLike K] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    Dense (MeasureTheory.Lp.simpleFunc K p μ : Set (MeasureTheory.Lp K p μ)) := by
  exact MeasureTheory.Lp.simpleFunc.dense hp_top

/-- Young's scalar inequality for conjugate exponents and nonnegative scalars. -/
@[book_ref "ra-u07-thm-young"]
theorem young_inequality {p q a b : ℝ} (hpq : p.HolderConjugate q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ a ^ p / p + b ^ q / q :=
  Real.young_inequality_of_nonneg ha hb hpq

/-- Hölder's inequality, including the endpoint exponents, in extended-Lp form.
The `ENNReal` Hölder-triple hypothesis represents `1/p + 1/q = 1`, including
`(p,q) = (1,∞)` and `(∞,1)`; `eLpNorm` at exponent `1` is the integral of the
absolute value. -/
@[book_ref "ra-u07-thm-holder"]
theorem holder_inequality {Ω K : Type*} [MeasurableSpace Ω] [RCLike K]
    {μ : Measure Ω} {p q : ℝ≥0∞} (hpq : ENNReal.HolderTriple p q 1)
    {f g : Ω → K} (hf : MemLp f p μ) (hg : MemLp g q μ) :
    MemLp (fun x => f x * g x) 1 μ ∧
      eLpNorm (fun x => f x * g x) 1 μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  refine ⟨MeasureTheory.MemLp.mul hf hg (hpqr := hpq), ?_⟩
  simpa using (MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm
    (p := p) (q := q) (r := 1) (fun x y : K => x * y) 1 continuous_mul
    hf.aestronglyMeasurable hg.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      simp [one_mul]) (hpqr := hpq))

/-- Minkowski's inequality for all `p ∈ [1,∞]`, together with closure of `L^p`
under addition. -/
@[book_ref "ra-u07-thm-minkowski"]
theorem minkowski_inequality {Ω K : Type*} [MeasurableSpace Ω] [RCLike K]
    {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p) {f g : Ω → K}
    (hf : MemLp f p μ) (hg : MemLp g p μ) :
    MemLp (fun x => f x + g x) p μ ∧
      eLpNorm (fun x => f x + g x) p μ ≤ eLpNorm f p μ + eLpNorm g p μ := by
  exact ⟨hf.add hg, MeasureTheory.eLpNorm_add_le hp⟩

/-- Riesz–Fischer: `L^p(μ)` is complete for every exponent in `[1,∞]`. -/
@[book_ref "ra-u07-thm-riesz-fischer"]
theorem riesz_fischer {Ω K : Type*} [MeasurableSpace Ω] [RCLike K]
    (μ : Measure Ω) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    CompleteSpace (MeasureTheory.Lp K p μ) := by
  infer_instance

/-- The standard integrated inner product and completeness make `L²(μ)` a Hilbert
space over either scalar field. -/
local instance lpTwoFact : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

@[book_ref "ra-u07-cor-l2-hilbert"]
theorem l2_is_hilbert {Ω K : Type*} [MeasurableSpace Ω] [RCLike K]
    (μ : Measure Ω) :
    Nonempty (InnerProductSpace K (MeasureTheory.Lp K 2 μ)) ∧
      CompleteSpace (MeasureTheory.Lp K 2 μ) := by
  exact ⟨⟨inferInstance⟩, inferInstance⟩

/-- The canonical `L²` inner product, written in the textbook's linear-first
complex convention. -/
@[book_ref "ra-u07-cor-l2-hilbert"]
theorem l2_pairing_eq_integral {Ω K : Type*} [MeasurableSpace Ω] [RCLike K]
    (μ : Measure Ω) (f g : MeasureTheory.Lp K 2 μ) :
    ⟪g, f⟫_K = ∫ x, f x * star (g x) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  simp [RCLike.inner_apply]

end Lp

section SignedMeasures

/-- A finite signed measure on a measurable space, represented by Mathlib's
countably additive real vector measure. -/
@[book_ref "ra-u07-def-signed"]
abbrev SignedMeasureOn (Ω : Type*) [MeasurableSpace Ω] :=
  MeasureTheory.SignedMeasure Ω

/-- Absolute continuity for a signed measure is absolute continuity of its
total-variation measure. -/
@[book_ref "ra-u07-def-signed"]
def signedAbsolutelyContinuous {Ω : Type*} [MeasurableSpace Ω]
    (ν : SignedMeasureOn Ω) (μ : Measure Ω) : Prop :=
  ν.totalVariation ≪ μ

/-- Mutual singularity of positive measures in its measurable-set formulation. -/
@[book_ref "ra-u07-def-signed"]
abbrev measuresMutuallySingular {Ω : Type*} [MeasurableSpace Ω]
    (α β : Measure Ω) : Prop := α ⟂ₘ β

/-- Mathlib's Jordan-defined total variation agrees with the partition-supremum
variation in the textbook definition. -/
@[book_ref "ra-u07-def-signed"]
theorem totalVariation_eq_partitionVariation {Ω : Type*} [MeasurableSpace Ω]
    (ν : SignedMeasureOn Ω) : ν.totalVariation = ν.variation :=
  MeasureTheory.SignedMeasure.totalVariation_eq_variation ν

/-- The Hahn decomposition: a measurable negative set has a positive complement. -/
@[book_ref "ra-u07-thm-jordan"]
theorem exists_hahn_decomposition {Ω : Type*} [MeasurableSpace Ω]
    (ν : SignedMeasureOn Ω) :
    ∃ N : Set Ω, MeasurableSet N ∧ ν ≤[N] 0 ∧ 0 ≤[Nᶜ] ν := by
  obtain ⟨N, hN, hneg, hpos, _, _⟩ := ν.toJordanDecomposition.exists_compl_positive_negative
  refine ⟨N, hN, ?_, ?_⟩
  · rw [← MeasureTheory.SignedMeasure.toSignedMeasure_toJordanDecomposition ν]
    exact hneg
  · rw [← MeasureTheory.SignedMeasure.toSignedMeasure_toJordanDecomposition ν]
    exact hpos

/-- A signed measure has a unique pair of finite, mutually singular Jordan parts.
The `JordanDecomposition` type consists precisely of such pairs, and its associated
signed measure is the positive part minus the negative part. -/
@[book_ref "ra-u07-thm-jordan"]
theorem jordan_decomposition_existsUnique {Ω : Type*} [MeasurableSpace Ω]
    (ν : SignedMeasureOn Ω) :
    ∃! j : MeasureTheory.JordanDecomposition Ω, j.toSignedMeasure = ν := by
  refine ⟨ν.toJordanDecomposition, MeasureTheory.SignedMeasure.toSignedMeasure_toJordanDecomposition ν, ?_⟩
  intro j hj
  apply MeasureTheory.JordanDecomposition.toSignedMeasure_injective
  rw [hj, MeasureTheory.SignedMeasure.toSignedMeasure_toJordanDecomposition]

/-- The total variation is the sum of the two Jordan parts. -/
@[book_ref "ra-u07-thm-jordan"]
theorem totalVariation_eq_jordanParts {Ω : Type*} [MeasurableSpace Ω]
    (ν : SignedMeasureOn Ω) :
    ν.totalVariation = ν.toJordanDecomposition.posPart + ν.toJordanDecomposition.negPart := rfl

end SignedMeasures

section MeasureDecompositions

/-- Positive-measure case of Radon–Nikodym: absolute continuity gives the exact
with-density representation for a sigma-finite reference measure. -/
@[book_ref "ra-u07-thm-rn"]
theorem radon_nikodym_positive {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} [SigmaFinite μ] [IsFiniteMeasure ν] (hνμ : ν ≪ μ) :
    μ.withDensity (MeasureTheory.Measure.rnDeriv ν μ) = ν := by
  exact MeasureTheory.Measure.withDensity_rnDeriv_eq ν μ hνμ

/-- Existence of the Lebesgue decomposition for finite positive measures, in
Mathlib's canonical singular-part and density representation. -/
@[book_ref "ra-u07-thm-lebesgue-decomp"]
theorem lebesgue_decomposition_exists {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ ν₁ ν₂ : Measure Ω, ν = ν₁ + ν₂ ∧ ν₁ ≪ μ ∧ ν₂ ⟂ₘ μ := by
  let ν₁ := μ.withDensity (MeasureTheory.Measure.rnDeriv ν μ)
  let ν₂ := ν.singularPart μ
  have hdec := MeasureTheory.Measure.haveLebesgueDecomposition_add ν μ
  refine ⟨ν₁, ν₂, ?_, MeasureTheory.withDensity_absolutelyContinuous μ _,
    MeasureTheory.Measure.mutuallySingular_singularPart ν μ⟩
  simpa [ν₁, ν₂, add_comm] using hdec

end MeasureDecompositions

end RealAnalysis.LpAndRadonNikodym

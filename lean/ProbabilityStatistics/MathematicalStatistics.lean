module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
public import Mathlib
public import ProbabilityStatistics.ProbabilitySpaces
public meta import WebMeta



@[expose]
public section

/-!
# Finite Bernoulli statistics

This module encodes a single Bernoulli observation as a two-point finite model.
For a success probability `p`, expectation weights the value at `false` by
`1 - p` and the value at `true` by `p`. The indicator of success is unbiased
for `p`, and its variance is `p * (1 - p)`. The probability assumptions
`0 ≤ p ≤ 1` make the weights a genuine probability distribution; the algebraic
identities themselves hold for every real `p`.
-/

namespace ProbabilityStatistics.MathematicalStatistics

/-- Expectation of a real-valued statistic in the two-outcome Bernoulli model. -/
def bernoulliExpectation (p : ℝ) (f : Bool → ℝ) : ℝ :=
  (1 - p) * f false + p * f true

/-- The success indicator, represented as a real-valued statistic. -/
def bernoulliValue (b : Bool) : ℝ := if b then 1 else 0

-- BEGIN: ps-statistics-finite
/-- A Bernoulli success indicator is unbiased for its success probability. -/
theorem bernoulliValue_unbiased (p : ℝ) (_hp₀ : 0 ≤ p) (_hp₁ : p ≤ 1) :
    bernoulliExpectation p bernoulliValue = p := by
  simp [bernoulliExpectation, bernoulliValue]

/-- The Bernoulli success indicator has variance `p * (1 - p)`. -/
theorem bernoulliValue_variance (p : ℝ) (_hp₀ : 0 ≤ p) (_hp₁ : p ≤ 1) :
    bernoulliExpectation p (fun b => (bernoulliValue b - p) ^ 2) = p * (1 - p) := by
  simp [bernoulliExpectation, bernoulliValue]
  ring
-- END: ps-statistics-finite

end ProbabilityStatistics.MathematicalStatistics



@[expose] public section

namespace ProbabilityStatistics.MathematicalStatistics

open MeasureTheory
open Filter
open scoped ENNReal Topology MeasureTheory ProbabilityTheory

/-- A statistical model is a parameter-indexed family of probability measures on the sample space. -/
@[book_ref "ps-u3-def-model"]
abbrev StatisticalModel (X Θ : Type*) [MeasurableSpace X] :=
  Θ → ProbabilityStatistics.ProbabilitySpaces.ProbabilitySpace X

/-- The joint law of an i.i.d. sample is the product of the common model law. -/
@[book_ref "ps-u3-def-model"]
noncomputable def iidSampleLaw {X Θ : Type*} [MeasurableSpace X]
    (model : StatisticalModel X Θ) (θ : Θ) (n : ℕ) : Measure (Fin n → X) :=
  Measure.pi (fun _ : Fin n => (model θ : Measure X))

/-- A likelihood evaluates the model density at the observed data. -/
@[book_ref "ps-u3-def-likelihood"]
def likelihood {X Θ : Type*} (density : Θ → X → ℝ) (x : X) (θ : Θ) : ℝ :=
  density θ x

/-- The log-likelihood is the logarithm of a positive likelihood. -/
@[book_ref "ps-u3-def-likelihood"]
noncomputable def logLikelihood {X Θ : Type*} (density : Θ → X → ℝ) (x : X)
    (θ : {θ : Θ // 0 < likelihood density x θ}) : ℝ :=
  Real.log (likelihood density x θ.1)

/-- A measurable estimator is an MLE when its likelihood equals the supremum over the parameter space. -/
@[book_ref "ps-u3-def-mle"]
def IsMaximumLikelihoodEstimator {X Θ : Type*} [MeasurableSpace X] [MeasurableSpace Θ]
    (L : X → Θ → ℝ) (hatθ : X → Θ) : Prop :=
  Measurable hatθ ∧ ∀ x, BddAbove (Set.range (L x)) ∧
    L x (hatθ x) = sSup (Set.range (L x))

/-- The method-of-moments equations match empirical moments to their model expectations. -/
@[book_ref "ps-u3-def-moments"]
def SatisfiesMomentEquations {X Θ : Type*} [MeasurableSpace X] {n r : ℕ}
    (model : StatisticalModel X Θ) (g : Fin r → X → ℝ) (x : Fin n → X) (θ : Θ) : Prop :=
  0 < n ∧ ∀ j, Integrable (g j) (model θ : Measure X) ∧
    (∑ i : Fin n, g j (x i)) / (n : ℝ) = ∫ y, g j y ∂(model θ : Measure X)

/-- Sufficiency means all event conditional probabilities have parameter-free measurable versions through the statistic. -/
@[book_ref "ps-u3-def-sufficient"]
def IsSufficient {X S Θ : Type*} [MeasurableSpace X] [MeasurableSpace S]
    (model : StatisticalModel X Θ) (T : X → S) : Prop :=
  Measurable T ∧ ∀ A : Set X, MeasurableSet A → ∃ q : S → ℝ, Measurable q ∧
    (∀ s, 0 ≤ q s ∧ q s ≤ 1) ∧
    ∀ θ,
      MeasureTheory.condExp (MeasurableSpace.comap T ‹MeasurableSpace S›)
          (model θ : Measure X) (Set.indicator A (fun _ => (1 : ℝ))) =ᵐ[(model θ : Measure X)]
        (fun x => q (T x))

/-- Completeness excludes nonzero integrable functions of the statistic with zero mean for all parameters. -/
@[book_ref "ps-u3-def-complete"]
def IsComplete {X S Θ : Type*} [MeasurableSpace X] [MeasurableSpace S]
    (model : StatisticalModel X Θ) (T : X → S) : Prop :=
  Measurable T ∧ ∀ g : S → ℝ, Measurable g →
    ((∀ θ, Integrable (fun x => g (T x)) (model θ : Measure X) ∧
      ∫ x, g (T x) ∂(model θ : Measure X) = 0) →
      ∀ θ, (fun x => g (T x)) =ᵐ[(model θ : Measure X)] (fun _ => 0))

/-- The estimand is a parameter functional, and bias is mean minus target. -/
@[book_ref "ps-u3-def-estimator"]
noncomputable def estimatorBias {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (δ : Ω → ℝ) (_hδ : Integrable δ μ) (τ : ℝ) : ℝ :=
  (∫ ω, δ ω ∂μ) - τ

/-- An estimator is unbiased for a target when its expectation equals that target. -/
@[book_ref "ps-u3-def-estimator"]
def IsUnbiased {Ω Θ : Type*} [MeasurableSpace Ω] (model : StatisticalModel Ω Θ)
    (δ : Ω → ℝ) (τ : Θ → ℝ) : Prop :=
  ∀ θ, Integrable δ (model θ : Measure Ω) ∧
    ∫ ω, δ ω ∂(model θ : Measure Ω) = τ θ

/-- Variance is the expected squared deviation from the mean. -/
@[book_ref "ps-u3-def-estimator"]
noncomputable def estimatorVariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (δ : Ω → ℝ) (_hδ : MemLp δ 2 μ) : ℝ :=
  ∫ ω, (δ ω - ∫ y, δ y ∂μ) ^ 2 ∂μ

/-- Mean squared error is the expected squared error from the estimand. -/
@[book_ref "ps-u3-def-estimator"]
noncomputable def meanSquaredError {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (δ : Ω → ℝ) (_hδ : MemLp δ 2 μ) (τ : ℝ) : ℝ :=
  ∫ ω, (δ ω - τ) ^ 2 ∂μ

/-- The bias–variance identity holds for every square-integrable estimator on a probability space. -/
@[book_ref "ps-u3-prop-mse"]
theorem biasVarianceDecomposition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (δ : Ω → ℝ) (hδ : MemLp δ 2 μ) (τ : ℝ) :
    meanSquaredError μ δ hδ τ =
      estimatorVariance μ δ hδ + estimatorBias μ δ (hδ.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)) τ ^ 2 := by
  let m := ∫ x, δ x ∂μ
  have hmean : Integrable δ μ := hδ.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hconstMean : MemLp (fun _ : Ω => m) 2 μ := MeasureTheory.memLp_const m
  have hcenter : MemLp (fun x => δ x - m) 2 μ := hδ.sub hconstMean
  have hcenterInt : Integrable (fun x => δ x - m) μ :=
    hcenter.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hcenterSq : Integrable (fun x => (δ x - m) ^ 2) μ := hcenter.integrable_sq
  have hconstant : Integrable (fun _ : Ω => (m - τ) ^ 2) μ := integrable_const _
  have hcross : Integrable (fun x => 2 * (m - τ) * (δ x - m)) μ :=
    hcenterInt.const_mul (2 * (m - τ))
  have hcenterMean : ∫ x, (δ x - m) ∂μ = 0 := by
    rw [integral_sub hmean (integrable_const m), integral_const]
    simp [m]
  calc
    meanSquaredError μ δ hδ τ =
        ∫ x, ((δ x - m) ^ 2 + 2 * (m - τ) * (δ x - m) + (m - τ) ^ 2) ∂μ := by
          unfold meanSquaredError
          apply integral_congr_ae
          filter_upwards [] with x
          ring
    _ = (∫ x, (δ x - m) ^ 2 + 2 * (m - τ) * (δ x - m) ∂μ) +
        (∫ x, (m - τ) ^ 2 ∂μ) := by
          exact integral_add (hcenterSq.add hcross) hconstant
    _ = (∫ x, (δ x - m) ^ 2 ∂μ) +
        (∫ x, 2 * (m - τ) * (δ x - m) ∂μ) +
        (∫ x, (m - τ) ^ 2 ∂μ) := by
          rw [integral_add hcenterSq hcross]
    _ = estimatorVariance μ δ hδ + estimatorBias μ δ hmean τ ^ 2 := by
          rw [integral_const_mul, hcenterMean, integral_const]
          simp [estimatorVariance, estimatorBias, m]

/-- The score is the Fréchet derivative of the log-likelihood in the parameter. -/
@[book_ref "ps-u3-def-information"]
noncomputable def score {X d : Type*} [Fintype d] [MeasurableSpace X]
    (ell : (d → ℝ) → X → ℝ) (θ : d → ℝ) (x : X)
    (_hd : DifferentiableAt ℝ (fun u => ell u x) θ) : (d → ℝ) →L[ℝ] ℝ :=
  fderiv ℝ (fun u => ell u x) θ

/-- Fisher information is the expected outer product of the score, as a bilinear form. -/
@[book_ref "ps-u3-def-information"]
noncomputable def fisherInformation {X d : Type*} [Fintype d] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (ell : (d → ℝ) → X → ℝ) (θ : d → ℝ)
    (derivative : ∀ x, DifferentiableAt ℝ (fun u => ell u x) θ)
    (_hScore : ∀ v, MemLp (fun x => score ell θ x (derivative x) v) 2 μ)
    (v w : d → ℝ) : ℝ :=
  ∫ x, score ell θ x (derivative x) v * score ell θ x (derivative x) w ∂μ

/-- A confidence procedure has uniform finite-sample coverage at least `1 - α`. -/
@[book_ref "ps-u3-def-ci"]
def HasConfidenceCoverage {X Θ : Type*} [MeasurableSpace X] (model : StatisticalModel X Θ)
    (τ : Θ → ℝ) (C : X → Set ℝ) (α : ℝ) : Prop :=
  0 ≤ α ∧ α ≤ 1 ∧ ∀ θ,
    MeasurableSet {x | τ θ ∈ C x} ∧
    1 - α ≤ (model θ : Measure X).real {x | τ θ ∈ C x}

/-- A confidence procedure is an interval procedure when every realized set is an interval. -/
@[book_ref "ps-u3-def-ci"]
def IsConfidenceInterval {X : Type*} (C : X → Set ℝ) : Prop :=
  ∀ x, (C x).OrdConnected

/-- A randomized test is a measurable rejection probability taking values in `[0,1]`. -/
@[book_ref "ps-u3-def-test"]
def IsRandomizedTest {X : Type*} [MeasurableSpace X] (φ : X → ℝ) : Prop :=
  Measurable φ ∧ ∀ x, 0 ≤ φ x ∧ φ x ≤ 1

/-- A nonrandomized test is a measurable indicator-valued rejection rule. -/
@[book_ref "ps-u3-def-test"]
def IsTest {X : Type*} [MeasurableSpace X] (φ : X → ℝ) : Prop :=
  Measurable φ ∧ ∀ x, φ x = 0 ∨ φ x = 1

/-- The size of a test is its worst-case rejection probability over the null set. -/
@[book_ref "ps-u3-def-test"]
noncomputable def testSize {X Θ : Type*} [MeasurableSpace X] (model : StatisticalModel X Θ)
    (null : Set Θ) (_hnull : null.Nonempty) (φ : X → ℝ) (_hφ : IsRandomizedTest φ) : ℝ :=
  sSup {r : ℝ | ∃ θ ∈ null, r = ∫ x, φ x ∂(model θ : Measure X)}

/-- Type-II error is the probability of non-rejection at the alternative. -/
@[book_ref "ps-u3-def-test"]
noncomputable def typeIIError {X Θ : Type*} [MeasurableSpace X] (model : StatisticalModel X Θ)
    (φ : X → ℝ) (_hφ : IsRandomizedTest φ) (θ : Θ) : ℝ :=
  ∫ x, 1 - φ x ∂(model θ : Measure X)

/-- Power is the probability of rejection at a parameter. -/
@[book_ref "ps-u3-def-test"]
noncomputable def testPower {X Θ : Type*} [MeasurableSpace X] (model : StatisticalModel X Θ)
    (φ : X → ℝ) (_hφ : IsRandomizedTest φ) (θ : Θ) : ℝ :=
  ∫ x, φ x ∂(model θ : Measure X)

/-- A p-value is valid when each null distribution is super-uniform. -/
@[book_ref "ps-u3-def-test"]
def IsValidPValue {X Θ : Type*} [MeasurableSpace X] (model : StatisticalModel X Θ)
    (null : Set Θ) (p : X → ℝ) : Prop :=
  Measurable p ∧ (∀ x, 0 ≤ p x ∧ p x ≤ 1) ∧
    ∀ θ ∈ null, ∀ α, 0 ≤ α → α ≤ 1 →
      (model θ : Measure X).real {x | p x ≤ α} ≤ α

/-- Consistency means the estimator's deviation probability tends to zero for every tolerance. -/
@[book_ref "ps-u3-def-consistency"]
def ConsistentAt {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : ℕ → Ω → E) (θ : E) : Prop :=
  (∀ n, Measurable (T n)) ∧ ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => μ.real {ω | ε < ‖T n ω - θ‖}) atTop (𝓝 0)

/-- Evidence is proper when its normalizing integral is positive and finite. -/
@[book_ref "ps-u3-def-bayes"]
def HasProperEvidence {Θ : Type*} [MeasurableSpace Θ]
    (prior : ProbabilityStatistics.ProbabilitySpaces.ProbabilitySpace Θ)
    (likelihoodAtData : Θ → ℝ≥0∞) : Prop :=
  0 < ∫⁻ θ, likelihoodAtData θ ∂(prior : Measure Θ) ∧
    ∫⁻ θ, likelihoodAtData θ ∂(prior : Measure Θ) < ∞

/-- The posterior mass of an event is its likelihood-weighted prior mass normalized by the evidence. -/
@[book_ref "ps-u3-def-bayes"]
noncomputable def posteriorMass {Θ : Type*} [MeasurableSpace Θ]
    (prior : ProbabilityStatistics.ProbabilitySpaces.ProbabilitySpace Θ)
    (likelihoodAtData : Θ → ℝ≥0∞) (_hL : Measurable likelihoodAtData)
    (A : Set Θ) (_hA : MeasurableSet A)
    (_hZ : HasProperEvidence prior likelihoodAtData) : ℝ≥0∞ :=
  (∫⁻ θ in A, likelihoodAtData θ ∂(prior : Measure Θ)) /
    (∫⁻ θ, likelihoodAtData θ ∂(prior : Measure Θ))

/-- Ordinary least squares minimizes the squared Euclidean residual norm. -/
@[book_ref "ps-u3-def-ols"]
noncomputable def olsObjective {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (β : Fin p → ℝ) : ℝ :=
  ∑ i : Fin n, (y i - ∑ j : Fin p, X i j * β j) ^ 2

/-- A least-squares coefficient vector is any global minimizer of the residual objective. -/
@[book_ref "ps-u3-def-ols"]
def IsLeastSquaresMinimizer {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (βhat : Fin p → ℝ) : Prop :=
  ∀ β, olsObjective X y βhat ≤ olsObjective X y β

/-- The usual matrix normal equations for a least-squares coefficient vector. -/
@[book_ref "ps-u3-def-ols"]
def SatisfiesNormalEquations {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (βhat : Fin p → ℝ) : Prop :=
  ∀ j : Fin p, ∑ i : Fin n, X i j * (y i - ∑ k : Fin p, X i k * βhat k) = 0

/-- A density has the one-parameter exponential-family form with its log-partition normalizer. -/
@[book_ref "ps-u3-def-glm"]
def IsExponentialFamilyDensity {Y Θ : Type*} [MeasurableSpace Y] (μ : Measure Y)
    (f : Θ → Y → ℝ) (h T : Y → ℝ) (η A : Θ → ℝ) : Prop :=
  (∀ y, 0 ≤ h y) ∧
    (∀ θ y, f θ y = h y * Real.exp (η θ * T y - A θ)) ∧
    ∀ θ, Real.exp (A θ) = ∫ y, h y * Real.exp (η θ * T y) ∂μ

/-- A GLM applies an invertible link to each conditional mean to obtain a linear predictor. -/
@[book_ref "ps-u3-def-glm"]
def SatisfiesGLMMeanEquation {n p : ℕ} (link : ℝ → ℝ)
    (x : Fin n → Fin p → ℝ) (β : Fin p → ℝ) (mean : Fin n → ℝ) : Prop :=
  Function.Bijective link ∧ ∀ i, link (mean i) = ∑ j : Fin p, x i j * β j

/-- The empirical CDF is the fraction of observations at or below the threshold. -/
@[book_ref "ps-u3-def-ecdf"]
noncomputable def empiricalCDF {n : ℕ} (x : Fin n → ℝ) (_hn : 0 < n) (t : ℝ) : ℝ :=
  ((Finset.univ.filter fun i : Fin n => x i ≤ t).card : ℝ) / n

end ProbabilityStatistics.MathematicalStatistics

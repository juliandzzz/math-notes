module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace ProbabilityStatistics.HighDimProbabilityAndRandomMatrices

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

/-- A random variable is sub-Gaussian when its MGF has the standard quadratic bound.
Mathlib's `HasSubgaussianMGF` also records integrability of every exponential moment. -/
@[book_ref "p11-hdp-def-subgaussian"]
def SubGaussian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    (σSq : ℝ≥0) : Prop :=
  ProbabilityTheory.HasSubgaussianMGF X σSq μ

/-- A centered random variable is sub-exponential when its MGF has the quadratic bound
on the open interval of parameters `|t| < 1 / b`. -/
@[book_ref "p11-hdp-def-subgaussian"]
def SubExponential {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ)
    (νSq : ℝ≥0) (b : ℝ) : Prop :=
  Integrable X μ ∧ (∫ ω, X ω ∂μ) = 0 ∧ 0 < b ∧
    ∀ t : ℝ, |t| < b⁻¹ →
      Integrable (fun ω => Real.exp (t * X ω)) μ ∧
        ProbabilityTheory.mgf X μ t ≤ Real.exp ((νSq : ℝ) * t ^ 2 / 2)

/-- An unscaled real Wigner ensemble: its matrices are symmetric, their upper-triangular entries
are independent and centered, off-diagonal entries have variance one, and each fixed absolute
moment is bounded uniformly in the size and entry indices. -/
@[book_ref "p11-hdp-def-wigner"]
structure WignerEnsemble {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] where
  entries : (n : ℕ) → Ω → Matrix (Fin n) (Fin n) ℝ
  symmetric : ∀ n ω, (entries n ω).IsSymm
  measurable : ∀ n (i j : Fin n), AEMeasurable (fun ω => entries n ω i j) μ
  centered : ∀ n (i j : Fin n), (∫ ω, entries n ω i j ∂μ) = 0
  offDiagonalVariance : ∀ n (i j : Fin n), i ≠ j →
    ProbabilityTheory.variance (fun ω => entries n ω i j) μ = 1
  upperTriangleIndependent : ∀ n, ProbabilityTheory.iIndepFun
    (fun p : {q : Fin n × Fin n // q.1 ≤ q.2} =>
      fun ω => entries n ω p.1.1 p.1.2) μ
  uniformlyBoundedMoments : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ n (i j : Fin n), ∫ ω, |entries n ω i j| ^ k ∂μ ≤ C

/-- The normalized Wigner matrix `n^(-1/2) X_n` associated with the raw ensemble. -/
@[book_ref "p11-hdp-def-wigner"]
noncomputable def WignerEnsemble.normalizedMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (W : WignerEnsemble μ) (n : ℕ) (ω : Ω) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ • W.entries n ω

/-- The Catalan number counts Dyck paths of the corresponding semilength, the combinatorial
factor that appears when leading Wigner trace walks are encoded by up- and down-steps. -/
@[book_ref "p11-hdp-thm-wigner"]
theorem dyck_word_card_eq_catalan (m : ℕ) :
    Fintype.card {p : DyckWord // p.semilength = m} = catalan m :=
  DyckWord.card_dyckWord_semilength_eq_catalan m

/-- The Catalan moment has the central-binomial closed form used in the semicircle law. -/
@[book_ref "p11-hdp-thm-wigner"]
theorem catalan_number_explicit_formula (m : ℕ) :
    catalan m = Nat.centralBinom m / (m + 1) :=
  catalan_eq_centralBinom_div m

/-- The support interval in the Marchenko--Pastur law for aspect ratio `γ`. -/
@[book_ref "p11-hdp-rem-mp"]
def marchenkoPasturSupport (γ : ℝ≥0) : Set ℝ :=
  Set.Icc ((1 - Real.sqrt (γ : ℝ)) ^ 2) ((1 + Real.sqrt (γ : ℝ)) ^ 2)

/-- The Marchenko--Pastur atom at zero, present exactly when the aspect ratio exceeds one. -/
@[book_ref "p11-hdp-rem-mp"]
noncomputable def marchenkoPasturZeroAtom (γ : ℝ≥0) : ℝ :=
  if 1 < (γ : ℝ) then 1 - 1 / (γ : ℝ) else 0

/-- Independent sub-Gaussian variables have an additive variance proxy. -/
@[book_ref "p11-hdp-thm-hoeffding-bernstein"]
theorem subGaussian_sum_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : ι → Ω → ℝ} {σSq : ι → ℝ≥0} (s : Finset ι)
    (hIndep : ProbabilityTheory.iIndepFun X μ)
    (hX : ∀ i ∈ s, SubGaussian μ (X i) (σSq i)) :
    SubGaussian μ (fun ω => ∑ i ∈ s, X i ω) (∑ i ∈ s, σSq i) := by
  change ProbabilityTheory.HasSubgaussianMGF _ _ _
  exact ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hIndep hX

/-- Chernoff's two-sided tail bound for a sub-Gaussian random variable. -/
@[book_ref "p11-hdp-thm-hoeffding-bernstein"]
theorem subGaussian_two_sided_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (σSq : ℝ≥0)
    (hX : SubGaussian μ X σSq) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |X ω|} ≤ 2 * Real.exp (-t ^ 2 / (2 * (σSq : ℝ))) := by
  change ProbabilityTheory.HasSubgaussianMGF X σSq μ at hX
  have hUpper : μ.real {ω | t ≤ X ω} ≤ Real.exp (-t ^ 2 / (2 * (σSq : ℝ))):=
    hX.measure_ge_le ht
  have hLower : μ.real {ω | t ≤ -X ω} ≤ Real.exp (-t ^ 2 / (2 * (σSq : ℝ))):=
    hX.neg.measure_ge_le ht
  have hSubset : {ω | t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ -X ω} := by
    intro ω hω
    by_cases hnonneg : 0 ≤ X ω
    · left
      simpa [abs_of_nonneg hnonneg] using hω
    · right
      have hnonpos : X ω ≤ 0 := le_of_not_ge hnonneg
      simpa [abs_of_nonpos hnonpos] using hω
  calc
    μ.real {ω | t ≤ |X ω|} ≤ μ.real ({ω | t ≤ X ω} ∪ {ω | t ≤ -X ω}) :=
      MeasureTheory.measureReal_mono (h₂ := by finiteness) hSubset
    _ ≤ μ.real {ω | t ≤ X ω} + μ.real {ω | t ≤ -X ω} :=
      MeasureTheory.measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * (σSq : ℝ))) + Real.exp (-t ^ 2 / (2 * (σSq : ℝ))) :=
      add_le_add hUpper hLower
    _ = 2 * Real.exp (-t ^ 2 / (2 * (σSq : ℝ))) := by ring

/-- Hoeffding's lemma: centering a variable supported on `[a,b]` gives proxy `(b-a)^2/4`. -/
@[book_ref "p11-hdp-thm-hoeffding-bernstein"]
theorem bounded_centered_subGaussian {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (a b : ℝ)
    (hMeas : AEMeasurable X μ)
    (hBounds : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) :
    SubGaussian μ (fun ω => X ω - μ[X]) ((‖b - a‖₊ / 2) ^ 2) := by
  change ProbabilityTheory.HasSubgaussianMGF _ _ _
  exact ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hMeas hBounds

/-- Popoviciu's variance bound for a random variable supported on a bounded interval. -/
@[book_ref "p11-hdp-thm-hoeffding-bernstein"]
theorem variance_le_quarter_range {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (a b : ℝ)
    (hMeas : AEMeasurable X μ)
    (hBounds : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) :
    ProbabilityTheory.variance X μ ≤ ((b - a) / 2) ^ 2 := by
  exact ProbabilityTheory.variance_le_sq_of_bounded hBounds hMeas

/-- Hoeffding's two-sided inequality for a finite independent family of sub-Gaussian variables. -/
@[book_ref "p11-hdp-thm-hoeffding-bernstein"]
theorem subGaussian_sum_two_sided_tail {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    {σSq : ι → ℝ≥0} (s : Finset ι) (hIndep : ProbabilityTheory.iIndepFun X μ)
    (hX : ∀ i ∈ s, SubGaussian μ (X i) (σSq i)) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, X i ω|} ≤
      2 * Real.exp (-t ^ 2 / (2 * (∑ i ∈ s, σSq i : ℝ))) := by
  have hSum := subGaussian_sum_of_iIndepFun μ s hIndep hX
  simpa only [NNReal.coe_sum] using
    (subGaussian_two_sided_tail μ (fun ω => ∑ i ∈ s, X i ω)
      (∑ i ∈ s, σSq i) hSum ht)

/-- McDiarmid's martingale argument in its conditional sub-Gaussian form (Azuma--Hoeffding). -/
@[book_ref "p11-hdp-thm-concentration"]
theorem conditional_subGaussian_sum_upper_tail {Ω : Type*} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] (μ : Measure Ω) [IsZeroOrProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (Y : ℕ → Ω → ℝ) (σSq : ℕ → ℝ≥0) (n : ℕ)
    (hAdapted : StronglyAdapted ℱ Y)
    (hFirst : ProbabilityTheory.HasSubgaussianMGF (Y 0) (σSq 0) μ)
    (hIncrements : ∀ i < n - 1,
      ProbabilityTheory.HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (Y (i + 1)) (σSq (i + 1)) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i ∈ Finset.range n, Y i ω} ≤
      Real.exp (-t ^ 2 / (2 * ∑ i ∈ Finset.range n, (σSq i : ℝ))) := by
  simpa only [NNReal.coe_sum] using
    (ProbabilityTheory.measure_sum_ge_le_of_hasCondSubgaussianMGF
      hAdapted hFirst n hIncrements ht)

end ProbabilityStatistics.HighDimProbabilityAndRandomMatrices

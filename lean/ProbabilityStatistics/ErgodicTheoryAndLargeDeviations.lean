module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace ProbabilityStatistics.ErgodicTheoryAndLargeDeviations

open MeasureTheory
open Filter
open scoped ENNReal symmDiff

/-- A probability space with a measurable self-map preserving its probability measure. -/
@[book_ref "ps-xa-def-ergodic"]
def IsMeasurePreservingSystem {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (T : X → X) : Prop :=
  MeasurePreserving T (μ : Measure X) (μ : Measure X)

/-- Measure preservation together with the zero-one condition on almost-invariant events. -/
@[book_ref "ps-xa-def-ergodic"]
def IsErgodicSystem {X : Type*} [MeasurableSpace X]
    (μ : ProbabilityMeasure X) (T : X → X) : Prop :=
  IsMeasurePreservingSystem μ T ∧
    ∀ A : Set X, MeasurableSet A →
      (μ : Measure X) (A ∆ (T ⁻¹' A)) = 0 →
      (μ : Measure X) A = 0 ∨ (μ : Measure X) A = 1

/-- A rate function is a lower-semicontinuous map into the extended nonnegative reals. -/
@[book_ref "ps-xa-def-ldp"]
def IsRateFunction {E : Type*} [TopologicalSpace E] (I : E → ℝ≥0∞) : Prop :=
  LowerSemicontinuous I

/-- A good rate function has compact sublevel sets at every extended nonnegative level. -/
@[book_ref "ps-xa-def-ldp"]
def IsGoodRateFunction {E : Type*} [TopologicalSpace E] (I : E → ℝ≥0∞) : Prop :=
  IsRateFunction I ∧ ∀ a : ℝ≥0∞, IsCompact {x | I x ≤ a}

/-- The extended logarithm of an event probability, with log zero equal to `-∞`. -/
@[book_ref "ps-xa-def-ldp"]
noncomputable def logEventProbability {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (A : Set E) : EReal :=
  if _h : μ A = 0 then ⊥ else (Real.log (μ A).toReal : EReal)

/-- The closed-set upper and open-set lower bounds defining an LDP at a speed tending to infinity. -/
@[book_ref "ps-xa-def-ldp"]
def HasLargeDeviationPrinciple {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (ν : ℕ → ProbabilityMeasure E) (a : ℕ → ℝ) (I : E → ℝ≥0∞) : Prop :=
  IsRateFunction I ∧ Tendsto a atTop atTop ∧
    (∀ F : Set E, IsClosed F →
      Filter.limsup (fun n : ℕ =>
        logEventProbability (ν n : Measure E) F / (a n : EReal)) atTop ≤
          -((sInf (I '' F) : ℝ≥0∞) : EReal)) ∧
    (∀ G : Set E, IsOpen G →
      Filter.liminf (fun n : ℕ =>
        logEventProbability (ν n : Measure E) G / (a n : EReal)) atTop ≥
          -((sInf (I '' G) : ℝ≥0∞) : EReal))

/-- A real random field is a family of measurable real-valued random variables on one probability space. -/
@[book_ref "ps-xa-def-gaussian-field"]
def RealRandomField {Ω T : Type*} [MeasurableSpace Ω]
    (_P : ProbabilityMeasure Ω) (X : T → Ω → ℝ) : Prop :=
  ∀ t, Measurable (X t)

/-- A real random field is Gaussian when all its finite-dimensional laws are Gaussian. -/
@[book_ref "ps-xa-def-gaussian-field"]
def GaussianField {Ω T : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (X : T → Ω → ℝ) : Prop :=
  RealRandomField P X ∧ ProbabilityTheory.IsGaussianProcess X (P : Measure Ω)

/-- The cosine-difference kernel is positive semidefinite, by its two-dimensional feature map. -/
@[book_ref "ps-xa-ex-3"]
theorem cosineKernel_positiveSemidefinite (n : ℕ) (t : Fin n → ℝ) (c : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * Real.cos (t i - t j) := by
  have hcos :
      (∑ i : Fin n, ∑ j : Fin n,
        c i * c j * (Real.cos (t i) * Real.cos (t j))) =
      (∑ i : Fin n, c i * Real.cos (t i)) ^ 2 := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n,
          (c i * Real.cos (t i)) * (c j * Real.cos (t j)) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := (Fintype.sum_mul_sum
        (f := fun i : Fin n => c i * Real.cos (t i))
        (g := fun j : Fin n => c j * Real.cos (t j))).symm
      _ = _ := by ring
  have hsin :
      (∑ i : Fin n, ∑ j : Fin n,
        c i * c j * (Real.sin (t i) * Real.sin (t j))) =
      (∑ i : Fin n, c i * Real.sin (t i)) ^ 2 := by
    calc
      _ = ∑ i : Fin n, ∑ j : Fin n,
          (c i * Real.sin (t i)) * (c j * Real.sin (t j)) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := (Fintype.sum_mul_sum
        (f := fun i : Fin n => c i * Real.sin (t i))
        (g := fun j : Fin n => c j * Real.sin (t j))).symm
      _ = _ := by ring
  have hdecomp :
      (∑ i : Fin n, ∑ j : Fin n, c i * c j * Real.cos (t i - t j)) =
        (∑ i : Fin n, c i * Real.cos (t i)) ^ 2 +
          (∑ i : Fin n, c i * Real.sin (t i)) ^ 2 := by
    simp_rw [Real.cos_sub, mul_add, Finset.sum_add_distrib]
    rw [hcos, hsin]
  rw [hdecomp]
  positivity

end ProbabilityStatistics.ErgodicTheoryAndLargeDeviations

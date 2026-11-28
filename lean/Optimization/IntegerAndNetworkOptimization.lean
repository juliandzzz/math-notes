module

public import Mathlib
public import Optimization.LinearProgramming
public meta import WebMeta



@[expose] public section

namespace Optimization.IntegerAndNetworkOptimization

open Finset

/-- The LP-feasible set for a finite system `A x ≤ b`. -/
@[book_ref "oc-u6-def-ip"]
def LPFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin m, ∑ j : Fin n, A i j * x j ≤ b i}

/-- A mixed-integer linear program records its objective, inequalities, and integral coordinates. -/
@[book_ref "oc-u6-def-ip"]
structure IntegerProgram (m n : ℕ) where
  A : Matrix (Fin m) (Fin n) ℝ
  b : Fin m → ℝ
  c : Fin n → ℝ
  integerCoordinates : Finset (Fin n)

/-- Feasible points of the MILP and its LP relaxation. -/
@[book_ref "oc-u6-def-ip"]
def MILPFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (I : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {x | x ∈ LPFeasible A b ∧ ∀ j ∈ I, ∃ z : ℤ, x j = (z : ℝ)}

@[book_ref "oc-u6-def-ip"]
theorem milp_feasible_subset_relaxation {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (I : Finset (Fin n)) : MILPFeasible A b I ⊆ LPFeasible A b := by
  intro x hx
  exact hx.1

/-- For a one-variable maximization with `2x ≤ 3`, the relaxation is bounded above by `3/2`. -/
@[book_ref "oc-u6-ex-integrality-gap"]
theorem one_variable_relaxation_upper (x : ℝ) (hx : 2 * x ≤ 3) : x ≤ 3 / 2 := by
  linarith

/-- The LP relaxation attains the value `3/2` at its feasible endpoint. -/
@[book_ref "oc-u6-ex-integrality-gap"]
theorem one_variable_relaxation_witness : 0 ≤ (3 : ℝ) / 2 ∧ 2 * (3 / 2 : ℝ) ≤ 3 := by
  norm_num

/-- An integer-feasible point for `2x ≤ 3`, `x ≥ 0` has value at most one. -/
@[book_ref "oc-u6-ex-integrality-gap"]
theorem one_variable_integer_upper (x : ℝ) (hx0 : 0 ≤ x) (hx : 2 * x ≤ 3)
    (hInt : ∃ z : ℤ, x = (z : ℝ)) : x ≤ 1 := by
  rcases hInt with ⟨z, rfl⟩
  have hz0 : 0 ≤ z := by exact_mod_cast hx0
  have hz : 2 * z ≤ 3 := by exact_mod_cast hx
  have hz1 : z ≤ 1 := by omega
  exact_mod_cast hz1

/-- The integer optimum in the one-variable example is attained at `x = 1`. -/
@[book_ref "oc-u6-ex-integrality-gap"]
theorem one_variable_integer_witness : 0 ≤ (1 : ℝ) ∧ 2 * 1 ≤ 3 := by norm_num

/-- The stated fractional point is feasible and has value eleven in the rounding example. -/
@[book_ref "oc-u6-ex-rounding-failure"]
theorem rounding_example_fractional_witness :
    0 ≤ (2 : ℝ) ∧ 0 ≤ (9 / 5 : ℝ) ∧ 2 + 10 * (9 / 5 : ℝ) ≤ 20 ∧ 2 ≤ 2 ∧
      2 + 5 * (9 / 5 : ℝ) = 11 := by
  norm_num

/-- Every feasible point in the rounding example has LP objective at most eleven. -/
@[book_ref "oc-u6-ex-rounding-failure"]
theorem rounding_example_relaxation_upper (x₁ x₂ : ℝ)
    (h₃ : x₁ + 10 * x₂ ≤ 20) (h₄ : x₁ ≤ 2) : x₁ + 5 * x₂ ≤ 11 := by
  nlinarith

/-- Rounding the fractional LP optimum up violates the first constraint. -/
@[book_ref "oc-u6-ex-rounding-failure"]
theorem rounding_example_round_up_infeasible : ¬ (2 + 10 * (2 : ℝ) ≤ 20) := by norm_num

/-- Rounding down is feasible but has value seven. -/
@[book_ref "oc-u6-ex-rounding-failure"]
theorem rounding_example_round_down :
    0 ≤ (2 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ 2 + 10 * 1 ≤ 20 ∧ 2 ≤ 2 ∧ 2 + 5 * 1 = 7 := by
  norm_num

/-- The integer feasible points in the rounding example have objective at most ten. -/
@[book_ref "oc-u6-ex-rounding-failure"]
theorem rounding_example_integer_upper (x₁ x₂ : ℝ) (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂)
    (h₃ : x₁ + 10 * x₂ ≤ 20) (h₄ : x₁ ≤ 2)
    (hInt₁ : ∃ z₁ : ℤ, x₁ = (z₁ : ℝ)) (hInt₂ : ∃ z₂ : ℤ, x₂ = (z₂ : ℝ)) :
    x₁ + 5 * x₂ ≤ 10 := by
  rcases hInt₁ with ⟨z₁, rfl⟩
  rcases hInt₂ with ⟨z₂, rfl⟩
  have hz₁ : 0 ≤ z₁ := by exact_mod_cast h₁
  have hz₂ : 0 ≤ z₂ := by exact_mod_cast h₂
  have hrow : z₁ + 10 * z₂ ≤ 20 := by exact_mod_cast h₃
  have hbound : z₁ ≤ 2 := by exact_mod_cast h₄
  have hresult : z₁ + 5 * z₂ ≤ 10 := by omega
  exact_mod_cast hresult

/-- The integer feasible point `(0,2)` attains value ten in the rounding example. -/
@[book_ref "oc-u6-ex-rounding-failure"]
theorem rounding_example_integer_witness :
    0 ≤ (0 : ℝ) ∧ 0 ≤ (2 : ℝ) ∧ 0 + 10 * 2 ≤ 20 ∧ 0 ≤ 2 ∧ 0 + 5 * 2 = 10 := by
  norm_num

/-- A valid inequality for a set of points in `ℝⁿ`. -/
@[book_ref "oc-u6-def-cut"]
def ValidInequality {n : ℕ} (S : Set (Fin n → ℝ)) (α : Fin n → ℝ) (β : ℝ) : Prop :=
  ∀ x ∈ S, ∑ j : Fin n, α j * x j ≤ β

/-- A valid inequality separates the designated fractional point when its inequality is strict there. -/
@[book_ref "oc-u6-def-cut"]
def SeparatingCut {n : ℕ} (S : Set (Fin n → ℝ)) (α : Fin n → ℝ) (β : ℝ)
    (xStar : Fin n → ℝ) : Prop := ValidInequality S α β ∧ β < ∑ j : Fin n, α j * xStar j

/-- The coefficient vector of a Chvátal–Gomory rounding cut. -/
@[book_ref "oc-u6-def-cut"]
noncomputable def cgCoefficient {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (j : Fin n) : ℤ :=
  ⌊∑ i : Fin m, u i * A i j⌋

/-- Validity of the Chvátal–Gomory rounding inequality for nonnegative integer points. -/
@[book_ref "oc-u6-prop-cg-cut"]
theorem cg_rounding_cut_valid {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b u : Fin m → ℝ)
    (x : Fin n → ℤ) (hu : ∀ i, 0 ≤ u i) (hx : ∀ j, 0 ≤ x j)
    (hA : ∀ i, ∑ j : Fin n, A i j * (x j : ℝ) ≤ b i) :
    (∑ j : Fin n, cgCoefficient A u j * x j : ℤ) ≤ ⌊∑ i : Fin m, u i * b i⌋ := by
  apply Int.le_floor.2
  have hrows : ∑ i : Fin m, u i * (∑ j : Fin n, A i j * (x j : ℝ)) ≤
      ∑ i : Fin m, u i * b i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hA i) (hu i)
  have hcoeff : (∑ j : Fin n, (cgCoefficient A u j : ℝ) * (x j : ℝ)) ≤
      ∑ i : Fin m, u i * (∑ j : Fin n, A i j * (x j : ℝ)) := by
    calc
      (∑ j : Fin n, (cgCoefficient A u j : ℝ) * (x j : ℝ)) ≤
          ∑ j : Fin n, (∑ i : Fin m, u i * A i j) * (x j : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (Int.floor_le _) (by exact_mod_cast hx j)
      _ = ∑ j : Fin n, ∑ i : Fin m, (u i * A i j) * (x j : ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_mul Finset.univ (fun i : Fin m => u i * A i j) (x j : ℝ)
      _ = ∑ i : Fin m, ∑ j : Fin n, (u i * A i j) * (x j : ℝ) := by
        exact Finset.sum_comm
      _ = ∑ i : Fin m, u i * (∑ j : Fin n, A i j * (x j : ℝ)) := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          ∑ j : Fin n, (u i * A i j) * (x j : ℝ) =
              ∑ j : Fin n, u i * (A i j * (x j : ℝ)) := by
            apply Finset.sum_congr rfl
            intro j _
            ring
          _ = u i * ∑ j : Fin n, A i j * (x j : ℝ) := by
            symm
            exact Finset.mul_sum Finset.univ (fun j : Fin n => A i j * (x j : ℝ)) (u i)
  exact_mod_cast hcoeff.trans hrows

/-- The matrix predicate for total unimodularity uses every square minor. -/
@[book_ref "oc-u6-def-tu"]
abbrev TotallyUnimodular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop := A.IsTotallyUnimodular

/-- Integer node-edge incidence coefficients for a directed graph; loops have a zero column. -/
def directedIncidenceMatrix {V E : Type*} [DecidableEq V] (tail head : E → V) :
    Matrix V E ℤ :=
  fun v e => (if tail e = v then 1 else 0) - (if head e = v then 1 else 0)

/-- Directed incidence matrices are TU; loop columns and signed capacity unit rows preserve TU. -/
@[book_ref "oc-u6-thm-incidence-tu"]
theorem directedIncidenceMatrix_totallyUnimodular
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (tail head : E → V) :
    let M := directedIncidenceMatrix tail head
    M.IsTotallyUnimodular ∧
      ((∀ (Z : Type*) [Fintype Z],
          (Matrix.fromCols M (Matrix.replicateCol Z (0 : V → ℤ))).IsTotallyUnimodular) ∧
        (∀ (W : Type*) [Fintype W] (B : Matrix W E ℤ),
          (∀ w, ∃ e : E, ∃ s : SignType, B w = Pi.single e s.cast) →
            (Matrix.fromRows M B).IsTotallyUnimodular)) := by
  classical
  dsimp
  let M : Matrix V E ℤ := directedIncidenceMatrix tail head
  have hM : M.IsTotallyUnimodular := by
    intro k f g hf hg
    have hdet : ∀ n (f : Fin n → V) (g : Fin n → E), Function.Injective f →
        Function.Injective g → (M.submatrix f g).det ∈ Set.range SignType.cast := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro f g hf hg
        cases n with
        | zero =>
            exact ⟨1, by simp⟩
        | succ n =>
            let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := M.submatrix f g
            by_cases hcovered : ∀ j : Fin (n + 1),
                (∃ i : Fin (n + 1), f i = tail (g j)) ∧
                  (∃ i : Fin (n + 1), f i = head (g j))
            · have hcolsum : ∀ j : Fin (n + 1), ∑ i : Fin (n + 1), A i j = 0 := by
                intro j
                obtain ⟨⟨it, hit⟩, ⟨ihd, hhead⟩⟩ := hcovered j
                have htailSum : ∑ i : Fin (n + 1), (if f i = tail (g j) then (1 : ℤ) else 0) = 1 := by
                  rw [Fintype.sum_eq_single it]
                  · simp [hit]
                  · intro i hne
                    have hnot : f i ≠ tail (g j) := by
                      intro hi
                      exact hne (hf (hi.trans hit.symm))
                    simp [hnot]
                have hheadSum : ∑ i : Fin (n + 1), (if f i = head (g j) then (1 : ℤ) else 0) = 1 := by
                  rw [Fintype.sum_eq_single ihd]
                  · simp [hhead]
                  · intro i hne
                    have hnot : f i ≠ head (g j) := by
                      intro hi
                      exact hne (hf (hi.trans hhead.symm))
                    simp [hnot]
                simp only [A, M, Matrix.submatrix_apply, directedIncidenceMatrix]
                rw [Finset.sum_sub_distrib]
                have htailSum' : ∑ i : Fin (n + 1), (if tail (g j) = f i then (1 : ℤ) else 0) = 1 := by
                  simpa [eq_comm] using htailSum
                have hheadSum' : ∑ i : Fin (n + 1), (if head (g j) = f i then (1 : ℤ) else 0) = 1 := by
                  simpa [eq_comm] using hheadSum
                rw [htailSum', hheadSum']
                ring
              have hrowsum : ∑ i : Fin (n + 1), (1 : ℤ) • A i = 0 := by
                ext j
                rw [Fintype.sum_apply]
                simpa [Pi.smul_apply, smul_eq_mul] using hcolsum j
              have hrowzero : ∀ j : Fin (n + 1),
                  (Matrix.updateRow A 0 (∑ i : Fin (n + 1), (1 : ℤ) • A i)) 0 j = 0 := by
                intro j
                simpa [Matrix.updateRow_apply] using congrFun hrowsum j
              have hdetzero : A.det = 0 := by
                calc
                  A.det = (Matrix.updateRow A 0 (∑ i : Fin (n + 1), (1 : ℤ) • A i)).det := by
                    symm
                    simpa using Matrix.det_updateRow_sum A 0 (fun _ => (1 : ℤ))
                  _ = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 hrowzero
              exact ⟨0, by rw [hdetzero, SignType.coe_zero]⟩
            · have hExists : ∃ j : Fin (n + 1),
                  ¬ ((∃ i : Fin (n + 1), f i = tail (g j)) ∧
                    (∃ i : Fin (n + 1), f i = head (g j))) := by
                by_contra hnone
                apply hcovered
                intro j
                by_contra hp
                exact hnone ⟨j, hp⟩
              obtain ⟨j, hj⟩ := hExists
              have hminor (i : Fin (n + 1)) :
                  (A.submatrix i.succAbove j.succAbove).det ∈ Set.range SignType.cast := by
                simpa [A, Matrix.submatrix_submatrix, Function.comp_def] using
                  (ih n (by omega) (f ∘ i.succAbove) (g ∘ j.succAbove)
                    (hf.comp Fin.succAbove_right_injective) (hg.comp Fin.succAbove_right_injective))
              have hsingle (i : Fin (n + 1)) (a : ℤ) (ha : a ∈ Set.range SignType.cast)
                  (hcol : ∀ r : Fin (n + 1), A r j = if r = i then a else 0) :
                  A.det ∈ Set.range SignType.cast := by
                rw [Matrix.det_succ_column A j, Fintype.sum_eq_single i]
                · simp only [hcol i, ite_true]
                  rcases ha with ⟨s, rfl⟩
                  rcases hminor i with ⟨t, ht⟩
                  rw [← ht]
                  change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
                  refine mul_mem (mul_mem ?_ (Set.mem_range_self s)) (Set.mem_range_self t)
                  · apply pow_mem
                    exact ⟨-1, by simp⟩
                · intro r hri
                  simp [hcol r, hri]
              by_cases htail : ∃ i : Fin (n + 1), f i = tail (g j)
              · obtain ⟨it, hit⟩ := htail
                have hhead : ¬ ∃ i : Fin (n + 1), f i = head (g j) := by
                  intro hh
                  exact hj ⟨⟨it, hit⟩, hh⟩
                have hpos : (1 : ℤ) ∈ Set.range SignType.cast := ⟨SignType.pos, by simp⟩
                apply hsingle it 1 hpos
                intro r
                have hfi : f r = tail (g j) ↔ r = it := by
                  constructor
                  · intro hr
                    exact hf (hr.trans hit.symm)
                  · rintro rfl
                    exact hit
                have hfi' : tail (g j) = f r ↔ r = it := by simpa [eq_comm] using hfi
                have hnohead : head (g j) ≠ f r := by
                  intro hr
                  exact hhead ⟨r, hr.symm⟩
                simp [A, M, directedIncidenceMatrix, hfi', hnohead]
              · by_cases hhead : ∃ i : Fin (n + 1), f i = head (g j)
                · obtain ⟨ihd, hheadEq⟩ := hhead
                  have htail' : ¬ ∃ i : Fin (n + 1), f i = tail (g j) := by
                    intro ht
                    exact htail ht
                  have hneg : (-1 : ℤ) ∈ Set.range SignType.cast := ⟨SignType.neg, by simp⟩
                  apply hsingle ihd (-1) hneg
                  intro r
                  have hfi : f r = head (g j) ↔ r = ihd := by
                    constructor
                    · intro hr
                      exact hf (hr.trans hheadEq.symm)
                    · rintro rfl
                      exact hheadEq
                  have hfi' : head (g j) = f r ↔ r = ihd := by simpa [eq_comm] using hfi
                  have hnotTail : tail (g j) ≠ f r := by
                    intro hr
                    exact htail' ⟨r, hr.symm⟩
                  by_cases hr : r = ihd
                  · have hnotTail' : tail (g j) ≠ f ihd := by
                      intro ht
                      apply hnotTail
                      exact ht.trans (congrArg f hr).symm
                    have hhead' : head (g j) = f ihd := (hfi'.mpr hr).trans (congrArg f hr)
                    simp [A, M, directedIncidenceMatrix, hnotTail', hhead', hr]
                  · simp [A, M, directedIncidenceMatrix, hfi', hnotTail, hr]
                · have hzero : ∀ i : Fin (n + 1), A i j = 0 := by
                    intro i
                    have hnotTail : tail (g j) ≠ f i := by
                      intro hi
                      exact htail ⟨i, hi.symm⟩
                    have hnotHead : head (g j) ≠ f i := by
                      intro hi
                      exact hhead ⟨i, hi.symm⟩
                    simp [A, M, directedIncidenceMatrix, hnotTail, hnotHead]
                  exact ⟨0, by
                    rw [Matrix.det_eq_zero_of_column_eq_zero j hzero]
                    simp [SignType.coe_zero]⟩
    exact hdet k f g hf hg
  refine ⟨hM, ⟨?_, ?_⟩⟩
  · intro Z hZ
    exact (Matrix.fromCols_replicateCol0_isTotallyUnimodular_iff M).2 hM
  · intro W hW B hB
    exact hM.fromRows_unitlike (fun _ w => hB w)

/-- The non-TU matrix in the chapter has determinant `-2`. -/
@[book_ref "oc-u6-ex-non-tu"]
def nonTUMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]

@[book_ref "oc-u6-ex-non-tu"]
theorem non_tu_example_determinant : Matrix.det nonTUMatrix = -2 := by
  norm_num [nonTUMatrix, Matrix.det_fin_two]

/-- The determinant `-2` excludes the chapter's matrix from the TU class. -/
@[book_ref "oc-u6-ex-non-tu"]
theorem non_tu_example_not_totally_unimodular : ¬ nonTUMatrix.IsTotallyUnimodular := by
  intro hTU
  have hdet : Matrix.det nonTUMatrix ∈ Set.range SignType.cast :=
    hTU 2 id id (by intro i j h; exact h) (by intro i j h; exact h)
  rw [non_tu_example_determinant] at hdet
  rcases hdet with ⟨s, hs⟩
  cases s <;> norm_num at hs

/-- Integer-valued coordinates of a real vector. -/
@[book_ref "oc-u6-def-branch-and-bound"]
def IntegerVector {n : ℕ} (x : Fin n → ℝ) : Prop := ∀ j, ∃ z : ℤ, x j = (z : ℝ)

@[book_ref "oc-u6-def-branch-and-bound"]
def LinearObjective {n : ℕ} (c x : Fin n → ℝ) : ℝ := ∑ j : Fin n, c j * x j

section TotalUnimodularityIntegrality
variable {m n : ℕ}
open Matrix
open scoped BigOperators

private def tuSlackMatrix (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin (n + m)) ℤ :=
  (A.fromCols (1 : Matrix (Fin m) (Fin m) ℤ)).submatrix id finSumFinEquiv.symm

private theorem tuSlackMatrix_TU {A : Matrix (Fin m) (Fin n) ℤ} (hA : A.IsTotallyUnimodular) :
    (tuSlackMatrix A).IsTotallyUnimodular :=
  ((Matrix.fromCols_one_isTotallyUnimodular_iff A).2 hA).submatrix _ _

@[simp] private theorem tuSlackMatrix_left (A : Matrix (Fin m) (Fin n) ℤ) (i : Fin m) (j : Fin n) :
    tuSlackMatrix A i (j.castAdd m) = A i j := by
  change (A.fromCols (1 : Matrix (Fin m) (Fin m) ℤ)) i
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = A i j
  simp

@[simp] private theorem tuSlackMatrix_right (A : Matrix (Fin m) (Fin n) ℤ) (i j : Fin m) :
    tuSlackMatrix A i (j.natAdd n) = if i = j then 1 else 0 := by
  change (A.fromCols (1 : Matrix (Fin m) (Fin m) ℤ)) i
    (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = _
  simp [Matrix.one_apply]

private def tuProject (z : Fin (n + m) → ℝ) : Fin n → ℝ := fun j => z (j.castAdd m)

private def tuLiftSlack (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (x : Fin n → ℝ) :
    Fin (n + m) → ℝ :=
  Fin.append x (fun i => (b i : ℝ) - LinearProgramming.matVec (A.map Int.cast) x i)

/-- The nonnegative polyhedron defined by an integer inequality system. -/
def TUFeasible (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) : Set (Fin n → ℝ) :=
  {x | (∀ i, LinearProgramming.matVec (A.map Int.cast) x i ≤ (b i : ℝ)) ∧ LinearProgramming.Nonnegative x}

private theorem tuSlack_matVec (A : Matrix (Fin m) (Fin n) ℤ) (z : Fin (n+m) → ℝ) (i : Fin m) :
    LinearProgramming.matVec ((tuSlackMatrix A).map Int.cast) z i = LinearProgramming.matVec (A.map Int.cast) (tuProject z) i + z (i.natAdd n) := by
  rw [LinearProgramming.matVec, Fin.sum_univ_add]
  simp [LinearProgramming.matVec, tuProject]

private theorem tuSlack_lp_fullRowRank (A : Matrix (Fin m) (Fin n) ℤ) :
    LinearProgramming.FullRowRank ((tuSlackMatrix A).map Int.cast) := by
  intro y hy i
  have h := hy (i.natAdd n)
  simpa [LinearProgramming.transposeVec] using h

private def tuSlackLP (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (c : Fin n → ℝ) :
    LinearProgramming.StandardFormLP m (n + m) where
  A := (tuSlackMatrix A).map Int.cast
  b := Int.cast ∘ b
  c := Fin.append c 0
  fullRowRank := tuSlack_lp_fullRowRank A
  rows_le_columns := Nat.le_add_left _ _

@[simp] private theorem tuProject_liftSlack (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (x : Fin n → ℝ) :
    tuProject (tuLiftSlack A b x) = x := by ext j; simp [tuProject, tuLiftSlack]

private theorem tuLiftSlack_project_of_feasible {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ} {z : Fin (n + m) → ℝ}
    (hz : LinearProgramming.primalFeasible ((tuSlackMatrix A).map Int.cast) (Int.cast ∘ b) z) : tuLiftSlack A b (tuProject z) = z := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [tuLiftSlack, tuProject]
  · have heq := congrFun hz.1 i
    rw [tuSlack_matVec] at heq
    simp only [Function.comp_apply] at heq
    simp only [tuLiftSlack, Fin.append_right]
    linarith [heq]

private theorem tuLiftSlack_feasible {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ} {x : Fin n → ℝ}
    (hx : x ∈ TUFeasible A b) :
    LinearProgramming.primalFeasible ((tuSlackMatrix A).map Int.cast) (Int.cast ∘ b) (tuLiftSlack A b x) := by
  constructor
  · ext i
    rw [tuSlack_matVec, tuProject_liftSlack]
    simp only [tuLiftSlack, Fin.append_right]
    simp only [Function.comp_apply]
    ring
  · intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simpa [tuLiftSlack] using hx.2 i
    · simpa [tuLiftSlack] using sub_nonneg.mpr (hx.1 i)

private theorem tuProject_feasible {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ} {z : Fin (n + m) → ℝ}
    (hz : LinearProgramming.primalFeasible ((tuSlackMatrix A).map Int.cast) (Int.cast ∘ b) z) :
    tuProject z ∈ TUFeasible A b := by
  refine ⟨fun i => ?_, fun i => hz.2 (i.castAdd m)⟩
  have heq := congrFun hz.1 i
  rw [tuSlack_matVec] at heq
  simp only [Function.comp_apply] at heq
  have hs := hz.2 (i.natAdd n)
  change 0 ≤ z (i.natAdd n) at hs
  change LinearProgramming.matVec (A.map Int.cast) (tuProject z) i ≤ (b i : ℝ)
  linarith

private theorem tuProject_slack_cost (c : Fin n → ℝ) (z : Fin (n + m) → ℝ) :
    LinearProgramming.dot (Fin.append c (0 : Fin m → ℝ)) z = LinearProgramming.dot c (tuProject z) := by
  rw [LinearProgramming.dot, Fin.sum_univ_add]
  simp [LinearProgramming.dot, tuProject]

private theorem tuLiftSlack_affine (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (x y : Fin n → ℝ) (t : ℝ) :
    tuLiftSlack A b (t • x + (1 - t) • y) = t • tuLiftSlack A b x + (1 - t) • tuLiftSlack A b y := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [tuLiftSlack]
  · have hm (i : Fin m) : LinearProgramming.matVec (A.map Int.cast) (t • x + (1 - t) • y) i =
        t * LinearProgramming.matVec (A.map Int.cast) x i +
          (1 - t) * LinearProgramming.matVec (A.map Int.cast) y i := by
      simp [LinearProgramming.matVec, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
    simp only [tuLiftSlack, Fin.append_right, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hm]
    ring

private theorem tuSlack_vertex_iff {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ} {x : Fin n → ℝ} :
    LinearProgramming.IsVertex {z | LinearProgramming.primalFeasible ((tuSlackMatrix A).map Int.cast) (Int.cast ∘ b) z}
      (tuLiftSlack A b x) ↔ LinearProgramming.IsVertex (TUFeasible A b) x := by
  constructor
  · intro hx
    refine ⟨by simpa using tuProject_feasible hx.1, fun u v t hu hv ht hlt h => ?_⟩
    have heq := (congrArg (tuLiftSlack A b) h).trans (tuLiftSlack_affine A b u v t)
    obtain ⟨heu, hev⟩ := hx.2 _ _ t (tuLiftSlack_feasible hu) (tuLiftSlack_feasible hv) ht hlt heq
    exact ⟨by simpa using congrArg tuProject heu, by simpa using congrArg tuProject hev⟩
  · intro hx
    refine ⟨tuLiftSlack_feasible hx.1, fun u v t hu hv ht hlt h => ?_⟩
    have heq : x = t • tuProject u + (1 - t) • tuProject v := by
      have heq := congrArg tuProject h
      rw [tuProject_liftSlack] at heq
      ext j
      have hj := congrFun heq j
      simpa [tuProject, Pi.smul_apply, Pi.add_apply, smul_eq_mul] using hj
    obtain ⟨heu, hev⟩ := hx.2 _ _ t (tuProject_feasible hu) (tuProject_feasible hv) ht hlt heq
    exact ⟨(tuLiftSlack_project_of_feasible hu).symm.trans (congrArg (tuLiftSlack A b) heu),
      (tuLiftSlack_project_of_feasible hv).symm.trans (congrArg (tuLiftSlack A b) hev)⟩

private theorem tuExists_vertex_minimum {A : Matrix (Fin m) (Fin n) ℤ} {b : Fin m → ℤ}
    (c : Fin n → ℝ) (hne : (TUFeasible A b).Nonempty)
    (hbelow : BddBelow (LinearProgramming.dot c '' TUFeasible A b)) :
    ∃ x, LinearProgramming.IsVertex (TUFeasible A b) x ∧
      IsMinOn (LinearProgramming.dot c) (TUFeasible A b) x := by
  let lp := tuSlackLP A b c
  let values := {r : ℝ | ∃ z, LinearProgramming.primalFeasible lp.A lp.b z ∧ LinearProgramming.dot lp.c z = r}
  obtain ⟨x, hx⟩ := hne
  have hne' : ∃ z, LinearProgramming.primalFeasible lp.A lp.b z := ⟨_, tuLiftSlack_feasible hx⟩
  have hb' : BddBelow values := by
    apply hbelow.mono
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨tuProject z, tuProject_feasible hz, (tuProject_slack_cost c z).symm⟩
  obtain ⟨z, hz, hzval, hzvertex⟩ := LinearProgramming.finiteOptimumOccursAtVertex lp hne' hb'
  have htuProject := tuLiftSlack_project_of_feasible hz
  have hpvertex := tuSlack_vertex_iff.mp (htuProject.symm ▸ hzvertex)
  refine ⟨tuProject z, hpvertex, fun y hy => ?_⟩
  have hyin : LinearProgramming.dot lp.c (tuLiftSlack A b y) ∈ values := ⟨_, tuLiftSlack_feasible hy, rfl⟩
  have hmin := csInf_le hb' hyin
  rw [← hzval] at hmin
  change LinearProgramming.dot (Fin.append c 0) z ≤ LinearProgramming.dot (Fin.append c 0) (tuLiftSlack A b y) at hmin
  change LinearProgramming.dot c (tuProject z) ≤ LinearProgramming.dot c y
  simpa only [tuProject_slack_cost, tuProject_liftSlack] using hmin

/-- A square integer system with determinant `±1` has integer solutions for integer right-hand sides. -/
theorem unimodular_mulVec_integer_coords {m : ℕ}
    (B : Matrix (Fin m) (Fin m) ℤ) (b : Fin m → ℤ) (x : Fin m → ℝ)
    (hdet : B.det = 1 ∨ B.det = -1)
    (hx : (B.map (Int.castRingHom ℝ)) *ᵥ x = fun i => (b i : ℝ)) :
    ∀ i, ∃ z : ℤ, x i = (z : ℝ) := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  let M : Matrix (Fin m) (Fin m) ℝ := B.map f
  have hdetM : M.det = f B.det := by
    dsimp [M]
    exact (RingHom.map_det f B).symm
  have hadjM : M.adjugate = B.adjugate.map f := by
    dsimp [M]
    exact (RingHom.map_adjugate f B).symm
  have hxM : M *ᵥ x = f ∘ b := by
    simpa [M, f, Function.comp_def] using hx
  have hnumM : M.adjugate *ᵥ (f ∘ b) = fun i => f ((B.adjugate *ᵥ b) i) := by
    ext i
    rw [hadjM]
    exact (RingHom.map_mulVec f B.adjugate b i).symm
  have hsol : M.det • x = fun i => f ((B.adjugate *ᵥ b) i) := by
    have h := congrArg (fun v : Fin m → ℝ => M.adjugate *ᵥ v) hxM
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    rw [hnumM] at h
    exact h
  rw [hdetM] at hsol
  intro i
  have hc : f B.det * x i = f ((B.adjugate *ᵥ b) i) := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hsol i
  rcases hdet with hd | hd
  · refine ⟨(B.adjugate *ᵥ b) i, ?_⟩
    simpa [hd, f] using hc
  · refine ⟨-((B.adjugate *ᵥ b) i), ?_⟩
    have hc' : -x i = ((B.adjugate *ᵥ b) i : ℝ) := by
      simpa [hd, f] using hc
    have hi : x i = -((B.adjugate *ᵥ b) i : ℝ) := by linarith
    simpa using hi

private theorem tuSlack_vertex_integral {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (hA : A.IsTotallyUnimodular) {z : Fin (n + m) → ℝ}
    (hz : LinearProgramming.primalFeasible ((tuSlackMatrix A).map Int.cast) (Int.cast ∘ b) z)
    (hvertex : LinearProgramming.IsVertex
      {w | LinearProgramming.primalFeasible ((tuSlackMatrix A).map Int.cast) (Int.cast ∘ b) w} z) :
    ∀ j, ∃ q : ℤ, z j = (q : ℝ) := by
  classical
  let lp := tuSlackLP A b (0 : Fin n → ℝ)
  have hBFS : ∃ e : Fin m → Fin (n + m), LinearProgramming.IsBasicFeasibleSolution lp z e := by
    have hno := (LinearProgramming.standardForm_vertex_iff_positiveSupportIndependent_iff_bfs lp z hz).1.mp hvertex
    have hcols := (LinearProgramming.standardForm_vertex_iff_positiveSupportIndependent_iff_bfs lp z hz).2.1.mp hno
    exact (LinearProgramming.standardForm_vertex_iff_positiveSupportIndependent_iff_bfs lp z hz).2.2.mp hcols
  obtain ⟨e, heBFS⟩ := hBFS
  let B : Matrix (Fin m) (Fin m) ℤ := (tuSlackMatrix A).submatrix id e
  let BR : Matrix (Fin m) (Fin m) ℝ := lp.A.submatrix id e
  have he : Function.Injective e := heBFS.1.1.1
  have hkernel : ∀ v : Fin m → ℝ, BR.transpose *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hcoeff : ∀ k : Fin m, ∑ i : Fin m, lp.A i (e k) * v i = 0 := by
      intro k
      have hk := congrFun hv k
      simpa [BR, Matrix.mulVec, Matrix.transpose_apply, dotProduct] using hk
    ext i
    exact heBFS.1.1.2 v hcoeff i
  have hdetBR : BR.det ≠ 0 := by
    intro hzero
    obtain ⟨v, hvne, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := BR.transpose)).2
      (by simpa [Matrix.det_transpose] using hzero)
    exact hvne (hkernel v hv)
  have hBRcast : BR = B.map (Int.castRingHom ℝ) := by
    dsimp [BR, B, lp, tuSlackLP]
    rw [Matrix.submatrix_map]
  have hdetBRcast : BR.det = (Int.castRingHom ℝ) B.det := by
    calc
      BR.det = (B.map (Int.castRingHom ℝ)).det := congrArg Matrix.det hBRcast
      _ = (Int.castRingHom ℝ) B.det := (RingHom.map_det (Int.castRingHom ℝ) B).symm
  have hdetB : B.det ≠ 0 := by
    intro hzero
    apply hdetBR
    rw [hdetBRcast, hzero]
    simp
  have hTU : (tuSlackMatrix A).IsTotallyUnimodular := tuSlackMatrix_TU hA
  have hdetTU : B.det ∈ Set.range SignType.cast := by
    dsimp [B]
    exact hTU m id e (by intro i j hij; exact hij) he
  have hdetSign : B.det = 1 ∨ B.det = -1 := by
    rcases hdetTU with ⟨s, hs⟩
    cases s with
    | neg => exact Or.inr (by simpa using hs.symm)
    | zero => exact False.elim (hdetB (by simpa using hs.symm))
    | pos => exact Or.inl (by simpa using hs.symm)
  have hsys : (B.map (Int.castRingHom ℝ)) *ᵥ (fun k => z (e k)) = Int.cast ∘ b := by
    ext i
    have hEq := congrFun heBFS.1.2.2 i
    change (∑ j : Fin (n + m), lp.A i j * z j) = (Int.cast ∘ b) i at hEq
    let g : Fin (n + m) → ℝ := fun j => lp.A i j * z j
    have hzero (j : Fin (n + m)) (hj : j ∉ Set.range e) : g j = 0 := by
      have hj0 := heBFS.1.2.1 j hj
      simp [g, hj0]
    have hsumImage : (∑ j ∈ Finset.univ.image e, g j) = ∑ k : Fin m, g (e k) :=
      Finset.sum_image (by intro k hk l hl hkl; exact he hkl)
    have hsumSubset : (∑ j ∈ Finset.univ.image e, g j) = ∑ j : Fin (n + m), g j := by
      apply Finset.sum_subset (by intro j hj; simp)
      intro j hj hjnot
      apply hzero j
      intro hr
      rcases hr with ⟨k, hk⟩
      exact hjnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
    have hsum : (∑ k : Fin m, g (e k)) = ∑ j : Fin (n + m), g j := by
      calc
        _ = ∑ j ∈ Finset.univ.image e, g j := hsumImage.symm
        _ = _ := hsumSubset
    change (∑ k : Fin m, (B.map (Int.castRingHom ℝ)) i k * z (e k)) = (Int.castRingHom ℝ) (b i)
    calc
      _ = ∑ k : Fin m, g (e k) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [g, B, lp, tuSlackLP, Matrix.map_apply, Matrix.submatrix_apply]
      _ = _ := hsum.trans hEq
  have hcoords : ∀ k : Fin m, ∃ q : ℤ, z (e k) = (q : ℝ) :=
    unimodular_mulVec_integer_coords B b (fun k => z (e k)) hdetSign hsys
  intro j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨k, hkj⟩ := hj
    obtain ⟨q, hq⟩ := hcoords k
    exact ⟨q, by rw [← hkj]; exact hq⟩
  · exact ⟨0, by rw [heBFS.1.2.1 j hj]; simp⟩

private theorem tu_vertex_integral {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (hA : A.IsTotallyUnimodular) {x : Fin n → ℝ}
    (hvertex : LinearProgramming.IsVertex (TUFeasible A b) x) :
    ∀ j, ∃ q : ℤ, x j = (q : ℝ) := by
  have hz : LinearProgramming.primalFeasible ((tuSlackMatrix A).map Int.cast) (Int.cast ∘ b) (tuLiftSlack A b x) :=
    tuLiftSlack_feasible hvertex.1
  have hzvertex : LinearProgramming.IsVertex
      {z | LinearProgramming.primalFeasible ((tuSlackMatrix A).map Int.cast) (Int.cast ∘ b) z}
      (tuLiftSlack A b x) := (tuSlack_vertex_iff).2 hvertex
  have hzint := tuSlack_vertex_integral A b hA hz hzvertex
  intro j
  obtain ⟨q, hq⟩ := hzint (j.castAdd m)
  exact ⟨q, by simpa [tuLiftSlack] using hq⟩

/-- A totally unimodular integer system has integral vertices, and every finite linear minimum
    over its nonnegative inequality polyhedron is attained at an integral vertex. -/
@[book_ref "oc-u6-thm-tu-integrality"]
theorem oc_u6_thm_tu_integrality {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (hA : A.IsTotallyUnimodular) :
    (∀ x, LinearProgramming.IsVertex (TUFeasible A b) x → IntegerVector x) ∧
    (∀ c : Fin n → ℝ, (TUFeasible A b).Nonempty →
      BddBelow (LinearObjective c '' TUFeasible A b) →
      ∃ x, x ∈ TUFeasible A b ∧ IntegerVector x ∧
        LinearProgramming.IsVertex (TUFeasible A b) x ∧
        IsMinOn (LinearObjective c) (TUFeasible A b) x ∧
        LinearObjective c x = sInf (LinearObjective c '' TUFeasible A b)) := by
  constructor
  · intro x hx
    exact tu_vertex_integral A b hA hx
  · intro c hne hbelow
    have hobj : LinearObjective c = LinearProgramming.dot c := by
      funext x
      rfl
    have hbelow' : BddBelow (LinearProgramming.dot c '' TUFeasible A b) := by
      rw [← hobj]
      exact hbelow
    obtain ⟨x, hxvertex, hmin⟩ := tuExists_vertex_minimum c hne hbelow'
    have hxint := tu_vertex_integral A b hA hxvertex
    have hmin' : IsMinOn (LinearObjective c) (TUFeasible A b) x := by
      rw [hobj]
      exact hmin
    have hleast : IsLeast (LinearObjective c '' TUFeasible A b) (LinearObjective c x) := by
      constructor
      · exact ⟨x, hxvertex.1, rfl⟩
      · intro r hr
        rcases hr with ⟨y, hy, rfl⟩
        exact hmin' hy
    exact ⟨x, hxvertex.1, hxint, hxvertex, hmin', hleast.csInf_eq.symm⟩
end TotalUnimodularityIntegrality

private theorem finite_integer_points {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : Bornology.IsBounded P) : {x ∈ P | IntegerVector x}.Finite := by
  obtain ⟨r, hr⟩ := hP.subset_ball 0
  classical
  let B := Set.Icc (-⌈r⌉ : ℤ) ⌈r⌉
  let castBox : (Fin n → B) → Fin n → ℝ := fun z i => ((z i : ℤ) : ℝ)
  refine (Set.finite_range castBox).subset ?_
  rintro x ⟨hxP, hxInt⟩
  choose z hz using hxInt
  have hnorm : ‖x‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hr hxP
  have hzB (i : Fin n) : z i ∈ B := by
    have hcoord : |x i| ≤ r := (Real.norm_eq_abs _ ▸ norm_le_pi_norm x i).trans hnorm.le
    have hrceil : r ≤ (⌈r⌉ : ℤ) := Int.le_ceil r
    have hreal : -((⌈r⌉ : ℤ) : ℝ) ≤ x i ∧ x i ≤ (⌈r⌉ : ℤ) :=
      abs_le.mp (hcoord.trans hrceil)
    rw [hz i] at hreal
    exact ⟨by exact_mod_cast hreal.1, by exact_mod_cast hreal.2⟩
  exact ⟨fun i => ⟨z i, hzB i⟩, funext fun i => (hz i).symm⟩

/-- The integer hull of a bounded feasible set is compact and convex; its extreme points
are feasible integer points, and minimizing any linear objective over the hull gives
exactly its attained integer minimum. In particular this applies to bounded polyhedra. -/
@[book_ref "oc-u6-prop-convex-hull"]
theorem integerHull_characterization {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : Bornology.IsBounded P) (hne : {x ∈ P | IntegerVector x}.Nonempty) :
    let S := {x ∈ P | IntegerVector x}
    let PI := convexHull ℝ S
    IsCompact PI ∧ Convex ℝ PI ∧ PI.extremePoints ℝ ⊆ S ∧
      ∀ c : Fin n → ℝ, ∃ x ∈ S, IsMinOn (LinearObjective c) S x ∧
        IsMinOn (LinearObjective c) PI x ∧
        sInf (LinearObjective c '' S) = sInf (LinearObjective c '' PI) := by
  let S := {x ∈ P | IntegerVector x}
  have hSfin : S.Finite := finite_integer_points hP
  refine ⟨hSfin.isCompact_convexHull ℝ, convex_convexHull ℝ S,
    extremePoints_convexHull_subset, ?_⟩
  intro c
  have hcont : Continuous (LinearObjective c) := by
    unfold LinearObjective
    fun_prop
  obtain ⟨x, hx, hmin⟩ := hSfin.isCompact.exists_isMinOn hne hcont.continuousOn
  have hlin : IsLinearMap ℝ (LinearObjective c) := by
    constructor
    · intro a b
      simp [LinearObjective, mul_add, Finset.sum_add_distrib]
    · intro a b
      simp [LinearObjective, Finset.mul_sum, mul_left_comm]
  have hminHull : IsMinOn (LinearObjective c) (convexHull ℝ S) x :=
    fun _ hy => (convexHull_min (fun _ hz => hmin hz)
      (convex_halfSpace_ge hlin (LinearObjective c x))) hy
  have leastS : IsLeast (LinearObjective c '' S) (LinearObjective c x) :=
    ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  have leastHull : IsLeast (LinearObjective c '' convexHull ℝ S) (LinearObjective c x) :=
    ⟨⟨x, subset_convexHull ℝ S hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hminHull hy⟩
  exact ⟨x, hx, hmin, hminHull, leastS.csInf_eq.trans leastHull.csInf_eq.symm⟩

/-- A node is a polyhedron contained in its original relaxation. -/
@[book_ref "oc-u6-def-branch-and-bound"]
def SearchNode {n : ℕ} (P Q : Set (Fin n → ℝ)) : Prop := Q ⊆ P

@[book_ref "oc-u6-def-branch-and-bound"]
noncomputable def NodeLPUpperBound {n : ℕ} (c : Fin n → ℝ) (Q : Set (Fin n → ℝ)) : ℝ :=
  sSup {z : ℝ | ∃ x ∈ Q, LinearObjective c x = z}

@[book_ref "oc-u6-def-branch-and-bound"]
def PrunableByInfeasibility {n : ℕ} (Q : Set (Fin n → ℝ)) : Prop := Q = ∅

@[book_ref "oc-u6-def-branch-and-bound"]
def PrunableByBound (upper incumbent : ℝ) : Prop := upper ≤ incumbent

@[book_ref "oc-u6-def-branch-and-bound"]
def IsNodeLPOptimum {n : ℕ} (Q : Set (Fin n → ℝ)) (c xStar : Fin n → ℝ) : Prop :=
  xStar ∈ Q ∧ ∀ x ∈ Q, LinearObjective c x ≤ LinearObjective c xStar

@[book_ref "oc-u6-def-branch-and-bound"]
def PrunableByIntegrality {n : ℕ} (Q : Set (Fin n → ℝ)) (c xStar : Fin n → ℝ)
    (incumbent : ℝ) : Prop :=
  IsNodeLPOptimum Q c xStar ∧ IntegerVector xStar ∧ incumbent < LinearObjective c xStar

@[book_ref "oc-u6-def-branch-and-bound"]
def BranchChildren {n : ℕ} (Q : Set (Fin n → ℝ)) (j : Fin n) (xStar : Fin n → ℝ) :
    Set (Fin n → ℝ) × Set (Fin n → ℝ) :=
  (Q ∩ {x | x j ≤ (⌊xStar j⌋ : ℝ)}, Q ∩ {x | (⌈xStar j⌉ : ℝ) ≤ x j})

/-- An integer coordinate falls into one of the two children of a fractional-coordinate branch. -/
@[book_ref "oc-u6-def-branch-and-bound"]
theorem integer_branch_children_cover {r : ℝ} (hr : r ∉ Set.range Int.cast) (z : ℤ) :
    z ≤ ⌊r⌋ ∨ ⌈r⌉ ≤ z := by
  have hceil : ⌈r⌉ = ⌊r⌋ + 1 := (Int.ceil_eq_floor_add_one_iff_notMem r).2 hr
  have hsplit : z ≤ ⌊r⌋ ∨ ⌊r⌋ + 1 ≤ z := by omega
  simpa [hceil] using hsplit

@[book_ref "oc-u6-def-branch-and-bound"]
theorem integer_branch_children_disjoint {r : ℝ} (hr : r ∉ Set.range Int.cast) (z : ℤ) :
    ¬ (z ≤ ⌊r⌋ ∧ ⌈r⌉ ≤ z) := by
  have hceil : ⌈r⌉ = ⌊r⌋ + 1 := (Int.ceil_eq_floor_add_one_iff_notMem r).2 hr
  omega

/-- The root LP bound in the two-variable branch-and-bound trace is `17/6`. -/
@[book_ref "oc-u6-ex-bnb-trace"]
theorem bnb_trace_root_upper (x y : ℝ) (_h₁ : 0 ≤ x) (_h₂ : 0 ≤ y)
    (h₃ : 2 * x + 3 * y ≤ 7) (h₄ : 2 * x ≤ 3) : x + y ≤ 17 / 6 := by
  nlinarith

@[book_ref "oc-u6-ex-bnb-trace"]
theorem bnb_trace_root_witness :
    0 ≤ (3 / 2 : ℝ) ∧ 0 ≤ (4 / 3 : ℝ) ∧
      2 * (3 / 2 : ℝ) + 3 * (4 / 3 : ℝ) ≤ 7 ∧ 2 * (3 / 2 : ℝ) ≤ 3 ∧
      (3 / 2 : ℝ) + 4 / 3 = 17 / 6 := by norm_num

/-- The node `x₁ ≥ 2` is infeasible because it contradicts `2x₁ ≤ 3`. -/
@[book_ref "oc-u6-ex-bnb-trace"]
theorem bnb_trace_right_child_infeasible (x : ℝ) (hx : 2 ≤ x) (hcap : 2 * x ≤ 3) : False := by
  linarith

/-- The node `x₁ ≤ 1` has LP bound `8/3`, attained at `(1,5/3)`. -/
@[book_ref "oc-u6-ex-bnb-trace"]
theorem bnb_trace_left_child_upper (x y : ℝ) (_hx : 0 ≤ x) (_hy : 0 ≤ y)
    (hrow : 2 * x + 3 * y ≤ 7) (_hcap : 2 * x ≤ 3) (hbranch : x ≤ 1) : x + y ≤ 8 / 3 := by
  nlinarith

@[book_ref "oc-u6-ex-bnb-trace"]
theorem bnb_trace_left_child_witness :
    0 ≤ (1 : ℝ) ∧ 0 ≤ (5 / 3 : ℝ) ∧ 2 * 1 + 3 * (5 / 3 : ℝ) ≤ 7 ∧
      2 * 1 ≤ 3 ∧ 1 ≤ 1 ∧ 1 + 5 / 3 = 8 / 3 := by norm_num

/-- The integral node `x₁≤1, x₂≤1` has objective at most two. -/
@[book_ref "oc-u6-ex-bnb-trace"]
theorem bnb_trace_integral_leaf_upper (x y : ℝ) (_hx : 0 ≤ x) (_hy : 0 ≤ y)
    (h₁ : x ≤ 1) (h₂ : y ≤ 1) : x + y ≤ 2 := by linarith

/-- The other node `x₁≤1, x₂≥2` has LP bound `5/2`, attained at `(1/2,2)`. -/
@[book_ref "oc-u6-ex-bnb-trace"]
theorem bnb_trace_fractional_child_upper (x y : ℝ) (_hx : 0 ≤ x) (hy : 2 ≤ y)
    (hrow : 2 * x + 3 * y ≤ 7) (_hbranch : x ≤ 1) : x + y ≤ 5 / 2 := by
  have hxhalf : x ≤ 1 / 2 := by nlinarith
  nlinarith

@[book_ref "oc-u6-ex-bnb-trace"]
theorem bnb_trace_fractional_child_witness :
    0 ≤ (1 / 2 : ℝ) ∧ 2 ≤ (2 : ℝ) ∧ 2 * (1 / 2 : ℝ) + 3 * 2 ≤ 7 ∧
      (1 / 2 : ℝ) ≤ 1 ∧ 1 / 2 + 2 = 5 / 2 := by norm_num

/-- The node `x₁≥1, x₂≥2` is infeasible for the first row constraint. -/
@[book_ref "oc-u6-ex-bnb-trace"]
theorem bnb_trace_fractional_right_grandchild_infeasible (x y : ℝ)
    (hx : 1 ≤ x) (hy : 2 ≤ y) (hrow : 2 * x + 3 * y ≤ 7) : False := by
  nlinarith

/-- The node `x₁≤0, x₂≥2` has LP bound `7/3`, attained at `(0,7/3)`. -/
@[book_ref "oc-u6-ex-bnb-trace"]
theorem bnb_trace_left_grandchild_upper (x y : ℝ) (hx : 0 ≤ x) (_hy : 2 ≤ y)
    (hrow : 2 * x + 3 * y ≤ 7) (hbranch : x ≤ 0) : x + y ≤ 7 / 3 := by
  have hx0 : x = 0 := by linarith
  subst x
  nlinarith

@[book_ref "oc-u6-ex-bnb-trace"]
theorem bnb_trace_left_grandchild_witness :
    0 ≤ (0 : ℝ) ∧ 2 ≤ (7 / 3 : ℝ) ∧ 2 * 0 + 3 * (7 / 3 : ℝ) ≤ 7 ∧
      0 ≤ 0 ∧ 0 + 7 / 3 = 7 / 3 := by norm_num

/-- The final integral leaf `(0,2)` attains the incumbent value two. -/
@[book_ref "oc-u6-ex-bnb-trace"]
theorem bnb_trace_final_integral_leaf :
    0 ≤ (0 : ℝ) ∧ 0 ≤ (2 : ℝ) ∧ 2 * 0 + 3 * 2 ≤ 7 ∧ 0 ≤ 3 ∧ 0 + 2 = 2 := by norm_num

/-- The final node `x₁≤0, x₂≥3` is infeasible. -/
@[book_ref "oc-u6-ex-bnb-trace"]
theorem bnb_trace_final_infeasible (x y : ℝ) (_hx : 0 ≤ x) (hy : 3 ≤ y)
    (hrow : 2 * x + 3 * y ≤ 7) (_hbranch : x ≤ 0) : False := by
  nlinarith

/-- Integer objective rounding closes the trace at the root once value two is feasible. -/
@[book_ref "oc-u6-ex-bnb-trace"]
theorem bnb_trace_root_integer_certificate (x y : ℤ) (_hx : 0 ≤ (x : ℝ)) (_hy : 0 ≤ (y : ℝ))
    (h : 2 * (x : ℝ) + 3 * (y : ℝ) ≤ 7) (hcap : 2 * (x : ℝ) ≤ 3) : x + y ≤ 2 := by
  have hreal : ((x + y : ℤ) : ℝ) ≤ 17 / 6 := by
    push_cast
    nlinarith
  have hfloor : x + y ≤ ⌊(17 / 6 : ℝ)⌋ := Int.le_floor.2 hreal
  norm_num at hfloor
  exact hfloor

/-- The incumbent `(1,1)` is feasible and has value two. -/
@[book_ref "oc-u6-ex-bnb-trace"]
theorem bnb_trace_incumbent_witness :
    0 ≤ (1 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ 2 * 1 + 3 * 1 ≤ 7 ∧ 2 * 1 ≤ 3 ∧ 1 + 1 = 2 := by norm_num

/-- Integer objective values below a relaxation bound are bounded by its floor. -/
@[book_ref "oc-u6-rem-rounding"]
theorem integer_objective_floor_bound {z : ℤ} {upper : ℝ} (h : (z : ℝ) ≤ upper) : z ≤ ⌊upper⌋ :=
  Int.le_floor.2 h

@[book_ref "oc-u6-rem-rounding"]
theorem gomory_trace_bound_rounds_to_two : ⌊(17 / 6 : ℝ)⌋ = 2 := by norm_num

/-- The relaxation in the two-variable trace is bounded by `17/6`. -/
@[book_ref "oc-u6-ex-gomory-cut"]
theorem gomory_trace_relaxation_upper (x y : ℝ) (_h₁ : 0 ≤ x) (_h₂ : 0 ≤ y)
    (h₃ : 2 * x + 3 * y ≤ 7) (h₄ : 2 * x ≤ 3) : x + y ≤ 17 / 6 := by
  nlinarith

/-- The fractional LP optimum from the two-variable trace violates the rounded cut. -/
@[book_ref "oc-u6-ex-gomory-cut"]
theorem gomory_trace_fractional_witness :
    0 ≤ (3 / 2 : ℝ) ∧ 0 ≤ (4 / 3 : ℝ) ∧
      2 * (3 / 2 : ℝ) + 3 * (4 / 3 : ℝ) ≤ 7 ∧ 2 * (3 / 2 : ℝ) ≤ 3 ∧
      (3 / 2 : ℝ) + 4 / 3 = 17 / 6 ∧ 2 < (3 / 2 : ℝ) + 4 / 3 := by
  norm_num

/-- The integer rounding cut `x + y ≤ 2` is valid for the trace's integer-feasible points. -/
@[book_ref "oc-u6-ex-gomory-cut"]
theorem gomory_trace_integer_cut (x y : ℤ) (_h₁ : 0 ≤ (x : ℝ)) (_h₂ : 0 ≤ (y : ℝ))
    (h₃ : 2 * (x : ℝ) + 3 * (y : ℝ) ≤ 7) (h₄ : 2 * (x : ℝ) ≤ 3) : x + y ≤ 2 := by
  have hsum : ((x + y : ℤ) : ℝ) ≤ 17 / 6 := by
    push_cast
    nlinarith
  have hfloor : x + y ≤ ⌊(17 / 6 : ℝ)⌋ := Int.le_floor.2 hsum
  norm_num at hfloor
  exact hfloor

/-- The integer point `(1,1)` survives the cut and attains the integer optimum two. -/
@[book_ref "oc-u6-ex-gomory-cut"]
theorem gomory_trace_integer_witness :
    0 ≤ (1 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ 2 * 1 + 3 * 1 ≤ 7 ∧ 2 * 1 ≤ 3 ∧ 1 + 1 = 2 := by
  norm_num

/-- The branch exercise's LP relaxation has value `5/2`, attained at `(5/4,5/4)`. -/
@[book_ref "oc-u6-exer-branch"]
theorem branch_exercise_relaxation :
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 2 * x + 2 * y ≤ 5 → x + y ≤ 5 / 2) ∧
      0 ≤ (5 / 4 : ℝ) ∧ 0 ≤ (5 / 4 : ℝ) ∧
      2 * (5 / 4 : ℝ) + 2 * (5 / 4 : ℝ) ≤ 5 ∧ (5 / 4 : ℝ) + 5 / 4 = 5 / 2 := by
  constructor
  · intro x y hx hy hxy
    linarith
  · norm_num

/-- The branch at `x=5/4` has valid LP upper bound `5/2` in each child. -/
@[book_ref "oc-u6-exer-branch"]
theorem branch_exercise_child_bounds (x y : ℝ) (hxy : 2 * x + 2 * y ≤ 5) :
    (x ≤ 1 → x + y ≤ 5 / 2) ∧ (2 ≤ x → x + y ≤ 5 / 2) := by
  constructor <;> intro _ <;> linarith

/-- Both child LP upper bounds in the branch exercise are attained. -/
@[book_ref "oc-u6-exer-branch"]
theorem branch_exercise_child_witnesses :
    (0 ≤ (0 : ℝ) ∧ 0 ≤ (5 / 2 : ℝ) ∧ 2 * 0 + 2 * (5 / 2 : ℝ) ≤ 5 ∧ 0 ≤ 1 ∧ 0 + 5 / 2 = 5 / 2) ∧
      (0 ≤ (2 : ℝ) ∧ 0 ≤ (1 / 2 : ℝ) ∧ 2 * 2 + 2 * (1 / 2 : ℝ) ≤ 5 ∧ 2 ≤ 2 ∧ 2 + 1 / 2 = 5 / 2) := by
  norm_num

/-- Integer objective rounding certifies the branch exercise without exploring any child node. -/
@[book_ref "oc-u6-exer-branch"]
theorem branch_exercise_integer_optimum (x y : ℤ)
    (h : 2 * (x : ℝ) + 2 * (y : ℝ) ≤ 5) : x + y ≤ 2 := by
  have hreal : ((x + y : ℤ) : ℝ) ≤ 5 / 2 := by
    push_cast
    nlinarith
  have hfloor : x + y ≤ ⌊(5 / 2 : ℝ)⌋ := Int.le_floor.2 hreal
  norm_num at hfloor
  exact hfloor

@[book_ref "oc-u6-exer-branch"]
theorem branch_exercise_integer_witness :
    0 ≤ (1 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ 2 * 1 + 2 * 1 ≤ 5 ∧ 1 + 1 = 2 := by norm_num

/-- For integer `x ≥ 0`, `3x ≤ 8` implies the valid cut `x ≤ 2`. -/
@[book_ref "oc-u6-exer-cut"]
theorem exercise_cut_valid (x : ℤ) (hx : 0 ≤ x) (h : 3 * x ≤ 8) : x ≤ 2 := by omega

/-- The cut is tight for the integer feasible point `x=2`. -/
@[book_ref "oc-u6-exer-cut"]
theorem exercise_cut_integer_witness : 0 ≤ (2 : ℤ) ∧ 3 * 2 ≤ 8 := by norm_num

/-- The LP optimum `8/3` is excluded by the integer cut. -/
@[book_ref "oc-u6-exer-cut"]
theorem exercise_cut_excludes_relaxation_optimum : ¬ ((8 / 3 : ℝ) ≤ 2) := by norm_num

/-- A finite directed-network flow model with node balances and arc capacities. -/
@[book_ref "oc-u6-def-min-cost-flow"]
structure MinCostFlowProblem (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] where
  tail : E → V
  head : E → V
  supply : V → ℝ
  capacity : E → ℝ
  cost : E → ℝ
  totalSupply : ∑ v : V, supply v = 0
  capacity_nonneg : ∀ e, 0 ≤ capacity e

@[book_ref "oc-u6-def-min-cost-flow"]
def incidenceCoefficient {V E : Type*} [DecidableEq V] (tail head : E → V) (v : V) (e : E) : ℝ :=
  (if tail e = v then 1 else 0) - (if head e = v then 1 else 0)

@[book_ref "oc-u6-def-min-cost-flow"]
def FlowFeasible {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (P : MinCostFlowProblem V E) (f : E → ℝ) : Prop :=
  (∀ v, ∑ e : E, incidenceCoefficient P.tail P.head v e * f e = P.supply v) ∧
    (∀ e, 0 ≤ f e ∧ f e ≤ P.capacity e)

@[book_ref "oc-u6-def-min-cost-flow"]
def flowCost {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (P : MinCostFlowProblem V E) (f : E → ℝ) : ℝ :=
  ∑ e : E, P.cost e * f e

/-- Potentials satisfying every arc inequality give a lower bound on every feasible flow cost. -/
@[book_ref "oc-u6-prop-network-duals"]
theorem flow_potential_lower_bound {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (P : MinCostFlowProblem V E) (p : V → ℝ) (f : E → ℝ)
    (hBalance : ∀ v, ∑ e : E, incidenceCoefficient P.tail P.head v e * f e = P.supply v)
    (hNonneg : ∀ e, 0 ≤ f e)
    (hPotential : ∀ e, p (P.tail e) - p (P.head e) ≤ P.cost e) :
    ∑ v : V, P.supply v * p v ≤ flowCost P f := by
  have hIncidence (e : E) :
      ∑ v : V, incidenceCoefficient P.tail P.head v e * p v = p (P.tail e) - p (P.head e) := by
    unfold incidenceCoefficient
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
    simp only [ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
  have htransport :
      ∑ e : E, (∑ v : V, incidenceCoefficient P.tail P.head v e * p v) * f e =
        ∑ v : V, P.supply v * p v := by
    calc
      ∑ e : E, (∑ v : V, incidenceCoefficient P.tail P.head v e * p v) * f e =
          ∑ e : E, ∑ v : V, (incidenceCoefficient P.tail P.head v e * p v) * f e := by
        apply Finset.sum_congr rfl
        intro e _
        exact Finset.sum_mul Finset.univ (fun v : V => incidenceCoefficient P.tail P.head v e * p v) (f e)
      _ = ∑ v : V, ∑ e : E, (incidenceCoefficient P.tail P.head v e * p v) * f e := Finset.sum_comm
      _ = ∑ v : V, p v * (∑ e : E, incidenceCoefficient P.tail P.head v e * f e) := by
        apply Finset.sum_congr rfl
        intro v _
        calc
          ∑ e : E, (incidenceCoefficient P.tail P.head v e * p v) * f e =
              ∑ e : E, p v * (incidenceCoefficient P.tail P.head v e * f e) := by
            apply Finset.sum_congr rfl
            intro e _
            ring
          _ = p v * ∑ e : E, incidenceCoefficient P.tail P.head v e * f e := by
            symm
            exact Finset.mul_sum Finset.univ (fun e : E => incidenceCoefficient P.tail P.head v e * f e) (p v)
      _ = ∑ v : V, P.supply v * p v := by
        apply Finset.sum_congr rfl
        intro v _
        rw [hBalance v]
        ring
  calc
    ∑ v : V, P.supply v * p v =
        ∑ e : E, (∑ v : V, incidenceCoefficient P.tail P.head v e * p v) * f e := htransport.symm
    _ ≤ ∑ e : E, P.cost e * f e := by
      apply Finset.sum_le_sum
      intro e _
      rw [hIncidence e]
      exact mul_le_mul_of_nonneg_right (hPotential e) (hNonneg e)

/-- A feasible flow matching a feasible potential lower bound is optimal among feasible flows. -/
@[book_ref "oc-u6-prop-network-duals"]
theorem network_potential_certificate_optimal {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (P : MinCostFlowProblem V E) (p : V → ℝ) (f : E → ℝ)
    (hf : FlowFeasible P f)
    (hPotential : ∀ e, p (P.tail e) - p (P.head e) ≤ P.cost e)
    (hMatch : flowCost P f = ∑ v : V, P.supply v * p v) :
    FlowFeasible P f ∧ ∀ g, FlowFeasible P g → flowCost P f ≤ flowCost P g := by
  refine ⟨hf, ?_⟩
  intro g hg
  rw [hMatch]
  exact flow_potential_lower_bound P p g hg.1 (fun e => (hg.2 e).1) hPotential

/-- Arc costs and potentials from the chapter's five-arc shortest-path example. -/
@[book_ref "oc-u6-ex-shortest-path"]
def shortestPathExampleCost : Fin 5 → ℝ := ![2, 2, 1, 5, 0]
@[book_ref "oc-u6-ex-shortest-path"]
def shortestPathExampleTail : Fin 5 → Fin 4 := ![0, 1, 0, 2, 1]
@[book_ref "oc-u6-ex-shortest-path"]
def shortestPathExampleHead : Fin 5 → Fin 4 := ![1, 3, 2, 3, 2]
@[book_ref "oc-u6-ex-shortest-path"]
def shortestPathExamplePotential : Fin 4 → ℝ := ![4, 2, 3, 0]

@[book_ref "oc-u6-ex-shortest-path"]
theorem shortest_path_example_potentials_feasible :
    ∀ e, shortestPathExamplePotential (shortestPathExampleTail e) -
      shortestPathExamplePotential (shortestPathExampleHead e) ≤ shortestPathExampleCost e := by
  intro e
  fin_cases e <;> norm_num [shortestPathExamplePotential, shortestPathExampleTail, shortestPathExampleHead, shortestPathExampleCost]

@[book_ref "oc-u6-ex-shortest-path"]
theorem shortest_path_example_path_cost_matches_potential :
    shortestPathExampleCost 0 + shortestPathExampleCost 1 =
      shortestPathExamplePotential 0 - shortestPathExamplePotential 3 := by
  norm_num [shortestPathExamplePotential, shortestPathExampleCost]

/-- The incidence matrix of the directed path `1 → 2 → 3`. -/
@[book_ref "oc-u6-exer-incidence"]
def pathIncidenceMatrix : Matrix (Fin 3) (Fin 2) ℤ := !![1, 0; -1, 1; 0, -1]

/-- Every entry of the directed path incidence matrix is a sign. -/
@[book_ref "oc-u6-exer-incidence"]
theorem path_incidence_entries_are_signs (i : Fin 3) (j : Fin 2) :
    pathIncidenceMatrix i j = -1 ∨ pathIncidenceMatrix i j = 0 ∨ pathIncidenceMatrix i j = 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [pathIncidenceMatrix]

/-- The three two-by-two minors using both columns are signs. -/
@[book_ref "oc-u6-exer-incidence"]
theorem path_incidence_two_by_two_minors (i j : Fin 3) (hij : i ≠ j) :
    pathIncidenceMatrix i 0 * pathIncidenceMatrix j 1 -
        pathIncidenceMatrix i 1 * pathIncidenceMatrix j 0 = -1 ∨
      pathIncidenceMatrix i 0 * pathIncidenceMatrix j 1 -
        pathIncidenceMatrix i 1 * pathIncidenceMatrix j 0 = 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [pathIncidenceMatrix] at *

/-- The unit-flow polyhedron of the directed path has the unique flow `(1,1)`. -/
@[book_ref "oc-u6-exer-incidence"]
def pathUnitFlowFeasible (x : Fin 2 → ℝ) : Prop :=
  x 0 = 1 ∧ -x 0 + x 1 = 0 ∧ -x 1 = -1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1

@[book_ref "oc-u6-exer-incidence"]
theorem path_unit_flow_unique (x : Fin 2 → ℝ) : pathUnitFlowFeasible x ↔ x = ![1, 1] := by
  constructor
  · intro hx
    rcases hx with ⟨hx₀, hxBalance, _, _, _⟩
    funext i
    fin_cases i
    · change x 0 = 1
      exact hx₀
    · change x 1 = 1
      linarith [hxBalance, hx₀]
  · intro h
    subst x
    norm_num [pathUnitFlowFeasible]

/-- The unique flow in this path-flow polyhedron is integral. -/
@[book_ref "oc-u6-exer-incidence"]
theorem path_unit_flow_is_integral (x : Fin 2 → ℝ) (hx : pathUnitFlowFeasible x) :
    ∀ i, ∃ z : ℤ, x i = (z : ℝ) := by
  have hx' : x = ![1, 1] := (path_unit_flow_unique x).mp hx
  rw [hx']
  intro i
  refine ⟨1, ?_⟩
  fin_cases i <;> norm_num

/-- The capacities and flow on the five-arc network from the max-flow/cut exercise. -/
@[book_ref "oc-u6-exer-flow-cut"]
def flowCutExerciseCapacity : Fin 5 → ℝ := ![3, 2, 2, 3, 1]
@[book_ref "oc-u6-exer-flow-cut"]
def flowCutExerciseFlow : Fin 5 → ℝ := ![3, 2, 2, 3, 1]
@[book_ref "oc-u6-exer-flow-cut"]
def flowCutExerciseTail : Fin 5 → Fin 4 := ![0, 0, 1, 2, 1]
@[book_ref "oc-u6-exer-flow-cut"]
def flowCutExerciseHead : Fin 5 → Fin 4 := ![1, 2, 3, 3, 2]

/-- The source-side cut `{s}` has exactly the two arcs leaving `s`. -/
@[book_ref "oc-u6-exer-flow-cut"]
theorem flow_cut_exercise_source_arcs :
    ∀ e, flowCutExerciseTail e = 0 ↔ e = 0 ∨ e = 1 := by
  intro e
  fin_cases e <;> norm_num [flowCutExerciseTail]

/-- The displayed flow is feasible, has value five, and the cut `{s}` has capacity five. -/
@[book_ref "oc-u6-exer-flow-cut"]
theorem flow_cut_exercise_certificate :
    (∀ e, 0 ≤ flowCutExerciseFlow e ∧ flowCutExerciseFlow e ≤ flowCutExerciseCapacity e) ∧
      flowCutExerciseFlow 0 = flowCutExerciseFlow 2 + flowCutExerciseFlow 4 ∧
      flowCutExerciseFlow 1 + flowCutExerciseFlow 4 = flowCutExerciseFlow 3 ∧
      flowCutExerciseFlow 0 + flowCutExerciseFlow 1 = 5 ∧
      flowCutExerciseCapacity 0 + flowCutExerciseCapacity 1 = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e
    fin_cases e <;> norm_num [flowCutExerciseFlow, flowCutExerciseCapacity]
  · norm_num [flowCutExerciseFlow]
  · norm_num [flowCutExerciseFlow]
  · norm_num [flowCutExerciseFlow]
  · norm_num [flowCutExerciseCapacity]

/-- The unit supply vector for the five-arc shortest-path example. -/
@[book_ref "oc-u6-ex-shortest-path"]
def shortestPathExampleSupply : Fin 4 → ℝ := ![1, 0, 0, -1]
@[book_ref "oc-u6-ex-shortest-path"]
def shortestPathExampleCapacity : Fin 5 → ℝ := ![10, 10, 10, 10, 10]
@[book_ref "oc-u6-ex-shortest-path"]
def shortestPathExampleFlow : Fin 5 → ℝ := ![1, 1, 0, 0, 0]

@[book_ref "oc-u6-ex-shortest-path"]
def shortestPathExampleProblem : MinCostFlowProblem (Fin 4) (Fin 5) where
  tail := shortestPathExampleTail
  head := shortestPathExampleHead
  supply := shortestPathExampleSupply
  capacity := shortestPathExampleCapacity
  cost := shortestPathExampleCost
  totalSupply := by norm_num [shortestPathExampleSupply, Fin.sum_univ_succ]
  capacity_nonneg := by
    intro e
    fin_cases e <;> norm_num [shortestPathExampleCapacity]

@[book_ref "oc-u6-ex-shortest-path"]
theorem shortest_path_example_flow_feasible : FlowFeasible shortestPathExampleProblem shortestPathExampleFlow := by
  constructor
  · intro v
    fin_cases v <;> norm_num [incidenceCoefficient, shortestPathExampleProblem, shortestPathExampleFlow,
      shortestPathExampleSupply, shortestPathExampleTail, shortestPathExampleHead, Fin.sum_univ_succ]
  · intro e
    fin_cases e <;> norm_num [shortestPathExampleProblem, shortestPathExampleFlow, shortestPathExampleCapacity]

@[book_ref "oc-u6-ex-shortest-path"]
theorem shortest_path_example_flow_cost : flowCost shortestPathExampleProblem shortestPathExampleFlow = 4 := by
  norm_num [flowCost, shortestPathExampleProblem, shortestPathExampleFlow, shortestPathExampleCost, Fin.sum_univ_succ]

/-- The exhibited path flow is optimal against every nonnegative unit flow in the example network. -/
@[book_ref "oc-u6-ex-shortest-path"]
theorem shortest_path_example_flow_optimal :
    FlowFeasible shortestPathExampleProblem shortestPathExampleFlow ∧
      ∀ g, (∀ v, ∑ e : Fin 5, incidenceCoefficient shortestPathExampleTail shortestPathExampleHead v e * g e =
        shortestPathExampleSupply v) → (∀ e, 0 ≤ g e) → 4 ≤ flowCost shortestPathExampleProblem g := by
  refine ⟨shortest_path_example_flow_feasible, ?_⟩
  intro g hBalance hNonneg
  have hLower := flow_potential_lower_bound shortestPathExampleProblem shortestPathExamplePotential g hBalance hNonneg
    shortest_path_example_potentials_feasible
  have hDualValue : ∑ v : Fin 4, shortestPathExampleSupply v * shortestPathExamplePotential v = 4 := by
    norm_num [shortestPathExampleSupply, shortestPathExamplePotential, Fin.sum_univ_succ]
  have hLower' : (∑ v : Fin 4, shortestPathExampleSupply v * shortestPathExamplePotential v) ≤
      flowCost shortestPathExampleProblem g := by
    simpa [shortestPathExampleProblem] using hLower
  rw [hDualValue] at hLower'
  exact hLower'

end Optimization.IntegerAndNetworkOptimization

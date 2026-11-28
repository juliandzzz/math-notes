module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic
public import Mathlib
public meta import WebMeta



@[expose]
public section

/-!
# A finite Markov chain

A two-state chain with rational transition probabilities. The marked region is
shown in the associated Typst unit. This is a finite algebraic example, not a
formalization of the general measure-theoretic Markov-chain theorem.
-/

namespace ProbabilityStatistics.StochasticProcesses

-- BEGIN: ps-markov-finite
/-- Transition probabilities for a symmetric two-state chain. -/
@[book_ref "ps-u2-ex-twostate"]
def twoStateTransition (i j : Fin 2) : ℚ :=
  if i = j then 3 / 4 else 1 / 4

/-- The uniform distribution on the two states. -/
@[book_ref "ps-u2-ex-twostate"]
def twoStateStationary (_i : Fin 2) : ℚ := 1 / 2

/-- Each row of the transition matrix sums to one. -/
@[book_ref "ps-u2-ex-twostate"]
theorem twoStateTransition_row_sum (_i : Fin 2) :
    ∑ j : Fin 2, twoStateTransition i j = 1 := by
  fin_cases i <;> norm_num [twoStateTransition]

/-- The uniform distribution is stationary for this transition matrix. -/
@[book_ref "ps-u2-ex-twostate"]
theorem twoStateTransition_stationary (j : Fin 2) :
    ∑ i : Fin 2, twoStateStationary i * twoStateTransition i j =
      twoStateStationary j := by
  fin_cases j <;> norm_num [twoStateStationary, twoStateTransition]
-- END: ps-markov-finite

end ProbabilityStatistics.StochasticProcesses



@[expose] public section

namespace ProbabilityStatistics.StochasticProcesses

open MeasureTheory

/-- A filtration is an increasing family of sub-σ-algebras of the ambient measurable space, together with its probability measure. -/
@[book_ref "ps-u2-def-filtered-space"]
structure FilteredProbabilitySpace (T Ω : Type*) [Preorder T] [mΩ : MeasurableSpace Ω] where
  measure : ProbabilityMeasure Ω
  filtration : T → MeasurableSpace Ω
  filtration_le : ∀ t, filtration t ≤ mΩ
  filtration_mono : ∀ s t, s ≤ t → filtration s ≤ filtration t

/-- A real-valued process is adapted when its value at each time is measurable with respect to the sigma-algebra available then. -/
@[book_ref "ps-u2-def-measurability"]
def IsAdapted {T Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    (F : T → MeasurableSpace Ω) (X : T → Ω → S) : Prop :=
  ∀ t, Measurable[F t] (X t)

/-- A transition kernel on a countable state space has probabilities in [0,1] and rows summing to one. -/
@[book_ref "ps-u2-def-markov"]
def IsTransitionKernel {S : Type*} [Countable S] (P : S → S → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j ∧ P i j ≤ 1) ∧ ∀ i, ∑' j, P i j = 1

/-- The conditional law of the next state given the current filtration is specified by the current state and a time-homogeneous transition kernel. -/
@[book_ref "ps-u2-def-markov"]
noncomputable def HasMarkovProperty {Ω S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → S) (P : S → S → ℝ) : Prop := by
  classical
  exact (∀ n, F n ≤ mΩ) ∧
    (∀ n, F n ≤ F (n + 1)) ∧
    (∀ n, Measurable[F n] (X n)) ∧
    ∀ n j, MeasureTheory.condExp (F n) μ
      (fun ω => if X (n + 1) ω = j then (1 : ℝ) else 0) =ᵐ[μ]
        fun ω => P (X n ω) j

/-- A time-homogeneous Markov chain on a countable state space, with an adapted process and a stochastic transition kernel. -/
@[book_ref "ps-u2-def-markov"]
def IsMarkovChain {Ω S : Type*} [mΩ : MeasurableSpace Ω] [Countable S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → S) (P : S → S → ℝ) : Prop :=
  IsTransitionKernel P ∧ HasMarkovProperty μ F X P

/-- The n-step transition probabilities, formed by iterating the one-step kernel. -/
@[book_ref "ps-u2-def-chain-classification"]
noncomputable def transitionPower {S : Type*} [Countable S] (P : S → S → ℝ) :
    ℕ → S → S → ℝ := by
  classical
  exact fun n => Nat.rec (motive := fun _ => S → S → ℝ)
    (fun i j => if i = j then 1 else 0)
    (fun _ prev i j => ∑' k, prev i k * P k j) n

private theorem transitionPower_eq_matrix_pow {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) : ∀ n i j, transitionPower P n i j = (P ^ n) i j := by
  classical
  intro n
  induction n with
  | zero =>
      intro i j
      simp [transitionPower, Matrix.one_apply]
  | succ n ih =>
      intro i j
      change (∑' k, transitionPower P n i k * P k j) = (P ^ (n + 1)) i j
      rw [tsum_fintype]
      simp_rw [ih]
      rw [pow_succ, Matrix.mul_apply]

/-- Every state can reach every other state in a positive finite number of steps. -/
@[book_ref "ps-u2-def-chain-classification"]
def IsIrreducible {S : Type*} [Countable S] (P : S → S → ℝ) : Prop :=
  IsTransitionKernel P ∧ ∀ i j, ∃ n, 0 < n ∧ 0 < transitionPower P n i j

/-- The return-time set at a state, excluding time zero. -/
@[book_ref "ps-u2-def-chain-classification"]
def positiveReturnTimes {S : Type*} [Countable S] (P : S → S → ℝ) (i : S) : Set ℕ :=
  {n | 0 < n ∧ 0 < transitionPower P n i i}

/-- A state is aperiodic when the gcd of its positive return times is one. -/
@[book_ref "ps-u2-def-chain-classification"]
def IsAperiodicState {S : Type*} [Countable S] (P : S → S → ℝ) (i : S) : Prop :=
  Nat.setGcd (positiveReturnTimes P i) = 1

/-- A chain is aperiodic when every state has return-time gcd one. -/
@[book_ref "ps-u2-def-chain-classification"]
def IsAperiodic {S : Type*} [Countable S] (P : S → S → ℝ) : Prop :=
  ∀ i, IsAperiodicState P i

open Filter Set
open scoped Matrix Topology

private def IsProbabilityVector {S : Type*} [Fintype S] (x : S → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1

private theorem IsProbabilityVector.component_le_one {S : Type*} [Fintype S] {x : S → ℝ}
    (h : IsProbabilityVector x) (i : S) : x i ≤ 1 := by
  rw [← h.2]
  exact Finset.single_le_sum (fun j _ => h.1 j) (Finset.mem_univ i)

private theorem IsProbabilityVector.vecMul {S : Type*} [Fintype S] {x : S → ℝ}
    (hx : IsProbabilityVector x) {P : Matrix S S ℝ}
    (hP₀ : ∀ i j, 0 ≤ P i j) (hP₁ : ∀ i, ∑ j, P i j = 1) :
    IsProbabilityVector (x ᵥ* P) := by
  constructor
  · intro j
    change 0 ≤ ∑ i, x i * P i j
    exact Finset.sum_nonneg (fun i _ => mul_nonneg (hx.1 i) (hP₀ i j))
  · change (∑ j, ∑ i, x i * P i j) = 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hP₁, mul_one]
    exact hx.2

/-- A finite nonempty row-stochastic matrix admits a stationary probability vector.
Cesàro averages stay in the compact probability simplex and their one-step changes telescope. -/
theorem stochastic_stationary_exists {S : Type*} [Fintype S] [Nonempty S]
    (P : Matrix S S ℝ) (hP₀ : ∀ i j, 0 ≤ P i j) (hP₁ : ∀ i, ∑ j, P i j = 1) :
    ∃ π : S → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i) = 1 ∧ π ᵥ* P = π := by
  classical
  let s : S := Classical.choice inferInstance
  let p₀ (i : S) : ℝ := if i = s then 1 else 0
  have hp₀ : IsProbabilityVector p₀ := ⟨fun i => by dsimp [p₀]; split_ifs <;> norm_num,
    by simp [p₀]⟩
  let orbit : ℕ → (S → ℝ) := Nat.rec p₀ (fun _ x => x ᵥ* P)
  have hstep (k : ℕ) : orbit (k + 1) = orbit k ᵥ* P := rfl
  have horbit (k : ℕ) : IsProbabilityVector (orbit k) := by
    induction k with
    | zero => exact hp₀
    | succ k ih => rw [hstep]; exact ih.vecMul hP₀ hP₁
  let c (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let avg (n : ℕ) : S → ℝ := c n • ∑ k ∈ Finset.range (n + 1), orbit k
  have hc (n : ℕ) : 0 ≤ c n := by dsimp [c]; positivity
  have havg (n : ℕ) : IsProbabilityVector (avg n) := by
    constructor
    · intro i
      simp only [avg, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      exact mul_nonneg (hc n) (Finset.sum_nonneg fun k _ => (horbit k).1 i)
    · simp only [avg, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [fun k => (horbit k).2]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_one]
      dsimp [c]
      have nz : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp

  have hcompact : IsCompact (Set.Icc (0 : S → ℝ) 1) := isCompact_Icc
  obtain ⟨π, hπ, φ, hφ, hlim⟩ := hcompact.isSeqCompact
    (fun n => show avg n ∈ Set.Icc (0 : S → ℝ) 1 from
      ⟨(havg n).1, (havg n).component_le_one⟩)
  have hsum_cont : Continuous (fun x : S → ℝ => ∑ i, x i) := by fun_prop
  have hsum_lim := (hsum_cont.tendsto π).comp hlim
  have hsum_const : (fun x : S → ℝ => ∑ i, x i) ∘ (avg ∘ φ) = fun _ => (1 : ℝ) := by
    funext n
    exact (havg (φ n)).2
  rw [hsum_const] at hsum_lim
  refine ⟨π, hπ.1, tendsto_nhds_unique hsum_lim tendsto_const_nhds, ?_⟩

  have htel (n : ℕ) (j : S) :
      (∑ k ∈ Finset.range n, orbit (k + 1) j) - (∑ k ∈ Finset.range n, orbit k j) =
        orbit n j - orbit 0 j := by
    induction n with
    | zero => simp
    | succ n ih => simp only [Finset.sum_range_succ]; linarith
  funext j
  have hh (n : ℕ) : (avg n ᵥ* P) j - avg n j = c n * (orbit (n + 1) j - orbit 0 j) := by
    have hlin : (avg n ᵥ* P) j = c n * ∑ k ∈ Finset.range (n + 1), orbit (k + 1) j := by
      simp only [avg, Matrix.smul_vecMul, Pi.smul_apply, smul_eq_mul]
      congr 1
      simp only [Matrix.vecMul, dotProduct, Finset.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [hstep, Matrix.vecMul, dotProduct]
    rw [hlin]
    simp only [avg, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← mul_sub, htel]
  have hbound (n : ℕ) : |(avg n ᵥ* P) j - avg n j| ≤ c n := by
    rw [hh, abs_mul, abs_of_nonneg (hc n)]
    apply mul_le_of_le_one_right (hc n)
    apply abs_le.mpr
    constructor
    · linarith [(horbit (n + 1)).1 j, (horbit 0).component_le_one j]
    · linarith [(horbit (n + 1)).component_le_one j, (horbit 0).1 j]
  have hc_lim : Tendsto c atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hz_lim : Tendsto (fun n => (avg n ᵥ* P) j - avg n j) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hc_lim ε hε
    refine ⟨N, fun n hn => ?_⟩
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hc n)] using
      (hbound n).trans_lt (by simpa [Real.dist_eq, abs_of_nonneg (hc n)] using hN n hn)
  have hd_cont : Continuous (fun x : S → ℝ => (x ᵥ* P) j - x j) := by
    simp only [Matrix.vecMul, dotProduct]
    fun_prop
  have hfixed := tendsto_nhds_unique ((hd_cont.tendsto π).comp hlim) (hz_lim.comp hφ.tendsto_atTop)
  exact sub_eq_zero.mp hfixed

/- A uniform positive lower bound on the entries of a stochastic matrix gives a
strict contraction on zero-mass row vectors in the `ℓ¹` norm. This is the
finite-state Doeblin estimate used after aperiodicity supplies an eventually
positive power. -/
theorem positive_stochastic_contract_l1
    {S : Type*} [Fintype S] [Nonempty S] (P : S → S → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hsmall : (Fintype.card S : ℝ) * ε < 1)
    (hfloor : ∀ i j, ε ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (x : S → ℝ) (hx : ∑ i, x i = 0) :
    0 ≤ 1 - (Fintype.card S : ℝ) * ε ∧
    1 - (Fintype.card S : ℝ) * ε < 1 ∧
    ∑ j, |∑ i, x i * P i j| ≤
      (1 - (Fintype.card S : ℝ) * ε) * ∑ i, |x i| := by
  classical
  have hcoef_nonneg : 0 ≤ 1 - (Fintype.card S : ℝ) * ε := by
    linarith
  have hcard_pos : 0 < (Fintype.card S : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty S)
  have hcoef_lt : 1 - (Fintype.card S : ℝ) * ε < 1 := by
    have hprod : 0 < (Fintype.card S : ℝ) * ε := mul_pos hcard_pos hε
    linarith
  have hrowSub (i : S) : ∑ j, (P i j - ε) =
      1 - (Fintype.card S : ℝ) * ε := by
    rw [Finset.sum_sub_distrib, hrow i]
    simp
  have hcenter (j : S) : ∑ i, x i * P i j =
      ∑ i, x i * (P i j - ε) := by
    have hxe : ∑ i, x i * ε = 0 := by
      rw [← Finset.sum_mul, hx]
      simp
    calc
      ∑ i, x i * P i j = (∑ i, x i * P i j) - 0 := by simp
      _ = (∑ i, x i * P i j) - (∑ i, x i * ε) := by rw [hxe]
      _ = ∑ i, (x i * P i j - x i * ε) := by
        rw [Finset.sum_sub_distrib]
      _ = ∑ i, x i * (P i j - ε) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have hnonneg (i j : S) : 0 ≤ P i j - ε := sub_nonneg.mpr (hfloor i j)
  have habs (i j : S) : |x i * (P i j - ε)| = |x i| * (P i j - ε) := by
    rw [abs_mul, abs_of_nonneg (hnonneg i j)]
  refine ⟨hcoef_nonneg, hcoef_lt, ?_⟩
  calc
    ∑ j, |∑ i, x i * P i j| = ∑ j, |∑ i, x i * (P i j - ε)| := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hcenter j]
    _ ≤ ∑ j, ∑ i, |x i * (P i j - ε)| := by
      apply Finset.sum_le_sum
      intro j hj
      simpa using (Finset.abs_sum_le_sum_abs
        (fun i : S => x i * (P i j - ε)) Finset.univ)
    _ = ∑ j, ∑ i, |x i| * (P i j - ε) := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      exact habs i j
    _ = ∑ i, ∑ j, |x i| * (P i j - ε) := Finset.sum_comm
    _ = ∑ i, |x i| * ∑ j, (P i j - ε) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mul_sum]
    _ = ∑ i, |x i| * (1 - (Fintype.card S : ℝ) * ε) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hrowSub i]
    _ = (1 - (Fintype.card S : ℝ) * ε) * ∑ i, |x i| := by
      rw [← Finset.sum_mul]
      ring

/-- A finite stochastic matrix is nonexpansive on signed row vectors in the `ℓ¹` norm. -/
theorem stochastic_l1_nonexpansive
    {S : Type*} [Fintype S] (P : S → S → ℝ)
    (hP : ∀ i j, 0 ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (x : S → ℝ) : ∑ j, |∑ i, x i * P i j| ≤ ∑ i, |x i| := by
  classical
  have habs (i j : S) : |x i * P i j| = |x i| * P i j := by
    rw [abs_mul, abs_of_nonneg (hP i j)]
  calc
    ∑ j, |∑ i, x i * P i j| ≤ ∑ j, ∑ i, |x i * P i j| := by
      apply Finset.sum_le_sum
      intro j hj
      simpa using (Finset.abs_sum_le_sum_abs
        (fun i : S => x i * P i j) Finset.univ)
    _ = ∑ j, ∑ i, |x i| * P i j := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      exact habs i j
    _ = ∑ i, ∑ j, |x i| * P i j := Finset.sum_comm
    _ = ∑ i, |x i| * ∑ j, P i j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mul_sum]
    _ = ∑ i, |x i| := by simp_rw [hrow, mul_one]

/-- A strictly positive finite stochastic matrix has at most one stationary vector of a fixed total mass. -/
theorem positive_stochastic_stationary_unique
    {S : Type*} [Fintype S] [Nonempty S] (P : S → S → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hsmall : (Fintype.card S : ℝ) * ε < 1)
    (hfloor : ∀ i j, ε ≤ P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (π ρ : S → ℝ) (hMass : ∑ i, π i = ∑ i, ρ i)
    (hπ : ∀ j, ∑ i, π i * P i j = π j)
    (hρ : ∀ j, ∑ i, ρ i * P i j = ρ j) :
    π = ρ := by
  classical
  let x : S → ℝ := fun i => π i - ρ i
  let d : ℝ := ∑ i, |π i - ρ i|
  have hx : ∑ i, x i = 0 := by
    dsimp [x]
    rw [Finset.sum_sub_distrib, hMass]
    ring
  have hfixed (j : S) : ∑ i, x i * P i j = x j := by
    dsimp [x]
    calc
      ∑ i, (π i - ρ i) * P i j = ∑ i, (π i * P i j - ρ i * P i j) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (∑ i, π i * P i j) - (∑ i, ρ i * P i j) := by
        rw [Finset.sum_sub_distrib]
      _ = π j - ρ j := by rw [hπ j, hρ j]
  have hcontractPack := positive_stochastic_contract_l1
    P ε hε hsmall hfloor hrow x hx
  have hcontract : ∑ j, |∑ i, x i * P i j| ≤
      (1 - (Fintype.card S : ℝ) * ε) * ∑ i, |x i| := hcontractPack.2.2
  have hle : d ≤ (1 - (Fintype.card S : ℝ) * ε) * d := by
    simpa [d, x, hfixed] using hcontract
  have hd_nonneg : 0 ≤ d := by
    dsimp [d]
    exact Finset.sum_nonneg fun i hi => abs_nonneg _
  have hd_zero : d = 0 := by
    by_contra hdne
    have hdpos : 0 < d := lt_of_le_of_ne hd_nonneg (Ne.symm hdne)
    have hstrict : (1 - (Fintype.card S : ℝ) * ε) * d < d := by
      calc
        (1 - (Fintype.card S : ℝ) * ε) * d < 1 * d :=
          mul_lt_mul_of_pos_right hcontractPack.2.1 hdpos
        _ = d := one_mul d
    linarith
  funext j
  have hterm : 0 ≤ |π j - ρ j| := abs_nonneg _
  have hterm_le : |π j - ρ j| ≤ d := by
    dsimp [d]
    exact Finset.single_le_sum (f := fun i : S => |π i - ρ i|)
      (fun i hi => abs_nonneg (π i - ρ i)) (Finset.mem_univ j)
  have hterm_zero : |π j - ρ j| = 0 := by
    rw [hd_zero] at hterm_le
    exact le_antisymm hterm_le hterm
  exact sub_eq_zero.mp (abs_eq_zero.mp hterm_zero)

/-- Strict entrywise positivity supplies the uniform floor needed by the contraction lemma. -/
theorem positive_stochastic_entry_floor
    {S : Type*} [Fintype S] [Nonempty S] (P : S → S → ℝ)
    (hpos : ∀ i j, 0 < P i j) (hrow : ∀ i, ∑ j, P i j = 1) :
    ∃ ε : ℝ, 0 < ε ∧ (Fintype.card S : ℝ) * ε < 1 ∧ ∀ i j, ε ≤ P i j := by
  classical
  let vals : Finset ℝ := Finset.univ.image (fun p : S × S => P p.1 p.2)
  let s : S := Classical.choice inferInstance
  have hmember : P s s ∈ vals := by
    exact Finset.mem_image.mpr ⟨(s, s), Finset.mem_univ _, rfl⟩
  have hvals : vals.Nonempty := ⟨P s s, hmember⟩
  let m : ℝ := vals.min' hvals
  have hmpos : 0 < m := by
    change 0 < vals.min' hvals
    obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals)
    rw [← hpeq]
    exact hpos p.1 p.2
  have hminle (i j : S) : m ≤ P i j := by
    exact Finset.min'_le vals (P i j)
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  have hentry_le_one (i j : S) : P i j ≤ 1 := by
    rw [← hrow i]
    exact Finset.single_le_sum (s := Finset.univ) (f := fun k : S => P i k)
      (fun k hk => le_of_lt (hpos i k)) (Finset.mem_univ j)
  have hmle_one : m ≤ 1 := (hminle s s).trans (hentry_le_one s s)
  have hcard_pos : 0 < (Fintype.card S : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty S)
  have hcard_ge_one : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (inferInstance : Nonempty S)))
  let ε : ℝ := m / (2 * (Fintype.card S : ℝ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : (Fintype.card S : ℝ) * ε < 1 := by
    dsimp [ε]
    have hcancel : (Fintype.card S : ℝ) * (m / (2 * (Fintype.card S : ℝ))) = m / 2 := by
      field_simp [ne_of_gt hcard_pos]
    rw [hcancel]
    nlinarith
  have hfloor : ∀ i j, ε ≤ P i j := by
    intro i j
    apply le_trans ?_ (hminle i j)
    dsimp [ε]
    have hden : 0 < 2 * (Fintype.card S : ℝ) := by positivity
    have hden_ge : 1 ≤ 2 * (Fintype.card S : ℝ) := by nlinarith [hcard_ge_one]
    have hprod : 0 ≤ m * (2 * (Fintype.card S : ℝ) - 1) :=
      mul_nonneg hmpos.le (sub_nonneg.mpr hden_ge)
    rw [div_le_iff₀ hden]
    nlinarith [hprod]
  exact ⟨ε, hε, hsmall, hfloor⟩

/-- Strict entrywise positivity makes stationary vectors of equal mass unique. -/
theorem strict_positive_stochastic_stationary_unique
    {S : Type*} [Fintype S] [Nonempty S] (P : S → S → ℝ)
    (hpos : ∀ i j, 0 < P i j) (hrow : ∀ i, ∑ j, P i j = 1)
    (π ρ : S → ℝ) (hMass : ∑ i, π i = ∑ i, ρ i)
    (hπ : ∀ j, ∑ i, π i * P i j = π j)
    (hρ : ∀ j, ∑ i, ρ i * P i j = ρ j) : π = ρ := by
  obtain ⟨ε, hε, hsmall, hfloor⟩ := positive_stochastic_entry_floor P hpos hrow
  exact positive_stochastic_stationary_unique P ε hε hsmall hfloor hrow π ρ hMass hπ hρ

private theorem pow_entry_nonnegative
    {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ)
    (hP : ∀ i j, 0 ≤ P i j) : ∀ n i j, 0 ≤ (P ^ n) i j := by
  intro n
  induction n with
  | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
  | succ n ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hP k j)

/-- An irreducible finite nonnegative matrix has strictly positive stationary vectors. -/
theorem stationary_vector_pos_of_irreducible
    {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ)
    (hP : ∀ i j, 0 ≤ P i j)
    (hirr : ∀ i j, ∃ n : ℕ, 1 ≤ n ∧ 0 < (P ^ n) i j)
    (π : S → ℝ) (hπnonneg : ∀ i, 0 ≤ π i) (hπsum : ∑ i, π i = 1)
    (hπstationary : ∀ j, ∑ i, π i * P i j = π j) :
    ∀ j, 0 < π j := by
  classical
  have hπvec : Matrix.vecMul π P = π := by
    funext j
    exact hπstationary j
  have hpow : ∀ n : ℕ, Matrix.vecMul π (P ^ n) = π := by
    intro n
    induction n with
    | zero =>
        rw [pow_zero, Matrix.vecMul_one]
    | succ n ih =>
        rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπvec]
  have hstationaryPower (n : ℕ) (j : S) :
      ∑ i, π i * (P ^ n) i j = π j := by
    have hj := congrFun (hpow n) j
    simpa only [Matrix.vecMul_apply_eq_sum] using hj
  have hex : ∃ i, 0 < π i := by
    by_contra h
    push Not at h
    have hsum_le : ∑ i, π i ≤ 0 := by
      calc
        ∑ i, π i ≤ ∑ _i : S, (0 : ℝ) := by
          apply Finset.sum_le_sum
          intro i hi
          exact h i
        _ = 0 := by simp
    linarith
  intro j
  obtain ⟨i, hi⟩ := hex
  obtain ⟨n, hn, hreach⟩ := hirr i j
  have hterm_le : π i * (P ^ n) i j ≤ ∑ k, π k * (P ^ n) k j := by
    simpa using (Finset.single_le_sum
      (s := Finset.univ) (f := fun k : S => π k * (P ^ n) k j)
      (fun k hk => mul_nonneg (hπnonneg k) (pow_entry_nonnegative P hP n k j))
      (Finset.mem_univ i))
  rw [hstationaryPower n j] at hterm_le
  have hterm_pos : 0 < π i * (P ^ n) i j := mul_pos hi hreach
  linarith

private theorem pow_entry_positive_add
    {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {m n : ℕ} {i j k : S}
    (hl : 0 < (P ^ m) i j) (hr : 0 < (P ^ n) j k) :
    0 < (P ^ (m + n)) i k := by
  rw [pow_add, Matrix.mul_apply]
  exact (mul_pos hl hr).trans_le (Finset.single_le_sum
    (fun l _ => mul_nonneg (pow_entry_nonnegative P hP m i l) (pow_entry_nonnegative P hP n l k))
    (Finset.mem_univ j))

/-- On a finite irreducible nonnegative matrix, aperiodicity of one state forces all
sufficiently large powers to be strictly positive entrywise. -/
theorem eventually_positive_pow {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (hirr : ∀ i j, ∃ n : ℕ, 1 ≤ n ∧ 0 < (P ^ n) i j)
    (a : S) (hperiod : Nat.setGcd {n : ℕ | 1 ≤ n ∧ 0 < (P ^ n) a a} = 1) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i j, 0 < (P ^ n) i j := by
  let returns : AddSubmonoid ℕ :=
    { carrier := {n : ℕ | 0 < (P ^ n) a a}
      zero_mem' := by simp
      add_mem' := fun hx hy => pow_entry_positive_add hP hx hy }
  let s : Set ℕ := {n : ℕ | 1 ≤ n ∧ 0 < (P ^ n) a a}
  have hclosure : AddSubmonoid.closure s ≤ returns :=
    AddSubmonoid.closure_le.mpr fun _ hn => hn.2
  obtain ⟨N₀, hN₀⟩ := Nat.exists_mem_closure_of_ge s
  have hreturn (n : ℕ) (hn : N₀ ≤ n) : 0 < (P ^ n) a a :=
    hclosure (hN₀ n hn (by rw [show Nat.setGcd s = 1 from hperiod]; exact one_dvd n))
  choose len hlen₁ hlen₂ using hirr
  let lMax := Finset.univ.sup fun i => len i a
  let rMax := Finset.univ.sup fun j => len a j
  refine ⟨lMax + N₀ + rMax, ?_⟩
  intro n hn i j
  have hl : len i a ≤ lMax := Finset.le_sup (f := fun i => len i a) (Finset.mem_univ i)
  have hr : len a j ≤ rMax := Finset.le_sup (f := fun j => len a j) (Finset.mem_univ j)
  let p := n - (len i a + len a j)
  have hp : N₀ ≤ p := by dsimp [p]; omega
  have hsplit : n = len i a + p + len a j := by dsimp [p]; omega
  rw [hsplit]
  exact pow_entry_positive_add hP (pow_entry_positive_add hP (hlen₂ i a) (hreturn p hp)) (hlen₂ a j)

/-- Half lazification preserves fixed distributions and creates immediate return times. -/
noncomputable def lazyMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) : Matrix S S ℝ := (1 / 2 : ℝ) • (P + 1)

theorem lazyMatrix_nonnegative {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : ∀ i j, 0 ≤ P i j) : ∀ i j, 0 ≤ lazyMatrix P i j := by
  intro i j
  simp only [lazyMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.one_apply]
  split_ifs <;> linarith [hP i j]

theorem lazyMatrix_row_sum {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : ∀ i, ∑ j, P i j = 1) (i : S) : ∑ j, lazyMatrix P i j = 1 := by
  simp only [lazyMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hP i]
  norm_num [Matrix.one_apply]

theorem lazyMatrix_stationary_iff {S : Type*} [Fintype S] [DecidableEq S]
    (P : Matrix S S ℝ) (v : S → ℝ) :
    Matrix.vecMul v (lazyMatrix P) = v ↔ Matrix.vecMul v P = v := by
  rw [lazyMatrix, Matrix.vecMul_smul, Matrix.vecMul_add, Matrix.vecMul_one]
  constructor
  · intro h
    funext j
    have hj := congrFun h j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hj
    linarith
  · intro h
    rw [h]
    funext j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring

theorem lazyMatrix_eventually_positive_pow {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    (P : Matrix S S ℝ) (hP : ∀ i j, 0 ≤ P i j)
    (hirr : ∀ i j, ∃ n : ℕ, 1 ≤ n ∧ 0 < (P ^ n) i j) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i j, 0 < (lazyMatrix P ^ n) i j := by
  classical
  let Q := lazyMatrix P
  have hQ : ∀ i j, 0 ≤ Q i j := lazyMatrix_nonnegative hP
  have hentry (i j : S) : (1 / 2 : ℝ) * P i j ≤ Q i j := by
    simp only [Q, lazyMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.one_apply]
    split_ifs <;> linarith
  have hpows (n : ℕ) : ∀ i j, (1 / 2 : ℝ) ^ n * (P ^ n) i j ≤ (Q ^ n) i j := by
    induction n with
    | zero => simp
    | succ n ih =>
        intro i j
        simp only [pow_succ, Matrix.mul_apply, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro l _
        calc
          (1 / 2 : ℝ) ^ n * (1 / 2) * ((P ^ n) i l * P l j) =
              ((1 / 2 : ℝ) ^ n * (P ^ n) i l) * ((1 / 2 : ℝ) * P l j) := by ring
          _ ≤ (Q ^ n) i l * Q l j := mul_le_mul (ih i l) (hentry l j)
            (mul_nonneg (by positivity) (hP l j)) (pow_entry_nonnegative Q hQ n i l)
  have hirrQ (i j : S) : ∃ n : ℕ, 1 ≤ n ∧ 0 < (Q ^ n) i j := by
    obtain ⟨n, hn, hp⟩ := hirr i j
    exact ⟨n, hn, (mul_pos (by positivity : 0 < (1 / 2 : ℝ) ^ n) hp).trans_le (hpows n i j)⟩
  let a : S := Classical.choice inferInstance
  have ha : Q a a > 0 := by
    simp only [Q, lazyMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.one_apply_eq]
    linarith [hP a a]
  have hp : Nat.setGcd {n : ℕ | 1 ≤ n ∧ 0 < (Q ^ n) a a} = 1 := by
    apply Nat.dvd_one.mp
    apply Nat.setGcd_dvd_of_mem
    show 1 ≤ 1 ∧ 0 < (Q ^ (1 : ℕ)) a a
    simpa using ha
  exact eventually_positive_pow Q hQ hirrQ a hp

/-- A stationary law attracts every row of powers once one power is strictly positive. -/
theorem finite_stochastic_matrix_power_tendsto_of_positive_power
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (P : Matrix S S ℝ)
    (hP₀ : ∀ i j, 0 ≤ P i j) (hP₁ : ∀ i, ∑ j, P i j = 1)
    (π : S → ℝ) (hπsum : ∑ i, π i = 1)
    (hπstationary : ∀ j, ∑ i, π i * P i j = π j)
    (N : ℕ) (hN : ∀ i j, 0 < (P ^ N) i j) (i j : S) :
    Tendsto (fun n => (P ^ n) i j) atTop (nhds (π j)) := by
  classical
  have hPmem : P ∈ Matrix.rowStochastic ℝ S :=
    (Matrix.mem_rowStochastic_iff_sum).2 ⟨hP₀, hP₁⟩
  have hpowmem (n : ℕ) : P ^ n ∈ Matrix.rowStochastic ℝ S :=
    (Matrix.rowStochastic ℝ S).pow_mem hPmem n
  have hpowrow (n : ℕ) (k : S) : ∑ l, (P ^ n) k l = 1 :=
    (Matrix.mem_rowStochastic_iff_sum.mp (hpowmem n)).2 k
  have hπvec : Matrix.vecMul π P = π := by
    funext k
    simpa only [Matrix.vecMul_apply_eq_sum] using hπstationary k
  have hπpow : ∀ n : ℕ, Matrix.vecMul π (P ^ n) = π := by
    intro n
    induction n with
    | zero => rw [pow_zero, Matrix.vecMul_one]
    | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπvec]
  have hπPower (n : ℕ) (k : S) : ∑ l, π l * (P ^ n) l k = π k := by
    simpa only [Matrix.vecMul_apply_eq_sum] using congrFun (hπpow n) k
  let v : ℕ → S → ℝ := fun n k => (P ^ n) i k
  have hmass (n : ℕ) : ∑ k, v n k = 1 := by
    dsimp [v]
    exact hpowrow n i
  have hblock (n m : ℕ) (k : S) :
      v (n + m) k = ∑ l, v n l * (P ^ m) l k := by
    dsimp [v]
    rw [pow_add, Matrix.mul_apply]
  have hdiffBlock (n m : ℕ) (k : S) :
      ∑ l, (v n l - π l) * (P ^ m) l k = v (n + m) k - π k := by
    calc
      ∑ l, (v n l - π l) * (P ^ m) l k =
          ∑ l, (v n l * (P ^ m) l k - π l * (P ^ m) l k) := by
        apply Finset.sum_congr rfl
        intro l hl
        ring
      _ = (∑ l, v n l * (P ^ m) l k) - (∑ l, π l * (P ^ m) l k) := by
        rw [Finset.sum_sub_distrib]
      _ = v (n + m) k - π k := by rw [hπPower m k, ← hblock n m k]
  have hmassDiff (n : ℕ) : ∑ k, (v n k - π k) = 0 := by
    rw [Finset.sum_sub_distrib, hmass n, hπsum]
    norm_num
  let d : ℕ → ℝ := fun n => ∑ k, |v n k - π k|
  have hBrow (k : S) : ∑ l, (P ^ N) k l = 1 := hpowrow N k
  obtain ⟨ε, hε, hsmall, hfloor⟩ := positive_stochastic_entry_floor
    (P ^ N) hN hBrow
  let c : ℝ := 1 - (Fintype.card S : ℝ) * ε
  let zero : S → ℝ := fun _ => 0
  have hzeroMass : ∑ k, zero k = 0 := by simp [zero]
  have hpack₀ := positive_stochastic_contract_l1 (P ^ N) ε hε hsmall hfloor hBrow zero hzeroMass
  have hc_nonneg : 0 ≤ c := by simpa [c] using hpack₀.1
  have hc_lt : c < 1 := by simpa [c] using hpack₀.2.1
  have hcontractBlock (n : ℕ) : d (n + N) ≤ c * d n := by
    let x : S → ℝ := fun k => v n k - π k
    have hx : ∑ k, x k = 0 := by simpa [x] using hmassDiff n
    have hpack := positive_stochastic_contract_l1 (P ^ N) ε hε hsmall hfloor hBrow x hx
    simpa [d, x, c, hdiffBlock n N] using hpack.2.2
  have hnonexp (n : ℕ) : d (n + 1) ≤ d n := by
    let x : S → ℝ := fun k => v n k - π k
    have hdiffStep (k : S) : ∑ l, (v n l - π l) * P l k = v (n + 1) k - π k := by
      simpa only [pow_one] using hdiffBlock n 1 k
    have hpack := stochastic_l1_nonexpansive P hP₀ hP₁ x
    simpa [d, x, hdiffStep] using hpack
  have hmono (m n : ℕ) (hmn : m ≤ n) : d n ≤ d m := by
    induction hmn with
    | refl => exact le_rfl
    | step hmn ih => exact (hnonexp _).trans ih
  have hbound (k : ℕ) : d (k * N) ≤ c ^ k * d 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          d (Nat.succ k * N) = d (k * N + N) := by rw [Nat.succ_mul]
          _ ≤ c * d (k * N) := hcontractBlock (k * N)
          _ ≤ c * (c ^ k * d 0) := mul_le_mul_of_nonneg_left ih hc_nonneg
          _ = c ^ Nat.succ k * d 0 := by rw [pow_succ]; ring
  have hd_nonneg (n : ℕ) : 0 ≤ d n := by
    dsimp [d]
    exact Finset.sum_nonneg fun k hk => abs_nonneg _
  have hupper : Tendsto (fun k : ℕ => c ^ k * d 0) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt).mul_const (d 0)
  have hdist : Tendsto d atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hupper δ hδ
    refine ⟨K * N, fun n hn => ?_⟩
    have hle : d n ≤ c ^ K * d 0 := (hmono (K * N) n hn).trans (hbound K)
    have hKdist : dist (c ^ K * d 0) (0 : ℝ) < δ := hK K le_rfl
    have hdist_le : dist (d n) (0 : ℝ) ≤ dist (c ^ K * d 0) 0 := by
      calc
        dist (d n) 0 = d n := by rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nonneg n)]
        _ ≤ c ^ K * d 0 := hle
        _ = dist (c ^ K * d 0) 0 := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hc_nonneg K) (hd_nonneg 0))]
    exact hdist_le.trans_lt hKdist
  have hcoord (n : ℕ) : |v n j - π j| ≤ d n := by
    dsimp [d]
    exact Finset.single_le_sum (f := fun k : S => |v n k - π k|)
      (fun k hk => abs_nonneg (v n k - π k)) (Finset.mem_univ j)
  have hlimit : Tendsto (fun n : ℕ => v n j) atTop (nhds (π j)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hdist δ hδ
    refine ⟨K, fun n hn => ?_⟩
    have hdist_le : dist (v n j) (π j) ≤ dist (d n) 0 := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nonneg n)] using hcoord n
    exact hdist_le.trans_lt (hK n hn)
  simpa [v] using hlimit

private theorem finite_transition_kernel_row_sum {S : Type*} [Fintype S]
    (P : S → S → ℝ) (hP : IsTransitionKernel P) : ∀ i, ∑ j, P i j = 1 := by
  intro i
  simpa only [tsum_fintype] using hP.2 i

private theorem matrix_pow_reachability_of_irreducible
    {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ)
    (hI : IsIrreducible P) : ∀ i j, ∃ n : ℕ, 1 ≤ n ∧ 0 < (P ^ n) i j := by
  intro i j
  obtain ⟨n, hn, hpos⟩ := hI.2 i j
  exact ⟨n, by omega, by simpa only [transitionPower_eq_matrix_pow P n i j] using hpos⟩

private theorem positiveReturnTimes_matrix_eq
    {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ) (i : S) :
    positiveReturnTimes P i = {n : ℕ | 1 ≤ n ∧ 0 < (P ^ n) i i} := by
  ext n
  simp only [positiveReturnTimes, Set.mem_ofPred_eq]
  have heq := transitionPower_eq_matrix_pow P n i i
  constructor
  · rintro ⟨hn, hpos⟩
    exact ⟨by omega, by simpa only [heq] using hpos⟩
  · rintro ⟨hn, hpos⟩
    exact ⟨by omega, by simpa only [heq] using hpos⟩

/-- Every finite irreducible stochastic matrix has a stationary probability vector. -/
theorem irreducible_stationary_exists
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (P : Matrix S S ℝ)
    (hI : IsIrreducible P) :
    ∃ π : S → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i) = 1 ∧ Matrix.vecMul π P = π := by
  have hrow := finite_transition_kernel_row_sum P hI.1
  exact stochastic_stationary_exists P (fun i j => (hI.1.1 i j).1) hrow

theorem irreducible_stationary_vector_pos
    {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ)
    (hI : IsIrreducible P) (π : S → ℝ) (hπnonneg : ∀ i, 0 ≤ π i)
    (hπsum : ∑ i, π i = 1) (hπvec : Matrix.vecMul π P = π) :
    ∀ j, 0 < π j := by
  have hπstationary (j : S) : ∑ i, π i * P i j = π j := by
    simpa only [Matrix.vecMul_apply_eq_sum] using congrFun hπvec j
  exact stationary_vector_pos_of_irreducible P (fun i j => (hI.1.1 i j).1)
    (matrix_pow_reachability_of_irreducible P hI) π hπnonneg hπsum hπstationary

/-- Irreducibility, without aperiodicity, gives uniqueness of the stationary probability vector. -/
theorem irreducible_stationary_unique
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (P : Matrix S S ℝ)
    (hI : IsIrreducible P) (π ρ : S → ℝ)
    (hπsum : ∑ i, π i = 1) (hρsum : ∑ i, ρ i = 1)
    (hπvec : Matrix.vecMul π P = π) (hρvec : Matrix.vecMul ρ P = ρ) : π = ρ := by
  have hP₀ : ∀ i j, 0 ≤ P i j := fun i j => (hI.1.1 i j).1
  have hrow := finite_transition_kernel_row_sum P hI.1
  have hirr := matrix_pow_reachability_of_irreducible P hI
  obtain ⟨N, hN⟩ := lazyMatrix_eventually_positive_pow P hP₀ hirr
  let Q := lazyMatrix P
  have hQ₀ : ∀ i j, 0 ≤ Q i j := lazyMatrix_nonnegative hP₀
  have hQrow : ∀ i, ∑ j, Q i j = 1 := fun i => lazyMatrix_row_sum hrow i
  have hQmem : Q ∈ Matrix.rowStochastic ℝ S :=
    (Matrix.mem_rowStochastic_iff_sum).2 ⟨hQ₀, hQrow⟩
  have hAmem : Q ^ N ∈ Matrix.rowStochastic ℝ S :=
    (Matrix.rowStochastic ℝ S).pow_mem hQmem N
  have hArow : ∀ i, ∑ j, (Q ^ N) i j = 1 :=
    fun i => (Matrix.mem_rowStochastic_iff_sum.mp hAmem).2 i
  have hApos : ∀ i j, 0 < (Q ^ N) i j := fun i j => hN N le_rfl i j
  have hπQ : Matrix.vecMul π Q = π := (lazyMatrix_stationary_iff P π).2 hπvec
  have hρQ : Matrix.vecMul ρ Q = ρ := (lazyMatrix_stationary_iff P ρ).2 hρvec
  have hπpow : ∀ n : ℕ, Matrix.vecMul π (Q ^ n) = π := by
    intro n
    induction n with
    | zero => rw [pow_zero, Matrix.vecMul_one]
    | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπQ]
  have hρpow : ∀ n : ℕ, Matrix.vecMul ρ (Q ^ n) = ρ := by
    intro n
    induction n with
    | zero => rw [pow_zero, Matrix.vecMul_one]
    | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hρQ]
  have hπA (j : S) : ∑ i, π i * (Q ^ N) i j = π j := by
    simpa only [Matrix.vecMul_apply_eq_sum] using congrFun (hπpow N) j
  have hρA (j : S) : ∑ i, ρ i * (Q ^ N) i j = ρ j := by
    simpa only [Matrix.vecMul_apply_eq_sum] using congrFun (hρpow N) j
  have hMass : ∑ i, π i = ∑ i, ρ i := by rw [hπsum, hρsum]
  exact strict_positive_stochastic_stationary_unique (Q ^ N) hApos hArow π ρ hMass hπA hρA

/-- The finite irreducible chain has a unique positive stationary distribution. -/
theorem finite_irreducible_stationary_law
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (P : Matrix S S ℝ)
    (hI : IsIrreducible P) :
    ∃! π : S → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i) = 1 ∧
      Matrix.vecMul π P = π ∧ ∀ i, 0 < π i := by
  obtain ⟨π, hπnonneg, hπsum, hπvec⟩ := irreducible_stationary_exists P hI
  have hπpos := irreducible_stationary_vector_pos P hI π hπnonneg hπsum hπvec
  refine ⟨π, ⟨hπnonneg, hπsum, hπvec, hπpos⟩, ?_⟩
  intro ρ hρ
  exact (irreducible_stationary_unique P hI π ρ hπsum hρ.2.1 hπvec hρ.2.2.1).symm

/-- Irreducibility gives a unique positive stationary law; aperiodicity additionally gives power convergence. -/
@[book_ref "ps-u2-thm-finite-chain-conv"]
theorem finite_irreducible_markov_chain_convergence
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] (P : Matrix S S ℝ)
    (hI : IsIrreducible P) :
    ∃ π : S → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i) = 1 ∧
      Matrix.vecMul π P = π ∧
      (∀ ρ : S → ℝ, (∀ i, 0 ≤ ρ i) → (∑ i, ρ i) = 1 →
        Matrix.vecMul ρ P = ρ → ρ = π) ∧
      (∀ i, 0 < π i) ∧
      (IsAperiodic P → ∀ i j, Tendsto (fun n => (P ^ n) i j) atTop (nhds (π j))) := by
  obtain ⟨π, hπ, hπunique⟩ := finite_irreducible_stationary_law P hI
  have hconv : IsAperiodic P → ∀ i j, Tendsto (fun n => (P ^ n) i j) atTop (nhds (π j)) := by
    intro haper i j
    have hP₀ : ∀ i j, 0 ≤ P i j := fun i j => (hI.1.1 i j).1
    have hrow := finite_transition_kernel_row_sum P hI.1
    have hirr := matrix_pow_reachability_of_irreducible P hI
    let a : S := Classical.choice inferInstance
    have hperiod : Nat.setGcd {n : ℕ | 1 ≤ n ∧ 0 < (P ^ n) a a} = 1 := by
      rw [← positiveReturnTimes_matrix_eq P a]
      exact haper a
    obtain ⟨N, hN⟩ := eventually_positive_pow P hP₀ hirr a hperiod
    have hNpos : ∀ i j, 0 < (P ^ N) i j := fun i j => hN N le_rfl i j
    have hπstationary (j : S) : ∑ i, π i * P i j = π j := by
      simpa only [Matrix.vecMul_apply_eq_sum] using congrFun hπ.2.2.1 j
    exact finite_stochastic_matrix_power_tendsto_of_positive_power P hP₀ hrow
      π hπ.2.1 hπstationary N hNpos i j
  refine ⟨π, hπ.1, hπ.2.1, hπ.2.2.1, ?_, hπ.2.2.2, hconv⟩
  intro ρ _hρnonneg hρsum hρvec
  exact (irreducible_stationary_unique P hI π ρ hπ.2.1 hρsum hπ.2.2.1 hρvec).symm

/-- An adapted integrable process whose next-step conditional expectation equals its current value. -/
@[book_ref "ps-u2-def-martingale"]
def IsMartingale {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → ℝ) : Prop :=
  (∀ n, F n ≤ mΩ) ∧ IsAdapted F X ∧ (∀ n, Integrable (X n) μ) ∧
    ∀ n, MeasureTheory.condExp (F n) μ (X (n + 1)) =ᵐ[μ] X n

/-- A supermartingale replaces the martingale equality by a conditional inequality. -/
@[book_ref "ps-u2-def-martingale"]
def IsSupermartingale {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → ℝ) : Prop :=
  (∀ n, F n ≤ mΩ) ∧ IsAdapted F X ∧ (∀ n, Integrable (X n) μ) ∧
    ∀ n, MeasureTheory.condExp (F n) μ (X (n + 1)) ≤ᵐ[μ] X n

/-- A submartingale replaces the martingale equality by a conditional reverse inequality. -/
@[book_ref "ps-u2-def-martingale"]
def IsSubmartingale {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → ℝ) : Prop :=
  (∀ n, F n ≤ mΩ) ∧ IsAdapted F X ∧ (∀ n, Integrable (X n) μ) ∧
    ∀ n, X n ≤ᵐ[μ] MeasureTheory.condExp (F n) μ (X (n + 1))

/-- A discrete stopping time taking values in the natural numbers or infinity is decided by the filtration at every finite time. -/
@[book_ref "ps-u2-def-martingale"]
def IsDiscreteStoppingTime {Ω : Type*} [MeasurableSpace Ω]
    (F : ℕ → MeasurableSpace Ω) (τ : Ω → WithTop ℕ) : Prop :=
  ∀ n, MeasurableSet[F n] {ω | τ ω ≤ n}

/-- A family of integrable random variables is uniformly integrable when its tail expectations vanish uniformly. -/
@[book_ref "ps-u2-def-ui"]
def IsUniformlyIntegrable {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : ι → Ω → ℝ) : Prop :=
  (∀ i, Integrable (Y i) μ) ∧
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ i,
    ∫ ω, |Y i ω| * (if K < |Y i ω| then (1 : ℝ) else 0) ∂μ < ε





/-- Exercise: the uniform law is stationary and the one-step probability from state zero to state one is 1/4. -/
@[book_ref "ps-u2-exer-stationary"]
theorem stationaryExercise :
    (∀ j : Fin 2, ∑ i : Fin 2, twoStateStationary i * twoStateTransition i j = twoStateStationary j) ∧
      twoStateTransition 0 1 = 1 / 4 := by
  constructor
  · exact twoStateTransition_stationary
  · norm_num [twoStateTransition]

/-- The generator specified in the chapter's stationary-law exercise. -/
@[book_ref "ps-u2-exer-generator"]
def exerciseGenerator (i j : Fin 2) : ℚ :=
  if i = 0 then if j = 0 then -3 else 3 else if j = 0 then 2 else -2

/-- The normalized stationary vector solving π Q = 0 in the generator exercise. -/
@[book_ref "ps-u2-exer-generator"]
def exerciseGeneratorStationary (i : Fin 2) : ℚ :=
  if i = 0 then 2 / 5 else 3 / 5

/-- The vector (2/5, 3/5) is normalized and stationary for the exercise generator. -/
@[book_ref "ps-u2-exer-generator"]
theorem exerciseGenerator_stationary :
    (∀ j : Fin 2, ∑ i : Fin 2, exerciseGeneratorStationary i * exerciseGenerator i j = 0) ∧
      ∑ i : Fin 2, exerciseGeneratorStationary i = 1 := by
  constructor
  · intro j
    fin_cases j <;> norm_num [exerciseGeneratorStationary, exerciseGenerator]
  · norm_num [exerciseGeneratorStationary]

/-- An integer-valued process with nondecreasing sample paths. -/
structure CountingProcess (Ω : Type*) where
  value : NNReal → Ω → ℕ
  monotone : ∀ ω, Monotone (fun t => value t ω)

/-- A rate-`rate` Poisson counting process: its initial value is zero, its increments on every
finite collection of disjoint consecutive intervals are mutually independent, and each increment
has the Poisson law with parameter equal to rate times interval length. -/
@[book_ref "ps-u2-def-poisson"]
def IsPoissonProcess {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : CountingProcess Ω) (rate : NNReal) : Prop :=
  0 < rate ∧
    (∀ ω, N.value 0 ω = 0) ∧
    (∀ (m : ℕ), 1 ≤ m → ∀ t : Fin (m + 1) → NNReal,
      (∀ i j, i.val < j.val → t i < t j) →
      ProbabilityTheory.iIndepFun
        (fun i : Fin m => fun ω =>
          N.value (t i.succ) ω - N.value (t i.castSucc) ω) P) ∧
    ∀ s t, s < t →
      ProbabilityTheory.HasLaw
        (fun ω => N.value t ω - N.value s ω)
        (ProbabilityTheory.poissonMeasure (rate * (t - s))) P

/-- A Brownian motion relative to `F`: it starts at zero, has continuous paths, is adapted, and
has independent centered Gaussian increments of variance equal to elapsed time. -/

@[book_ref "ps-u2-def-brownian"]
structure BrownianMotion {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω) (W : NNReal → Ω → ℝ) : Prop where
  filtration_le : ∀ t, F t ≤ mΩ
  filtration_mono : ∀ s t, s ≤ t → F s ≤ F t
  starts_zero : ∀ ω, W 0 ω = 0
  adapted : ∀ t, Measurable[F t] (W t)
  continuous_paths : ∀ ω, Continuous (W · ω)
  independent_increment : ∀ s t, s < t →
    ProbabilityTheory.Indep (F s)
      (MeasurableSpace.comap (fun ω : Ω => W t ω - W s ω) inferInstance) P
  increment_law : ∀ s t, s < t →
    ProbabilityTheory.HasLaw (fun ω => W t ω - W s ω)
      (ProbabilityTheory.gaussianReal 0 (t - s)) P

/-- The count at a positive time has the corresponding Poisson distribution. -/
theorem IsPoissonProcess.hasLaw_count {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : CountingProcess Ω} {rate : NNReal}
    (h : IsPoissonProcess P N rate) {t : NNReal} (ht : 0 < t) :
    ProbabilityTheory.HasLaw (N.value t)
      (ProbabilityTheory.poissonMeasure (rate * t)) P := by
  rcases h with ⟨_, hzero, _, hincrement⟩
  have hLaw : ProbabilityTheory.HasLaw
      (fun ω => N.value t ω - N.value 0 ω)
      (ProbabilityTheory.poissonMeasure (rate * t)) P := by
    simpa using hincrement 0 t ht
  refine hLaw.congr ?_
  filter_upwards [] with ω
  simp [hzero ω]

/-- The first time a counting process reaches level `k`, represented in `ℝ≥0∞` so that no
arrival is `∞`. -/
noncomputable def poissonArrivalTime {Ω : Type*} (N : CountingProcess Ω) (k : ℕ) (ω : Ω) : ENNReal :=
  sInf ((fun t : NNReal => (t : ENNReal)) '' {t | k ≤ N.value t ω})

/-- The sublevel event for a first arrival is exactly the condition that the process has reached
the level at every strictly later time. -/
theorem poissonArrivalTime_le_iff_future {Ω : Type*} (N : CountingProcess Ω)
    (k : ℕ) (ω : Ω) (t : NNReal) :
    poissonArrivalTime N k ω ≤ (t : ENNReal) ↔
      ∀ u, t < u → k ≤ N.value u ω := by
  classical
  rw [poissonArrivalTime, sInf_le_iff_forall_lt]
  constructor
  · intro h u htu
    obtain ⟨v, hv, hvu⟩ := h (u : ENNReal) (ENNReal.coe_lt_coe.mpr htu)
    rcases hv with ⟨s, hs, rfl⟩
    have hsu : s < u := ENNReal.coe_lt_coe.mp hvu
    change k ≤ N.value s ω at hs
    exact hs.trans (N.monotone ω hsu.le)
  · intro h b htb
    by_cases hb : b = ⊤
    · subst b
      have ht1 : t < t + 1 := lt_add_of_pos_right _ (by norm_num)
      refine ⟨t + 1, ⟨t + 1, h (t + 1) ht1, rfl⟩, ENNReal.coe_lt_top⟩
    · obtain ⟨b', hb'⟩ := WithTop.ne_top_iff_exists.mp hb
      have htb'' : (t : ENNReal) < (b' : ENNReal) := by
        rw [← hb'] at htb
        exact htb
      have htb' : t < b' := ENNReal.coe_lt_coe.mp htb''
      obtain ⟨u, htu, hub⟩ := exists_between htb'
      refine ⟨u, ⟨u, h u htu, rfl⟩, ?_⟩
      rw [← hb']
      exact ENNReal.coe_lt_coe.mpr hub

open Filter
open TopologicalSpace
open scoped Topology

/-- A countable right-hand approximation of the first-arrival sublevel event. -/
theorem poissonArrivalTime_le_iff_count_seq {Ω : Type*} (N : CountingProcess Ω)
    (k : ℕ) (ω : Ω) (t : NNReal) :
    poissonArrivalTime N k ω ≤ (t : ENNReal) ↔
      ∀ n : ℕ, k ≤ N.value (t + (1 : NNReal) / ((n : NNReal) + 1)) ω := by
  rw [poissonArrivalTime_le_iff_future]
  constructor
  · intro h n
    apply h
    exact lt_add_of_pos_right _ (by positivity)
  · intro h u htu
    have heps : Tendsto (fun n : ℕ => (1 : NNReal) / ((n : NNReal) + 1))
        Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := NNReal)
    have hseq : Tendsto (fun n : ℕ => t + (1 : NNReal) / ((n : NNReal) + 1))
        Filter.atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds.add heps)
    have hEvent : ∀ᶠ n : ℕ in Filter.atTop,
        t + (1 : NNReal) / ((n : NNReal) + 1) < u :=
      hseq.eventually (Iio_mem_nhds htu)
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 hEvent
    exact (h n).trans (N.monotone ω (hn n le_rfl).le)
namespace GammaArrivalFoundation
private noncomputable def erlangPrimitive (k : ℕ) (r x : ℝ) : ℝ :=
  1 - Real.exp ((-r) * x) * ∑ j ∈ Finset.range k, (r * x) ^ j / ((Nat.factorial j : ℕ) : ℝ)
private theorem erlangPrimitive_hasDerivAt (n : ℕ) (r x : ℝ) :
    HasDerivAt (erlangPrimitive (n + 1) r)
      (r ^ (n + 1) * x ^ n * Real.exp ((-r) * x) / ((Nat.factorial n : ℕ) : ℝ)) x := by
  induction n with
  | zero =>
      have hlin : HasDerivAt (fun y : ℝ => (-r) * y) (-r) x := by
        simpa using (hasDerivAt_id x).const_mul (-r)
      have hexp : HasDerivAt (fun y : ℝ => Real.exp ((-r) * y))
          ((-r) * Real.exp ((-r) * x)) x := by
        convert (Real.hasDerivAt_exp ((-r) * x)).comp x hlin using 1
        · funext y
          congr 1
        · ring
      have hfun : (fun y : ℝ => erlangPrimitive 1 r y) = fun y => 1 - Real.exp ((-r) * y) := by
        funext y
        simp [erlangPrimitive]
      change HasDerivAt (fun y : ℝ => erlangPrimitive (0 + 1) r y) _ x
      rw [hfun]
      convert (hasDerivAt_const x (1 : ℝ)).sub hexp using 1
      norm_num [Nat.factorial]
  | succ n ih =>
      have hlin : HasDerivAt (fun y : ℝ => (-r) * y) (-r) x := by
        simpa using (hasDerivAt_id x).const_mul (-r)
      have hexp : HasDerivAt (fun y : ℝ => Real.exp ((-r) * y))
          ((-r) * Real.exp ((-r) * x)) x := by
        convert (Real.hasDerivAt_exp ((-r) * x)).comp x hlin using 1
        · funext y
          congr 1
        · ring
      have hlinr : HasDerivAt (fun y : ℝ => r * y) r x := by
        simpa using (hasDerivAt_id x).const_mul r
      have hpow : HasDerivAt (fun y : ℝ => (r * y) ^ (n + 1))
          ((n + 1 : ℕ) * (r * x) ^ ((n + 1) - 1) * r) x := hlinr.pow (n + 1)
      have hterm : HasDerivAt (fun y : ℝ => (r * y) ^ (n + 1) / ((Nat.factorial (n + 1) : ℕ) : ℝ))
          (((n + 1 : ℕ) * (r * x) ^ ((n + 1) - 1) * r) / ((Nat.factorial (n + 1) : ℕ) : ℝ)) x :=
        hpow.div_const _
      have hprod := hexp.mul hterm
      have hfun : (fun y : ℝ => erlangPrimitive (n + 2) r y) =
          fun y => erlangPrimitive (n + 1) r y - Real.exp ((-r) * y) *
            ((r * y) ^ (n + 1) / ((Nat.factorial (n + 1) : ℕ) : ℝ)) := by
        funext y
        simp [erlangPrimitive, Finset.sum_range_succ]
        ring
      change HasDerivAt (fun y : ℝ => erlangPrimitive (n + 2) r y) _ x
      rw [hfun]
      have hnew := ih.sub hprod
      have hcoef :
          r ^ (n + 1) * x ^ n * Real.exp ((-r) * x) / ((Nat.factorial n : ℕ) : ℝ) -
            (((-r) * Real.exp ((-r) * x)) * ((r * x) ^ (n + 1) / ((Nat.factorial (n + 1) : ℕ) : ℝ)) +
              Real.exp ((-r) * x) * (((n + 1 : ℕ) * (r * x) ^ ((n + 1) - 1) * r) / ((Nat.factorial (n + 1) : ℕ) : ℝ))) =
          r ^ (n + 2) * x ^ (n + 1) * Real.exp ((-r) * x) / ((Nat.factorial (n + 1) : ℕ) : ℝ) := by
        simp only [Nat.add_sub_cancel, Nat.cast_succ]
        rw [Nat.factorial_succ]
        push_cast
        field_simp [Nat.factorial_ne_zero]
        ring
      convert hnew using 1
      rw [hcoef]
private lemma gammaPDFReal_nat_succ (n : ℕ) (r x : ℝ) (hr : 0 < r) (hx : 0 ≤ x) :
    ProbabilityTheory.gammaPDFReal ((n + 1 : ℕ) : ℝ) r x =
      r ^ (n + 1) * x ^ n * Real.exp ((-r) * x) / ((Nat.factorial n : ℕ) : ℝ) := by
  have hrpow : r ^ ((n + 1 : ℕ) : ℝ) = r ^ (n + 1) := by
    rw [Nat.cast_succ, Real.rpow_add hr, Real.rpow_one, Real.rpow_natCast]
    rw [pow_succ]
  have hxpow : x ^ (((n + 1 : ℕ) : ℝ) - 1) = x ^ n := by
    rw [Nat.cast_succ]
    rw [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring]
    exact Real.rpow_natCast x n
  have hGamma : Real.Gamma ((n + 1 : ℕ) : ℝ) = (Nat.factorial n : ℝ) := by
    simpa only [Nat.cast_succ] using Real.Gamma_nat_eq_factorial n
  simp only [ProbabilityTheory.gammaPDFReal, if_pos hx]
  rw [hrpow, hxpow, hGamma]
  simp only [neg_mul]
  field_simp [Nat.factorial_ne_zero] <;> ring
private theorem erlang_cdf (n : ℕ) {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure ((n + 1 : ℕ) : ℝ) r) t = erlangPrimitive (n + 1) r t := by
  have hset : Set.Iic t = Set.Icc (0 : ℝ) t ∪ Set.Iio 0 := by
    ext x
    simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc, Set.mem_Iio]
    constructor
    · intro h
      by_cases h0 : 0 ≤ x
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr (lt_of_not_ge h0)
    · rintro (⟨_, hxt⟩ | hx0)
      · exact hxt
      · exact le_trans hx0.le ht
  calc
    ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure ((n + 1 : ℕ) : ℝ) r) t =
        ∫ x in Set.Iic t, ProbabilityTheory.gammaPDFReal ((n + 1 : ℕ) : ℝ) r x :=
      ProbabilityTheory.cdf_gammaMeasure_eq_integral (by positivity) hr t
    _ = ∫ x in Set.Icc (0 : ℝ) t, ProbabilityTheory.gammaPDFReal ((n + 1 : ℕ) : ℝ) r x := by
      rw [hset]
      apply integral_union_eq_left_of_forall measurableSet_Iio
      intro x hx
      have hxneg : x < 0 := hx
      simp [ProbabilityTheory.gammaPDFReal, hxneg]
    _ = ∫ x in (0 : ℝ)..t, ProbabilityTheory.gammaPDFReal ((n + 1 : ℕ) : ℝ) r x := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
    _ = erlangPrimitive (n + 1) r t := by
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
          HasDerivAt (erlangPrimitive (n + 1) r)
            (ProbabilityTheory.gammaPDFReal ((n + 1 : ℕ) : ℝ) r x) x := by
        intro x hx
        have hx' : x ∈ Set.Icc (0 : ℝ) t := by simpa [uIcc_of_le ht] using hx
        have hbase := erlangPrimitive_hasDerivAt n r x
        convert hbase using 1
        rw [gammaPDFReal_nat_succ n r x hr hx'.1]
      have hcontPoly : ContinuousOn (fun x : ℝ =>
          r ^ (n + 1) * x ^ n * Real.exp ((-r) * x) / ((Nat.factorial n : ℕ) : ℝ))
          (uIcc (0 : ℝ) t) := by fun_prop
      have hcont : ContinuousOn (ProbabilityTheory.gammaPDFReal ((n + 1 : ℕ) : ℝ) r)
          (uIcc (0 : ℝ) t) := by
        apply hcontPoly.congr
        intro x hx
        have hx' : x ∈ Set.Icc (0 : ℝ) t := by simpa [uIcc_of_le ht] using hx
        exact gammaPDFReal_nat_succ n r x hr hx'.1
      have hint : IntervalIntegrable (ProbabilityTheory.gammaPDFReal ((n + 1 : ℕ) : ℝ) r) volume 0 t :=
        hcont.intervalIntegrable
      have hsum : ∀ m : ℕ,
          (∑ j ∈ Finset.range m, (0 : ℝ) ^ j / ((Nat.factorial j : ℕ) : ℝ)) =
            if m = 0 then 0 else 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_range_succ]
            by_cases hm : m = 0
            · subst m
              simp [ih]
            · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
              simp [ih, hm, hmpos]
      have hzero : erlangPrimitive (n + 1) r 0 = 0 := by
        simp [erlangPrimitive, hsum (n + 1)]
      calc
        ∫ x in (0 : ℝ)..t, ProbabilityTheory.gammaPDFReal ((n + 1 : ℕ) : ℝ) r x =
            erlangPrimitive (n + 1) r t - erlangPrimitive (n + 1) r 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
        _ = erlangPrimitive (n + 1) r t := by rw [hzero, sub_zero]
end GammaArrivalFoundation
private theorem poissonMeasure_ge_real (r : NNReal) (k : ℕ) :
    (ProbabilityTheory.poissonMeasure r).real {m : ℕ | k ≤ m} =
      1 - ∑ j ∈ Finset.range k,
        Real.exp (-(r : ℝ)) * (r : ℝ) ^ j / (Nat.factorial j : ℝ) := by
  classical
  have hlowerSet : {m : ℕ | m < k} = (Finset.range k : Set ℕ) := by
    ext m
    simp
  have hlower :
      (ProbabilityTheory.poissonMeasure r).real {m : ℕ | m < k} =
        ∑ j ∈ Finset.range k,
          Real.exp (-(r : ℝ)) * (r : ℝ) ^ j / (Nat.factorial j : ℝ) := by
    rw [hlowerSet, ← MeasureTheory.sum_measureReal_singleton
      (μ := ProbabilityTheory.poissonMeasure r) (s := Finset.range k)]
    simp [ProbabilityTheory.poissonMeasure_real_singleton]
  have hcomp := MeasureTheory.measureReal_add_measureReal_compl
      (μ := ProbabilityTheory.poissonMeasure r)
      (s := {m : ℕ | k ≤ m}) (by measurability)
  have htail :
      (ProbabilityTheory.poissonMeasure r).real {m : ℕ | k ≤ m} +
        (ProbabilityTheory.poissonMeasure r).real {m : ℕ | m < k} = 1 := by
    simpa [Set.compl_setOf, not_le] using hcomp
  rw [hlower] at htail
  linarith
private theorem poissonMeasure_lt_real (r : NNReal) (k : ℕ) :
    (ProbabilityTheory.poissonMeasure r).real {m : ℕ | m < k} =
      ∑ j ∈ Finset.range k,
        Real.exp (-(r : ℝ)) * (r : ℝ) ^ j / (Nat.factorial j : ℝ) := by
  have hcomp := MeasureTheory.measureReal_add_measureReal_compl
      (μ := ProbabilityTheory.poissonMeasure r)
      (s := {m : ℕ | k ≤ m}) (by measurability)
  have htail :
      (ProbabilityTheory.poissonMeasure r).real {m : ℕ | k ≤ m} +
        (ProbabilityTheory.poissonMeasure r).real {m : ℕ | m < k} = 1 := by
    simpa [Set.compl_setOf, not_le] using hcomp
  rw [poissonMeasure_ge_real] at htail
  linarith
private theorem poissonLowerTailSeries_tendsto_zero (k : ℕ) (r : ℝ) (hr : 0 < r) :
    Tendsto (fun n : ℕ =>
      ∑ j ∈ Finset.range k,
        Real.exp (-(r * ((n : ℝ) + 1))) *
          (r * ((n : ℝ) + 1)) ^ j / (Nat.factorial j : ℝ))
      atTop (𝓝 0) := by
  have hNat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hparam : Tendsto (fun n : ℕ => r * ((n : ℝ) + 1)) atTop atTop :=
    hNat.const_mul_atTop hr
  have hterm (j : ℕ) :
      Tendsto (fun n : ℕ =>
        Real.exp (-(r * ((n : ℝ) + 1))) *
          (r * ((n : ℝ) + 1)) ^ j / (Nat.factorial j : ℝ)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ =>
        (r * ((n : ℝ) + 1)) ^ j * Real.exp (-(r * ((n : ℝ) + 1)))) atTop (𝓝 0) :=
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp hparam
    have hdiv := hpow.div_const (Nat.factorial j : ℝ)
    have hEq :
        (fun n : ℕ => (r * ((n : ℝ) + 1)) ^ j *
          Real.exp (-(r * ((n : ℝ) + 1))) / (Nat.factorial j : ℝ)) =ᶠ[atTop]
        (fun n : ℕ => Real.exp (-(r * ((n : ℝ) + 1))) *
          (r * ((n : ℝ) + 1)) ^ j / (Nat.factorial j : ℝ)) := by
      filter_upwards with n
      ring
    simpa using Tendsto.congr' hEq hdiv
  have hsum :
      Tendsto (fun n : ℕ =>
        ∑ j ∈ Finset.range k,
          Real.exp (-(r * ((n : ℝ) + 1))) *
            (r * ((n : ℝ) + 1)) ^ j / (Nat.factorial j : ℝ))
        atTop (𝓝 (∑ j ∈ Finset.range k, (0 : ℝ))) :=
    tendsto_finsetSum (Finset.range k) (fun j hj => hterm j)
  simpa using hsum

private theorem poissonArrivalTime_finite_ae
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : CountingProcess Ω} {rate : NNReal} (h : IsPoissonProcess P N rate)
    (k : ℕ) : ∀ᵐ ω ∂P, poissonArrivalTime N k ω ≠ (⊤ : ENNReal) := by
  have hrate : 0 < (rate : ℝ) := by exact_mod_cast h.1
  let time : ℕ → NNReal := fun n => ((n + 1 : ℕ) : NNReal)
  let events : ℕ → Set Ω := fun n => {ω | N.value (time n) ω < k}
  let param : ℕ → ℝ := fun n => (rate : ℝ) * (time n : ℝ)
  have hprob (n : ℕ) :
      P.real (events n) =
        ∑ j ∈ Finset.range k,
          Real.exp (-(param n)) * (param n) ^ j / (Nat.factorial j : ℝ) := by
    have htime_pos : 0 < time n := by
      change 0 < ((n + 1 : ℕ) : NNReal)
      positivity
    have hcount := h.hasLaw_count htime_pos
    calc
      P.real (events n) =
          (ProbabilityTheory.poissonMeasure (rate * time n)).real {m : ℕ | m < k} := by
        simpa [events] using hcount.measureReal_eq
          (p := fun m : ℕ => m < k) measurableSet_Iio
      _ =
          ∑ j ∈ Finset.range k,
            Real.exp (-(param n)) * (param n) ^ j / (Nat.factorial j : ℝ) := by
        rw [poissonMeasure_lt_real]
        simp [param, time, NNReal.coe_mul, Nat.cast_add]
  have hB_tendsto : Tendsto (fun n : ℕ => P.real (events n)) atTop (𝓝 0) := by
    refine Tendsto.congr' ?_ (poissonLowerTailSeries_tendsto_zero k (rate : ℝ) hrate)
    filter_upwards with n
    simpa [param, time, NNReal.coe_mul, Nat.cast_add] using (hprob n).symm
  let topEvent : Set Ω := {ω | poissonArrivalTime N k ω = (⊤ : ENNReal)}
  have hsubset (n : ℕ) : topEvent ⊆ events n := by
    intro ω hω
    by_contra hωevent
    have hhit : k ≤ N.value (time n) ω := Nat.le_of_not_gt hωevent
    have hτle : poissonArrivalTime N k ω ≤ (time n : ENNReal) := by
      rw [poissonArrivalTime]
      exact sInf_le ⟨time n, hhit, rfl⟩
    have hnot : ¬ (⊤ : ENNReal) ≤ (time n : ENNReal) :=
      not_le_of_gt (show (time n : ENNReal) < ⊤ from ENNReal.coe_lt_top)
    change poissonArrivalTime N k ω = (⊤ : ENNReal) at hω
    exact hnot (by simpa [hω] using hτle)
  have hA_le (n : ℕ) : P.real topEvent ≤ P.real (events n) :=
    MeasureTheory.measureReal_mono (hsubset n)
  have hA_le_zero : P.real topEvent ≤ 0 := by
    by_contra hnot
    have hpos : 0 < P.real topEvent := lt_of_not_ge hnot
    have heventually : ∀ᶠ n : ℕ in atTop, P.real (events n) < P.real topEvent :=
      hB_tendsto.eventually (Iio_mem_nhds hpos)
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 heventually
    exact (not_lt_of_ge (hA_le n)) (hn n le_rfl)
  have hA_zero : P.real topEvent = 0 :=
    le_antisymm hA_le_zero (MeasureTheory.measureReal_nonneg)
  have hA_measure_zero : P topEvent = 0 := by
    have htoReal : (P topEvent).toReal = 0 := by
      simpa [MeasureTheory.measureReal_def] using hA_zero
    rcases (ENNReal.toReal_eq_zero_iff (P topEvent)).mp htoReal with hzero | htop
    · exact hzero
    · exact False.elim ((measure_ne_top P topEvent) htop)
  rw [ae_iff]
  simpa [topEvent, not_ne_iff] using hA_measure_zero
private theorem poissonArrivalTime_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : CountingProcess Ω} {rate : NNReal} (h : IsPoissonProcess P N rate)
    (k : ℕ) : AEMeasurable (poissonArrivalTime N k) P := by
  apply ENNReal.aemeasurable_of_exist_almost_disjoint_supersets
  intro p q hpq
  obtain ⟨r, hpr, hrq⟩ := exists_between hpq
  have hrTop : r ≠ ⊤ := by
    intro hr
    subst r
    exact (not_lt_of_ge le_top) hrq
  obtain ⟨t, rfl⟩ := WithTop.ne_top_iff_exists.mp hrTop
  have ht0 : 0 < t := by
    exact ENNReal.coe_lt_coe.mp (lt_of_le_of_lt bot_le hpr)
  let s : Set Ω := {ω | k ≤ N.value t ω}
  let v : Set Ω := {ω | N.value t ω < k}
  have hcount := h.hasLaw_count ht0
  have hs : NullMeasurableSet s P := by
    change NullMeasurableSet ((N.value t) ⁻¹' Set.Ici k) P
    exact hcount.aemeasurable.nullMeasurableSet_preimage measurableSet_Ici
  have hv : NullMeasurableSet v P := by
    change NullMeasurableSet ((N.value t) ⁻¹' Set.Iio k) P
    exact hcount.aemeasurable.nullMeasurableSet_preimage measurableSet_Iio
  have hleft : {ω | poissonArrivalTime N k ω < p} ⊆ s := by
    intro ω hω
    by_contra hωs
    have hN : N.value t ω < k := Nat.lt_of_not_ge hωs
    have htLower : (t : ENNReal) ≤ poissonArrivalTime N k ω := by
      rw [poissonArrivalTime]
      apply le_sInf
      rintro b ⟨u, hu, rfl⟩
      change k ≤ N.value u ω at hu
      by_contra htu
      have hut : u < t := ENNReal.coe_lt_coe.mp (lt_of_not_ge htu)
      have hNu : N.value u ω ≤ N.value t ω := N.monotone ω hut.le
      exact (not_le_of_gt (lt_of_le_of_lt hNu hN)) hu
    exact (not_le_of_gt (lt_trans hω hpr)) htLower
  have hright : {ω | q < poissonArrivalTime N k ω} ⊆ v := by
    intro ω hω
    by_contra hωv
    have hk : k ≤ N.value t ω := Nat.le_of_not_gt hωv
    have htUpper : poissonArrivalTime N k ω ≤ (t : ENNReal) := by
      rw [poissonArrivalTime]
      exact sInf_le ⟨t, hk, rfl⟩
    exact (not_lt_of_ge (le_of_lt (lt_of_le_of_lt htUpper hrq))) hω
  refine ⟨toMeasurable P s, toMeasurable P v, measurableSet_toMeasurable _ _,
    measurableSet_toMeasurable _ _, ?_, ?_, ?_⟩
  · exact hleft.trans (subset_toMeasurable P s)
  · exact hright.trans (subset_toMeasurable P v)
  · calc
      P (toMeasurable P s ∩ toMeasurable P v) = P (s ∩ v) :=
        measure_congr (hs.toMeasurable_ae_eq.inter hv.toMeasurable_ae_eq)
      _ = 0 := by
        have hdisj : s ∩ v = ∅ := by
          ext ω
          simp [s, v]
        rw [hdisj]
        simp
private noncomputable def poissonTailSeries (k : ℕ) (x : ℝ) : ℝ :=
  1 - ∑ j ∈ Finset.range k, Real.exp (-x) * x ^ j / (Nat.factorial j : ℝ)

private theorem poissonTailSeries_eq_erlangPrimitive (k : ℕ) (r x : ℝ) :
    poissonTailSeries k (r * x) = GammaArrivalFoundation.erlangPrimitive k r x := by
  have hsum :
      (∑ j ∈ Finset.range k, Real.exp (-(r * x)) * (r * x) ^ j /
          (Nat.factorial j : ℝ)) =
        Real.exp (-(r * x)) *
          ∑ j ∈ Finset.range k, (r * x) ^ j / (Nat.factorial j : ℝ) := by
    calc
      (∑ j ∈ Finset.range k, Real.exp (-(r * x)) * (r * x) ^ j /
          (Nat.factorial j : ℝ)) =
          ∑ j ∈ Finset.range k, Real.exp (-(r * x)) *
            ((r * x) ^ j / (Nat.factorial j : ℝ)) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = Real.exp (-(r * x)) *
            ∑ j ∈ Finset.range k, (r * x) ^ j / (Nat.factorial j : ℝ) := by
        rw [Finset.mul_sum]
  rw [poissonTailSeries, GammaArrivalFoundation.erlangPrimitive, hsum,
    show -(r * x) = (-r) * x by ring]

private theorem poissonArrivalTime_cdf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : CountingProcess Ω} {rate : NNReal} (h : IsPoissonProcess P N rate)
    (k : ℕ) (t : NNReal) :
    P.real {ω | poissonArrivalTime N k ω ≤ (t : ENNReal)} =
      GammaArrivalFoundation.erlangPrimitive k (rate : ℝ) (t : ℝ) := by
  let time : ℕ → NNReal := fun n => t + (1 : NNReal) / ((n : NNReal) + 1)
  let events : ℕ → Set Ω := fun n => {ω | k ≤ N.value (time n) ω}
  have htime_pos (n : ℕ) : 0 < time n := by
    dsimp [time]
    positivity
  have htime_antitone : Antitone time := by
    intro i j hij
    dsimp [time]
    have hden : (i : NNReal) + 1 ≤ (j : NNReal) + 1 := by
      exact_mod_cast Nat.add_le_add_right hij 1
    exact add_le_add_right
      (one_div_le_one_div_of_le (by positivity) hden) t
  have hevents_antitone : Antitone events := by
    intro i j hij ω hω
    dsimp [events] at hω ⊢
    exact hω.trans (N.monotone ω (htime_antitone hij))
  have htime_tendsto : Tendsto time atTop (𝓝 t) := by
    have heps : Tendsto (fun n : ℕ => (1 : NNReal) / ((n : NNReal) + 1))
        atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := NNReal)
    simpa [time] using (tendsto_const_nhds.add heps)
  have hevents_null : ∀ n, NullMeasurableSet (events n) P := by
    intro n
    have hcount := h.hasLaw_count (htime_pos n)
    change NullMeasurableSet ((N.value (time n)) ⁻¹' Set.Ici k) P
    exact hcount.aemeasurable.nullMeasurableSet_preimage measurableSet_Ici
  have hfinite : ∃ n : ℕ, P (events n) ≠ (⊤ : ENNReal) := by
    exact ⟨0, measure_ne_top P (events 0)⟩
  have hcontinuousAbove :
      Tendsto (P ∘ events) atTop (𝓝 (P (⋂ n, events n))) :=
    tendsto_measure_iInter_atTop hevents_null hevents_antitone hfinite
  have hevent :
      {ω | poissonArrivalTime N k ω ≤ (t : ENNReal)} = ⋂ n, events n := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    simpa [events, time] using poissonArrivalTime_le_iff_count_seq N k ω t
  have hcontinuousAboveReal :
      Tendsto (P.real ∘ events) atTop
        (𝓝 (P.real {ω | poissonArrivalTime N k ω ≤ (t : ENNReal)})) := by
    have hcontinuousAbove' :
        Tendsto (P ∘ events) atTop
          (𝓝 (P {ω | poissonArrivalTime N k ω ≤ (t : ENNReal)})) := by
      simpa only [← hevent] using hcontinuousAbove
    have htoReal :=
      (ENNReal.tendsto_toReal (measure_ne_top P
        {ω | poissonArrivalTime N k ω ≤ (t : ENNReal)})).comp hcontinuousAbove'
    have hrealFun :
        (P.real ∘ events) =ᶠ[atTop] (ENNReal.toReal ∘ P ∘ events) := by
      filter_upwards with n
      simp [Function.comp_apply, MeasureTheory.measureReal_def]
    exact Tendsto.congr' hrealFun.symm htoReal
  have hprob (n : ℕ) :
      P.real (events n) =
        GammaArrivalFoundation.erlangPrimitive k (rate : ℝ) (time n : ℝ) := by
    have hcount := h.hasLaw_count (htime_pos n)
    calc
      P.real (events n) =
          (ProbabilityTheory.poissonMeasure (rate * time n)).real {m : ℕ | k ≤ m} := by
        simpa [events] using hcount.measureReal_eq
          (p := fun m : ℕ => k ≤ m) measurableSet_Ici
      _ = poissonTailSeries k ((rate * time n : NNReal) : ℝ) := by
        simpa [poissonTailSeries] using poissonMeasure_ge_real (rate * time n) k
      _ = GammaArrivalFoundation.erlangPrimitive k (rate : ℝ) (time n : ℝ) := by
        rw [show ((rate * time n : NNReal) : ℝ) = (rate : ℝ) * (time n : ℝ) by simp]
        exact poissonTailSeries_eq_erlangPrimitive k (rate : ℝ) (time n : ℝ)
  have htime_real : Tendsto (fun n => (time n : ℝ)) atTop (𝓝 (t : ℝ)) :=
    (NNReal.continuous_coe.tendsto t).comp htime_tendsto
  have hcontinuous :
      Continuous (GammaArrivalFoundation.erlangPrimitive k (rate : ℝ)) := by
    unfold GammaArrivalFoundation.erlangPrimitive
    fun_prop
  have herlang_tendsto :
      Tendsto (fun n => GammaArrivalFoundation.erlangPrimitive k (rate : ℝ) (time n : ℝ))
        atTop (𝓝 (GammaArrivalFoundation.erlangPrimitive k (rate : ℝ) (t : ℝ))) :=
    hcontinuous.continuousAt.tendsto.comp htime_real
  have hsame :
      (fun n => GammaArrivalFoundation.erlangPrimitive k (rate : ℝ) (time n : ℝ)) =ᶠ[atTop]
        (P.real ∘ events) := by
    filter_upwards with n
    simpa only [Function.comp_apply] using (hprob n).symm
  have htail_tendsto :
      Tendsto (P.real ∘ events) atTop
        (𝓝 (GammaArrivalFoundation.erlangPrimitive k (rate : ℝ) (t : ℝ))) :=
    Tendsto.congr' hsame herlang_tendsto
  exact tendsto_nhds_unique hcontinuousAboveReal htail_tendsto
/-- The `k`th arrival time of a Poisson process has the Gamma law with shape `k` and rate `rate`. -/
@[book_ref "ps-u2-prop-gamma-arrivals"]
theorem poissonArrivalTime_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : CountingProcess Ω} {rate : NNReal} (h : IsPoissonProcess P N rate)
    (k : ℕ) (hk : 1 ≤ k) :
    ProbabilityTheory.HasLaw (fun ω => (poissonArrivalTime N k ω).toReal)
      (ProbabilityTheory.gammaMeasure (k : ℝ) (rate : ℝ)) P := by
  let T : Ω → ℝ := fun ω => (poissonArrivalTime N k ω).toReal
  have hT : AEMeasurable T P := by
    dsimp [T]
    exact ENNReal.measurable_toReal.comp_aemeasurable
      (poissonArrivalTime_aemeasurable h k)
  have hrate : 0 < (rate : ℝ) := by exact_mod_cast h.1
  have hkpos : 0 < (k : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk)
  letI : IsProbabilityMeasure
      (ProbabilityTheory.gammaMeasure (k : ℝ) (rate : ℝ)) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure hkpos hrate
  refine ⟨hT, ?_⟩
  apply MeasureTheory.Measure.eq_of_cdf
  ext x
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real,
    MeasureTheory.map_measureReal_apply_of_aemeasurable hT measurableSet_Iic]
  change P.real {ω | T ω ≤ x} =
    (ProbabilityTheory.gammaMeasure (k : ℝ) (rate : ℝ)).real (Set.Iic x)
  rw [← ProbabilityTheory.cdf_eq_real]
  by_cases hx : x < 0
  · have hleft : P.real {ω | T ω ≤ x} = 0 := by
      have hevent : {ω | T ω ≤ x} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro ω hω
        change T ω ≤ x at hω
        exact (not_le_of_gt hx)
          ((show 0 ≤ T ω from ENNReal.toReal_nonneg).trans hω)
      rw [hevent]
      simp
    have hright :
        ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure (k : ℝ) (rate : ℝ)) x = 0 := by
      rw [ProbabilityTheory.cdf_gammaMeasure_eq_integral hkpos hrate x]
      apply MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      simp [ProbabilityTheory.gammaPDFReal, lt_of_le_of_lt hy hx]
    rw [hleft, hright]
  · have hx0 : 0 ≤ x := le_of_not_gt hx
    let t : NNReal := ⟨x, hx0⟩
    have htc : ((t : ENNReal).toReal) = x := by
      rw [ENNReal.coe_toReal]
      rfl
    have hevent :
        {ω | T ω ≤ x} =ᵐ[P] {ω | poissonArrivalTime N k ω ≤ (t : ENNReal)} := by
      filter_upwards [poissonArrivalTime_finite_ae h k] with ω hfinite
      apply propext
      change ((poissonArrivalTime N k ω).toReal ≤ x) ↔
        poissonArrivalTime N k ω ≤ (t : ENNReal)
      rw [← htc]
      exact ENNReal.toReal_le_toReal hfinite ENNReal.coe_ne_top
    have hshape : k - 1 + 1 = k := Nat.sub_add_cancel hk
    calc
      P.real {ω | T ω ≤ x} =
          P.real {ω | poissonArrivalTime N k ω ≤ (t : ENNReal)} :=
        MeasureTheory.measureReal_congr hevent
      _ = GammaArrivalFoundation.erlangPrimitive k (rate : ℝ) x := by
        rw [poissonArrivalTime_cdf h k t]
        rfl
      _ = ProbabilityTheory.cdf
          (ProbabilityTheory.gammaMeasure (k : ℝ) (rate : ℝ)) x := by
        simpa only [hshape] using
          (GammaArrivalFoundation.erlang_cdf (k - 1) hrate hx0).symm





/-- The absolute value of a real martingale is a nonnegative submartingale. -/
private theorem martingale_abs_submartingale
    {T : Type*} [Preorder T] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : MeasureTheory.Filtration T (inferInstance : MeasurableSpace Ω)}
    {M : T → Ω → ℝ} (hM : MeasureTheory.Martingale M ℱ μ) :
    MeasureTheory.Submartingale (fun t ω => |M t ω|) ℱ μ := by
  refine ⟨by simpa only [Real.norm_eq_abs] using hM.stronglyAdapted.norm, ?_, ?_⟩
  · intro i j hij
    have hAbs := MeasureTheory.abs_condExp_ae_le_condExp_abs (μ := μ) (m := ℱ i) (M j)
    filter_upwards [hAbs, hM.2 i j hij] with ω hle heq
    change |(μ[M j | ℱ i]) ω| ≤ μ[|M j| | ℱ i] ω at hle
    rw [heq] at hle
    exact hle
  · intro i
    exact (hM.integrable i).abs


/-- Pull a filtration back along a monotone discrete time grid. -/
private def filtrationPullback
    {T : Type*} [Preorder T] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : MeasureTheory.Filtration T mΩ) (times : ℕ → T) (htimes : Monotone times) :
    MeasureTheory.Filtration ℕ mΩ :=
  ⟨fun n => ℱ (times n), fun i j hij => ℱ.mono (htimes hij),
    fun n => ℱ.le (times n)⟩

/-- A submartingale remains a submartingale after sampling a monotone time grid. -/
private theorem submartingale_pullback
    {T : Type*} [Preorder T] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ℱ : MeasureTheory.Filtration T (inferInstance : MeasurableSpace Ω)}
    {X : T → Ω → ℝ} (hX : MeasureTheory.Submartingale X ℱ μ)
    (times : ℕ → T) (htimes : Monotone times) :
    MeasureTheory.Submartingale (fun n ω => X (times n) ω)
      (filtrationPullback ℱ times htimes) μ := by
  refine ⟨fun n => hX.1 (times n), ?_, fun n => hX.2.2 (times n)⟩
  intro i j hij
  exact hX.2.1 (times i) (times j) (htimes hij)

/-- The integral of `2 t` from zero to a nonnegative endpoint is its square. -/
private theorem intervalIntegral_two_mul_sq (x : ℝ) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, (2 : ℝ) * t = x ^ 2 := by
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by
    intro y hy
    convert (hasDerivAt_id y).pow 2 using 1
    · ext z
      rfl
    · simp [id]
  have hint : IntervalIntegrable (fun y : ℝ => (2 : ℝ) * y) volume 0 x :=
    (show Continuous (fun y : ℝ => (2 : ℝ) * y) from by fun_prop).intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- The integral of the constant two from zero to an endpoint. -/
private theorem intervalIntegral_two_const (x : ℝ) :
    ∫ t in (0 : ℝ)..x, (2 : ℝ) = 2 * x := by
  simp [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Doob's finite-grid L² maximal bound for a nonnegative submartingale.
The layer-cake argument is applied first to bounded truncations of the finite maximum. -/
private theorem nonnegative_submartingale_finite_grid_l2
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace Ω)}
    {X : ℕ → Ω → ℝ} (hX : MeasureTheory.Submartingale X ℱ μ)
    (hX_nonneg : 0 ≤ X) (N : ℕ) (hXN : MemLp (X N) 2 μ) :
    ∫⁻ ω, ENNReal.ofReal
        (((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
          (fun k => X k ω)) ^ 2) ∂μ ≤
      4 * ∫⁻ ω, ENNReal.ofReal ((X N ω) ^ 2) ∂μ := by
  let Y : Ω → ℝ := fun ω =>
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun k => X k ω)
  have hYmeas : Measurable Y := by
    dsimp [Y]
    exact Finset.measurable_range_sup'' fun k hk =>
      (hX.stronglyMeasurable k).measurable.le (ℱ.le k)
  have hYnonneg : ∀ ω, 0 ≤ Y ω := by
    intro ω
    dsimp [Y]
    exact (hX_nonneg 0 ω).trans <|
      Finset.le_sup' (fun k => X k ω) (by simp)
  have hXNmeas : Measurable (X N) :=
    (hX.stronglyMeasurable N).measurable.le (ℱ.le N)
  have hXNint : Integrable (X N) μ := hX.integrable N
  have hden : Measurable (fun ω => ENNReal.ofReal (X N ω)) :=
    ENNReal.measurable_ofReal.comp hXNmeas
  let ν : Measure Ω := μ.withDensity (fun ω => ENNReal.ofReal (X N ω))
  have hνapply (s : Set Ω) (hs : MeasurableSet s) :
      ν s = ENNReal.ofReal (∫ ω in s, X N ω ∂μ) := by
    calc
      ν s = ∫⁻ ω in s, ENNReal.ofReal (X N ω) ∂μ := by
        dsimp [ν]
        exact MeasureTheory.withDensity_apply _ hs
      _ = ENNReal.ofReal (∫ ω in s, X N ω ∂μ) := by
        have hi : Integrable (X N) (μ.restrict s) := hXNint.integrableOn
        have hn : 0 ≤ᵐ[μ.restrict s] X N :=
          Eventually.of_forall fun ω => hX_nonneg N ω
        exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hi hn).symm
  let B : ENNReal := ∫⁻ ω, ENNReal.ofReal ((X N ω) ^ 2) ∂μ
  have hBtop : B < ⊤ := by
    have h := hXN.integrable_sq.lintegral_lt_top
    simpa [B, Real.enorm_eq_ofReal (sq_nonneg _)] using h
  have hBoundTrunc (K : ℕ) :
      ∫⁻ ω, ENNReal.ofReal ((min (Y ω) (K : ℝ)) ^ 2) ∂μ ≤ 4 * B := by
    let Z : Ω → ℝ := fun ω => min (Y ω) (K : ℝ)
    have hZmeas : Measurable Z := hYmeas.min measurable_const
    have hZnonneg : ∀ ω, 0 ≤ Z ω := by
      intro ω
      exact le_min (hYnonneg ω) (by exact_mod_cast (Nat.zero_le K))
    have hZmem : MemLp Z 2 μ := by
      apply MemLp.of_bound hZmeas.aestronglyMeasurable (K : ℝ)
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_of_nonneg (hZnonneg ω)]
      exact min_le_right _ _
    let A : ENNReal := ∫⁻ ω, ENNReal.ofReal ((Z ω) ^ 2) ∂μ
    have hAtop : A < ⊤ := by
      have h := hZmem.integrable_sq.lintegral_lt_top
      simpa [A, Real.enorm_eq_ofReal (sq_nonneg _)] using h
    have hTail (t : ℝ) (ht : 0 < t) :
        ENNReal.ofReal t * μ {ω | t ≤ Z ω} ≤ ν {ω | t ≤ Z ω} := by
      by_cases htk : t ≤ (K : ℝ)
      · have hevent : {ω | t ≤ Z ω} = {ω | t ≤ Y ω} := by
          ext ω
          simp only [Set.mem_setOf_eq, Z, le_min_iff]
          constructor
          · intro h
            exact h.1
          · intro h
            exact ⟨h, htk⟩
        have hs : MeasurableSet {ω | t ≤ Y ω} := measurableSet_le measurable_const hYmeas
        let ε : NNReal := ⟨t, ht.le⟩
        have hε : (ε : ENNReal) = ENNReal.ofReal t := by
          rw [ENNReal.ofReal_eq_coe_nnreal ht.le]
          rfl
        have hmax := MeasureTheory.maximal_ineq hX hX_nonneg (ε := ε) N
        have hmax' : ENNReal.ofReal t * μ {ω | t ≤ Y ω} ≤
            ENNReal.ofReal (∫ ω in {ω | t ≤ Y ω}, X N ω ∂μ) := by
          have hεreal : (ε : ℝ) = t := rfl
          rw [hεreal, hε] at hmax
          simpa [Y] using hmax
        rw [hevent, hνapply _ hs]
        exact hmax'
      · have hKt : (K : ℝ) < t := lt_of_not_ge htk
        have hevent : {ω | t ≤ Z ω} = ∅ := by
          ext ω
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false]
          constructor
          · intro h
            exact (not_le_of_gt hKt) (h.trans (min_le_right _ _))
          · exact False.elim
        rw [hevent]
        simp
    have hZnn : 0 ≤ᵐ[μ] Z := Eventually.of_forall hZnonneg
    have hleftRaw := MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul
      (μ := μ) (f := Z) (g := fun t : ℝ => (2 : ℝ) * t)
      hZnn hZmeas.aemeasurable
      (fun t _ => (show Continuous (fun t : ℝ => (2 : ℝ) * t) from by fun_prop).intervalIntegrable 0 t)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (by norm_num) (le_of_lt (by simpa using ht)))
    have hleft : A = ∫⁻ t in Set.Ioi (0 : ℝ),
        μ {ω | t ≤ Z ω} * ENNReal.ofReal ((2 : ℝ) * t) ∂volume := by
      calc
        A = ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..Z ω, (2 : ℝ) * t) ∂μ := by
          apply MeasureTheory.lintegral_congr
          intro ω
          rw [intervalIntegral_two_mul_sq (Z ω) (hZnonneg ω)]
        _ = _ := hleftRaw
    let hconstInt : ∀ t : ℝ, 0 < t → IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 0 t :=
      fun _ _ => intervalIntegrable_const
    have hrightRaw := MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul
      (μ := ν) (f := Z) (g := fun _ : ℝ => (2 : ℝ))
      (Eventually.of_forall hZnonneg) hZmeas.aemeasurable hconstInt
      (Eventually.of_forall fun _ => (by norm_num : 0 ≤ (2 : ℝ)))
    have hright : ∫⁻ ω, ENNReal.ofReal ((2 : ℝ) * Z ω) ∂ν =
        ∫⁻ t in Set.Ioi (0 : ℝ), ν {ω | t ≤ Z ω} * ENNReal.ofReal (2 : ℝ) ∂volume := by
      calc
        ∫⁻ ω, ENNReal.ofReal ((2 : ℝ) * Z ω) ∂ν =
            ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..Z ω, (2 : ℝ)) ∂ν := by
          apply MeasureTheory.lintegral_congr
          intro ω
          rw [intervalIntegral_two_const]
        _ = _ := hrightRaw
    have hlevel : ∫⁻ t in Set.Ioi (0 : ℝ),
        μ {ω | t ≤ Z ω} * ENNReal.ofReal ((2 : ℝ) * t) ∂volume ≤
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ν {ω | t ≤ Z ω} * ENNReal.ofReal (2 : ℝ) ∂volume := by
      apply MeasureTheory.setLIntegral_mono' measurableSet_Ioi
      intro t ht
      have htpos : 0 < t := by simpa using ht
      calc
        μ {ω | t ≤ Z ω} * ENNReal.ofReal ((2 : ℝ) * t) =
            ENNReal.ofReal (2 : ℝ) * (ENNReal.ofReal t * μ {ω | t ≤ Z ω}) := by
          rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
          ac_rfl
        _ ≤ ENNReal.ofReal (2 : ℝ) * ν {ω | t ≤ Z ω} :=
          by gcongr; exact hTail t htpos
        _ = ν {ω | t ≤ Z ω} * ENNReal.ofReal (2 : ℝ) := by ac_rfl
    have hAlayer : A ≤ 2 * (∫⁻ ω,
        ENNReal.ofReal (X N ω) * ENNReal.ofReal (Z ω) ∂μ) := by
      calc
        A ≤ ∫⁻ ω, ENNReal.ofReal ((2 : ℝ) * Z ω) ∂ν := by
          calc
            A = ∫⁻ t in Set.Ioi (0 : ℝ),
                μ {ω | t ≤ Z ω} * ENNReal.ofReal ((2 : ℝ) * t) ∂volume := hleft
            _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ),
                ν {ω | t ≤ Z ω} * ENNReal.ofReal (2 : ℝ) ∂volume := hlevel
            _ = ∫⁻ ω, ENNReal.ofReal ((2 : ℝ) * Z ω) ∂ν := hright.symm
        _ = 2 * (∫⁻ ω, ENNReal.ofReal (X N ω) * ENNReal.ofReal (Z ω) ∂μ) := by
          calc
            ∫⁻ ω, ENNReal.ofReal ((2 : ℝ) * Z ω) ∂ν =
                ∫⁻ ω, ENNReal.ofReal (X N ω) * ENNReal.ofReal ((2 : ℝ) * Z ω) ∂μ := by
              dsimp [ν]
              exact MeasureTheory.lintegral_withDensity_eq_lintegral_mul μ hden
                (ENNReal.measurable_ofReal.comp (measurable_const.mul hZmeas))
            _ = ∫⁻ ω, (2 : ENNReal) *
                (ENNReal.ofReal (X N ω) * ENNReal.ofReal (Z ω)) ∂μ := by
              apply MeasureTheory.lintegral_congr
              intro ω
              rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
              simp only [ENNReal.ofReal_ofNat]
              ring
            _ = _ := MeasureTheory.lintegral_const_mul (2 : ENNReal)
              ((ENNReal.measurable_ofReal.comp hXNmeas).mul
                (ENNReal.measurable_ofReal.comp hZmeas))
    have hpq : Real.HolderConjugate 2 2 := by
      constructor <;> norm_num
    let cross : ENNReal := ∫⁻ ω,
      ENNReal.ofReal (X N ω) * ENNReal.ofReal (Z ω) ∂μ
    have hXpow : ∫⁻ ω, ENNReal.ofReal (X N ω) ^ (2 : ℝ) ∂μ = B := by
      simp only [B]
      apply MeasureTheory.lintegral_congr
      intro ω
      rw [ENNReal.ofReal_rpow_of_nonneg (hX_nonneg N ω) (by norm_num)]
      simp [Real.rpow_natCast]
    have hZpow : ∫⁻ ω, ENNReal.ofReal (Z ω) ^ (2 : ℝ) ∂μ = A := by
      simp only [A]
      apply MeasureTheory.lintegral_congr
      intro ω
      rw [ENNReal.ofReal_rpow_of_nonneg (hZnonneg ω) (by norm_num)]
      simp [Real.rpow_natCast]
    have hHolder : cross ≤ B ^ (1 / (2 : ℝ)) * A ^ (1 / (2 : ℝ)) := by
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
        (ENNReal.measurable_ofReal.comp hXNmeas).aemeasurable
        (ENNReal.measurable_ofReal.comp hZmeas).aemeasurable
      calc
        cross ≤ (∫⁻ ω, ENNReal.ofReal (X N ω) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
            (∫⁻ ω, ENNReal.ofReal (Z ω) ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
          simpa [cross] using h
        _ = B ^ (1 / (2 : ℝ)) * A ^ (1 / (2 : ℝ)) := by
          rw [hXpow, hZpow]
    have hAweak : A ≤ 2 * (B ^ (1 / (2 : ℝ)) * A ^ (1 / (2 : ℝ))) := by
      calc
        A ≤ 2 * cross := hAlayer
        _ ≤ 2 * (B ^ (1 / (2 : ℝ)) * A ^ (1 / (2 : ℝ))) :=
          by gcongr
    have hRhsTop : 2 * (B ^ (1 / (2 : ℝ)) * A ^ (1 / (2 : ℝ))) < ⊤ := by
      finiteness
    have hArealRaw := ENNReal.toReal_mono hRhsTop.ne hAweak
    have hAreal : A.toReal ≤
        2 * (B.toReal ^ (1 / (2 : ℝ)) * A.toReal ^ (1 / (2 : ℝ))) := by
      simpa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using hArealRaw
    have hArealSqrt : A.toReal ≤ 2 * Real.sqrt B.toReal * Real.sqrt A.toReal := by
      simpa [mul_assoc, Real.sqrt_eq_rpow] using hAreal
    have hAnonneg : 0 ≤ A.toReal := ENNReal.toReal_nonneg
    have hBnonneg : 0 ≤ B.toReal := ENNReal.toReal_nonneg
    have hAle4B : A.toReal ≤ 4 * B.toReal := by
      by_cases hAzero : A.toReal = 0
      · simp [hAzero]
      · have hApos : 0 < A.toReal := lt_of_le_of_ne hAnonneg (Ne.symm hAzero)
        have hsA : (Real.sqrt A.toReal) ^ 2 = A.toReal := Real.sq_sqrt hAnonneg
        have hsB : (Real.sqrt B.toReal) ^ 2 = B.toReal := Real.sq_sqrt hBnonneg
        have hsprod : (2 * Real.sqrt B.toReal * Real.sqrt A.toReal) ^ 2 =
            4 * A.toReal * B.toReal := by
          calc
            (2 * Real.sqrt B.toReal * Real.sqrt A.toReal) ^ 2 =
                4 * ((Real.sqrt B.toReal) ^ 2 * (Real.sqrt A.toReal) ^ 2) := by ring
            _ = 4 * B.toReal * A.toReal := by rw [hsB, hsA]; ring
            _ = 4 * A.toReal * B.toReal := by ring
        have hdiff : 0 ≤ 2 * Real.sqrt B.toReal * Real.sqrt A.toReal - A.toReal := by
          linarith
        have hsum : 0 ≤ 2 * Real.sqrt B.toReal * Real.sqrt A.toReal + A.toReal := by
          positivity
        have hprod := mul_nonneg hdiff hsum
        have hsquared : A.toReal ^ 2 ≤ 4 * A.toReal * B.toReal := by
          nlinarith [hsprod, hprod]
        by_contra hnot
        have hgt : 4 * B.toReal < A.toReal := lt_of_not_ge hnot
        have hpositive : 0 < A.toReal * (A.toReal - 4 * B.toReal) :=
          mul_pos hApos (by linarith)
        nlinarith [hsquared, hpositive]
    have hAresult : A ≤ 4 * B := by
      calc
        A = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hAtop.ne).symm
        _ ≤ ENNReal.ofReal (4 * B.toReal) := ENNReal.ofReal_le_ofReal hAle4B
        _ = 4 * B := by
          rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
          simp [ENNReal.ofReal_toReal hBtop.ne]
    simpa [A, Z] using hAresult
  let truncSq : ℕ → Ω → ENNReal := fun K ω =>
    ENNReal.ofReal ((min (Y ω) (K : ℝ)) ^ 2)
  have htruncSqMeas : ∀ K, Measurable (truncSq K) := by
    intro K
    dsimp [truncSq]
    exact ENNReal.measurable_ofReal.comp ((hYmeas.min measurable_const).pow_const 2)
  have htruncSqMono : Monotone truncSq := by
    intro i j hij ω
    apply ENNReal.ofReal_le_ofReal
    have hab : min (Y ω) (i : ℝ) ≤ min (Y ω) (j : ℝ) :=
      min_le_min_left _ (by exact_mod_cast hij)
    have ha : 0 ≤ min (Y ω) (i : ℝ) :=
      le_min (hYnonneg ω) (by exact_mod_cast (Nat.zero_le i))
    have hb : 0 ≤ min (Y ω) (j : ℝ) :=
      le_min (hYnonneg ω) (by exact_mod_cast (Nat.zero_le j))
    exact (sq_le_sq₀ ha hb).2 hab
  have htruncSqSup (ω : Ω) : (⨆ K, truncSq K ω) = ENNReal.ofReal ((Y ω) ^ 2) := by
    apply le_antisymm
    · apply iSup_le
      intro K
      apply ENNReal.ofReal_le_ofReal
      have ha : 0 ≤ min (Y ω) (K : ℝ) :=
        le_min (hYnonneg ω) (by exact_mod_cast (Nat.zero_le K))
      have hb : 0 ≤ Y ω := hYnonneg ω
      have hab : min (Y ω) (K : ℝ) ≤ Y ω := min_le_left _ _
      exact (sq_le_sq₀ ha hb).2 hab
    · obtain ⟨K, hK⟩ := exists_nat_ge (Y ω)
      apply le_iSup_of_le K
      dsimp [truncSq]
      rw [min_eq_left hK]
  calc
    ∫⁻ ω, ENNReal.ofReal ((Y ω) ^ 2) ∂μ =
        ∫⁻ ω, (⨆ K, truncSq K ω) ∂μ := by
      apply MeasureTheory.lintegral_congr
      intro ω
      rw [htruncSqSup]
    _ = ⨆ K, ∫⁻ ω, truncSq K ω ∂μ :=
      MeasureTheory.lintegral_iSup htruncSqMeas htruncSqMono
    _ ≤ 4 * B := by
      apply iSup_le
      intro K
      simpa [truncSq, B] using hBoundTrunc K


/-- Optional stopping for a discrete martingale at an almost surely bounded stopping time. -/
@[book_ref "ps-u2-thm-ost-bounded"]
theorem optionalStopping_bounded
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : MeasureTheory.Martingale M ℱ μ)
    {τ : Ω → WithTop ℕ} (hτ : MeasureTheory.IsStoppingTime ℱ τ)
    (N : ℕ) (hbound : ∀ᵐ ω ∂μ, τ ω ≤ (N : WithTop ℕ)) :
    ∫ ω, MeasureTheory.stoppedValue M τ ω ∂μ = ∫ ω, M 0 ω ∂μ := by
  let τN : Ω → WithTop ℕ := fun ω => min (τ ω) (N : WithTop ℕ)
  have hτN : MeasureTheory.IsStoppingTime ℱ τN := by
    simpa [τN] using hτ.min (MeasureTheory.isStoppingTime_const ℱ N)
  have hτN_le : ∀ ω, τN ω ≤ (N : WithTop ℕ) := by
    intro ω
    exact min_le_right _ _
  have hτ_eq : τ =ᵐ[μ] τN := by
    filter_upwards [hbound] with ω hω
    dsimp [τN]
    exact (min_eq_left hω).symm
  have hstop_eq : MeasureTheory.stoppedValue M τ =ᵐ[μ]
      MeasureTheory.stoppedValue M τN := by
    filter_upwards [hτ_eq] with ω hω
    simp [MeasureTheory.stoppedValue, hω]
  have hzero : MeasureTheory.IsStoppingTime ℱ (fun _ : Ω => (0 : WithTop ℕ)) :=
    MeasureTheory.isStoppingTime_const ℱ 0
  have hle : (fun _ : Ω => (0 : WithTop ℕ)) ≤ τN := by
    intro ω
    exact bot_le
  have hlow : (∫ ω, M 0 ω ∂μ) ≤
      ∫ ω, MeasureTheory.stoppedValue M τN ω ∂μ := by
    have h := hM.submartingale.expected_stoppedValue_mono hzero hτN hle hτN_le
    simpa [MeasureTheory.stoppedValue] using h
  have hhigh : (∫ ω, MeasureTheory.stoppedValue M τN ω ∂μ) ≤
      ∫ ω, M 0 ω ∂μ := by
    have h := hM.neg.submartingale.expected_stoppedValue_mono hzero hτN hle hτN_le
    have h' : -(∫ ω, M 0 ω ∂μ) ≤
        -(∫ ω, MeasureTheory.stoppedValue M τN ω ∂μ) := by
      rw [← integral_neg, ← integral_neg]
      simpa [MeasureTheory.stoppedValue] using h
    linarith
  calc
    ∫ ω, MeasureTheory.stoppedValue M τ ω ∂μ =
        ∫ ω, MeasureTheory.stoppedValue M τN ω ∂μ := integral_congr_ae hstop_eq
    _ = ∫ ω, M 0 ω ∂μ := le_antisymm hhigh hlow




/-- Optional stopping for an almost surely finite stopping time when the stopped family is
uniformly integrable. -/
@[book_ref "ps-u2-thm-ost-ui"]
theorem optionalStopping_uniformIntegrable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {M : ℕ → Ω → ℝ}
    (hM : MeasureTheory.Martingale M ℱ μ)
    {τ : Ω → WithTop ℕ} (hτ : MeasureTheory.IsStoppingTime ℱ τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hUI : MeasureTheory.UniformIntegrable
      (fun n : ℕ => MeasureTheory.stoppedValue M
        (fun ω => min (τ ω) (n : WithTop ℕ))) 1 μ) :
    Integrable (MeasureTheory.stoppedValue M τ) μ ∧
      ∫ ω, MeasureTheory.stoppedValue M τ ω ∂μ = ∫ ω, M 0 ω ∂μ := by
  let stopped : ℕ → Ω → ℝ := fun n ω =>
    MeasureTheory.stoppedValue M (fun ω => min (τ ω) (n : WithTop ℕ)) ω
  let limit : Ω → ℝ := MeasureTheory.stoppedValue M τ
  have hconv : ∀ᵐ ω ∂μ, Tendsto (fun n => stopped n ω) Filter.atTop (𝓝 (limit ω)) := by
    filter_upwards [hfinite] with ω hω
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hω
    have heq : (fun n : ℕ => stopped n ω) =ᶠ[Filter.atTop] (fun _ => limit ω) := by
      filter_upwards [Filter.eventually_atTop.2 ⟨k, fun n hn => hn⟩] with n hn
      have hmin : min (τ ω) (n : WithTop ℕ) = τ ω := by
        rw [← hk]
        exact min_eq_left (WithTop.coe_le_coe.mpr hn)
      simp [stopped, limit, MeasureTheory.stoppedValue, hmin]
    exact (Filter.tendsto_congr' heq).2 tendsto_const_nhds
  have hlimitMemLp : MemLp limit 1 μ := hUI.memLp_of_ae_tendsto hconv
  have hlimitIntegrable : Integrable limit μ :=
    MeasureTheory.memLp_one_iff_integrable.mp hlimitMemLp
  have hL1 : Tendsto (fun n => eLpNorm (stopped n - limit) 1 μ) Filter.atTop (𝓝 0) :=
    MeasureTheory.tendsto_Lp_finite_of_tendsto_ae
      (by norm_num) (by norm_num)
      (fun n => (hUI.memLp n).aestronglyMeasurable) hlimitMemLp
      hUI.unifIntegrable hconv
  have hfn (n : ℕ) : ∫ ω, stopped n ω ∂μ = ∫ ω, M 0 ω ∂μ := by
    have hτn : MeasureTheory.IsStoppingTime ℱ
        (fun ω => min (τ ω) (n : WithTop ℕ)) :=
      hτ.min (MeasureTheory.isStoppingTime_const ℱ n)
    have hbound : ∀ᵐ ω ∂μ, min (τ ω) (n : WithTop ℕ) ≤ (n : WithTop ℕ) :=
      Filter.Eventually.of_forall fun ω => min_le_right _ _
    simpa [stopped] using optionalStopping_bounded hM hτn n hbound
  have hlimInt : Tendsto (fun n => ∫ ω, stopped n ω ∂μ) atTop
      (𝓝 (∫ ω, limit ω ∂μ)) :=
    MeasureTheory.tendsto_integral_of_L1' limit
      (Filter.Eventually.of_forall fun n =>
        MeasureTheory.memLp_one_iff_integrable.mp (hUI.memLp n)) hL1
  have hconst : Tendsto (fun _ : ℕ => ∫ ω, M 0 ω ∂μ) atTop
      (𝓝 (∫ ω, limit ω ∂μ)) := by
    have heq : (fun n : ℕ => ∫ ω, stopped n ω ∂μ) =
        (fun _ : ℕ => ∫ ω, M 0 ω ∂μ) := funext hfn
    rw [← heq]
    exact hlimInt
  have hintEq : (∫ ω, limit ω ∂μ) = ∫ ω, M 0 ω ∂μ :=
    tendsto_nhds_unique hconst tendsto_const_nhds
  exact ⟨hlimitIntegrable, hintEq⟩

/-- A stationary initial distribution remains the marginal law of a countable-state Markov chain. -/
@[book_ref "ps-u2-thm-stationary-chain"]
theorem stationary_markov_chain_law
    {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Countable S] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (F : ℕ → MeasurableSpace Ω) (X : ℕ → Ω → S) (P : S → S → ℝ)
    (hchain : IsMarkovChain μ F X P) (π : S → ℝ)
    (hinit : ∀ i, (μ {ω | X 0 ω = i}).toReal = π i)
    (hstationary : ∀ j, ∑' i, π i * P i j = π j) :
    ∀ n j, (μ {ω | X n ω = j}).toReal = π j := by
  rcases hchain with ⟨hkernel, hproperty⟩
  classical
  have hFle : ∀ n, F n ≤ mΩ := hproperty.1
  have hAdapt : ∀ n, Measurable[F n] (X n) := hproperty.2.2.1
  have hcond : ∀ n j, MeasureTheory.condExp (F n) μ
      (fun ω => if X (n + 1) ω = j then (1 : ℝ) else 0) =ᵐ[μ]
        fun ω => P (X n ω) j := hproperty.2.2.2
  have hXmeas (n : ℕ) : Measurable (X n) := (hAdapt n).mono (hFle n) le_rfl
  have hset (n : ℕ) (i : S) : MeasurableSet {ω | X n ω = i} :=
    (measurableSet_singleton i).preimage (hXmeas n)
  let mass : ℕ → S → ℝ := fun n i => (μ {ω | X n ω = i}).toReal
  have hrec (n : ℕ) (j : S) : mass (n + 1) j = ∑' i, mass n i * P i j := by
    have hindicator (ω : Ω) :
        (if X (n + 1) ω = j then (1 : ℝ) else 0) =
          ({ω | X (n + 1) ω = j}.indicator (fun _ => (1 : ℝ))) ω := by
      by_cases hω : X (n + 1) ω = j <;> simp [hω]
    have hmass : mass (n + 1) j =
        ∫ ω, (if X (n + 1) ω = j then (1 : ℝ) else 0) ∂μ := by
      calc
        mass (n + 1) j = μ.real {ω | X (n + 1) ω = j} := by
          simp [mass, MeasureTheory.measureReal_def]
        _ = ∫ ω, ({ω | X (n + 1) ω = j}.indicator (fun _ => (1 : ℝ))) ω ∂μ :=
          (MeasureTheory.integral_indicator_one (hset (n + 1) j)).symm
        _ = ∫ ω, (if X (n + 1) ω = j then (1 : ℝ) else 0) ∂μ := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun ω => (hindicator ω).symm
    have hce :
        (∫ ω, (MeasureTheory.condExp (F n) μ
          (fun ω' => if X (n + 1) ω' = j then (1 : ℝ) else 0)) ω ∂μ) =
          ∫ ω, (if X (n + 1) ω = j then (1 : ℝ) else 0) ∂μ :=
      MeasureTheory.integral_condExp (m := F n) (m₀ := mΩ) (μ := μ)
        (f := fun ω => if X (n + 1) ω = j then (1 : ℝ) else 0) (hFle n)
    have hcondIntegral :
        (∫ ω, (MeasureTheory.condExp (F n) μ
          (fun ω' => if X (n + 1) ω' = j then (1 : ℝ) else 0)) ω ∂μ) =
          ∫ ω, P (X n ω) j ∂μ := integral_congr_ae (hcond n j)
    let ν : Measure S := μ.map (X n)
    letI : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff (hXmeas n).aemeasurable).2 inferInstance
    have hPmeas : Measurable (fun i : S => P i j) := measurable_of_countable _
    have hPint : Integrable (fun i : S => P i j) ν := by
      apply Integrable.mono' (integrable_const (1 : ℝ)) hPmeas.stronglyMeasurable.aestronglyMeasurable
      filter_upwards [] with i
      rw [Real.norm_eq_abs]
      have hp := hkernel.1 i j
      exact abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
    have hmap : ∫ i, P i j ∂ν = ∫ ω, P (X n ω) j ∂μ :=
      MeasureTheory.integral_map_of_stronglyMeasurable (hXmeas n) hPmeas.stronglyMeasurable
    have hcount : ∫ i, P i j ∂ν = ∑' i, ν.real {i} • P i j :=
      MeasureTheory.integral_countable hPint
    have hνmass (i : S) : ν.real {i} = mass n i := by
      change (μ.map (X n)).real {i} = (μ {ω | X n ω = i}).toReal
      rw [MeasureTheory.measureReal_def, Measure.map_apply
        (hXmeas n) (measurableSet_singleton i)]
      congr 1
    calc
      mass (n + 1) j = ∫ ω, P (X n ω) j ∂μ := by
        calc
          mass (n + 1) j =
              ∫ ω, (if X (n + 1) ω = j then (1 : ℝ) else 0) ∂μ := hmass
          _ = ∫ ω, (MeasureTheory.condExp (F n) μ
                (fun ω' => if X (n + 1) ω' = j then (1 : ℝ) else 0)) ω ∂μ := hce.symm
          _ = ∫ ω, P (X n ω) j ∂μ := hcondIntegral
      _ = ∫ i, P i j ∂ν := hmap.symm
      _ = ∑' i, ν.real {i} • P i j := hcount
      _ = ∑' i, mass n i * P i j := by
        simp_rw [hνmass, smul_eq_mul]
  have hmass_eq : ∀ n i, mass n i = π i := by
    intro n
    induction n with
    | zero =>
        intro i
        simpa [mass] using hinit i
    | succ n ih =>
        intro j
        rw [hrec n j]
        calc
          ∑' i, mass n i * P i j = ∑' i, π i * P i j :=
            tsum_congr fun i => by rw [ih i]
          _ = π j := hstationary j
  intro n j
  simpa [mass] using hmass_eq n j

open scoped Matrix.Norms.Operator
open NormedSpace

/-- A nonnegative-time finite-state transition semigroup. -/
structure TransitionSemigroup (S : Type*) [Fintype S] [DecidableEq S] where
  transition : NNReal → Matrix S S ℝ
  at_zero : transition 0 = 1
  compose : ∀ s t, transition (s + t) = transition s * transition t
  nonnegative : ∀ t i j, 0 ≤ transition t i j
  row_sum : ∀ t i, ∑ j, transition t i j = 1

/-- The entrywise right derivative at zero of a finite-state transition semigroup. -/
def IsGenerator {S : Type*} [Fintype S] [DecidableEq S]
    (T : TransitionSemigroup S) (Q : Matrix S S ℝ) : Prop :=
  Tendsto (fun h : NNReal => (h : ℝ)⁻¹ • (T.transition h - 1))
    (nhdsWithin (0 : NNReal) (Set.Ioi 0)) (nhds Q)

/-- A finite-state CTMC transition semigroup together with its generator. The fields record the
semigroup and stochastic-matrix laws, the defining right derivative, and the generator
sign/row-sum conditions. The matrix-exponential representation is derived from the semigroup and
generator-limit fields. -/
@[book_ref "ps-u2-def-generator"]
structure FiniteCTMCGenerator (S : Type*) [Fintype S] [DecidableEq S] where
  semigroup : TransitionSemigroup S
  generator : Matrix S S ℝ
  generator_limit : IsGenerator semigroup generator
  off_diagonal_nonnegative : ∀ i j, i ≠ j → 0 ≤ generator i j
  generator_row_sum : ∀ i, ∑ j, generator i j = 0
  diagonal_eq_neg_off_diagonal_sum : ∀ i,
    generator i i = - ∑ j ∈ Finset.univ.erase i, generator i j

section FiniteCTMCConvergence
variable {S : Type*} [Fintype S] [DecidableEq S]
/-- A uniformization rate strictly larger than every departure rate. -/
def ctmcUniformizationRate (Q : Matrix S S ℝ) : ℝ := 1 + ∑ i, -Q i i
noncomputable def ctmcUniformizationMatrix (Q : Matrix S S ℝ) : Matrix S S ℝ := 1 + (ctmcUniformizationRate Q)⁻¹ • Q
noncomputable def IsIrreducibleGenerator (Q : Matrix S S ℝ) : Prop := IsIrreducible (fun i j => ctmcUniformizationMatrix Q i j)

/-- Every pair of states is connected by a finite walk of strictly positive off-diagonal rates. -/
def IsOffDiagonalRateConnected (Q : Matrix S S ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) i j

private theorem ctmcGenerator_exit_nonneg (G : FiniteCTMCGenerator S) (i : S) : 0 ≤ -G.generator i i := by
  rw [G.diagonal_eq_neg_off_diagonal_sum i]
  simp only [neg_neg]
  exact Finset.sum_nonneg fun j hj => G.off_diagonal_nonnegative i j (Finset.ne_of_mem_erase (s := Finset.univ) (a := i) hj).symm
private theorem ctmcUniformizationRate_pos (G : FiniteCTMCGenerator S) : 0 < ctmcUniformizationRate G.generator := by
  unfold ctmcUniformizationRate
  have hs : 0 ≤ ∑ i : S, -G.generator i i := Finset.sum_nonneg fun i _ => ctmcGenerator_exit_nonneg G i
  linarith
private theorem ctmcUniformizationRate_gt_exit (G : FiniteCTMCGenerator S) (i : S) : -G.generator i i < ctmcUniformizationRate G.generator := by
  unfold ctmcUniformizationRate
  have hle : -G.generator i i ≤ ∑ k : S, -G.generator k k := by
    simpa using Finset.single_le_sum (fun k _ => ctmcGenerator_exit_nonneg G k) (Finset.mem_univ i)
  linarith
theorem uniformizationMatrix_diagonal_positive (G : FiniteCTMCGenerator S) (i : S) :
    0 < ctmcUniformizationMatrix G.generator i i := by
  let r := ctmcUniformizationRate G.generator
  have hr : 0 < r := ctmcUniformizationRate_pos G
  have hratio : (-G.generator i i) / r < 1 := by
    apply (div_lt_iff₀ hr).2
    simpa [r] using ctmcUniformizationRate_gt_exit G i
  have hentry : ctmcUniformizationMatrix G.generator i i =
      1 - (-G.generator i i) / r := by
    simp [ctmcUniformizationMatrix, r, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hentry]
  linarith

theorem uniformizationMatrix_offDiagonal_pos_iff (G : FiniteCTMCGenerator S)
    (i j : S) (hij : i ≠ j) :
    0 < ctmcUniformizationMatrix G.generator i j ↔ 0 < G.generator i j := by
  have hr : 0 < ctmcUniformizationRate G.generator := ctmcUniformizationRate_pos G
  simp only [ctmcUniformizationMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    if_neg hij, zero_add, smul_eq_mul]
  exact mul_pos_iff_of_pos_left (inv_pos.mpr hr)
theorem uniformizationMatrix_nonnegative (G : FiniteCTMCGenerator S) : ∀ i j, 0 ≤ ctmcUniformizationMatrix G.generator i j := by
  intro i j
  have hrate : 0 < ctmcUniformizationRate G.generator := ctmcUniformizationRate_pos G
  by_cases hij : i = j
  · subst j
    simp only [ctmcUniformizationMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
    have hdom := ctmcUniformizationRate_gt_exit G i
    have hdiv : (-G.generator i i) / ctmcUniformizationRate G.generator < 1 :=
      (div_lt_iff₀ hrate).2 (by simpa using hdom)
    have hs : (ctmcUniformizationRate G.generator)⁻¹ * G.generator i i = G.generator i i / ctmcUniformizationRate G.generator := by ring
    rw [hs]
    have hdiv' : -(G.generator i i / ctmcUniformizationRate G.generator) < 1 := by simpa [neg_div] using hdiv
    linarith
  · simp only [ctmcUniformizationMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, if_neg hij, zero_add, smul_eq_mul]
    exact mul_nonneg (le_of_lt (inv_pos.mpr hrate)) (G.off_diagonal_nonnegative i j hij)
theorem uniformizationMatrix_row_sum (G : FiniteCTMCGenerator S) (i : S) : ∑ j, ctmcUniformizationMatrix G.generator i j = 1 := by
  simp only [ctmcUniformizationMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs : ∑ j : S, (if i = j then (1 : ℝ) else 0) = 1 := by simp
  rw [hs, G.generator_row_sum i]
  simp
private def ctmcMatrixEntryCLM (i j : S) : Matrix S S ℝ →L[ℝ] ℝ := by
  let L : Matrix S S ℝ →ₗ[ℝ] ℝ := {
    toFun := fun M => M i j
    map_add' := by intro A B; rfl
    map_smul' := by intro c A; rfl
  }
  exact ⟨L, L.continuous_of_finiteDimensional⟩
private theorem ctmc_exp_generator_positive (G : FiniteCTMCGenerator S) (hI : IsIrreducibleGenerator G.generator) (i j : S) :
    0 < NormedSpace.exp G.generator i j := by
  let K := ctmcUniformizationMatrix G.generator
  let r := ctmcUniformizationRate G.generator
  have hr : 0 < r := ctmcUniformizationRate_pos G
  have hKnonneg : ∀ i j, 0 ≤ K i j := by intro i j; exact uniformizationMatrix_nonnegative G i j
  have hKpath : ∃ n : ℕ, 0 < n ∧ 0 < (K ^ n) i j := by
    obtain ⟨n, hn, hpos⟩ := hI.2 i j
    refine ⟨n, hn, ?_⟩
    rw [← transitionPower_eq_matrix_pow K n i j]
    exact hpos
  obtain ⟨n, hn, hKpos⟩ := hKpath
  have hseries : Summable (fun m : ℕ => (↑m.factorial : ℚ)⁻¹ • ((r : ℝ) • K) ^ m) :=
    NormedSpace.expSeries_summable' ((r : ℝ) • K)
  have hrow : Summable (fun m : ℕ => ((↑m.factorial : ℚ)⁻¹ • ((r : ℝ) • K) ^ m) i) := (Pi.summable.mp hseries) i
  have hent : Summable (fun m : ℕ => ((↑m.factorial : ℚ)⁻¹ • ((r : ℝ) • K) ^ m) i j) := (Pi.summable.mp hrow) j
  have hterms : ∀ m : ℕ, 0 ≤ ((↑m.factorial : ℚ)⁻¹ • ((r : ℝ) • K) ^ m) i j := by
    intro m
    have hp : 0 ≤ (K ^ m) i j := pow_entry_nonnegative K hKnonneg m i j
    simp only [Matrix.smul_apply, smul_eq_mul, smul_pow]
    positivity
  have hterm : 0 < ((↑n.factorial : ℚ)⁻¹ • ((r : ℝ) • K) ^ n) i j := by
    simp only [Matrix.smul_apply, smul_eq_mul, smul_pow]
    positivity
  have hexpK : 0 < NormedSpace.exp ((r : ℝ) • K) i j := by
    let E := ctmcMatrixEntryCLM i j
    change 0 < E (NormedSpace.exp ((r : ℝ) • K))
    rw [NormedSpace.exp_eq_tsum_rat]
    change 0 < E (∑' m : ℕ, (↑m.factorial : ℚ)⁻¹ • ((r : ℝ) • K) ^ m)
    rw [E.map_tsum hseries]
    change 0 < ∑' m : ℕ, ((↑m.factorial : ℚ)⁻¹ • ((r : ℝ) • K) ^ m) i j
    exact Summable.tsum_pos hent hterms n hterm
  have hdiag (c : ℝ) : c • (1 : Matrix S S ℝ) = Matrix.diagonal (fun _ : S => c) := by
    ext a b
    simp [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]
  have hQsplit : G.generator = (-r) • (1 : Matrix S S ℝ) + r • K := by
    change G.generator = (-r) • (1 : Matrix S S ℝ) + r • (1 + r⁻¹ • G.generator)
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    field_simp [ne_of_gt hr]; ring
  have hcomm : Commute ((-r) • (1 : Matrix S S ℝ)) (r • K) := by
    exact (Commute.one_left K).smul_left (-r) |>.smul_right r
  have hexpDiag : NormedSpace.exp ((-r) • (1 : Matrix S S ℝ)) = Real.exp (-r) • (1 : Matrix S S ℝ) := by
    calc
      NormedSpace.exp ((-r) • (1 : Matrix S S ℝ)) = NormedSpace.exp (Matrix.diagonal (fun _ : S => -r)) := by rw [hdiag]
      _ = Matrix.diagonal (fun _ : S => Real.exp (-r)) := by
        rw [Matrix.exp_diagonal]
        apply congrArg Matrix.diagonal
        funext x
        simpa using (congrFun Real.exp_eq_exp_ℝ (-r)).symm
      _ = Real.exp (-r) • (1 : Matrix S S ℝ) := (hdiag _).symm
  rw [hQsplit, Matrix.exp_add_of_commute _ _ hcomm, hexpDiag]
  have hmul : ((Real.exp (-r) • (1 : Matrix S S ℝ)) * NormedSpace.exp (r • K)) i j = Real.exp (-r) * NormedSpace.exp (r • K) i j := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
  rw [hmul]
  exact mul_pos (Real.exp_pos _) hexpK


theorem uniformizationMatrix_isTransitionKernel (G : FiniteCTMCGenerator S) :
    IsTransitionKernel (fun i j => ctmcUniformizationMatrix G.generator i j) := by
  constructor
  · intro i j
    constructor
    · exact uniformizationMatrix_nonnegative G i j
    · have hle : ctmcUniformizationMatrix G.generator i j ≤
          ∑ k : S, ctmcUniformizationMatrix G.generator i k := by
        simpa using Finset.single_le_sum
          (fun k _ => uniformizationMatrix_nonnegative G i k) (Finset.mem_univ j)
      rw [uniformizationMatrix_row_sum G i] at hle
      exact hle
  · intro i
    rw [tsum_fintype]
    exact uniformizationMatrix_row_sum G i

private theorem positive_matrix_power_walk
    (K : Matrix S S ℝ) (hK : ∀ i j, 0 ≤ K i j) :
    ∀ n i j, 0 < (K ^ n) i j → Relation.ReflTransGen (fun a b => 0 < K a b) i j := by
  intro n
  induction n with
  | zero =>
      intro i j h
      by_cases hij : i = j
      · subst j
        exact Relation.ReflTransGen.refl
      · simp [pow_zero, hij] at h
  | succ n ih =>
      intro i j h
      have hsum : 0 < ∑ k : S, (K ^ n) i k * K k j := by
        simpa [pow_succ, Matrix.mul_apply] using h
      have hterms : ∀ k ∈ Finset.univ, 0 ≤ (K ^ n) i k * K k j := by
        intro k hk
        exact mul_nonneg (pow_entry_nonnegative K hK n i k) (hK k j)
      obtain ⟨k, hk, hprod⟩ := (Finset.sum_pos_iff_of_nonneg hterms).mp (by simpa using hsum)
      have hleft0 : 0 ≤ (K ^ n) i k := pow_entry_nonnegative K hK n i k
      have hright0 : 0 ≤ K k j := hK k j
      have hleft : 0 < (K ^ n) i k := by
        rcases eq_or_lt_of_le hleft0 with hz | hp
        · have hzero : (K ^ n) i k * K k j = 0 := by rw [← hz]; simp
          linarith
        · exact hp
      have hright : 0 < K k j := by
        rcases eq_or_lt_of_le hright0 with hz | hp
        · have hzero : (K ^ n) i k * K k j = 0 := by rw [← hz]; simp
          linarith
        · exact hp
      exact (ih i k hleft).tail hright

private theorem positive_rate_walk_matrix_power
    (K Q : Matrix S S ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hdiag : ∀ i, 0 < K i i)
    (hedge : ∀ i j, i ≠ j → 0 < Q i j → 0 < K i j) :
    ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < Q a b) i j →
      ∃ n : ℕ, 0 < n ∧ 0 < (K ^ n) i j := by
  intro i j hwalk
  induction hwalk with
  | refl => exact ⟨1, by norm_num, by simpa using hdiag i⟩
  | @tail k j hpath hedgeQ ih =>
      obtain ⟨n, hn, hpow⟩ := ih
      have hKedge : 0 < K k j := hedge k j hedgeQ.1 hedgeQ.2
      refine ⟨n + 1, by omega, ?_⟩
      have hle : (K ^ n) i k * K k j ≤ (K ^ (n + 1)) i j := by
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.single_le_sum
          (fun l _ => mul_nonneg (pow_entry_nonnegative K hK n i l) (hK l j))
          (Finset.mem_univ k)
      exact lt_of_lt_of_le (mul_pos hpow hKedge) hle

private theorem uniformization_walk_to_rate_walk (G : FiniteCTMCGenerator S)
    {i j : S}
    (h : Relation.ReflTransGen
      (fun a b => 0 < ctmcUniformizationMatrix G.generator a b) i j) :
    Relation.ReflTransGen (fun a b => a ≠ b ∧ 0 < G.generator a b) i j := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail k j hpath hKedge ih =>
      by_cases hkj : k = j
      · subst j
        simpa using ih
      · exact ih.tail ⟨hkj, (uniformizationMatrix_offDiagonal_pos_iff G k j hkj).mp hKedge⟩

/-- Uniformization preserves irreducibility: its diagonal self-steps can be removed, and every
off-diagonal uniformization edge is exactly a positive generator rate. -/
theorem isIrreducibleGenerator_iff_offDiagonalRateConnected (G : FiniteCTMCGenerator S) :
    IsIrreducibleGenerator G.generator ↔ IsOffDiagonalRateConnected G.generator := by
  constructor
  · intro hI i j
    obtain ⟨n, hn, hpos⟩ := hI.2 i j
    have hpow : 0 < (ctmcUniformizationMatrix G.generator ^ n) i j := by
      simpa only [transitionPower_eq_matrix_pow (ctmcUniformizationMatrix G.generator) n i j] using hpos
    exact uniformization_walk_to_rate_walk G
      (positive_matrix_power_walk (ctmcUniformizationMatrix G.generator)
        (uniformizationMatrix_nonnegative G) n i j hpow)
  · intro hRate
    refine ⟨uniformizationMatrix_isTransitionKernel G, ?_⟩
    intro i j
    obtain ⟨n, hn, hpos⟩ := positive_rate_walk_matrix_power
      (ctmcUniformizationMatrix G.generator) G.generator
      (uniformizationMatrix_nonnegative G) (uniformizationMatrix_diagonal_positive G)
      (fun i j hij hq => (uniformizationMatrix_offDiagonal_pos_iff G i j hij).2 hq)
      i j (hRate i j)
    exact ⟨n, hn, by simpa only [transitionPower_eq_matrix_pow (ctmcUniformizationMatrix G.generator) n i j] using hpos⟩

private def ctmcVecMulCLM (v : S → ℝ) : Matrix S S ℝ →L[ℝ] S → ℝ := by
  let L : Matrix S S ℝ →ₗ[ℝ] S → ℝ := Matrix.vecMulBilin ℝ ℝ v
  exact ⟨L, L.continuous_of_finiteDimensional⟩
private theorem ctmc_vecMul_exp_smul_of_eq_zero (v : S → ℝ) (Q : Matrix S S ℝ) (h : Matrix.vecMul v Q = 0) (t : ℝ) :
    Matrix.vecMul v (NormedSpace.exp (t • Q)) = v := by
  have hpowQ : ∀ n : ℕ, 0 < n → Matrix.vecMul v (Q ^ n) = 0 := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      by_cases hn0 : n = 0
      · subst n; simpa using h
      · rw [ih (by omega)]
        simp
  have hpow : ∀ n : ℕ, Matrix.vecMul v ((t • Q) ^ n) = if n = 0 then v else 0 := by
    intro n
    rw [smul_pow, Matrix.vecMul_smul]
    by_cases hn : n = 0
    · subst n; simp [Matrix.vecMul_one]
    · have hp := hpowQ n (Nat.pos_of_ne_zero hn)
      simp [hn, hp]
  let C : Matrix S S ℝ →L[ℝ] S → ℝ := ctmcVecMulCLM v
  have hs : Summable (fun n : ℕ => (↑n.factorial : ℚ)⁻¹ • ((t : ℝ) • Q) ^ n) :=
    NormedSpace.expSeries_summable' ((t : ℝ) • Q)
  change C (NormedSpace.exp ((t : ℝ) • Q)) = v
  rw [NormedSpace.exp_eq_tsum_rat]
  change C (∑' n : ℕ, (↑n.factorial : ℚ)⁻¹ • ((t : ℝ) • Q) ^ n) = v
  rw [C.map_tsum hs]
  have hterm (n : ℕ) :
      C ((↑n.factorial : ℚ)⁻¹ • ((t : ℝ) • Q) ^ n) = if n = 0 then v else 0 := by
    change Matrix.vecMul v ((↑n.factorial : ℚ)⁻¹ • ((t : ℝ) • Q) ^ n) = _
    rw [Matrix.vecMul_smul, hpow n]
    cases n <;> simp
  simp_rw [hterm]
  simp


private theorem ctmc_stationary_to_generator (G : FiniteCTMCGenerator S) (v : S → ℝ)
    (h : Matrix.vecMul v (ctmcUniformizationMatrix G.generator) = v) : Matrix.vecMul v G.generator = 0 := by
  have hsub : Matrix.vecMul v (ctmcUniformizationMatrix G.generator - 1) = 0 := by
    rw [Matrix.vecMul_sub, Matrix.vecMul_one]
    exact sub_eq_zero.mpr h
  have hKsub : ctmcUniformizationMatrix G.generator - 1 = (ctmcUniformizationRate G.generator)⁻¹ • G.generator := by
    dsimp [ctmcUniformizationMatrix]
    abel
  rw [hKsub, Matrix.vecMul_smul] at hsub
  have hne : (ctmcUniformizationRate G.generator)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (ctmcUniformizationRate_pos G))
  exact (smul_eq_zero.mp hsub).resolve_left hne
private theorem ctmc_generator_stationary_to_uniformization (G : FiniteCTMCGenerator S) (v : S → ℝ)
    (h : Matrix.vecMul v G.generator = 0) : Matrix.vecMul v (ctmcUniformizationMatrix G.generator) = v := by
  simp [ctmcUniformizationMatrix, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one, h]


private theorem ctmc_transition_entry_le_one (G : FiniteCTMCGenerator S) (t : NNReal) (i j : S) :
    G.semigroup.transition t i j ≤ 1 := by
  have hle : G.semigroup.transition t i j ≤ ∑ k : S, G.semigroup.transition t i k := by
    simpa using Finset.single_le_sum (fun k _ => G.semigroup.nonnegative t i k) (Finset.mem_univ j)
  rw [G.semigroup.row_sum t i] at hle
  exact hle

private theorem ctmc_transition_tendsto_at_zero (G : FiniteCTMCGenerator S) :
    Tendsto (fun h : NNReal => G.semigroup.transition h)
      (𝓝[>] (0 : NNReal)) (𝓝 (1 : Matrix S S ℝ)) := by
  have hgen : Tendsto (fun h : NNReal => (h : ℝ)⁻¹ • (G.semigroup.transition h - 1))
      (𝓝[>] (0 : NNReal)) (𝓝 G.generator) := by
    simpa [IsGenerator] using G.generator_limit
  have hid : Tendsto (fun h : NNReal => (h : ℝ)) (𝓝[>] (0 : NNReal)) (𝓝 (0 : ℝ)) := by
    exact continuous_subtype_val.continuousAt.tendsto.comp
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hmul : Tendsto
      (fun h : NNReal => (h : ℝ) • ((h : ℝ)⁻¹ • (G.semigroup.transition h - 1)))
      (𝓝[>] (0 : NNReal)) (𝓝 ((0 : ℝ) • G.generator)) := hid.smul hgen
  have hsub : Tendsto (fun h : NNReal => G.semigroup.transition h - 1)
      (𝓝[>] (0 : NNReal)) (𝓝 (0 : Matrix S S ℝ)) := by
    have hEq : (fun h : NNReal => (h : ℝ) • ((h : ℝ)⁻¹ • (G.semigroup.transition h - 1))) =ᶠ[𝓝[>] (0 : NNReal)]
        (fun h => G.semigroup.transition h - 1) := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hne : h ≠ 0 := ne_of_gt hh
      simp [smul_smul, hne]
    simpa using hmul.congr' hEq
  simpa using hsub.add_const (1 : Matrix S S ℝ)

private theorem ctmc_transition_tendsto_at_zero_ge (G : FiniteCTMCGenerator S) :
    Tendsto (fun h : NNReal => G.semigroup.transition h)
      (𝓝[≥] (0 : NNReal)) (𝓝 (1 : Matrix S S ℝ)) := by
  have hpos := ctmc_transition_tendsto_at_zero G
  have hzero : Tendsto (fun h : NNReal => G.semigroup.transition h)
      (𝓝[{0}] (0 : NNReal)) (𝓝 (1 : Matrix S S ℝ)) := by
    rw [nhdsWithin_singleton]
    simpa [G.semigroup.at_zero] using
      (tendsto_pure_nhds (fun h : NNReal => G.semigroup.transition h) (0 : NNReal))
  have hset : Ioi (0 : NNReal) ∪ {0} = Ici 0 := by
    ext h
    constructor
    · intro hh
      rcases hh with hh | hh
      · exact le_of_lt hh
      · simpa [hh]
    · intro hh
      by_cases h0 : h = 0
      · exact Or.inr h0
      · have h0R : (h : ℝ) ≠ 0 := by exact_mod_cast h0
        exact Or.inl (by exact_mod_cast (lt_of_le_of_ne (NNReal.coe_nonneg h) (Ne.symm h0R)))
  rw [← hset, nhdsWithin_union]
  exact hpos.sup hzero

private def ctmcTransitionCurve (G : FiniteCTMCGenerator S) (t : ℝ) : Matrix S S ℝ :=
  G.semigroup.transition (Real.toNNReal t)

private theorem ctmc_transition_right_deriv (G : FiniteCTMCGenerator S) (x : ℝ) (hx : 0 ≤ x) :
    HasDerivWithinAt (ctmcTransitionCurve G)
      (G.generator * ctmcTransitionCurve G x) (Ici x) x := by
  apply (hasDerivWithinAt_iff_tendsto_slope).2
  have hset : Ici x \ {x} = Ioi x := by
    ext y
    simp [Set.Ici, Set.Ioi, lt_iff_le_and_ne, eq_comm]
  rw [hset]
  let h : ℝ → NNReal := fun y => Real.toNNReal (y - x)
  have hdelta : Tendsto (fun y : ℝ => y - x) (𝓝[Ioi x] x) (𝓝 (0 : ℝ)) := by
    have hid : Tendsto id (𝓝[Ioi x] x) (𝓝 x) :=
      (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)).mono_left nhdsWithin_le_nhds
    simpa using hid.sub_const x
  have hnn : Tendsto h (𝓝[Ioi x] x) (𝓝 (0 : NNReal)) := by
    simpa [h] using tendsto_real_toNNReal hdelta
  have hpos : ∀ᶠ y in 𝓝[Ioi x] x, h y ∈ Ioi (0 : NNReal) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hco : (h y : ℝ) = y - x := Real.coe_toNNReal _ (le_of_lt (sub_pos.mpr hy))
    exact NNReal.coe_pos.mp (by rw [hco]; exact sub_pos.mpr hy)
  have hmap : Tendsto h (𝓝[Ioi x] x) (𝓝[>] (0 : NNReal)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h hnn hpos
  have hgen : Tendsto (fun u : NNReal => (u : ℝ)⁻¹ • (G.semigroup.transition u - 1))
      (𝓝[>] (0 : NNReal)) (𝓝 G.generator) := by
    simpa [IsGenerator] using G.generator_limit
  have hmul : Tendsto
      (fun y : ℝ => ((h y : ℝ)⁻¹ • (G.semigroup.transition (h y) - 1)) *
        G.semigroup.transition (Real.toNNReal x))
      (𝓝[Ioi x] x) (𝓝 (G.generator * G.semigroup.transition (Real.toNNReal x))) :=
    (hgen.comp hmap).mul_const _
  have hSlope (y : ℝ) (hy : x < y) :
      slope (ctmcTransitionCurve G) x y =
        ((h y : ℝ)⁻¹ • (G.semigroup.transition (h y) - 1)) *
          G.semigroup.transition (Real.toNNReal x) := by
    have hy0 : 0 ≤ y := hx.trans hy.le
    have hh0 : 0 ≤ y - x := sub_nonneg.mpr hy.le
    have hsum : Real.toNNReal y = h y + Real.toNNReal x := by
      apply NNReal.coe_injective
      change (Real.toNNReal y : ℝ) = (Real.toNNReal (y - x) : ℝ) + (Real.toNNReal x : ℝ)
      rw [Real.coe_toNNReal y hy0, Real.coe_toNNReal (y - x) hh0, Real.coe_toNNReal x hx]
      ring
    have htransition : G.semigroup.transition (Real.toNNReal y) =
        G.semigroup.transition (h y) * G.semigroup.transition (Real.toNNReal x) := by
      rw [hsum, G.semigroup.compose]
    have hdiff : ctmcTransitionCurve G y - ctmcTransitionCurve G x =
        (G.semigroup.transition (h y) - 1) * G.semigroup.transition (Real.toNNReal x) := by
      simp only [ctmcTransitionCurve]
      rw [htransition]
      noncomm_ring
    have hco : (h y : ℝ) = y - x := Real.coe_toNNReal _ hh0
    rw [slope_def_module, hdiff, hco, ← smul_mul_assoc]
  have hEq : (fun y : ℝ => ((h y : ℝ)⁻¹ • (G.semigroup.transition (h y) - 1)) *
      G.semigroup.transition (Real.toNNReal x)) =ᶠ[𝓝[Ioi x] x]
      (fun y => slope (ctmcTransitionCurve G) x y) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hSlope y hy).symm
  exact hmul.congr' hEq

private theorem ctmc_transition_row_error_tendsto (G : FiniteCTMCGenerator S) (i : S) :
    Tendsto (fun h : NNReal => ∑ k, |G.semigroup.transition h i k - (1 : Matrix S S ℝ) i k|)
      (𝓝[≥] (0 : NNReal)) (𝓝 (0 : ℝ)) := by
  have hzero := ctmc_transition_tendsto_at_zero_ge G
  have hentry (k : S) : Tendsto
      (fun h : NNReal => |G.semigroup.transition h i k - (1 : Matrix S S ℝ) i k|)
      (𝓝[≥] (0 : NNReal)) (𝓝 (0 : ℝ)) := by
    have hi : Tendsto (fun h : NNReal => G.semigroup.transition h i)
        (𝓝[≥] (0 : NNReal)) (𝓝 ((1 : Matrix S S ℝ) i)) := tendsto_pi_nhds.1 hzero i
    have hij : Tendsto (fun h : NNReal => G.semigroup.transition h i k)
        (𝓝[≥] (0 : NNReal)) (𝓝 ((1 : Matrix S S ℝ) i k)) := tendsto_pi_nhds.1 hi k
    simpa using (hij.sub_const ((1 : Matrix S S ℝ) i k)).abs
  have hsum := tendsto_finsetSum Finset.univ (fun k _ => hentry k)
  simpa using hsum



private theorem ctmc_transition_continuousOn_nonneg (G : FiniteCTMCGenerator S) :
    ContinuousOn (ctmcTransitionCurve G) (Ici (0 : ℝ)) := by
  intro x hx
  rw [continuousWithinAt_iff_continuous_left_right]
  constructor
  · change Tendsto (ctmcTransitionCurve G) (𝓝[Ici (0 : ℝ) ∩ Iic x] x)
      (𝓝 (ctmcTransitionCurve G x))
    let h : ℝ → NNReal := fun y => Real.toNNReal (x - y)
    have hid : Tendsto id (𝓝[Ici (0 : ℝ) ∩ Iic x] x) (𝓝 x) :=
      (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)).mono_left nhdsWithin_le_nhds
    have hdelta : Tendsto (fun y : ℝ => x - y) (𝓝[Ici (0 : ℝ) ∩ Iic x] x) (𝓝 (0 : ℝ)) := by
      have hconst : Tendsto (fun _ : ℝ => x) (𝓝[Ici (0 : ℝ) ∩ Iic x] x) (𝓝 x) :=
        tendsto_const_nhds
      simpa using hconst.sub hid
    have hnn : Tendsto h (𝓝[Ici (0 : ℝ) ∩ Iic x] x) (𝓝 (0 : NNReal)) := by
      simpa [h] using tendsto_real_toNNReal hdelta
    have hnonneg : ∀ᶠ y in 𝓝[Ici (0 : ℝ) ∩ Iic x] x, h y ∈ Ici (0 : NNReal) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (h y).property
    have hmap : Tendsto h (𝓝[Ici (0 : ℝ) ∩ Iic x] x) (𝓝[≥] (0 : NNReal)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h hnn hnonneg
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    let D : NNReal → ℝ := fun u => ∑ k, |G.semigroup.transition u i k - (1 : Matrix S S ℝ) i k|
    have hD : Tendsto D (𝓝[≥] (0 : NNReal)) (𝓝 (0 : ℝ)) := by
      simpa [D] using ctmc_transition_row_error_tendsto G i
    have hDmap : Tendsto (fun y : ℝ => D (h y)) (𝓝[Ici (0 : ℝ) ∩ Iic x] x) (𝓝 (0 : ℝ)) := hD.comp hmap
    have hbound (y : ℝ) (hy : y ∈ Ici (0 : ℝ) ∩ Iic x) :
        |ctmcTransitionCurve G y i j - ctmcTransitionCurve G x i j| ≤ D (h y) := by
      rcases hy with ⟨hy0, hyx⟩
      let M : Matrix S S ℝ := G.semigroup.transition (Real.toNNReal y)
      have hsum : Real.toNNReal x = h y + Real.toNNReal y := by
        apply NNReal.coe_injective
        change (Real.toNNReal x : ℝ) = (Real.toNNReal (x - y) : ℝ) + (Real.toNNReal y : ℝ)
        rw [Real.coe_toNNReal x hx, Real.coe_toNNReal (x - y) (sub_nonneg.mpr hyx), Real.coe_toNNReal y hy0]
        ring
      have htransition : G.semigroup.transition (Real.toNNReal x) =
          G.semigroup.transition (h y) * M := by
        rw [hsum, G.semigroup.compose]
      have hdiff : ctmcTransitionCurve G x i j - ctmcTransitionCurve G y i j =
          ∑ k, (G.semigroup.transition (h y) i k - (1 : Matrix S S ℝ) i k) * M k j := by
        calc
          ctmcTransitionCurve G x i j - ctmcTransitionCurve G y i j =
              (G.semigroup.transition (h y) * M) i j - M i j := by
            dsimp [ctmcTransitionCurve]
            rw [htransition]
          _ = (G.semigroup.transition (h y) * M) i j - ((1 : Matrix S S ℝ) * M) i j := by
            congr 1
            simp
          _ = ∑ k, (G.semigroup.transition (h y) i k - (1 : Matrix S S ℝ) i k) * M k j := by
            rw [Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro k hk
            ring
      calc
        |ctmcTransitionCurve G y i j - ctmcTransitionCurve G x i j| =
            |∑ k, (G.semigroup.transition (h y) i k - (1 : Matrix S S ℝ) i k) * M k j| := by
          rw [abs_sub_comm, hdiff]
        _ ≤ ∑ k, |(G.semigroup.transition (h y) i k - (1 : Matrix S S ℝ) i k) * M k j| := by
          simpa using Finset.abs_sum_le_sum_abs
            (fun k => (G.semigroup.transition (h y) i k - (1 : Matrix S S ℝ) i k) * M k j) Finset.univ
        _ = ∑ k, |G.semigroup.transition (h y) i k - (1 : Matrix S S ℝ) i k| * M k j := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [abs_mul, abs_of_nonneg (G.semigroup.nonnegative (Real.toNNReal y) k j)]
        _ ≤ D (h y) := by
          dsimp [D]
          apply Finset.sum_le_sum
          intro k hk
          have hMle := ctmc_transition_entry_le_one G (Real.toNNReal y) k j
          have hxabs : 0 ≤ |G.semigroup.transition (h y) i k - (1 : Matrix S S ℝ) i k| := abs_nonneg _
          nlinarith [mul_le_mul_of_nonneg_left hMle hxabs]
    have hAbs : Tendsto
        (fun y : ℝ => |ctmcTransitionCurve G y i j - ctmcTransitionCurve G x i j|)
        (𝓝[Ici (0 : ℝ) ∩ Iic x] x) (𝓝 (0 : ℝ)) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDmap
      · exact Eventually.of_forall fun y => abs_nonneg _
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact hbound y hy
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    simpa [Real.norm_eq_abs] using hAbs
  · change Tendsto (ctmcTransitionCurve G) (𝓝[Ici (0 : ℝ) ∩ Ici x] x)
      (𝓝 (ctmcTransitionCurve G x))
    let h : ℝ → NNReal := fun y => Real.toNNReal (y - x)
    have hid : Tendsto id (𝓝[Ici (0 : ℝ) ∩ Ici x] x) (𝓝 x) :=
      (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)).mono_left nhdsWithin_le_nhds
    have hdelta : Tendsto (fun y : ℝ => y - x) (𝓝[Ici (0 : ℝ) ∩ Ici x] x) (𝓝 (0 : ℝ)) := by
      simpa using hid.sub_const x
    have hnn : Tendsto h (𝓝[Ici (0 : ℝ) ∩ Ici x] x) (𝓝 (0 : NNReal)) := by
      simpa [h] using tendsto_real_toNNReal hdelta
    have hnonneg : ∀ᶠ y in 𝓝[Ici (0 : ℝ) ∩ Ici x] x, h y ∈ Ici (0 : NNReal) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (h y).property
    have hmap : Tendsto h (𝓝[Ici (0 : ℝ) ∩ Ici x] x) (𝓝[≥] (0 : NNReal)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h hnn hnonneg
    have hT : Tendsto (fun y : ℝ => G.semigroup.transition (h y))
        (𝓝[Ici (0 : ℝ) ∩ Ici x] x) (𝓝 (1 : Matrix S S ℝ)) :=
      (ctmc_transition_tendsto_at_zero_ge G).comp hmap
    have hmul : Tendsto
        (fun y : ℝ => G.semigroup.transition (h y) * G.semigroup.transition (Real.toNNReal x))
        (𝓝[Ici (0 : ℝ) ∩ Ici x] x) (𝓝 (ctmcTransitionCurve G x)) := by
      simpa [ctmcTransitionCurve] using hT.mul_const (G.semigroup.transition (Real.toNNReal x))
    have hEq : (fun y : ℝ => G.semigroup.transition (h y) * G.semigroup.transition (Real.toNNReal x)) =ᶠ[𝓝[Ici (0 : ℝ) ∩ Ici x] x]
        ctmcTransitionCurve G := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      rcases hy with ⟨hy0, hyx⟩
      have hsum : Real.toNNReal y = h y + Real.toNNReal x := by
        apply NNReal.coe_injective
        change (Real.toNNReal y : ℝ) = (Real.toNNReal (y - x) : ℝ) + (Real.toNNReal x : ℝ)
        rw [Real.coe_toNNReal y hy0, Real.coe_toNNReal (y - x) (sub_nonneg.mpr hyx), Real.coe_toNNReal x hx]
        ring
      calc
        G.semigroup.transition (h y) * G.semigroup.transition (Real.toNNReal x) =
            G.semigroup.transition (h y + Real.toNNReal x) := (G.semigroup.compose _ _).symm
        _ = ctmcTransitionCurve G y := by rw [← hsum, ctmcTransitionCurve]
    exact hmul.congr' hEq

private theorem ctmc_exp_entry_right_deriv
    (G : FiniteCTMCGenerator S) (u : ℝ) (i j : S) :
    HasDerivAt (fun v : ℝ => NormedSpace.exp (v • (-G.generator)) i j)
      ((-G.generator * NormedSpace.exp (u • (-G.generator))) i j) u := by
  letI : NormedAddCommGroup ℝ := Real.normedAddCommGroup
  letI : NormedSpace ℝ ℝ := RCLike.toInnerProductSpaceReal.toNormedSpace
  letI : NormedAddCommGroup (Matrix S S ℝ) := Matrix.linftyOpNormedAddCommGroup
  letI : TopologicalSpace (Matrix S S ℝ) :=
    (Matrix.linftyOpNormedAddCommGroup.toPseudoMetricSpace.toUniformSpace).toTopologicalSpace
  letI : NormedSpace ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedSpace
  letI : NormedRing (Matrix S S ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix S S ℝ) := Matrix.linftyOpNormedAlgebra
  let E := NormedSpace.exp (u • (-G.generator))
  have hEop : HasDerivAt (fun v : ℝ => NormedSpace.exp (v • (-G.generator)))
      ((-G.generator) * E) u := by
    simpa [E] using (hasDerivAt_exp_smul_const' (-G.generator) u)
  let e : Matrix S S ℝ →ₗ[ℝ] ℝ :={toFun := fun A => A i j, map_add' := by intro A B; rfl, map_smul' := by intro c A; rfl}
  let eL : Matrix S S ℝ →L[ℝ] ℝ := e.toContinuousLinearMap
  have h := eL.hasFDerivAt.comp_hasDerivAt u hEop
  convert h using 1 <;> try rfl

private theorem ctmc_transition_entry_right_deriv
    (G : FiniteCTMCGenerator S) (x : ℝ) (hx : 0 ≤ x) (i j : S) :
    HasDerivWithinAt (fun y : ℝ => ctmcTransitionCurve G y i j)
      ((G.generator * ctmcTransitionCurve G x) i j) (Ici x) x := by
  have hP := ctmc_transition_right_deriv G x hx
  have hrow : HasDerivWithinAt (fun y : ℝ => ctmcTransitionCurve G y i)
      ((G.generator * ctmcTransitionCurve G x) i) (Ici x) x :=
    (hasDerivWithinAt_pi.1 hP) i
  exact (hasDerivWithinAt_pi.1 hrow) j





private theorem ctmc_transition_curve_eq_exp (G : FiniteCTMCGenerator S) (t : ℝ) (ht : 0 ≤ t) :
    ctmcTransitionCurve G t = NormedSpace.exp (t • G.generator) := by
  letI : NormedAddCommGroup ℝ := Real.normedAddCommGroup
  letI : NormedSpace ℝ ℝ := RCLike.toInnerProductSpaceReal.toNormedSpace
  let E : ℝ → Matrix S S ℝ := fun u => NormedSpace.exp (u • (-G.generator))
  let H : ℝ → Matrix S S ℝ := E * ctmcTransitionCurve G
  let P : ℝ → Matrix S S ℝ := ctmcTransitionCurve G
  have hrightEntry (u : ℝ) (hu : 0 ≤ u) (i j : S) :
      HasDerivWithinAt (fun v : ℝ => H v i j) 0 (Ici u) u := by
    let d : S → ℝ := fun k =>
      ((-G.generator * E u) i k) * P u k j + E u i k * (G.generator * P u) k j
    have hterm (k : S) : HasDerivWithinAt (fun v : ℝ => E v i k * P v k j) (d k) (Ici u) u := by
      have hE : HasDerivWithinAt (fun v : ℝ => E v i k)
          ((-G.generator * E u) i k) (Ici u) u :=
        (ctmc_exp_entry_right_deriv G u i k).hasDerivWithinAt
      have hP := ctmc_transition_entry_right_deriv G u hu k j
      exact hE.fun_mul hP
    have hsum : HasDerivWithinAt (fun v : ℝ => ∑ k : S, E v i k * P v k j)
        (∑ k : S, d k) (Ici u) u := by
      convert (HasDerivWithinAt.sum (u := Finset.univ) fun k _ => hterm k) using 1
      funext v
      simp [Finset.sum_apply]
    have hcommQ : Commute G.generator (u • (-G.generator)) := by
      simpa [smul_neg] using ((Commute.refl G.generator).smul_right u).neg_right
    have hcommE : Commute G.generator (E u) := by
      simpa [E] using hcommQ.exp_right
    have hcancel : (-G.generator * E u) * P u + E u * (G.generator * P u) = 0 := by
      calc
        (-G.generator * E u) * P u + E u * (G.generator * P u) =
            -(G.generator * E u * P u) + E u * (G.generator * P u) := by noncomm_ring
        _ = -(E u * G.generator * P u) + E u * (G.generator * P u) := by rw [hcommE.eq]
        _ = 0 := by noncomm_ring
    have hsum_cancel : ∑ k : S, d k = 0 := by
      calc
        ∑ k : S, d k = (((-G.generator * E u) * P u + E u * (G.generator * P u)) i j) := by
          simp [d, Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
        _ = 0 := by simpa using congrArg (fun A : Matrix S S ℝ => A i j) hcancel
    have hentry : (fun v : ℝ => H v i j) = fun v => ∑ k : S, E v i k * P v k j := by
      funext v
      simp [H, P, Matrix.mul_apply]
    simpa only [hentry] using hsum.congr_deriv hsum_cancel
  have hright (u : ℝ) (hu : 0 ≤ u) : HasDerivWithinAt H 0 (Ici u) u := by
    apply hasDerivWithinAt_pi.2
    intro i
    apply hasDerivWithinAt_pi.2
    intro j
    exact hrightEntry u hu i j
  have hExpCont : Continuous E := by
    dsimp [E]
    exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hPcont : ContinuousOn (ctmcTransitionCurve G) (Icc (0 : ℝ) t) :=
    (ctmc_transition_continuousOn_nonneg G).mono (by intro u hu; exact hu.1)
  have hHcont : ContinuousOn H (Icc (0 : ℝ) t) := hExpCont.continuousOn.mul hPcont
  have hHconst : ∀ u ∈ Icc (0 : ℝ) t, H u = H 0 :=
    constant_of_has_deriv_right_zero hHcont (fun u hu => hright u hu.1)
  have hHt : H t = 1 := by
    have h := hHconst t ⟨ht, le_rfl⟩
    simpa [H, E, P, ctmcTransitionCurve, G.semigroup.at_zero] using h
  have hHm : NormedSpace.exp (t • (-G.generator)) * ctmcTransitionCurve G t = 1 := by
    simpa [H, E, P] using hHt
  have hcommQ : Commute G.generator (t • (-G.generator)) := by
    simpa [smul_neg] using ((Commute.refl G.generator).smul_right t).neg_right
  have hcomm : Commute (t • G.generator) (t • (-G.generator)) := hcommQ.smul_left t
  have hExpInv : NormedSpace.exp (t • G.generator) * NormedSpace.exp (t • (-G.generator)) = 1 := by
    calc
      NormedSpace.exp (t • G.generator) * NormedSpace.exp (t • (-G.generator)) =
          NormedSpace.exp (t • G.generator + t • (-G.generator)) :=
        (NormedSpace.exp_add_of_commute hcomm).symm
      _ = 1 := by simp [smul_neg]
  calc
    ctmcTransitionCurve G t = (1 : Matrix S S ℝ) * ctmcTransitionCurve G t := by simp
    _ = (NormedSpace.exp (t • G.generator) * NormedSpace.exp (t • (-G.generator))) *
        ctmcTransitionCurve G t := by rw [hExpInv]
    _ = NormedSpace.exp (t • G.generator) *
        (NormedSpace.exp (t • (-G.generator)) * ctmcTransitionCurve G t) := by rw [Matrix.mul_assoc]
    _ = NormedSpace.exp (t • G.generator) := by rw [hHm, Matrix.mul_one]

/-- The transition semigroup of a finite CTMC is determined by its generator. -/
theorem FiniteCTMCGenerator.transition_eq_exp (G : FiniteCTMCGenerator S) (t : NNReal) :
    G.semigroup.transition t = NormedSpace.exp ((t : ℝ) • G.generator) := by
  simpa [ctmcTransitionCurve] using
    ctmc_transition_curve_eq_exp G (t : ℝ) (NNReal.coe_nonneg t)

private theorem ctmc_transition_nat_eq_pow (G : FiniteCTMCGenerator S) (m : ℕ) :
    G.semigroup.transition (m : NNReal) = (G.semigroup.transition 1) ^ m := by
  induction m with
  | zero => simp [G.semigroup.at_zero]
  | succ m ih =>
      calc
        G.semigroup.transition ((m + 1 : ℕ) : NNReal) = G.semigroup.transition ((m : NNReal) + 1) := by norm_num
        _ = G.semigroup.transition (m : NNReal) * G.semigroup.transition 1 := G.semigroup.compose _ _
        _ = (G.semigroup.transition 1) ^ m * G.semigroup.transition 1 := by rw [ih]
        _ = (G.semigroup.transition 1) ^ (m + 1) := by simp [pow_succ]


/-- Every finite irreducible CTMC has a unique stationary law and converges to it.
Uniformization makes the sampled transition matrix strictly positive; the discrete-time
convergence result then controls integer times, while stochasticity controls the residual. -/
@[book_ref "ps-u2-thm-ctmc-conv"]
theorem finite_irreducible_ctmc_convergence (G : FiniteCTMCGenerator S) [Nonempty S]
    (hI : IsIrreducibleGenerator G.generator) :
    ∃ π : S → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i) = 1 ∧
      Matrix.vecMul π G.generator = 0 ∧
      (∀ ρ : S → ℝ, (∀ i, 0 ≤ ρ i) → (∑ i, ρ i) = 1 →
        Matrix.vecMul ρ G.generator = 0 → ρ = π) ∧
      (∀ i, 0 < π i) ∧
      ∀ i j, Filter.Tendsto (fun t : NNReal => G.semigroup.transition t i j)
        atTop (nhds (π j)) := by
  let K := ctmcUniformizationMatrix G.generator
  have hKirr : IsIrreducible (fun i j => K i j) := by
    refine ⟨?_, ?_⟩
    · simpa [K] using uniformizationMatrix_isTransitionKernel G
    · simpa [K, IsIrreducibleGenerator] using hI.2
  obtain ⟨π, hπ, _hπunique⟩ := finite_irreducible_stationary_law K hKirr
  have hπnonneg : ∀ i, 0 ≤ π i := hπ.1
  have hπsum : (∑ i, π i) = 1 := hπ.2.1
  have hπK : Matrix.vecMul π K = π := hπ.2.2.1
  have hπpos : ∀ i, 0 < π i := hπ.2.2.2
  have hπQ : Matrix.vecMul π G.generator = 0 := by
    exact ctmc_stationary_to_generator G π (by simpa [K] using hπK)
  have hπtrans (t : NNReal) : Matrix.vecMul π (G.semigroup.transition t) = π := by
    rw [FiniteCTMCGenerator.transition_eq_exp G t]
    simpa using ctmc_vecMul_exp_smul_of_eq_zero π G.generator hπQ (t : ℝ)
  have hP1pos : ∀ i j, 0 < G.semigroup.transition 1 i j := by
    intro i j
    rw [FiniteCTMCGenerator.transition_eq_exp G 1]
    simpa using ctmc_exp_generator_positive G hI i j
  let P := G.semigroup.transition (1 : NNReal)
  have hπP (j : S) : ∑ i, π i * P i j = π j := by
    simpa only [Matrix.vecMul_apply_eq_sum] using congrFun (hπtrans 1) j
  have hpowConv (i j : S) :
      Filter.Tendsto (fun m : ℕ => (P ^ m) i j) atTop (nhds (π j)) := by
    apply finite_stochastic_matrix_power_tendsto_of_positive_power P
      (fun i j => G.semigroup.nonnegative 1 i j)
      (fun i => G.semigroup.row_sum 1 i) π hπsum hπP 1 ?_ i j
    intro i j
    simpa [P, pow_one] using hP1pos i j
  have hfloor : @Filter.Tendsto NNReal ℕ (fun t : NNReal => Nat.floor t)
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro m
    filter_upwards [Filter.eventually_ge_atTop (m : NNReal)] with t ht
    exact Nat.le_floor ht
  have hconvergence : ∀ i j,
      Filter.Tendsto (fun t : NNReal => G.semigroup.transition t i j)
        atTop (nhds (π j)) := by
    intro i j
    let D : ℕ → ℝ := fun m => ∑ k, |(P ^ m) i k - π k|
    have hentryAbs (k : S) :
        Filter.Tendsto (fun m : ℕ => |(P ^ m) i k - π k|) atTop (nhds 0) := by
      have h := (hpowConv i k).sub_const (π k)
      simpa using h.abs
    have hD : Filter.Tendsto D atTop (nhds 0) := by
      have hsum := tendsto_finsetSum Finset.univ (fun k _ => hentryAbs k)
      simpa [D] using hsum
    have hDfloor :
        Filter.Tendsto (fun t : NNReal => D (Nat.floor t)) atTop (nhds 0) :=
      hD.comp hfloor
    let n : NNReal → ℕ := fun t => Nat.floor t
    let r : NNReal → NNReal := fun t => t - (n t : NNReal)
    have hdecomp (t : NNReal) : (n t : NNReal) + r t = t := by
      exact add_tsub_cancel_of_le
        (by simpa [n] using Nat.floor_le (show 0 ≤ t by positivity))
    have htransitionDecomp (t : NNReal) :
        G.semigroup.transition t = (P ^ n t) * G.semigroup.transition (r t) := by
      calc
        G.semigroup.transition t =
            G.semigroup.transition (((n t : ℕ) : NNReal) + r t) := by exact congrArg G.semigroup.transition (hdecomp t).symm
        _ = G.semigroup.transition ((n t : ℕ) : NNReal) *
            G.semigroup.transition (r t) := G.semigroup.compose _ _
        _ = (P ^ n t) * G.semigroup.transition (r t) := by
          rw [ctmc_transition_nat_eq_pow G (n t)]
    have hdeviation (t : NNReal) :
        |G.semigroup.transition t i j - π j| ≤ D (n t) := by
      let M := G.semigroup.transition (r t)
      have hπM : Matrix.vecMul π M = π := hπtrans (r t)
      have hπsumM : ∑ k, π k * M k j = π j := by
        simpa only [Matrix.vecMul_apply_eq_sum] using congrFun hπM j
      have hEq : G.semigroup.transition t i j - π j =
          ∑ k, ((P ^ n t) i k - π k) * M k j := by
        calc
          G.semigroup.transition t i j - π j =
              ∑ k, (P ^ n t) i k * M k j - ∑ k, π k * M k j := by
            rw [htransitionDecomp t, Matrix.mul_apply, hπsumM]
          _ = ∑ k, ((P ^ n t) i k - π k) * M k j := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro k hk
            ring
      rw [hEq]
      calc
        |∑ k, ((P ^ n t) i k - π k) * M k j| ≤
            ∑ k, |((P ^ n t) i k - π k) * M k j| := by
          simpa using Finset.abs_sum_le_sum_abs
            (fun k => ((P ^ n t) i k - π k) * M k j) Finset.univ
        _ = ∑ k, |(P ^ n t) i k - π k| * M k j := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [abs_mul, abs_of_nonneg (G.semigroup.nonnegative (r t) k j)]
        _ ≤ D (n t) := by
          dsimp [D]
          apply Finset.sum_le_sum
          intro k hk
          have hMle := ctmc_transition_entry_le_one G (r t) k j
          have hx : 0 ≤ |(P ^ n t) i k - π k| := abs_nonneg _
          nlinarith [mul_le_mul_of_nonneg_left hMle hx]
    have herror :
        Filter.Tendsto (fun t : NNReal => |G.semigroup.transition t i j - π j|)
          atTop (nhds 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hDfloor
        (show (fun t : NNReal => (0 : ℝ)) ≤
          (fun t => |G.semigroup.transition t i j - π j|) from
          fun t => abs_nonneg _)
        (show (fun t : NNReal => |G.semigroup.transition t i j - π j|) ≤
          (fun t => D (Nat.floor t)) from
          fun t => by simpa [n] using hdeviation t)
    apply (tendsto_iff_norm_sub_tendsto_zero).2
    simpa [Real.norm_eq_abs] using herror
  refine ⟨π, hπnonneg, hπsum, hπQ, ?_, hπpos, hconvergence⟩
  intro ρ _hρnonneg hρsum hρQ
  have hρK : Matrix.vecMul ρ K = ρ :=
    ctmc_generator_stationary_to_uniformization G ρ hρQ
  have heq : π = ρ :=
    irreducible_stationary_unique K hKirr π ρ hπsum hρsum hπK hρK
  exact heq.symm
end FiniteCTMCConvergence
end ProbabilityStatistics.StochasticProcesses

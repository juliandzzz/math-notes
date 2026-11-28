module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace DifferentialEquations.HyperbolicDynamicsAndKam

open Set Filter MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Topology BigOperators

/-- A homeomorphism conjugates two maps when it intertwines their actions. -/
@[book_ref "p8-hd-def-chaos"]
def IsTopologicalConjugacy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → X) (g : Y → Y) : Prop :=
  ∃ h : X ≃ₜ Y, ∀ x, h (f x) = g (h x)

/-- Every pair of nonempty open sets has a positive-time orbit connection. -/
@[book_ref "p8-hd-def-chaos"]
def TopologicallyTransitive {X : Type*} [TopologicalSpace X] (f : X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ n : ℕ, 1 ≤ n ∧ ∃ x ∈ U, (f^[n]) x ∈ V

/-- Every sufficiently large time connects any two nonempty open sets. -/
@[book_ref "p8-hd-def-chaos"]
def TopologicallyMixing {X : Type*} [TopologicalSpace X] (f : X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ x ∈ U, (f^[n]) x ∈ V

/-- A map has sensitive dependence if arbitrarily close initial points eventually
separate by one fixed positive distance. -/
@[book_ref "p8-hd-def-chaos"]
def HasSensitiveDependence {X : Type*} [MetricSpace X] (f : X → X) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ε, 0 < ε →
    ∃ y, dist x y < ε ∧ ∃ n : ℕ, δ ≤ dist ((f^[n]) x) ((f^[n]) y)

/-- The periodic points of a discrete-time map. -/
@[book_ref "p8-hd-def-chaos"]
def periodicPoints {X : Type*} (f : X → X) : Set X :=
  {x | ∃ n : ℕ, 1 ≤ n ∧ (f^[n]) x = x}

/-- Devaney chaos on an infinite metric space: transitivity and dense periodic points. -/
@[book_ref "p8-hd-def-chaos"]
def IsDevaneyChaotic {X : Type*} [MetricSpace X] (f : X → X) : Prop :=
  Infinite X ∧ TopologicallyTransitive f ∧ Dense (periodicPoints f)

/-- A two-sided binary symbolic sequence. -/
@[book_ref "p8-hd-def-shift"]
abbrev SymbolicSequence := ℤ → Bool

/-- The left shift on two-sided binary sequences. -/
@[book_ref "p8-hd-def-shift"]
def leftShift (ω : SymbolicSequence) : SymbolicSequence := fun k => ω (k + 1)

/-- The inverse, right shift. -/
@[book_ref "p8-hd-def-shift"]
def rightShift (ω : SymbolicSequence) : SymbolicSequence := fun k => ω (k - 1)

/-- The coordinate weight defining the two-sided symbolic metric. -/
@[book_ref "p8-hd-def-shift"]
noncomputable def symbolicWeight (k : ℤ) : ℝ := (1 / 2 : ℝ) ^ k.natAbs

/-- The weighted indicator of a disagreement at coordinate `k`. -/
@[book_ref "p8-hd-def-shift"]
noncomputable def dSigmaTerm (ω η : SymbolicSequence) (k : ℤ) : ℝ :=
  symbolicWeight k * (if ω k = η k then 0 else 1)

/-- The product metric on the full two-sided binary shift. -/
@[book_ref "p8-hd-def-shift"]
noncomputable def dSigma (ω η : SymbolicSequence) : ℝ :=
  ∑' k : ℤ, dSigmaTerm ω η k

/-- The weights form a summable family on the integer lattice. -/
@[book_ref "p8-hd-thm-shift-chaos"]
theorem symbolicWeight_summable : Summable symbolicWeight := by
  have hAbsPos (n : ℕ) : Int.natAbs ((n : ℤ) + 1) = n + 1 := by
    exact_mod_cast (Int.natAbs_of_nonneg (show (0 : ℤ) ≤ (n : ℤ) + 1 by omega))
  have hAbsNeg (n : ℕ) : Int.natAbs (-1 + -(n : ℤ)) = n + 1 := by
    rw [show -1 + -(n : ℤ) = -((n : ℤ) + 1) by ring]
    rw [Int.natAbs_neg, hAbsPos]
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n * (1 / 2)) :=
    summable_geometric_two.mul_right (1 / 2 : ℝ)
  refine Summable.of_add_one_of_neg_add_one ?_ ?_
  · simpa [symbolicWeight, hAbsPos, pow_succ, mul_comm] using hgeom
  · simpa [symbolicWeight, hAbsNeg, pow_succ, mul_comm] using hgeom

/-- For fixed sequences, the weighted disagreement terms are summable. -/
@[book_ref "p8-hd-thm-shift-chaos"]
theorem dSigmaTerm_summable (ω η : SymbolicSequence) : Summable (dSigmaTerm ω η) := by
  refine symbolicWeight_summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
  · dsimp [dSigmaTerm, symbolicWeight]
    positivity
  · by_cases h : ω k = η k
    · simp [dSigmaTerm, h]
      change 0 ≤ (1 / 2 : ℝ) ^ k.natAbs
      positivity
    · simp [dSigmaTerm, h]

/-- The coordinate disagreement indicator obeys the triangle inequality. -/
@[book_ref "p8-hd-thm-shift-chaos"]
theorem bitDisagreement_triangle (a b c : Bool) :
    (if a = c then (0 : ℝ) else 1) ≤
      (if a = b then 0 else 1) + (if b = c then 0 else 1) := by
  cases a <;> cases b <;> cases c <;> norm_num

/-- The symbolic product metric is nonnegative and symmetric. -/
@[book_ref "p8-hd-thm-shift-chaos"]
theorem dSigma_nonneg (ω η : SymbolicSequence) : 0 ≤ dSigma ω η := by
  apply tsum_nonneg
  intro k
  dsimp [dSigmaTerm, symbolicWeight]
  positivity

@[simp, book_ref "p8-hd-thm-shift-chaos"]
theorem dSigma_self (ω : SymbolicSequence) : dSigma ω ω = 0 := by
  simp [dSigma, dSigmaTerm]

@[book_ref "p8-hd-thm-shift-chaos"]
theorem dSigma_comm (ω η : SymbolicSequence) : dSigma ω η = dSigma η ω := by
  simp [dSigma, dSigmaTerm, eq_comm]

/-- The weighted product distance satisfies the triangle inequality. -/
@[book_ref "p8-hd-thm-shift-chaos"]
theorem dSigma_triangle (ω η ξ : SymbolicSequence) :
    dSigma ω ξ ≤ dSigma ω η + dSigma η ξ := by
  have h13 := dSigmaTerm_summable ω ξ
  have h12 := dSigmaTerm_summable ω η
  have h23 := dSigmaTerm_summable η ξ
  calc
    dSigma ω ξ = ∑' k, dSigmaTerm ω ξ k := rfl
    _ ≤ ∑' k, (dSigmaTerm ω η k + dSigmaTerm η ξ k) := by
      apply h13.tsum_le_tsum
      · intro k
        have hb := bitDisagreement_triangle (ω k) (η k) (ξ k)
        have hw : 0 ≤ symbolicWeight k := by
          dsimp [symbolicWeight]
          positivity
        change symbolicWeight k * (if ω k = ξ k then 0 else 1) ≤
          symbolicWeight k * (if ω k = η k then 0 else 1) +
            symbolicWeight k * (if η k = ξ k then 0 else 1)
        calc
          symbolicWeight k * (if ω k = ξ k then 0 else 1) ≤
              symbolicWeight k * ((if ω k = η k then 0 else 1) +
                (if η k = ξ k then 0 else 1)) := mul_le_mul_of_nonneg_left hb hw
          _ = _ := by rw [mul_add]
      · exact h12.add h23
    _ = dSigma ω η + dSigma η ξ := by
      rw [h12.tsum_add h23]
      rfl

/-- The weighted product distance separates distinct sequences. -/
@[book_ref "p8-hd-thm-shift-chaos"]
theorem dSigma_eq_zero_iff (ω η : SymbolicSequence) : dSigma ω η = 0 ↔ ω = η := by
  constructor
  · intro h
    funext k
    by_contra hne
    have hpos : 0 < dSigmaTerm ω η k := by
      dsimp [dSigmaTerm, symbolicWeight]
      simp [hne]
    have hle : dSigmaTerm ω η k ≤ dSigma ω η := by
      have hs := dSigmaTerm_summable ω η
      have hs' := hs.sum_le_tsum ({k} : Finset ℤ) (by
        intro j hj
        dsimp [dSigmaTerm, symbolicWeight]
        split_ifs <;> positivity)
      simpa [dSigma] using hs'
    rw [h] at hle
    exact (not_lt_of_ge hle) hpos
  · rintro rfl
    simp
/-- Every weighted disagreement term is bounded by its coordinate weight. -/
@[book_ref "p8-hd-thm-shift-chaos"]
theorem dSigmaTerm_le_weight (ω η : SymbolicSequence) (k : ℤ) :
    dSigmaTerm ω η k ≤ symbolicWeight k := by
  by_cases h : ω k = η k
  · simpa [dSigmaTerm, h] using (show 0 ≤ symbolicWeight k by
      dsimp [symbolicWeight]
      positivity)
  · simp [dSigmaTerm, h]


/-- Each coordinate disagreement contributes its weight to the product distance. -/
@[book_ref "p8-hd-thm-shift-chaos"]
theorem dSigma_ge_weight_of_ne (ω η : SymbolicSequence) (k : ℤ) (h : ω k ≠ η k) :
    symbolicWeight k ≤ dSigma ω η := by
  have hterm : dSigmaTerm ω η k = symbolicWeight k := by
    simp [dSigmaTerm, h]
  rw [← hterm]
  have hs := dSigmaTerm_summable ω η
  have hle := hs.sum_le_tsum ({k} : Finset ℤ) (by
    intro j hj
    dsimp [dSigmaTerm, symbolicWeight]
    split_ifs <;> positivity)
  simpa [dSigma] using hle

/-- A finite-set complement subtype and the corresponding nonmembership subtype have the same sum. -/
@[book_ref "p8-hd-thm-shift-chaos"]
theorem tsum_complement_subtype_eq (F : Finset ℤ) (f : ℤ → ℝ) :
    (∑' k : {k // k ∈ (F : Set ℤ)ᶜ}, f k) = ∑' k : {k // k ∉ F}, f k := by
  let e : {k // k ∈ (F : Set ℤ)ᶜ} ≃ {k // k ∉ F} :=
    Equiv.subtypeEquivRight (fun k => by simp)
  calc
    (∑' k : {k // k ∈ (F : Set ℤ)ᶜ}, f k) = ∑' k : {k // k ∈ (F : Set ℤ)ᶜ}, f (e k) := by
      apply tsum_congr
      intro k
      rfl
    _ = ∑' k : {k // k ∉ F}, f k := e.tsum_eq (fun k => f k)

/-- The distance is bounded by the weights outside any finite agreement set. -/
@[book_ref "p8-hd-thm-shift-chaos"]
theorem dSigma_le_weight_tail (ω η : SymbolicSequence) (F : Finset ℤ)
    (h : ∀ k ∈ F, ω k = η k) :
    dSigma ω η ≤ ∑' k : {k // k ∉ F}, symbolicWeight k := by
  have hs : Summable (dSigmaTerm ω η) := dSigmaTerm_summable ω η
  have hsum : ∑ k ∈ F, dSigmaTerm ω η k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [dSigmaTerm, h k hk]
  have hdecomp := hs.sum_add_tsum_compl (s := F)
  have hdecomp' : dSigma ω η = ∑' k : {k // k ∉ F}, dSigmaTerm ω η k := by
    rw [dSigma]
    calc
      (∑' k : ℤ, dSigmaTerm ω η k) =
          (∑ k ∈ F, dSigmaTerm ω η k) + ∑' k : {k // k ∉ F}, dSigmaTerm ω η k := by
        calc
          (∑' k : ℤ, dSigmaTerm ω η k) =
              (∑ k ∈ F, dSigmaTerm ω η k) + ∑' k : {k // k ∈ (F : Set ℤ)ᶜ}, dSigmaTerm ω η k := hdecomp.symm
          _ = _ := by rw [tsum_complement_subtype_eq]
      _ = ∑' k : {k // k ∉ F}, dSigmaTerm ω η k := by rw [hsum, zero_add]
  calc
    dSigma ω η = ∑' k : {k // k ∉ F}, dSigmaTerm ω η k := hdecomp'
    _ ≤ ∑' k : {k // k ∉ F}, symbolicWeight k := by
      calc
        (∑' k : {k // k ∉ F}, dSigmaTerm ω η k) =
            ∑' k : {k // k ∈ (F : Set ℤ)ᶜ}, dSigmaTerm ω η k := (tsum_complement_subtype_eq F _).symm
        _ ≤ ∑' k : {k // k ∈ (F : Set ℤ)ᶜ}, symbolicWeight k :=
          (hs.subtype ((F : Set ℤ)ᶜ)).tsum_le_tsum
            (fun k => dSigmaTerm_le_weight ω η k) (symbolicWeight_summable.subtype ((F : Set ℤ)ᶜ))
        _ = ∑' k : {k // k ∉ F}, symbolicWeight k := tsum_complement_subtype_eq F _

/-- The weight left outside a suitable finite set can be made arbitrarily small. -/
@[book_ref "p8-hd-thm-shift-chaos"]
theorem exists_finite_weight_tail_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset ℤ, (∑' k : {k // k ∉ F}, symbolicWeight k) < ε := by
  have htend : Tendsto (fun F : Finset ℤ => ∑' k : {k // k ∉ F}, symbolicWeight k)
      atTop (𝓝 0) := tendsto_tsum_compl_atTop_zero symbolicWeight
  have hEvent : ∀ᶠ F : Finset ℤ in atTop,
      (∑' k : {k // k ∉ F}, symbolicWeight k) < ε :=
    (tendsto_order.1 htend).2 ε hε
  exact hEvent.exists

/-- The explicit metric has exactly the product topology on binary sequences. -/
@[book_ref "p8-hd-def-shift"]
theorem dSigma_isOpen_iff (s : Set SymbolicSequence) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, dSigma x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨v, ⟨U, F, hU, rfl⟩, hxv, hvs⟩ :
        ∃ v ∈ { S : Set SymbolicSequence | ∃ (U : ℤ → Set Bool) (F : Finset ℤ),
          (∀ i, i ∈ F → U i ∈ { t : Set Bool | IsOpen t }) ∧
            S = (F : Set ℤ).pi U }, x ∈ v ∧ v ⊆ s :=
      (isTopologicalBasis_pi fun _ => isTopologicalBasis_opens).exists_subset_of_mem_open hx hs
    simp only [Set.mem_pi, Finset.mem_coe] at hxv
    let m := F.sup Int.natAbs
    refine ⟨(1 / 2 : ℝ) ^ (m + 1), by positivity, fun y hy => hvs ?_⟩
    have hxy : ∀ k ∈ F, y k = x k := by
      intro k hk
      by_contra hne
      have hkbound : k.natAbs ≤ m := by
        exact Finset.le_sup hk
      have hpow : k.natAbs ≤ m + 1 := Nat.le_succ_of_le hkbound
      have hweight : (1 / 2 : ℝ) ^ (m + 1) ≤ symbolicWeight k := by
        dsimp [symbolicWeight, m]
        have hsplit : F.sup Int.natAbs + 1 = k.natAbs + (F.sup Int.natAbs + 1 - k.natAbs) := by omega
        rw [hsplit, pow_add]
        calc
          (1 / 2 : ℝ) ^ k.natAbs * (1 / 2 : ℝ) ^ (F.sup Int.natAbs + 1 - k.natAbs) ≤
              (1 / 2 : ℝ) ^ k.natAbs * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
          _ = (1 / 2 : ℝ) ^ k.natAbs := by simp
      have hcoord : symbolicWeight k ≤ dSigma x y :=
        dSigma_ge_weight_of_ne x y k (Ne.symm hne)
      linarith
    have hyv : y ∈ (F : Set ℤ).pi U := by
      simp only [Set.mem_pi, Finset.mem_coe]
      intro k hk
      rw [hxy k hk]
      exact hxv k hk
    exact hyv
  · intro h
    have hBall : ∀ x ∈ s, ∃ ε > 0, ∀ y, dSigma x y < ε → y ∈ s := h
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨ε, hε, hball⟩ := hBall x hx
    obtain ⟨F, hF⟩ := exists_finite_weight_tail_lt ε hε
    let C : Set SymbolicSequence := (F : Set ℤ).pi (fun k => ({x k} : Set Bool))
    have hCopen : IsOpen C := by
      dsimp [C]
      apply isOpen_set_pi F.finite_toSet
      intro k hk
      exact isOpen_discrete _
    have hxC : x ∈ C := by
      simp [C]
    have hCs : C ⊆ s := by
      intro y hy
      have hycoord : ∀ k ∈ F, y k = x k := by
        simpa only [C, Set.mem_pi, Finset.mem_coe, Set.mem_singleton_iff] using hy
      have hagree : ∀ k ∈ F, x k = y k := fun k hk => (hycoord k hk).symm
      exact hball y ((dSigma_le_weight_tail x y F hagree).trans_lt hF)
    exact Filter.mem_of_superset (hCopen.mem_nhds hxC) hCs

/-- The explicit weighted product distance bundled with the product topology. -/
@[instance_reducible, book_ref "p8-hd-def-shift"]
noncomputable def dSigmaMetric : MetricSpace SymbolicSequence :=
  MetricSpace.ofDistTopology dSigma dSigma_self dSigma_comm dSigma_triangle
    dSigma_isOpen_iff (fun ω η h => (dSigma_eq_zero_iff ω η).mp h)


/-- The full two-sided Bernoulli shift is a homeomorphism in the product topology. -/
@[book_ref "p8-hd-thm-shift-chaos"]
def leftShiftHomeomorph : SymbolicSequence ≃ₜ SymbolicSequence where
  toEquiv :=
    { toFun := leftShift
      invFun := rightShift
      left_inv := by
        intro ω
        funext k
        simp [leftShift, rightShift]
      right_inv := by
        intro ω
        funext k
        simp [leftShift, rightShift] }
  continuous_toFun := by
    apply continuous_pi
    intro k
    exact continuous_apply (k + 1)
  continuous_invFun := by
    apply continuous_pi
    intro k
    exact continuous_apply (k - 1)

/-- The shift and its inverse are continuous for the explicit weighted metric. -/
@[book_ref "p8-hd-thm-shift-chaos"]
def leftShiftMetricHomeomorph : SymbolicSequence ≃ₜ SymbolicSequence := by
  letI : MetricSpace SymbolicSequence := dSigmaMetric
  exact leftShiftHomeomorph

@[simp, book_ref "p8-hd-thm-shift-chaos"]
theorem leftShiftHomeomorph_apply (ω : SymbolicSequence) (k : ℤ) :
    leftShiftHomeomorph ω k = ω (k + 1) := rfl

@[simp, book_ref "p8-hd-thm-shift-chaos"]
theorem leftShift_iterate_apply (n : ℕ) (ω : SymbolicSequence) (k : ℤ) :
    ((leftShift^[n]) ω) k = ω (k + (n : ℤ)) := by
  induction n generalizing ω k with
  | zero => simp
  | succ n ih =>
      change ((leftShift^[n]) (leftShift ω)) k = ω (k + (n + 1 : ℤ))
      rw [ih (leftShift ω) k]
      simp [leftShift]
      congr 1
      omega

/-- The two-sided binary shift has sensitive dependence in the weighted metric. -/
@[book_ref "p8-hd-thm-shift-chaos"]
theorem leftShift_sensitiveDependence :
    @HasSensitiveDependence SymbolicSequence dSigmaMetric leftShift := by
  unfold HasSensitiveDependence
  change ∃ δ : ℝ, 0 < δ ∧ ∀ ω ε, 0 < ε →
    ∃ η, dSigma ω η < ε ∧ ∃ n : ℕ, δ ≤ dSigma ((leftShift^[n]) ω) ((leftShift^[n]) η)
  refine ⟨1, by norm_num, fun ω ε hε => ?_⟩
  obtain ⟨F, hF⟩ := exists_finite_weight_tail_lt ε hε
  let m := F.sup Int.natAbs
  let n := m + 1
  have hnnot : (n : ℤ) ∉ F := by
    intro hmem
    have hbound : (n : ℤ).natAbs ≤ m := by
      exact Finset.le_sup hmem
    simp [n] at hbound
    omega
  let η : SymbolicSequence := fun k => if k = (n : ℤ) then !(ω k) else ω k
  have hagree : ∀ k ∈ F, ω k = η k := by
    intro k hk
    have hkn : k ≠ (n : ℤ) := by
      intro hEq
      apply hnnot
      rw [← hEq]
      exact hk
    simp [η, hkn]
  have hclose : dSigma ω η < ε :=
    (dSigma_le_weight_tail ω η F hagree).trans_lt hF
  have hcoords : ω (n : ℤ) ≠ η (n : ℤ) := by
    by_cases h : ω (n : ℤ) <;> simp [η, n]
  have hiter : ((leftShift^[n]) ω) 0 ≠ ((leftShift^[n]) η) 0 := by
    simpa only [leftShift_iterate_apply, zero_add] using hcoords
  have hweight : symbolicWeight (0 : ℤ) = 1 := by simp [symbolicWeight]
  refine ⟨η, hclose, ?_⟩
  refine ⟨n, ?_⟩
  rw [← hweight]
  exact dSigma_ge_weight_of_ne _ _ 0 hiter

@[book_ref "p8-hd-thm-shift-chaos"]
theorem leftShift_fixed_iff_periodic (n : ℕ) (ω : SymbolicSequence) :
    (leftShift^[n]) ω = ω ↔ ∀ k : ℤ, ω (k + (n : ℤ)) = ω k := by
  constructor
  · intro h k
    have hk := congrFun h k
    rw [leftShift_iterate_apply] at hk
    exact hk
  · intro h
    funext k
    simpa only [leftShift_iterate_apply] using h k

/-- Extend a finite binary block periodically to a two-sided sequence. -/
@[book_ref "p8-hd-def-shift"]
def repeatBlock (n : ℕ) (hn : 0 < n) (b : Fin n → Bool) : SymbolicSequence :=
  fun k => b ⟨(k % (n : ℤ)).toNat, by
    have hN : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
    rw [Int.toNat_lt (Int.emod_nonneg k (ne_of_gt hN))]
    exact Int.emod_lt_of_pos k hN
  ⟩

@[book_ref "p8-hd-thm-shift-chaos"]
theorem repeatBlock_fixed (n : ℕ) (hn : 0 < n) (b : Fin n → Bool) :
    (leftShift^[n]) (repeatBlock n hn b) = repeatBlock n hn b := by
  apply (leftShift_fixed_iff_periodic n (repeatBlock n hn b)).2
  intro k
  have hmod : (k + (n : ℤ)) % (n : ℤ) = k % (n : ℤ) := by
    simp
  simp only [repeatBlock]
  apply congrArg b
  apply Fin.ext
  exact congrArg Int.toNat hmod

@[book_ref "p8-hd-thm-shift-chaos"]
theorem repeatBlock_eq_of_fixed {n : ℕ} (hn : 0 < n) (ω : SymbolicSequence)
    (hω : (leftShift^[n]) ω = ω) :
    repeatBlock n hn (fun i => ω (i : ℤ)) = ω := by
  funext k
  have hN : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hperiod : ∀ t : ℤ, ω (t + (n : ℤ)) = ω t :=
    (leftShift_fixed_iff_periodic n ω).mp hω
  let r : ℤ := k % (n : ℤ)
  have hperiod_mul : ∀ q : ℤ, ω (r + q * (n : ℤ)) = ω r := by
    intro q
    induction q using Int.induction_on with
    | zero => simp
    | succ q ih =>
        calc
          ω (r + ((q : ℤ) + 1) * (n : ℤ)) = ω ((r + (q : ℤ) * (n : ℤ)) + (n : ℤ)) := by
            congr 1; ring
          _ = ω (r + (q : ℤ) * (n : ℤ)) := hperiod _
          _ = ω r := ih
    | pred q ih =>
        calc
          ω (r + (-(q : ℤ) - 1) * (n : ℤ)) = ω ((r + (-(q : ℤ) - 1) * (n : ℤ)) + (n : ℤ)) :=
            (hperiod _).symm
          _ = ω (r + (-(q : ℤ)) * (n : ℤ)) := by
            congr 1; ring
          _ = ω r := ih
  have hdecomp : k = r + (k / (n : ℤ)) * (n : ℤ) := by
    dsimp [r]
    calc
      k = k % (n : ℤ) + (n : ℤ) * (k / (n : ℤ)) :=
        (Int.emod_add_mul_ediv k (n : ℤ)).symm
      _ = k % (n : ℤ) + (k / (n : ℤ)) * (n : ℤ) := by ring
  have hpoint : ω k = ω r := by
    calc
      ω k = ω (r + (k / (n : ℤ)) * (n : ℤ)) := congrArg ω hdecomp
      _ = ω r := hperiod_mul (k / (n : ℤ))
  have hr : 0 ≤ r := by
    dsimp [r]
    exact Int.emod_nonneg k (ne_of_gt hN)
  have hcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr
  change ω (r.toNat : ℤ) = ω k
  rw [hcast]
  exact hpoint.symm

@[book_ref "p8-hd-thm-shift-chaos"]
def leftShiftFixedPointsEquivBlock (n : ℕ) (hn : 0 < n) :
    {ω : SymbolicSequence // (leftShift^[n]) ω = ω} ≃ (Fin n → Bool) where
  toFun ω i := ω.1 (i : ℤ)
  invFun b := ⟨repeatBlock n hn b, repeatBlock_fixed n hn b⟩
  left_inv := by
    rintro ⟨ω, hω⟩
    apply Subtype.ext
    exact repeatBlock_eq_of_fixed hn ω hω
  right_inv := by
    intro b
    funext i
    have hmod : (i : ℤ) % (n : ℤ) = (i : ℤ) := by
      apply Int.emod_eq_of_lt
      · exact_mod_cast Nat.zero_le i.val
      · exact_mod_cast i.isLt
    simp [repeatBlock, hmod]

@[book_ref "p8-hd-thm-shift-chaos"]
theorem leftShift_fixed_points_card (n : ℕ) (hn : 0 < n) :
    Nat.card {ω : SymbolicSequence // (leftShift^[n]) ω = ω} = 2 ^ n := by
  calc
    Nat.card {ω : SymbolicSequence // (leftShift^[n]) ω = ω} = Nat.card (Fin n → Bool) :=
      Nat.card_congr (leftShiftFixedPointsEquivBlock n hn)
    _ = 2 ^ n := by simp

@[simp, book_ref "p8-hd-thm-shift-chaos"]
theorem rightShift_leftShift (ω : SymbolicSequence) : rightShift (leftShift ω) = ω :=
  leftShiftHomeomorph.left_inv ω

@[simp, book_ref "p8-hd-thm-shift-chaos"]
theorem leftShift_rightShift (ω : SymbolicSequence) : leftShift (rightShift ω) = ω :=
  leftShiftHomeomorph.right_inv ω

/-- A cylinder fixes the values of a sequence on a finite set of coordinates. -/
@[book_ref "p8-hd-def-shift"]
def symbolicCylinder (F : Finset ℤ) (ω : SymbolicSequence) : Set SymbolicSequence :=
  (F : Set ℤ).pi (fun k => ({ω k} : Set Bool))

@[simp, book_ref "p8-hd-def-shift"]
theorem mem_symbolicCylinder {F : Finset ℤ} {ω η : SymbolicSequence} :
    η ∈ symbolicCylinder F ω ↔ ∀ k ∈ F, η k = ω k := by
  simp [symbolicCylinder, Set.mem_pi]

@[book_ref "p8-hd-thm-shift-chaos"]
theorem symbolicCylinder_isOpen (F : Finset ℤ) (ω : SymbolicSequence) :
    IsOpen (symbolicCylinder F ω) := by
  unfold symbolicCylinder
  apply isOpen_set_pi F.finite_toSet
  intro k hk
  exact isOpen_discrete _

/-- Every neighborhood in the product topology contains a finite-coordinate cylinder. -/
@[book_ref "p8-hd-thm-shift-chaos"]
theorem exists_symbolicCylinder_subset_open (s : Set SymbolicSequence) (hs : IsOpen s)
    (ω : SymbolicSequence) (hω : ω ∈ s) : ∃ F : Finset ℤ, symbolicCylinder F ω ⊆ s := by
  obtain ⟨v, ⟨U, F, _hU, hv⟩, hωv, hvs⟩ :
      ∃ v ∈ { S : Set SymbolicSequence | ∃ (U : ℤ → Set Bool) (F : Finset ℤ),
        (∀ i, i ∈ F → U i ∈ { t : Set Bool | IsOpen t }) ∧
          S = (F : Set ℤ).pi U }, ω ∈ v ∧ v ⊆ s :=
    (isTopologicalBasis_pi fun _ => isTopologicalBasis_opens).exists_subset_of_mem_open hω hs
  rw [hv] at hωv
  simp only [Set.mem_pi, Finset.mem_coe] at hωv
  refine ⟨F, ?_⟩
  intro η hη
  apply hvs
  rw [hv]
  simp only [Set.mem_pi, Finset.mem_coe]
  intro k hk
  rw [(mem_symbolicCylinder.mp hη) k hk]
  exact hωv k hk

/-- The two-sided binary shift is topologically transitive. -/
@[book_ref "p8-hd-thm-shift-chaos"]
theorem leftShift_topologicallyTransitive : TopologicallyTransitive leftShift := by
  unfold TopologicallyTransitive
  intro U V hU hUn hV hVn
  obtain ⟨x, hx⟩ := hUn
  obtain ⟨y, hy⟩ := hVn
  obtain ⟨F, hF⟩ := exists_symbolicCylinder_subset_open U hU x hx
  obtain ⟨G, hG⟩ := exists_symbolicCylinder_subset_open V hV y hy
  let mF := F.sup Int.natAbs
  let mG := G.sup Int.natAbs
  let n := mF + mG + 1
  have hdis : ∀ k ∈ F, ∀ j ∈ G, k ≠ j + (n : ℤ) := by
    intro k hk j hj heq
    have habs : n ≤ k.natAbs + j.natAbs := by
      have hsub : k - j = (n : ℤ) := by omega
      calc
        n = ((n : ℤ).natAbs) := by simp
        _ = (k - j).natAbs := by rw [hsub]
        _ ≤ k.natAbs + j.natAbs := Int.natAbs_sub_le _ _
    have hkbound : k.natAbs ≤ mF := Finset.le_sup hk
    have hjbound : j.natAbs ≤ mG := Finset.le_sup hj
    dsimp [n, mF, mG] at habs
    omega
  let z : SymbolicSequence := fun k =>
    if k ∈ F then x k else if k - (n : ℤ) ∈ G then y (k - (n : ℤ)) else false
  have hzF : z ∈ symbolicCylinder F x := by
    rw [mem_symbolicCylinder]
    intro k hk
    simp [z, hk]
  have hzG : (leftShift^[n]) z ∈ symbolicCylinder G y := by
    rw [mem_symbolicCylinder]
    intro j hj
    rw [leftShift_iterate_apply]
    have hnotF : j + (n : ℤ) ∉ F := by
      intro hmem
      exact (hdis (j + (n : ℤ)) hmem j hj) rfl
    simp [z, hnotF, hj]
  refine ⟨n, by dsimp [n]; omega, z, hF hzF, ?_⟩
  exact hG hzG

/-- The two-sided binary shift is topologically mixing. -/
@[book_ref "p8-hd-thm-shift-chaos"]
theorem leftShift_topologicallyMixing : TopologicallyMixing leftShift := by
  unfold TopologicallyMixing
  intro U V hU hUn hV hVn
  obtain ⟨x, hx⟩ := hUn
  obtain ⟨y, hy⟩ := hVn
  obtain ⟨F, hF⟩ := exists_symbolicCylinder_subset_open U hU x hx
  obtain ⟨G, hG⟩ := exists_symbolicCylinder_subset_open V hV y hy
  let mF := F.sup Int.natAbs
  let mG := G.sup Int.natAbs
  let N := mF + mG + 1
  refine ⟨N, fun n hn => ?_⟩
  have hdis : ∀ k ∈ F, ∀ j ∈ G, k ≠ j + (n : ℤ) := by
    intro k hk j hj heq
    have habs : n ≤ k.natAbs + j.natAbs := by
      have hsub : k - j = (n : ℤ) := by omega
      calc
        n = ((n : ℤ).natAbs) := by simp
        _ = (k - j).natAbs := by rw [hsub]
        _ ≤ k.natAbs + j.natAbs := Int.natAbs_sub_le _ _
    have hkbound : k.natAbs ≤ mF := Finset.le_sup hk
    have hjbound : j.natAbs ≤ mG := Finset.le_sup hj
    dsimp [N, mF, mG] at hn
    omega
  let z : SymbolicSequence := fun k =>
    if k ∈ F then x k else if k - (n : ℤ) ∈ G then y (k - (n : ℤ)) else false
  have hzF : z ∈ symbolicCylinder F x := by
    rw [mem_symbolicCylinder]
    intro k hk
    simp [z, hk]
  have hzG : (leftShift^[n]) z ∈ symbolicCylinder G y := by
    rw [mem_symbolicCylinder]
    intro j hj
    rw [leftShift_iterate_apply]
    have hnotF : j + (n : ℤ) ∉ F := by
      intro hmem
      exact (hdis (j + (n : ℤ)) hmem j hj) rfl
    simp [z, hnotF, hj]
  exact ⟨z, hF hzF, hG hzG⟩

/-- Periodic points of the full two-sided shift are dense in the product topology. -/
@[book_ref "p8-hd-thm-shift-chaos"]
theorem leftShift_periodicPoints_dense : Dense (periodicPoints leftShift) := by
  rw [dense_iff_inter_open]
  intro U hU hUn
  obtain ⟨x, hx⟩ := hUn
  obtain ⟨F, hF⟩ := exists_symbolicCylinder_subset_open U hU x hx
  let m := F.sup Int.natAbs
  let n : ℕ := 2 * m + 1
  let y : SymbolicSequence := fun k => x (-(m : ℤ) + (k + (m : ℤ)) % (n : ℤ))
  have hn : 0 < n := by dsimp [n]; omega
  have hmatch : y ∈ symbolicCylinder F x := by
    rw [mem_symbolicCylinder]
    intro k hk
    have hkbound : k.natAbs ≤ m := Finset.le_sup hk
    have hklo : -(m : ℤ) ≤ k := by
      by_cases hk0 : 0 ≤ k
      · exact (neg_nonpos.mpr (Int.natCast_nonneg m)).trans hk0
      · have hkn : k < 0 := lt_of_not_ge hk0
        have hnat : (k.natAbs : ℤ) = -k := by
          rw [← Int.natAbs_neg]
          exact_mod_cast (Int.natAbs_of_nonneg (show 0 ≤ -k by linarith))
        have hbound : (k.natAbs : ℤ) ≤ (m : ℤ) := by exact_mod_cast hkbound
        rw [hnat] at hbound
        linarith
    have hkhi : k ≤ (m : ℤ) := by
      by_cases hk0 : 0 ≤ k
      · have hnat : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk0
        have hbound : (k.natAbs : ℤ) ≤ (m : ℤ) := by exact_mod_cast hkbound
        rw [hnat] at hbound
        exact hbound
      · have hkn : k < 0 := lt_of_not_ge hk0
        exact (le_of_lt hkn).trans (by positivity)
    have hlow : 0 ≤ k + (m : ℤ) := by linarith
    have hhigh : k + (m : ℤ) < (n : ℤ) := by
      dsimp [n]
      linarith
    have hrem : (k + (m : ℤ)) % (n : ℤ) = k + (m : ℤ) := Int.emod_eq_of_lt hlow hhigh
    dsimp [y]
    rw [hrem]
    congr 1
    omega
  have hperiod : ∀ k : ℤ, y (k + (n : ℤ)) = y k := by
    intro k
    dsimp [y]
    rw [show k + (n : ℤ) + (m : ℤ) = (k + (m : ℤ)) + (n : ℤ) * 1 by ring]
    rw [Int.add_mul_emod_self_left]
  have hyperiodic : y ∈ periodicPoints leftShift := by
    change ∃ q : ℕ, 1 ≤ q ∧ (leftShift^[q]) y = y
    refine ⟨n, hn, ?_⟩
    exact (leftShift_fixed_iff_periodic n y).2 hperiod
  exact ⟨y, hF hmatch, hyperiodic⟩

/-- The derivative cocycle accumulated along a forward orbit. -/
@[book_ref "p8-hd-def-hyperbolic"]
def forwardCocycleIterate {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X ≃ X) (A : X → V ≃ₗ[ℝ] V) : ℕ → X → V → V
  | 0, _, v => v
  | n + 1, x, v => forwardCocycleIterate f A n (f x) (A x v)

/-- The inverse derivative cocycle accumulated along a backward orbit. -/
@[book_ref "p8-hd-def-hyperbolic"]
def backwardCocycleIterate {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X ≃ X) (A : X → V ≃ₗ[ℝ] V) : ℕ → X → V → V
  | 0, _, v => v
  | n + 1, x, v =>
      backwardCocycleIterate f A n (f.symm x) ((A (f.symm x)).symm v)

/-- Uniform hyperbolicity data for a finite-dimensional linear cocycle over an
invertible base map. The subspaces are invariant, complementary, and obey the
uniform exponential estimates in forward and backward time. -/
@[book_ref "p8-hd-def-hyperbolic"]
structure UniformlyHyperbolicCocycleData {X V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : X ≃ X) (A : X → V ≃ₗ[ℝ] V) (Λ : Set X) where
  stableSpace : X → Submodule ℝ V
  unstableSpace : X → Submodule ℝ V
  C : ℝ
  rate : ℝ
  C_ge_one : 1 ≤ C
  rate_pos : 0 < rate
  rate_lt_one : rate < 1
  splitting : ∀ x ∈ Λ, stableSpace x ⊔ unstableSpace x = ⊤ ∧
    stableSpace x ⊓ unstableSpace x = ⊥
  stable_invariant : ∀ x ∈ Λ, ∀ v,
    (v ∈ stableSpace x ↔ A x v ∈ stableSpace (f x))
  unstable_invariant : ∀ x ∈ Λ, ∀ v,
    (v ∈ unstableSpace x ↔ A x v ∈ unstableSpace (f x))
  stable_bound : ∀ x ∈ Λ, ∀ n v, v ∈ stableSpace x →
    ‖forwardCocycleIterate f A n x v‖ ≤ C * rate ^ n * ‖v‖
  unstable_bound : ∀ x ∈ Λ, ∀ n v, v ∈ unstableSpace ((f^[n]) x) →
    ‖backwardCocycleIterate f A n ((f^[n]) x) v‖ ≤ C * rate ^ n * ‖v‖

/-- A map and cocycle are uniformly hyperbolic on `Λ` when such invariant
stable/unstable data exist. -/
@[book_ref "p8-hd-def-hyperbolic"]
def IsUniformlyHyperbolicCocycle {X V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : X ≃ X) (A : X → V ≃ₗ[ℝ] V) (Λ : Set X) : Prop :=
  Nonempty (UniformlyHyperbolicCocycleData f A Λ)

/-- The upper Lyapunov exponent of a vector for a linear cocycle. -/
@[book_ref "p8-hd-def-lyapunov"]
noncomputable def upperLyapunovExponent {X V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : X ≃ X) (A : X → V ≃ₗ[ℝ] V) (x : X) (v : V) : ℝ :=
  limsup (fun n : ℕ =>
    Real.log ‖forwardCocycleIterate f A (n + 1) x v‖ / (n + 1 : ℝ)) atTop

/-- Invertible linear steps keep a nonzero vector nonzero. -/
@[book_ref "p8-hd-prop-lyapunov"]
theorem forwardCocycleIterate_ne_zero {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X ≃ X) (A : X → V ≃ₗ[ℝ] V) : ∀ n x v, v ≠ 0 → forwardCocycleIterate f A n x v ≠ 0 := by
  intro n
  induction n with
  | zero => intro x v hv; simpa [forwardCocycleIterate] using hv
  | succ n ih =>
      intro x v hv
      simp only [forwardCocycleIterate]
      exact ih (f x) (A x v) ((A x).map_ne_zero_iff.mpr hv)

/-- Invertible inverse-linear steps keep a nonzero vector nonzero. -/
@[book_ref "p8-hd-prop-lyapunov"]
theorem backwardCocycleIterate_ne_zero {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : X ≃ X) (A : X → V ≃ₗ[ℝ] V) : ∀ n x v, v ≠ 0 → backwardCocycleIterate f A n x v ≠ 0 := by
  intro n
  induction n with
  | zero => intro x v hv; simpa [backwardCocycleIterate] using hv
  | succ n ih =>
      intro x v hv
      simp only [backwardCocycleIterate]
      exact ih (f.symm x) ((A (f.symm x)).symm v) ((A (f.symm x)).symm.map_ne_zero_iff.mpr hv)

/-- Stable vectors have logarithmic growth bounded by the hyperbolic contraction rate. -/
@[book_ref "p8-hd-prop-lyapunov"]
theorem stable_cocycle_log_growth_bound {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X ≃ X} {A : X → V ≃ₗ[ℝ] V} {Λ : Set X}
    (D : UniformlyHyperbolicCocycleData f A Λ) {x : X} (hx : x ∈ Λ)
    {v : V} (hv : v ∈ D.stableSpace x) (hvne : v ≠ 0) (n : ℕ) :
    Real.log ‖forwardCocycleIterate f A n x v‖ ≤
      Real.log D.C + (n : ℝ) * Real.log D.rate + Real.log ‖v‖ := by
  have hC : 0 < D.C := lt_of_lt_of_le (by norm_num) D.C_ge_one
  have hrate : 0 < D.rate ^ n := pow_pos D.rate_pos n
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  have hiter : forwardCocycleIterate f A n x v ≠ 0 := forwardCocycleIterate_ne_zero f A n x v hvne
  have hiternorm : 0 < ‖forwardCocycleIterate f A n x v‖ := norm_pos_iff.mpr hiter
  have hbound : ‖forwardCocycleIterate f A n x v‖ ≤ D.C * D.rate ^ n * ‖v‖ := D.stable_bound x hx n v hv
  have hprod : 0 < D.C * D.rate ^ n * ‖v‖ := by positivity
  have hlog := (Real.log_le_log_iff hiternorm hprod).2 hbound
  have hCne : D.C ≠ 0 := ne_of_gt hC
  have hratenz : D.rate ^ n ≠ 0 := pow_ne_zero n (ne_of_gt D.rate_pos)
  have hvnormne : ‖v‖ ≠ 0 := ne_of_gt hvnorm
  rw [Real.log_mul (mul_ne_zero hCne hratenz) hvnormne, Real.log_mul hCne hratenz, Real.log_pow] at hlog
  exact hlog

/-- The inverse cocycle on unstable vectors has the same logarithmic contraction bound. -/
@[book_ref "p8-hd-prop-lyapunov"]
theorem unstable_backward_log_growth_bound {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : X ≃ X} {A : X → V ≃ₗ[ℝ] V} {Λ : Set X}
    (D : UniformlyHyperbolicCocycleData f A Λ) {x : X} (hx : x ∈ Λ)
    (n : ℕ) {v : V} (hv : v ∈ D.unstableSpace ((f^[n]) x)) (hvne : v ≠ 0) :
    Real.log ‖backwardCocycleIterate f A n ((f^[n]) x) v‖ ≤
      Real.log D.C + (n : ℝ) * Real.log D.rate + Real.log ‖v‖ := by
  have hC : 0 < D.C := lt_of_lt_of_le (by norm_num) D.C_ge_one
  have hrate : 0 < D.rate ^ n := pow_pos D.rate_pos n
  have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  have hiter : backwardCocycleIterate f A n ((f^[n]) x) v ≠ 0 :=
    backwardCocycleIterate_ne_zero f A n ((f^[n]) x) v hvne
  have hiternorm : 0 < ‖backwardCocycleIterate f A n ((f^[n]) x) v‖ := norm_pos_iff.mpr hiter
  have hbound : ‖backwardCocycleIterate f A n ((f^[n]) x) v‖ ≤ D.C * D.rate ^ n * ‖v‖ :=
    D.unstable_bound x hx n v hv
  have hprod : 0 < D.C * D.rate ^ n * ‖v‖ := by positivity
  have hlog := (Real.log_le_log_iff hiternorm hprod).2 hbound
  have hCne : D.C ≠ 0 := ne_of_gt hC
  have hratenz : D.rate ^ n ≠ 0 := pow_ne_zero n (ne_of_gt D.rate_pos)
  have hvnormne : ‖v‖ ≠ 0 := ne_of_gt hvnorm
  rw [Real.log_mul (mul_ne_zero hCne hratenz) hvnormne, Real.log_mul hCne hratenz, Real.log_pow] at hlog
  exact hlog

/-- The ℓ¹ size of an integer frequency vector. -/
@[book_ref "p8-hd-def-diophantine"]
def integerL1Norm {n : ℕ} (k : Fin n → ℤ) : ℕ := ∑ i : Fin n, (k i).natAbs

/-- A frequency vector satisfies the quantitative non-resonance bound with
parameters `γ` and `τ`. -/
@[book_ref "p8-hd-def-diophantine"]
def DiophantineFrequency {n : ℕ} (γ τ : ℝ) (ω : Fin n → ℝ) : Prop :=
  0 < γ ∧ (n : ℝ) - 1 < τ ∧
    ∀ k : Fin n → ℤ, k ≠ 0 →
      γ / Real.rpow (integerL1Norm k : ℝ) τ ≤ |∑ i : Fin n, (k i : ℝ) * ω i|

/-- The one-dimensional Diophantine condition, written on integer modes. -/
@[book_ref "p8-hd-def-diophantine"]
def DiophantineFrequency1 (γ τ ω : ℝ) : Prop :=
  0 < γ ∧ 0 < τ ∧ ∀ k : ℤ, k ≠ 0 →
    γ / Real.rpow (k.natAbs : ℝ) τ ≤ |(k : ℝ) * ω|

/-- In one dimension and for positive `τ`, the Diophantine condition is exactly
the exclusion of the interval `(-γ, γ)`. -/
@[book_ref "p8-hd-lem-diophantine-measure"]
theorem diophantineFrequency1_iff_abs_lower_bound {γ τ ω : ℝ}
    (hγ : 0 < γ) (hτ : 0 < τ) :
    DiophantineFrequency1 γ τ ω ↔ γ ≤ |ω| := by
  constructor
  · rintro ⟨_, _, hmode⟩
    simpa using hmode 1 (by norm_num)
  · intro hω
    refine ⟨hγ, hτ, fun k hk => ?_⟩
    have hkNat : 0 < k.natAbs := by
      apply Nat.pos_of_ne_zero
      intro hz
      apply hk
      simpa using hz
    have hkOne : (1 : ℝ) ≤ (k.natAbs : ℝ) := by
      exact_mod_cast (Nat.succ_le_iff.mpr hkNat)
    have hpow : 1 ≤ Real.rpow (k.natAbs : ℝ) τ := Real.one_le_rpow hkOne hτ.le
    have hquot : γ / Real.rpow (k.natAbs : ℝ) τ ≤ γ := div_le_self hγ.le hpow
    have hmul : γ ≤ (k.natAbs : ℝ) * |ω| := by
      calc
        γ ≤ |ω| := hω
        _ = 1 * |ω| := by ring
        _ ≤ (k.natAbs : ℝ) * |ω| := mul_le_mul_of_nonneg_right hkOne (abs_nonneg ω)
    have hcast : (k.natAbs : ℝ) = |(k : ℝ)| := by
      cases k with
      | ofNat n => simp [Int.natAbs]
      | negSucc n =>
          simp [Int.natAbs]
          have hn : (-1 : ℝ) + -(n : ℝ) ≤ 0 := by
            have hn0 : 0 ≤ (n : ℝ) := by positivity
            linarith
          rw [abs_of_nonpos hn]
          ring
    calc
      γ / Real.rpow (k.natAbs : ℝ) τ ≤ γ := hquot
      _ ≤ (k.natAbs : ℝ) * |ω| := hmul
      _ = |(k : ℝ) * ω| := by rw [abs_mul, hcast]

/-- In dimension one, the excluded Diophantine frequencies lie in an interval
of length `2γ`, giving the expected linear measure bound. -/
@[book_ref "p8-hd-lem-diophantine-measure"]
theorem oneDimensionalDiophantine_bad_measure_bound {γ τ : ℝ} (hγ : 0 < γ)
    (hτ : 0 < τ) (Ω : Set ℝ) :
    (MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure ℝ) (Ω \ {ω : ℝ | DiophantineFrequency1 γ τ ω}) ≤ ENNReal.ofReal (2 * γ) := by
  calc
    (MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure ℝ) (Ω \ {ω : ℝ | DiophantineFrequency1 γ τ ω}) ≤ (MeasureTheory.MeasureSpace.volume : MeasureTheory.Measure ℝ) (Set.Ioo (-γ) γ) := by
      apply MeasureTheory.measure_mono
      intro ω hω
      have hnot : ¬ DiophantineFrequency1 γ τ ω := by simpa using hω.2
      have habs : |ω| < γ := by
        by_contra h
        exact hnot ((diophantineFrequency1_iff_abs_lower_bound hγ hτ).2 (le_of_not_gt h))
      exact ⟨by linarith [abs_lt.mp habs], by linarith [abs_lt.mp habs]⟩
    _ = ENNReal.ofReal (2 * γ) := by
      rw [Real.volume_Ioo]
      congr 1
      ring

/-- The one-dimensional polynomial-exponential majorant for the homological Fourier series. -/
@[book_ref "p8-hd-prop-homological"]
noncomputable def oneDimensionalHomologicalMajorant (p : ℕ) (δ : ℝ) (k : ℤ) : ℝ :=
  (k.natAbs : ℝ) ^ p * Real.exp (-δ * (k.natAbs : ℝ))

/-- Every polynomial times a decaying exponential is summable over integer modes. -/
@[book_ref "p8-hd-prop-homological"]
theorem oneDimensionalHomologicalMajorant_summable (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Summable (oneDimensionalHomologicalMajorant p δ) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ p * Real.exp (-δ * (n : ℝ))) :=
    Real.summable_pow_mul_exp_neg_nat_mul p hδ
  have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ p *
      Real.exp (-δ * ((n + 1 : ℕ) : ℝ))) := by
    convert hbase.comp_injective Nat.succ_injective using 1
    ext n
    simp [Nat.cast_succ]
  have hAbsPos (n : ℕ) : Int.natAbs ((n : ℤ) + 1) = n + 1 := by
    exact_mod_cast (Int.natAbs_of_nonneg (show (0 : ℤ) ≤ (n : ℤ) + 1 by omega))
  have hAbsNeg (n : ℕ) : Int.natAbs (-1 + -(n : ℤ)) = n + 1 := by
    rw [show -1 + -(n : ℤ) = -((n : ℤ) + 1) by ring, Int.natAbs_neg, hAbsPos]
  refine Summable.of_add_one_of_neg_add_one ?_ ?_
  · simpa [oneDimensionalHomologicalMajorant, hAbsPos, Nat.cast_add, Nat.cast_one] using hshift
  · simpa [oneDimensionalHomologicalMajorant, hAbsNeg, Nat.cast_add, Nat.cast_one] using hshift

/-- The absolute value of the one-dimensional homological Fourier coefficient. -/
@[book_ref "p8-hd-prop-homological"]
noncomputable def homologicalFourierTermMagnitude1 (a : ℤ → ℝ) (ω : ℝ) (k : ℤ) : ℝ :=
  if k = 0 then 0 else |a k| / |(k : ℝ) * ω|

/-- The absolute Fourier term on a narrower analytic strip. -/
@[book_ref "p8-hd-prop-homological"]
noncomputable def homologicalFourierStripTerm1 (a : ℤ → ℝ) (ω σ : ℝ) (k : ℤ) : ℝ :=
  homologicalFourierTermMagnitude1 a ω k * Real.exp (σ * (k.natAbs : ℝ))

/-- Diophantine nonresonance and exponential coefficient decay bound each strip term by the majorant. -/
@[book_ref "p8-hd-prop-homological"]
theorem homologicalFourierStripTerm_le_majorant1 {p : ℕ} {γ M s δ ω : ℝ} {a : ℤ → ℝ}
    (hγ : 0 < γ) (hM : 0 ≤ M)
    (hD : DiophantineFrequency1 γ (p : ℝ) ω)
    (hdecay : ∀ k, |a k| ≤ M * Real.exp (-s * (k.natAbs : ℝ))) {k : ℤ} (hk : k ≠ 0) :
    homologicalFourierStripTerm1 a ω (s - δ) k ≤
      (M / γ) * oneDimensionalHomologicalMajorant p δ k := by
  let m : ℝ := k.natAbs
  let den : ℝ := |(k : ℝ) * ω|
  have hkNat : 0 < k.natAbs := by
    apply Nat.pos_of_ne_zero
    intro hz
    apply hk
    simpa using hz
  have hmpos : 0 < m := by
    dsimp [m]
    exact_mod_cast hkNat
  have hpowpos : 0 < m ^ p := pow_pos hmpos p
  have hmode : γ / m ^ p ≤ den := by
    simpa [m, den, Real.rpow_natCast] using hD.2.2 k hk
  have hdenpos : 0 < den := lt_of_lt_of_le (div_pos hγ hpowpos) hmode
  have hrecip : 1 / den ≤ m ^ p / γ := by
    have h := one_div_le_one_div_of_le (div_pos hγ hpowpos) hmode
    calc
      1 / den ≤ 1 / (γ / m ^ p) := h
      _ = m ^ p / γ := by field_simp [ne_of_gt hγ, ne_of_gt hpowpos]
  have hdec : |a k| ≤ M * Real.exp (-s * m) := by simpa [m] using hdecay k
  have hbase : |a k| * (1 / den) ≤ (M * Real.exp (-s * m)) * (m ^ p / γ) := by
    calc
      |a k| * (1 / den) ≤ (M * Real.exp (-s * m)) * (1 / den) :=
        mul_le_mul_of_nonneg_right hdec (by positivity)
      _ ≤ (M * Real.exp (-s * m)) * (m ^ p / γ) :=
        mul_le_mul_of_nonneg_left hrecip (by positivity)
  have hscaled : (|a k| / den) * Real.exp ((s - δ) * m) ≤
      (M * Real.exp (-s * m) * (m ^ p / γ)) * Real.exp ((s - δ) * m) := by
    have h := mul_le_mul_of_nonneg_right hbase (Real.exp_nonneg ((s - δ) * m))
    simpa [div_eq_mul_inv, mul_assoc] using h
  have hexp : Real.exp (-s * m) * Real.exp ((s - δ) * m) = Real.exp (-δ * m) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    homologicalFourierStripTerm1 a ω (s - δ) k = (|a k| / den) * Real.exp ((s - δ) * m) := by
      simp [homologicalFourierStripTerm1, homologicalFourierTermMagnitude1, den, m, hk]
    _ ≤ (M * Real.exp (-s * m) * (m ^ p / γ)) * Real.exp ((s - δ) * m) := hscaled
    _ = M * (m ^ p / γ) * (Real.exp (-s * m) * Real.exp ((s - δ) * m)) := by ring
    _ = M * (m ^ p / γ) * Real.exp (-δ * m) := by rw [hexp]
    _ = (M / γ) * (m ^ p * Real.exp (-δ * m)) := by field_simp [ne_of_gt hγ]
    _ = (M / γ) * oneDimensionalHomologicalMajorant p δ k := by simp [oneDimensionalHomologicalMajorant, m]

/-- The one-dimensional homological Fourier series converges absolutely on every narrower strip,
provided the analytic coefficient decay and Diophantine bounds hold. -/
@[book_ref "p8-hd-prop-homological"]
theorem homologicalFourierStripSeries_summable1 {p : ℕ} {γ M s δ ω : ℝ} {a : ℤ → ℝ}
    (hγ : 0 < γ) (hM : 0 ≤ M) (hδ : 0 < δ)
    (hD : DiophantineFrequency1 γ (p : ℝ) ω)
    (hdecay : ∀ k, |a k| ≤ M * Real.exp (-s * (k.natAbs : ℝ))) :
    Summable (homologicalFourierStripTerm1 a ω (s - δ)) := by
  have hmajor : Summable (fun k => (M / γ) * oneDimensionalHomologicalMajorant p δ k) :=
    (oneDimensionalHomologicalMajorant_summable p hδ).mul_left (M / γ)
  apply hmajor.of_nonneg_of_le
  · intro k
    by_cases hk : k = 0
    · simp [homologicalFourierStripTerm1, homologicalFourierTermMagnitude1, hk]
    · simp [homologicalFourierStripTerm1, homologicalFourierTermMagnitude1, hk]
      positivity
  · intro k
    by_cases hk : k = 0
    · simp [homologicalFourierStripTerm1, homologicalFourierTermMagnitude1, hk]
      apply mul_nonneg
      · exact div_nonneg hM (le_of_lt hγ)
      · unfold oneDimensionalHomologicalMajorant
        positivity
    · exact homologicalFourierStripTerm_le_majorant1 hγ hM hD hdecay hk

module

public import Mathlib
public meta import WebMeta



@[expose] public section

/-!
# Chapter 4: Riemann Integration

The chapter's Darboux definitions are represented directly by finite ordered
partitions, cell suprema and infima, and their upper and lower sums. The
fundamental-theorem and change-of-variables results below use Mathlib's
oriented interval integral only for those calculus statements, as permitted by
the chapter's hypotheses.
-/

open Set MeasureTheory
open scoped BigOperators Interval Topology
set_option linter.style.haveILetI false

namespace RealAnalysis.RiemannIntegration

/-! ## Partitions, Darboux sums, and Riemann integrability -/

/-- A finite strictly increasing partition of the closed interval `[a,b]`.
The indexing function lists the `n + 1` endpoints in order. -/
@[book_ref "ra-u04-def-darboux"]
structure DarbouxPartition (a b : ℝ) where
  /-- The number of subintervals. -/
  n : ℕ
  /-- The ordered list of partition points. -/
  point : Fin (n + 1) → ℝ
  /-- The first endpoint is `a`. -/
  left : point 0 = a
  /-- The last endpoint is `b`. -/
  right : point (Fin.last n) = b
  /-- The partition points are strictly increasing. -/
  strict : StrictMono point

/-- Two partitions with equal lengths and pointwise matching endpoints are equal. -/
theorem DarbouxPartition.ext {a b : ℝ} {P Q : DarbouxPartition a b}
    (hn : P.n = Q.n)
    (hpoint : ∀ i : Fin (P.n + 1), P.point i = Q.point (Fin.cast (congrArg Nat.succ hn) i)) :
    P = Q := by
  cases P with
  | mk nP pointP leftP rightP strictP =>
    cases Q with
    | mk nQ pointQ leftQ rightQ strictQ =>
      dsimp at hn hpoint
      cases hn
      have hp : pointP = pointQ := by
        funext i
        simpa using hpoint i
      cases hp
      rfl

theorem DarbouxPartition.point_eq_of_eq {a b : ℝ} {P Q : DarbouxPartition a b}
    (h : P = Q) (i : Fin (P.n + 1)) :
    P.point i = Q.point (Fin.cast (congrArg Nat.succ (congrArg DarbouxPartition.n h)) i) := by
  cases h
  rfl

/-- The finite set of endpoints of a Darboux partition. -/
noncomputable def DarbouxPartition.endpoints {a b : ℝ} (P : DarbouxPartition a b) : Finset ℝ := by
  classical
  exact Finset.univ.image P.point
theorem DarbouxPartition.endpoints_coe {a b : ℝ} (P : DarbouxPartition a b) :
    (P.endpoints : Set ℝ) = Set.range P.point := by
  classical
  ext x
  simp [DarbouxPartition.endpoints]

theorem DarbouxPartition.endpoints_card {a b : ℝ} (P : DarbouxPartition a b) :
    P.endpoints.card = P.n + 1 := by
  classical
  rw [DarbouxPartition.endpoints, Finset.card_image_of_injective _ P.strict.injective]
  simp


/-- The union of the endpoint sets of two partitions, enumerated in increasing order. -/
noncomputable def DarbouxPartition.commonRefinement {a b : ℝ}
    (P Q : DarbouxPartition a b) : DarbouxPartition a b := by
  classical
  let S : Finset ℝ := P.endpoints ∪ Q.endpoints
  have hmem_a : a ∈ S := by
    dsimp [S, DarbouxPartition.endpoints]
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, P.left⟩
  have hmem_b : b ∈ S := by
    dsimp [S, DarbouxPartition.endpoints]
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨Fin.last P.n, Finset.mem_univ _, P.right⟩
  have hS : S.Nonempty := ⟨a, hmem_a⟩
  have hcard : 0 < S.card := Finset.card_pos.mpr hS
  have hP_bounds : ∀ i : Fin (P.n + 1), P.point i ∈ Icc a b := by
    intro i
    constructor
    · have hi := P.strict.monotone (Fin.zero_le i)
      simpa [P.left] using hi
    · have hi := P.strict.monotone (Fin.le_last i)
      simpa [P.right] using hi
  have hQ_bounds : ∀ i : Fin (Q.n + 1), Q.point i ∈ Icc a b := by
    intro i
    constructor
    · have hi := Q.strict.monotone (Fin.zero_le i)
      simpa [Q.left] using hi
    · have hi := Q.strict.monotone (Fin.le_last i)
      simpa [Q.right] using hi
  have hS_bounds : ∀ x ∈ S, x ∈ Icc a b := by
    intro x hx
    dsimp [S, DarbouxPartition.endpoints] at hx
    rcases Finset.mem_union.mp hx with hx | hx
    · rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      exact hP_bounds i
    · rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      exact hQ_bounds i
  have hmin : S.min' hS = a := by
    apply le_antisymm
    · exact Finset.min'_le S a hmem_a
    · exact (hS_bounds _ (Finset.min'_mem S hS)).1
  have hmax : S.max' hS = b := by
    apply le_antisymm
    · exact (hS_bounds _ (Finset.max'_mem S hS)).2
    · exact Finset.le_max' S b hmem_b
  have hcard_eq : S.card = S.card - 1 + 1 := (Nat.sub_add_cancel hcard).symm
  refine {
    n := S.card - 1
    point := S.orderEmbOfFin hcard_eq
    left := ?_
    right := ?_
    strict := ?_ }
  · change S.orderEmbOfFin hcard_eq 0 = a
    simpa [hmin] using Finset.orderEmbOfFin_zero (s := S) (h := hcard_eq) (by omega)
  · change S.orderEmbOfFin hcard_eq (Fin.last (S.card - 1)) = b
    have hlast_idx : Fin.last (S.card - 1) =
        (⟨(S.card - 1 + 1) - 1, by omega⟩ : Fin (S.card - 1 + 1)) := by
      apply Fin.ext
      simp [Fin.last]
    rw [hlast_idx]
    simpa [hmax] using Finset.orderEmbOfFin_last (s := S) (h := hcard_eq) (by omega)
  · exact (S.orderEmbOfFin hcard_eq).strictMono

/-- The common refinement contains every endpoint from either input partition. -/
theorem DarbouxPartition.range_commonRefinement {a b : ℝ}
    (P Q : DarbouxPartition a b) :
    Set.range (DarbouxPartition.commonRefinement P Q).point = Set.range P.point ∪ Set.range Q.point := by
  classical
  let S : Finset ℝ := P.endpoints ∪ Q.endpoints
  have hmem_a : a ∈ S := by
    dsimp [S, DarbouxPartition.endpoints]
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, P.left⟩
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a, hmem_a⟩
  have hcard_eq : S.card = S.card - 1 + 1 := (Nat.sub_add_cancel hpos).symm
  change Set.range (S.orderEmbOfFin hcard_eq) = Set.range P.point ∪ Set.range Q.point
  rw [Finset.range_orderEmbOfFin]
  simp [S, DarbouxPartition.endpoints]

theorem DarbouxPartition.commonRefinement_endpoints {a b : ℝ}
    (P Q : DarbouxPartition a b) :
    (P.commonRefinement Q).endpoints = P.endpoints ∪ Q.endpoints := by
  classical
  apply Finset.coe_injective
  simp [DarbouxPartition.endpoints_coe, DarbouxPartition.range_commonRefinement]

theorem DarbouxPartition.commonRefinement_comm {a b : ℝ}
    (P Q : DarbouxPartition a b) : P.commonRefinement Q = Q.commonRefinement P := by
  classical
  let R := P.commonRefinement Q
  let S := Q.commonRefinement P
  have hsets : R.endpoints = S.endpoints := by
    rw [DarbouxPartition.commonRefinement_endpoints, DarbouxPartition.commonRefinement_endpoints,
      Finset.union_comm]
  have hn : R.n = S.n := by
    have hcard := congrArg Finset.card hsets
    have hR := R.endpoints_card
    have hS := S.endpoints_card
    omega
  have hN : R.n + 1 = S.n + 1 := congrArg Nat.succ hn
  have hcard : R.endpoints.card = R.n + 1 := R.endpoints_card
  have hRpoint : R.point = R.endpoints.orderEmbOfFin hcard := by
    apply Finset.orderEmbOfFin_unique hcard
    · intro i
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    · exact R.strict
  have hSpoint : (fun i : Fin (R.n + 1) => S.point (Fin.cast hN i)) =
      R.endpoints.orderEmbOfFin hcard := by
    apply Finset.orderEmbOfFin_unique hcard
    · intro i
      rw [hsets]
      exact Finset.mem_image.mpr ⟨Fin.cast hN i, Finset.mem_univ _, rfl⟩
    · exact S.strict.comp (Fin.cast_strictMono hN)
  have hpoint : R.point = fun i => S.point (Fin.cast hN i) := hRpoint.trans hSpoint.symm
  exact DarbouxPartition.ext hn (fun i => congrFun hpoint i)

/-- There is a partition of every nonempty closed interval. -/
theorem DarbouxPartition.nonempty_of_le {a b : ℝ} (hab : a ≤ b) :
    Nonempty (DarbouxPartition a b) := by
  classical
  by_cases h : a = b
  · subst b
    refine ⟨{ n := 0, point := fun _ => a, left := rfl, right := rfl, strict := ?_ }⟩
    intro i j hij
    have heq : i = j := by
      apply Fin.ext
      omega
    subst j
    exact (lt_irrefl _ hij).elim
  · have hlt : a < b := lt_of_le_of_ne hab h
    let point : Fin 2 → ℝ := fun i => if i.val = 0 then a else b
    refine ⟨{ n := 1, point := point, left := ?_, right := ?_, strict := ?_ }⟩
    · simp [point]
    · simp [point]
    · intro i j hij
      have hij' : i.val < j.val := Fin.lt_def.mp hij
      have hi : i.val = 0 := by omega
      have hj : j.val = 1 := by omega
      have hi0 : i = 0 := Fin.ext hi
      have hj1 : j = 1 := Fin.ext hj
      simpa [point, hi0, hj1] using hlt

/-- The equal-width partition of an interval into `n` subintervals. -/
noncomputable def DarbouxPartition.uniformPartition {a b : ℝ} (hab : a < b) (n : ℕ) (hn : 0 < n) :
    DarbouxPartition a b :=
  { n := n
    point := fun i => a + ((b - a) / (n : ℝ)) * (i.val : ℝ)
    left := by simp
    right := by
      change a + ((b - a) / (n : ℝ)) * (n : ℝ) = b
      field_simp [ne_of_gt (Nat.cast_pos.mpr hn)]
      ring
    strict := by
      intro i j hij
      have hij' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (Fin.lt_def.mp hij)
      have hstep : 0 < (b - a) / (n : ℝ) := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
      change a + ((b - a) / (n : ℝ)) * (i.val : ℝ) <
        a + ((b - a) / (n : ℝ)) * (j.val : ℝ)
      nlinarith }

theorem DarbouxPartition.uniformPartition_width {a b : ℝ} (hab : a < b)
    (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (DarbouxPartition.uniformPartition hab n hn).point i.succ -
      (DarbouxPartition.uniformPartition hab n hn).point i.castSucc = (b - a) / (n : ℝ) := by
  simp [DarbouxPartition.uniformPartition, Fin.succ, Fin.castSucc]
  ring

/-- The endpoint index in a refinement, determined by strict ordering. -/
noncomputable def DarbouxPartition.refinementIndex {a b : ℝ}
    (P R : DarbouxPartition a b) (h : Set.range P.point ⊆ Set.range R.point) :
    Fin (P.n + 1) → Fin (R.n + 1) :=
  fun i => Classical.choose (h ⟨i, rfl⟩)

theorem DarbouxPartition.refinementIndex_spec {a b : ℝ}
    (P R : DarbouxPartition a b) (h : Set.range P.point ⊆ Set.range R.point)
    (i : Fin (P.n + 1)) : R.point (P.refinementIndex R h i) = P.point i :=
  Classical.choose_spec (h ⟨i, rfl⟩)

/-- The index in the common refinement of an endpoint from the first partition. -/
noncomputable def DarbouxPartition.commonRefinementIndex {a b : ℝ}
    (P Q : DarbouxPartition a b) : Fin (P.n + 1) → Fin ((P.commonRefinement Q).n + 1) :=
  DarbouxPartition.refinementIndex P (P.commonRefinement Q) (by
    rw [DarbouxPartition.range_commonRefinement]
    exact Set.subset_union_left)

theorem DarbouxPartition.commonRefinementIndex_spec {a b : ℝ}
    (P Q : DarbouxPartition a b) (i : Fin (P.n + 1)) :
    (P.commonRefinement Q).point (P.commonRefinementIndex Q i) = P.point i :=
  DarbouxPartition.refinementIndex_spec P (P.commonRefinement Q) (by
    rw [DarbouxPartition.range_commonRefinement]
    exact Set.subset_union_left) i

theorem DarbouxPartition.strictMono_commonRefinementIndex {a b : ℝ}
    (P Q : DarbouxPartition a b) : StrictMono (P.commonRefinementIndex Q) := by
  intro i j hij
  have hvalues : (P.commonRefinement Q).point (P.commonRefinementIndex Q i) <
      (P.commonRefinement Q).point (P.commonRefinementIndex Q j) := by
    rw [P.commonRefinementIndex_spec Q, P.commonRefinementIndex_spec Q]
    exact P.strict hij
  exact (P.commonRefinement Q).strict.lt_iff_lt.mp hvalues

theorem DarbouxPartition.commonRefinementIndex_left {a b : ℝ}
    (P Q : DarbouxPartition a b) : P.commonRefinementIndex Q 0 = 0 := by
  apply (P.commonRefinement Q).strict.injective
  rw [P.commonRefinementIndex_spec Q, P.left, (P.commonRefinement Q).left]

theorem DarbouxPartition.commonRefinementIndex_right {a b : ℝ}
    (P Q : DarbouxPartition a b) :
    P.commonRefinementIndex Q (Fin.last P.n) = Fin.last (P.commonRefinement Q).n := by
  apply (P.commonRefinement Q).strict.injective
  rw [P.commonRefinementIndex_spec Q, P.right, (P.commonRefinement Q).right]

/-- The prefix of a partition ending at one of its endpoints. -/
def DarbouxPartition.prefix {a b : ℝ} (P : DarbouxPartition a b)
    (k : Fin (P.n + 1)) : DarbouxPartition a (P.point k) := by
  refine {
    n := k.val
    point := fun i => P.point (⟨i.val, by omega⟩ : Fin (P.n + 1))
    left := ?_, right := ?_, strict := ?_ }
  · change P.point 0 = a
    exact P.left
  · apply congrArg P.point
    apply Fin.ext
    rfl
  · intro i j hij
    apply P.strict
    apply Fin.lt_iff_val_lt_val.mpr
    exact Fin.lt_iff_val_lt_val.mp hij

/-- The suffix of a partition beginning at one of its endpoints. -/
def DarbouxPartition.suffix {a b : ℝ} (P : DarbouxPartition a b)
    (k : Fin (P.n + 1)) : DarbouxPartition (P.point k) b := by
  refine {
    n := P.n - k.val
    point := fun i => P.point (⟨k.val + i.val, by omega⟩ : Fin (P.n + 1))
    left := ?_, right := ?_, strict := ?_ }
  · apply congrArg P.point
    apply Fin.ext
    simp
  · change P.point
      (⟨k.val + (Fin.last (P.n - k.val)).val, by omega⟩ : Fin (P.n + 1)) = b
    have hidx :
        (⟨k.val + (Fin.last (P.n - k.val)).val, by omega⟩ : Fin (P.n + 1)) =
          Fin.last P.n := by
      apply Fin.ext
      simp [Fin.last]
      omega
    rw [hidx]
    exact P.right
  · intro i j hij
    apply P.strict
    apply Fin.lt_iff_val_lt_val.mpr
    have hijval : i.val < j.val := Fin.lt_iff_val_lt_val.mp hij
    exact Nat.add_lt_add_left hijval k.val

/-- The prefix of a partition, typed at an equal named endpoint. -/
def DarbouxPartition.prefixAt {a b c : ℝ} (P : DarbouxPartition a b)
    (k : Fin (P.n + 1)) (h : P.point k = c) : DarbouxPartition a c := by
  refine {
    n := k.val
    point := fun i => P.point (⟨i.val, by omega⟩ : Fin (P.n + 1))
    left := ?_
    right := ?_
    strict := ?_ }
  · change P.point 0 = a
    exact P.left
  · change P.point (⟨k.val, by omega⟩ : Fin (P.n + 1)) = c
    have hk : (⟨k.val, by omega⟩ : Fin (P.n + 1)) = k := by
      apply Fin.ext
      rfl
    rw [hk]
    exact h
  · intro i j hij
    apply P.strict
    exact Fin.lt_def.mpr (Fin.lt_def.mp hij)

/-- The suffix of a partition, typed at an equal named endpoint. -/
def DarbouxPartition.suffixAt {a b c : ℝ} (P : DarbouxPartition a b)
    (k : Fin (P.n + 1)) (h : P.point k = c) : DarbouxPartition c b := by
  refine {
    n := P.n - k.val
    point := fun i => P.point (⟨k.val + i.val, by omega⟩ : Fin (P.n + 1))
    left := ?_
    right := ?_
    strict := ?_ }
  · change P.point (⟨k.val + 0, by omega⟩ : Fin (P.n + 1)) = c
    have hk : (⟨k.val + 0, by omega⟩ : Fin (P.n + 1)) = k := by
      apply Fin.ext
      simp
    rw [hk]
    exact h
  · change P.point
      (⟨k.val + (Fin.last (P.n - k.val)).val, by omega⟩ : Fin (P.n + 1)) = b
    have hidx :
        (⟨k.val + (Fin.last (P.n - k.val)).val, by omega⟩ : Fin (P.n + 1)) =
          Fin.last P.n := by
      apply Fin.ext
      simp [Fin.last]
      omega
    rw [hidx]
    exact P.right
  · intro i j hij
    apply P.strict
    apply Fin.lt_def.mpr
    have hijval : i.val < j.val := Fin.lt_def.mp hij
    exact Nat.add_lt_add_left hijval k.val

/-- The three-point partition that records an interior cut. -/
def DarbouxPartition.interiorCut {a b c : ℝ} (hac : a < c) (hcb : c < b) :
    DarbouxPartition a b := by
  let point : Fin 3 → ℝ := fun i =>
    if i.val = 0 then a else if i.val = 1 then c else b
  refine { n := 2, point := point, left := ?_, right := ?_, strict := ?_ }
  · simp [point]
  · simp [point]
  · intro i j hij
    fin_cases i
    all_goals fin_cases j
    all_goals simp_all [point]
    all_goals linarith

/-- Refine a partition by inserting a prescribed interior point. -/
noncomputable def DarbouxPartition.refineAt {a b : ℝ} (P : DarbouxPartition a b)
    {c : ℝ} (hac : a < c) (hcb : c < b) : DarbouxPartition a b :=
  (DarbouxPartition.interiorCut hac hcb).commonRefinement P

/-- The index of the inserted interior point in a partition refinement. -/
noncomputable def DarbouxPartition.refineAtIndex {a b : ℝ} (P : DarbouxPartition a b)
    {c : ℝ} (hac : a < c) (hcb : c < b) :
    Fin ((P.refineAt hac hcb).n + 1) :=
  (DarbouxPartition.interiorCut hac hcb).commonRefinementIndex P
    ⟨1, by norm_num [DarbouxPartition.interiorCut]⟩

theorem DarbouxPartition.refineAtIndex_spec {a b : ℝ} (P : DarbouxPartition a b)
    {c : ℝ} (hac : a < c) (hcb : c < b) :
    (P.refineAt hac hcb).point (P.refineAtIndex hac hcb) = c := by
  change ((DarbouxPartition.interiorCut hac hcb).commonRefinement P).point
    ((DarbouxPartition.interiorCut hac hcb).commonRefinementIndex P
      ⟨1, by norm_num [DarbouxPartition.interiorCut]⟩) = c
  rw [DarbouxPartition.commonRefinementIndex_spec]
  simp [DarbouxPartition.interiorCut]

/-- The closed cell corresponding to an index of a partition. -/
def DarbouxPartition.cell {a b : ℝ} (P : DarbouxPartition a b) (i : Fin P.n) : Set ℝ :=
  Icc (P.point i.castSucc) (P.point i.succ)

/-- Every endpoint of a partition belongs to the interval it partitions. -/
theorem DarbouxPartition.point_mem_Icc {a b : ℝ} (P : DarbouxPartition a b)
    (i : Fin (P.n + 1)) : P.point i ∈ Icc a b := by
  constructor
  · have h := P.strict.monotone (Fin.zero_le i)
    simpa [P.left] using h
  · have h := P.strict.monotone (Fin.le_last i)
    simpa [P.right] using h

/-- Every point short of the right endpoint belongs to one of the partition cells. -/
theorem DarbouxPartition.exists_cell_covering_point {a b : ℝ}
    (P : DarbouxPartition a b) {x : ℝ} (hx : x ∈ Icc a b) (hxb : x < b) :
    ∃ i : Fin P.n, x ∈ P.cell i ∧ x < P.point i.succ := by
  classical
  let T : Finset (Fin (P.n + 1)) := Finset.univ.filter (fun i => x < P.point i)
  have hT : T.Nonempty := by
    refine ⟨Fin.last P.n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [P.right] using hxb
  let j : Fin (P.n + 1) := T.min' hT
  have hj : j ∈ T := Finset.min'_mem T hT
  have hxj : x < P.point j := (Finset.mem_filter.mp hj).2
  have hj_ne_zero : j ≠ 0 := by
    intro hz
    have hxa : x < a := by simpa [hz, P.left] using hxj
    exact (not_lt_of_ge hx.1) hxa
  let i : Fin P.n := j.pred hj_ne_zero
  have hsucc : i.succ = j := by simpa [i] using Fin.succ_pred j hj_ne_zero
  have hleft : P.point i.castSucc ≤ x := by
    by_contra hnot
    have hlt : x < P.point i.castSucc := lt_of_not_ge hnot
    have hi : i.castSucc ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hjle : j ≤ i.castSucc := Finset.min'_le T i.castSucc hi
    have hltIndex : i.castSucc < j := by rw [← hsucc]; exact i.castSucc_lt_succ
    exact (not_le_of_gt hltIndex) hjle
  have hright : x ≤ P.point i.succ := by simpa [hsucc] using hxj.le
  refine ⟨i, ?_, ?_⟩
  · change P.point i.castSucc ≤ x ∧ x ≤ P.point i.succ
    exact ⟨hleft, hright⟩
  · simpa [hsucc] using hxj

/-- Each cell of the common refinement lies inside a cell of the first partition. -/
theorem DarbouxPartition.cell_commonRefinement_subset_left {a b : ℝ}
    (P Q : DarbouxPartition a b) (j : Fin (DarbouxPartition.commonRefinement P Q).n) :
    ∃ i : Fin P.n, (DarbouxPartition.commonRefinement P Q).cell j ⊆ P.cell i := by
  let R := DarbouxPartition.commonRefinement P Q
  have hxIcc := R.point_mem_Icc j.castSucc
  have hyIcc := R.point_mem_Icc j.succ
  have hxy : R.point j.castSucc < R.point j.succ := R.strict j.castSucc_lt_succ
  have hxb : R.point j.castSucc < b := lt_of_lt_of_le hxy hyIcc.2
  obtain ⟨i, hcell, hleft_lt_next⟩ := P.exists_cell_covering_point hxIcc hxb
  have hnext_mem : P.point i.succ ∈ Set.range R.point := by
    rw [DarbouxPartition.range_commonRefinement]
    exact Or.inl ⟨i.succ, rfl⟩
  obtain ⟨k, hk⟩ := Set.mem_range.mp hnext_mem
  have hidx : j.castSucc < k := by
    by_contra hnot
    have hle : k ≤ j.castSucc := le_of_not_gt hnot
    have hpointle := R.strict.monotone hle
    rw [hk] at hpointle
    exact (not_lt_of_ge hpointle) (by simpa [hk] using hleft_lt_next)
  have hsucc_le : j.succ ≤ k := by
    apply Fin.le_iff_val_le_val.mpr
    have hval := Fin.lt_def.mp hidx
    simpa using Nat.succ_le_of_lt hval
  have hupper : R.point j.succ ≤ P.point i.succ := by
    calc
      R.point j.succ ≤ R.point k := R.strict.monotone hsucc_le
      _ = P.point i.succ := hk
  change P.point i.castSucc ≤ R.point j.castSucc ∧ R.point j.castSucc ≤ P.point i.succ at hcell
  refine ⟨i, ?_⟩
  intro y hy
  change R.point j.castSucc ≤ y ∧ y ≤ R.point j.succ at hy
  change P.point i.castSucc ≤ y ∧ y ≤ P.point i.succ
  exact ⟨le_trans hcell.1 hy.1, le_trans hy.2 hupper⟩

theorem DarbouxPartition.cell_subset_implies_commonRefinementIndex_bounds {a b : ℝ}
    (P Q : DarbouxPartition a b) (i : Fin P.n) (j : Fin (P.commonRefinement Q).n)
    (hcell : (P.commonRefinement Q).cell j ⊆ P.cell i) :
    P.commonRefinementIndex Q i.castSucc ≤ j.castSucc ∧
      j.succ ≤ P.commonRefinementIndex Q i.succ := by
  let R := P.commonRefinement Q
  have hleft : R.point j.castSucc ∈ R.cell j := by
    change R.point j.castSucc ≤ R.point j.castSucc ∧ R.point j.castSucc ≤ R.point j.succ
    exact ⟨le_rfl, (R.strict j.castSucc_lt_succ).le⟩
  have hright : R.point j.succ ∈ R.cell j := by
    change R.point j.castSucc ≤ R.point j.succ ∧ R.point j.succ ≤ R.point j.succ
    exact ⟨(R.strict j.castSucc_lt_succ).le, le_rfl⟩
  have hleft_bound : P.point i.castSucc ≤ R.point j.castSucc := (hcell hleft).1
  have hright_bound : R.point j.succ ≤ P.point i.succ := (hcell hright).2
  constructor
  · by_contra hnot
    have hlt : j.castSucc < P.commonRefinementIndex Q i.castSucc := lt_of_not_ge hnot
    have hpoint := R.strict hlt
    rw [P.commonRefinementIndex_spec Q] at hpoint
    exact (not_lt_of_ge hleft_bound) hpoint
  · by_contra hnot
    have hlt : P.commonRefinementIndex Q i.succ < j.succ := lt_of_not_ge hnot
    have hpoint := R.strict hlt
    rw [P.commonRefinementIndex_spec Q] at hpoint
    exact (not_lt_of_ge hright_bound) hpoint

theorem DarbouxPartition.commonRefinement_cell_subset_of_index_bounds {a b : ℝ}
    (P Q : DarbouxPartition a b) (i : Fin P.n) (j : Fin (P.commonRefinement Q).n)
    (hlo : P.commonRefinementIndex Q i.castSucc ≤ j.castSucc)
    (hhi : j.succ ≤ P.commonRefinementIndex Q i.succ) :
    (P.commonRefinement Q).cell j ⊆ P.cell i := by
  let R := P.commonRefinement Q
  have hleft : P.point i.castSucc ≤ R.point j.castSucc := by
    calc
      P.point i.castSucc = R.point (P.commonRefinementIndex Q i.castSucc) :=
        (P.commonRefinementIndex_spec Q i.castSucc).symm
      _ ≤ R.point j.castSucc := R.strict.monotone hlo
  have hright : R.point j.succ ≤ P.point i.succ := by
    calc
      R.point j.succ ≤ R.point (P.commonRefinementIndex Q i.succ) := R.strict.monotone hhi
      _ = P.point i.succ := P.commonRefinementIndex_spec Q i.succ
  intro x hx
  change R.point j.castSucc ≤ x ∧ x ≤ R.point j.succ at hx
  change P.point i.castSucc ≤ x ∧ x ≤ P.point i.succ
  exact ⟨le_trans hleft hx.1, le_trans hx.2 hright⟩

noncomputable def DarbouxPartition.parentCellIndex {a b : ℝ}
    (P Q : DarbouxPartition a b) (j : Fin (P.commonRefinement Q).n) : Fin P.n :=
  Classical.choose (P.cell_commonRefinement_subset_left Q j)

theorem DarbouxPartition.parentCellIndex_subset {a b : ℝ}
    (P Q : DarbouxPartition a b) (j : Fin (P.commonRefinement Q).n) :
    (P.commonRefinement Q).cell j ⊆ P.cell (P.parentCellIndex Q j) :=
  Classical.choose_spec (P.cell_commonRefinement_subset_left Q j)

theorem DarbouxPartition.parentCellIndex_eq_iff_index_bounds {a b : ℝ}
    (P Q : DarbouxPartition a b) (i : Fin P.n) (j : Fin (P.commonRefinement Q).n) :
    P.parentCellIndex Q j = i ↔
      P.commonRefinementIndex Q i.castSucc ≤ j.castSucc ∧
        j.succ ≤ P.commonRefinementIndex Q i.succ := by
  constructor
  · intro hparent
    exact P.cell_subset_implies_commonRefinementIndex_bounds Q i j (by
      simpa [hparent] using P.parentCellIndex_subset Q j)
  · intro hbounds
    let k := P.parentCellIndex Q j
    have hk_bounds := P.cell_subset_implies_commonRefinementIndex_bounds Q k j
      (P.parentCellIndex_subset Q j)
    have hki : k = i := by
      rcases lt_trichotomy i k with hik | heq | hki
      · have hstep : i.succ ≤ k.castSucc := Fin.succ_le_castSucc_iff.mpr hik
        have hindices := (P.strictMono_commonRefinementIndex Q).monotone hstep
        have hcycle := hbounds.2.trans (hindices.trans hk_bounds.1)
        exact False.elim ((not_le_of_gt j.castSucc_lt_succ) hcycle)
      · exact heq.symm
      · have hstep : k.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hki
        have hindices := (P.strictMono_commonRefinementIndex Q).monotone hstep
        have hcycle := hk_bounds.2.trans (hindices.trans hbounds.1)
        exact False.elim ((not_le_of_gt j.castSucc_lt_succ) hcycle)
    simpa [k] using hki
/-- The fine-cell widths inside a coarse cell telescope to the coarse width. -/
theorem DarbouxPartition.parentCellIndex_width_sum {a b : ℝ}
    (P Q : DarbouxPartition a b) (i : Fin P.n) :
    Finset.sum (Finset.univ.filter (fun k : Fin (P.commonRefinement Q).n =>
        P.parentCellIndex Q k = i))
      (fun j => (P.commonRefinement Q).point j.succ - (P.commonRefinement Q).point j.castSucc) =
      P.point i.succ - P.point i.castSucc := by
  classical
  let R := P.commonRefinement Q
  let κ := P.commonRefinementIndex Q
  let lo := (κ i.castSucc).val
  let hi := (κ i.succ).val
  let s : Finset (Fin R.n) := Finset.univ.filter (fun j => P.parentCellIndex Q j = i)
  let F : ℕ → ℝ := fun k => R.point ⟨min k R.n, by omega⟩
  have hlohi : lo < hi := by
    exact_mod_cast (P.strictMono_commonRefinementIndex Q) i.castSucc_lt_succ
  have hhi_le : hi ≤ R.n := Nat.le_of_lt_succ (κ i.succ).isLt
  have hF (e : Fin (R.n + 1)) : F e.val = R.point e := by
    dsimp [F]
    congr 1
    apply Fin.ext
    simp [Nat.min_eq_left (Nat.le_of_lt_succ e.isLt)]
  have hmap : ∀ j ∈ s, (j : ℕ) ∈ Finset.Ico lo hi := by
    intro j hj
    have hbounds := (P.parentCellIndex_eq_iff_index_bounds Q i j).mp
      (Finset.mem_filter.mp hj).2
    rw [Finset.mem_Ico]
    constructor
    · have h := Fin.le_iff_val_le_val.mp hbounds.1
      simpa [lo] using h
    · have h := Fin.le_iff_val_le_val.mp hbounds.2
      exact Nat.lt_of_succ_le (by simpa [hi] using h)
  have hwidth : ∑ k ∈ Finset.Ico lo hi, (F (k + 1) - F k) = F hi - F lo := by
    rw [Finset.sum_Ico_eq_sub _ (Nat.le_of_lt hlohi), Finset.sum_range_sub, Finset.sum_range_sub]
    ring
  calc
    Finset.sum s (fun j => R.point j.succ - R.point j.castSucc) =
        ∑ k ∈ Finset.Ico lo hi, (F (k + 1) - F k) := by
      refine Finset.sum_bij (s := s) (t := Finset.Ico lo hi)
        (f := fun j : Fin R.n => R.point j.succ - R.point j.castSucc)
        (g := fun k : ℕ => F (k + 1) - F k) (fun j _ => (j : ℕ)) ?_ ?_ ?_ ?_
      · exact hmap
      · intro j hj k hk hval
        exact Fin.ext hval
      · intro k hk
        have hk' := Finset.mem_Ico.mp hk
        have hbound : k < R.n := lt_of_lt_of_le hk'.2 hhi_le
        let j : Fin R.n := ⟨k, hbound⟩
        have hleft : κ i.castSucc ≤ j.castSucc := by
          apply Fin.le_iff_val_le_val.mpr
          simpa [j, lo] using hk'.1
        have hright : j.succ ≤ κ i.succ := by
          apply Fin.le_iff_val_le_val.mpr
          have : k + 1 ≤ hi := Nat.succ_le_of_lt hk'.2
          simpa [j, hi] using this
        have hjparent := (P.parentCellIndex_eq_iff_index_bounds Q i j).mpr ⟨hleft, hright⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjparent⟩, rfl⟩
      · intro j hj
        have hsuccF : F ((j : ℕ) + 1) = R.point j.succ := by
          simpa using hF j.succ
        have hcastF : F (j : ℕ) = R.point j.castSucc := by
          simpa using hF j.castSucc
        rw [hsuccF, hcastF]
    _ = F hi - F lo := hwidth
    _ = P.point i.succ - P.point i.castSucc := by
      rw [hF (κ i.succ), hF (κ i.castSucc), P.commonRefinementIndex_spec Q,
        P.commonRefinementIndex_spec Q]
/-- The mesh is the largest length of a partition cell (zero for the degenerate partition). -/
noncomputable def DarbouxPartition.mesh {a b : ℝ} (P : DarbouxPartition a b) : ℝ :=
  sSup (Set.range fun i : Fin P.n => P.point i.succ - P.point i.castSucc)

/-- Every cell width is bounded above by the mesh. -/
theorem DarbouxPartition.cell_width_le_mesh {a b : ℝ} (P : DarbouxPartition a b)
    (i : Fin P.n) :
    P.point i.succ - P.point i.castSucc ≤ P.mesh := by
  unfold DarbouxPartition.mesh
  exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩

/-- Meshes of nontrivial partitions are nonnegative. -/
theorem DarbouxPartition.mesh_nonneg_of_pos {a b : ℝ} (P : DarbouxPartition a b)
    (hn : 0 < P.n) : 0 ≤ P.mesh := by
  have i : Fin P.n := ⟨0, by omega⟩
  have hwidth : 0 ≤ P.point i.succ - P.point i.castSucc :=
    sub_nonneg.mpr (P.strict i.castSucc_lt_succ).le
  exact hwidth.trans (P.cell_width_le_mesh i)

/-- The upper Darboux sum, formed from the supremum on each closed cell. -/
@[book_ref "ra-u04-def-darboux"]
noncomputable def upperDarbouxSum {a b : ℝ} (f : ℝ → ℝ) (P : DarbouxPartition a b) : ℝ := by
  classical
  exact ∑ i : Fin P.n,
    sSup (f '' P.cell i) * (P.point i.succ - P.point i.castSucc)

/-- The lower Darboux sum, formed from the infimum on each closed cell. -/
@[book_ref "ra-u04-def-darboux"]
noncomputable def lowerDarbouxSum {a b : ℝ} (f : ℝ → ℝ) (P : DarbouxPartition a b) : ℝ := by
  classical
  exact ∑ i : Fin P.n,
    sInf (f '' P.cell i) * (P.point i.succ - P.point i.castSucc)

theorem lowerDarbouxSum_prefixAt_eq {a b c : ℝ} (P : DarbouxPartition a b)
    (f : ℝ → ℝ) (k : Fin (P.n + 1)) (h : P.point k = c) :
    lowerDarbouxSum f (P.prefixAt k h) = lowerDarbouxSum f (P.prefix k) := by
  classical
  unfold lowerDarbouxSum
  apply Finset.sum_congr rfl
  intro i hi
  rfl

theorem lowerDarbouxSum_suffixAt_eq {a b c : ℝ} (P : DarbouxPartition a b)
    (f : ℝ → ℝ) (k : Fin (P.n + 1)) (h : P.point k = c) :
    lowerDarbouxSum f (P.suffixAt k h) = lowerDarbouxSum f (P.suffix k) := by
  classical
  unfold lowerDarbouxSum
  apply Finset.sum_congr rfl
  intro i hi
  rfl

theorem upperDarbouxSum_prefixAt_eq {a b c : ℝ} (P : DarbouxPartition a b)
    (f : ℝ → ℝ) (k : Fin (P.n + 1)) (h : P.point k = c) :
    upperDarbouxSum f (P.prefixAt k h) = upperDarbouxSum f (P.prefix k) := by
  classical
  unfold upperDarbouxSum
  apply Finset.sum_congr rfl
  intro i hi
  rfl

theorem upperDarbouxSum_suffixAt_eq {a b c : ℝ} (P : DarbouxPartition a b)
    (f : ℝ → ℝ) (k : Fin (P.n + 1)) (h : P.point k = c) :
    upperDarbouxSum f (P.suffixAt k h) = upperDarbouxSum f (P.suffix k) := by
  classical
  unfold upperDarbouxSum
  apply Finset.sum_congr rfl
  intro i hi
  rfl

/-- Lower sums split exactly at a partition endpoint. -/
theorem lowerDarbouxSum_eq_prefix_add_suffix {a b : ℝ} (P : DarbouxPartition a b)
    (f : ℝ → ℝ) (k : Fin (P.n + 1)) :
    lowerDarbouxSum f P =
      lowerDarbouxSum f (P.prefix k) + lowerDarbouxSum f (P.suffix k) := by
  classical
  unfold lowerDarbouxSum
  let m := k.val
  let n := P.n - k.val
  have hsplit : m + n = P.n := by
    dsimp [m, n]
    exact Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)
  let summand : Fin P.n → ℝ := fun i =>
    sInf (f '' P.cell i) * (P.point i.succ - P.point i.castSucc)
  have hsum : (∑ i : Fin P.n, summand i) =
      ∑ j : Fin (m + n), summand (Fin.cast hsplit j) := by
    refine Finset.sum_bij (s := Finset.univ) (t := Finset.univ)
      (f := fun i : Fin P.n => summand i)
      (g := fun j : Fin (m + n) => summand (Fin.cast hsplit j))
      (fun i _ => Fin.cast hsplit.symm i) ?_ ?_ ?_ ?_
    · intro i hi
      simp
    · intro i hi j hj hij
      apply Fin.ext
      simpa using congrArg Fin.val hij
    · intro j hj
      refine ⟨Fin.cast hsplit j, by simp, ?_⟩
      simp
    · intro i hi
      simp
  rw [hsum, Fin.sum_univ_add]
  congr 1

/-- Upper sums split exactly at a partition endpoint. -/
theorem upperDarbouxSum_eq_prefix_add_suffix {a b : ℝ} (P : DarbouxPartition a b)
    (f : ℝ → ℝ) (k : Fin (P.n + 1)) :
    upperDarbouxSum f P =
      upperDarbouxSum f (P.prefix k) + upperDarbouxSum f (P.suffix k) := by
  classical
  unfold upperDarbouxSum
  let m := k.val
  let n := P.n - k.val
  have hsplit : m + n = P.n := by
    dsimp [m, n]
    exact Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)
  let summand : Fin P.n → ℝ := fun i =>
    sSup (f '' P.cell i) * (P.point i.succ - P.point i.castSucc)
  have hsum : (∑ i : Fin P.n, summand i) =
      ∑ j : Fin (m + n), summand (Fin.cast hsplit j) := by
    refine Finset.sum_bij (s := Finset.univ) (t := Finset.univ)
      (f := fun i : Fin P.n => summand i)
      (g := fun j : Fin (m + n) => summand (Fin.cast hsplit j))
      (fun i _ => Fin.cast hsplit.symm i) ?_ ?_ ?_ ?_
    · intro i hi
      simp
    · intro i hi j hj hij
      apply Fin.ext
      simpa using congrArg Fin.val hij
    · intro j hj
      refine ⟨Fin.cast hsplit j, by simp, ?_⟩
      simp
    · intro i hi
      simp
  rw [hsum, Fin.sum_univ_add]
  congr 1

/-- The Darboux gap splits at a partition endpoint. -/
theorem darbouGap_eq_prefix_add_suffix {a b : ℝ} (P : DarbouxPartition a b)
    (f : ℝ → ℝ) (k : Fin (P.n + 1)) :
    (upperDarbouxSum f P - lowerDarbouxSum f P) =
      (upperDarbouxSum f (P.prefix k) - lowerDarbouxSum f (P.prefix k)) +
        (upperDarbouxSum f (P.suffix k) - lowerDarbouxSum f (P.suffix k)) := by
  rw [upperDarbouxSum_eq_prefix_add_suffix, lowerDarbouxSum_eq_prefix_add_suffix]
  ring

/-- A tagged sum for a partition, with one tag selected in each cell. -/
def taggedRiemannSum {a b : ℝ} (f : ℝ → ℝ) (P : DarbouxPartition a b)
    (tag : Fin P.n → ℝ) : ℝ :=
  ∑ i : Fin P.n, f (tag i) * (P.point i.succ - P.point i.castSucc)

/-- The cells of `P` whose interiors contain an endpoint of `Q`. -/
noncomputable def DarbouxPartition.straddlingCells {a b : ℝ}
    (P Q : DarbouxPartition a b) : Finset (Fin P.n) := by
  classical
  exact Finset.univ.filter (fun i =>
    ∃ j : Fin (Q.n + 1), P.point i.castSucc < Q.point j ∧ Q.point j < P.point i.succ)

/-- Distinct fine cells straddling coarse endpoints can be charged to distinct
coarse endpoints. -/
theorem DarbouxPartition.straddlingCells_card_le {a b : ℝ}
    (P Q : DarbouxPartition a b) : (P.straddlingCells Q).card ≤ Q.n + 1 := by
  classical
  have hexists (i : {i // i ∈ P.straddlingCells Q}) :
      ∃ j : Fin (Q.n + 1), P.point i.val.castSucc < Q.point j ∧
        Q.point j < P.point i.val.succ := by
    simpa [DarbouxPartition.straddlingCells] using i.property
  let pick : {i // i ∈ P.straddlingCells Q} → Fin (Q.n + 1) :=
    fun i => Classical.choose (hexists i)
  have hpick (i : {i // i ∈ P.straddlingCells Q}) :
      P.point i.val.castSucc < Q.point (pick i) ∧ Q.point (pick i) < P.point i.val.succ :=
    Classical.choose_spec (hexists i)
  have hinj : Function.Injective pick := by
    intro i k hik
    apply Subtype.ext
    rcases lt_trichotomy i.val k.val with hil | heq | hki
    · have hsep : P.point i.val.succ ≤ P.point k.val.castSucc :=
        P.strict.monotone (Fin.succ_le_castSucc_iff.mpr hil)
      have hkleft := hpick k |>.1
      rw [← hik] at hkleft
      linarith [hpick i |>.2]
    · exact heq
    · have hsep : P.point k.val.succ ≤ P.point i.val.castSucc :=
        P.strict.monotone (Fin.succ_le_castSucc_iff.mpr hki)
      have hileft := hpick i |>.1
      rw [hik] at hileft
      linarith [hpick k |>.2]
  have hcard := Fintype.card_le_of_injective pick hinj
  simpa using hcard

/-- The total width of straddling cells is bounded by their count times the mesh. -/
theorem DarbouxPartition.straddlingCells_width_sum_le_mesh {a b : ℝ}
    (P Q : DarbouxPartition a b) :
    Finset.sum (P.straddlingCells Q)
        (fun i : Fin P.n => P.point i.succ - P.point i.castSucc) ≤
      ((Q.n + 1 : ℕ) : ℝ) * P.mesh := by
  classical
  by_cases hn : P.n = 0
  · have hmesh : P.mesh = 0 := by
      unfold DarbouxPartition.mesh
      have hrange :
          Set.range (fun i : Fin P.n => P.point i.succ - P.point i.castSucc) = ∅ := by
        ext x
        simp only [Set.mem_range, Set.mem_empty_iff_false]
        constructor
        · rintro ⟨i, hi⟩
          exact Fin.elim0 (Fin.cast hn i)
        · intro hx
          exact False.elim hx
      rw [hrange]
      simp
    simp [DarbouxPartition.straddlingCells, hmesh, hn]
  · have hnpos : 0 < P.n := by omega
    have hmesh : 0 ≤ P.mesh := P.mesh_nonneg_of_pos hnpos
    have hsum :
        Finset.sum (P.straddlingCells Q)
            (fun i : Fin P.n => P.point i.succ - P.point i.castSucc) ≤
          ((P.straddlingCells Q).card : ℝ) * P.mesh := by
      have h := Finset.sum_le_card_nsmul (P.straddlingCells Q)
        (fun i : Fin P.n => P.point i.succ - P.point i.castSucc) P.mesh (by
          intro i hi
          exact P.cell_width_le_mesh i)
      simpa [nsmul_eq_mul] using h
    have hcard : ((P.straddlingCells Q).card : ℝ) ≤ ((Q.n + 1 : ℕ) : ℝ) := by
      exact_mod_cast P.straddlingCells_card_le Q
    calc
      Finset.sum (P.straddlingCells Q)
          (fun i : Fin P.n => P.point i.succ - P.point i.castSucc) ≤
          ((P.straddlingCells Q).card : ℝ) * P.mesh := hsum
      _ ≤ ((Q.n + 1 : ℕ) : ℝ) * P.mesh := mul_le_mul_of_nonneg_right hcard hmesh

/-- A cell containing no interior endpoint of `Q` lies in one cell of `Q`. -/
theorem DarbouxPartition.cell_subset_coarse_of_not_straddling {a b : ℝ}
    (P Q : DarbouxPartition a b) (i : Fin P.n)
    (hi : i ∉ P.straddlingCells Q) :
    ∃ j : Fin Q.n, P.cell i ⊆ Q.cell j := by
  have hleftIcc := P.point_mem_Icc i.castSucc
  have hleft_lt_b : P.point i.castSucc < b :=
    lt_of_lt_of_le (P.strict i.castSucc_lt_succ) (P.point_mem_Icc i.succ).2
  obtain ⟨j, hleft_cell, hleft_lt_right⟩ :=
    Q.exists_cell_covering_point hleftIcc hleft_lt_b
  have hright : P.point i.succ ≤ Q.point j.succ := by
    by_contra hnot
    have hright_lt : Q.point j.succ < P.point i.succ := lt_of_not_ge hnot
    have hmem : i ∈ P.straddlingCells Q := by
      simp only [DarbouxPartition.straddlingCells, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j.succ, hleft_lt_right, hright_lt⟩
    exact hi hmem
  refine ⟨j, ?_⟩
  intro x hx
  change P.point i.castSucc ≤ x ∧ x ≤ P.point i.succ at hx
  change Q.point j.castSucc ≤ x ∧ x ≤ Q.point j.succ
  exact ⟨le_trans hleft_cell.1 hx.1, le_trans hx.2 hright⟩

/-- The set of all upper Darboux sums for partitions of `[a,b]`. -/
noncomputable def upperDarbouxSums (f : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  Set.range fun P : DarbouxPartition a b => upperDarbouxSum f P

/-- The set of all lower Darboux sums for partitions of `[a,b]`. -/
noncomputable def lowerDarbouxSums (f : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  Set.range fun P : DarbouxPartition a b => lowerDarbouxSum f P

/-- Boundedness of a real-valued function on the closed interval `[a,b]`. -/
def BoundedOnInterval (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc a b, |f x| ≤ M

/-- The infimum of all upper Darboux sums. -/
noncomputable def upperDarbouxIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf (upperDarbouxSums f a b)

/-- The supremum of all lower Darboux sums. -/
noncomputable def lowerDarbouxIntegral (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup (lowerDarbouxSums f a b)

/-- A bounded function on `[a,b]` is Riemann integrable when its lower and upper
Darboux integrals agree. -/
@[book_ref "ra-u04-def-riemann"]
def RiemannIntegrable (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  a ≤ b ∧ BoundedOnInterval f a b ∧ lowerDarbouxIntegral f a b = upperDarbouxIntegral f a b

/-- Values on a bounded partition cell lie between its infimum and supremum. -/
theorem DarbouxPartition.cell_value_bounds {a b : ℝ} (P : DarbouxPartition a b)
    (f : ℝ → ℝ) (hf : BoundedOnInterval f a b) (i : Fin P.n) {x : ℝ}
    (hx : x ∈ P.cell i) :
    sInf (f '' P.cell i) ≤ f x ∧ f x ≤ sSup (f '' P.cell i) := by
  classical
  rcases hf with ⟨M, hM, hMf⟩
  have hcell_subset : P.cell i ⊆ Icc a b := by
    intro y hy
    change P.point i.castSucc ≤ y ∧ y ≤ P.point i.succ at hy
    exact ⟨le_trans (P.point_mem_Icc i.castSucc).1 hy.1,
      le_trans hy.2 (P.point_mem_Icc i.succ).2⟩
  have hbelow : BddBelow (f '' P.cell i) := by
    refine ⟨-M, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact (abs_le.mp (hMf z (hcell_subset hz))).1
  have habove : BddAbove (f '' P.cell i) := by
    refine ⟨M, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact (abs_le.mp (hMf z (hcell_subset hz))).2
  have hy : f x ∈ f '' P.cell i := ⟨x, hx, rfl⟩
  exact ⟨csInf_le hbelow hy, le_csSup habove hy⟩

/-- The lower Darboux sum of a bounded function is below its upper sum on the same partition. -/
theorem lowerDarbouxSum_le_upperDarbouxSum {a b : ℝ} (f : ℝ → ℝ)
    (P : DarbouxPartition a b) (hf : BoundedOnInterval f a b) :
    lowerDarbouxSum f P ≤ upperDarbouxSum f P := by
  classical
  unfold lowerDarbouxSum upperDarbouxSum
  apply Finset.sum_le_sum
  intro i hi
  have hleft : P.point i.castSucc ∈ P.cell i := by
    change P.point i.castSucc ≤ P.point i.castSucc ∧ P.point i.castSucc ≤ P.point i.succ
    exact ⟨le_rfl, (P.strict i.castSucc_lt_succ).le⟩
  have hvalue := P.cell_value_bounds f hf i hleft
  have hlength : 0 ≤ P.point i.succ - P.point i.castSucc :=
    sub_nonneg.mpr (P.strict i.castSucc_lt_succ).le
  exact mul_le_mul_of_nonneg_right (hvalue.1.trans hvalue.2) hlength

/-- Every tagged sum lies between the lower and upper sums of its partition. -/
theorem lowerDarbouxSum_le_taggedRiemannSum {a b : ℝ} (f : ℝ → ℝ)
    (P : DarbouxPartition a b) (tag : Fin P.n → ℝ)
    (htag : ∀ i, tag i ∈ P.cell i) (hf : BoundedOnInterval f a b) :
    lowerDarbouxSum f P ≤ taggedRiemannSum f P tag := by
  classical
  unfold lowerDarbouxSum taggedRiemannSum
  apply Finset.sum_le_sum
  intro i hi
  have hvalue := P.cell_value_bounds f hf i (htag i)
  have hlength : 0 ≤ P.point i.succ - P.point i.castSucc :=
    sub_nonneg.mpr (P.strict i.castSucc_lt_succ).le
  exact mul_le_mul_of_nonneg_right hvalue.1 hlength

theorem taggedRiemannSum_le_upperDarbouxSum {a b : ℝ} (f : ℝ → ℝ)
    (P : DarbouxPartition a b) (tag : Fin P.n → ℝ)
    (htag : ∀ i, tag i ∈ P.cell i) (hf : BoundedOnInterval f a b) :
    taggedRiemannSum f P tag ≤ upperDarbouxSum f P := by
  classical
  unfold taggedRiemannSum upperDarbouxSum
  apply Finset.sum_le_sum
  intro i hi
  have hvalue := P.cell_value_bounds f hf i (htag i)
  have hlength : 0 ≤ P.point i.succ - P.point i.castSucc :=
    sub_nonneg.mpr (P.strict i.castSucc_lt_succ).le
  exact mul_le_mul_of_nonneg_right hvalue.2 hlength

/-- Cell infima increase, and cell suprema decrease, under inclusion. -/
theorem DarbouxPartition.cell_inf_mono_of_subset {a b : ℝ}
    (P Q : DarbouxPartition a b) (f : ℝ → ℝ) (hf : BoundedOnInterval f a b)
    (i : Fin P.n) (j : Fin Q.n) (hcell : Q.cell j ⊆ P.cell i) :
    sInf (f '' P.cell i) ≤ sInf (f '' Q.cell j) := by
  classical
  have hnonempty : (f '' Q.cell j).Nonempty := by
    refine ⟨f (Q.point j.castSucc), ?_⟩
    refine ⟨Q.point j.castSucc, ?_, rfl⟩
    change Q.point j.castSucc ≤ Q.point j.castSucc ∧ Q.point j.castSucc ≤ Q.point j.succ
    exact ⟨le_rfl, (Q.strict j.castSucc_lt_succ).le⟩
  have hbound : ∀ y ∈ f '' Q.cell j, sInf (f '' P.cell i) ≤ y := by
    rintro y ⟨x, hx, rfl⟩
    exact (P.cell_value_bounds f hf i (hcell hx)).1
  exact le_csInf hnonempty hbound

theorem DarbouxPartition.cell_sup_mono_of_subset {a b : ℝ}
    (P Q : DarbouxPartition a b) (f : ℝ → ℝ) (hf : BoundedOnInterval f a b)
    (i : Fin P.n) (j : Fin Q.n) (hcell : Q.cell j ⊆ P.cell i) :
    sSup (f '' Q.cell j) ≤ sSup (f '' P.cell i) := by
  classical
  have hnonempty : (f '' Q.cell j).Nonempty := by
    refine ⟨f (Q.point j.castSucc), ?_⟩
    refine ⟨Q.point j.castSucc, ?_, rfl⟩
    change Q.point j.castSucc ≤ Q.point j.castSucc ∧ Q.point j.castSucc ≤ Q.point j.succ
    exact ⟨le_rfl, (Q.strict j.castSucc_lt_succ).le⟩
  have hbound : ∀ y ∈ f '' Q.cell j, y ≤ sSup (f '' P.cell i) := by
    rintro y ⟨x, hx, rfl⟩
    exact (P.cell_value_bounds f hf i (hcell hx)).2
  exact csSup_le hnonempty hbound

theorem DarbouxPartition.parentCellIndex_weighted_width_sum {a b : ℝ}
    (P Q : DarbouxPartition a b) (c : Fin P.n → ℝ) :
    (∑ i : Fin P.n, c i * (P.point i.succ - P.point i.castSucc)) =
      ∑ j : Fin (P.commonRefinement Q).n, c (P.parentCellIndex Q j) *
        ((P.commonRefinement Q).point j.succ - (P.commonRefinement Q).point j.castSucc) := by
  classical
  let R := P.commonRefinement Q
  let parent := P.parentCellIndex Q
  have hmap : ∀ j ∈ (Finset.univ : Finset (Fin R.n)),
      parent j ∈ (Finset.univ : Finset (Fin P.n)) := fun _ _ => Finset.mem_univ _
  let fiber : Fin P.n → Finset (Fin R.n) := fun i =>
    Finset.univ.filter (fun j => parent j = i)
  calc
    (∑ i : Fin P.n, c i * (P.point i.succ - P.point i.castSucc)) =
        ∑ i : Fin P.n, Finset.sum (fiber i) (fun j =>
          c i * (R.point j.succ - R.point j.castSucc)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mul_sum, ← P.parentCellIndex_width_sum Q i]
    _ = ∑ i : Fin P.n, Finset.sum (fiber i) (fun j =>
          c (parent j) * (R.point j.succ - R.point j.castSucc)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [(Finset.mem_filter.mp hj).2]
    _ = ∑ j : Fin R.n, c (parent j) * (R.point j.succ - R.point j.castSucc) := by
      simpa [fiber] using (Finset.sum_fiberwise_of_maps_to hmap
        (fun j => c (parent j) * (R.point j.succ - R.point j.castSucc)))

/-- Upper sums decrease under common refinement. -/
theorem upperDarbouxSum_commonRefinement_le {a b : ℝ} (f : ℝ → ℝ)
    (P Q : DarbouxPartition a b) (hf : BoundedOnInterval f a b) :
    upperDarbouxSum f (P.commonRefinement Q) ≤ upperDarbouxSum f P := by
  classical
  let R := P.commonRefinement Q
  let parent := P.parentCellIndex Q
  unfold upperDarbouxSum
  calc
    (∑ j : Fin R.n, sSup (f '' R.cell j) * (R.point j.succ - R.point j.castSucc)) ≤
        ∑ j : Fin R.n, sSup (f '' P.cell (parent j)) * (R.point j.succ - R.point j.castSucc) := by
      apply Finset.sum_le_sum
      intro j hj
      have hsup := P.cell_sup_mono_of_subset R f hf (parent j) j (P.parentCellIndex_subset Q j)
      have hlen : 0 ≤ R.point j.succ - R.point j.castSucc :=
        sub_nonneg.mpr (R.strict j.castSucc_lt_succ).le
      exact mul_le_mul_of_nonneg_right hsup hlen
    _ = ∑ i : Fin P.n, sSup (f '' P.cell i) * (P.point i.succ - P.point i.castSucc) := by
      simpa [R, parent] using
        (P.parentCellIndex_weighted_width_sum Q (fun i => sSup (f '' P.cell i))).symm

/-- Lower sums increase under common refinement. -/
theorem lowerDarbouxSum_le_commonRefinement {a b : ℝ} (f : ℝ → ℝ)
    (P Q : DarbouxPartition a b) (hf : BoundedOnInterval f a b) :
    lowerDarbouxSum f P ≤ lowerDarbouxSum f (P.commonRefinement Q) := by
  classical
  let R := P.commonRefinement Q
  let parent := P.parentCellIndex Q
  unfold lowerDarbouxSum
  calc
    (∑ i : Fin P.n, sInf (f '' P.cell i) * (P.point i.succ - P.point i.castSucc)) =
        ∑ j : Fin R.n, sInf (f '' P.cell (parent j)) * (R.point j.succ - R.point j.castSucc) := by
      simpa [R, parent] using
        P.parentCellIndex_weighted_width_sum Q (fun i => sInf (f '' P.cell i))
    _ ≤ ∑ j : Fin R.n, sInf (f '' R.cell j) * (R.point j.succ - R.point j.castSucc) := by
      apply Finset.sum_le_sum
      intro j hj
      have hinf := P.cell_inf_mono_of_subset R f hf (parent j) j (P.parentCellIndex_subset Q j)
      have hlen : 0 ≤ R.point j.succ - R.point j.castSucc :=
        sub_nonneg.mpr (R.strict j.castSucc_lt_succ).le
      exact mul_le_mul_of_nonneg_right hinf hlen
/-- A lower sum on any partition is below the upper sum on any other partition. -/
theorem lowerDarbouxSum_le_upperDarbouxSum_cross {a b : ℝ} (f : ℝ → ℝ)
    (P Q : DarbouxPartition a b) (hf : BoundedOnInterval f a b) :
    lowerDarbouxSum f P ≤ upperDarbouxSum f Q := by
  calc
    lowerDarbouxSum f P ≤ lowerDarbouxSum f (P.commonRefinement Q) :=
      lowerDarbouxSum_le_commonRefinement f P Q hf
    _ ≤ upperDarbouxSum f (P.commonRefinement Q) :=
      lowerDarbouxSum_le_upperDarbouxSum f (P.commonRefinement Q) hf
    _ = upperDarbouxSum f (Q.commonRefinement P) := by
      rw [P.commonRefinement_comm Q]
    _ ≤ upperDarbouxSum f Q := upperDarbouxSum_commonRefinement_le f Q P hf

theorem lowerDarbouxIntegral_le_upperDarbouxIntegral {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : BoundedOnInterval f a b) :
    lowerDarbouxIntegral f a b ≤ upperDarbouxIntegral f a b := by
  classical
  have hpart : Nonempty (DarbouxPartition a b) := DarbouxPartition.nonempty_of_le hab
  have hlower_nonempty : (lowerDarbouxSums f a b).Nonempty := by
    rcases hpart with ⟨P⟩
    exact ⟨lowerDarbouxSum f P, ⟨P, rfl⟩⟩
  have hupper_nonempty : (upperDarbouxSums f a b).Nonempty := by
    rcases hpart with ⟨P⟩
    exact ⟨upperDarbouxSum f P, ⟨P, rfl⟩⟩
  unfold lowerDarbouxIntegral upperDarbouxIntegral
  apply le_csInf hupper_nonempty
  intro u hu
  rcases Set.mem_range.mp (by simpa [upperDarbouxSums] using hu) with ⟨Q, rfl⟩
  apply csSup_le hlower_nonempty
  intro l hl
  rcases Set.mem_range.mp (by simpa [lowerDarbouxSums] using hl) with ⟨P, rfl⟩
  exact lowerDarbouxSum_le_upperDarbouxSum_cross f P Q hf

/-- Darboux criterion: integrability is equivalent to arbitrarily small Darboux gaps. -/
@[book_ref "ra-u04-thm-darboux"]
theorem darbouxCriterion {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : BoundedOnInterval f a b) :
    RiemannIntegrable f a b ↔
      ∀ ε : ℝ, 0 < ε → ∃ P : DarbouxPartition a b,
        upperDarbouxSum f P - lowerDarbouxSum f P < ε := by
  classical
  have hpart : Nonempty (DarbouxPartition a b) := DarbouxPartition.nonempty_of_le hab
  have hlower_nonempty : (lowerDarbouxSums f a b).Nonempty := by
    rcases hpart with ⟨P⟩
    exact ⟨lowerDarbouxSum f P, ⟨P, rfl⟩⟩
  have hupper_nonempty : (upperDarbouxSums f a b).Nonempty := by
    rcases hpart with ⟨P⟩
    exact ⟨upperDarbouxSum f P, ⟨P, rfl⟩⟩
  have hlower_bdd : BddAbove (lowerDarbouxSums f a b) := by
    rcases hpart with ⟨Q⟩
    refine ⟨upperDarbouxSum f Q, ?_⟩
    intro l hl
    rcases Set.mem_range.mp (by simpa [lowerDarbouxSums] using hl) with ⟨P, rfl⟩
    exact lowerDarbouxSum_le_upperDarbouxSum_cross f P Q hf
  have hupper_bdd : BddBelow (upperDarbouxSums f a b) := by
    rcases hpart with ⟨P⟩
    refine ⟨lowerDarbouxSum f P, ?_⟩
    intro u hu
    rcases Set.mem_range.mp (by simpa [upperDarbouxSums] using hu) with ⟨Q, rfl⟩
    exact lowerDarbouxSum_le_upperDarbouxSum_cross f P Q hf
  constructor
  · intro hri ε hε
    rcases hri with ⟨_, _, hEq⟩
    have hcutL : lowerDarbouxIntegral f a b - ε / 2 < sSup (lowerDarbouxSums f a b) := by
      change lowerDarbouxIntegral f a b - ε / 2 < lowerDarbouxIntegral f a b
      linarith
    obtain ⟨l, hlmem, hlcut⟩ := exists_lt_of_lt_csSup hlower_nonempty hcutL
    obtain ⟨P, hP⟩ := Set.mem_range.mp (by simpa [lowerDarbouxSums] using hlmem)
    have hPcut : lowerDarbouxIntegral f a b - ε / 2 < lowerDarbouxSum f P := by
      simpa [hP] using hlcut
    have hcutU : sInf (upperDarbouxSums f a b) < upperDarbouxIntegral f a b + ε / 2 := by
      change upperDarbouxIntegral f a b < upperDarbouxIntegral f a b + ε / 2
      linarith
    obtain ⟨u, humem, hucut⟩ := exists_lt_of_csInf_lt hupper_nonempty hcutU
    obtain ⟨Q, hQ⟩ := Set.mem_range.mp (by simpa [upperDarbouxSums] using humem)
    have hQcut : upperDarbouxSum f Q < upperDarbouxIntegral f a b + ε / 2 := by
      simpa [hQ] using hucut
    have hlowRef : lowerDarbouxSum f P ≤ lowerDarbouxSum f (P.commonRefinement Q) :=
      lowerDarbouxSum_le_commonRefinement f P Q hf
    have hupperRef : upperDarbouxSum f (P.commonRefinement Q) ≤ upperDarbouxSum f Q := by
      rw [P.commonRefinement_comm Q]
      exact upperDarbouxSum_commonRefinement_le f Q P hf
    refine ⟨P.commonRefinement Q, ?_⟩
    have hgap : upperDarbouxSum f (P.commonRefinement Q) -
        lowerDarbouxSum f (P.commonRefinement Q) ≤
          upperDarbouxSum f Q - lowerDarbouxSum f P := by
      linarith
    linarith
  · intro hsmall
    have horder := lowerDarbouxIntegral_le_upperDarbouxIntegral hab f hf
    have hEq : lowerDarbouxIntegral f a b = upperDarbouxIntegral f a b := by
      apply le_antisymm horder
      by_contra hnot
      have hpos : 0 < upperDarbouxIntegral f a b - lowerDarbouxIntegral f a b :=
        sub_pos.mpr (lt_of_not_ge hnot)
      obtain ⟨P, hgap⟩ := hsmall _ hpos
      have hLmem : lowerDarbouxSum f P ∈ lowerDarbouxSums f a b := ⟨P, rfl⟩
      have hUmem : upperDarbouxSum f P ∈ upperDarbouxSums f a b := ⟨P, rfl⟩
      have hL := le_csSup hlower_bdd hLmem
      have hU := csInf_le hupper_bdd hUmem
      change lowerDarbouxSum f P ≤ lowerDarbouxIntegral f a b at hL
      change upperDarbouxIntegral f a b ≤ upperDarbouxSum f P at hU
      linarith [hL, hU, hgap]
    exact ⟨hab, hf, hEq⟩

/-- A partition of a degenerate interval has no cells. -/
theorem DarbouxPartition.n_eq_zero_of_degenerate {a : ℝ}
    (P : DarbouxPartition a a) : P.n = 0 := by
  by_contra hn
  have hn_pos : 0 < P.n := by omega
  let i : Fin P.n := ⟨0, hn_pos⟩
  have hpoint (j : Fin (P.n + 1)) : P.point j = a := by
    have hj := P.point_mem_Icc j
    exact le_antisymm hj.2 hj.1
  have hlt := P.strict i.castSucc_lt_succ
  rw [hpoint i.castSucc, hpoint i.succ] at hlt
  exact (lt_irrefl a hlt).elim

/-- Lower sums on a degenerate interval vanish. -/
theorem lowerDarbouxSum_eq_zero_of_degenerate {a : ℝ}
    (f : ℝ → ℝ) (P : DarbouxPartition a a) : lowerDarbouxSum f P = 0 := by
  simp [lowerDarbouxSum, DarbouxPartition.n_eq_zero_of_degenerate P]

/-- Upper sums on a degenerate interval vanish. -/
theorem upperDarbouxSum_eq_zero_of_degenerate {a : ℝ}
    (f : ℝ → ℝ) (P : DarbouxPartition a a) : upperDarbouxSum f P = 0 := by
  simp [upperDarbouxSum, DarbouxPartition.n_eq_zero_of_degenerate P]

/-- The lower Darboux integral on a degenerate interval is zero. -/
theorem lowerDarbouxIntegral_eq_zero_of_degenerate (f : ℝ → ℝ) (a : ℝ) :
    lowerDarbouxIntegral f a a = 0 := by
  classical
  have hparts : Nonempty (DarbouxPartition a a) :=
    DarbouxPartition.nonempty_of_le le_rfl
  have hset : lowerDarbouxSums f a a = {0} := by
    ext y
    constructor
    · intro hy
      rcases Set.mem_range.mp (by simpa [lowerDarbouxSums] using hy) with ⟨P, hP⟩
      rw [lowerDarbouxSum_eq_zero_of_degenerate f P] at hP
      simpa [hP]
    · intro hy
      have hy0 : y = 0 := by simpa using hy
      rcases hparts with ⟨P⟩
      refine ⟨P, ?_⟩
      change lowerDarbouxSum f P = y
      rw [lowerDarbouxSum_eq_zero_of_degenerate f P]
      exact hy0.symm
  simp [lowerDarbouxIntegral, hset]

/-- The upper Darboux integral on a degenerate interval is zero. -/
theorem upperDarbouxIntegral_eq_zero_of_degenerate (f : ℝ → ℝ) (a : ℝ) :
    upperDarbouxIntegral f a a = 0 := by
  classical
  have hparts : Nonempty (DarbouxPartition a a) :=
    DarbouxPartition.nonempty_of_le le_rfl
  have hset : upperDarbouxSums f a a = {0} := by
    ext y
    constructor
    · intro hy
      rcases Set.mem_range.mp (by simpa [upperDarbouxSums] using hy) with ⟨P, hP⟩
      rw [upperDarbouxSum_eq_zero_of_degenerate f P] at hP
      simpa [hP]
    · intro hy
      have hy0 : y = 0 := by simpa using hy
      rcases hparts with ⟨P⟩
      refine ⟨P, ?_⟩
      change upperDarbouxSum f P = y
      rw [upperDarbouxSum_eq_zero_of_degenerate f P]
      exact hy0.symm
  simp [upperDarbouxIntegral, hset]

/-- Boundedness suffices for integrability on a degenerate interval. -/
theorem riemannIntegrable_of_bounded_degenerate {a : ℝ} (f : ℝ → ℝ)
    (hf : BoundedOnInterval f a a) : RiemannIntegrable f a a := by
  apply (darbouxCriterion le_rfl f hf).2
  intro ε hε
  rcases DarbouxPartition.nonempty_of_le (a := a) (b := a) le_rfl with ⟨P⟩
  refine ⟨P, ?_⟩
  rw [upperDarbouxSum_eq_zero_of_degenerate f P,
    lowerDarbouxSum_eq_zero_of_degenerate f P]
  simpa using hε

/-- Integrability restricts to either side of a strict interior cut. -/
theorem riemannIntegrable_restrict_interior {a b c : ℝ} (f : ℝ → ℝ)
    (hac : a < c) (hcb : c < b) (hfi : RiemannIntegrable f a b) :
    RiemannIntegrable f a c ∧ RiemannIntegrable f c b := by
  rcases hfi with ⟨hab, hf, hEq⟩
  have hfleft : BoundedOnInterval f a c := by
    rcases hf with ⟨M, hM, hbound⟩
    refine ⟨M, hM, ?_⟩
    intro x hx
    apply hbound x
    exact ⟨hx.1, le_trans hx.2 (le_of_lt hcb)⟩
  have hfright : BoundedOnInterval f c b := by
    rcases hf with ⟨M, hM, hbound⟩
    refine ⟨M, hM, ?_⟩
    intro x hx
    apply hbound x
    exact ⟨le_trans (le_of_lt hac) hx.1, hx.2⟩
  have hsmall := (darbouxCriterion hab f hf).mp ⟨hab, hf, hEq⟩
  have hsmallLeft : ∀ ε : ℝ, 0 < ε → ∃ P : DarbouxPartition a c,
      upperDarbouxSum f P - lowerDarbouxSum f P < ε := by
    intro ε hε
    obtain ⟨P, hP⟩ := hsmall ε hε
    let R := P.refineAt hac hcb
    let k := P.refineAtIndex hac hcb
    let C := DarbouxPartition.interiorCut hac hcb
    have hk : R.point k = c := by
      exact P.refineAtIndex_spec hac hcb
    have hL : lowerDarbouxSum f P ≤ lowerDarbouxSum f R := by
      change lowerDarbouxSum f P ≤ lowerDarbouxSum f (C.commonRefinement P)
      rw [← P.commonRefinement_comm C]
      exact lowerDarbouxSum_le_commonRefinement f P C hf
    have hU : upperDarbouxSum f R ≤ upperDarbouxSum f P := by
      change upperDarbouxSum f (C.commonRefinement P) ≤ upperDarbouxSum f P
      rw [← P.commonRefinement_comm C]
      exact upperDarbouxSum_commonRefinement_le f P C hf
    have hgapR : upperDarbouxSum f R - lowerDarbouxSum f R ≤
        upperDarbouxSum f P - lowerDarbouxSum f P := by
      linarith
    have hsplit := darbouGap_eq_prefix_add_suffix R f k
    have hgapSuffixAt : 0 ≤
        upperDarbouxSum f (R.suffixAt k hk) - lowerDarbouxSum f (R.suffixAt k hk) :=
      sub_nonneg.mpr (lowerDarbouxSum_le_upperDarbouxSum f (R.suffixAt k hk) hfright)
    have hgapSuffix : 0 ≤
        upperDarbouxSum f (R.suffix k) - lowerDarbouxSum f (R.suffix k) := by
      rw [← upperDarbouxSum_suffixAt_eq R f k hk,
        ← lowerDarbouxSum_suffixAt_eq R f k hk]
      exact hgapSuffixAt
    have hgapPrefix_le :
        upperDarbouxSum f (R.prefix k) - lowerDarbouxSum f (R.prefix k) ≤
          upperDarbouxSum f R - lowerDarbouxSum f R := by
      rw [hsplit]
      linarith
    have hgapR_lt : upperDarbouxSum f R - lowerDarbouxSum f R < ε :=
      lt_of_le_of_lt hgapR hP
    refine ⟨R.prefixAt k hk, ?_⟩
    calc
      upperDarbouxSum f (R.prefixAt k hk) - lowerDarbouxSum f (R.prefixAt k hk) =
          upperDarbouxSum f (R.prefix k) - lowerDarbouxSum f (R.prefix k) := by
        rw [upperDarbouxSum_prefixAt_eq R f k hk, lowerDarbouxSum_prefixAt_eq R f k hk]
      _ < ε := lt_of_le_of_lt hgapPrefix_le hgapR_lt
  have hsmallRight : ∀ ε : ℝ, 0 < ε → ∃ P : DarbouxPartition c b,
      upperDarbouxSum f P - lowerDarbouxSum f P < ε := by
    intro ε hε
    obtain ⟨P, hP⟩ := hsmall ε hε
    let R := P.refineAt hac hcb
    let k := P.refineAtIndex hac hcb
    let C := DarbouxPartition.interiorCut hac hcb
    have hk : R.point k = c := by
      exact P.refineAtIndex_spec hac hcb
    have hL : lowerDarbouxSum f P ≤ lowerDarbouxSum f R := by
      change lowerDarbouxSum f P ≤ lowerDarbouxSum f (C.commonRefinement P)
      rw [← P.commonRefinement_comm C]
      exact lowerDarbouxSum_le_commonRefinement f P C hf
    have hU : upperDarbouxSum f R ≤ upperDarbouxSum f P := by
      change upperDarbouxSum f (C.commonRefinement P) ≤ upperDarbouxSum f P
      rw [← P.commonRefinement_comm C]
      exact upperDarbouxSum_commonRefinement_le f P C hf
    have hgapR : upperDarbouxSum f R - lowerDarbouxSum f R ≤
        upperDarbouxSum f P - lowerDarbouxSum f P := by
      linarith
    have hsplit := darbouGap_eq_prefix_add_suffix R f k
    have hgapPrefixAt : 0 ≤
        upperDarbouxSum f (R.prefixAt k hk) - lowerDarbouxSum f (R.prefixAt k hk) :=
      sub_nonneg.mpr (lowerDarbouxSum_le_upperDarbouxSum f (R.prefixAt k hk) hfleft)
    have hgapPrefix : 0 ≤
        upperDarbouxSum f (R.prefix k) - lowerDarbouxSum f (R.prefix k) := by
      rw [← upperDarbouxSum_prefixAt_eq R f k hk,
        ← lowerDarbouxSum_prefixAt_eq R f k hk]
      exact hgapPrefixAt
    have hgapSuffix_le :
        upperDarbouxSum f (R.suffix k) - lowerDarbouxSum f (R.suffix k) ≤
          upperDarbouxSum f R - lowerDarbouxSum f R := by
      rw [hsplit]
      linarith
    have hgapR_lt : upperDarbouxSum f R - lowerDarbouxSum f R < ε :=
      lt_of_le_of_lt hgapR hP
    refine ⟨R.suffixAt k hk, ?_⟩
    calc
      upperDarbouxSum f (R.suffixAt k hk) - lowerDarbouxSum f (R.suffixAt k hk) =
          upperDarbouxSum f (R.suffix k) - lowerDarbouxSum f (R.suffix k) := by
        rw [upperDarbouxSum_suffixAt_eq R f k hk, lowerDarbouxSum_suffixAt_eq R f k hk]
      _ < ε := lt_of_le_of_lt hgapSuffix_le hgapR_lt
  exact ⟨(darbouxCriterion (le_of_lt hac) f hfleft).2 hsmallLeft,
    (darbouxCriterion (le_of_lt hcb) f hfright).2 hsmallRight⟩

/-- An integrable function remains integrable on both subintervals cut by any point. -/
theorem riemannIntegrable_restrict {a b c : ℝ} (f : ℝ → ℝ)
    (hfi : RiemannIntegrable f a b) (hac : a ≤ c) (hcb : c ≤ b) :
    RiemannIntegrable f a c ∧ RiemannIntegrable f c b := by
  by_cases hacEq : a = c
  · subst c
    rcases hfi with ⟨hab, hf, hEq⟩
    rcases hf with ⟨M, hM, hbound⟩
    have hdeg : BoundedOnInterval f a a := by
      refine ⟨M, hM, ?_⟩
      intro x hx
      apply hbound x
      exact ⟨hx.1, le_trans hx.2 hab⟩
    exact ⟨riemannIntegrable_of_bounded_degenerate f hdeg,
      ⟨hab, ⟨M, hM, hbound⟩, hEq⟩⟩
  · by_cases hcbEq : c = b
    · subst b
      rcases hfi with ⟨hab, hf, hEq⟩
      rcases hf with ⟨M, hM, hbound⟩
      have hdeg : BoundedOnInterval f c c := by
        refine ⟨M, hM, ?_⟩
        intro x hx
        apply hbound x
        exact ⟨le_trans hab hx.1, hx.2⟩
      exact ⟨⟨hab, ⟨M, hM, hbound⟩, hEq⟩,
        riemannIntegrable_of_bounded_degenerate f hdeg⟩
    · have hac' : a < c := lt_of_le_of_ne hac hacEq
      have hcb' : c < b := lt_of_le_of_ne hcb hcbEq
      exact riemannIntegrable_restrict_interior f hac' hcb' hfi

/-- A uniform bound on pairwise differences bounds the supremum-infimum gap. -/
theorem sSup_sub_sInf_le_of_pairwise {s : Set ℝ} {η : ℝ} (hne : s.Nonempty)
    (hpair : ∀ x ∈ s, ∀ y ∈ s, x - y ≤ η) : sSup s - sInf s ≤ η := by
  have hbound : ∀ x ∈ s, x ≤ η + sInf s := by
    intro x hx
    have hlow : x - η ≤ sInf s := by
      apply le_csInf hne
      intro y hy
      linarith [hpair x hx y hy]
    linarith
  apply sub_le_iff_le_add.mpr
  exact csSup_le hne hbound

/- The range oscillation on a partition cell is controlled by pairwise
   differences of values on that cell. -/
theorem DarbouxPartition.cell_oscillation_le_of_pairwise {a b : ℝ}
    (P : DarbouxPartition a b) (f : ℝ → ℝ) (i : Fin P.n) (η : ℝ)
    (hpair : ∀ x ∈ P.cell i, ∀ y ∈ P.cell i, f x - f y ≤ η) :
    sSup (f '' P.cell i) - sInf (f '' P.cell i) ≤ η := by
  classical
  have hne : (f '' P.cell i).Nonempty := by
    refine ⟨f (P.point i.castSucc), ?_⟩
    refine ⟨P.point i.castSucc, ?_, rfl⟩
    change P.point i.castSucc ≤ P.point i.castSucc ∧
      P.point i.castSucc ≤ P.point i.succ
    exact ⟨le_rfl, (P.strict i.castSucc_lt_succ).le⟩
  apply sSup_sub_sInf_le_of_pairwise hne
  intro u hu v hv
  rcases hu with ⟨x, hx, rfl⟩
  rcases hv with ⟨y, hy, rfl⟩
  exact hpair x hx y hy

/-- Continuity on a closed interval gives the boundedness used in Darboux integrability. -/
theorem boundedOnInterval_of_continuousOn {a b : ℝ} (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) : BoundedOnInterval f a b := by
  classical
  rcases isCompact_Icc.bddAbove_image hf with ⟨u, hu⟩
  rcases isCompact_Icc.bddBelow_image hf with ⟨l, hl⟩
  refine ⟨max |u| |l|, ?_, ?_⟩
  · exact (abs_nonneg u).trans (le_max_left _ _)
  · intro x hx
    have hupper : f x ≤ u := hu (show f x ∈ f '' Icc a b from ⟨x, hx, rfl⟩)
    have hlower : l ≤ f x := hl (show f x ∈ f '' Icc a b from ⟨x, hx, rfl⟩)
    apply abs_le.mpr
    constructor
    · calc
        -max |u| |l| ≤ -|l| := by exact neg_le_neg (le_max_right _ _)
        _ ≤ l := neg_abs_le l
        _ ≤ f x := hlower
    · calc
        f x ≤ u := hupper
        _ ≤ |u| := le_abs_self u
        _ ≤ max |u| |l| := le_max_left _ _

/-- Continuous functions on compact real intervals are Riemann integrable for the
custom Darboux integral defined in this chapter. -/
@[book_ref "ra-u04-thm-cont-integrable"]
theorem continuousOn_riemannIntegrable {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) : RiemannIntegrable f a b := by
  classical
  have hbounded := boundedOnInterval_of_continuousOn f hf
  apply (darbouxCriterion hab f hbounded).2
  intro ε hε
  by_cases hlt : a < b
  · have hlen : 0 < b - a := sub_pos.mpr hlt
    let η : ℝ := ε / (2 * (b - a))
    have hη : 0 < η := div_pos hε (mul_pos (by norm_num) hlen)
    have hUC : UniformContinuousOn f (Icc a b) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hf
    obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp hUC η hη
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
    have hquot : 0 < (b - a) / δ := div_pos hlen hδ
    have hnpos : 0 < n := by
      have hnreal : 0 < (n : ℝ) := lt_trans hquot hn
      exact_mod_cast hnreal
    have hncast : (b - a) / δ < (n : ℝ) := by exact_mod_cast hn
    have hmul : b - a < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hncast
    have hwidth : (b - a) / (n : ℝ) < δ := by
      apply (div_lt_iff₀ (Nat.cast_pos.mpr hnpos)).2
      nlinarith
    let P := DarbouxPartition.uniformPartition hlt n hnpos
    have hPn : P.n = n := rfl
    have hwidth_P (i : Fin P.n) :
        P.point i.succ - P.point i.castSucc = (b - a) / (n : ℝ) := by
      have hi_eq : Fin.cast hPn i = i := by
        apply Fin.ext
        simp [Fin.cast]
      have hwidth := DarbouxPartition.uniformPartition_width hlt n hnpos (Fin.cast hPn i)
      rw [← hi_eq]
      exact hwidth
    have hsum_width :
        (∑ i : Fin P.n, (P.point i.succ - P.point i.castSucc)) = b - a := by
      calc
        (∑ i : Fin P.n, (P.point i.succ - P.point i.castSucc)) =
            ∑ _i : Fin P.n, ((b - a) / (n : ℝ)) := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hwidth_P i
        _ = (P.n : ℝ) * ((b - a) / (n : ℝ)) := by simp
        _ = b - a := by
              rw [hPn]
              field_simp [ne_of_gt (Nat.cast_pos.mpr hnpos)]
    have hgap : upperDarbouxSum f P - lowerDarbouxSum f P ≤ η * (b - a) := by
      have hterm : ∀ i : Fin P.n,
          (sSup (f '' P.cell i) - sInf (f '' P.cell i)) *
              (P.point i.succ - P.point i.castSucc) ≤
            η * (P.point i.succ - P.point i.castSucc) := by
        intro i
        have hnonempty : (f '' P.cell i).Nonempty := by
          refine ⟨f (P.point i.castSucc), ?_⟩
          refine ⟨P.point i.castSucc, ?_, rfl⟩
          change P.point i.castSucc ≤ P.point i.castSucc ∧ P.point i.castSucc ≤ P.point i.succ
          exact ⟨le_rfl, (P.strict i.castSucc_lt_succ).le⟩
        have hpair : ∀ x ∈ f '' P.cell i, ∀ y ∈ f '' P.cell i, x - y ≤ η := by
          intro fx hfx fy hfy
          rcases hfx with ⟨x, hx, rfl⟩
          rcases hfy with ⟨y, hy, rfl⟩
          have hxI : x ∈ Icc a b := by
            exact ⟨le_trans (P.point_mem_Icc i.castSucc).1 hx.1,
              le_trans hx.2 (P.point_mem_Icc i.succ).2⟩
          have hyI : y ∈ Icc a b := by
            exact ⟨le_trans (P.point_mem_Icc i.castSucc).1 hy.1,
              le_trans hy.2 (P.point_mem_Icc i.succ).2⟩
          change P.point i.castSucc ≤ x ∧ x ≤ P.point i.succ at hx
          change P.point i.castSucc ≤ y ∧ y ≤ P.point i.succ at hy
          have habs : |x - y| ≤ P.point i.succ - P.point i.castSucc := by
            apply abs_le.mpr
            constructor
            · linarith [hx.1, hy.2]
            · linarith [hx.2, hy.1]
          have hdist : dist x y < δ := by
            calc
              dist x y = |x - y| := by rw [dist_eq_norm, Real.norm_eq_abs]
              _ ≤ P.point i.succ - P.point i.castSucc := habs
              _ < δ := by rw [hwidth_P i]; exact hwidth
          have hfxfy := hclose x hxI y hyI hdist
          have hfxfy' : |f x - f y| < η := by
            simpa only [dist_eq_norm, Real.norm_eq_abs] using hfxfy
          exact le_of_lt (abs_lt.mp hfxfy').2
        have hosc := sSup_sub_sInf_le_of_pairwise hnonempty hpair
        have hwidth_nonneg : 0 ≤ P.point i.succ - P.point i.castSucc :=
          sub_nonneg.mpr (P.strict i.castSucc_lt_succ).le
        exact mul_le_mul_of_nonneg_right hosc hwidth_nonneg
      calc
        upperDarbouxSum f P - lowerDarbouxSum f P =
            ∑ i : Fin P.n, ((sSup (f '' P.cell i) - sInf (f '' P.cell i)) *
              (P.point i.succ - P.point i.castSucc)) := by
                unfold upperDarbouxSum lowerDarbouxSum
                rw [← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro i hi
                ring
        _ ≤ ∑ i : Fin P.n, η * (P.point i.succ - P.point i.castSucc) :=
              Finset.sum_le_sum (fun i hi => hterm i)
        _ = η * (b - a) := by
              rw [← Finset.mul_sum, hsum_width]
    have heta : η * (b - a) = ε / 2 := by
      dsimp [η]
      field_simp [ne_of_gt hlen]
    refine ⟨P, ?_⟩
    calc
      upperDarbouxSum f P - lowerDarbouxSum f P ≤ η * (b - a) := hgap
      _ = ε / 2 := heta
      _ < ε := by linarith [hε]
  · have hab' : a = b := le_antisymm hab (le_of_not_gt hlt)
    subst b
    let P : DarbouxPartition a a :=
      { n := 0
        point := fun _ => a
        left := rfl
        right := rfl
        strict := by
          intro i j hij
          have hij' : i = j := by
            apply Fin.ext
            omega
          subst j
          exact (lt_irrefl _ hij).elim }
    refine ⟨P, ?_⟩
    simp [upperDarbouxSum, lowerDarbouxSum]
    linarith


/-- Adjacent differences of a finite sequence telescope. -/
theorem fin_sum_adjacent_sub {n : ℕ} (g : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (g i.succ - g i.castSucc)) = g (Fin.last n) - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hrest :
          (∑ i : Fin n, (g i.succ.succ - g i.succ.castSucc)) =
            g (Fin.last (n + 1)) - g 1 := by
        simpa only [Fin.succ_zero_eq_one, Fin.succ_last, Fin.succ_castSucc] using
          ih (fun i => g i.succ)
      rw [Fin.sum_univ_succ]
      simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero]
      rw [hrest]
      ring

/-- Adjacent values of a function telescope over a Darboux partition. -/
theorem DarbouxPartition.sum_adjacent_sub {a b : ℝ} (P : DarbouxPartition a b)
    (f : ℝ → ℝ) :
    (∑ i : Fin P.n, (f (P.point i.succ) - f (P.point i.castSucc))) = f b - f a := by
  simpa [P.left, P.right] using fin_sum_adjacent_sub (fun i => f (P.point i))


/-- Bounded monotone functions satisfy the Darboux criterion on a compact interval. -/
@[book_ref "ra-u04-prop-monotone"]
theorem monotoneOn_riemannIntegrable {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (hbounded : BoundedOnInterval f a b)
    (hmono : MonotoneOn f (Icc a b) ∨ AntitoneOn f (Icc a b)) :
    RiemannIntegrable f a b := by
  classical
  apply (darbouxCriterion hab f hbounded).2
  intro ε hε
  by_cases hlt : a < b
  · have hlen : 0 < b - a := sub_pos.mpr hlt
    let V : ℝ := |f b - f a| + 1
    have hV : 0 < V := by dsimp [V]; linarith [abs_nonneg (f b - f a)]
    let δ : ℝ := ε / V
    have hδ : 0 < δ := div_pos hε hV
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
    have hquot : 0 < (b - a) / δ := div_pos hlen hδ
    have hnpos : 0 < n := by
      have hnreal : 0 < (n : ℝ) := lt_trans hquot hn
      exact_mod_cast hnreal
    have hncast : (b - a) / δ < (n : ℝ) := by exact_mod_cast hn
    have hmul : b - a < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hncast
    have hwidth : (b - a) / (n : ℝ) < δ := by
      apply (div_lt_iff₀ (Nat.cast_pos.mpr hnpos)).2
      nlinarith
    let P := DarbouxPartition.uniformPartition hlt n hnpos
    have hPn : P.n = n := rfl
    have hwidth_P (i : Fin P.n) :
        P.point i.succ - P.point i.castSucc = (b - a) / (n : ℝ) := by
      have hi_eq : Fin.cast hPn i = i := by
        apply Fin.ext
        simp [Fin.cast]
      have hwidth := DarbouxPartition.uniformPartition_width hlt n hnpos (Fin.cast hPn i)
      rw [← hi_eq]
      exact hwidth
    have hvar_sum :
        (∑ i : Fin P.n, |f (P.point i.succ) - f (P.point i.castSucc)|) =
          |f b - f a| := by
      rcases hmono with hinc | hdec
      · have hcell (i : Fin P.n) :
            0 ≤ f (P.point i.succ) - f (P.point i.castSucc) := by
          apply sub_nonneg.mpr
          exact hinc (P.point_mem_Icc i.castSucc) (P.point_mem_Icc i.succ)
            (P.strict i.castSucc_lt_succ).le
        have hend : f a ≤ f b :=
          hinc (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
            (show b ∈ Icc a b from ⟨hab, le_rfl⟩) hab
        calc
          (∑ i : Fin P.n, |f (P.point i.succ) - f (P.point i.castSucc)|) =
              ∑ i : Fin P.n, (f (P.point i.succ) - f (P.point i.castSucc)) := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [abs_of_nonneg (hcell i)]
          _ = f b - f a := P.sum_adjacent_sub f
          _ = |f b - f a| := (abs_of_nonneg (sub_nonneg.mpr hend)).symm
      · have hcell (i : Fin P.n) :
            f (P.point i.succ) - f (P.point i.castSucc) ≤ 0 := by
          apply sub_nonpos.mpr
          exact hdec (P.point_mem_Icc i.castSucc) (P.point_mem_Icc i.succ)
            (P.strict i.castSucc_lt_succ).le
        have hend : f b ≤ f a :=
          hdec (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
            (show b ∈ Icc a b from ⟨hab, le_rfl⟩) hab
        calc
          (∑ i : Fin P.n, |f (P.point i.succ) - f (P.point i.castSucc)|) =
              ∑ i : Fin P.n, -(f (P.point i.succ) - f (P.point i.castSucc)) := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [abs_of_nonpos (hcell i)]
          _ = -(∑ i : Fin P.n, (f (P.point i.succ) - f (P.point i.castSucc))) :=
                by rw [Finset.sum_neg_distrib]
          _ = -(f b - f a) := by rw [P.sum_adjacent_sub f]
          _ = |f b - f a| := (abs_of_nonpos (sub_nonpos.mpr hend)).symm
    have hgap : upperDarbouxSum f P - lowerDarbouxSum f P ≤
        |f b - f a| * ((b - a) / (n : ℝ)) := by
      have hterm (i : Fin P.n) :
          (sSup (f '' P.cell i) - sInf (f '' P.cell i)) *
              (P.point i.succ - P.point i.castSucc) ≤
            |f (P.point i.succ) - f (P.point i.castSucc)| *
              (P.point i.succ - P.point i.castSucc) := by
        have hnonempty : (f '' P.cell i).Nonempty := by
          refine ⟨f (P.point i.castSucc), ?_⟩
          refine ⟨P.point i.castSucc, ?_, rfl⟩
          change P.point i.castSucc ≤ P.point i.castSucc ∧ P.point i.castSucc ≤ P.point i.succ
          exact ⟨le_rfl, (P.strict i.castSucc_lt_succ).le⟩
        have hpair : ∀ x ∈ f '' P.cell i, ∀ y ∈ f '' P.cell i,
            x - y ≤ |f (P.point i.succ) - f (P.point i.castSucc)| := by
          intro fx hfx fy hfy
          rcases hfx with ⟨x, hx, rfl⟩
          rcases hfy with ⟨y, hy, rfl⟩
          have hxI : x ∈ Icc a b := by
            exact ⟨le_trans (P.point_mem_Icc i.castSucc).1 hx.1,
              le_trans hx.2 (P.point_mem_Icc i.succ).2⟩
          have hyI : y ∈ Icc a b := by
            exact ⟨le_trans (P.point_mem_Icc i.castSucc).1 hy.1,
              le_trans hy.2 (P.point_mem_Icc i.succ).2⟩
          change P.point i.castSucc ≤ x ∧ x ≤ P.point i.succ at hx
          change P.point i.castSucc ≤ y ∧ y ≤ P.point i.succ at hy
          have hleftI := P.point_mem_Icc i.castSucc
          have hrightI := P.point_mem_Icc i.succ
          rcases hmono with hinc | hdec
          · have hxr := hinc hxI hrightI hx.2
            have hly := hinc hleftI hyI hy.1
            have hdiff : f x - f y ≤ f (P.point i.succ) - f (P.point i.castSucc) := by
              linarith
            exact hdiff.trans (le_abs_self _)
          · have hxl := hdec hleftI hxI hx.1
            have hry := hdec hyI hrightI hy.2
            have hdiff : f x - f y ≤ f (P.point i.castSucc) - f (P.point i.succ) := by
              linarith
            have habs : f (P.point i.castSucc) - f (P.point i.succ) ≤
                |f (P.point i.succ) - f (P.point i.castSucc)| := by
              calc
                f (P.point i.castSucc) - f (P.point i.succ) ≤
                    |f (P.point i.castSucc) - f (P.point i.succ)| := le_abs_self _
                _ = |f (P.point i.succ) - f (P.point i.castSucc)| := by
                    rw [show f (P.point i.castSucc) - f (P.point i.succ) =
                      -(f (P.point i.succ) - f (P.point i.castSucc)) by ring, abs_neg]
            exact hdiff.trans habs
        have hosc := sSup_sub_sInf_le_of_pairwise hnonempty hpair
        exact mul_le_mul_of_nonneg_right hosc
          (sub_nonneg.mpr (P.strict i.castSucc_lt_succ).le)
      calc
        upperDarbouxSum f P - lowerDarbouxSum f P =
            ∑ i : Fin P.n, ((sSup (f '' P.cell i) - sInf (f '' P.cell i)) *
              (P.point i.succ - P.point i.castSucc)) := by
                unfold upperDarbouxSum lowerDarbouxSum
                rw [← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro i hi
                ring
        _ ≤ ∑ i : Fin P.n,
            |f (P.point i.succ) - f (P.point i.castSucc)| *
              (P.point i.succ - P.point i.castSucc) :=
              Finset.sum_le_sum (fun i hi => hterm i)
        _ = (∑ i : Fin P.n, |f (P.point i.succ) - f (P.point i.castSucc)|) *
              ((b - a) / (n : ℝ)) := by
                calc
                  _ = ∑ i : Fin P.n,
                      |f (P.point i.succ) - f (P.point i.castSucc)| * ((b - a) / (n : ℝ)) := by
                        apply Finset.sum_congr rfl
                        intro i hi
                        rw [hwidth_P i]
                  _ = _ := by rw [← Finset.sum_mul]
        _ = |f b - f a| * ((b - a) / (n : ℝ)) := by rw [hvar_sum]
    have hvar_lt : |f b - f a| < V := by dsimp [V]; linarith [abs_nonneg (f b - f a)]
    have hstep_pos : 0 < (b - a) / (n : ℝ) := div_pos hlen (Nat.cast_pos.mpr hnpos)
    have hprod₁ : |f b - f a| * ((b - a) / (n : ℝ)) <
        V * ((b - a) / (n : ℝ)) := mul_lt_mul_of_pos_right hvar_lt hstep_pos
    have hprod₂ : V * ((b - a) / (n : ℝ)) < V * δ := mul_lt_mul_of_pos_left hwidth hV
    have hVδ : V * δ = ε := by
      dsimp [δ]
      field_simp [ne_of_gt hV]
    refine ⟨P, ?_⟩
    calc
      upperDarbouxSum f P - lowerDarbouxSum f P ≤
          |f b - f a| * ((b - a) / (n : ℝ)) := hgap
      _ < V * ((b - a) / (n : ℝ)) := hprod₁
      _ < V * δ := hprod₂
      _ = ε := hVδ
  · have hab' : a = b := le_antisymm hab (le_of_not_gt hlt)
    subst b
    let P : DarbouxPartition a a :=
      { n := 0
        point := fun _ => a
        left := rfl
        right := rfl
        strict := by
          intro i j hij
          have hij' : i = j := by
            apply Fin.ext
            omega
          subst j
          exact (lt_irrefl _ hij).elim }
    refine ⟨P, ?_⟩
    simpa [upperDarbouxSum, lowerDarbouxSum] using hε


/-- Boundedness controls all lower Darboux sums from above. -/
theorem lowerDarbouxSums_bddAbove {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : BoundedOnInterval f a b) : BddAbove (lowerDarbouxSums f a b) := by
  classical
  rcases DarbouxPartition.nonempty_of_le hab with ⟨Q⟩
  refine ⟨upperDarbouxSum f Q, ?_⟩
  intro l hl
  rcases Set.mem_range.mp (by simpa [lowerDarbouxSums] using hl) with ⟨P, rfl⟩
  exact lowerDarbouxSum_le_upperDarbouxSum_cross f P Q hf

/-- A pointwise upper comparison gives an upper comparison of lower sums. -/
theorem lowerDarbouxSum_le_add_of_pointwise {a b : ℝ}
    (P : DarbouxPartition a b) (f g : ℝ → ℝ)
    (hf : BoundedOnInterval f a b) (η : ℝ)
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x + η) :
    lowerDarbouxSum f P ≤ lowerDarbouxSum g P + η * (b - a) := by
  classical
  have hwidth_sum :
      (∑ i : Fin P.n, (P.point i.succ - P.point i.castSucc)) = b - a := by
    simpa using P.sum_adjacent_sub (fun x : ℝ => x)
  have hcell (i : Fin P.n) :
      sInf (f '' P.cell i) ≤ sInf (g '' P.cell i) + η := by
    have hnonempty : (g '' P.cell i).Nonempty := by
      refine ⟨g (P.point i.castSucc), ?_⟩
      refine ⟨P.point i.castSucc, ?_, rfl⟩
      change P.point i.castSucc ≤ P.point i.castSucc ∧ P.point i.castSucc ≤ P.point i.succ
      exact ⟨le_rfl, (P.strict i.castSucc_lt_succ).le⟩
    have hbound : ∀ z ∈ g '' P.cell i, sInf (f '' P.cell i) - η ≤ z := by
      intro z hz
      rcases hz with ⟨x, hx, rfl⟩
      have hxI : x ∈ Icc a b := by
        exact ⟨le_trans (P.point_mem_Icc i.castSucc).1 hx.1,
          le_trans hx.2 (P.point_mem_Icc i.succ).2⟩
      have hinf := (P.cell_value_bounds f hf i hx).1
      have hpoint := hfg x hxI
      linarith
    have hinf := le_csInf hnonempty hbound
    linarith
  unfold lowerDarbouxSum
  calc
    (∑ i : Fin P.n, sInf (f '' P.cell i) *
        (P.point i.succ - P.point i.castSucc)) ≤
      ∑ i : Fin P.n, (sInf (g '' P.cell i) + η) *
        (P.point i.succ - P.point i.castSucc) := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_right (hcell i)
            (sub_nonneg.mpr (P.strict i.castSucc_lt_succ).le)
    _ = (∑ i : Fin P.n, sInf (g '' P.cell i) *
          (P.point i.succ - P.point i.castSucc)) + η * (b - a) := by
          calc
            _ = ∑ i : Fin P.n, (sInf (g '' P.cell i) *
                (P.point i.succ - P.point i.castSucc) + η *
                (P.point i.succ - P.point i.castSucc)) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
            _ = (∑ i : Fin P.n, sInf (g '' P.cell i) *
                  (P.point i.succ - P.point i.castSucc)) + η * (b - a) := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hwidth_sum]

/-- A pointwise upper comparison gives an upper comparison of upper sums. -/
theorem upperDarbouxSum_le_add_of_pointwise {a b : ℝ}
    (P : DarbouxPartition a b) (f g : ℝ → ℝ)
    (hg : BoundedOnInterval g a b) (η : ℝ)
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x + η) :
    upperDarbouxSum f P ≤ upperDarbouxSum g P + η * (b - a) := by
  classical
  have hwidth_sum :
      (∑ i : Fin P.n, (P.point i.succ - P.point i.castSucc)) = b - a := by
    simpa using P.sum_adjacent_sub (fun x : ℝ => x)
  have hcell (i : Fin P.n) :
      sSup (f '' P.cell i) ≤ sSup (g '' P.cell i) + η := by
    have hnonempty : (f '' P.cell i).Nonempty := by
      refine ⟨f (P.point i.castSucc), ?_⟩
      refine ⟨P.point i.castSucc, ?_, rfl⟩
      change P.point i.castSucc ≤ P.point i.castSucc ∧ P.point i.castSucc ≤ P.point i.succ
      exact ⟨le_rfl, (P.strict i.castSucc_lt_succ).le⟩
    have hbound : ∀ z ∈ f '' P.cell i, z ≤ sSup (g '' P.cell i) + η := by
      intro z hz
      rcases hz with ⟨x, hx, rfl⟩
      have hxI : x ∈ Icc a b := by
        exact ⟨le_trans (P.point_mem_Icc i.castSucc).1 hx.1,
          le_trans hx.2 (P.point_mem_Icc i.succ).2⟩
      have hsup := (P.cell_value_bounds g hg i hx).2
      have hpoint := hfg x hxI
      linarith
    exact csSup_le hnonempty hbound
  unfold upperDarbouxSum
  calc
    (∑ i : Fin P.n, sSup (f '' P.cell i) *
        (P.point i.succ - P.point i.castSucc)) ≤
      ∑ i : Fin P.n, (sSup (g '' P.cell i) + η) *
        (P.point i.succ - P.point i.castSucc) := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_right (hcell i)
            (sub_nonneg.mpr (P.strict i.castSucc_lt_succ).le)
    _ = (∑ i : Fin P.n, sSup (g '' P.cell i) *
          (P.point i.succ - P.point i.castSucc)) + η * (b - a) := by
          calc
            _ = ∑ i : Fin P.n, (sSup (g '' P.cell i) *
                (P.point i.succ - P.point i.castSucc) + η *
                (P.point i.succ - P.point i.castSucc)) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
            _ = (∑ i : Fin P.n, sSup (g '' P.cell i) *
                  (P.point i.succ - P.point i.castSucc)) + η * (b - a) := by
                    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hwidth_sum]

/-- Uniformly close functions have Darboux gaps differing by at most twice the
uniform error times the interval length, provided the comparison function is bounded. -/
theorem darbouGap_le_of_pointwise_close {a b : ℝ}
    (P : DarbouxPartition a b) (f g : ℝ → ℝ)
    (hg : BoundedOnInterval g a b)
    (η : ℝ) (hfg : ∀ x ∈ Icc a b, f x ≤ g x + η)
    (hgf : ∀ x ∈ Icc a b, g x ≤ f x + η) :
    upperDarbouxSum f P - lowerDarbouxSum f P ≤
      upperDarbouxSum g P - lowerDarbouxSum g P + 2 * η * (b - a) := by
  have hupper := upperDarbouxSum_le_add_of_pointwise P f g hg η hfg
  have hlower := lowerDarbouxSum_le_add_of_pointwise P g f hg η hgf
  linarith

/-- A Darboux gap is the sum of the oscillations on the partition cells. -/
theorem darbouGap_eq_sum_cell_oscillation {a b : ℝ} (P : DarbouxPartition a b)
    (f : ℝ → ℝ) :
    upperDarbouxSum f P - lowerDarbouxSum f P =
      ∑ i : Fin P.n, (sSup (f '' P.cell i) - sInf (f '' P.cell i)) *
        (P.point i.succ - P.point i.castSucc) := by
  unfold upperDarbouxSum lowerDarbouxSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- A fine Darboux gap is controlled by a coarse gap and the widths of its straddling cells. -/
theorem darbouGap_le_coarse_add_mesh {a b : ℝ} (f : ℝ → ℝ)
    (P Q : DarbouxPartition a b) (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ x ∈ Icc a b, |f x| ≤ M) :
    upperDarbouxSum f P - lowerDarbouxSum f P ≤
      upperDarbouxSum f Q - lowerDarbouxSum f Q +
        2 * M * ((Q.n + 1 : ℕ) : ℝ) * P.mesh := by
  classical
  let hf : BoundedOnInterval f a b := ⟨M, hM, hbound⟩
  let S : Finset (Fin P.n) := P.straddlingCells Q
  let ωP : Fin P.n → ℝ := fun i => sSup (f '' P.cell i) - sInf (f '' P.cell i)
  let ωQ : Fin Q.n → ℝ := fun i => sSup (f '' Q.cell i) - sInf (f '' Q.cell i)
  let R : DarbouxPartition a b := P.commonRefinement Q
  let rWidth : Fin R.n → ℝ := fun j => R.point j.succ - R.point j.castSucc
  let pWidth : Fin P.n → ℝ := fun i => P.point i.succ - P.point i.castSucc
  let hcomm : P.commonRefinement Q = Q.commonRefinement P := P.commonRefinement_comm Q
  let hcommN : (P.commonRefinement Q).n = (Q.commonRefinement P).n :=
    congrArg DarbouxPartition.n hcomm
  let qLift : Fin R.n → Fin (Q.commonRefinement P).n :=
    fun j => Fin.cast hcommN j
  let qParent : Fin R.n → Fin Q.n := fun j => Q.parentCellIndex P (qLift j)
  have cell_mem_Icc (T : DarbouxPartition a b) (i : Fin T.n) {x : ℝ}
      (hx : x ∈ T.cell i) : x ∈ Icc a b := by
    change T.point i.castSucc ≤ x ∧ x ≤ T.point i.succ at hx
    exact ⟨le_trans (T.point_mem_Icc i.castSucc).1 hx.1,
      le_trans hx.2 (T.point_mem_Icc i.succ).2⟩
  have hosc_bound (T : DarbouxPartition a b) (i : Fin T.n) :
      sSup (f '' T.cell i) - sInf (f '' T.cell i) ≤ 2 * M := by
    apply T.cell_oscillation_le_of_pairwise f i (2 * M)
    intro x hx y hy
    have hxbound := abs_le.mp (hbound x (cell_mem_Icc T i hx))
    have hybound := abs_le.mp (hbound y (cell_mem_Icc T i hy))
    linarith
  have hosc_nonneg (T : DarbouxPartition a b) (i : Fin T.n) :
      0 ≤ sSup (f '' T.cell i) - sInf (f '' T.cell i) := by
    have hleft : T.point i.castSucc ∈ T.cell i := by
      change T.point i.castSucc ≤ T.point i.castSucc ∧
        T.point i.castSucc ≤ T.point i.succ
      exact ⟨le_rfl, (T.strict i.castSucc_lt_succ).le⟩
    have hvalue := T.cell_value_bounds f hf i hleft
    exact sub_nonneg.mpr (hvalue.1.trans hvalue.2)
  have hcommN_succ (i : Fin R.n) :
      Fin.cast (congrArg Nat.succ hcommN) i.succ = (Fin.cast hcommN i).succ := by
    apply Fin.ext
    rfl
  have hcommN_castSucc (i : Fin R.n) :
      Fin.cast (congrArg Nat.succ hcommN) i.castSucc = (Fin.cast hcommN i).castSucc := by
    apply Fin.ext
    rfl
  have hpoint_succ (i : Fin R.n) :
      R.point i.succ = (Q.commonRefinement P).point (qLift i).succ := by
    have h := DarbouxPartition.point_eq_of_eq hcomm i.succ
    rw [hcommN_succ] at h
    simpa [R, qLift] using h
  have hpoint_castSucc (i : Fin R.n) :
      R.point i.castSucc = (Q.commonRefinement P).point (qLift i).castSucc := by
    have h := DarbouxPartition.point_eq_of_eq hcomm i.castSucc
    rw [hcommN_castSucc] at h
    simpa [R, qLift] using h
  have hcell_eq (j : Fin R.n) :
      R.cell j = (Q.commonRefinement P).cell (qLift j) := by
    ext x
    simp only [DarbouxPartition.cell, Set.mem_Icc]
    rw [hpoint_castSucc j, hpoint_succ j]
  have hpGap : upperDarbouxSum f P - lowerDarbouxSum f P =
      ∑ j : Fin R.n, ωP (P.parentCellIndex Q j) * rWidth j := by
    rw [darbouGap_eq_sum_cell_oscillation P f]
    simpa [ωP, rWidth, R] using
      (P.parentCellIndex_weighted_width_sum Q ωP)
  have hqGap : upperDarbouxSum f Q - lowerDarbouxSum f Q =
      ∑ j : Fin R.n, ωQ (qParent j) * rWidth j := by
    calc
      upperDarbouxSum f Q - lowerDarbouxSum f Q =
          ∑ k : Fin Q.n, ωQ k * (Q.point k.succ - Q.point k.castSucc) := by
        simpa [ωQ] using darbouGap_eq_sum_cell_oscillation Q f
      _ = ∑ k : Fin (Q.commonRefinement P).n,
          ωQ (Q.parentCellIndex P k) *
            ((Q.commonRefinement P).point k.succ - (Q.commonRefinement P).point k.castSucc) :=
        Q.parentCellIndex_weighted_width_sum P ωQ
      _ = ∑ j : Fin R.n, ωQ (qParent j) * rWidth j := by
        refine Finset.sum_bij (s := Finset.univ) (t := Finset.univ)
          (f := fun k : Fin (Q.commonRefinement P).n =>
            ωQ (Q.parentCellIndex P k) *
              ((Q.commonRefinement P).point k.succ - (Q.commonRefinement P).point k.castSucc))
          (g := fun j : Fin R.n => ωQ (qParent j) * rWidth j)
          (fun k _ => Fin.cast hcommN.symm k) ?_ ?_ ?_ ?_
        · intro k hk
          simp
        · intro k hk l hl hkl
          apply Fin.ext
          have hv := congrArg Fin.val hkl
          simpa using hv
        · intro j hj
          refine ⟨qLift j, Finset.mem_univ _, ?_⟩
          apply Fin.ext
          simp [qLift]
        · intro k hk
          let j : Fin R.n := Fin.cast hcommN.symm k
          have hqLift : qLift j = k := by
            apply Fin.ext
            simp [j, qLift]
          have hwidth : rWidth j =
              (Q.commonRefinement P).point k.succ - (Q.commonRefinement P).point k.castSucc := by
            change R.point j.succ - R.point j.castSucc = _
            rw [hpoint_succ j, hpoint_castSucc j, hqLift]
          change ωQ (Q.parentCellIndex P k) *
              ((Q.commonRefinement P).point k.succ - (Q.commonRefinement P).point k.castSucc) =
            ωQ (Q.parentCellIndex P (qLift j)) * rWidth j
          rw [hqLift, hwidth]
  have hterm (j : Fin R.n) :
      ωP (P.parentCellIndex Q j) * rWidth j ≤
        ωQ (qParent j) * rWidth j +
          (if P.parentCellIndex Q j ∈ S then 2 * M * rWidth j else 0) := by
    let i : Fin P.n := P.parentCellIndex Q j
    change ωP i * rWidth j ≤
      ωQ (qParent j) * rWidth j + (if i ∈ S then 2 * M * rWidth j else 0)
    have hwidth : 0 ≤ rWidth j := by
      dsimp [rWidth, R]
      exact sub_nonneg.mpr ((R.strict j.castSucc_lt_succ).le)
    by_cases hi : i ∈ S
    · have hosc : ωP i ≤ 2 * M := by
        simpa [ωP] using hosc_bound P i
      have hqosc : 0 ≤ ωQ (qParent j) := by
        simpa [ωQ] using hosc_nonneg Q (qParent j)
      rw [if_pos hi]
      calc
        ωP i * rWidth j ≤ (2 * M) * rWidth j :=
          mul_le_mul_of_nonneg_right hosc hwidth
        _ ≤ ωQ (qParent j) * rWidth j + (2 * M) * rWidth j := by
          nlinarith [mul_nonneg hqosc hwidth]
    · obtain ⟨k, hsub⟩ := P.cell_subset_coarse_of_not_straddling Q i hi
      have hcellR : R.cell j ⊆ Q.cell k := by
        intro x hx
        exact hsub ((P.parentCellIndex_subset Q j) hx)
      have hcellQ : (Q.commonRefinement P).cell (qLift j) ⊆ Q.cell k := by
        intro x hx
        have hxR : x ∈ R.cell j := by
          rw [hcell_eq j]
          exact hx
        exact hcellR hxR
      have hparent : qParent j = k := by
        apply (Q.parentCellIndex_eq_iff_index_bounds P k (qLift j)).2
        exact Q.cell_subset_implies_commonRefinementIndex_bounds P k (qLift j) hcellQ
      have hinf := Q.cell_inf_mono_of_subset P f hf k i hsub
      have hsup := Q.cell_sup_mono_of_subset P f hf k i hsub
      have hosc : ωP i ≤ ωQ k := by
        dsimp [ωP, ωQ]
        linarith
      simpa [hi, hparent] using
        (mul_le_mul_of_nonneg_right hosc hwidth)
  let cP : Fin P.n → ℝ := fun i => if i ∈ S then 2 * M else 0
  have herror :
      (∑ j : Fin R.n,
        (if P.parentCellIndex Q j ∈ S then 2 * M * rWidth j else 0)) =
        (2 * M) * (∑ i ∈ S, pWidth i) := by
    calc
      _ = ∑ j : Fin R.n, cP (P.parentCellIndex Q j) * rWidth j := by
        apply Finset.sum_congr rfl
        intro j hj
        by_cases hi : P.parentCellIndex Q j ∈ S <;> simp [cP, hi]
      _ = ∑ i : Fin P.n, cP i * pWidth i := by
        simpa [cP, pWidth, rWidth, R] using
          (P.parentCellIndex_weighted_width_sum Q cP).symm
      _ = (2 * M) * (∑ i ∈ S, pWidth i) := by
        simp [cP]
        rw [← Finset.mul_sum]
  have hstraddlingWidth :
      (∑ i ∈ S, pWidth i) ≤ ((Q.n + 1 : ℕ) : ℝ) * P.mesh := by
    simpa [S, pWidth] using P.straddlingCells_width_sum_le_mesh Q
  have hcompare :
      (∑ j : Fin R.n, ωP (P.parentCellIndex Q j) * rWidth j) ≤
        (∑ j : Fin R.n, ωQ (qParent j) * rWidth j) +
          (∑ j : Fin R.n,
            (if P.parentCellIndex Q j ∈ S then 2 * M * rWidth j else 0)) := by
    calc
      _ ≤ ∑ j : Fin R.n,
          (ωQ (qParent j) * rWidth j +
            (if P.parentCellIndex Q j ∈ S then 2 * M * rWidth j else 0)) := by
        apply Finset.sum_le_sum
        intro j hj
        exact hterm j
      _ = _ := by rw [Finset.sum_add_distrib]
  calc
    upperDarbouxSum f P - lowerDarbouxSum f P =
        ∑ j : Fin R.n, ωP (P.parentCellIndex Q j) * rWidth j := hpGap
    _ ≤ _ := hcompare
    _ = upperDarbouxSum f Q - lowerDarbouxSum f Q +
          (2 * M) * (∑ i ∈ S, pWidth i) := by rw [← hqGap, herror]
      _ ≤ upperDarbouxSum f Q - lowerDarbouxSum f Q +
          (2 * M) * (((Q.n + 1 : ℕ) : ℝ) * P.mesh) := by
        have h2M : 0 ≤ 2 * M := by positivity
        have hscaled := mul_le_mul_of_nonneg_left hstraddlingWidth h2M
        linarith
    _ = upperDarbouxSum f Q - lowerDarbouxSum f Q +
          2 * M * ((Q.n + 1 : ℕ) : ℝ) * P.mesh := by ring

/-- The Darboux gap of a linear combination is bounded by the corresponding weighted
cell-oscillation gaps. -/
theorem darbouGap_linearCombination_le {a b : ℝ} (P : DarbouxPartition a b)
    (f g : ℝ → ℝ) (hf : BoundedOnInterval f a b) (hg : BoundedOnInterval g a b)
    (α β : ℝ) :
    upperDarbouxSum (fun x => α * f x + β * g x) P -
        lowerDarbouxSum (fun x => α * f x + β * g x) P ≤
      |α| * (upperDarbouxSum f P - lowerDarbouxSum f P) +
        |β| * (upperDarbouxSum g P - lowerDarbouxSum g P) := by
  classical
  let h : ℝ → ℝ := fun x => α * f x + β * g x
  have hcell (i : Fin P.n) :
      sSup (h '' P.cell i) - sInf (h '' P.cell i) ≤
        |α| * (sSup (f '' P.cell i) - sInf (f '' P.cell i)) +
          |β| * (sSup (g '' P.cell i) - sInf (g '' P.cell i)) := by
    apply P.cell_oscillation_le_of_pairwise h i _
    intro x hx y hy
    have hfx := P.cell_value_bounds f hf i hx
    have hfy := P.cell_value_bounds f hf i hy
    have hgx := P.cell_value_bounds g hg i hx
    have hgy := P.cell_value_bounds g hg i hy
    have hfdiff : |f x - f y| ≤ sSup (f '' P.cell i) - sInf (f '' P.cell i) := by
      rw [abs_le]
      constructor <;> linarith
    have hgdiff : |g x - g y| ≤ sSup (g '' P.cell i) - sInf (g '' P.cell i) := by
      rw [abs_le]
      constructor <;> linarith
    dsimp [h]
    calc
      α * f x + β * g x - (α * f y + β * g y) =
          α * (f x - f y) + β * (g x - g y) := by ring
      _ ≤ |α * (f x - f y)| + |β * (g x - g y)| :=
        add_le_add (le_abs_self _) (le_abs_self _)
      _ = |α| * |f x - f y| + |β| * |g x - g y| := by rw [abs_mul, abs_mul]
      _ ≤ |α| * (sSup (f '' P.cell i) - sInf (f '' P.cell i)) +
          |β| * (sSup (g '' P.cell i) - sInf (g '' P.cell i)) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left hfdiff (abs_nonneg α))
              (mul_le_mul_of_nonneg_left hgdiff (abs_nonneg β))
  calc
    upperDarbouxSum h P - lowerDarbouxSum h P =
        ∑ i : Fin P.n, (sSup (h '' P.cell i) - sInf (h '' P.cell i)) *
          (P.point i.succ - P.point i.castSucc) := darbouGap_eq_sum_cell_oscillation P h
    _ ≤ ∑ i : Fin P.n,
          (|α| * (sSup (f '' P.cell i) - sInf (f '' P.cell i)) +
            |β| * (sSup (g '' P.cell i) - sInf (g '' P.cell i))) *
              (P.point i.succ - P.point i.castSucc) := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_right (hcell i)
            (sub_nonneg.mpr (P.strict i.castSucc_lt_succ).le)
    _ = |α| * (upperDarbouxSum f P - lowerDarbouxSum f P) +
          |β| * (upperDarbouxSum g P - lowerDarbouxSum g P) := by
          rw [darbouGap_eq_sum_cell_oscillation P f,
            darbouGap_eq_sum_cell_oscillation P g]
          calc
            _ = ∑ i : Fin P.n,
                (|α| * ((sSup (f '' P.cell i) - sInf (f '' P.cell i)) *
                    (P.point i.succ - P.point i.castSucc)) +
                  |β| * ((sSup (g '' P.cell i) - sInf (g '' P.cell i)) *
                    (P.point i.succ - P.point i.castSucc))) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
            _ = |α| * (∑ i : Fin P.n, (sSup (f '' P.cell i) - sInf (f '' P.cell i)) *
                  (P.point i.succ - P.point i.castSucc)) +
                |β| * (∑ i : Fin P.n, (sSup (g '' P.cell i) - sInf (g '' P.cell i)) *
                  (P.point i.succ - P.point i.castSucc)) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Linear combinations of Darboux-integrable functions are Darboux-integrable. -/
theorem riemannIntegrable_linearCombination {a b : ℝ} (hab : a ≤ b)
    (f g : ℝ → ℝ) (hfi : RiemannIntegrable f a b) (hgi : RiemannIntegrable g a b)
    (α β : ℝ) : RiemannIntegrable (fun x => α * f x + β * g x) a b := by
  classical
  have hfi' : RiemannIntegrable f a b := hfi
  have hgi' : RiemannIntegrable g a b := hgi
  rcases hfi' with ⟨_, hf, _⟩
  rcases hgi' with ⟨_, hg, _⟩
  have hf_bound := hf
  have hg_bound := hg
  rcases hf_bound with ⟨Mf, hMf, hfb⟩
  rcases hg_bound with ⟨Mg, hMg, hgb⟩
  let h : ℝ → ℝ := fun x => α * f x + β * g x
  have hbounded : BoundedOnInterval h a b := by
    refine ⟨|α| * Mf + |β| * Mg, by positivity, ?_⟩
    intro x hx
    have hα : |α * f x| ≤ |α| * Mf := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hfb x hx) (abs_nonneg α)
    have hβ : |β * g x| ≤ |β| * Mg := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hgb x hx) (abs_nonneg β)
    calc
      |h x| ≤ |α * f x| + |β * g x| := by
        apply abs_le.mpr
        constructor
        · dsimp [h]
          linarith [neg_abs_le (α * f x), neg_abs_le (β * g x)]
        · dsimp [h]
          linarith [le_abs_self (α * f x), le_abs_self (β * g x)]
      _ ≤ |α| * Mf + |β| * Mg := add_le_add hα hβ
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ P : DarbouxPartition a b,
      upperDarbouxSum h P - lowerDarbouxSum h P < ε := by
    intro ε hε
    let δ : ℝ := ε / (2 * (|α| + |β| + 1))
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity
    obtain ⟨Pf, hPf⟩ := (darbouxCriterion hab f hf).1 hfi δ hδ
    obtain ⟨Pg, hPg⟩ := (darbouxCriterion hab g hg).1 hgi δ hδ
    let P := Pf.commonRefinement Pg
    have hgap_f : upperDarbouxSum f P - lowerDarbouxSum f P ≤
        upperDarbouxSum f Pf - lowerDarbouxSum f Pf := by
      have hu := upperDarbouxSum_commonRefinement_le f Pf Pg hf
      have hl := lowerDarbouxSum_le_commonRefinement f Pf Pg hf
      linarith
    have hgap_g : upperDarbouxSum g P - lowerDarbouxSum g P ≤
        upperDarbouxSum g Pg - lowerDarbouxSum g Pg := by
      have hu := upperDarbouxSum_commonRefinement_le g Pg Pf hg
      have hl := lowerDarbouxSum_le_commonRefinement g Pg Pf hg
      have hcomm : Pg.commonRefinement Pf = P := by
        dsimp [P]
        exact Pg.commonRefinement_comm Pf
      rw [hcomm] at hu hl
      linarith
    have hcoeff : |α| * δ + |β| * δ < ε := by
      dsimp [δ]
      rw [← add_mul]
      field_simp [ne_of_gt (show 0 < 2 * (|α| + |β| + 1) by positivity)]
      have hprod : 0 ≤ ε * (|α| + |β|) :=
        mul_nonneg hε.le (add_nonneg (abs_nonneg α) (abs_nonneg β))
      nlinarith [hε, hprod]
    refine ⟨P, ?_⟩
    calc
      upperDarbouxSum h P - lowerDarbouxSum h P ≤
          |α| * (upperDarbouxSum f P - lowerDarbouxSum f P) +
            |β| * (upperDarbouxSum g P - lowerDarbouxSum g P) :=
        darbouGap_linearCombination_le P f g hf hg α β
      _ ≤ |α| * (upperDarbouxSum f Pf - lowerDarbouxSum f Pf) +
            |β| * (upperDarbouxSum g Pg - lowerDarbouxSum g Pg) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hgap_f (abs_nonneg α))
          (mul_le_mul_of_nonneg_left hgap_g (abs_nonneg β))
      _ ≤ |α| * δ + |β| * δ := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hPf.le (abs_nonneg α))
          (mul_le_mul_of_nonneg_left hPg.le (abs_nonneg β))
      _ < ε := hcoeff
  have hri : RiemannIntegrable h a b := (darbouxCriterion hab h hbounded).2 hsmall
  simpa [h] using hri

/-- Absolute value cannot increase the Darboux gap of a partition. -/
theorem darbouGap_abs_le {a b : ℝ} (P : DarbouxPartition a b) (f : ℝ → ℝ)
    (hf : BoundedOnInterval f a b) :
    upperDarbouxSum (fun x => |f x|) P - lowerDarbouxSum (fun x => |f x|) P ≤
      upperDarbouxSum f P - lowerDarbouxSum f P := by
  classical
  rw [darbouGap_eq_sum_cell_oscillation P (fun x => |f x|),
    darbouGap_eq_sum_cell_oscillation P f]
  apply Finset.sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (P.strict i.castSucc_lt_succ).le)
  apply P.cell_oscillation_le_of_pairwise (fun x => |f x|) i _
  intro x hx y hy
  have hfx := P.cell_value_bounds f hf i hx
  have hfy := P.cell_value_bounds f hf i hy
  have hfdiff : |f x - f y| ≤ sSup (f '' P.cell i) - sInf (f '' P.cell i) := by
    rw [abs_le]
    constructor <;> linarith
  have htriangle : |f x| ≤ |f y| + |f x - f y| := by
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le (f y), neg_abs_le (f x - f y)]
    · linarith [le_abs_self (f y), le_abs_self (f x - f y)]
  linarith

/-- Absolute values of Darboux-integrable functions are Darboux-integrable. -/
theorem riemannIntegrable_abs {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (hfi : RiemannIntegrable f a b) : RiemannIntegrable (fun x => |f x|) a b := by
  classical
  have hfi' : RiemannIntegrable f a b := hfi
  rcases hfi' with ⟨_, hf, _⟩
  have hf_bound := hf
  rcases hf_bound with ⟨M, hM, hfb⟩
  have hfabs : BoundedOnInterval (fun x => |f x|) a b := by
    refine ⟨M, hM, ?_⟩
    intro x hx
    simpa [abs_abs] using hfb x hx
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ P : DarbouxPartition a b,
      upperDarbouxSum (fun x => |f x|) P - lowerDarbouxSum (fun x => |f x|) P < ε := by
    intro ε hε
    obtain ⟨P, hP⟩ := (darbouxCriterion hab f hf).1 hfi ε hε
    refine ⟨P, ?_⟩
    exact (darbouGap_abs_le P f hf).trans_lt hP
  exact (darbouxCriterion hab (fun x => |f x|) hfabs).2 hsmall

/-- Pointwise upper comparison bounds the lower Darboux integrals. -/
theorem lowerDarbouxIntegral_le_add_of_pointwise {a b : ℝ} (hab : a ≤ b)
    (f g : ℝ → ℝ) (hf : BoundedOnInterval f a b) (hg : BoundedOnInterval g a b)
    (η : ℝ) (hfg : ∀ x ∈ Icc a b, f x ≤ g x + η) :
    lowerDarbouxIntegral f a b ≤ lowerDarbouxIntegral g a b + η * (b - a) := by
  classical
  have hparts : Nonempty (DarbouxPartition a b) := DarbouxPartition.nonempty_of_le hab
  have hnonempty : (lowerDarbouxSums f a b).Nonempty := by
    rcases hparts with ⟨P⟩
    exact ⟨lowerDarbouxSum f P, ⟨P, rfl⟩⟩
  have hbounded : BddAbove (lowerDarbouxSums g a b) :=
    lowerDarbouxSums_bddAbove hab g hg
  unfold lowerDarbouxIntegral
  apply csSup_le hnonempty
  intro l hl
  rcases Set.mem_range.mp (by simpa [lowerDarbouxSums] using hl) with ⟨P, rfl⟩
  have hsum := lowerDarbouxSum_le_add_of_pointwise P f g hf η hfg
  have hmem : lowerDarbouxSum g P ∈ lowerDarbouxSums g a b := ⟨P, rfl⟩
  have hle := le_csSup hbounded hmem
  linarith

/-- The common lower/upper Darboux value of an integrable function. -/
@[book_ref "ra-u04-def-riemann"]
noncomputable def riemannIntegral (f : ℝ → ℝ) (a b : ℝ)
    (_h : RiemannIntegrable f a b) : ℝ :=
  lowerDarbouxIntegral f a b

/-- Upper sums have the lower sums as a common lower bound. -/
theorem upperDarbouxSums_bddBelow {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (hf : BoundedOnInterval f a b) : BddBelow (upperDarbouxSums f a b) := by
  classical
  rcases DarbouxPartition.nonempty_of_le hab with ⟨P⟩
  refine ⟨lowerDarbouxSum f P, ?_⟩
  intro u hu
  rcases Set.mem_range.mp (by simpa [upperDarbouxSums] using hu) with ⟨Q, rfl⟩
  exact lowerDarbouxSum_le_upperDarbouxSum_cross f P Q hf

/-- Every lower sum lies below the integral value. -/
theorem lowerDarbouxSum_le_riemannIntegral {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : BoundedOnInterval f a b)
    (hfi : RiemannIntegrable f a b) (P : DarbouxPartition a b) :
    lowerDarbouxSum f P ≤ riemannIntegral f a b hfi := by
  change lowerDarbouxSum f P ≤ sSup (lowerDarbouxSums f a b)
  exact le_csSup (lowerDarbouxSums_bddAbove hab f hf) ⟨P, rfl⟩

/-- The integral value lies below every upper sum. -/
theorem riemannIntegral_le_upperDarbouxSum {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : BoundedOnInterval f a b)
    (hfi : RiemannIntegrable f a b) (P : DarbouxPartition a b) :
    riemannIntegral f a b hfi ≤ upperDarbouxSum f P := by
  rcases hfi with ⟨_, _, hEq⟩
  change lowerDarbouxIntegral f a b ≤ upperDarbouxSum f P
  rw [hEq]
  change upperDarbouxIntegral f a b ≤ upperDarbouxSum f P
  unfold upperDarbouxIntegral
  exact csInf_le (upperDarbouxSums_bddBelow hab f hf) ⟨P, rfl⟩

/-- Arbitrary tagged sums on partitions with mesh tending to zero converge to the custom integral. -/
@[book_ref "ra-u04-thm-tagged-sums"]
theorem taggedRiemannSums_converge {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (hfi : RiemannIntegrable f a b) (P : ℕ → DarbouxPartition a b)
    (tag : ∀ n, Fin (P n).n → ℝ)
    (htag : ∀ n i, tag n i ∈ (P n).cell i)
    (hmesh : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, (P n).mesh < δ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |taggedRiemannSum f (P n) (tag n) - riemannIntegral f a b hfi| < ε := by
  classical
  intro ε hε
  obtain ⟨M, hM, hbound⟩ := hfi.2.1
  let K : ℝ := M + 1
  have hKpos : 0 < K := by
    dsimp [K]
    linarith
  have hKbound : ∀ x ∈ Icc a b, |f x| ≤ K := by
    intro x hx
    have hfx := hbound x hx
    dsimp [K]
    linarith
  obtain ⟨Q, hQgap⟩ :=
    (darbouxCriterion hab f ⟨M, hM, hbound⟩).1 hfi (ε / 2) (by linarith)
  let δ : ℝ := ε / (4 * K * ((Q.n + 1 : ℕ) : ℝ))
  have hdenpos : 0 < 4 * K * ((Q.n + 1 : ℕ) : ℝ) := by positivity
  have hδ : 0 < δ := by
    dsimp [δ]
    exact div_pos hε hdenpos
  obtain ⟨N, hN⟩ := hmesh δ hδ
  refine ⟨N, ?_⟩
  intro n hn
  have hmeshN : (P n).mesh < δ := hN n hn
  have hmeshError :
      2 * K * ((Q.n + 1 : ℕ) : ℝ) * (P n).mesh < ε / 2 := by
    have hcoeff : 0 < 2 * K * ((Q.n + 1 : ℕ) : ℝ) := by positivity
    calc
      _ < (2 * K * ((Q.n + 1 : ℕ) : ℝ)) * δ :=
        mul_lt_mul_of_pos_left hmeshN hcoeff
      _ = ε / 2 := by
        dsimp [δ]
        field_simp [ne_of_gt hdenpos]
        ring
  have hgapP :
      upperDarbouxSum f (P n) - lowerDarbouxSum f (P n) < ε := by
    have hgapBound := darbouGap_le_coarse_add_mesh f (P n) Q K (le_of_lt hKpos) hKbound
    linarith
  have htagLower :=
    lowerDarbouxSum_le_taggedRiemannSum f (P n) (tag n) (htag n)
      ⟨M, hM, hbound⟩
  have htagUpper :=
    taggedRiemannSum_le_upperDarbouxSum f (P n) (tag n) (htag n)
      ⟨M, hM, hbound⟩
  have hintLower :=
    lowerDarbouxSum_le_riemannIntegral hab f ⟨M, hM, hbound⟩ hfi (P n)
  have hintUpper :=
    riemannIntegral_le_upperDarbouxSum hab f ⟨M, hM, hbound⟩ hfi (P n)
  have herror :
      |taggedRiemannSum f (P n) (tag n) - riemannIntegral f a b hfi| ≤
        upperDarbouxSum f (P n) - lowerDarbouxSum f (P n) := by
    rw [abs_le]
    constructor <;> linarith
  exact herror.trans_lt hgapP

/-- The custom Riemann integral is additive when the interval is split at any point. -/
theorem riemannIntegral_add_interval {a b c : ℝ} (f : ℝ → ℝ)
    (hfi : RiemannIntegrable f a b) (hac : a ≤ c) (hcb : c ≤ b) :
    riemannIntegral f a c (riemannIntegrable_restrict f hfi hac hcb).1 +
      riemannIntegral f c b (riemannIntegrable_restrict f hfi hac hcb).2 =
        riemannIntegral f a b hfi := by
  by_cases hacEq : a = c
  · subst c
    simp [riemannIntegral, lowerDarbouxIntegral_eq_zero_of_degenerate]
  · by_cases hcbEq : c = b
    · subst b
      simp [riemannIntegral, lowerDarbouxIntegral_eq_zero_of_degenerate]
    · have hac' : a < c := lt_of_le_of_ne hac hacEq
      have hcb' : c < b := lt_of_le_of_ne hcb hcbEq
      have hwhole : RiemannIntegrable f a b := hfi
      have hwhole' := hwhole
      have hrestrict := riemannIntegrable_restrict_interior f hac' hcb' hwhole
      change lowerDarbouxIntegral f a c + lowerDarbouxIntegral f c b =
        lowerDarbouxIntegral f a b
      rcases hwhole with ⟨hab, hf, hEq⟩
      rcases hrestrict.1 with ⟨_, hfleft, _⟩
      rcases hrestrict.2 with ⟨_, hfright, _⟩
      have hparts : Nonempty (DarbouxPartition a b) :=
        DarbouxPartition.nonempty_of_le hab
      have hnonempty : (lowerDarbouxSums f a b).Nonempty := by
        rcases hparts with ⟨P⟩
        exact ⟨lowerDarbouxSum f P, ⟨P, rfl⟩⟩
      have hsumBound (P : DarbouxPartition a b) :
          lowerDarbouxSum f P ≤ lowerDarbouxIntegral f a c + lowerDarbouxIntegral f c b := by
        let R := P.refineAt hac' hcb'
        let k := P.refineAtIndex hac' hcb'
        let C := DarbouxPartition.interiorCut hac' hcb'
        have hk : R.point k = c := P.refineAtIndex_spec hac' hcb'
        have hL : lowerDarbouxSum f P ≤ lowerDarbouxSum f R := by
          change lowerDarbouxSum f P ≤ lowerDarbouxSum f (C.commonRefinement P)
          rw [← P.commonRefinement_comm C]
          exact lowerDarbouxSum_le_commonRefinement f P C hf
        have hsplit : lowerDarbouxSum f R =
            lowerDarbouxSum f (R.prefixAt k hk) + lowerDarbouxSum f (R.suffixAt k hk) := by
          rw [lowerDarbouxSum_eq_prefix_add_suffix R f k]
          rw [← lowerDarbouxSum_prefixAt_eq R f k hk,
            ← lowerDarbouxSum_suffixAt_eq R f k hk]
        have hleft : lowerDarbouxSum f (R.prefixAt k hk) ≤ lowerDarbouxIntegral f a c := by
          exact lowerDarbouxSum_le_riemannIntegral (le_of_lt hac') f hfleft hrestrict.1
            (R.prefixAt k hk)
        have hright : lowerDarbouxSum f (R.suffixAt k hk) ≤ lowerDarbouxIntegral f c b := by
          exact lowerDarbouxSum_le_riemannIntegral (le_of_lt hcb') f hfright hrestrict.2
            (R.suffixAt k hk)
        calc
          lowerDarbouxSum f P ≤ lowerDarbouxSum f R := hL
          _ = lowerDarbouxSum f (R.prefixAt k hk) + lowerDarbouxSum f (R.suffixAt k hk) := hsplit
          _ ≤ lowerDarbouxIntegral f a c + lowerDarbouxIntegral f c b := add_le_add hleft hright
      have hleft : lowerDarbouxIntegral f a b ≤
          lowerDarbouxIntegral f a c + lowerDarbouxIntegral f c b := by
        change sSup (lowerDarbouxSums f a b) ≤ _
        apply csSup_le hnonempty
        intro x hx
        rcases Set.mem_range.mp (by simpa [lowerDarbouxSums] using hx) with ⟨P, rfl⟩
        exact hsumBound P
      have hsmall := (darbouxCriterion hab f hf).mp hwhole'
      have hrightBound : ∀ ε : ℝ, 0 < ε →
          lowerDarbouxIntegral f a c + lowerDarbouxIntegral f c b ≤
            lowerDarbouxIntegral f a b + 2 * ε := by
        intro ε hε
        obtain ⟨P, hP⟩ := hsmall ε hε
        let R := P.refineAt hac' hcb'
        let k := P.refineAtIndex hac' hcb'
        let C := DarbouxPartition.interiorCut hac' hcb'
        have hk : R.point k = c := P.refineAtIndex_spec hac' hcb'
        have hL : lowerDarbouxSum f P ≤ lowerDarbouxSum f R := by
          change lowerDarbouxSum f P ≤ lowerDarbouxSum f (C.commonRefinement P)
          rw [← P.commonRefinement_comm C]
          exact lowerDarbouxSum_le_commonRefinement f P C hf
        have hU : upperDarbouxSum f R ≤ upperDarbouxSum f P := by
          change upperDarbouxSum f (C.commonRefinement P) ≤ upperDarbouxSum f P
          rw [← P.commonRefinement_comm C]
          exact upperDarbouxSum_commonRefinement_le f P C hf
        have hgapR : upperDarbouxSum f R - lowerDarbouxSum f R ≤
            upperDarbouxSum f P - lowerDarbouxSum f P := by
          linarith
        have hsplitGap := darbouGap_eq_prefix_add_suffix R f k
        have hgapSuffix : 0 ≤
            upperDarbouxSum f (R.suffix k) - lowerDarbouxSum f (R.suffix k) := by
          rw [← upperDarbouxSum_suffixAt_eq R f k hk,
            ← lowerDarbouxSum_suffixAt_eq R f k hk]
          exact sub_nonneg.mpr
            (lowerDarbouxSum_le_upperDarbouxSum f (R.suffixAt k hk) hfright)
        have hgapPrefix_le :
            upperDarbouxSum f (R.prefix k) - lowerDarbouxSum f (R.prefix k) ≤
              upperDarbouxSum f R - lowerDarbouxSum f R := by
          rw [hsplitGap]
          linarith
        have hgapPrefix :
            upperDarbouxSum f (R.prefixAt k hk) - lowerDarbouxSum f (R.prefixAt k hk) < ε := by
          calc
            upperDarbouxSum f (R.prefixAt k hk) - lowerDarbouxSum f (R.prefixAt k hk) =
                upperDarbouxSum f (R.prefix k) - lowerDarbouxSum f (R.prefix k) := by
              rw [upperDarbouxSum_prefixAt_eq R f k hk, lowerDarbouxSum_prefixAt_eq R f k hk]
            _ ≤ upperDarbouxSum f R - lowerDarbouxSum f R := hgapPrefix_le
            _ ≤ upperDarbouxSum f P - lowerDarbouxSum f P := hgapR
            _ < ε := hP
        have hgapPrefixNonneg : 0 ≤
            upperDarbouxSum f (R.prefix k) - lowerDarbouxSum f (R.prefix k) := by
          rw [← upperDarbouxSum_prefixAt_eq R f k hk,
            ← lowerDarbouxSum_prefixAt_eq R f k hk]
          exact sub_nonneg.mpr
            (lowerDarbouxSum_le_upperDarbouxSum f (R.prefixAt k hk) hfleft)
        have hgapSuffix_le :
            upperDarbouxSum f (R.suffix k) - lowerDarbouxSum f (R.suffix k) ≤
              upperDarbouxSum f R - lowerDarbouxSum f R := by
          rw [hsplitGap]
          linarith
        have hgapSuffix' :
            upperDarbouxSum f (R.suffixAt k hk) - lowerDarbouxSum f (R.suffixAt k hk) < ε := by
          calc
            upperDarbouxSum f (R.suffixAt k hk) - lowerDarbouxSum f (R.suffixAt k hk) =
                upperDarbouxSum f (R.suffix k) - lowerDarbouxSum f (R.suffix k) := by
              rw [upperDarbouxSum_suffixAt_eq R f k hk, lowerDarbouxSum_suffixAt_eq R f k hk]
            _ ≤ upperDarbouxSum f R - lowerDarbouxSum f R := hgapSuffix_le
            _ ≤ upperDarbouxSum f P - lowerDarbouxSum f P := hgapR
            _ < ε := hP
        have hleftUpper : lowerDarbouxIntegral f a c ≤
            upperDarbouxSum f (R.prefixAt k hk) := by
          exact riemannIntegral_le_upperDarbouxSum (le_of_lt hac') f hfleft hrestrict.1
            (R.prefixAt k hk)
        have hrightUpper : lowerDarbouxIntegral f c b ≤
            upperDarbouxSum f (R.suffixAt k hk) := by
          exact riemannIntegral_le_upperDarbouxSum (le_of_lt hcb') f hfright hrestrict.2
            (R.suffixAt k hk)
        have hwholeLower : lowerDarbouxSum f R ≤ lowerDarbouxIntegral f a b :=
          lowerDarbouxSum_le_riemannIntegral hab f hf hwhole' R
        have hsumR : lowerDarbouxSum f R =
            lowerDarbouxSum f (R.prefixAt k hk) + lowerDarbouxSum f (R.suffixAt k hk) := by
          rw [lowerDarbouxSum_eq_prefix_add_suffix R f k]
          rw [← lowerDarbouxSum_prefixAt_eq R f k hk,
            ← lowerDarbouxSum_suffixAt_eq R f k hk]
        linarith
      have hsumLeWhole : lowerDarbouxIntegral f a c + lowerDarbouxIntegral f c b ≤
          lowerDarbouxIntegral f a b := by
        by_contra hnot
        have hdiff : 0 <
            lowerDarbouxIntegral f a c + lowerDarbouxIntegral f c b -
              lowerDarbouxIntegral f a b := by linarith
        let ε : ℝ := (lowerDarbouxIntegral f a c + lowerDarbouxIntegral f c b -
          lowerDarbouxIntegral f a b) / 3
        have hε : 0 < ε := by dsimp [ε]; linarith
        have hbound := hrightBound ε hε
        dsimp [ε] at hbound
        linarith
      exact le_antisymm hsumLeWhole hleft

/-- The lower Darboux integral of a constant is its constant value times the interval length. -/
theorem lowerDarbouxIntegral_const {a b : ℝ} (hab : a ≤ b) (c : ℝ) :
    lowerDarbouxIntegral (fun _ : ℝ => c) a b = c * (b - a) := by
  classical
  have hsum (P : DarbouxPartition a b) :
      lowerDarbouxSum (fun _ : ℝ => c) P = c * (b - a) := by
    have hcell (i : Fin P.n) : sInf ((fun _ : ℝ => c) '' P.cell i) = c := by
      have hpoint : P.point i.castSucc ∈ P.cell i := by
        change P.point i.castSucc ≤ P.point i.castSucc ∧
          P.point i.castSucc ≤ P.point i.succ
        exact ⟨le_rfl, (P.strict i.castSucc_lt_succ).le⟩
      have himage : (fun _ : ℝ => c) '' P.cell i = {c} := by
        ext y
        simp only [Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rfl
        · intro hy
          subst y
          exact ⟨P.point i.castSucc, hpoint, rfl⟩
      simp [himage]
    unfold lowerDarbouxSum
    calc
      (∑ i : Fin P.n, sInf ((fun _ : ℝ => c) '' P.cell i) *
          (P.point i.succ - P.point i.castSucc)) =
        ∑ i : Fin P.n, c * (P.point i.succ - P.point i.castSucc) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hcell i]
      _ = c * (b - a) := by
          have hwidth : (∑ i : Fin P.n, (P.point i.succ - P.point i.castSucc)) = b - a := by
            simpa using P.sum_adjacent_sub (fun x : ℝ => x)
          rw [← Finset.mul_sum]
          rw [hwidth]
  have hparts : Nonempty (DarbouxPartition a b) := DarbouxPartition.nonempty_of_le hab
  have hnonempty : (lowerDarbouxSums (fun _ : ℝ => c) a b).Nonempty := by
    rcases hparts with ⟨P⟩
    exact ⟨lowerDarbouxSum (fun _ : ℝ => c) P, ⟨P, rfl⟩⟩
  have hbounded : BddAbove (lowerDarbouxSums (fun _ : ℝ => c) a b) := by
    refine ⟨c * (b - a), ?_⟩
    intro x hx
    rcases Set.mem_range.mp (by simpa [lowerDarbouxSums] using hx) with ⟨P, rfl⟩
    rw [hsum P]
  have hmem : c * (b - a) ∈ lowerDarbouxSums (fun _ : ℝ => c) a b := by
    rcases hparts with ⟨P⟩
    exact ⟨P, hsum P⟩
  unfold lowerDarbouxIntegral
  apply le_antisymm
  · apply csSup_le hnonempty
    intro x hx
    rcases Set.mem_range.mp (by simpa [lowerDarbouxSums] using hx) with ⟨P, rfl⟩
    rw [hsum P]
  · exact le_csSup hbounded hmem

/-- The custom Riemann integral is monotone under pointwise order. -/
theorem riemannIntegral_mono {a b : ℝ} (hab : a ≤ b) (f g : ℝ → ℝ)
    (hfi : RiemannIntegrable f a b) (hgi : RiemannIntegrable g a b)
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    riemannIntegral f a b hfi ≤ riemannIntegral g a b hgi := by
  change lowerDarbouxIntegral f a b ≤ lowerDarbouxIntegral g a b
  rcases hfi with ⟨_, hf, _⟩
  rcases hgi with ⟨_, hg, _⟩
  have hfg' : ∀ x ∈ Icc a b, f x ≤ g x + 0 := by
    intro x hx
    simpa using hfg x hx
  have h := lowerDarbouxIntegral_le_add_of_pointwise hab f g hf hg 0 hfg'
  simpa using h

/-- The integral of the absolute value is bounded by interval length times the
supremum of the absolute value. -/
theorem riemannIntegral_abs_le_sup {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (hfi : RiemannIntegrable f a b) :
    riemannIntegral (fun x => |f x|) a b (riemannIntegrable_abs hab f hfi) ≤
      (b - a) * sSup (|f| '' Icc a b) := by
  classical
  change lowerDarbouxIntegral (fun x => |f x|) a b ≤
    (b - a) * sSup (|f| '' Icc a b)
  have hfi' : RiemannIntegrable f a b := hfi
  rcases hfi' with ⟨_, hf, _⟩
  rcases hf with ⟨M, hM, hfb⟩
  let S : ℝ := sSup (|f| '' Icc a b)
  have hSbdd : BddAbove (|f| '' Icc a b) := by
    refine ⟨M, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact hfb x hx
  have hAbsBound : BoundedOnInterval (fun x => |f x|) a b := by
    refine ⟨M, hM, ?_⟩
    intro x hx
    simpa [abs_abs] using hfb x hx
  have hConstBound : BoundedOnInterval (fun _ : ℝ => S) a b := by
    refine ⟨|S|, abs_nonneg S, ?_⟩
    intro x hx
    simp
  have hclose : ∀ x ∈ Icc a b, |f x| ≤ S + 0 := by
    intro x hx
    have h := le_csSup hSbdd ⟨x, hx, rfl⟩
    simpa [S] using h
  have hcomp := lowerDarbouxIntegral_le_add_of_pointwise hab
    (fun x => |f x|) (fun _ : ℝ => S) hAbsBound hConstBound 0 hclose
  have hcomp' : lowerDarbouxIntegral (fun x => |f x|) a b ≤
      lowerDarbouxIntegral (fun _ : ℝ => S) a b := by
    simpa using hcomp
  calc
    lowerDarbouxIntegral (fun x => |f x|) a b ≤
        lowerDarbouxIntegral (fun _ : ℝ => S) a b := hcomp'
    _ = S * (b - a) := lowerDarbouxIntegral_const hab S
    _ = (b - a) * S := by ring

/-- The lower sum of `f` is at least the negative upper sum of `|f|`. -/
theorem lowerDarbouxSum_ge_neg_upper_abs {a b : ℝ} (P : DarbouxPartition a b)
    (f : ℝ → ℝ) (hf : BoundedOnInterval f a b) :
    -upperDarbouxSum (fun x => |f x|) P ≤ lowerDarbouxSum f P := by
  classical
  have hf' := hf
  rcases hf' with ⟨M, hM, hMf⟩
  have hAbsBound : BoundedOnInterval (fun x => |f x|) a b := by
    refine ⟨M, hM, ?_⟩
    intro x hx
    simpa [abs_abs] using hMf x hx
  have hcell (i : Fin P.n) :
      -sSup ((fun x => |f x|) '' P.cell i) ≤ sInf (f '' P.cell i) := by
    have hne : (f '' P.cell i).Nonempty := by
      refine ⟨f (P.point i.castSucc), ?_⟩
      refine ⟨P.point i.castSucc, ?_, rfl⟩
      change P.point i.castSucc ≤ P.point i.castSucc ∧
        P.point i.castSucc ≤ P.point i.succ
      exact ⟨le_rfl, (P.strict i.castSucc_lt_succ).le⟩
    apply le_csInf hne
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have habs := (P.cell_value_bounds (fun x => |f x|) hAbsBound i hx).2
    linarith [neg_abs_le (f x)]
  unfold upperDarbouxSum lowerDarbouxSum
  calc
    -(∑ i : Fin P.n, sSup ((fun x => |f x|) '' P.cell i) *
        (P.point i.succ - P.point i.castSucc)) =
      ∑ i : Fin P.n, (-sSup ((fun x => |f x|) '' P.cell i)) *
        (P.point i.succ - P.point i.castSucc) := by
          calc
            -(∑ i : Fin P.n, sSup ((fun x => |f x|) '' P.cell i) *
                (P.point i.succ - P.point i.castSucc)) =
              ∑ i : Fin P.n, -(sSup ((fun x => |f x|) '' P.cell i) *
                (P.point i.succ - P.point i.castSucc)) := by
                  rw [Finset.sum_neg_distrib]
            _ = ∑ i : Fin P.n, (-sSup ((fun x => |f x|) '' P.cell i)) *
                  (P.point i.succ - P.point i.castSucc) := by
                apply Finset.sum_congr rfl
                intro i hi
                ring
    _ ≤ ∑ i : Fin P.n, sInf (f '' P.cell i) *
        (P.point i.succ - P.point i.castSucc) := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_right (hcell i)
            (sub_nonneg.mpr (P.strict i.castSucc_lt_succ).le)

/-- The absolute value of an integral is bounded by the integral of the absolute value. -/
theorem riemannIntegral_abs_le {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ)
    (hfi : RiemannIntegrable f a b) :
    |riemannIntegral f a b hfi| ≤
      riemannIntegral (fun x => |f x|) a b (riemannIntegrable_abs hab f hfi) := by
  classical
  let habs : RiemannIntegrable (fun x => |f x|) a b := riemannIntegrable_abs hab f hfi
  have hfi' : RiemannIntegrable f a b := hfi
  rcases hfi' with ⟨_, hf, _⟩
  have habs' : RiemannIntegrable (fun x => |f x|) a b := habs
  rcases habs' with ⟨_, hAbsBound, _⟩
  have hupper : riemannIntegral f a b hfi ≤
      riemannIntegral (fun x => |f x|) a b habs :=
    riemannIntegral_mono hab f (fun x => |f x|) hfi habs
      (fun x hx => le_abs_self (f x))
  have hlower : -(riemannIntegral (fun x => |f x|) a b habs) ≤
      riemannIntegral f a b hfi := by
    change -lowerDarbouxIntegral (fun x => |f x|) a b ≤ lowerDarbouxIntegral f a b
    by_contra hnot
    have hlt : lowerDarbouxIntegral f a b <
        -lowerDarbouxIntegral (fun x => |f x|) a b := lt_of_not_ge hnot
    let ε : ℝ := (-lowerDarbouxIntegral (fun x => |f x|) a b -
        lowerDarbouxIntegral f a b) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hsmall := (darbouxCriterion hab (fun x => |f x|) hAbsBound).1 habs
    obtain ⟨P, hP⟩ := hsmall ε hε
    have hL_abs := lowerDarbouxSum_le_riemannIntegral hab (fun x => |f x|)
      hAbsBound habs P
    change lowerDarbouxSum (fun x => |f x|) P ≤
      lowerDarbouxIntegral (fun x => |f x|) a b at hL_abs
    have hU_abs : upperDarbouxSum (fun x => |f x|) P <
        lowerDarbouxIntegral (fun x => |f x|) a b + ε := by
      have hUL : upperDarbouxSum (fun x => |f x|) P <
          lowerDarbouxSum (fun x => |f x|) P + ε := by linarith [hP]
      exact lt_of_lt_of_le hUL (add_le_add_left hL_abs ε)
    have hneg := lowerDarbouxSum_ge_neg_upper_abs P f hf
    have hL_f := lowerDarbouxSum_le_riemannIntegral hab f hf hfi P
    change lowerDarbouxSum f P ≤ lowerDarbouxIntegral f a b at hL_f
    have hgap : -lowerDarbouxIntegral (fun x => |f x|) a b - ε =
        lowerDarbouxIntegral f a b + ε := by
      dsimp [ε]
      ring
    linarith [hneg, hL_f, hU_abs, hgap, hε]
  change |riemannIntegral f a b hfi| ≤ riemannIntegral (fun x => |f x|) a b habs
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Integral values are linear in a linear combination of integrable functions. -/
theorem riemannIntegral_linearCombination_value {a b : ℝ} (hab : a ≤ b)
    (f g : ℝ → ℝ) (hfi : RiemannIntegrable f a b) (hgi : RiemannIntegrable g a b)
    (α β : ℝ) (hh : RiemannIntegrable (fun x => α * f x + β * g x) a b) :
    riemannIntegral (fun x => α * f x + β * g x) a b hh =
      α * riemannIntegral f a b hfi + β * riemannIntegral g a b hgi := by
  classical
  have hfi' : RiemannIntegrable f a b := hfi
  have hgi' : RiemannIntegrable g a b := hgi
  rcases hfi' with ⟨_, hf, _⟩
  rcases hgi' with ⟨_, hg, _⟩
  have hh' : RiemannIntegrable (fun x => α * f x + β * g x) a b := hh
  rcases hh' with ⟨_, hbound, _⟩
  let h : ℝ → ℝ := fun x => α * f x + β * g x
  have happrox (P : DarbouxPartition a b) :
      |riemannIntegral h a b hh -
        (α * riemannIntegral f a b hfi + β * riemannIntegral g a b hgi)| ≤
        |α| * (upperDarbouxSum f P - lowerDarbouxSum f P) +
          |β| * (upperDarbouxSum g P - lowerDarbouxSum g P) := by
    let loF : Fin P.n → ℝ := fun i =>
      if 0 ≤ α then α * sInf (f '' P.cell i) else α * sSup (f '' P.cell i)
    let hiF : Fin P.n → ℝ := fun i =>
      if 0 ≤ α then α * sSup (f '' P.cell i) else α * sInf (f '' P.cell i)
    let loG : Fin P.n → ℝ := fun i =>
      if 0 ≤ β then β * sInf (g '' P.cell i) else β * sSup (g '' P.cell i)
    let hiG : Fin P.n → ℝ := fun i =>
      if 0 ≤ β then β * sSup (g '' P.cell i) else β * sInf (g '' P.cell i)
    let lowBound : ℝ := ∑ i : Fin P.n, (loF i + loG i) *
      (P.point i.succ - P.point i.castSucc)
    let highBound : ℝ := ∑ i : Fin P.n, (hiF i + hiG i) *
      (P.point i.succ - P.point i.castSucc)
    have hloF_eq :
        (∑ i : Fin P.n, loF i * (P.point i.succ - P.point i.castSucc)) =
          (if 0 ≤ α then α * lowerDarbouxSum f P else α * upperDarbouxSum f P) := by
      by_cases hα : 0 ≤ α
      · calc
          _ = ∑ i : Fin P.n, (α * sInf (f '' P.cell i)) *
                (P.point i.succ - P.point i.castSucc) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  simp [loF, hα]
          _ = ∑ i : Fin P.n, α * (sInf (f '' P.cell i) *
                (P.point i.succ - P.point i.castSucc)) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
          _ = α * (∑ i : Fin P.n, sInf (f '' P.cell i) *
                (P.point i.succ - P.point i.castSucc)) := by
                  rw [← Finset.mul_sum]
          _ = α * lowerDarbouxSum f P := by rw [lowerDarbouxSum]
          _ = (if 0 ≤ α then α * lowerDarbouxSum f P else
                α * upperDarbouxSum f P) := by simp [hα]
      · have hα' : α ≤ 0 := le_of_not_ge hα
        calc
          _ = ∑ i : Fin P.n, (α * sSup (f '' P.cell i)) *
                (P.point i.succ - P.point i.castSucc) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  simp [loF, hα]
          _ = ∑ i : Fin P.n, α * (sSup (f '' P.cell i) *
                (P.point i.succ - P.point i.castSucc)) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
          _ = α * (∑ i : Fin P.n, sSup (f '' P.cell i) *
                (P.point i.succ - P.point i.castSucc)) := by
                  rw [← Finset.mul_sum]
          _ = α * upperDarbouxSum f P := by rw [upperDarbouxSum]
          _ = (if 0 ≤ α then α * lowerDarbouxSum f P else
                α * upperDarbouxSum f P) := by simp [hα]
    have hhiF_eq :
        (∑ i : Fin P.n, hiF i * (P.point i.succ - P.point i.castSucc)) =
          (if 0 ≤ α then α * upperDarbouxSum f P else α * lowerDarbouxSum f P) := by
      by_cases hα : 0 ≤ α
      · calc
          _ = ∑ i : Fin P.n, (α * sSup (f '' P.cell i)) *
                (P.point i.succ - P.point i.castSucc) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  simp [hiF, hα]
          _ = ∑ i : Fin P.n, α * (sSup (f '' P.cell i) *
                (P.point i.succ - P.point i.castSucc)) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
          _ = α * (∑ i : Fin P.n, sSup (f '' P.cell i) *
                (P.point i.succ - P.point i.castSucc)) := by
                  rw [← Finset.mul_sum]
          _ = α * upperDarbouxSum f P := by rw [upperDarbouxSum]
          _ = (if 0 ≤ α then α * upperDarbouxSum f P else
                α * lowerDarbouxSum f P) := by simp [hα]
      · have hα' : α ≤ 0 := le_of_not_ge hα
        calc
          _ = ∑ i : Fin P.n, (α * sInf (f '' P.cell i)) *
                (P.point i.succ - P.point i.castSucc) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  simp [hiF, hα]
          _ = ∑ i : Fin P.n, α * (sInf (f '' P.cell i) *
                (P.point i.succ - P.point i.castSucc)) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
          _ = α * (∑ i : Fin P.n, sInf (f '' P.cell i) *
                (P.point i.succ - P.point i.castSucc)) := by
                  rw [← Finset.mul_sum]
          _ = α * lowerDarbouxSum f P := by rw [lowerDarbouxSum]
          _ = (if 0 ≤ α then α * upperDarbouxSum f P else
                α * lowerDarbouxSum f P) := by simp [hα]
    have hloG_eq :
        (∑ i : Fin P.n, loG i * (P.point i.succ - P.point i.castSucc)) =
          (if 0 ≤ β then β * lowerDarbouxSum g P else β * upperDarbouxSum g P) := by
      by_cases hβ : 0 ≤ β
      · calc
          _ = ∑ i : Fin P.n, (β * sInf (g '' P.cell i)) *
                (P.point i.succ - P.point i.castSucc) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  simp [loG, hβ]
          _ = ∑ i : Fin P.n, β * (sInf (g '' P.cell i) *
                (P.point i.succ - P.point i.castSucc)) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
          _ = β * (∑ i : Fin P.n, sInf (g '' P.cell i) *
                (P.point i.succ - P.point i.castSucc)) := by
                  rw [← Finset.mul_sum]
          _ = β * lowerDarbouxSum g P := by rw [lowerDarbouxSum]
          _ = (if 0 ≤ β then β * lowerDarbouxSum g P else
                β * upperDarbouxSum g P) := by simp [hβ]
      · have hβ' : β ≤ 0 := le_of_not_ge hβ
        calc
          _ = ∑ i : Fin P.n, (β * sSup (g '' P.cell i)) *
                (P.point i.succ - P.point i.castSucc) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  simp [loG, hβ]
          _ = ∑ i : Fin P.n, β * (sSup (g '' P.cell i) *
                (P.point i.succ - P.point i.castSucc)) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
          _ = β * (∑ i : Fin P.n, sSup (g '' P.cell i) *
                (P.point i.succ - P.point i.castSucc)) := by
                  rw [← Finset.mul_sum]
          _ = β * upperDarbouxSum g P := by rw [upperDarbouxSum]
          _ = (if 0 ≤ β then β * lowerDarbouxSum g P else
                β * upperDarbouxSum g P) := by simp [hβ]
    have hhiG_eq :
        (∑ i : Fin P.n, hiG i * (P.point i.succ - P.point i.castSucc)) =
          (if 0 ≤ β then β * upperDarbouxSum g P else β * lowerDarbouxSum g P) := by
      by_cases hβ : 0 ≤ β
      · calc
          _ = ∑ i : Fin P.n, (β * sSup (g '' P.cell i)) *
                (P.point i.succ - P.point i.castSucc) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  simp [hiG, hβ]
          _ = ∑ i : Fin P.n, β * (sSup (g '' P.cell i) *
                (P.point i.succ - P.point i.castSucc)) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
          _ = β * (∑ i : Fin P.n, sSup (g '' P.cell i) *
                (P.point i.succ - P.point i.castSucc)) := by
                  rw [← Finset.mul_sum]
          _ = β * upperDarbouxSum g P := by rw [upperDarbouxSum]
          _ = (if 0 ≤ β then β * upperDarbouxSum g P else
                β * lowerDarbouxSum g P) := by simp [hβ]
      · have hβ' : β ≤ 0 := le_of_not_ge hβ
        calc
          _ = ∑ i : Fin P.n, (β * sInf (g '' P.cell i)) *
                (P.point i.succ - P.point i.castSucc) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  simp [hiG, hβ]
          _ = ∑ i : Fin P.n, β * (sInf (g '' P.cell i) *
                (P.point i.succ - P.point i.castSucc)) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
          _ = β * (∑ i : Fin P.n, sInf (g '' P.cell i) *
                (P.point i.succ - P.point i.castSucc)) := by
                  rw [← Finset.mul_sum]
          _ = β * lowerDarbouxSum g P := by rw [lowerDarbouxSum]
          _ = (if 0 ≤ β then β * upperDarbouxSum g P else
                β * lowerDarbouxSum g P) := by simp [hβ]
    have hlowEq : lowBound =
        (if 0 ≤ α then α * lowerDarbouxSum f P else α * upperDarbouxSum f P) +
          (if 0 ≤ β then β * lowerDarbouxSum g P else β * upperDarbouxSum g P) := by
      dsimp [lowBound]
      calc
        _ = ∑ i : Fin P.n,
              (loF i * (P.point i.succ - P.point i.castSucc) +
                loG i * (P.point i.succ - P.point i.castSucc)) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
        _ = (∑ i : Fin P.n, loF i * (P.point i.succ - P.point i.castSucc)) +
              ∑ i : Fin P.n, loG i * (P.point i.succ - P.point i.castSucc) :=
              Finset.sum_add_distrib
        _ = _ := by rw [hloF_eq, hloG_eq]
    have hhighEq : highBound =
        (if 0 ≤ α then α * upperDarbouxSum f P else α * lowerDarbouxSum f P) +
          (if 0 ≤ β then β * upperDarbouxSum g P else β * lowerDarbouxSum g P) := by
      dsimp [highBound]
      calc
        _ = ∑ i : Fin P.n,
              (hiF i * (P.point i.succ - P.point i.castSucc) +
                hiG i * (P.point i.succ - P.point i.castSucc)) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
        _ = (∑ i : Fin P.n, hiF i * (P.point i.succ - P.point i.castSucc)) +
              ∑ i : Fin P.n, hiG i * (P.point i.succ - P.point i.castSucc) :=
              Finset.sum_add_distrib
        _ = _ := by rw [hhiF_eq, hhiG_eq]
    have hlowCell (i : Fin P.n) :
        loF i + loG i ≤ sInf (h '' P.cell i) := by
      have hne : (h '' P.cell i).Nonempty := by
        refine ⟨h (P.point i.castSucc), ?_⟩
        refine ⟨P.point i.castSucc, ?_, rfl⟩
        change P.point i.castSucc ≤ P.point i.castSucc ∧
          P.point i.castSucc ≤ P.point i.succ
        exact ⟨le_rfl, (P.strict i.castSucc_lt_succ).le⟩
      apply le_csInf hne
      intro z hz
      rcases hz with ⟨x, hx, rfl⟩
      have hfx := P.cell_value_bounds f hf i hx
      have hgx := P.cell_value_bounds g hg i hx
      have hloFx : loF i ≤ α * f x := by
        by_cases hα : 0 ≤ α
        · simp [loF, hα]
          exact mul_le_mul_of_nonneg_left hfx.1 hα
        · have hα' : α ≤ 0 := le_of_not_ge hα
          simp [loF, hα]
          exact mul_le_mul_of_nonpos_left hfx.2 hα'
      have hloGx : loG i ≤ β * g x := by
        by_cases hβ : 0 ≤ β
        · simp [loG, hβ]
          exact mul_le_mul_of_nonneg_left hgx.1 hβ
        · have hβ' : β ≤ 0 := le_of_not_ge hβ
          simp [loG, hβ]
          exact mul_le_mul_of_nonpos_left hgx.2 hβ'
      change loF i + loG i ≤ α * f x + β * g x
      exact add_le_add hloFx hloGx
    have hhighCell (i : Fin P.n) :
        sSup (h '' P.cell i) ≤ hiF i + hiG i := by
      have hne : (h '' P.cell i).Nonempty := by
        refine ⟨h (P.point i.castSucc), ?_⟩
        refine ⟨P.point i.castSucc, ?_, rfl⟩
        change P.point i.castSucc ≤ P.point i.castSucc ∧
          P.point i.castSucc ≤ P.point i.succ
        exact ⟨le_rfl, (P.strict i.castSucc_lt_succ).le⟩
      apply csSup_le hne
      intro z hz
      rcases hz with ⟨x, hx, rfl⟩
      have hfx := P.cell_value_bounds f hf i hx
      have hgx := P.cell_value_bounds g hg i hx
      have hhiFx : α * f x ≤ hiF i := by
        by_cases hα : 0 ≤ α
        · simp [hiF, hα]
          exact mul_le_mul_of_nonneg_left hfx.2 hα
        · have hα' : α ≤ 0 := le_of_not_ge hα
          simp [hiF, hα]
          exact mul_le_mul_of_nonpos_left hfx.1 hα'
      have hhiGx : β * g x ≤ hiG i := by
        by_cases hβ : 0 ≤ β
        · simp [hiG, hβ]
          exact mul_le_mul_of_nonneg_left hgx.2 hβ
        · have hβ' : β ≤ 0 := le_of_not_ge hβ
          simp [hiG, hβ]
          exact mul_le_mul_of_nonpos_left hgx.1 hβ'
      change α * f x + β * g x ≤ hiF i + hiG i
      exact add_le_add hhiFx hhiGx
    have hlowSum : lowBound ≤ lowerDarbouxSum h P := by
      dsimp [lowBound]
      unfold lowerDarbouxSum
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hlowCell i)
        (sub_nonneg.mpr (P.strict i.castSucc_lt_succ).le)
    have hhighSum : upperDarbouxSum h P ≤ highBound := by
      dsimp [highBound]
      unfold upperDarbouxSum
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_right (hhighCell i)
        (sub_nonneg.mpr (P.strict i.castSucc_lt_succ).le)
    have hLf := lowerDarbouxSum_le_riemannIntegral hab f hf hfi P
    have hUf := riemannIntegral_le_upperDarbouxSum hab f hf hfi P
    have hLg := lowerDarbouxSum_le_riemannIntegral hab g hg hgi P
    have hUg := riemannIntegral_le_upperDarbouxSum hab g hg hgi P
    have hLh := lowerDarbouxSum_le_riemannIntegral hab h hbound hh P
    have hUh := riemannIntegral_le_upperDarbouxSum hab h hbound hh P
    have hlowTarget : lowBound ≤
        α * riemannIntegral f a b hfi + β * riemannIntegral g a b hgi := by
      rw [hlowEq]
      by_cases hα : 0 ≤ α <;> by_cases hβ : 0 ≤ β
      · simp [hα, hβ]
        exact add_le_add (mul_le_mul_of_nonneg_left hLf hα)
          (mul_le_mul_of_nonneg_left hLg hβ)
      · have hβ' : β ≤ 0 := le_of_not_ge hβ
        simp [hα, hβ]
        exact add_le_add (mul_le_mul_of_nonneg_left hLf hα)
          (mul_le_mul_of_nonpos_left hUg hβ')
      · have hα' : α ≤ 0 := le_of_not_ge hα
        simp [hα, hβ]
        exact add_le_add (mul_le_mul_of_nonpos_left hUf hα')
          (mul_le_mul_of_nonneg_left hLg hβ)
      · have hα' : α ≤ 0 := le_of_not_ge hα
        have hβ' : β ≤ 0 := le_of_not_ge hβ
        simp [hα, hβ]
        exact add_le_add (mul_le_mul_of_nonpos_left hUf hα')
          (mul_le_mul_of_nonpos_left hUg hβ')
    have htargetHigh :
        α * riemannIntegral f a b hfi + β * riemannIntegral g a b hgi ≤ highBound := by
      rw [hhighEq]
      by_cases hα : 0 ≤ α <;> by_cases hβ : 0 ≤ β
      · simp [hα, hβ]
        exact add_le_add (mul_le_mul_of_nonneg_left hUf hα)
          (mul_le_mul_of_nonneg_left hUg hβ)
      · have hβ' : β ≤ 0 := le_of_not_ge hβ
        simp [hα, hβ]
        exact add_le_add (mul_le_mul_of_nonneg_left hUf hα)
          (mul_le_mul_of_nonpos_left hLg hβ')
      · have hα' : α ≤ 0 := le_of_not_ge hα
        simp [hα, hβ]
        exact add_le_add (mul_le_mul_of_nonpos_left hLf hα')
          (mul_le_mul_of_nonneg_left hUg hβ)
      · have hα' : α ≤ 0 := le_of_not_ge hα
        have hβ' : β ≤ 0 := le_of_not_ge hβ
        simp [hα, hβ]
        exact add_le_add (mul_le_mul_of_nonpos_left hLf hα')
          (mul_le_mul_of_nonpos_left hLg hβ')
    have hrange : lowBound ≤ riemannIntegral h a b hh ∧
        riemannIntegral h a b hh ≤ highBound := ⟨hlowSum.trans hLh, hUh.trans hhighSum⟩
    have hwidth : highBound - lowBound =
        |α| * (upperDarbouxSum f P - lowerDarbouxSum f P) +
          |β| * (upperDarbouxSum g P - lowerDarbouxSum g P) := by
      rw [hhighEq, hlowEq]
      by_cases hα : 0 ≤ α
      · by_cases hβ : 0 ≤ β
        · simp [hα, hβ, abs_of_nonneg hα, abs_of_nonneg hβ]
          ring
        · have hβ' : β < 0 := lt_of_not_ge hβ
          simp [hα, hβ, abs_of_nonneg hα, abs_of_neg hβ']
          ring
      · have hα' : α < 0 := lt_of_not_ge hα
        by_cases hβ : 0 ≤ β
        · simp [hα, hβ, abs_of_neg hα', abs_of_nonneg hβ]
          ring
        · have hβ' : β < 0 := lt_of_not_ge hβ
          simp [hα, hβ, abs_of_neg hα', abs_of_neg hβ']
          ring
    rw [abs_le]
    constructor <;> linarith [hlowTarget, htargetHigh, hrange.1, hrange.2, hwidth]
  have hclose : ∀ ε : ℝ, 0 < ε →
      |riemannIntegral h a b hh -
        (α * riemannIntegral f a b hfi + β * riemannIntegral g a b hgi)| < ε := by
    intro ε hε
    let δ : ℝ := ε / (2 * (|α| + |β| + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨Pf, hPf⟩ := (darbouxCriterion hab f hf).1 hfi δ hδ
    obtain ⟨Pg, hPg⟩ := (darbouxCriterion hab g hg).1 hgi δ hδ
    let P := Pf.commonRefinement Pg
    have hgap_f : upperDarbouxSum f P - lowerDarbouxSum f P ≤
        upperDarbouxSum f Pf - lowerDarbouxSum f Pf := by
      have hu := upperDarbouxSum_commonRefinement_le f Pf Pg hf
      have hl := lowerDarbouxSum_le_commonRefinement f Pf Pg hf
      linarith
    have hgap_g : upperDarbouxSum g P - lowerDarbouxSum g P ≤
        upperDarbouxSum g Pg - lowerDarbouxSum g Pg := by
      have hu := upperDarbouxSum_commonRefinement_le g Pg Pf hg
      have hl := lowerDarbouxSum_le_commonRefinement g Pg Pf hg
      have hcomm : Pg.commonRefinement Pf = P := by
        dsimp [P]
        exact Pg.commonRefinement_comm Pf
      rw [hcomm] at hu hl
      linarith
    have hcoeff : |α| * δ + |β| * δ < ε := by
      dsimp [δ]
      rw [← add_mul]
      field_simp [ne_of_gt (show 0 < 2 * (|α| + |β| + 1) by positivity)]
      have hprod : 0 ≤ ε * (|α| + |β|) :=
        mul_nonneg hε.le (add_nonneg (abs_nonneg α) (abs_nonneg β))
      nlinarith [hε, hprod]
    have hweighted :
        |α| * (upperDarbouxSum f P - lowerDarbouxSum f P) +
          |β| * (upperDarbouxSum g P - lowerDarbouxSum g P) < ε := by
      calc
        _ ≤ |α| * (upperDarbouxSum f Pf - lowerDarbouxSum f Pf) +
              |β| * (upperDarbouxSum g Pg - lowerDarbouxSum g Pg) := by
                exact add_le_add
                  (mul_le_mul_of_nonneg_left hgap_f (abs_nonneg α))
                  (mul_le_mul_of_nonneg_left hgap_g (abs_nonneg β))
        _ ≤ |α| * δ + |β| * δ := by
                exact add_le_add
                  (mul_le_mul_of_nonneg_left hPf.le (abs_nonneg α))
                  (mul_le_mul_of_nonneg_left hPg.le (abs_nonneg β))
        _ < ε := hcoeff
    exact (happrox P).trans_lt hweighted
  by_contra hne
  have hpos : 0 < |riemannIntegral h a b hh -
      (α * riemannIntegral f a b hfi + β * riemannIntegral g a b hgi)| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  exact (lt_irrefl _ (hclose _ hpos))

/-- The textbook's basic closure, order, additivity, and absolute-value laws. -/
@[book_ref "ra-u04-prop-integral-laws"]
theorem basicRiemannIntegralLaws {a b c : ℝ} (hab : a ≤ b)
    (hac : a ≤ c) (hcb : c ≤ b) (f g : ℝ → ℝ)
    (hfi : RiemannIntegrable f a b) (hgi : RiemannIntegrable g a b)
    (α β : ℝ) :
    RiemannIntegrable (fun x => α * f x + β * g x) a b ∧
    RiemannIntegrable (fun x => |f x|) a b ∧
    riemannIntegral (fun x => α * f x + β * g x) a b
        (riemannIntegrable_linearCombination hab f g hfi hgi α β) =
      α * riemannIntegral f a b hfi + β * riemannIntegral g a b hgi ∧
    ((∀ x ∈ Icc a b, f x ≤ g x) →
      riemannIntegral f a b hfi ≤ riemannIntegral g a b hgi) ∧
    riemannIntegral f a c (riemannIntegrable_restrict f hfi hac hcb).1 +
      riemannIntegral f c b (riemannIntegrable_restrict f hfi hac hcb).2 =
        riemannIntegral f a b hfi ∧
    |riemannIntegral f a b hfi| ≤
      riemannIntegral (fun x => |f x|) a b (riemannIntegrable_abs hab f hfi) ∧
    riemannIntegral (fun x => |f x|) a b (riemannIntegrable_abs hab f hfi) ≤
      (b - a) * sSup (|f| '' Icc a b) := by
  have hlin := riemannIntegrable_linearCombination hab f g hfi hgi α β
  have habs := riemannIntegrable_abs hab f hfi
  exact ⟨hlin, habs,
    riemannIntegral_linearCombination_value hab f g hfi hgi α β hlin,
    (fun hfg => riemannIntegral_mono hab f g hfi hgi hfg),
    riemannIntegral_add_interval f hfi hac hcb,
    riemannIntegral_abs_le hab f hfi,
    riemannIntegral_abs_le_sup hab f hfi⟩

/-- The oriented Riemann integral: reversing the endpoints negates the common
lower/upper Darboux value. -/
@[book_ref "ra-u04-def-riemann"]
noncomputable def orientedRiemannIntegral (f : ℝ → ℝ) (a b : ℝ)
    (h : RiemannIntegrable f (min a b) (max a b)) : ℝ :=
  if a ≤ b then riemannIntegral f (min a b) (max a b) h
  else -riemannIntegral f (min a b) (max a b) h


/-- Uniform limits of Darboux-integrable functions are Darboux-integrable, and their
Riemann integrals converge to the integral of the limit. Uniform convergence is stated
explicitly on the closed interval to keep the custom interval domain visible. -/
@[book_ref "ra-u04-thm-uniform-integral"]
theorem uniformLimit_integral {a b : ℝ} (hab : a ≤ b)
    (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hF : ∀ n, RiemannIntegrable (F n) a b)
    (huniform : ∀ η : ℝ, 0 < η → ∃ N, ∀ n ≥ N, ∀ x ∈ Icc a b,
      |F n x - f x| < η) :
    ∃ hf : RiemannIntegrable f a b,
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N,
        |riemannIntegral (F n) a b (hF n) - riemannIntegral f a b hf| < ε := by
  classical
  have hbounded_f : BoundedOnInterval f a b := by
    obtain ⟨N, hclose⟩ := huniform 1 (by norm_num)
    rcases hF N with ⟨_, hboundedN, _⟩
    rcases hboundedN with ⟨M, hM, hMf⟩
    refine ⟨M + 1, by linarith, ?_⟩
    intro x hx
    have hclose' := hclose N le_rfl x hx
    have hdiff := abs_lt.mp hclose'
    have hFbound := abs_le.mp (hMf x hx)
    apply abs_le.mpr
    constructor <;> linarith
  have hri_f : RiemannIntegrable f a b := by
    apply (darbouxCriterion hab f hbounded_f).2
    intro ε hε
    by_cases hlt : a < b
    · have hlen : 0 < b - a := sub_pos.mpr hlt
      let η : ℝ := ε / (4 * (b - a))
      have hη : 0 < η := div_pos hε (mul_pos (by norm_num) hlen)
      obtain ⟨N, hclose⟩ := huniform η hη
      rcases hF N with ⟨_, hboundedN, _⟩
      have hsmall := (darbouxCriterion hab (F N) hboundedN).1 (hF N)
      obtain ⟨P, hgapN⟩ := hsmall (ε / 2) (by linarith)
      have hpoint_fn : ∀ x ∈ Icc a b, f x ≤ F N x + η := by
        intro x hx
        have h := abs_lt.mp (hclose N le_rfl x hx)
        linarith
      have hpoint_nf : ∀ x ∈ Icc a b, F N x ≤ f x + η := by
        intro x hx
        have h := abs_lt.mp (hclose N le_rfl x hx)
        linarith
      have hgapF := darbouGap_le_of_pointwise_close P f (F N) hboundedN η
        hpoint_fn hpoint_nf
      have heta : 2 * η * (b - a) = ε / 2 := by
        dsimp [η]
        field_simp [ne_of_gt hlen]
        ring
      refine ⟨P, ?_⟩
      calc
        upperDarbouxSum f P - lowerDarbouxSum f P ≤
            upperDarbouxSum (F N) P - lowerDarbouxSum (F N) P + 2 * η * (b - a) := hgapF
        _ < ε / 2 + 2 * η * (b - a) := by linarith [hgapN]
        _ = ε := by rw [heta]; ring
    · have hab' : a = b := le_antisymm hab (le_of_not_gt hlt)
      subst b
      let P : DarbouxPartition a a :=
        { n := 0
          point := fun _ => a
          left := rfl
          right := rfl
          strict := by
            intro i j hij
            have hij' : i = j := by
              apply Fin.ext
              omega
            subst j
            exact (lt_irrefl _ hij).elim }
      refine ⟨P, ?_⟩
      simpa [upperDarbouxSum, lowerDarbouxSum] using hε
  refine ⟨hri_f, ?_⟩
  intro ε hε
  let η : ℝ := ε / (2 * (b - a) + 1)
  have hden : 0 < 2 * (b - a) + 1 := by nlinarith [sub_nonneg.mpr hab]
  have hη : 0 < η := div_pos hε hden
  obtain ⟨N, hclose⟩ := huniform η hη
  refine ⟨N, ?_⟩
  intro n hn
  have hpoint_nf : ∀ x ∈ Icc a b, F n x ≤ f x + η := by
    intro x hx
    have h := abs_lt.mp (hclose n hn x hx)
    linarith
  have hpoint_fn : ∀ x ∈ Icc a b, f x ≤ F n x + η := by
    intro x hx
    have h := abs_lt.mp (hclose n hn x hx)
    linarith
  have hFnBound : BoundedOnInterval (F n) a b := (hF n).2.1
  have hFnI := lowerDarbouxIntegral_le_add_of_pointwise hab (F n) f
    hFnBound hbounded_f η hpoint_nf
  have hIfn := lowerDarbouxIntegral_le_add_of_pointwise hab f (F n)
    hbounded_f hFnBound η hpoint_fn
  have hdiff : |lowerDarbouxIntegral (F n) a b - lowerDarbouxIntegral f a b| ≤
      η * (b - a) := by
    apply abs_le.mpr
    constructor <;> linarith
  have hdiff' :
      |riemannIntegral (F n) a b (hF n) - riemannIntegral f a b hri_f| ≤
        η * (b - a) := by
    simpa [riemannIntegral] using hdiff
  have hfrac : (b - a) / (2 * (b - a) + 1) < 1 := by
    apply (div_lt_iff₀ hden).2
    nlinarith [sub_nonneg.mpr hab]
  have heta : η * (b - a) < ε := by
    dsimp [η]
    calc
      ε / (2 * (b - a) + 1) * (b - a) =
          ε * ((b - a) / (2 * (b - a) + 1)) := by ring
      _ < ε * 1 := mul_lt_mul_of_pos_left hfrac hε
      _ = ε := by ring
  exact lt_of_le_of_lt hdiff' heta

/-! ## Null sets and oscillation -/

/-- A subset of `[a,b]` is null if countably many open intervals cover it with
arbitrarily small total length. -/
@[book_ref "ra-u04-def-null"]
def NullSetOnInterval (a b : ℝ) (E : Set ℝ) : Prop :=
  E ⊆ Icc a b ∧
  ∀ ε : ℝ, 0 < ε → ∃ l r : ℕ → ℝ,
      (∀ n, l n < r n) ∧ Summable (fun n => r n - l n) ∧
        E ⊆ ⋃ n, Ioo (l n) (r n) ∧ (∑' n, (r n - l n)) < ε

/-- Countable unions of interval-null sets are interval-null. -/
theorem NullSetOnInterval.iUnion {a b : ℝ} {E : ℕ → Set ℝ}
    (hE : ∀ n, NullSetOnInterval a b (E n)) :
    NullSetOnInterval a b (⋃ n, E n) := by
  classical
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
    exact (hE n).1 hxn
  · intro ε hε
    let w : ℕ → ℝ := fun n => ε / 4 * (1 / 2 : ℝ) ^ n
    have hwpos (n : ℕ) : 0 < w n := by
      dsimp [w]
      positivity
    have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) := summable_geometric_two
    have hw : Summable w := by
      dsimp [w]
      exact hgeom.mul_left (ε / 4)
    have hwsum : (∑' n, w n) = ε / 2 := by
      calc
        (∑' n, w n) = (ε / 4) * (∑' n : ℕ, (1 / 2 : ℝ) ^ n) := by
          dsimp [w]
          rw [tsum_mul_left]
        _ = ε / 2 := by rw [tsum_geometric_two]; ring
    have hcoverByRow : ∀ n : ℕ, ∃ l r : ℕ → ℝ,
        (∀ m, l m < r m) ∧ Summable (fun m => r m - l m) ∧
        E n ⊆ ⋃ m, Ioo (l m) (r m) ∧ (∑' m, (r m - l m)) < w n := by
      intro n
      exact (hE n).2 (w n) (hwpos n)
    choose l r hlt hrowSummable hcover hrowTsum using hcoverByRow
    let F : ℕ × ℕ → ℝ := fun p => r p.1 p.2 - l p.1 p.2
    have hFnonneg (p : ℕ × ℕ) : 0 ≤ F p := by
      dsimp [F]
      exact sub_nonneg.mpr (hlt p.1 p.2).le
    have hFrows : ∀ n, Summable (fun m => F (n, m)) := by
      intro n
      simpa [F] using hrowSummable n
    have hrowLe (n : ℕ) : (∑' m, F (n, m)) ≤ w n := by
      exact (le_of_lt (by simpa [F] using hrowTsum n))
    have hrowTsumSummable : Summable (fun n => ∑' m, F (n, m)) := by
      apply Summable.of_nonneg_of_le
      · intro n
        exact tsum_nonneg (fun m => hFnonneg (n, m))
      · exact hrowLe
      · exact hw
    have hFsum : Summable F :=
      (summable_prod_of_nonneg hFnonneg).2 ⟨hFrows, hrowTsumSummable⟩
    let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
    have hflatSummable : Summable (fun k => F (Nat.pairEquiv.symm k)) :=
      (Equiv.summable_iff (e := e) (f := F)).mpr hFsum
    have hflatTsum :
        (∑' k, F (Nat.pairEquiv.symm k)) = (∑' p : ℕ × ℕ, F p) :=
      e.tsum_eq F
    have hFtsum : (∑' p : ℕ × ℕ, F p) = (∑' n, ∑' m, F (n, m)) :=
      hFsum.tsum_prod
    have hflatBound : (∑' k, F (Nat.pairEquiv.symm k)) < ε := by
      calc
        (∑' k, F (Nat.pairEquiv.symm k)) = (∑' p : ℕ × ℕ, F p) := hflatTsum
        _ = (∑' n, ∑' m, F (n, m)) := hFtsum
        _ ≤ (∑' n, w n) :=
          Summable.tsum_le_tsum hrowLe hrowTsumSummable hw
        _ = ε / 2 := hwsum
        _ < ε := by linarith
    let L : ℕ → ℝ := fun k => l (Nat.pairEquiv.symm k).1 (Nat.pairEquiv.symm k).2
    let R : ℕ → ℝ := fun k => r (Nat.pairEquiv.symm k).1 (Nat.pairEquiv.symm k).2
    have hltFlat (k : ℕ) : L k < R k := by
      simpa [L, R] using hlt (Nat.pairEquiv.symm k).1 (Nat.pairEquiv.symm k).2
    have hcoverUnion : (⋃ n, E n) ⊆ ⋃ k, Ioo (L k) (R k) := by
      intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hxn⟩
      rcases Set.mem_iUnion.mp (hcover n hxn) with ⟨m, hxm⟩
      refine Set.mem_iUnion.mpr ⟨Nat.pairEquiv (n, m), ?_⟩
      simpa [L, R] using hxm
    refine ⟨L, R, hltFlat, ?_, hcoverUnion, ?_⟩
    · simpa [L, R, F] using hflatSummable
    · simpa [L, R, F] using hflatBound

/-- A set covered by finite interval families of arbitrarily small total length is null.
The countable cover is completed with a positive geometric tail. -/
theorem NullSetOnInterval.of_finite_interval_covers {a b : ℝ} {E : Set ℝ}
    (hE : E ⊆ Icc a b)
    (hfinite : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∃ l r : ℕ → ℝ,
      (∀ k, k < N → l k < r k) ∧
      (∀ x ∈ E, ∃ k, k < N ∧ l k < x ∧ x < r k) ∧
      (∑ k ∈ Finset.range N, (r k - l k)) < ε) :
    NullSetOnInterval a b E := by
  classical
  refine ⟨hE, ?_⟩
  intro ε hε
  let δ : ℝ := ε / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, l, r, hlt, hcover, hsum⟩ := hfinite (ε / 2) (by linarith)
  let L : ℕ → ℝ := fun k => if k < N then l k else a
  let R : ℕ → ℝ := fun k =>
    if k < N then r k else a + δ * (1 / 2 : ℝ) ^ (k - N)
  let d : ℕ → ℝ := fun k => R k - L k
  have hgeom : Summable (fun n : ℕ => δ * (1 / 2 : ℝ) ^ n) :=
    summable_geometric_two.mul_left δ
  have hshift : Summable (fun n : ℕ => d (n + N)) := by
    simpa [d, L, R, Nat.add_sub_cancel_right] using hgeom
  have hd : Summable d := (summable_nat_add_iff (f := d) N).mp hshift
  have hlt' (k : ℕ) : L k < R k := by
    by_cases hk : k < N
    · simpa [L, R, hk] using hlt k hk
    · simp only [L, R, if_neg hk]
      have hpow : 0 < (1 / 2 : ℝ) ^ (k - N) := pow_pos (by norm_num) _
      exact lt_add_of_pos_right a (mul_pos hδ hpow)
  have hcover' : E ⊆ ⋃ k, Ioo (L k) (R k) := by
    intro x hx
    rcases hcover x hx with ⟨k, hk, hleft, hright⟩
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    simpa [L, R, hk] using And.intro hleft hright
  have hprefix :
      (∑ k ∈ Finset.range N, d k) = ∑ k ∈ Finset.range N, (r k - l k) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [d, L, R, Finset.mem_range.mp hk]
  have htail : (∑' n : ℕ, d (n + N)) = δ * 2 := by
    have heq : (fun n : ℕ => d (n + N)) = fun n => δ * (1 / 2 : ℝ) ^ n := by
      funext n
      simp [d, L, R, Nat.add_sub_cancel_right]
    calc
      (∑' n : ℕ, d (n + N)) = δ * (∑' n : ℕ, (1 / 2 : ℝ) ^ n) := by
        rw [heq, tsum_mul_left]
      _ = δ * 2 := by rw [tsum_geometric_two]
  have htotal :
      (∑' k : ℕ, d k) = (∑ k ∈ Finset.range N, (r k - l k)) + δ * 2 := by
    calc
      (∑' k : ℕ, d k) =
          (∑ k ∈ Finset.range N, d k) + (∑' n : ℕ, d (n + N)) :=
        (hd.sum_add_tsum_nat_add N).symm
      _ = (∑ k ∈ Finset.range N, (r k - l k)) + δ * 2 := by rw [hprefix, htail]
  have hsum' : (∑' k : ℕ, d k) < ε := by
    rw [htotal]
    have htailbound : δ * 2 = ε / 4 := by dsimp [δ]; ring
    rw [htailbound]
    linarith
  refine ⟨L, R, hlt', ?_, hcover', ?_⟩
  · simpa [d] using hd
  · simpa [d] using hsum'

/-- The oscillation of `f` on a set is its supremum minus its infimum there. -/
noncomputable def oscillationOn (f : ℝ → ℝ) (s : Set ℝ) : ℝ :=
  sSup (f '' s) - sInf (f '' s)

/-- The oscillation of a function at a point of `[a,b]`, computed on relative
open balls. -/
@[book_ref "ra-u04-def-null"]
noncomputable def oscillationAt (f : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  sInf {y : ℝ | ∃ r : ℝ, 0 < r ∧ y = oscillationOn f (Metric.ball x r ∩ Icc a b)}

theorem oscillationOn_value_bounds {a b : ℝ} (f : ℝ → ℝ)
    (hf : BoundedOnInterval f a b) (s : Set ℝ) (hs : s ⊆ Icc a b)
    {x : ℝ} (hx : x ∈ s) :
    sInf (f '' s) ≤ f x ∧ f x ≤ sSup (f '' s) := by
  classical
  rcases hf with ⟨M, hM, hbound⟩
  have hbelow : BddBelow (f '' s) := by
    refine ⟨-M, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact (abs_le.mp (hbound z (hs hz))).1
  have habove : BddAbove (f '' s) := by
    refine ⟨M, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact (abs_le.mp (hbound z (hs hz))).2
  have hmem : f x ∈ f '' s := ⟨x, hx, rfl⟩
  exact ⟨csInf_le hbelow hmem, le_csSup habove hmem⟩

theorem oscillationOn_value_diff_le {a b : ℝ} (f : ℝ → ℝ)
    (hf : BoundedOnInterval f a b) (s : Set ℝ) (hs : s ⊆ Icc a b)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    f x - f y ≤ oscillationOn f s := by
  have hfx := oscillationOn_value_bounds f hf s hs hx
  have hfy := oscillationOn_value_bounds f hf s hs hy
  dsimp [oscillationOn]
  linarith

theorem oscillationOn_nonneg {a b : ℝ} (f : ℝ → ℝ)
    (hf : BoundedOnInterval f a b) (s : Set ℝ) (hs : s ⊆ Icc a b)
    (hne : s.Nonempty) : 0 ≤ oscillationOn f s := by
  rcases hne with ⟨x, hx⟩
  have hvalue := oscillationOn_value_bounds f hf s hs hx
  exact sub_nonneg.mpr (hvalue.1.trans hvalue.2)

theorem oscillationOn_subset_le {a b : ℝ} (f : ℝ → ℝ)
    (hf : BoundedOnInterval f a b) {s t : Set ℝ}
    (hs : s ⊆ Icc a b) (ht : t ⊆ Icc a b) (hsne : s.Nonempty)
    (hst : s ⊆ t) : oscillationOn f s ≤ oscillationOn f t := by
  classical
  have himage : (f '' s).Nonempty := by
    rcases hsne with ⟨x, hx⟩
    exact ⟨f x, ⟨x, hx, rfl⟩⟩
  have hsup : sSup (f '' s) ≤ sSup (f '' t) := by
    apply csSup_le himage
    rintro y ⟨x, hx, rfl⟩
    exact (oscillationOn_value_bounds f hf t ht (hst hx)).2
  have hinf : sInf (f '' t) ≤ sInf (f '' s) := by
    apply le_csInf himage
    rintro y ⟨x, hx, rfl⟩
    exact (oscillationOn_value_bounds f hf t ht (hst hx)).1
  dsimp [oscillationOn]
  linarith

theorem oscillationOn_le_of_pairwise {f : ℝ → ℝ} (s : Set ℝ) (η : ℝ)
    (hne : s.Nonempty) (hpair : ∀ x ∈ s, ∀ y ∈ s, f x - f y ≤ η) :
    oscillationOn f s ≤ η := by
  classical
  have himage : (f '' s).Nonempty := by
    rcases hne with ⟨x, hx⟩
    exact ⟨f x, ⟨x, hx, rfl⟩⟩
  unfold oscillationOn
  apply sSup_sub_sInf_le_of_pairwise himage
  intro u hu v hv
  rcases hu with ⟨x, hx, rfl⟩
  rcases hv with ⟨y, hy, rfl⟩
  exact hpair x hx y hy

theorem oscillationAt_values_nonempty {a b : ℝ} (f : ℝ → ℝ) (x : ℝ) :
    {y : ℝ | ∃ r : ℝ, 0 < r ∧
      y = oscillationOn f (Metric.ball x r ∩ Icc a b)}.Nonempty := by
  refine ⟨oscillationOn f (Metric.ball x 1 ∩ Icc a b), ?_⟩
  exact ⟨1, by norm_num, rfl⟩

theorem oscillationAt_values_bddBelow {a b : ℝ} (f : ℝ → ℝ)
    (hf : BoundedOnInterval f a b) {x : ℝ} (hx : x ∈ Icc a b) :
    BddBelow {y : ℝ | ∃ r : ℝ, 0 < r ∧
      y = oscillationOn f (Metric.ball x r ∩ Icc a b)} := by
  refine ⟨0, ?_⟩
  intro y hy
  rcases hy with ⟨r, hr, rfl⟩
  apply oscillationOn_nonneg f hf (Metric.ball x r ∩ Icc a b) Set.inter_subset_right
  exact ⟨x, ⟨Metric.mem_ball_self hr, hx⟩⟩

theorem oscillationAt_nonneg {a b : ℝ} (f : ℝ → ℝ)
    (hf : BoundedOnInterval f a b) {x : ℝ} (hx : x ∈ Icc a b) :
    0 ≤ oscillationAt f a b x := by
  classical
  have hA :
      {y : ℝ | ∃ r : ℝ, 0 < r ∧
        y = oscillationOn f (Metric.ball x r ∩ Icc a b)}.Nonempty := by
    refine ⟨oscillationOn f (Metric.ball x 1 ∩ Icc a b), ?_⟩
    exact ⟨1, by norm_num, rfl⟩
  unfold oscillationAt
  apply le_csInf hA
  intro y hy
  rcases hy with ⟨r, hr, rfl⟩
  apply oscillationOn_nonneg f hf (Metric.ball x r ∩ Icc a b) Set.inter_subset_right
  refine ⟨x, ⟨Metric.mem_ball_self hr, hx⟩⟩

/-- A local ball contained in a set bounds the oscillation at its center by the
oscillation on that larger set. -/
theorem oscillationAt_le_oscillationOn_of_ball_subset {a b : ℝ} (f : ℝ → ℝ)
    (hf : BoundedOnInterval f a b) {x : ℝ} (hx : x ∈ Icc a b)
    {r : ℝ} (hr : 0 < r) (s : Set ℝ) (hs : s ⊆ Icc a b)
    (hsubset : Metric.ball x r ∩ Icc a b ⊆ s) :
    oscillationAt f a b x ≤ oscillationOn f s := by
  have hlocal : oscillationAt f a b x ≤
      oscillationOn f (Metric.ball x r ∩ Icc a b) := by
    unfold oscillationAt
    exact csInf_le (oscillationAt_values_bddBelow f hf hx) ⟨r, hr, rfl⟩
  have hsne : (Metric.ball x r ∩ Icc a b).Nonempty :=
    ⟨x, ⟨Metric.mem_ball_self hr, hx⟩⟩
  have hmono := oscillationOn_subset_le f hf Set.inter_subset_right hs hsne hsubset
  exact hlocal.trans hmono

theorem oscillationAt_eq_zero_iff_continuousWithinAt {a b : ℝ}
    (f : ℝ → ℝ) (hf : BoundedOnInterval f a b) {x : ℝ}
    (hx : x ∈ Icc a b) :
    oscillationAt f a b x = 0 ↔ ContinuousWithinAt f (Icc a b) x := by
  classical
  have hA :
      {y : ℝ | ∃ r : ℝ, 0 < r ∧
        y = oscillationOn f (Metric.ball x r ∩ Icc a b)}.Nonempty := by
    refine ⟨oscillationOn f (Metric.ball x 1 ∩ Icc a b), ?_⟩
    exact ⟨1, by norm_num, rfl⟩
  have hAbdd :
      BddBelow {y : ℝ | ∃ r : ℝ, 0 < r ∧
        y = oscillationOn f (Metric.ball x r ∩ Icc a b)} := by
    refine ⟨0, ?_⟩
    intro y hy
    rcases hy with ⟨r, hr, rfl⟩
    apply oscillationOn_nonneg f hf (Metric.ball x r ∩ Icc a b) Set.inter_subset_right
    exact ⟨x, ⟨Metric.mem_ball_self hr, hx⟩⟩
  constructor
  · intro hzero
    apply (Metric.continuousWithinAt_iff).2
    intro ε hε
    have hcut : oscillationAt f a b x < ε := by
      rw [hzero]
      exact hε
    obtain ⟨y, hy, hyeps⟩ := exists_lt_of_csInf_lt hA hcut
    rcases hy with ⟨r, hr, rfl⟩
    refine ⟨r, hr, ?_⟩
    intro y hyIcc hdist
    have hxmem : x ∈ Metric.ball x r ∩ Icc a b :=
      ⟨Metric.mem_ball_self hr, hx⟩
    have hymem : y ∈ Metric.ball x r ∩ Icc a b := ⟨hdist, hyIcc⟩
    have hxy := oscillationOn_value_diff_le f hf _ Set.inter_subset_right hxmem hymem
    have hyx := oscillationOn_value_diff_le f hf _ Set.inter_subset_right hymem hxmem
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hxy, hyeps], by linarith [hyx, hyeps]⟩
  · intro hcontinuous
    have hnonneg := oscillationAt_nonneg f hf hx
    apply le_antisymm
    · by_contra hnot
      have hpos : 0 < oscillationAt f a b x := lt_of_not_ge hnot
      let η : ℝ := oscillationAt f a b x / 4
      have hη : 0 < η := by dsimp [η]; positivity
      obtain ⟨r, hr, hclose⟩ :=
        (Metric.continuousWithinAt_iff.mp hcontinuous) η hη
      let s : Set ℝ := Metric.ball x r ∩ Icc a b
      have hsne : s.Nonempty := ⟨x, ⟨Metric.mem_ball_self hr, hx⟩⟩
      have hoscS : oscillationOn f s ≤ 2 * η := by
        apply oscillationOn_le_of_pairwise s (2 * η) hsne
        intro y hy z hz
        have hfy : |f y - f x| < η := by
          simpa only [Real.dist_eq] using hclose hy.2 hy.1
        have hfz : |f z - f x| < η := by
          simpa only [Real.dist_eq] using hclose hz.2 hz.1
        have hfy_bounds := abs_lt.mp hfy
        have hfz_bounds := abs_lt.mp hfz
        have hdiff : f y - f z < 2 * η := by linarith
        exact le_of_lt hdiff
      have hoscAt_le : oscillationAt f a b x ≤ oscillationOn f s := by
        unfold oscillationAt
        exact csInf_le hAbdd ⟨r, hr, rfl⟩
      dsimp [η] at hoscS
      nlinarith [hoscAt_le, hoscS]
    · exact hnonneg

/-- The relative discontinuity set on a closed interval. -/
def discontinuitySetOnInterval (f : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {x | x ∈ Icc a b ∧ ¬ContinuousWithinAt f (Icc a b) x}

theorem discontinuitySetOnInterval_eq_pos_oscillationAt {a b : ℝ}
    (f : ℝ → ℝ) (hf : BoundedOnInterval f a b) :
    discontinuitySetOnInterval f a b =
      {x | x ∈ Icc a b ∧ 0 < oscillationAt f a b x} := by
  ext x
  simp only [discontinuitySetOnInterval, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hx, hnot⟩
    have hne : oscillationAt f a b x ≠ 0 := by
      intro hzero
      exact hnot ((oscillationAt_eq_zero_iff_continuousWithinAt f hf hx).1 hzero)
    exact ⟨hx, lt_of_le_of_ne (oscillationAt_nonneg f hf hx) (Ne.symm hne)⟩
  · rintro ⟨hx, hpos⟩
    refine ⟨hx, ?_⟩
    intro hcontinuous
    have hzero :=
      (oscillationAt_eq_zero_iff_continuousWithinAt f hf hx).2 hcontinuous
    linarith

/-- Points whose relative oscillation is at least `η`. -/
def oscillationLevelSetOnInterval (f : ℝ → ℝ) (a b η : ℝ) : Set ℝ :=
  {x | x ∈ Icc a b ∧ η ≤ oscillationAt f a b x}

theorem isClosed_oscillationLevelSetOnInterval {a b : ℝ} (f : ℝ → ℝ)
    (hf : BoundedOnInterval f a b) (η : ℝ) :
    IsClosed (oscillationLevelSetOnInterval f a b η) := by
  rw [← isOpen_compl_iff]
  apply Metric.isOpen_iff.mpr
  intro x hx
  change x ∉ oscillationLevelSetOnInterval f a b η at hx
  by_cases hxIcc : x ∈ Icc a b
  · have hosc : oscillationAt f a b x < η := lt_of_not_ge (by
      intro hle
      exact hx ⟨hxIcc, hle⟩)
    obtain ⟨y, hy, hyle⟩ :=
      exists_lt_of_csInf_lt (oscillationAt_values_nonempty f x) hosc
    rcases hy with ⟨r, hr, rfl⟩
    let δ : ℝ := r / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    refine ⟨δ, hδ, ?_⟩
    intro y hyball hylevel
    rcases hylevel with ⟨hyIcc, hηle⟩
    let small : Set ℝ := Metric.ball y δ ∩ Icc a b
    let large : Set ℝ := Metric.ball x r ∩ Icc a b
    have hsmall : small ⊆ large := by
      intro z hz
      constructor
      · change dist z x < r
        calc
          dist z x ≤ dist z y + dist y x := dist_triangle z y x
          _ < δ + δ := add_lt_add hz.1 hyball
          _ = r := by dsimp [δ]; ring
      · exact hz.2
    have hsmallne : small.Nonempty :=
      ⟨y, ⟨Metric.mem_ball_self hδ, hyIcc⟩⟩
    have hoscSmall :=
      oscillationOn_subset_le f hf Set.inter_subset_right Set.inter_subset_right hsmallne hsmall
    have hoscAtY : oscillationAt f a b y ≤ oscillationOn f small := by
      unfold oscillationAt
      exact csInf_le (oscillationAt_values_bddBelow f hf hyIcc) ⟨δ, hδ, rfl⟩
    have hoscAtY_lt : oscillationAt f a b y < η := by
      exact lt_of_le_of_lt (hoscAtY.trans hoscSmall) hyle
    exact (not_lt_of_ge hηle hoscAtY_lt)
  · have hIopen : IsOpen ((Icc a b)ᶜ) := isClosed_Icc.isOpen_compl
    obtain ⟨r, hr, hball⟩ := (Metric.isOpen_iff.mp hIopen) x hxIcc
    refine ⟨r, hr, ?_⟩
    intro y hy hylevel
    exact hball hy hylevel.1

/-- For a bounded Darboux-integrable function, every positive oscillation level is
null: a small Darboux gap bounds the total widths of the cells meeting the level. -/
theorem oscillationLevelSetOnInterval_null_of_riemannIntegrable {a b : ℝ}
    (f : ℝ → ℝ) (hfi : RiemannIntegrable f a b) {η : ℝ} (hη : 0 < η) :
    NullSetOnInterval a b (oscillationLevelSetOnInterval f a b η) := by
  classical
  have hab := hfi.1
  have hf := hfi.2.1
  apply NullSetOnInterval.of_finite_interval_covers
  · intro x hx
    exact hx.1
  · intro ε hε
    obtain ⟨P, hgap⟩ := (darbouxCriterion hab f hf).1 hfi (η * ε / 4) (by positivity)
    let ω : Fin P.n → ℝ := fun i => oscillationOn f (P.cell i)
    let w : Fin P.n → ℝ := fun i => P.point i.succ - P.point i.castSucc
    let bad : Finset (Fin P.n) := Finset.univ.filter (fun i => η ≤ ω i)
    let N : ℕ := P.n + 1 + P.n
    let δ : ℝ := ε / (16 * ((P.n : ℝ) + 1))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hcellSubset (i : Fin P.n) : P.cell i ⊆ Icc a b := by
      intro y hy
      change P.point i.castSucc ≤ y ∧ y ≤ P.point i.succ at hy
      exact ⟨le_trans (P.point_mem_Icc i.castSucc).1 hy.1,
        le_trans hy.2 (P.point_mem_Icc i.succ).2⟩
    have hleftMem (i : Fin P.n) : P.point i.castSucc ∈ P.cell i := by
      change P.point i.castSucc ≤ P.point i.castSucc ∧
        P.point i.castSucc ≤ P.point i.succ
      exact ⟨le_rfl, (P.strict i.castSucc_lt_succ).le⟩
    have hωnonneg (i : Fin P.n) : 0 ≤ ω i :=
      oscillationOn_nonneg f hf (P.cell i) (hcellSubset i)
        ⟨P.point i.castSucc, hleftMem i⟩
    have hw_nonneg (i : Fin P.n) : 0 ≤ w i := by
      dsimp [w]
      exact sub_nonneg.mpr (P.strict i.castSucc_lt_succ).le
    have hgapEq : upperDarbouxSum f P - lowerDarbouxSum f P =
        ∑ i : Fin P.n, ω i * w i := by
      simpa [ω, w, oscillationOn] using darbouGap_eq_sum_cell_oscillation P f
    have hbadBound : η * (∑ i ∈ bad, w i) ≤
        upperDarbouxSum f P - lowerDarbouxSum f P := by
      calc
        η * (∑ i ∈ bad, w i) = ∑ i ∈ bad, η * w i := by rw [Finset.mul_sum]
        _ ≤ ∑ i ∈ bad, ω i * w i := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hi).2 (hw_nonneg i)
        _ ≤ ∑ i : Fin P.n, ω i * w i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi
            exact Finset.mem_univ i
          · intro i hi hnot
            exact mul_nonneg (hωnonneg i) (hw_nonneg i)
        _ = upperDarbouxSum f P - lowerDarbouxSum f P := hgapEq.symm
    have hbadWidth : (∑ i ∈ bad, w i) < ε / 4 := by
      apply lt_of_mul_lt_mul_left _ (le_of_lt hη)
      calc
        η * (∑ i ∈ bad, w i) ≤ upperDarbouxSum f P - lowerDarbouxSum f P := hbadBound
        _ < η * (ε / 4) := by
          calc
            upperDarbouxSum f P - lowerDarbouxSum f P < η * ε / 4 := hgap
            _ = η * (ε / 4) := by ring
    let l : ℕ → ℝ := fun k =>
      if hk : k ≤ P.n then P.point ⟨k, by omega⟩ - δ
      else if hk' : k < P.n + 1 + P.n then
        let i : Fin P.n := ⟨k - (P.n + 1), by omega⟩
        if i ∈ bad then P.point i.castSucc - δ else a
      else a
    let r : ℕ → ℝ := fun k =>
      if hk : k ≤ P.n then P.point ⟨k, by omega⟩ + δ
      else if hk' : k < P.n + 1 + P.n then
        let i : Fin P.n := ⟨k - (P.n + 1), by omega⟩
        if i ∈ bad then P.point i.succ + δ else a + δ
      else a + δ
    have hstrict (k : ℕ) (hk : k < N) : l k < r k := by
      by_cases hgrid : k ≤ P.n
      · simp [l, r, hgrid]
        linarith
      · have hcell : k < P.n + 1 + P.n := by dsimp [N] at hk; omega
        let i : Fin P.n := ⟨k - (P.n + 1), by omega⟩
        have hi' : (⟨k - (P.n + 1), by omega⟩ : Fin P.n) = i := by
          apply Fin.ext
          rfl
        have hleftPt : P.point (⟨k - (P.n + 1), by omega⟩ : Fin (P.n + 1)) =
            P.point i.castSucc := by
          exact congrArg P.point (Fin.ext rfl)
        have hrightPt : P.point (⟨k - (P.n + 1) + 1, by omega⟩ : Fin (P.n + 1)) =
            P.point i.succ := by
          exact congrArg P.point (Fin.ext (by simp [i]))
        by_cases hbi : i ∈ bad
        · simp [l, r, hgrid, hcell, hi', hbi]
          have hiwidth := P.strict i.castSucc_lt_succ
          linarith [hleftPt, hrightPt, hδ]
        · simp [l, r, hgrid, hcell, hi', hbi]
          exact hδ
    have hcover (x : ℝ) (hx : x ∈ oscillationLevelSetOnInterval f a b η) :
        ∃ k, k < N ∧ l k < x ∧ x < r k := by
      change x ∈ Icc a b ∧ η ≤ oscillationAt f a b x at hx
      rcases hx with ⟨hxIcc, hηx⟩
      by_cases hxgrid : x ∈ P.endpoints
      · have hxset : x ∈ (P.endpoints : Set ℝ) := by simpa using hxgrid
        have hxrange : x ∈ Set.range P.point := by
          rw [P.endpoints_coe] at hxset
          exact hxset
        rcases Set.mem_range.mp hxrange with ⟨j, hj⟩
        let k : ℕ := j.val
        have hk : k < N := by dsimp [k, N]; omega
        have hgrid : k ≤ P.n := by dsimp [k]; omega
        have hj' : (⟨k, by omega⟩ : Fin (P.n + 1)) = j := by
          apply Fin.ext
          rfl
        have hleft : P.point j - δ < x := by rw [hj]; linarith
        have hright : x < P.point j + δ := by rw [hj]; linarith
        refine ⟨k, hk, ?_, ?_⟩
        · simpa [l, k, hgrid, hj'] using hleft
        · simpa [r, k, hgrid, hj'] using hright
      · have hxne : x ≠ b := by
          intro hxb
          have hxset : x ∈ (P.endpoints : Set ℝ) := by
            rw [P.endpoints_coe]
            exact ⟨Fin.last P.n, P.right.trans hxb.symm⟩
          exact hxgrid (by simpa using hxset)
        have hxb : x < b := lt_of_le_of_ne hxIcc.2 hxne
        obtain ⟨i, hcell, hxright⟩ := P.exists_cell_covering_point hxIcc hxb
        have hxleftne : x ≠ P.point i.castSucc := by
          intro hleft
          have hxset : x ∈ (P.endpoints : Set ℝ) := by
            rw [P.endpoints_coe]
            exact ⟨i.castSucc, hleft.symm⟩
          exact hxgrid (by simpa using hxset)
        have hxleft : P.point i.castSucc < x :=
          lt_of_le_of_ne hcell.1 hxleftne.symm
        let ρ : ℝ := min (x - P.point i.castSucc) (P.point i.succ - x) / 2
        have hρ : 0 < ρ := by dsimp [ρ]; positivity
        have hρleft : ρ ≤ x - P.point i.castSucc := by
          dsimp [ρ]
          nlinarith [min_le_left (x - P.point i.castSucc) (P.point i.succ - x)]
        have hρright : ρ ≤ P.point i.succ - x := by
          dsimp [ρ]
          nlinarith [min_le_right (x - P.point i.castSucc) (P.point i.succ - x)]
        have hballsub : Metric.ball x ρ ∩ Icc a b ⊆ P.cell i := by
          intro y hy
          change dist y x < ρ ∧ y ∈ Icc a b at hy
          have hyabs : |y - x| < ρ := by simpa [Real.dist_eq] using hy.1
          have hyabs' := abs_lt.mp hyabs
          change P.point i.castSucc ≤ y ∧ y ≤ P.point i.succ
          constructor <;> linarith
        have hbad : i ∈ bad := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          have hosc := oscillationAt_le_oscillationOn_of_ball_subset f hf hxIcc
            hρ (P.cell i) (hcellSubset i) hballsub
          exact hηx.trans (by simpa [ω] using hosc)
        let k : ℕ := P.n + 1 + i.val
        have hk : k < N := by dsimp [k, N]; omega
        have hnotgrid : ¬ k ≤ P.n := by dsimp [k]; omega
        have hcellbound : k < P.n + 1 + P.n := by dsimp [k]; omega
        have hidx : (⟨k - (P.n + 1), by omega⟩ : Fin P.n) = i := by
          apply Fin.ext
          dsimp [k]
          omega
        have hidx' : (⟨i.val, by omega⟩ : Fin P.n) = i := by
          apply Fin.ext
          rfl
        have hleftPt : P.point (⟨i.val, by omega⟩ : Fin (P.n + 1)) =
            P.point i.castSucc := by
          exact congrArg P.point (Fin.ext rfl)
        have hrightPt : P.point (⟨i.val + 1, by omega⟩ : Fin (P.n + 1)) =
            P.point i.succ := by
          exact congrArg P.point (Fin.ext (by simp))
        refine ⟨k, hk, ?_, ?_⟩
        · simp [l, k, hnotgrid, hcellbound, hidx, hidx', hbad, hleftPt, hrightPt]
          linarith
        · simp [r, k, hnotgrid, hcellbound, hidx, hidx', hbad, hleftPt, hrightPt]
          linarith
    let cellLength : Fin P.n → ℝ := fun i =>
      if i ∈ bad then w i + 2 * δ else δ
    have hendpointLength (j : Fin (P.n + 1)) :
        r j.val - l j.val = 2 * δ := by
      have hj : j.val ≤ P.n := by omega
      have hj' : (⟨j.val, by omega⟩ : Fin (P.n + 1)) = j := by
        apply Fin.ext
        rfl
      simp [l, r, hj, hj']
      <;> ring
    have hcellLength (i : Fin P.n) :
        r (P.n + 1 + i.val) - l (P.n + 1 + i.val) = cellLength i := by
      let k : ℕ := P.n + 1 + i.val
      have hk0 : ¬ k ≤ P.n := by dsimp [k]; omega
      have hk1 : k < P.n + 1 + P.n := by dsimp [k]; omega
      have hi' : (⟨k - (P.n + 1), by omega⟩ : Fin P.n) = i := by
        apply Fin.ext
        dsimp [k]
        omega
      have hleftPt : P.point (⟨i.val, by omega⟩ : Fin (P.n + 1)) =
          P.point i.castSucc := by
        exact congrArg P.point (Fin.ext rfl)
      have hrightPt : P.point (⟨i.val + 1, by omega⟩ : Fin (P.n + 1)) =
          P.point i.succ := by
        exact congrArg P.point (Fin.ext (by simp))
      by_cases hbi : i ∈ bad
      · simp [l, r, cellLength, k, hk0, hk1, hi', hbi, hleftPt, hrightPt] <;> ring
      · simp [l, r, cellLength, k, hk0, hk1, hi', hbi, hleftPt, hrightPt] <;> ring
    have hendpointSum :
        (∑ k ∈ Finset.range (P.n + 1), (r k - l k)) =
          ((P.n + 1 : ℝ) * (2 * δ)) := by
      calc
        (∑ k ∈ Finset.range (P.n + 1), (r k - l k)) =
            ∑ j : Fin (P.n + 1), (r j.val - l j.val) :=
          (Fin.sum_univ_eq_sum_range (fun k => r k - l k) (P.n + 1)).symm
        _ = ∑ j : Fin (P.n + 1), (2 * δ) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hendpointLength j
        _ = (P.n + 1 : ℝ) * (2 * δ) := by simp
    have hcellSum :
        (∑ k ∈ Finset.range P.n,
          (r (P.n + 1 + k) - l (P.n + 1 + k))) =
            ∑ i : Fin P.n, cellLength i := by
      calc
        (∑ k ∈ Finset.range P.n,
          (r (P.n + 1 + k) - l (P.n + 1 + k))) =
            ∑ i : Fin P.n,
              (r (P.n + 1 + i.val) - l (P.n + 1 + i.val)) :=
          (Fin.sum_univ_eq_sum_range
            (fun k => r (P.n + 1 + k) - l (P.n + 1 + k)) P.n).symm
        _ = ∑ i : Fin P.n, cellLength i := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hcellLength i
    have hbadSum : (∑ i : Fin P.n, if i ∈ bad then w i else 0) =
        ∑ i ∈ bad, w i := by
      simp [bad, Finset.sum_filter]
    have hcellLengthBound :
        (∑ i : Fin P.n, cellLength i) ≤
          (∑ i ∈ bad, w i) + (3 * δ) * (P.n : ℝ) := by
      calc
        (∑ i : Fin P.n, cellLength i) ≤
            ∑ i : Fin P.n, ((if i ∈ bad then w i else 0) + 3 * δ) := by
          apply Finset.sum_le_sum
          intro i hi
          by_cases hbi : i ∈ bad <;> simp [cellLength, hbi] <;> linarith
        _ = (∑ i : Fin P.n, if i ∈ bad then w i else 0) +
              (3 * δ) * (P.n : ℝ) := by
          rw [Finset.sum_add_distrib]
          simp
          ring
        _ = (∑ i ∈ bad, w i) + (3 * δ) * (P.n : ℝ) := by rw [hbadSum]
    have hsumSplit :
        (∑ k ∈ Finset.range N, (r k - l k)) =
          (∑ k ∈ Finset.range (P.n + 1), (r k - l k)) +
            ∑ k ∈ Finset.range P.n,
              (r (P.n + 1 + k) - l (P.n + 1 + k)) := by
      simpa [N] using
        (Finset.sum_range_add (fun k => r k - l k) (P.n + 1) P.n)
    have hlengthBound :
        (∑ k ∈ Finset.range N, (r k - l k)) ≤
          (∑ i ∈ bad, w i) + (3 * δ) * (P.n : ℝ) +
            (2 * δ) * ((P.n + 1 : ℕ) : ℝ) := by
      rw [hsumSplit, hendpointSum, hcellSum]
      calc
        (P.n + 1 : ℝ) * (2 * δ) + ∑ i : Fin P.n, cellLength i =
            (∑ i : Fin P.n, cellLength i) + (P.n + 1 : ℝ) * (2 * δ) := by ring
        _ ≤ ((∑ i ∈ bad, w i) + (3 * δ) * (P.n : ℝ)) +
              (P.n + 1 : ℝ) * (2 * δ) :=
          add_le_add_left hcellLengthBound ((P.n + 1 : ℝ) * (2 * δ))
        _ = (∑ i ∈ bad, w i) + (3 * δ) * (P.n : ℝ) +
              (2 * δ) * ((P.n + 1 : ℕ) : ℝ) := by push_cast; ring
    have hcost : (3 * δ) * (P.n : ℝ) +
        (2 * δ) * ((P.n + 1 : ℕ) : ℝ) < ε / 2 := by
      have hden : 0 < 16 * ((P.n : ℝ) + 1) := by positivity
      have hcoef : (5 * (P.n : ℝ) + 2) / (16 * ((P.n : ℝ) + 1)) < 1 / 2 := by
        apply (div_lt_iff₀ hden).2
        have hn : 0 ≤ (P.n : ℝ) := by positivity
        nlinarith [hn]
      calc
        (3 * δ) * (P.n : ℝ) + (2 * δ) * ((P.n + 1 : ℕ) : ℝ) =
            ε * ((5 * (P.n : ℝ) + 2) / (16 * ((P.n : ℝ) + 1))) := by
          dsimp [δ]
          field_simp [ne_of_gt hden]
          push_cast
          ring
        _ < ε * (1 / 2) := mul_lt_mul_of_pos_left hcoef hε
        _ = ε / 2 := by ring
    have hsum : (∑ k ∈ Finset.range N, (r k - l k)) < ε := by
      calc
        (∑ k ∈ Finset.range N, (r k - l k)) ≤
            (∑ i ∈ bad, w i) + (3 * δ) * (P.n : ℝ) +
              (2 * δ) * ((P.n + 1 : ℕ) : ℝ) := hlengthBound
        _ < ε / 4 + ε / 2 := by linarith [hbadWidth, hcost]
        _ < ε := by linarith
    exact ⟨N, l, r, hstrict, hcover, hsum⟩

/-- Integrability forces the relative discontinuity set to be interval-null. -/
theorem discontinuitySetOnInterval_null_of_riemannIntegrable {a b : ℝ}
    (f : ℝ → ℝ) (hfi : RiemannIntegrable f a b) :
    NullSetOnInterval a b (discontinuitySetOnInterval f a b) := by
  classical
  have hf := hfi.2.1
  let η : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let E : ℕ → Set ℝ := fun n => oscillationLevelSetOnInterval f a b (η n)
  have hEq : discontinuitySetOnInterval f a b = ⋃ n, E n := by
    ext x
    rw [discontinuitySetOnInterval_eq_pos_oscillationAt f hf]
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, E, oscillationLevelSetOnInterval, η]
    constructor
    · rintro ⟨hxIcc, hpos⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / oscillationAt f a b x)
      have hmul : 1 < (n : ℝ) * oscillationAt f a b x :=
        (div_lt_iff₀ hpos).mp hn
      have hnlt : (n : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_self n
      have hmul' : (n : ℝ) * oscillationAt f a b x <
          ((n : ℝ) + 1) * oscillationAt f a b x :=
        mul_lt_mul_of_pos_right hnlt hpos
      have hfrac : 1 / ((n : ℝ) + 1) < oscillationAt f a b x := by
        apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).2
        rw [mul_comm]
        exact lt_trans hmul hmul'
      exact ⟨n, hxIcc, le_of_lt hfrac⟩
    · rintro ⟨n, hxIcc, hle⟩
      have hηpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨hxIcc, lt_of_lt_of_le hηpos hle⟩
  have hlevels : ∀ n, NullSetOnInterval a b (E n) := by
    intro n
    apply oscillationLevelSetOnInterval_null_of_riemannIntegrable f hfi
    dsimp [E, η]
    positivity
  have hunion : NullSetOnInterval a b (⋃ n, E n) := NullSetOnInterval.iUnion hlevels
  rw [hEq]
  exact hunion

/-- The widths of finitely many partition cells contained in one open interval
are bounded by that interval's length. -/
theorem DarbouxPartition.sum_cell_width_le_of_cells_subset_open_interval
    {a b : ℝ} (P : DarbouxPartition a b) (s : Finset (Fin P.n))
    {l r : ℝ} (hlr : l < r)
    (hcell : ∀ i ∈ s, P.cell i ⊆ Ioo l r) :
    (∑ i ∈ s, (P.point i.succ - P.point i.castSucc)) ≤ r - l := by
  classical
  have hleft (i : Fin P.n) (hi : i ∈ s) : l < P.point i.castSucc := by
    have h := hcell i hi (a := P.point i.castSucc)
      (by
        change P.point i.castSucc ≤ P.point i.castSucc ∧
          P.point i.castSucc ≤ P.point i.succ
        exact ⟨le_rfl, (P.strict i.castSucc_lt_succ).le⟩)
    exact h.1
  have hright (i : Fin P.n) (hi : i ∈ s) : P.point i.succ < r := by
    have h := hcell i hi (a := P.point i.succ)
      (by
        change P.point i.castSucc ≤ P.point i.succ ∧
          P.point i.succ ≤ P.point i.succ
        exact ⟨(P.strict i.castSucc_lt_succ).le, le_rfl⟩)
    exact h.2
  by_cases hs : s.Nonempty
  · let iMin : Fin P.n := s.min' hs
    let iMax : Fin P.n := s.max' hs
    let lo : ℕ := iMin.val
    let hi : ℕ := iMax.val + 1
    let pointN : ℕ → ℝ := fun k =>
      if hk : k ≤ P.n then P.point ⟨k, Nat.lt_succ_of_le hk⟩ else 0
    let widthN : ℕ → ℝ := fun k => pointN (k + 1) - pointN k
    have hwidthN (i : Fin P.n) :
        widthN i.val = P.point i.succ - P.point i.castSucc := by
      simp [widthN, pointN, Nat.le_of_lt i.isLt, Fin.succ, Fin.castSucc]
      congr 1
    have hLoHi : lo ≤ hi := by
      have hminmax : iMin ≤ iMax := by
        dsimp [iMin, iMax]
        exact Finset.min'_le_max' s hs
      have hval : iMin.val ≤ iMax.val := by exact_mod_cast hminmax
      dsimp [lo, hi]
      omega
    have hImage : s.image Fin.val ⊆ Finset.Ico lo hi := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨i, his, rfl⟩
      simp only [Finset.mem_Ico]
      constructor
      · dsimp [lo]
        exact Finset.min'_le s i his
      · dsimp [hi]
        exact Nat.lt_succ_of_le (Finset.le_max' s i his)
    have hwidthNonneg : ∀ k ∈ Finset.Ico lo hi, 0 ≤ widthN k := by
      intro k hk
      have hkmax : k ≤ iMax.val := by
        have hk' := (Finset.mem_Ico.mp hk).2
        dsimp [hi] at hk'
        omega
      have hklt : k < P.n := lt_of_le_of_lt hkmax iMax.isLt
      let i : Fin P.n := ⟨k, hklt⟩
      have hEq : widthN k =
        P.point i.succ - P.point i.castSucc := by
        simpa [i] using hwidthN i
      rw [hEq]
      exact sub_nonneg.mpr (P.strict i.castSucc_lt_succ).le
    let nseg : ℕ := hi - lo
    let q : ℕ → ℝ := fun j => pointN (lo + j)
    have hshift :
        (∑ j ∈ Finset.Ico 0 nseg, widthN (j + lo)) =
          ∑ k ∈ Finset.Ico lo hi, widthN k := by
      have h := Finset.sum_Ico_add' widthN 0 nseg lo
      simpa [nseg, hi, Nat.add_comm, Nat.sub_add_cancel hLoHi] using h
    have htel :
        (∑ k ∈ Finset.Ico lo hi, widthN k) = pointN hi - pointN lo := by
      calc
        (∑ k ∈ Finset.Ico lo hi, widthN k) =
            ∑ j ∈ Finset.Ico 0 nseg, widthN (j + lo) := hshift.symm
        _ = ∑ j ∈ Finset.range nseg, (q (j + 1) - q j) := by
          rw [← Finset.range_eq_Ico]
          apply Finset.sum_congr rfl
          intro j hj
          simp [q, widthN, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        _ = ∑ i : Fin nseg, (q (i.val + 1) - q i.val) :=
          (Fin.sum_univ_eq_sum_range (fun j => q (j + 1) - q j) nseg).symm
        _ = q nseg - q 0 := by
          simpa [q, Fin.succ, Fin.castSucc] using
            fin_sum_adjacent_sub (fun i : Fin (nseg + 1) => q i.val)
        _ = pointN hi - pointN lo := by
          simp [q, nseg, Nat.add_sub_of_le hLoHi]
    have hpointMin : pointN lo = P.point iMin.castSucc := by
      have hidx :
          (⟨iMin.val, Nat.lt_succ_of_le (Nat.le_of_lt iMin.isLt)⟩ : Fin (P.n + 1)) =
            iMin.castSucc := by
        apply Fin.ext
        rfl
      simp [pointN, lo, Nat.le_of_lt iMin.isLt, hidx]
    have hpointMax : pointN hi = P.point iMax.succ := by
      have hbound : iMax.val + 1 ≤ P.n := Nat.succ_le_of_lt iMax.isLt
      have hidx :
          (⟨iMax.val + 1, Nat.lt_succ_of_le hbound⟩ : Fin (P.n + 1)) = iMax.succ := by
        apply Fin.ext
        simp
      simp [pointN, hi, hbound, hidx]
    have hleftMin : l < pointN lo := by
      rw [hpointMin]
      exact hleft iMin (Finset.min'_mem s hs)
    have hrightMax : pointN hi < r := by
      rw [hpointMax]
      exact hright iMax (Finset.max'_mem s hs)
    calc
      (∑ i ∈ s, (P.point i.succ - P.point i.castSucc)) =
          ∑ k ∈ s.image Fin.val, widthN k := by
        calc
          (∑ i ∈ s, (P.point i.succ - P.point i.castSucc)) =
              ∑ i ∈ s, widthN i.val := by
            apply Finset.sum_congr rfl
            intro i hi
            exact (hwidthN i).symm
          _ = ∑ k ∈ s.image Fin.val, widthN k :=
            (Finset.sum_image Fin.val_injective.injOn).symm
      _ ≤ ∑ k ∈ Finset.Ico lo hi, widthN k :=
        Finset.sum_le_sum_of_subset_of_nonneg hImage (by
          intro k hk hnot
          exact hwidthNonneg k hk)
      _ = pointN hi - pointN lo := htel
      _ ≤ r - l := by linarith
  · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simp [hempty]
    linarith
/-- A bounded function with an interval-null discontinuity set is Darboux-integrable.
The proof covers the closed positive-oscillation level set by finitely many short null
intervals, then uses a Lebesgue number on those intervals and low-oscillation balls. -/
theorem riemannIntegrable_of_null_discontinuitySetOnInterval {a b : ℝ}
    (f : ℝ → ℝ) (hab : a ≤ b) (hf : BoundedOnInterval f a b)
    (hDnull : NullSetOnInterval a b (discontinuitySetOnInterval f a b)) :
    RiemannIntegrable f a b := by
  classical
  by_cases habEq : a = b
  · subst b
    exact riemannIntegrable_of_bounded_degenerate f hf
  · have hablt : a < b := lt_of_le_of_ne hab habEq
    rcases hf with ⟨M₀, hM₀, hM₀bound⟩
    let M : ℝ := M₀ + 1
    have hMpos : 0 < M := by dsimp [M]; linarith
    have hbound (x : ℝ) (hx : x ∈ Icc a b) : |f x| ≤ M := by
      exact (hM₀bound x hx).trans (by dsimp [M]; linarith)
    have hbounded : BoundedOnInterval f a b := ⟨M, hMpos.le, hbound⟩
    apply (darbouxCriterion hab f hbounded).2
    intro ε hε
    let η : ℝ := ε / (2 * (b - a))
    let γ : ℝ := ε / (4 * M)
    have hη : 0 < η := by dsimp [η]; positivity
    have hγ : 0 < γ := by dsimp [γ]; positivity
    have hηlength : η * (b - a) = ε / 2 := by
      dsimp [η]
      field_simp [ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) (sub_pos.mpr hablt))]
    have hγlength : 2 * M * γ = ε / 2 := by
      dsimp [γ]
      field_simp [ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 4) hMpos)]; ring
    let E : Set ℝ := oscillationLevelSetOnInterval f a b η
    have hEclosed : IsClosed E := isClosed_oscillationLevelSetOnInterval f hbounded η
    have hEsubset : E ⊆ Icc a b := by
      intro x hx
      exact hx.1
    have hEcompact : IsCompact E :=
      IsCompact.of_isClosed_subset isCompact_Icc hEclosed hEsubset
    have hEsubsetD : E ⊆ discontinuitySetOnInterval f a b := by
      intro x hx
      change x ∈ oscillationLevelSetOnInterval f a b η at hx
      rw [discontinuitySetOnInterval_eq_pos_oscillationAt f hbounded]
      exact ⟨hx.1, lt_of_lt_of_le hη hx.2⟩
    obtain ⟨l, r, hlr, hsum, hcover, htsum⟩ := hDnull.2 γ hγ
    have hcoverE : E ⊆ ⋃ n, Ioo (l n) (r n) := by
      intro x hx
      exact hcover (hEsubsetD hx)
    obtain ⟨T, hT⟩ := hEcompact.elim_finite_subcover
      (fun n : ℕ => Ioo (l n) (r n)) (fun _ => isOpen_Ioo) hcoverE
    have hlow : ∀ x ∈ Icc a b, x ∉ E →
        ∃ ρ : ℝ, 0 < ρ ∧ oscillationOn f (Metric.ball x ρ ∩ Icc a b) < η := by
      intro x hxIcc hxE
      have hnot : ¬ η ≤ oscillationAt f a b x := by
        intro hle
        apply hxE
        exact ⟨hxIcc, hle⟩
      have hosc : oscillationAt f a b x < η := lt_of_not_ge hnot
      obtain ⟨y, hy, hyle⟩ :=
        exists_lt_of_csInf_lt (oscillationAt_values_nonempty f x) hosc
      rcases hy with ⟨ρ, hρ, rfl⟩
      exact ⟨ρ, hρ, hyle⟩
    let radius : ℝ → ℝ := fun x =>
      if hx : x ∈ Icc a b ∧ x ∉ E then Classical.choose (hlow x hx.1 hx.2) else 1
    have hradius (x : ℝ) (hxIcc : x ∈ Icc a b) (hxE : x ∉ E) :
        0 < radius x ∧ oscillationOn f (Metric.ball x (radius x) ∩ Icc a b) < η := by
      unfold radius
      rw [dite_eq_left ⟨hxIcc, hxE⟩]
      exact Classical.choose_spec (hlow x hxIcc hxE)
    let U : ℕ ⊕ ℝ → Set ℝ := fun z =>
      match z with
      | Sum.inl n => if n ∈ T then Ioo (l n) (r n) else ∅
      | Sum.inr x => if x ∈ Icc a b ∧ x ∉ E then Metric.ball x (radius x) else ∅
    have hUopen : ∀ z, IsOpen (U z) := by
      intro z
      cases z with
      | inl n =>
        dsimp [U]
        split_ifs with hn
        · exact isOpen_Ioo
        · exact isOpen_empty
      | inr x =>
        dsimp [U]
        split_ifs with hx
        · exact Metric.isOpen_ball
        · exact isOpen_empty
    have hUcover : Icc a b ⊆ ⋃ z, U z := by
      intro x hxIcc
      by_cases hxE : x ∈ E
      · rcases Set.mem_iUnion.mp (hT hxE) with ⟨n, hnCover⟩
        rcases Set.mem_iUnion.mp hnCover with ⟨hnT, hxn⟩
        refine Set.mem_iUnion.mpr ⟨Sum.inl n, ?_⟩
        simpa [U, hnT] using hxn
      · refine Set.mem_iUnion.mpr ⟨Sum.inr x, ?_⟩
        have hxball : x ∈ Metric.ball x (radius x) :=
          Metric.mem_ball_self (hradius x hxIcc hxE).1
        change x ∈ (if h : x ∈ Icc a b ∧ x ∉ E then Metric.ball x (radius x) else ∅)
        rw [dite_eq_left ⟨hxIcc, hxE⟩]
        exact hxball
    obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hUopen hUcover
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
    have hratio : 0 < (b - a) / δ := div_pos (sub_pos.mpr hablt) hδ
    have hnposReal : (0 : ℝ) < (n : ℝ) := lt_trans hratio hn
    have hnpos : 0 < n := by exact_mod_cast hnposReal
    have hscaled : b - a < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hn
    have hstep : (b - a) / (n : ℝ) < δ := by
      apply (div_lt_iff₀ (Nat.cast_pos.mpr hnpos)).2
      nlinarith [hscaled]
    let P : DarbouxPartition a b := DarbouxPartition.uniformPartition hablt n hnpos
    let cellWidth : Fin P.n → ℝ := fun i => P.point i.succ - P.point i.castSucc
    have hcellWidth (i : Fin P.n) : cellWidth i = (b - a) / (n : ℝ) := by
      exact DarbouxPartition.uniformPartition_width hablt n hnpos i
    have hcellWidthNonneg (i : Fin P.n) : 0 ≤ cellWidth i := by
      rw [hcellWidth]
      positivity
    have hcellIcc (i : Fin P.n) : P.cell i ⊆ Icc a b := by
      intro x hx
      change P.point i.castSucc ≤ x ∧ x ≤ P.point i.succ at hx
      exact ⟨(P.point_mem_Icc i.castSucc).1.trans hx.1, hx.2.trans (P.point_mem_Icc i.succ).2⟩
    have hleftCell (i : Fin P.n) : P.point i.castSucc ∈ P.cell i := by
      change P.point i.castSucc ≤ P.point i.castSucc ∧ P.point i.castSucc ≤ P.point i.succ
      exact ⟨le_rfl, (P.strict i.castSucc_lt_succ).le⟩
    have hcellSubBall (i : Fin P.n) : P.cell i ⊆ Metric.ball (P.point i.castSucc) δ := by
      intro x hx
      change P.point i.castSucc ≤ x ∧ x ≤ P.point i.succ at hx
      change dist x (P.point i.castSucc) < δ
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      calc
        x - P.point i.castSucc ≤ P.point i.succ - P.point i.castSucc := by linarith
        _ = (b - a) / (n : ℝ) := hcellWidth i
        _ < δ := hstep
    let selected : Fin P.n → ℕ ⊕ ℝ := fun i =>
      Classical.choose (hLeb (P.point i.castSucc) (P.point_mem_Icc i.castSucc))
    have hselected (i : Fin P.n) :
        Metric.ball (P.point i.castSucc) δ ⊆ U (selected i) :=
      Classical.choose_spec (hLeb (P.point i.castSucc) (P.point_mem_Icc i.castSucc))
    have hcellU (i : Fin P.n) : P.cell i ⊆ U (selected i) := by
      intro x hx
      exact hselected i (hcellSubBall i hx)
    have hselectedInT (i : Fin P.n) (m : ℕ) (hsel : selected i = Sum.inl m) : m ∈ T := by
      have hmem : P.point i.castSucc ∈ U (Sum.inl m) := by
        have htmp := hcellU i (hleftCell i)
        rw [hsel] at htmp
        exact htmp
      by_contra hnT
      simp [U, hnT] at hmem
    let isBad : Fin P.n → Prop := fun i => ∃ m, selected i = Sum.inl m
    let bad : Finset (Fin P.n) := Finset.univ.filter isBad
    let label : Fin P.n → ℕ := fun i =>
      match selected i with
      | Sum.inl m => m
      | Sum.inr _ => 0
    have hbadSpec (i : Fin P.n) (hi : i ∈ bad) : ∃ m, selected i = Sum.inl m := by
      change i ∈ Finset.univ.filter isBad at hi
      exact (Finset.mem_filter.mp hi).2
    have hlabelMap : ∀ i ∈ bad, label i ∈ T := by
      intro i hi
      rcases hbadSpec i hi with ⟨m, hsel⟩
      simpa [label, hsel] using hselectedInT i m hsel
    let fiber : ℕ → Finset (Fin P.n) := fun m => bad.filter (fun i => label i = m)
    have hbadFiber :
        (∑ m ∈ T, ∑ i ∈ fiber m, cellWidth i) = ∑ i ∈ bad, cellWidth i := by
      simpa [fiber] using
        (Finset.sum_fiberwise_of_maps_to hlabelMap (fun i => cellWidth i))
    have hgroup (m : ℕ) (hm : m ∈ T) :
        (∑ i ∈ fiber m, cellWidth i) ≤ r m - l m := by
      refine DarbouxPartition.sum_cell_width_le_of_cells_subset_open_interval P (fiber m) (hlr m) ?_
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hibad, him⟩
      rcases hbadSpec i hibad with ⟨k, hsel⟩
      have hkm : k = m := by simpa [label, hsel] using him
      subst k
      intro x hx
      have hxu : x ∈ U (Sum.inl m) := by
        have htmp := hcellU i hx
        rw [hsel] at htmp
        exact htmp
      simpa [U, hm] using hxu
    have hbadWidthBound :
        (∑ i ∈ bad, cellWidth i) ≤ ∑ m ∈ T, (r m - l m) := by
      calc
        (∑ i ∈ bad, cellWidth i) = ∑ m ∈ T, ∑ i ∈ fiber m, cellWidth i := hbadFiber.symm
        _ ≤ ∑ m ∈ T, (r m - l m) := by
          apply Finset.sum_le_sum
          intro m hm
          exact hgroup m hm
    have hfiniteLength : (∑ m ∈ T, (r m - l m)) < γ := by
      calc
        (∑ m ∈ T, (r m - l m)) ≤ ∑' m, (r m - l m) :=
          hsum.sum_le_tsum T (fun m hm => (sub_nonneg.mpr (hlr m).le))
        _ < γ := htsum
    have hbadWidthLt : (∑ i ∈ bad, cellWidth i) < γ :=
      lt_of_le_of_lt hbadWidthBound hfiniteLength
    have hoscBad (i : Fin P.n) : oscillationOn f (P.cell i) ≤ 2 * M := by
      refine oscillationOn_le_of_pairwise (f := f) (P.cell i) (2 * M) ?_ ?_
      · exact ⟨P.point i.castSucc, hleftCell i⟩
      · intro x hx y hy
        have hxBound := hbound x (hcellIcc i hx)
        have hyBound := hbound y (hcellIcc i hy)
        have hxBounds := abs_le.mp hxBound
        have hyBounds := abs_le.mp hyBound
        linarith
    have hgoodOsc (i : Fin P.n) (hi : i ∉ bad) : oscillationOn f (P.cell i) < η := by
      have hnot : ¬ isBad i := by
        intro h
        apply hi
        change i ∈ Finset.univ.filter isBad
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
      obtain ⟨x, hsel⟩ : ∃ x : ℝ, selected i = Sum.inr x := by
        cases h : selected i with
        | inl m => exact (hnot ⟨m, h⟩).elim
        | inr x => exact ⟨x, rfl⟩
      have hxGood : x ∈ Icc a b ∧ x ∉ E := by
        by_contra hxnot
        have hleftmem := hcellU i (hleftCell i)
        rw [hsel] at hleftmem
        have hempty : U (Sum.inr x) = ∅ := by
          change (if h : x ∈ Icc a b ∧ x ∉ E then Metric.ball x (radius x) else ∅) = ∅
          by_cases hcond : x ∈ Icc a b ∧ x ∉ E
          · exact (hxnot hcond).elim
          · rw [dite_eq_right hcond]
        rw [hempty] at hleftmem
        simp at hleftmem
      have hcellBall : P.cell i ⊆ Metric.ball x (radius x) := by
        intro y hy
        have hyU := hcellU i hy
        rw [hsel] at hyU
        simp only [U] at hyU
        rw [ite_eq_left hxGood] at hyU
        exact hyU
      have hcellSmall : P.cell i ⊆ Metric.ball x (radius x) ∩ Icc a b := by
        intro y hy
        exact ⟨hcellBall hy, hcellIcc i hy⟩
      have hcellNonempty : (P.cell i).Nonempty := ⟨P.point i.castSucc, hleftCell i⟩
      have hoscLe := oscillationOn_subset_le f hbounded (hcellIcc i)
        Set.inter_subset_right hcellNonempty hcellSmall
      exact lt_of_le_of_lt hoscLe (hradius x hxGood.1 hxGood.2).2
    let cellOsc : Fin P.n → ℝ := fun i => oscillationOn f (P.cell i)
    have hgapEq : upperDarbouxSum f P - lowerDarbouxSum f P =
        ∑ i : Fin P.n, cellOsc i * cellWidth i := by
      simpa [cellOsc, cellWidth, oscillationOn] using darbouGap_eq_sum_cell_oscillation P f
    have hsplit :
        (∑ i : Fin P.n, cellOsc i * cellWidth i) =
          (∑ i ∈ bad, cellOsc i * cellWidth i) +
            ∑ i ∈ Finset.univ with ¬ isBad i, cellOsc i * cellWidth i := by
      simpa [bad] using
        (Finset.sum_filter_add_sum_filter_not Finset.univ isBad
          (fun i => cellOsc i * cellWidth i)).symm
    have hbadTerm :
        (∑ i ∈ bad, cellOsc i * cellWidth i) ≤ 2 * M * (∑ i ∈ bad, cellWidth i) := by
      calc
        (∑ i ∈ bad, cellOsc i * cellWidth i) ≤
            ∑ i ∈ bad, (2 * M) * cellWidth i := by
          apply Finset.sum_le_sum
          intro i hi
          exact mul_le_mul_of_nonneg_right (hoscBad i) (hcellWidthNonneg i)
        _ = 2 * M * (∑ i ∈ bad, cellWidth i) := by rw [Finset.mul_sum]
    have hgoodWidth :
        (∑ i ∈ Finset.univ with ¬ isBad i, cellWidth i) ≤ b - a := by
      calc
        (∑ i ∈ Finset.univ with ¬ isBad i, cellWidth i) ≤
            ∑ i : Fin P.n, cellWidth i := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi
            exact Finset.mem_univ i
          · intro i hi hnot
            exact hcellWidthNonneg i
        _ = b - a := by simpa [cellWidth] using P.sum_adjacent_sub (fun x : ℝ => x)
    have hgoodTerm :
        (∑ i ∈ Finset.univ with ¬ isBad i, cellOsc i * cellWidth i) ≤ η * (b - a) := by
      calc
        (∑ i ∈ Finset.univ with ¬ isBad i, cellOsc i * cellWidth i) ≤
            ∑ i ∈ Finset.univ with ¬ isBad i, η * cellWidth i := by
          apply Finset.sum_le_sum
          intro i hi
          have hiNot : i ∉ bad := by
            intro hibad
            have hbad := (Finset.mem_filter.mp hibad).2
            have hgood := (Finset.mem_filter.mp hi).2
            exact hgood hbad
          exact mul_le_mul_of_nonneg_right (le_of_lt (hgoodOsc i hiNot)) (hcellWidthNonneg i)
        _ = η * (∑ i ∈ Finset.univ with ¬ isBad i, cellWidth i) := by rw [Finset.mul_sum]
        _ ≤ η * (b - a) := mul_le_mul_of_nonneg_left hgoodWidth hη.le
    have hgapSmall : upperDarbouxSum f P - lowerDarbouxSum f P < ε := by
      calc
        upperDarbouxSum f P - lowerDarbouxSum f P =
            (∑ i ∈ bad, cellOsc i * cellWidth i) +
              ∑ i ∈ Finset.univ with ¬ isBad i, cellOsc i * cellWidth i := hgapEq.trans hsplit
        _ ≤ 2 * M * (∑ i ∈ bad, cellWidth i) + η * (b - a) := add_le_add hbadTerm hgoodTerm
        _ < 2 * M * γ + η * (b - a) :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hbadWidthLt (by positivity)) le_rfl
        _ = ε := by rw [hγlength, hηlength]; ring
    exact ⟨P, hgapSmall⟩

/-- Lebesgue's oscillation criterion for the custom Darboux integral. -/
@[book_ref "ra-u04-thm-lebesgue-criterion"]
theorem lebesgueCriterionForRiemannIntegrability {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → ℝ) (hf : BoundedOnInterval f a b) :
    RiemannIntegrable f a b ↔
      NullSetOnInterval a b (discontinuitySetOnInterval f a b) := by
  constructor
  · intro hfi
    exact discontinuitySetOnInterval_null_of_riemannIntegrable f hfi
  · intro hDnull
    exact riemannIntegrable_of_null_discontinuitySetOnInterval f hab hf hDnull

/-! ## Fundamental theorem and integration rules -/

/-- Fundamental theorem, Part I: the primitive `x ↦ ∫_a^x f` has derivative
`f x` throughout `[a,b]`, interpreted relative to the interval at its endpoints. -/
@[book_ref "ra-u04-thm-ftc1"]
theorem fundamentalTheoremPartI {a b : ℝ} (_hab : a ≤ b) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc a b)) :
    ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun u => ∫ t in a..u, f t) (f x) (Icc a b) x := by
  intro x hx
  have hfx : ContinuousOn f (Icc a x) := hf.mono (by
    intro y hy
    exact ⟨hy.1, hy.2.trans hx.2⟩)
  have hint : IntervalIntegrable f volume a x := hfx.intervalIntegrable_of_Icc hx.1
  haveI : Fact (x ∈ Icc a b) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
    (hf.continuousWithinAt hx)

/-- Fundamental theorem, Part II: integrating a continuous derivative recovers
the endpoint difference of its primitive. -/
@[book_ref "ra-u04-thm-ftc2"]
theorem fundamentalTheoremPartII {a b : ℝ} (hab : a ≤ b) (F F' : ℝ → ℝ)
    (hF : ContinuousOn F (Icc a b)) (hF' : ContinuousOn F' (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivWithinAt F (F' x) (Ioi x) x) :
    (∫ x in a..b, F' x) = F b - F a := by
  have hint : IntervalIntegrable F' volume a b := hF'.intervalIntegrable_of_Icc hab
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hF hderiv hint

/-- Integration by parts for two continuously differentiable functions on the
interval, represented by continuous derivatives and within-interval derivatives. -/
@[book_ref "ra-u04-thm-integration-by-parts"]
theorem integrationByParts {a b : ℝ} (f f' g g' : ℝ → ℝ)
    (hf' : ContinuousOn f' (uIcc a b)) (hg' : ContinuousOn g' (uIcc a b))
    (hderivF : ∀ x ∈ uIcc a b, HasDerivWithinAt f (f' x) (uIcc a b) x)
    (hderivG : ∀ x ∈ uIcc a b, HasDerivWithinAt g (g' x) (uIcc a b) x) :
    (∫ x in a..b, f x * g' x) =
      f b * g b - f a * g a - (∫ x in a..b, f' x * g x) := by
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hderivF hderivG hf'.intervalIntegrable hg'.intervalIntegrable

/-- Integration by substitution for a continuously differentiable map. The
continuous integrand is assumed continuous on a closed interval containing the
image of the domain. -/
@[book_ref "ra-u04-thm-substitution"]
theorem integrationBySubstitution {a b c d : ℝ} (hab : a ≤ b)
    (phi phi' f : ℝ → ℝ) (hphi : ContinuousOn phi (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivWithinAt phi (phi' x) (Ioi x) x)
    (hphi' : ContinuousOn phi' (Icc a b)) (hmaps : MapsTo phi (Icc a b) (Icc c d))
    (hf : ContinuousOn f (Icc c d)) :
    (∫ x in phi a..phi b, f x) = (∫ t in a..b, f (phi t) * phi' t) := by
  have hphiU : ContinuousOn phi (uIcc a b) := by
    simpa [uIcc_of_le hab] using hphi
  have hphi'U : ContinuousOn phi' (uIcc a b) := by
    simpa [uIcc_of_le hab] using hphi'
  have hderivU : ∀ x ∈ Ioo (min a b) (max a b),
      HasDerivWithinAt phi (phi' x) (Ioi x) x := by
    simpa [min_eq_left hab, max_eq_right hab] using hderiv
  have himage : ContinuousOn f (phi '' uIcc a b) := hf.mono (by
    rintro y ⟨x, hx, rfl⟩
    exact hmaps (by simpa [uIcc_of_le hab] using hx))
  have hchange := intervalIntegral.integral_comp_mul_deriv''
    (a := a) (b := b) (f := phi) (f' := phi') (g := f)
    hphiU hderivU hphi'U himage
  simpa [Function.comp_def] using hchange.symm

/-- Inverse change of variable for a continuously differentiable strictly monotone map onto a closed interval.
The restricted inverse is used so that it is defined even when `phi` is not globally surjective. -/
@[book_ref "ra-u04-cor-inverse-substitution"]
theorem inverseChangeOfVariable {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (phi phi' f : ℝ → ℝ)
    (hphi : ContinuousOn phi (Icc a b))
    (hderiv : ∀ x ∈ Ioo a b, HasDerivWithinAt phi (phi' x) (Ioi x) x)
    (hphi' : ContinuousOn phi' (Icc a b))
    (hmonotone : StrictMonoOn phi (Icc a b) ∨ StrictAntiOn phi (Icc a b))
    (hmaps : MapsTo phi (Icc a b) (Icc c d))
    (hsurj : SurjOn phi (Icc a b) (Icc c d))
    (hf : ContinuousOn f (Icc c d)) :
    (∫ x in c..d, f x) =
      ∫ u in (Function.invFunOn phi (Icc a b) c)..(Function.invFunOn phi (Icc a b) d),
        f (phi u) * phi' u := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hc : c ∈ Icc c d := ⟨le_rfl, hcd.le⟩
  have hd : d ∈ Icc c d := ⟨hcd.le, le_rfl⟩
  have hchange := integrationBySubstitution hab.le phi phi' f hphi hderiv hphi' hmaps hf
  rcases hmonotone with hinc | hdec
  · have hmono := hinc.monotoneOn
    obtain ⟨xc, hxc, hxc_val⟩ := hsurj hc
    obtain ⟨xd, hxd, hxd_val⟩ := hsurj hd
    have hleft : phi a = c := le_antisymm
      (calc
        phi a ≤ phi xc := hmono ha hxc hxc.1
        _ = c := hxc_val)
      ((hmaps ha).1)
    have hright : phi b = d := le_antisymm
      ((hmaps hb).2)
      (calc
        d = phi xd := hxd_val.symm
        _ ≤ phi b := hmono hxd hb hxd.2)
    have hs : Function.invFunOn phi (Icc a b) c = a := by
      apply hinc.injOn
      · exact Function.invFunOn_mem ⟨a, ha, hleft⟩
      · exact ha
      · exact (Function.invFunOn_eq ⟨a, ha, hleft⟩).trans hleft.symm
    have ht : Function.invFunOn phi (Icc a b) d = b := by
      apply hinc.injOn
      · exact Function.invFunOn_mem ⟨b, hb, hright⟩
      · exact hb
      · exact (Function.invFunOn_eq ⟨b, hb, hright⟩).trans hright.symm
    rw [hs, ht]
    simpa [hleft, hright] using hchange
  · have hanti := hdec.antitoneOn
    obtain ⟨xc, hxc, hxc_val⟩ := hsurj hc
    obtain ⟨xd, hxd, hxd_val⟩ := hsurj hd
    have hleft : phi a = d := le_antisymm
      ((hmaps ha).2)
      (calc
        d = phi xd := hxd_val.symm
        _ ≤ phi a := hanti ha hxd hxd.1)
    have hright : phi b = c := le_antisymm
      (calc
        phi b ≤ phi xc := hanti hxc hb hxc.2
        _ = c := hxc_val)
      ((hmaps hb).1)
    have hs : Function.invFunOn phi (Icc a b) c = b := by
      apply hdec.injOn
      · exact Function.invFunOn_mem ⟨b, hb, hright⟩
      · exact hb
      · exact (Function.invFunOn_eq ⟨b, hb, hright⟩).trans hright.symm
    have ht : Function.invFunOn phi (Icc a b) d = a := by
      apply hdec.injOn
      · exact Function.invFunOn_mem ⟨a, ha, hleft⟩
      · exact ha
      · exact (Function.invFunOn_eq ⟨a, ha, hleft⟩).trans hleft.symm
    rw [hs, ht]
    have hchange' : (∫ x in d..c, f x) = ∫ t in a..b, f (phi t) * phi' t := by
      simpa [hleft, hright] using hchange
    calc
      (∫ x in c..d, f x) = -∫ x in d..c, f x := by
        have hsymm := intervalIntegral.integral_symm c d (f := f) (μ := volume)
        linarith
      _ = -∫ t in a..b, f (phi t) * phi' t := by rw [hchange']
      _ = ∫ u in b..a, f (phi u) * phi' u := by
        have hsymm := intervalIntegral.integral_symm a b
          (f := fun u => f (phi u) * phi' u) (μ := volume)
        linarith


/-! ## A uniqueness consequence for antiderivatives -/

/-- Any antiderivative of a continuous function that vanishes at the left
endpoint agrees with its accumulation integral. -/
@[book_ref "ra-u04-ex-antiderivative"]
theorem antiderivativeVanishingAtLeftEndpoint {a b : ℝ} (_hab : a ≤ b)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) (G : ℝ → ℝ)
    (hGcont : ContinuousOn G (Icc a b))
    (hGderiv : ∀ x ∈ Ioo a b, HasDerivAt G (f x) x) (hGa : G a = 0) :
    ∀ x ∈ Icc a b, G x = ∫ t in a..x, f t := by
  intro x hx
  have hfx : ContinuousOn f (Icc a x) := hf.mono (by
    intro y hy
    exact ⟨hy.1, hy.2.trans hx.2⟩)
  have hGx : ContinuousOn G (Icc a x) := hGcont.mono (by
    intro y hy
    exact ⟨hy.1, hy.2.trans hx.2⟩)
  have hint : IntervalIntegrable f volume a x := hfx.intervalIntegrable_of_Icc hx.1
  have hderiv : ∀ t ∈ Ioo a x, HasDerivAt G (f t) t := by
    intro t ht
    apply hGderiv t
    exact ⟨ht.1, lt_of_lt_of_le ht.2 hx.2⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (a := a) (b := x) hx.1 hGx hderiv hint
  have hvalue : (∫ t in a..x, f t) = G x := by simpa [hGa] using hFTC
  exact hvalue.symm

/-!
## Deliberate formalization boundary

The inverse change-of-variable corollary is proved above using the oriented interval
integral on the continuous hypotheses of the chapter. The custom partition development now
includes ordered endpoint-union common refinements, refined-cell containment and width
telescoping, sum monotonicity across refinements, the Darboux criterion, and pointwise
comparison estimates. The textbook labels `ra-u04-thm-darboux`,
`ra-u04-thm-cont-integrable`, `ra-u04-prop-monotone`,
`ra-u04-cor-inverse-substitution`, `ra-u04-thm-uniform-integral`, and
`ra-u04-prop-integral-laws` are proved and tagged. The basic integral-law aggregate
`basicRiemannIntegralLaws` covers linear-combination and absolute-value integrability, linearity,
monotonicity, domain additivity, and both absolute-integral bounds, all in the custom Darboux model.

The tagged Lebesgue criterion `ra-u04-thm-lebesgue-criterion` proves both directions in the custom
Darboux model: integrability implies null discontinuities through positive oscillation levels and
geometric-tail countable covers; null discontinuities imply arbitrarily small Darboux gaps through
finite interval covers, a Lebesgue number, and label-based cell-width charging.
The Dirichlet/spike examples and three exercises are also outside this proof set; in particular
the endpoint spike is not a continuous-integrand interval-integral theorem.
-/

end RealAnalysis.RiemannIntegration

module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace TheoreticalComputerScience.AlgorithmicGameTheory

open scoped BigOperators

/-- A finite normal-form game is given by finite players, finite strategy types, and real-valued costs.
This formalization records pure rather than mixed strategies, as required for the PNE statements below. -/
@[book_ref "p16-ag-def-nash"]
structure NormalFormGame (Player : Type*) [Fintype Player] [DecidableEq Player]
    (Strategy : Player → Type*) [∀ i, Fintype (Strategy i)] where
  cost : Player → (∀ i, Strategy i) → ℝ

/-- A profile is a pure Nash equilibrium when no unilateral strategy change lowers its player's cost. -/
@[book_ref "p16-ag-def-nash"]
def IsPureNash {Player : Type*} [Fintype Player] [DecidableEq Player]
    {Strategy : Player → Type*} [∀ i, Fintype (Strategy i)]
    (G : NormalFormGame Player Strategy) (s : ∀ i, Strategy i) : Prop :=
  ∀ i t, G.cost i s ≤ G.cost i (Function.update s i t)

/-- The load of a resource is the number of players whose selected resource set contains it. -/
@[book_ref "p16-ag-prop-rosenthal"]
def congestionLoad {Player Resource : Type*} [Fintype Player] [DecidableEq Resource]
    (s : Player → Finset Resource) (e : Resource) : ℕ :=
  ∑ i : Player, if e ∈ s i then 1 else 0

/-- A finite atomic congestion game with set-valued strategies and load-dependent delays. -/
@[book_ref "p16-ag-prop-rosenthal"]
structure CongestionGame (Player Resource : Type*) [Fintype Player] [DecidableEq Player]
    [Fintype Resource] [DecidableEq Resource] where
  delay : Resource → ℕ → ℝ

/-- A player's cost is the sum of the current delays on resources in their strategy. -/
@[book_ref "p16-ag-prop-rosenthal"]
def congestionCost {Player Resource : Type*} [Fintype Player] [DecidableEq Player]
    [Fintype Resource] [DecidableEq Resource] (G : CongestionGame Player Resource)
    (s : Player → Finset Resource) (i : Player) : ℝ :=
  ∑ e : Resource, if e ∈ s i then G.delay e (congestionLoad s e) else 0
/-- The congestion game viewed as a finite normal-form game, with set-valued resource choices. -/
@[book_ref "p16-ag-def-nash"]
def congestionGameToNormalFormGame {Player Resource : Type*} [Fintype Player] [DecidableEq Player]
    [Fintype Resource] [DecidableEq Resource] (G : CongestionGame Player Resource) :
    NormalFormGame Player (fun _ => Finset Resource) where
  cost := fun i s => congestionCost G s i


/-- The prefix of a resource's delay sequence through load `n`. -/
@[book_ref "p16-ag-prop-rosenthal"]
def rosenthalContribution {Player Resource : Type*} [Fintype Player] [DecidableEq Player]
    [Fintype Resource] [DecidableEq Resource] (G : CongestionGame Player Resource)
    (e : Resource) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, G.delay e (j + 1)

/-- Rosenthal's potential: each resource contributes the prefix sum of its delays up to its load. -/
@[book_ref "p16-ag-prop-rosenthal"]
def rosenthalPotential {Player Resource : Type*} [Fintype Player] [DecidableEq Player]
    [Fintype Resource] [DecidableEq Resource] (G : CongestionGame Player Resource)
    (s : Player → Finset Resource) : ℝ :=
  ∑ e : Resource, rosenthalContribution G e (congestionLoad s e)

/-- Updating one player's strategy changes a resource load by its added usage minus its removed usage. -/
@[book_ref "p16-ag-prop-rosenthal"]
theorem congestionLoad_update_balance {Player Resource : Type*} [Fintype Player] [DecidableEq Player]
    [DecidableEq Resource] (s : Player → Finset Resource) (i : Player) (a : Finset Resource)
    (e : Resource) :
    congestionLoad (Function.update s i a) e + (if e ∈ s i then 1 else 0) =
      congestionLoad s e + (if e ∈ a then 1 else 0) := by
  classical
  have hnew : congestionLoad (Function.update s i a) e =
      (∑ j ∈ Finset.univ.erase i, if e ∈ s j then 1 else 0) + (if e ∈ a then 1 else 0) := by
    unfold congestionLoad
    rw [← Finset.sum_erase_add (s := Finset.univ)
      (f := fun j : Player => if e ∈ Function.update s i a j then 1 else 0)
      (a := i) (Finset.mem_univ i)]
    have hsum : (∑ j ∈ Finset.univ.erase i, if e ∈ Function.update s i a j then 1 else 0) =
        ∑ j ∈ Finset.univ.erase i, if e ∈ s j then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [Function.update, hji]
    rw [hsum]
    simp [Function.update]
  have hold : congestionLoad s e =
      (∑ j ∈ Finset.univ.erase i, if e ∈ s j then 1 else 0) + (if e ∈ s i then 1 else 0) := by
    unfold congestionLoad
    rw [← Finset.sum_erase_add (s := Finset.univ)
      (f := fun j : Player => if e ∈ s j then 1 else 0)
      (a := i) (Finset.mem_univ i)]
  rw [hnew, hold]
  omega

/-- Consecutive Rosenthal prefixes differ by the delay at the newly occupied load. -/
@[book_ref "p16-ag-prop-rosenthal"]
lemma rosenthalContribution_succ {Player Resource : Type*} [Fintype Player] [DecidableEq Player]
    [Fintype Resource] [DecidableEq Resource] (G : CongestionGame Player Resource)
    (e : Resource) (n : ℕ) :
    rosenthalContribution G e (n + 1) = rosenthalContribution G e n + G.delay e (n + 1) := by
  simp [rosenthalContribution, Finset.sum_range_succ]

/-- Removing a resource user removes the delay at the old load from the prefix potential. -/
@[book_ref "p16-ag-prop-rosenthal"]
lemma rosenthalContribution_sub {Player Resource : Type*} [Fintype Player] [DecidableEq Player]
    [Fintype Resource] [DecidableEq Resource] (G : CongestionGame Player Resource)
    (e : Resource) (n : ℕ) (hn : 0 < n) :
    rosenthalContribution G e (n - 1) = rosenthalContribution G e n - G.delay e n := by
  have hrec := rosenthalContribution_succ G e (n - 1)
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  rw [hsub] at hrec
  linarith

/-- The deviation law of Rosenthal's potential: potential change equals the deviating player's cost change. -/
@[book_ref "p16-ag-prop-rosenthal"]
theorem rosenthal_exact_potential {Player Resource : Type*} [Fintype Player] [DecidableEq Player]
    [Fintype Resource] [DecidableEq Resource] (G : CongestionGame Player Resource)
    (s : Player → Finset Resource) (i : Player) (a : Finset Resource) :
    rosenthalPotential G (Function.update s i a) - rosenthalPotential G s =
      congestionCost G (Function.update s i a) i - congestionCost G s i := by
  classical
  unfold rosenthalPotential congestionCost
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e he
  have hbal := congestionLoad_update_balance s i a e
  by_cases hnew : e ∈ a <;> by_cases hold : e ∈ s i
  · have hload : congestionLoad (Function.update s i a) e = congestionLoad s e := by
      simp [hnew, hold] at hbal
      omega
    simp [hnew, hold, hload]
  · have hload : congestionLoad (Function.update s i a) e = congestionLoad s e + 1 := by
      simp [hnew, hold] at hbal
      omega
    rw [hload, rosenthalContribution_succ]
    simp [hnew, hold]
  · have hpos : 0 < congestionLoad s e := by
      simp [hnew, hold] at hbal
      omega
    have hload : congestionLoad (Function.update s i a) e = congestionLoad s e - 1 := by
      simp [hnew, hold] at hbal
      omega
    rw [hload, rosenthalContribution_sub G e _ hpos]
    simp [hnew, hold]
  · have hload : congestionLoad (Function.update s i a) e = congestionLoad s e := by
      simp [hnew, hold] at hbal
      omega
    simp [hnew, hold, hload]

/-- A global minimizer of Rosenthal's potential is a pure Nash equilibrium. -/
@[book_ref "p16-ag-prop-rosenthal"]
theorem rosenthal_minimizer_is_pure_nash {Player Resource : Type*}
    [Fintype Player] [DecidableEq Player] [Fintype Resource] [DecidableEq Resource]
    (G : CongestionGame Player Resource) (s : Player → Finset Resource)
    (hmin : ∀ t, rosenthalPotential G s ≤ rosenthalPotential G t) :
    IsPureNash (congestionGameToNormalFormGame G) s := by
  change ∀ i a, congestionCost G s i ≤ congestionCost G (Function.update s i a) i
  intro i a
  have h := rosenthal_exact_potential G s i a
  have hmin' := hmin (Function.update s i a)
  linarith

/-- Every finite congestion game has a pure Nash equilibrium: it is any global potential minimizer. -/
@[book_ref "p16-ag-prop-rosenthal"]
theorem congestion_game_exists_pure_nash {Player Resource : Type*}
    [Fintype Player] [DecidableEq Player] [Fintype Resource] [DecidableEq Resource]
    (G : CongestionGame Player Resource) :
    ∃ s : Player → Finset Resource, IsPureNash (congestionGameToNormalFormGame G) s := by
  classical
  let profiles : Finset (Player → Finset Resource) := Finset.univ
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image profiles (rosenthalPotential G)
    (by simp [profiles])
  refine ⟨s, ?_⟩
  apply rosenthal_minimizer_is_pure_nash G s
  intro t
  exact hmin t (by simp [profiles])

/-- Scalar smoothness inequality underlying the affine-latency 4/3 bound. -/
@[book_ref "p16-ag-thm-poa"]
theorem affine_latency_scalar_inequality (a b x y : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (_hy : 0 ≤ y) :
    y * (a * x + b) ≤ y * (a * y + b) + (1 / 4 : ℝ) * x * (a * x + b) := by
  have hsq : 0 ≤ a * (y - x / 2) ^ 2 := mul_nonneg ha (sq_nonneg (y - x / 2))
  have hbx : 0 ≤ b * x := mul_nonneg hb hx
  nlinarith

/-- Total latency for a finite edge-flow vector under affine nonnegative latencies. -/
@[book_ref "p16-ag-thm-poa"]
def affineRoutingCost {Edge : Type*} [Fintype Edge]
    (a b flow : Edge → ℝ) : ℝ := ∑ e : Edge, flow e * (a e * flow e + b e)

/-- Roughgarden--Tardos smoothness bound: the Wardrop variational inequality yields PoA at most 4/3.
The equilibrium hypothesis is represented by the variational inequality between the two feasible flows. -/
@[book_ref "p16-ag-thm-poa"]
theorem affine_routing_price_of_anarchy_bound {Edge : Type*} [Fintype Edge]
    (a b f fStar : Edge → ℝ)
    (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hf : ∀ e, 0 ≤ f e) (hfStar : ∀ e, 0 ≤ fStar e)
    (hvi : affineRoutingCost a b f ≤ ∑ e : Edge, fStar e * (a e * f e + b e)) :
    affineRoutingCost a b f ≤ (4 / 3 : ℝ) * affineRoutingCost a b fStar := by
  have hedge : ∀ e : Edge,
      fStar e * (a e * f e + b e) ≤
        fStar e * (a e * fStar e + b e) + (1 / 4 : ℝ) * (f e * (a e * f e + b e)) := by
    intro e
    simpa [mul_assoc] using affine_latency_scalar_inequality (a e) (b e) (f e) (fStar e)
      (ha e) (hb e) (hf e) (hfStar e)
  have hsum :
      (∑ e : Edge, fStar e * (a e * f e + b e)) ≤
        affineRoutingCost a b fStar + (1 / 4 : ℝ) * affineRoutingCost a b f := by
    calc
      (∑ e : Edge, fStar e * (a e * f e + b e)) ≤
          ∑ e : Edge, (fStar e * (a e * fStar e + b e) +
            (1 / 4 : ℝ) * (f e * (a e * f e + b e))) :=
        Finset.sum_le_sum (fun e he => hedge e)
      _ = affineRoutingCost a b fStar + (1 / 4 : ℝ) * affineRoutingCost a b f := by
        simp [affineRoutingCost, Finset.sum_add_distrib, Finset.mul_sum]
  unfold affineRoutingCost at hvi ⊢
  dsimp [affineRoutingCost] at hsum
  nlinarith [hvi, hsum]

/-- A finite End-of-the-Line instance: successor edges are partial and have indegree at most one. -/
@[book_ref "p16-ag-def-ppad"]
structure EndOfLine (Vertex : Type*) [Fintype Vertex] [DecidableEq Vertex] where
  source : Vertex
  next : Vertex → Option Vertex
  source_has_successor : ∃ v, next source = some v
  source_has_no_predecessor : ∀ v, next v ≠ some source
  indegree_at_most_one : ∀ u v w, next u = some w → next v = some w → u = v

/-- End-of-the-Line parity: a finite graph with a known non-sink source has another sink. -/
@[book_ref "p16-ag-def-ppad"]
theorem end_of_line_has_other_sink {Vertex : Type*} [Fintype Vertex] [DecidableEq Vertex]
    (G : EndOfLine Vertex) : ∃ v, v ≠ G.source ∧ G.next v = none := by
  classical
  by_contra hnone
  have htotal : ∀ v, ∃ w, G.next v = some w := by
    intro v
    by_cases hv : v = G.source
    · subst v
      exact G.source_has_successor
    · by_contra h
      cases hnext : G.next v with
      | none => exact hnone ⟨v, hv, hnext⟩
      | some w => exact h ⟨w, hnext⟩
  let succ (v : Vertex) : Vertex := Classical.choose (htotal v)
  have hsucc (v : Vertex) : G.next v = some (succ v) := Classical.choose_spec (htotal v)
  have hinj : Function.Injective succ := by
    intro u v huv
    apply G.indegree_at_most_one u v (succ u)
    · exact hsucc u
    · simpa [huv] using hsucc v
  have hsurj : Function.Surjective succ := (Finite.injective_iff_surjective).mp hinj
  obtain ⟨u, hu⟩ := hsurj G.source
  have hpred : G.next u = some G.source := by rw [hsucc u, hu]
  exact (G.source_has_no_predecessor u hpred).elim

/-- Opponent welfare for player `i` at outcome `o`, summing reports of all other players. -/
@[book_ref "p16-ag-thm-vcg"]
def opponentWelfare {Player Outcome : Type*} [Fintype Player] [DecidableEq Player]
    (reports : Player → Outcome → ℝ) (i : Player) (o : Outcome) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, reports j o

/-- A noncomputable argmax on a finite nonempty outcome type, with a certified maximality theorem. -/
@[book_ref "p16-ag-thm-vcg"]
noncomputable def finiteArgmax {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (f : Outcome → ℝ) : Outcome :=
  Classical.choose (Finset.exists_max_image Finset.univ f Finset.univ_nonempty)

@[book_ref "p16-ag-thm-vcg"]
theorem finiteArgmax_spec {Outcome : Type*} [Fintype Outcome] [Nonempty Outcome]
    (f : Outcome → ℝ) (o : Outcome) : f o ≤ f (finiteArgmax f) := by
  have h := Classical.choose_spec (Finset.exists_max_image Finset.univ f Finset.univ_nonempty)
  exact h.2 o (Finset.mem_univ o)

/-- A tie-broken welfare-maximizing allocation rule with certified maxima for total and opponent welfare.
The finite outcome space is explicit; the fields are witnesses of the finite argmax operations. -/
@[book_ref "p16-ag-thm-vcg"]
structure VCGMechanism (Player Outcome : Type*) [Fintype Player] [DecidableEq Player]
    [Fintype Outcome] [Nonempty Outcome] where
  allocate : (i : Player) → (Outcome → ℝ) → (Player → Outcome → ℝ) → Outcome
  allocate_max : ∀ i own reports o,
    own (allocate i own reports) + opponentWelfare reports i (allocate i own reports) ≥
      own o + opponentWelfare reports i o
  bestOther : (i : Player) → (Player → Outcome → ℝ) → ℝ
  bestOther_max : ∀ i reports o, opponentWelfare reports i o ≤ bestOther i reports
  bestOther_attained : ∀ i reports, ∃ o, opponentWelfare reports i o = bestOther i reports

/-- The canonical finite VCG mechanism, choosing welfare-maximizing outcomes and exact opponent maxima. -/
@[book_ref "p16-ag-thm-vcg"]
noncomputable def finiteVCGMechanism {Player Outcome : Type*} [Fintype Player] [DecidableEq Player]
    [Fintype Outcome] [Nonempty Outcome] : VCGMechanism Player Outcome where
  allocate := fun i own reports => finiteArgmax (fun o => own o + opponentWelfare reports i o)
  allocate_max := by
    intro i own reports o
    exact finiteArgmax_spec (fun o => own o + opponentWelfare reports i o) o
  bestOther := fun i reports => opponentWelfare reports i (finiteArgmax (opponentWelfare reports i))
  bestOther_max := by
    intro i reports o
    exact finiteArgmax_spec (opponentWelfare reports i) o
  bestOther_attained := by
    intro i reports
    exact ⟨finiteArgmax (opponentWelfare reports i), rfl⟩

/-- Clarke pivot payment: the maximum welfare of other players without `i`, minus their welfare at the allocation. -/
@[book_ref "p16-ag-thm-vcg"]
def clarkePivotPayment {Player Outcome : Type*} [Fintype Player] [DecidableEq Player]
    [Fintype Outcome] [Nonempty Outcome] (M : VCGMechanism Player Outcome)
    (i : Player) (own : Outcome → ℝ) (reports : Player → Outcome → ℝ) : ℝ :=
  M.bestOther i reports - opponentWelfare reports i (M.allocate i own reports)

/-- Quasilinear utility of a player with true valuation `truth` under own report `report`. -/
def vcgUtility {Player Outcome : Type*} [Fintype Player] [DecidableEq Player]
    [Fintype Outcome] [Nonempty Outcome] (M : VCGMechanism Player Outcome)
    (i : Player) (truth report : Outcome → ℝ) (reports : Player → Outcome → ℝ) : ℝ :=
  truth (M.allocate i report reports) - clarkePivotPayment M i report reports

/-- VCG is dominant-strategy truthful: a player's truthful valuation maximizes utility for every fixed profile of others' reports. -/
@[book_ref "p16-ag-thm-vcg"]
theorem vcg_truthful {Player Outcome : Type*} [Fintype Player] [DecidableEq Player]
    [Fintype Outcome] [Nonempty Outcome] (M : VCGMechanism Player Outcome) (i : Player)
    (truth report : Outcome → ℝ) (reports : Player → Outcome → ℝ) :
    vcgUtility M i truth truth reports ≥ vcgUtility M i truth report reports := by
  unfold vcgUtility clarkePivotPayment
  have hmax := M.allocate_max i truth reports (M.allocate i report reports)
  linarith

/-- Clarke pivot payments are nonnegative because the no-player welfare maximum bounds welfare at allocation. -/
@[book_ref "p16-ag-thm-vcg"]
theorem clarkePivotPayment_nonnegative {Player Outcome : Type*} [Fintype Player] [DecidableEq Player]
    [Fintype Outcome] [Nonempty Outcome] (M : VCGMechanism Player Outcome) (i : Player)
    (own : Outcome → ℝ) (reports : Player → Outcome → ℝ) :
    0 ≤ clarkePivotPayment M i own reports := by
  unfold clarkePivotPayment
  exact sub_nonneg.mpr (M.bestOther_max i reports (M.allocate i own reports))

/-- A single-item report: bidder `j` values the allocation to `j` at `b` and every other outcome at zero. -/
@[book_ref "p16-ag-exer-vickrey"]
def singleItemReport {Player : Type*} [DecidableEq Player] (j : Player) (b : ℝ) : Option Player → ℝ
  | none => 0
  | some winner => if winner = j then b else 0

/-- The report profile in a single-item auction. -/
@[book_ref "p16-ag-exer-vickrey"]
def singleItemReports {Player : Type*} [DecidableEq Player] (bids : Player → ℝ) : Player → Option Player → ℝ :=
  fun j outcome => singleItemReport j (bids j) outcome

/-- Rival welfare is zero when no item is allocated. -/
@[book_ref "p16-ag-exer-vickrey"]
lemma singleItemOpponentWelfare_none {Player : Type*} [Fintype Player] [DecidableEq Player]
    (bids : Player → ℝ) (i : Player) :
    opponentWelfare (singleItemReports bids) i none = 0 := by
  simp [opponentWelfare, singleItemReports, singleItemReport]

/-- At an allocation to `i`, all other bidders' reported values are zero. -/
@[book_ref "p16-ag-exer-vickrey"]
lemma singleItemOpponentWelfare_winner {Player : Type*} [Fintype Player] [DecidableEq Player]
    (bids : Player → ℝ) (i : Player) :
    opponentWelfare (singleItemReports bids) i (some i) = 0 := by
  classical
  unfold opponentWelfare singleItemReports
  apply Finset.sum_eq_zero
  intro j hj
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  simp only [singleItemReport]
  split_ifs with heq
  · exact False.elim (hji heq.symm)
  · rfl

/-- When `j` receives the item and `j ≠ i`, the opponents' welfare is exactly `j`'s bid. -/
@[book_ref "p16-ag-exer-vickrey"]
lemma singleItemOpponentWelfare_other {Player : Type*} [Fintype Player] [DecidableEq Player]
    (bids : Player → ℝ) (i j : Player) (hji : j ≠ i) :
    opponentWelfare (singleItemReports bids) i (some j) = bids j := by
  classical
  unfold opponentWelfare singleItemReports
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
  calc
    (∑ k ∈ Finset.univ.erase i, singleItemReport k (bids k) (some j)) =
        singleItemReport j (bids j) (some j) := by
      apply Finset.sum_eq_single j
      · intro k hk hkj
        simp [singleItemReport, hkj.symm]
      · intro hnot
        exact (hnot hj).elim
    _ = bids j := by simp [singleItemReport]

/-- Second price is the maximum rival welfare across outcomes in the single-item encoding. -/
@[book_ref "p16-ag-exer-vickrey"]
def singleItemSecondPrice {Player : Type*} [Fintype Player] [DecidableEq Player]
    [Fintype (Option Player)] [Nonempty (Option Player)] (M : VCGMechanism Player (Option Player))
    (bids : Player → ℝ) (winner : Player) : ℝ :=
  M.bestOther winner (singleItemReports bids)

/-- The price is the maximum rival bid, with zero as the no-sale option: it bounds every rival bid and
is either zero or attained by some rival. -/
@[book_ref "p16-ag-exer-vickrey"]
theorem singleItemSecondPrice_characterization {Player : Type*} [Fintype Player] [DecidableEq Player]
    [Fintype (Option Player)] [Nonempty (Option Player)]
    (M : VCGMechanism Player (Option Player)) (bids : Player → ℝ) (winner : Player) :
    0 ≤ singleItemSecondPrice M bids winner ∧
      (∀ j, j ≠ winner → bids j ≤ singleItemSecondPrice M bids winner) ∧
      (singleItemSecondPrice M bids winner = 0 ∨
        ∃ j, j ≠ winner ∧ bids j = singleItemSecondPrice M bids winner) := by
  unfold singleItemSecondPrice
  have hnone := M.bestOther_max winner (singleItemReports bids) none
  have hprice_nonneg : 0 ≤ M.bestOther winner (singleItemReports bids) := by
    simpa [singleItemOpponentWelfare_none] using hnone
  have hbound : ∀ j, j ≠ winner → bids j ≤ M.bestOther winner (singleItemReports bids) := by
    intro j hji
    have h := M.bestOther_max winner (singleItemReports bids) (some j)
    rw [singleItemOpponentWelfare_other bids winner j hji] at h
    exact h
  obtain ⟨o, ho⟩ := M.bestOther_attained winner (singleItemReports bids)
  have hattained : M.bestOther winner (singleItemReports bids) = 0 ∨
      ∃ j, j ≠ winner ∧ bids j = M.bestOther winner (singleItemReports bids) := by
    cases o with
    | none =>
        left
        rw [singleItemOpponentWelfare_none bids winner] at ho
        exact ho.symm
    | some j =>
        by_cases hji : j = winner
        · subst j
          left
          rw [singleItemOpponentWelfare_winner bids winner] at ho
          exact ho.symm
        · right
          rw [singleItemOpponentWelfare_other bids winner j hji] at ho
          exact ⟨j, hji, ho⟩
  exact ⟨hprice_nonneg, hbound, hattained⟩

/-- A VCG allocation of the item to `winner` chooses a highest bidder and charges the maximum rival bid (the second price). -/
@[book_ref "p16-ag-exer-vickrey"]
theorem vcg_single_item_second_price {Player : Type*} [Fintype Player] [DecidableEq Player]
    [Nonempty Player] (M : VCGMechanism Player (Option Player))
    (bids : Player → ℝ) (winner : Player)
    (halloc : M.allocate winner (singleItemReport winner (bids winner)) (singleItemReports bids) = some winner) :
    (∀ j, bids j ≤ bids winner) ∧
      clarkePivotPayment M winner (singleItemReport winner (bids winner)) (singleItemReports bids) =
        singleItemSecondPrice M bids winner := by
  refine ⟨?_, ?_⟩
  · intro j
    by_cases hji : j = winner
    · subst j
      exact le_rfl
    · have hmax := M.allocate_max winner (singleItemReport winner (bids winner))
        (singleItemReports bids) (some j)
      rw [halloc, singleItemOpponentWelfare_winner bids winner] at hmax
      rw [singleItemOpponentWelfare_other bids winner j hji] at hmax
      simpa [singleItemReport, hji] using hmax
  · unfold clarkePivotPayment singleItemSecondPrice
    rw [halloc, singleItemOpponentWelfare_winner bids winner, sub_zero]

end TheoreticalComputerScience.AlgorithmicGameTheory

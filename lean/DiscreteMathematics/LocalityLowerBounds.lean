module

public import Mathlib
public import DiscreteMathematics.DistributedModels
public import DiscreteMathematics.Combinatorics
public import DiscreteMathematics.GraphTheory
public meta import WebMeta



@[expose] public section

open SimpleGraph
open DiscreteMathematics.DistributedModels
open scoped BigOperators

namespace DiscreteMathematics.LocalityLowerBounds

universe u v w x

/-- A radius-`t` input view: its vertices are the reachable radius-`t` ball, with the
induced graph inherited from `G`; `localInput` packages each vertex's complete initial
local information, including identifiers, port labels, and data on incident boundary edges. -/
@[book_ref "dm-lb-def-neighborhood"]
structure RadiusInputNeighborhood {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (Input : Type v) (root : V) (radius : ℕ) where
  localInput : HopBall G root radius → Input
  ports : PortNumbering G

noncomputable def RadiusInputNeighborhood.labelsOnGraph {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Input : Type v} {root : V} {radius : ℕ}
    (N : RadiusInputNeighborhood (G := G) Input root radius) : V → Input := by
  classical
  exact fun vertex =>
    if h : G.Reachable root vertex ∧ G.dist root vertex ≤ radius then
      N.localInput ⟨vertex, h⟩
    else N.localInput (rootInHopBall G root radius)

/-- Two radius neighborhoods have the same type exactly when the existing Ch. 10 rooted
neighborhood isomorphism preserves their rooted induced graphs, complete local input, and
port data. -/
def RadiusInputNeighborhood.SameType {V : Type u} [Fintype V] {W : Type v}
    [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {Input : Type w}
    {root : V} {root' : W} {radius : ℕ}
    (N : RadiusInputNeighborhood (G := G) Input root radius)
    (N' : RadiusInputNeighborhood (G := H) Input root' radius) : Prop :=
  Nonempty (RootedNeighborhoodIso root root' radius N.labelsOnGraph N'.labelsOnGraph N.ports N'.ports)

/-- Ch. 10's synchronous locality lemma: agreement of complete initial inputs throughout
the radius-`t` ball suffices for equality of the state at its root, without any message-size
assumption. -/
theorem state_eq_of_input_agreement {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (A : DistributedGraphAlgorithm G) (hconn : G.Connected)
    (input input' : V → A.Input) (t : ℕ) (root : V)
    (hagree : ∀ w, G.Reachable root w → G.dist root w ≤ t → input w = input' w) :
    runSynchronousRounds A input t root = runSynchronousRounds A input' t root :=
  runSynchronousRounds_eq_of_input_agreement A hconn input input' t root hagree

/-- Two executions whose inputs agree inside a decision-maker's radius-`t` ball cannot make
that vertex produce different required outputs after `t` rounds. -/
theorem no_differing_correct_outputs_under_local_agreement
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (A : DistributedGraphAlgorithm G) (hconn : G.Connected)
    (input input' : V → A.Input) (t : ℕ) (root : V)
    (hagree : ∀ w, G.Reachable root w → G.dist root w ≤ t → input w = input' w)
    (required required' : Option A.Output)
    (hcorrect : A.output (runSynchronousRounds A input t root) = required)
    (hcorrect' : A.output (runSynchronousRounds A input' t root) = required')
    (hdifferent : required ≠ required') : False := by
  have hstate := state_eq_of_input_agreement A hconn input input' t root hagree
  have houtputs := congrArg A.output hstate
  apply hdifferent
  calc
    required = A.output (runSynchronousRounds A input t root) := hcorrect.symm
    _ = A.output (runSynchronousRounds A input' t root) := houtputs
    _ = required' := hcorrect'

/-- The two labeled cycles in the chapter have the same ordered radius-one identifier
view around the vertex labeled `3`. The fixed left/right order represents consistent
counterclockwise/clockwise port labels; no edge weights are present. -/
def cycle6IDs : List ℕ := [1, 2, 3, 4, 5, 6]
def cycle7IDs : List ℕ := [1, 2, 3, 4, 7, 5, 6]
def cycle6RadiusOneIDs : List ℕ := (cycle6IDs.drop 1).take 3
def cycle7RadiusOneIDs : List ℕ := (cycle7IDs.drop 1).take 3

@[book_ref "dm-lb-ex-radius-view"]
theorem distinct_cycles_have_identical_radius_one_view :
    cycle6RadiusOneIDs = [2, 3, 4] ∧ cycle7RadiusOneIDs = [2, 3, 4] ∧
      cycle6IDs.Nodup ∧ cycle7IDs.Nodup ∧ cycle6IDs.length = 6 ∧ cycle7IDs.length = 7 := by
  decide

/-- The predecessor of a vertex on the anonymous ring `Fin n`. -/
def ringPrev {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩

/-- The successor of a vertex on the anonymous ring `Fin n`. -/
def ringNext {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- A portless anonymous ring protocol. Every vertex starts in the same state, sends the
same state-dependent message on each incident edge, and updates from its own state and the
unordered multiset of two incoming messages, without a way to distinguish the edges. -/
def anonymousCycleRun {n : ℕ} (hn : 3 ≤ n) {State Message : Type*}
    (send : State → Message) (update : State → Multiset Message → State) (initial : State) :
    ℕ → Fin n → State
  | 0, _ => initial
  | t + 1, i =>
      update (anonymousCycleRun hn send update initial t i)
        (Multiset.ofList [send (anonymousCycleRun hn send update initial t (ringPrev (by omega) i)),
         send (anonymousCycleRun hn send update initial t (ringNext (by omega) i))])

/-- The common state of all vertices after each round in an anonymous cycle execution. -/
def anonymousUniformState {State Message : Type*}
    (send : State → Message) (update : State → Multiset Message → State) (initial : State) : ℕ → State
  | 0 => initial
  | t + 1 => update (anonymousUniformState send update initial t)
      (Multiset.ofList [send (anonymousUniformState send update initial t),
       send (anonymousUniformState send update initial t)])

theorem anonymousCycleRun_eq_uniform {n : ℕ} (hn : 3 ≤ n) {State Message : Type*}
    (send : State → Message) (update : State → Multiset Message → State) (initial : State)
    (t : ℕ) (i : Fin n) :
    anonymousCycleRun hn send update initial t i =
      anonymousUniformState send update initial t := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
      simp [anonymousCycleRun, anonymousUniformState, ih]

/-- Properness for the cyclic successor edges on `Fin n`. -/
def IsProperRingColoring {n : ℕ} (hn : 3 ≤ n) {Color : Type*} (color : Fin n → Color) : Prop :=
  ∀ i, color i ≠ color (ringNext (by omega) i)

/-- In a portless anonymous cycle, all vertices remain in the same state forever, so no
deterministic protocol can output a proper coloring, irrespective of the finite palette. -/
@[book_ref "dm-lb-thm-anonymous"]
theorem anonymous_cycle_impossibility {n : ℕ} (hn : 3 ≤ n) {State Message Color : Type*}
    (send : State → Message) (update : State → Multiset Message → State) (initial : State)
    (color : State → Color) (t : ℕ) :
    ¬ IsProperRingColoring hn (fun i => color (anonymousCycleRun hn send update initial t i)) := by
  intro hproper
  have h := hproper ⟨0, by omega⟩
  simp only [anonymousCycleRun_eq_uniform] at h
  exact h rfl

/-- A single locally marked vertex breaks the identical-initial-state argument, but the
marker bit itself cannot be output as a proper coloring: on `Cₙ` for `n ≥ 4`, adjacent
unmarked vertices still receive the same color under any zero-round rule from that bit. -/
def singleMarkedVertex {n : ℕ} (i : Fin n) : Bool := decide (i.val = 0)

@[book_ref "dm-lb-exer-anonymous"]
theorem single_marker_breaks_symmetry_but_is_not_a_zero_round_coloring
    {n : ℕ} (hn : 4 ≤ n) {Color : Type*} (color : Bool → Color) :
    singleMarkedVertex (n := n) (⟨0, by omega⟩ : Fin n) ≠
      singleMarkedVertex (n := n) (⟨1, by omega⟩ : Fin n) ∧
      ¬ IsProperRingColoring (by omega : 3 ≤ n)
        (fun i => color (singleMarkedVertex i)) := by
  constructor
  · simp [singleMarkedVertex]
  · intro hproper
    have hnext : ringNext (by omega : 0 < n) (⟨1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := by
      apply Fin.ext
      simpa [ringNext] using (Nat.mod_eq_of_lt (by omega : 2 < n))
    have h := hproper ⟨1, by omega⟩
    rw [hnext] at h
    have hcolor : color (singleMarkedVertex (⟨1, by omega⟩ : Fin n)) =
        color (singleMarkedVertex (⟨2, by omega⟩ : Fin n)) := by
      simp [singleMarkedVertex]
    exact h hcolor

/-- Every coloring of four possible identifiers by three colors has a collision. -/
@[book_ref "dm-lb-ex-linial-intuition"]
theorem four_ids_three_colors_collision (color : Fin 4 → Fin 3) :
    ∃ a b, a ≠ b ∧ color a = color b := by
  by_contra h
  have hinj : Function.Injective color := by
    intro a b hab
    by_contra hne
    exact h ⟨a, b, hne, hab⟩
  have hcard : Fintype.card (Fin 4) ≤ Fintype.card (Fin 3) :=
    Fintype.card_le_of_injective color hinj
  norm_num at hcard

/-- If two adjacent vertices receive distinct identifiers with the same zero-round color,
the resulting coloring is improper. This is the local conflict used in the chapter's
pigeonhole example. -/
theorem adjacent_collision_breaks_proper_coloring {V : Type u} {G : SimpleGraph V}
    (id : V → Fin 4) (color : Fin 4 → Fin 3) {u v : V} (hadj : G.Adj u v)
    (hcolor : color (id u) = color (id v)) :
    ¬ DiscreteMathematics.GraphTheory.ProperColoring G 3 (color ∘ id) := by
  intro hproper
  exact (hproper u v hadj) (by simpa [Function.comp] using hcolor)

theorem ringNext_zero_fin4 : ringNext (by decide : 0 < 4) (0 : Fin 4) = 1 := by
  apply Fin.ext
  norm_num [ringNext]

/-- Any two distinct identifiers from four can be placed on the adjacent vertices `0,1`
by a permutation. -/
theorem permutation_can_place_pair_on_cycle_edge {a b : Fin 4} (hab : a ≠ b) :
    ∃ p : Equiv.Perm (Fin 4), p 0 = a ∧ p 1 = b := by
  let p : Equiv.Perm (Fin 4) := Equiv.swap 0 a
  have hp0 : p 0 = a := by simp [p]
  have hp1a : p 1 ≠ a := by
    rw [← hp0]
    intro h
    have h10 : (1 : Fin 4) = 0 := p.injective h
    norm_num at h10
  let q : Equiv.Perm (Fin 4) := Equiv.swap (p 1) b
  have hqa : q a = a := by
    dsimp [q]
    rw [Equiv.swap_apply_of_ne_of_ne hp1a.symm hab]
  refine ⟨p.trans q, ?_, ?_⟩
  · change q (p 0) = a
    rw [hp0, hqa]
  · change q (p 1) = b
    simp [q]

/-- No zero-round rule from the identifier alone can properly 3-color every ID assignment
on `C₄`: any colliding pair can be placed on an edge. -/
@[book_ref "dm-lb-ex-linial-intuition"]
theorem no_zero_round_three_coloring_for_all_c4_identifiers
    (color : Fin 4 → Fin 3) :
    ¬ ∀ ids : Equiv.Perm (Fin 4),
      IsProperRingColoring (by decide : 3 ≤ 4) (color ∘ ids) := by
  intro hall
  have hinj : Function.Injective color := by
    intro a b hcolor
    by_contra hne
    have hab : a ≠ b := by
      intro h
      exact hne h
    obtain ⟨ids, h0, h1⟩ := permutation_can_place_pair_on_cycle_edge hab
    have hedge := hall ids 0
    rw [ringNext_zero_fin4] at hedge
    change color (ids 0) ≠ color (ids 1) at hedge
    rw [h0, h1] at hedge
    exact hedge hcolor
  have hcard : Fintype.card (Fin 4) ≤ Fintype.card (Fin 3) :=
    Fintype.card_le_of_injective color hinj
  norm_num at hcard

/-- The length of a variable-length channel message is itself observable; there are three
distinct binary strings of length at most one: the empty string, `0`, and `1`. -/
def oneBitOrLessMessages : Finset (List Bool) := {[], [false], [true]}

theorem oneBitOrLessMessages_have_three_elements : oneBitOrLessMessages.card = 3 := by
  decide

theorem oneBitOrLessMessages_are_short :
    ∀ m ∈ oneBitOrLessMessages, m.length ≤ 1 := by
  simp [oneBitOrLessMessages]

theorem oneBitOrLessMessages_exceed_fixed_one_bit_count :
    2 < oneBitOrLessMessages.card := by
  norm_num [oneBitOrLessMessages]

/-- A finite encoding of all binary strings of length at most `L`: the left constructor is
the empty string and the right constructor prepends one bit to a string with one fewer bit
of remaining capacity. -/
def BoundedBitStrings : ℕ → Type
  | 0 => PUnit
  | n + 1 => PUnit ⊕ (Bool × BoundedBitStrings n)

@[instance_reducible]
def boundedBitStringsFintype : (n : ℕ) → Fintype (BoundedBitStrings n)
  | 0 => by
      change Fintype PUnit
      exact inferInstance
  | n + 1 => by
      letI := boundedBitStringsFintype n
      change Fintype (PUnit ⊕ (Bool × BoundedBitStrings n))
      infer_instance

instance (n : ℕ) : Fintype (BoundedBitStrings n) := boundedBitStringsFintype n

/-- The exact number of binary strings with length at most `L`. -/
theorem boundedBitStrings_card (L : ℕ) :
    Fintype.card (BoundedBitStrings L) = 2 ^ (L + 1) - 1 := by
  induction L with
  | zero =>
      change Fintype.card PUnit = 1
      simp
  | succ L ih =>
      change Fintype.card (PUnit ⊕ (Bool × BoundedBitStrings L)) = _
      simp only [Fintype.card_sum, Fintype.card_punit, Fintype.card_prod, Fintype.card_bool, ih]
      have hpow : 2 ^ (L + 2) = 2 * 2 ^ (L + 1) := by
        rw [show L + 2 = (L + 1) + 1 by omega, pow_succ]
        ring
      rw [hpow]
      have hpositive : 0 < 2 ^ (L + 1) := by positivity
      omega

/-- There are at most `2^(L+1)` possible variable-length binary messages of at most `L`
payload bits. The extra bit in the exponent accounts for message length. -/
theorem bounded_bit_message_count_le (L : ℕ) :
    Fintype.card (BoundedBitStrings L) ≤ 2 ^ (L + 1) := by
  rw [boundedBitStrings_card]
  exact Nat.sub_le _ _

/-- A transcript with `q` directed channel-round slots and at most `L` payload bits in each
slot has at most `2^(q*(L+1))` possible values. -/
theorem cut_transcript_count_bound (q L : ℕ) :
    Fintype.card (Fin q → BoundedBitStrings L) ≤ 2 ^ ((L + 1) * q) := by
  rw [Fintype.card_fun, Fintype.card_fin, boundedBitStrings_card]
  calc
    (2 ^ (L + 1) - 1) ^ q ≤ (2 ^ (L + 1)) ^ q := by
      gcongr
      exact Nat.sub_le _ _
    _ = 2 ^ ((L + 1) * q) := by rw [← pow_mul]

/-- Recovering one of `M` initially distinguishable states requires an injective map into
the transcript space. With `k` cut edges over `t` rounds, variable-length messages of at most
`L` bits per channel-round yield at most `2^(k*t*(L+1))` transcripts. -/
@[book_ref "dm-lb-prop-cut-bandwidth"]
theorem cut_bandwidth_transcript_lower_bound {M k t L : ℕ}
    (encode : Fin M → (Fin (k * t) → BoundedBitStrings L))
    (hencode : Function.Injective encode) :
    M ≤ 2 ^ ((L + 1) * (k * t)) := by
  have hcard := Fintype.card_le_of_injective encode hencode
  have htrans := cut_transcript_count_bound (k * t) L
  simpa only [Fintype.card_fin] using hcard.trans htrans

/-- Exact one-way bit capacity of a cut of `k` edges over `t` rounds, following the
chapter's convention that each directed channel carries at most `B₀ log₂ n` bits per round. -/
@[book_ref "dm-lb-def-cut-bandwidth"]
noncomputable def OneWayCutBandwidthCapacity (k t B0 n : ℕ) : ℝ :=
  (k : ℝ) * (t : ℝ) * (B0 : ℝ) * (Real.log (n : ℝ) / Real.log 2)

/-- Both directions combined double the one-way cut capacity. -/
theorem two_way_cut_bandwidth_capacity (k t B0 n : ℕ) :
    2 * OneWayCutBandwidthCapacity k t B0 n =
      (2 : ℝ) * (k : ℝ) * (t : ℝ) * (B0 : ℝ) * (Real.log (n : ℝ) / Real.log 2) := by
  simp only [OneWayCutBandwidthCapacity]
  ring

/-- Total edge weight of a finite graph, with an unordered edge counted once. -/
noncomputable def spanningTreeWeight {V : Type u} [Fintype V]
    (weight : Sym2 V → ℝ) (T : SimpleGraph V) : ℝ := by
  classical
  exact ∑ edge ∈ T.edgeFinset, weight edge

/-- Pairwise distinct real weights on the edges of a graph. -/
def PairwiseDistinctEdgeWeights {V : Type u} (G : SimpleGraph V) (weight : Sym2 V → ℝ) : Prop :=
  ∀ ⦃u v x y⦄, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
    weight (s(u, v)) ≠ weight (s(x, y))

/-- A minimum spanning tree is a spanning tree subgraph whose total edge weight is no larger
than that of any other spanning tree subgraph. -/
def IsMinimumSpanningTree {V : Type u} [Fintype V]
    (G : SimpleGraph V) (weight : Sym2 V → ℝ) (T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsTree ∧
    ∀ U : SimpleGraph V, U ≤ G → U.IsTree →
      spanningTreeWeight weight T ≤ spanningTreeWeight weight U

/-- A designated minimum spanning tree together with uniqueness among all minimum spanning
trees. -/
def IsUniqueMinimumSpanningTree {V : Type u} [Fintype V]
    (G : SimpleGraph V) (weight : Sym2 V → ℝ) (T : SimpleGraph V) : Prop :=
  IsMinimumSpanningTree G weight T ∧
    ∀ U : SimpleGraph V, IsMinimumSpanningTree G weight U → U = T

/-- The exact distributed MST output convention on a finite connected graph with pairwise-distinct
real edge weights and its unique MST: endpoint decisions agree and are exactly membership in that
tree. -/
@[book_ref "dm-lb-def-mst-output"]
structure ExactMSTOutputConvention {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (weight : Sym2 V → ℝ) (mst : SimpleGraph V)
    (output : ∀ u v, G.Adj u v → Bool) : Prop where
  graphConnected : G.Connected
  edgeWeightsDistinct : PairwiseDistinctEdgeWeights G weight
  mstIsUniqueMinimum : IsUniqueMinimumSpanningTree G weight mst
  endpointDecisionsAgree : ∀ u v (h : G.Adj u v), output u v h = output v u h.symm
  outputMatchesMST : ∀ u v (h : G.Adj u v), output u v h = true ↔ s(u, v) ∈ mst.edgeSet

theorem exact_mst_output_is_endpoint_consistent {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (weight : Sym2 V → ℝ) (mst : SimpleGraph V)
    (output : ∀ u v, G.Adj u v → Bool)
    (h : ExactMSTOutputConvention weight mst output)
    {u v : V} (hadj : G.Adj u v) :
    output u v hadj = output v u hadj.symm := h.endpointDecisionsAgree u v hadj

/-- Edge weights for the two `C₈` instances in the chapter, indexed by the edge `vᵢvᵢ₊₁`. -/
noncomputable def cycle8WeightsMinus : Fin 8 → ℝ := ![2, 1 / 5, 3 / 10, 2 / 5, 1, 1 / 2, 3 / 5, 1 / 10]

noncomputable def cycle8WeightsPlus : Fin 8 → ℝ := ![2, 1 / 5, 3 / 10, 2 / 5, 3, 1 / 2, 3 / 5, 1 / 10]

/-- The edge weights visible from the two endpoints of `e=v₀v₁` within radius one. -/
def cycle8VisibleEdges : Finset (Fin 8) := {0, 1, 2, 6, 7}

/-- Every edge has a different weight in the first `C₈` instance. -/
theorem cycle8WeightsMinus_injective : Function.Injective cycle8WeightsMinus := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [cycle8WeightsMinus] at hij <;> rfl

/-- Every edge has a different weight in the second `C₈` instance. -/
theorem cycle8WeightsPlus_injective : Function.Injective cycle8WeightsPlus := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [cycle8WeightsPlus] at hij <;> rfl

/-- A unique heaviest edge omitted from a cycle is the unique minimum spanning tree: all
cycle spanning trees omit exactly one edge, and their weights differ by the omitted weight. -/
def UniqueHeaviestCycleEdge (weight : Fin 8 → ℝ) (edge : Fin 8) : Prop :=
  ∀ other, other ≠ edge → weight other < weight edge

def Cycle8TreeEdges (omitted : Fin 8) : Finset (Fin 8) := Finset.univ.erase omitted

def Cycle8TreeWeight (weight : Fin 8 → ℝ) (omitted : Fin 8) : ℝ :=
  ∑ edge ∈ Cycle8TreeEdges omitted, weight edge

theorem cycle8TreeWeight_eq_total_sub (weight : Fin 8 → ℝ) (omitted : Fin 8) :
    Cycle8TreeWeight weight omitted = (∑ edge : Fin 8, weight edge) - weight omitted := by
  have hsum : Cycle8TreeWeight weight omitted + weight omitted =
      ∑ edge : Fin 8, weight edge := by
    simp [Cycle8TreeWeight, Cycle8TreeEdges]
  linarith

def IsUniqueCycle8MST (weight : Fin 8 → ℝ) (omitted : Fin 8) : Prop :=
  ∀ other, other ≠ omitted → Cycle8TreeWeight weight omitted < Cycle8TreeWeight weight other

theorem unique_heaviest_cycle_edge_is_unique_mst_omission
    {weight : Fin 8 → ℝ} {edge : Fin 8}
    (hmax : UniqueHeaviestCycleEdge weight edge) : IsUniqueCycle8MST weight edge := by
  intro other hne
  have hweight := hmax other hne
  rw [cycle8TreeWeight_eq_total_sub, cycle8TreeWeight_eq_total_sub]
  linarith

theorem cycle8WeightsMinus_has_unique_heaviest :
    UniqueHeaviestCycleEdge cycle8WeightsMinus 0 := by
  intro edge hedge
  fin_cases edge <;> norm_num [UniqueHeaviestCycleEdge, cycle8WeightsMinus] at hedge <;>
    norm_num [cycle8WeightsMinus]

theorem cycle8WeightsPlus_has_unique_heaviest :
    UniqueHeaviestCycleEdge cycle8WeightsPlus 4 := by
  intro edge hedge
  fin_cases edge <;> norm_num [UniqueHeaviestCycleEdge, cycle8WeightsPlus] at hedge <;>
    norm_num [cycle8WeightsPlus]

/-- The weights on all five edges incident with the vertices in the two combined radius-one
views are unchanged when the opposite edge `v₄v₅` is flipped from weight `1` to weight `3`. -/
theorem cycle8_visible_weights_agree :
    ∀ edge ∈ cycle8VisibleEdges, cycle8WeightsMinus edge = cycle8WeightsPlus edge := by
  intro edge hvisible
  fin_cases edge <;> simp [cycle8VisibleEdges, cycle8WeightsMinus, cycle8WeightsPlus] at hvisible ⊢

/-- The radius-one `C₈` edge-flip example: both instances have pairwise-distinct weights and
unique MSTs, their combined local views at `v₀,v₁` agree, but `v₀v₁` is omitted by the first
MST and included by the second. -/
@[book_ref "dm-lb-ex-mst-flip"]
theorem cycle8_mst_edge_flip_example :
    Function.Injective cycle8WeightsMinus ∧ Function.Injective cycle8WeightsPlus ∧
    IsUniqueCycle8MST cycle8WeightsMinus 0 ∧ IsUniqueCycle8MST cycle8WeightsPlus 4 ∧
    (∀ edge ∈ cycle8VisibleEdges, cycle8WeightsMinus edge = cycle8WeightsPlus edge) ∧
    (0 ∉ Finset.univ.erase (0 : Fin 8)) ∧ (0 ∈ Finset.univ.erase (4 : Fin 8)) := by
  refine ⟨cycle8WeightsMinus_injective, cycle8WeightsPlus_injective, ?_, ?_,
    cycle8_visible_weights_agree, ?_, ?_⟩
  · exact unique_heaviest_cycle_edge_is_unique_mst_omission cycle8WeightsMinus_has_unique_heaviest
  · exact unique_heaviest_cycle_edge_is_unique_mst_omission cycle8WeightsPlus_has_unique_heaviest
  · simp
  · simp

/-! For a one-edge cut, the per-round payload limits add over message slots. The corresponding
LOCAL statement is unbounded, while a CONGEST lower bound additionally needs a problem-specific
argument that outputs depend on the remote input. -/
def totalPayloadBits {r : ℕ} (messages : Fin r → List Bool) : ℕ :=
  ∑ round : Fin r, (messages round).length

theorem totalPayloadBits_le {r L : ℕ} (messages : Fin r → List Bool)
    (hlimit : ∀ round, (messages round).length ≤ L) :
    totalPayloadBits messages ≤ r * L := by
  unfold totalPayloadBits
  calc
    (∑ round : Fin r, (messages round).length) ≤ ∑ _round : Fin r, L := by
      apply Finset.sum_le_sum
      intro round _
      exact hlimit round
    _ = r * L := by simp

/-- Exercise: over a one-edge cut, `r` CONGEST rounds carry at most `r*L` payload bits in
each direction and `2*r*L` total; LOCAL has no such size bound. The bound alone does not imply
a task needs these bits—the output's dependence on remote input must be proved separately. -/
@[book_ref "dm-lb-exer-congest"]
theorem one_edge_cut_exercise_capacity {r L : ℕ}
    (towardA towardB : Fin r → List Bool)
    (hA : ∀ round, (towardA round).length ≤ L)
    (hB : ∀ round, (towardB round).length ≤ L) :
    totalPayloadBits towardA ≤ r * L ∧ totalPayloadBits towardB ≤ r * L ∧
      totalPayloadBits towardA + totalPayloadBits towardB ≤ 2 * (r * L) := by
  have hA' := totalPayloadBits_le towardA hA
  have hB' := totalPayloadBits_le towardB hB
  refine ⟨hA', hB', ?_⟩
  calc
    totalPayloadBits towardA + totalPayloadBits towardB ≤ r * L + r * L := Nat.add_le_add hA' hB'
    _ = 2 * (r * L) := by ring

/-- A tiny bridge bandwidth example: an unbounded LOCAL message can carry the full vector
in one traversal of a bridge; the same message is not allowed in CONGEST when its bit length
exceeds the channel budget. -/
theorem local_message_has_no_size_restriction {V : Type u} [Fintype V] (message : List Bool) :
    MessageAllowed (V := V) .LOCAL message := by
  trivial

end DiscreteMathematics.LocalityLowerBounds

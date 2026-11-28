module

public import Mathlib
public meta import WebMeta
public import DiscreteMathematics.DistributedModels
public import DiscreteMathematics.GraphTheory
public import DiscreteMathematics.ProbabilisticCombinatorics



@[expose] public section

universe u v

namespace DiscreteMathematics.SymmetryBreaking

open Finset
open scoped BigOperators

/-- Anonymous inputs carry no vertex-dependent identifier or other distinguishing datum. -/
def AnonymousInput {V : Type u} {I : Type v} (input : V → I) : Prop :=
  ∀ x y, input x = input y

/-- A symmetry preserves adjacency, initial labels, and local port numbers. -/
@[book_ref "dm-sb-def-symmetry-election"]
structure PortPreservingAutomorphism {V : Type u} [Fintype V] {I : Type v}
    (G : SimpleGraph V) [DecidableRel G.Adj] (ports : DiscreteMathematics.DistributedModels.PortNumbering G)
    (input : V → I) where
  perm : Equiv.Perm V
  adjacency : ∀ x y, G.Adj x y ↔ G.Adj (perm x) (perm y)
  input_preserving : ∀ x, input x = input (perm x)
  ports_preserving : ∀ x y (h : G.Adj x y),
    ports.number h = ports.number ((adjacency x y).mp h)

/-- A vector of local outputs solves leader election exactly when one vertex says leader. -/
def IsLeaderElectionOutput {V : Type u} (output : V → Bool) : Prop :=
  ∃! v, output v = true

/-- A deterministic anonymous protocol on an oriented ring. Its `send` and `transition` fields
use the same per-port message interface as `DistributedGraphAlgorithm` in Chapter 10. -/
structure AnonymousRingAlgorithm (Input : Type u) where
  State : Type v
  Message : Type (max u v)
  initial : Input → State
  send : State → ℕ → Option Message
  transition : State → (ℕ → Option Message) → State
  output : State → Bool

/-- In an oriented ring, receive on port `1` from the left neighbor's port `2`, and vice versa. -/
def anonymousRingInbox {V : Type u} {Input : Type v} (A : AnonymousRingAlgorithm Input)
    (rotate : Equiv.Perm V) (state : V → A.State) (receiver : V) : ℕ → Option A.Message :=
  fun port => if port = 1 then A.send (state (rotate.symm receiver)) 2
    else if port = 2 then A.send (state (rotate receiver)) 1 else none

/-- One synchronous round on a consistently oriented ring. -/
def anonymousRingRound {V : Type u} {Input : Type v} (A : AnonymousRingAlgorithm Input)
    (rotate : Equiv.Perm V) (state : V → A.State) : V → A.State :=
  fun x => A.transition (state x) (anonymousRingInbox A rotate state x)

/-- The configuration after `t` deterministic rounds, from a uniform initial datum. -/
def anonymousRingRun {V : Type u} {Input : Type v} (A : AnonymousRingAlgorithm Input)
    (rotate : Equiv.Perm V) (input : Input) : ℕ → V → A.State
  | 0 => fun _ => A.initial input
  | t + 1 => anonymousRingRound A rotate (anonymousRingRun A rotate input t)

theorem anonymousRingRun_uniform {V : Type u} {Input : Type v} (A : AnonymousRingAlgorithm Input)
    (rotate : Equiv.Perm V) (input : Input) :
    ∀ t x y, anonymousRingRun A rotate input t x = anonymousRingRun A rotate input t y := by
  intro t
  induction t with
  | zero => intro x y; rfl
  | succ t ih =>
      intro x y
      change A.transition (anonymousRingRun A rotate input t x)
        (anonymousRingInbox A rotate (anonymousRingRun A rotate input t) x) =
        A.transition (anonymousRingRun A rotate input t y)
          (anonymousRingInbox A rotate (anonymousRingRun A rotate input t) y)
      rw [ih x y]
      have hInbox : anonymousRingInbox A rotate (anonymousRingRun A rotate input t) x =
          anonymousRingInbox A rotate (anonymousRingRun A rotate input t) y := by
        funext port
        by_cases hleft : port = 1
        · subst port
          simp [anonymousRingInbox, ih (rotate.symm x) (rotate.symm y)]
        · by_cases hright : port = 2
          · subst port
            simp [anonymousRingInbox, hleft, ih (rotate x) (rotate y)]
          · simp [anonymousRingInbox, hleft, hright]
      exact congrArg (A.transition (anonymousRingRun A rotate input t y)) hInbox

/-- On an anonymous consistently oriented cycle, every vertex has the same state after every
round. A fixed-point-free rotation then rules out exactly one leader, independently of the
termination round. -/
@[book_ref "dm-sb-thm-cycle-impossibility"]
theorem noLeaderOnAnonymousCycle {V : Type u} [Fintype V] {Input : Type v}
    (A : AnonymousRingAlgorithm Input) (rotate : Equiv.Perm V) (input : Input)
    (_hsize : 3 ≤ Fintype.card V) (hfree : ∀ x, rotate x ≠ x) :
    ∀ t, ¬ IsLeaderElectionOutput (fun x => A.output (anonymousRingRun A rotate input t x)) := by
  intro t hleader
  obtain ⟨x, hx, hunique⟩ := hleader
  have hsame := anonymousRingRun_uniform A rotate input t x (rotate x)
  have hrot : A.output (anonymousRingRun A rotate input t (rotate x)) = true := by
    exact (congrArg A.output hsame).symm.trans hx
  have heq := hunique (rotate x) hrot
  exact hfree x heq

/-- Reflection of the vertices of the finite path, viewed on its index type. -/
def pathReflection (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨n - 1 - i.val, by omega⟩
  invFun i := ⟨n - 1 - i.val, by omega⟩
  left_inv i := by
    apply Fin.ext
    simp
    omega
  right_inv i := by
    apply Fin.ext
    simp
    omega

@[book_ref "dm-sb-ex-symmetry"]
theorem pathReflection_preservesAdjacency (n : ℕ) (i j : Fin n) :
    (SimpleGraph.pathGraph n).Adj i j ↔
      (SimpleGraph.pathGraph n).Adj (pathReflection n i) (pathReflection n j) := by
  simp only [SimpleGraph.pathGraph_adj]
  simp [pathReflection]
  omega

/-- Odd paths have a reflection-fixed center, while the reflection of an even path has no fixed
vertex. -/
@[book_ref "dm-sb-ex-symmetry"]
theorem oddEvenPathReflection (k : ℕ) :
    pathReflection (2 * k + 1) ⟨k, by omega⟩ = ⟨k, by omega⟩ ∧
      ∀ i : Fin (2 * k), pathReflection (2 * k) i ≠ i := by
  constructor
  · apply Fin.ext
    simp [pathReflection]
    omega
  · intro i hi
    have hval := congrArg Fin.val hi
    simp [pathReflection] at hval
    omega

/-- Distinct identifiers break every vertex-moving symmetry, but by themselves say nothing about
how many rounds an algorithm needs. -/
@[book_ref "dm-sb-exer-symmetry"]
theorem injectiveIdentifiers_break_rotation {V : Type u} (id : V → ℕ)
    (hinj : Function.Injective id) (rotate : Equiv.Perm V)
    (hfree : ∀ v, rotate v ≠ v) : ∀ v, id v ≠ id (rotate v) := by
  intro v h
  exact hfree v (hinj h).symm

/-- No edge has both endpoints in the designated vertex set. -/
def IsIndependentSet {V : Type u} (G : SimpleGraph V) (I : Set V) : Prop :=
  ∀ ⦃u v⦄, u ∈ I → v ∈ I → ¬ G.Adj u v

/-- Maximality is independence together with domination of every omitted vertex. -/
@[book_ref "dm-sb-def-mis"]
def IsMaximalIndependentSet {V : Type u} (G : SimpleGraph V) (I : Set V) : Prop :=
  IsIndependentSet G I ∧ ∀ v, v ∉ I → ∃ u, u ∈ I ∧ G.Adj u v

theorem isMaximalIndependentSet_iff_no_independent_extension {V : Type u}
    (G : SimpleGraph V) (I : Set V) :
    IsMaximalIndependentSet G I ↔ IsIndependentSet G I ∧
      ∀ J : Set V, I ⊆ J → IsIndependentSet G J → J ⊆ I := by
  constructor
  · rintro ⟨hI, hMax⟩
    refine ⟨hI, ?_⟩
    intro J hIJ hJ v hvJ
    by_contra hvI
    obtain ⟨u, hu, huv⟩ := hMax v hvI
    exact hJ (hIJ hu) hvJ huv
  · rintro ⟨hI, hNoExtension⟩
    refine ⟨hI, ?_⟩
    intro v hvI
    by_contra hNoNeighbor
    have hInsert : IsIndependentSet G (I ∪ {v}) := by
      intro x y hx hy hxy
      change x ∈ I ∨ x = v at hx
      change y ∈ I ∨ y = v at hy
      rcases hx with hxI | hxv
      · rcases hy with hyI | hyv
        · exact hI hxI hyI hxy
        · subst y
          exact hNoNeighbor ⟨x, hxI, hxy⟩
      · have hxv' : x = v := Set.mem_singleton_iff.mp hxv
        subst x
        rcases hy with hyI | hyv
        · exact hNoNeighbor ⟨y, hyI, hxy.symm⟩
        · subst y
          exact (G.ne_of_adj hxy) rfl
    have hsub : I ∪ {v} ⊆ I :=
      hNoExtension (I ∪ {v}) (by intro x hx; change x ∈ I ∨ x = v; exact Or.inl hx) hInsert
    have hvMember : v ∈ I ∪ {v} := by
      change v ∈ I ∨ v = v
      exact Or.inr rfl
    exact hvI (hsub hvMember)

def graphDegreeCount {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  (Finset.univ.filter fun u => G.Adj v u).card

def lowerIDNeighbors {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (v : V) : Finset V :=
  Finset.univ.filter fun u => G.Adj u v ∧ id u < id v

/-- The local least-available-color rule, with colors numbered from zero. -/
def IsIDPriorityGreedyColoring {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id color : V → ℕ) : Prop :=
  (∀ v u, G.Adj u v → id u < id v → color u ≠ color v) ∧
    ∀ v c, c < color v → ∃ u, G.Adj u v ∧ id u < id v ∧ color u = c

theorem idPriorityGreedyColoring_bound {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id color : V → ℕ)
    (hid : Function.Injective id) (Delta : ℕ)
    (hDelta : ∀ v, graphDegreeCount G v ≤ Delta)
    (hgreedy : IsIDPriorityGreedyColoring G id color) :
    (∀ u v, G.Adj u v → color u ≠ color v) ∧ ∀ v, color v ≤ Delta := by
  classical
  constructor
  · intro u v huv
    have hIDs : id u ≠ id v := by
      intro heq
      exact (G.ne_of_adj huv) (hid heq)
    rcases lt_or_gt_of_ne hIDs with hlt | hgt
    · exact hgreedy.1 v u huv hlt
    · exact (hgreedy.1 u v huv.symm hgt).symm
  · intro v
    have hRange : Finset.range (color v) ⊆ (lowerIDNeighbors G id v).image color := by
      intro c hc
      obtain ⟨u, huAdj, hID, hColor⟩ := hgreedy.2 v c (Finset.mem_range.mp hc)
      exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huAdj, hID⟩, hColor⟩
    have hSub : lowerIDNeighbors G id v ⊆ Finset.univ.filter (fun u => G.Adj v u) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, huAdj, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huAdj.symm⟩
    calc
      color v = (Finset.range (color v)).card := (Finset.card_range _).symm
      _ ≤ ((lowerIDNeighbors G id v).image color).card := Finset.card_le_card hRange
      _ ≤ (lowerIDNeighbors G id v).card := Finset.card_image_le
      _ ≤ (Finset.univ.filter (fun u => G.Adj v u)).card := Finset.card_le_card hSub
      _ ≤ Delta := hDelta v

theorem idPriorityGreedyColoring_proper {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (id color : V → ℕ)
    (hid : Function.Injective id) (Delta : ℕ)
    (hDelta : ∀ v, graphDegreeCount G v ≤ Delta)
    (hgreedy : IsIDPriorityGreedyColoring G id color) :
    DiscreteMathematics.GraphTheory.ProperColoring G (Delta + 1)
      (fun v => ⟨color v, Nat.lt_succ_of_le ((idPriorityGreedyColoring_bound G id color hid Delta hDelta hgreedy).2 v)⟩) := by
  intro u v huv heq
  exact (idPriorityGreedyColoring_bound G id color hid Delta hDelta hgreedy).1 u v huv
    (congrArg Fin.val heq)

def IDDependencyEdge {V : Type u} (G : SimpleGraph V) (id : V → ℕ) (u v : V) : Prop :=
  G.Adj u v ∧ id u < id v

def pathFiveMonotoneId : Fin 5 → ℕ := fun v => v.val

/-- On the five-vertex path with increasing identifiers, the four consecutive edges form a
dependency chain of length `5 - 1`. -/
@[book_ref "dm-sb-exer-coloring"]
theorem monotonePathFive_has_linearDependencyChain :
    IDDependencyEdge (SimpleGraph.pathGraph 5) pathFiveMonotoneId 0 1 ∧
    IDDependencyEdge (SimpleGraph.pathGraph 5) pathFiveMonotoneId 1 2 ∧
    IDDependencyEdge (SimpleGraph.pathGraph 5) pathFiveMonotoneId 2 3 ∧
    IDDependencyEdge (SimpleGraph.pathGraph 5) pathFiveMonotoneId 3 4 := by
  norm_num [IDDependencyEdge, pathFiveMonotoneId, SimpleGraph.pathGraph_adj]

def pathFiveGreedyId : Fin 5 → ℕ := fun v =>
  if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 3 else if v = 3 then 2 else 4

def pathFiveGreedyColor : Fin 5 → ℕ := fun v =>
  if v = 0 then 0 else if v = 1 then 1 else if v = 2 then 2 else if v = 3 then 0 else 1

def pathFiveAlternatingColor : Fin 5 → Fin 2 := fun v =>
  ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩

/-- The priority order `v₁ < v₂ < v₄ < v₃ < v₅` makes the middle vertex use the third color,
although the path has an explicit proper two-coloring. -/
@[book_ref "dm-sb-ex-coloring"]
theorem greedyPathFiveUsesExtraColor :
    IsIDPriorityGreedyColoring (SimpleGraph.pathGraph 5) pathFiveGreedyId pathFiveGreedyColor ∧
      pathFiveGreedyColor 2 = 2 ∧
      DiscreteMathematics.GraphTheory.ProperColoring (SimpleGraph.pathGraph 5) 2 pathFiveAlternatingColor := by
  have hRule : IsIDPriorityGreedyColoring (SimpleGraph.pathGraph 5) pathFiveGreedyId pathFiveGreedyColor := by
    constructor
    · intro v u huv hID
      fin_cases v <;> fin_cases u <;> norm_num [pathFiveGreedyId, pathFiveGreedyColor,
        SimpleGraph.pathGraph_adj] at *
    · intro v c hc
      fin_cases v
      · norm_num [pathFiveGreedyColor] at hc
      · have hc0 : c = 0 := by norm_num [pathFiveGreedyColor] at hc; omega
        subst c
        refine ⟨(0 : Fin 5), ?_, ?_, ?_⟩
        · norm_num [SimpleGraph.pathGraph_adj]
        · norm_num [pathFiveGreedyId]
        · norm_num [pathFiveGreedyColor]
      · have hcCases : c = 0 ∨ c = 1 := by norm_num [pathFiveGreedyColor] at hc; omega
        rcases hcCases with hc0 | hc1
        · subst c
          refine ⟨(3 : Fin 5), ?_, ?_, ?_⟩
          · norm_num [SimpleGraph.pathGraph_adj]
          · norm_num [pathFiveGreedyId]
          · norm_num [pathFiveGreedyColor]
        · subst c
          refine ⟨(1 : Fin 5), ?_, ?_, ?_⟩
          · norm_num [SimpleGraph.pathGraph_adj]
          · norm_num [pathFiveGreedyId]
          · norm_num [pathFiveGreedyColor]
      · norm_num [pathFiveGreedyColor] at hc
      · have hc0 : c = 0 := by norm_num [pathFiveGreedyColor] at hc; omega
        subst c
        refine ⟨(3 : Fin 5), ?_, ?_, ?_⟩
        · norm_num [SimpleGraph.pathGraph_adj]
        · norm_num [pathFiveGreedyId]
        · norm_num [pathFiveGreedyColor]
  refine ⟨hRule, ?_, ?_⟩
  · norm_num [pathFiveGreedyColor]
  · intro u v huv heq
    have hval := congrArg Fin.val heq
    simp only [pathFiveAlternatingColor] at hval
    rw [SimpleGraph.pathGraph_adj] at huv
    omega

def pathFourCandidatesFirstThird : ℕ → Finset (Fin 4) := fun t =>
  if t = 0 then {0, 2} else ∅

def pathFourCandidatesSecondThenFourth : ℕ → Finset (Fin 4) := fun t =>
  if t = 0 then {1} else if t = 1 then {3} else ∅

def pathFourCandidatesFirstFourth : ℕ → Finset (Fin 4) := fun t =>
  if t = 0 then {0, 3} else ∅

/-- Active degree in the current induced subgraph. -/
def lubyActiveDegree {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (active : Finset V) (v : V) : ℕ :=
  (active.filter fun w => G.Adj v w).card

/-- Luby's independent candidate-coin probability: `1/(2 d_H(v))` at positive active degree and
one at an isolated active vertex. -/
@[book_ref "dm-sb-def-luby"]
noncomputable def lubyCandidateProbability {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (active : Finset V) (v : V) : ℝ := by
  classical
  let d := lubyActiveDegree G active v
  exact if d = 0 then 1 else 1 / (2 * (d : ℝ))

/-- The joint probability of a candidate set is the product of the active vertices' independent
Bernoulli probabilities; sets containing an inactive vertex have probability zero. -/
@[book_ref "dm-sb-def-luby"]
noncomputable def lubyCandidateSetProbability {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (active candidates : Finset V) : ℝ := by
  classical
  exact if candidates ⊆ active then
    ∏ v ∈ active, if v ∈ candidates then lubyCandidateProbability G active v
      else 1 - lubyCandidateProbability G active v
  else 0

/-- Candidates are accepted precisely when no active neighbor of degree at least `lubyActiveDegree G active v` is also a candidate. -/
@[book_ref "dm-sb-def-luby"]
def lubyAccepted {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (active candidates : Finset V) : Finset V :=
  active.filter fun v => v ∈ candidates ∧
    ∀ w ∈ active, G.Adj v w → lubyActiveDegree G active v ≤ lubyActiveDegree G active w → w ∉ candidates

/-- The deactivation rule removes every accepted vertex and all its active neighbors. -/
@[book_ref "dm-sb-def-luby"]
def lubyNextActive {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (active candidates : Finset V) : Finset V :=
  active \ (lubyAccepted G active candidates ∪
    Finset.univ.filter (fun v => ∃ u ∈ lubyAccepted G active candidates, G.Adj v u))

theorem lubyAccepted_subset_active {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (active candidates : Finset V) :
    lubyAccepted G active candidates ⊆ active := by
  intro v hv
  exact (Finset.mem_filter.mp hv).1

theorem lubyAccepted_independent {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (active candidates : Finset V) :
    ∀ ⦃u v⦄, u ∈ lubyAccepted G active candidates → v ∈ lubyAccepted G active candidates →
      ¬ G.Adj u v := by
  classical
  intro u v hu hv hadj
  rcases le_total (lubyActiveDegree G active u) (lubyActiveDegree G active v) with hle | hle
  · have hno := (Finset.mem_filter.mp hu).2.2 v (lubyAccepted_subset_active G active candidates hv) hadj hle
    exact hno (Finset.mem_filter.mp hv).2.1
  · have hno := (Finset.mem_filter.mp hv).2.2 u (lubyAccepted_subset_active G active candidates hu) hadj.symm hle
    exact hno (Finset.mem_filter.mp hu).2.1

/-- The state of the deterministic part of a Luby execution after `t` candidate draws. -/
@[book_ref "dm-sb-def-luby"]
def lubyActiveAt {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (candidateDraw : ℕ → Finset V) : ℕ → Finset V
  | 0 => Finset.univ
  | t + 1 => lubyNextActive G (lubyActiveAt G candidateDraw t) (candidateDraw t)

/-- The accumulated accepted set after `t` Luby iterations. -/
@[book_ref "dm-sb-def-luby"]
def lubyOutputAt {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (candidateDraw : ℕ → Finset V) : ℕ → Finset V
  | 0 => ∅
  | t + 1 => lubyOutputAt G candidateDraw t ∪
      lubyAccepted G (lubyActiveAt G candidateDraw t) (candidateDraw t)

/-- Synchronous leaf peeling removes all current degree-one vertices in one step. -/
def leafPeelStep {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (active : Finset V) : Finset V :=
  active.filter fun v => lubyActiveDegree G active v ≠ 1

def leafPeelRun {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ → Finset V
  | 0 => Finset.univ
  | t + 1 => leafPeelStep G (leafPeelRun G t)

@[book_ref "dm-sb-ex-symmetry"]
theorem leafPeelingPathFiveElectsCenter :
    leafPeelRun (SimpleGraph.pathGraph 5) 2 = {2} := by
  decide

/-- The three nonconflicting candidate sets on `P₄` produce `{v₁,v₃}`, `{v₂,v₄}`, and
`{v₁,v₄}`; the adjacent candidates `{v₂,v₃}` are both rejected in their first iteration. -/
@[book_ref "dm-sb-exer-mis"]
theorem lubyPathFourExerciseCases :
    lubyOutputAt (SimpleGraph.pathGraph 4) pathFourCandidatesFirstThird 1 = {0, 2} ∧
    lubyActiveAt (SimpleGraph.pathGraph 4) pathFourCandidatesFirstThird 1 = ∅ ∧
    lubyOutputAt (SimpleGraph.pathGraph 4) pathFourCandidatesSecondThenFourth 2 = {1, 3} ∧
    lubyActiveAt (SimpleGraph.pathGraph 4) pathFourCandidatesSecondThenFourth 2 = ∅ ∧
    lubyOutputAt (SimpleGraph.pathGraph 4) pathFourCandidatesFirstFourth 1 = {0, 3} ∧
    lubyActiveAt (SimpleGraph.pathGraph 4) pathFourCandidatesFirstFourth 1 = ∅ ∧
    lubyAccepted (SimpleGraph.pathGraph 4) Finset.univ {1, 2} = ∅ ∧
    lubyNextActive (SimpleGraph.pathGraph 4) Finset.univ {1, 2} = Finset.univ := by
  decide

def LubyInvariant {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (active output : Finset V) : Prop :=
  (∀ u ∈ output, ∀ v ∈ output, ¬ G.Adj u v) ∧
    (∀ u ∈ output, ∀ v ∈ active, ¬ G.Adj u v) ∧
    ∀ v, v ∉ active → v ∈ output ∨ ∃ u ∈ output, G.Adj u v

private theorem lubyInvariant_step {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (active output candidates : Finset V)
    (hInv : LubyInvariant G active output) :
    LubyInvariant G (lubyNextActive G active candidates)
      (output ∪ lubyAccepted G active candidates) := by
  classical
  rcases hInv with ⟨hIndependent, hSeparated, hCovered⟩
  let accepted := lubyAccepted G active candidates
  let closed := accepted ∪ Finset.univ.filter (fun v => ∃ u ∈ accepted, G.Adj v u)
  constructor
  · intro u hu v hv hadj
    rcases Finset.mem_union.mp hu with hu | hu
    · rcases Finset.mem_union.mp hv with hv | hv
      · exact hIndependent u hu v hv hadj
      · exact hSeparated u hu v (lubyAccepted_subset_active G active candidates hv) hadj
    · rcases Finset.mem_union.mp hv with hv | hv
      · exact hSeparated v hv u (lubyAccepted_subset_active G active candidates hu) hadj.symm
      · exact lubyAccepted_independent G active candidates hu hv hadj
  · constructor
    · intro u hu v hv hadj
      have hv' : v ∈ active ∧ v ∉ closed := by
        change v ∈ active \ closed at hv
        exact Finset.mem_sdiff.mp hv
      rcases Finset.mem_union.mp hu with hu | hu
      · exact hSeparated u hu v hv'.1 hadj
      · have hclosed : v ∈ closed := by
          change v ∈ accepted ∪ Finset.univ.filter (fun w => ∃ z ∈ accepted, G.Adj w z)
          apply Finset.mem_union.mpr
          right
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _, u, hu, hadj.symm⟩
        exact hv'.2 hclosed
    · intro v hv
      by_cases hvActive : v ∈ active
      · have hvClosed : v ∈ closed := by
          by_contra hnot
          exact hv (Finset.mem_sdiff.mpr ⟨hvActive, hnot⟩)
        rcases Finset.mem_union.mp hvClosed with hvAccepted | hvNeighbor
        · exact Or.inl (Finset.mem_union.mpr (Or.inr hvAccepted))
        · rcases Finset.mem_filter.mp hvNeighbor with ⟨_, u, hu, huv⟩
          exact Or.inr ⟨u, Finset.mem_union.mpr (Or.inr hu), huv.symm⟩
      · rcases hCovered v hvActive with hvOut | ⟨u, hu, huv⟩
        · exact Or.inl (Finset.mem_union.mpr (Or.inl hvOut))
        · exact Or.inr ⟨u, Finset.mem_union.mpr (Or.inl hu), huv⟩

theorem lubyRun_invariant {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (candidateDraw : ℕ → Finset V) :
    ∀ t, LubyInvariant G (lubyActiveAt G candidateDraw t) (lubyOutputAt G candidateDraw t) := by
  intro t
  induction t with
  | zero =>
      simp only [lubyActiveAt, lubyOutputAt, LubyInvariant]
      constructor
      · intro u hu
        simp at hu
      constructor
      · intro u hu
        simp at hu
      · intro v hv
        exact False.elim (hv (Finset.mem_univ v))
  | succ t ih =>
      simpa [lubyActiveAt, lubyOutputAt] using
        lubyInvariant_step G (lubyActiveAt G candidateDraw t)
          (lubyOutputAt G candidateDraw t) (candidateDraw t) ih

/-- On every terminating Luby execution, the accumulated accepted set is an MIS. -/
@[book_ref "dm-sb-lem-luby-correct"]
theorem lubyOutput_isMIS_of_terminates {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (candidateDraw : ℕ → Finset V)
    (rounds : ℕ) (hterminates : lubyActiveAt G candidateDraw rounds = ∅) :
    IsMaximalIndependentSet G (lubyOutputAt G candidateDraw rounds : Set V) := by
  rcases lubyRun_invariant G candidateDraw rounds with ⟨hIndependent, _, hCovered⟩
  constructor
  · intro u v hu hv hadj
    exact hIndependent u (by simpa using hu) v (by simpa using hv) hadj
  · intro v hv
    have hvInactive : v ∉ lubyActiveAt G candidateDraw rounds := by
      simp [hterminates]
    rcases hCovered v hvInactive with hvOut | ⟨u, hu, huv⟩
    · exact False.elim (hv (by simpa using hvOut))
    · exact ⟨u, by simpa using hu, huv⟩

@[book_ref "dm-sb-exer-mis"]
theorem lubyPathFourOutputs_areMIS :
    IsMaximalIndependentSet (SimpleGraph.pathGraph 4)
      (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) ∧
    IsMaximalIndependentSet (SimpleGraph.pathGraph 4)
      (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) ∧
    IsMaximalIndependentSet (SimpleGraph.pathGraph 4)
      (({0, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
  rcases lubyPathFourExerciseCases with
    ⟨hOutA, hActiveA, hOutB, hActiveB, hOutC, hActiveC, _, _⟩
  have hA := lubyOutput_isMIS_of_terminates (SimpleGraph.pathGraph 4)
    pathFourCandidatesFirstThird 1 hActiveA
  have hB := lubyOutput_isMIS_of_terminates (SimpleGraph.pathGraph 4)
    pathFourCandidatesSecondThenFourth 2 hActiveB
  have hC := lubyOutput_isMIS_of_terminates (SimpleGraph.pathGraph 4)
    pathFourCandidatesFirstFourth 1 hActiveC
  exact ⟨by simpa [hOutA] using hA, by simpa [hOutB] using hB, by simpa [hOutC] using hC⟩

/-- On `P₃`, the center alone is maximal while the two endpoints form a larger independent set. -/
@[book_ref "dm-sb-exer-mis"]
theorem maximal_is_not_maximum_on_pathThree :
    IsMaximalIndependentSet (SimpleGraph.pathGraph 3)
      (({1} : Finset (Fin 3)) : Set (Fin 3)) ∧
    IsIndependentSet (SimpleGraph.pathGraph 3) (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) ∧
    ({1} : Finset (Fin 3)).card < ({0, 2} : Finset (Fin 3)).card := by
  have hActive : lubyActiveAt (SimpleGraph.pathGraph 3) (fun _ => ({1} : Finset (Fin 3))) 1 = ∅ := by
    decide
  have hOutput : lubyOutputAt (SimpleGraph.pathGraph 3) (fun _ => ({1} : Finset (Fin 3))) 1 = {1} := by
    decide
  have hCenter := lubyOutput_isMIS_of_terminates (SimpleGraph.pathGraph 3)
    (fun _ => ({1} : Finset (Fin 3))) 1 hActive
  have hEndpoints : IsIndependentSet (SimpleGraph.pathGraph 3)
      (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    intro u v hu hv hadj
    fin_cases u <;> fin_cases v <;> norm_num [SimpleGraph.pathGraph_adj] at *
  refine ⟨by simpa [hOutput] using hCenter, hEndpoints, ?_⟩
  decide

/-- The one-step candidates on the three-vertex path have the stated acceptance and deactivation
behavior; a sole endpoint candidate leaves the opposite endpoint isolated. -/
@[book_ref "dm-sb-ex-luby-path"]
theorem lubyThreePathExamples :
    lubyCandidateProbability (SimpleGraph.pathGraph 3) Finset.univ (0 : Fin 3) = (1 / 2 : ℝ) ∧
    lubyCandidateProbability (SimpleGraph.pathGraph 3) Finset.univ (1 : Fin 3) = (1 / 4 : ℝ) ∧
    lubyAccepted (SimpleGraph.pathGraph 3) Finset.univ {0} = {0} ∧
    lubyNextActive (SimpleGraph.pathGraph 3) Finset.univ {0} = {2} ∧
    lubyAccepted (SimpleGraph.pathGraph 3) Finset.univ {1} = {1} ∧
    lubyNextActive (SimpleGraph.pathGraph 3) Finset.univ {1} = ∅ ∧
    lubyAccepted (SimpleGraph.pathGraph 3) Finset.univ {0, 1} = {1} := by
  classical
  have hd0 : lubyActiveDegree (SimpleGraph.pathGraph 3) Finset.univ (0 : Fin 3) = 1 := by decide
  have hd1 : lubyActiveDegree (SimpleGraph.pathGraph 3) Finset.univ (1 : Fin 3) = 2 := by decide
  have hacc0 : lubyAccepted (SimpleGraph.pathGraph 3) Finset.univ {0} = {0} := by decide
  have hnext0 : lubyNextActive (SimpleGraph.pathGraph 3) Finset.univ {0} = {2} := by decide
  have hacc1 : lubyAccepted (SimpleGraph.pathGraph 3) Finset.univ {1} = {1} := by decide
  have hnext1 : lubyNextActive (SimpleGraph.pathGraph 3) Finset.univ {1} = ∅ := by decide
  have hacc01 : lubyAccepted (SimpleGraph.pathGraph 3) Finset.univ {0, 1} = {1} := by decide
  refine ⟨?_, ?_, hacc0, hnext0, hacc1, hnext1, hacc01⟩
  · norm_num [lubyCandidateProbability, hd0]
  · norm_num [lubyCandidateProbability, hd1]

/-- A finite binary color is a fixed-width sequence of bits indexed from the least significant bit. -/
abbrev BitColor (k : ℕ) := Fin k → Bool

/-- The first index at which two unequal fixed-width binary colors differ. -/
noncomputable def firstDifference {k : ℕ} (x y : BitColor k) (hxy : x ≠ y) : Fin k := by
  classical
  let s := Finset.univ.filter (fun i : Fin k => x i ≠ y i)
  have hs : s.Nonempty := by
    by_contra hn
    apply hxy
    funext i
    by_contra hne
    exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  exact s.min' hs

theorem firstDifference_spec {k : ℕ} (x y : BitColor k) (hxy : x ≠ y) :
    x (firstDifference x y hxy) ≠ y (firstDifference x y hxy) ∧
      ∀ j, j < firstDifference x y hxy → x j = y j := by
  classical
  let s := Finset.univ.filter (fun i : Fin k => x i ≠ y i)
  have hs : s.Nonempty := by
    by_contra hn
    apply hxy
    funext i
    by_contra hne
    exact hn ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  have hmem : firstDifference x y hxy ∈ s := by
    exact Finset.min'_mem s hs
  constructor
  · exact (Finset.mem_filter.mp hmem).2
  · intro j hj
    by_contra hne
    have hjmem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    have hle : firstDifference x y hxy ≤ j := Finset.min'_le s j hjmem
    exact (not_lt_of_ge hle) hj

/-- Cole--Vishkin's local color after comparing a color to its oriented successor. -/
noncomputable def bitDifferenceColor {k : ℕ} (x y : BitColor k) (hxy : x ≠ y) : Fin k × Bool :=
  (firstDifference x y hxy, x (firstDifference x y hxy))

/-- The bit-index witness forces adjacent outputs to differ when the two old colors differ. -/
theorem bitDifferenceColor_ne {k : ℕ} (x y z : BitColor k)
    (hxy : x ≠ y) (hyz : y ≠ z) :
    bitDifferenceColor x y hxy ≠ bitDifferenceColor y z hyz := by
  intro h
  have hi : firstDifference x y hxy = firstDifference y z hyz := congrArg Prod.fst h
  have hb : x (firstDifference x y hxy) = y (firstDifference y z hyz) := congrArg Prod.snd h
  rw [← hi] at hb
  exact (firstDifference_spec x y hxy).1 hb

end DiscreteMathematics.SymmetryBreaking

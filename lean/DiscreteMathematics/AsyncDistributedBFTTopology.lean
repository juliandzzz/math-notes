module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace DiscreteMathematics.AsyncDistributedBFTTopology

open Finset

/-!
Finite abstractions for quorum intersection, the FLP critical-configuration
argument, CAS consensus, and the parity core of Sperner's lemma.
-/

/-! ## Byzantine quorum intersection and safety -/

/-- Two quorums of size at least `n - f` intersect in at least `n - 2f`
processes, and that intersection contains a process outside every fault set
of size at most `f`, provided `n ≥ 3f + 1`. -/
@[book_ref "p12-adt-prop-quorum"]
theorem byzantineQuorumIntersection
    {n f : ℕ} (hn : 3 * f + 1 ≤ n)
    (Q₁ Q₂ F : Finset (Fin n))
    (hQ₁ : n - f ≤ Q₁.card) (hQ₂ : n - f ≤ Q₂.card)
    (hF : F.card ≤ f) :
    1 ≤ ((Q₁ ∩ Q₂) \ F).card ∧
      n - 2 * f ≤ (Q₁ ∩ Q₂).card ∧ f + 1 ≤ n - 2 * f ∧
        f + 1 ≤ (Q₁ ∩ Q₂).card := by
  classical
  have hunion : (Q₁ ∪ Q₂).card ≤ n := by
    calc
      (Q₁ ∪ Q₂).card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have hcount := Finset.card_union_add_card_inter Q₁ Q₂
  have hintersection : n - 2 * f ≤ (Q₁ ∩ Q₂).card := by omega
  have hthreshold : f + 1 ≤ n - 2 * f := by omega
  have hstrict : f + 1 ≤ (Q₁ ∩ Q₂).card := by omega
  have hh : ((Q₁ ∩ Q₂) \ F).Nonempty := by
    by_contra hempty
    have hsub : Q₁ ∩ Q₂ ⊆ F := by
      intro p hp
      by_contra hpF
      apply hempty
      exact ⟨p, Finset.mem_sdiff.mpr ⟨hp, hpF⟩⟩
    have hcard := Finset.card_le_card hsub
    omega
  have hhonest : 1 ≤ ((Q₁ ∩ Q₂) \ F).card := by
    have hpos := Finset.card_pos.mpr hh
    omega
  exact ⟨hhonest, hintersection, hthreshold, hstrict⟩

/-- A single-vote rule for honest processes plus quorum intersection excludes
two conflicting certificates in one view. -/
@[book_ref "p12-adt-thm-bft-invariants"]
theorem noConflictingHonestQuorums
    {n f : ℕ} (hn : 3 * f + 1 ≤ n)
    (F Q₀ Q₁ : Finset (Fin n))
    (hQ₀ : n - f ≤ Q₀.card) (hQ₁ : n - f ≤ Q₁.card)
    (hF : F.card ≤ f)
    (hSingleVote : ∀ p, p ∉ F → p ∈ Q₀ → p ∈ Q₁ → False) : False := by
  have hcard := (byzantineQuorumIntersection hn Q₀ Q₁ F hQ₀ hQ₁ hF).1
  have hpos : 0 < ((Q₀ ∩ Q₁) \ F).card := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  rcases Finset.mem_sdiff.mp hp with ⟨hpBoth, hpHonest⟩
  rcases Finset.mem_inter.mp hpBoth with ⟨hp₀, hp₁⟩
  exact hSingleVote p hpHonest hp₀ hp₁

/-! ## FLP: adjacent initial valencies and commuting deciding steps -/

/-- A configuration is `v`-valent when only `v` remains reachable. -/
@[book_ref "p12-adt-ki-bivalency"]
def IsValent {C : Type*} (decisions : C → Finset Bool) (c : C) (v : Bool) : Prop :=
  decisions c = {v}

/-- A configuration is bivalent when either binary decision remains possible. -/
@[book_ref "p12-adt-ki-bivalency"]
def IsBivalent {C : Type*} (decisions : C → Finset Bool) (c : C) : Prop :=
  false ∈ decisions c ∧ true ∈ decisions c

/-- Commuting steps cannot lead from one critical configuration to opposite
univalent configurations: the two post-step configurations would be equal. -/
@[book_ref "p12-adt-lem-commutativity"]
theorem commutingDecidingStepsContradict
    {C : Type*} (decisions : C → Finset Bool) (c : C) (step₀ step₁ : C → C)
    (hcommute : step₁ (step₀ c) = step₀ (step₁ c))
    (hzero : decisions (step₁ (step₀ c)) = {false})
    (hone : decisions (step₀ (step₁ c)) = {true}) : False := by
  have hmem : false ∈ decisions (step₁ (step₀ c)) := by rw [hzero]; simp
  have hnot : false ∉ decisions (step₀ (step₁ c)) := by rw [hone]; simp
  apply hnot
  rw [hcommute] at hmem
  exact hmem

/-- The input vector with the first `k` process IDs set to `true`. -/
def prefixInput {n : ℕ} (k : ℕ) (i : Fin n) : Bool :=
  if i.val < k then true else false

/-- Validity and termination force the only decision on a uniform input to be
that input value. -/
lemma constantInputDecisionSet {n : ℕ}
    (decisions : (Fin n → Bool) → Finset Bool)
    (hvalid : ∀ input value, value ∈ decisions input → ∃ i, value = input i)
    (hterminates : ∀ input, (decisions input).Nonempty) (b : Bool) :
    decisions (fun _ : Fin n => b) = {b} := by
  classical
  ext value
  constructor
  · intro hvalue
    obtain ⟨i, hi⟩ := hvalid _ _ hvalue
    exact Finset.mem_singleton.mpr (by simpa using hi)
  · intro hvalue
    have hvalueEq : value = b := Finset.mem_singleton.mp hvalue
    subst value
    obtain ⟨d, hd⟩ := hterminates (fun _ : Fin n => b)
    obtain ⟨i, hi⟩ := hvalid _ _ hd
    have hdb : d = b := by simpa using hi
    simpa [hdb] using hd

/-- Along the binary sequence from `v 0 = false` to `v n = true`, some
adjacent pair changes from zero-valent to one-valent. -/
lemma existsFalseToTrueStep (n : ℕ) (hn : 0 < n) (v : ℕ → Bool)
    (hzero : v 0 = false) (hone : v n = true) :
    ∃ k, k < n ∧ v k = false ∧ v (k + 1) = true := by
  induction n generalizing v with
  | zero => omega
  | succ n ih =>
      cases hnext : v 1 with
      | true => exact ⟨0, by omega, hzero, hnext⟩
      | false =>
          cases n with
          | zero =>
              have hone' : v 1 = true := by simpa using hone
              rw [hnext] at hone'
              contradiction
          | succ m =>
              have htailZero : (fun k : ℕ => v (k + 1)) 0 = false := by simpa using hnext
              have htailOne : (fun k : ℕ => v (k + 1)) (m + 1) = true := by
                simpa [Nat.succ_eq_add_one, Nat.add_assoc] using hone
              obtain ⟨k, hk, hkzero, hkone⟩ := ih (by omega) (fun k : ℕ => v (k + 1)) htailZero htailOne
              refine ⟨k + 1, by omega, ?_, ?_⟩
              · simpa using hkzero
              · simpa [Nat.add_assoc] using hkone

/-- If a deterministic consensus protocol terminates, is valid, and every
initial configuration is univalent, there are adjacent initial inputs with
opposite valencies. The adjacent vectors differ only at process `k`. -/
@[book_ref "p12-adt-lem-flp-initial"]
theorem adjacentOppositeInitialValencies
    {n : ℕ} (hn : 2 ≤ n)
    (decisions : (Fin n → Bool) → Finset Bool)
    (hvalid : ∀ input value, value ∈ decisions input → ∃ i, value = input i)
    (hterminates : ∀ input, (decisions input).Nonempty)
    (hunivalent : ∀ input, ∃ value, decisions input = {value}) :
    ∃ k, k < n ∧ decisions (prefixInput k) = {false} ∧
      decisions (prefixInput (k + 1)) = {true} ∧
      ∀ i : Fin n, (prefixInput k i ≠ prefixInput (k + 1) i ↔ i.val = k) := by
  let value : ℕ → Bool := fun k => Classical.choose (hunivalent (prefixInput k))
  have hchosen (k : ℕ) : decisions (prefixInput k) = {value k} :=
    Classical.choose_spec (hunivalent (prefixInput k))
  have hzeroInput : prefixInput 0 = (fun _ : Fin n => false) := by
    funext i
    simp [prefixInput]
  have honeInput : prefixInput n = (fun _ : Fin n => true) := by
    funext i
    simp [prefixInput, i.isLt]
  have hzeroSet : decisions (prefixInput 0) = {false} := by
    rw [hzeroInput]
    exact constantInputDecisionSet decisions hvalid hterminates false
  have honeSet : decisions (prefixInput n) = {true} := by
    rw [honeInput]
    exact constantInputDecisionSet decisions hvalid hterminates true
  have hzero : value 0 = false := by
    have hmem : value 0 ∈ decisions (prefixInput 0) := by rw [hchosen 0]; simp
    rw [hzeroSet] at hmem
    exact Finset.mem_singleton.mp hmem
  have hone : value n = true := by
    have hmem : value n ∈ decisions (prefixInput n) := by rw [hchosen n]; simp
    rw [honeSet] at hmem
    exact Finset.mem_singleton.mp hmem
  obtain ⟨k, hk, hkzero, hknext⟩ := existsFalseToTrueStep n (by omega) value hzero hone
  refine ⟨k, hk, ?_, ?_, ?_⟩
  · rw [hchosen k, hkzero]
  · rw [hchosen (k + 1), hknext]
  · intro i
    by_cases hlt : i.val < k
    · have hlt' : i.val < k + 1 := Nat.lt_succ_of_lt hlt
      have hne : i.val ≠ k := Nat.ne_of_lt hlt
      simp [prefixInput, hlt, hlt', hne]
    · by_cases heq : i.val = k
      · simp [prefixInput, heq]
      · have hgt : k < i.val := by omega
        have hnlt' : ¬ i.val < k + 1 := Nat.not_lt_of_ge (Nat.succ_le_of_lt hgt)
        simp [prefixInput, hlt, heq, hnlt']

/-! ## Compare-and-swap consensus -/

/-- Atomic CAS on an initially empty register: the first invocation installs
its proposal; every later invocation returns the installed proposal. -/
def casTransition {α : Type*} : Option α → α → Option α × α
  | none, proposed => (some proposed, proposed)
  | some winner, _ => (some winner, winner)

/-- Execute a linearized schedule of CAS proposals and record every decision. -/
def casRun {α : Type*} : Option α → List α → Option α × List α
  | state, [] => (state, [])
  | state, proposed :: rest =>
      let (state', decision) := casTransition state proposed
      let (finalState, decisions) := casRun state' rest
      (finalState, decision :: decisions)

lemma casRun_of_winner {α : Type*} (winner : α) (proposals : List α) :
    casRun (some winner) proposals = (some winner, List.replicate proposals.length winner) := by
  induction proposals with
  | nil => rfl
  | cons proposed rest ih => simp [casRun, casTransition, ih, List.replicate_succ]

lemma casRun_of_nonempty {α : Type*} (proposals : List α)
    (hne : proposals ≠ []) :
    ∃ winner, casRun (none : Option α) proposals =
      (some winner, List.replicate proposals.length winner) ∧ winner ∈ proposals := by
  cases proposals with
  | nil => contradiction
  | cons proposed rest =>
      refine ⟨proposed, ?_, by simp⟩
      simp [casRun, casTransition, casRun_of_winner, List.replicate_succ]

/-- CAS consensus is valid and agreeing for any nonempty schedule of process
invocations. The wrapper uses a complete, duplicate-free process order, so it
also covers every `n ≥ 1` process exactly once. -/
@[book_ref "p12-adt-prop-herlihy-hierarchy"]
theorem casConsensusValidityAgreement
    {n : ℕ} {α : Type*} [DecidableEq α] (hn : 0 < n)
    (input : Fin n → α) (order : List (Fin n))
    (_hNodup : order.Nodup) (hComplete : ∀ p, p ∈ order) :
    ∃ winner, (casRun (none : Option α) (order.map input)).1 = some winner ∧
      winner ∈ Finset.univ.image input ∧
      ∀ d ∈ (casRun (none : Option α) (order.map input)).2, d = winner := by
  let firstProcess : Fin n := ⟨0, by omega⟩
  have hFirst : firstProcess ∈ order := hComplete firstProcess
  have hproposals : order.map input ≠ [] := by
    intro hnil
    have hmem : input firstProcess ∈ order.map input := List.mem_map.mpr ⟨firstProcess, hFirst, rfl⟩
    simp [hnil] at hmem
  obtain ⟨winner, hrun, hmem⟩ := casRun_of_nonempty (order.map input) hproposals
  refine ⟨winner, ?_, ?_, ?_⟩
  · rw [hrun]
  · obtain ⟨p, hp, hvalue⟩ := List.mem_map.mp hmem
    rw [← hvalue]
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
  · intro d hd
    rw [hrun] at hd
    simp at hd
    exact hd.2

/-! ## One- and two-dimensional Sperner parity -/

/-- Number of bichromatic edges along a path beginning at `start`. -/
def transitionCountFrom (start : Bool) : List Bool → ℕ
  | [] => 0
  | next :: rest => (if start = next then 0 else 1) + transitionCountFrom next rest

/-- Last vertex color on a path, including its specified starting color. -/
def pathLast (start : Bool) : List Bool → Bool
  | [] => start
  | next :: rest => pathLast next rest

lemma transitionCountFrom_parity (start : Bool) (path : List Bool) :
    transitionCountFrom start path % 2 = if start = pathLast start path then 0 else 1 := by
  induction path generalizing start with
  | nil => simp [transitionCountFrom, pathLast]
  | cons nxt rest ih =>
      have hrec := ih nxt
      rw [transitionCountFrom, pathLast, Nat.add_mod]
      cases hlast : pathLast nxt rest <;> cases start <;> cases nxt <;>
        simp_all

/-- The one-dimensional Sperner parity theorem: a path whose endpoints have
opposite labels has an odd number of bichromatic edges. -/
@[book_ref "p12-adt-thm-sperner"]
theorem spernerOneDimensionalParity (path : List Bool)
    (hend : pathLast false path = true) :
    transitionCountFrom false path % 2 = 1 := by
  have h := transitionCountFrom_parity false path
  rw [hend] at h
  simpa using h

/-- The three possible Sperner colors on a 2-simplex. -/
inductive SpernerColor3 where
  | zero | one | two
  deriving DecidableEq

/-- The colors on the three vertices of one small triangle. -/
structure TriangleColoring where
  a : SpernerColor3
  b : SpernerColor3
  c : SpernerColor3
  deriving DecidableEq

def isZeroOneDoor (a b : SpernerColor3) : Bool :=
  decide ((a = .zero ∧ b = .one) ∨ (a = .one ∧ b = .zero))

def triangleDoorDegree (colors : TriangleColoring) : ℕ :=
  (if isZeroOneDoor colors.a colors.b = true then 1 else 0) +
    (if isZeroOneDoor colors.b colors.c = true then 1 else 0) +
    (if isZeroOneDoor colors.a colors.c = true then 1 else 0)

def trianglePanchromatic (colors : TriangleColoring) : Bool :=
  decide (colors.a ≠ colors.b ∧ colors.b ≠ colors.c ∧ colors.a ≠ colors.c)

lemma triangleDoorDegree_odd_iff_panchromatic (colors : TriangleColoring) :
    triangleDoorDegree colors % 2 = 1 ↔ trianglePanchromatic colors = true := by
  cases colors with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

/-- Marked-edge incidences counted from the triangle side. -/
def markedTriangleDegree {T E : Type*} (markedEdges : Finset E)
    (incident : T → E → Bool) (triangle : T) : ℕ :=
  ∑ edge ∈ markedEdges, if incident triangle edge then 1 else 0

/-- The number of incident triangles counted at one marked edge. -/
def markedEdgeMultiplicity {T E : Type*} (triangles : Finset T)
    (incident : T → E → Bool) (edge : E) : ℕ :=
  ∑ triangle ∈ triangles, if incident triangle edge then 1 else 0

lemma markedIncidence_doubleCount {T E : Type*} (triangles : Finset T)
    (markedEdges : Finset E) (incident : T → E → Bool) :
    (∑ triangle ∈ triangles, markedTriangleDegree markedEdges incident triangle) =
      ∑ edge ∈ markedEdges, markedEdgeMultiplicity triangles incident edge := by
  simp only [markedTriangleDegree, markedEdgeMultiplicity]
  exact Finset.sum_comm

/-- Modulo two, a finite sum is the parity of the number of odd summands. -/
lemma sum_mod_two_eq_oddCount {α : Type*} [DecidableEq α] (s : Finset α)
    (degree : α → ℕ) :
    (∑ x ∈ s, degree x) % 2 =
      (s.filter (fun x => degree x % 2 = 1)).card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      by_cases hodd : degree a % 2 = 1
      · have hnot : a ∉ s.filter (fun x => degree x % 2 = 1) := by simp [ha]
        simp [Finset.sum_insert ha, Finset.filter_insert, hodd, hnot, ih, Nat.add_mod]; omega
      · have hmod : degree a % 2 = 0 := by omega
        simp [Finset.sum_insert ha, Finset.filter_insert, hmod, ih, Nat.add_mod]

/-- Abstract 2D Sperner parity for a finite triangulation. `incident` is the
triangle-edge incidence relation, and `markedEdges` are the doors colored
{0,1}. Interior marked edges have even incidence; boundary doors have odd
incidence. The boundary is a 1D Sperner path, so its door count is odd. -/
@[book_ref "p12-adt-thm-sperner"]
theorem spernerTwoDimensionalParity {T E : Type*} [DecidableEq T] [DecidableEq E]
    (triangles : Finset T) (markedEdges boundaryMarkedEdges : Finset E)
    (incident : T → E → Bool) (colors : T → TriangleColoring)
    (boundaryPath : List Bool)
    (hBoundarySubset : boundaryMarkedEdges ⊆ markedEdges)
    (hBoundaryEnd : pathLast false boundaryPath = true)
    (hBoundaryCount : boundaryMarkedEdges.card = transitionCountFrom false boundaryPath)
    (hTriangleColors : ∀ t ∈ triangles,
      markedTriangleDegree markedEdges incident t = triangleDoorDegree (colors t))
    (hEdgeIncidence : ∀ e ∈ markedEdges,
      markedEdgeMultiplicity triangles incident e % 2 = 1 ↔ e ∈ boundaryMarkedEdges) :
    (triangles.filter (fun t => trianglePanchromatic (colors t) = true)).card % 2 = 1 := by
  classical
  have hBoundaryOdd : boundaryMarkedEdges.card % 2 = 1 := by
    rw [hBoundaryCount]
    exact spernerOneDimensionalParity boundaryPath hBoundaryEnd
  have hLocal : ∀ t ∈ triangles,
      markedTriangleDegree markedEdges incident t % 2 = 1 ↔ trianglePanchromatic (colors t) = true := by
    intro t ht
    rw [hTriangleColors t ht]
    exact triangleDoorDegree_odd_iff_panchromatic (colors t)
  have hTriangleFilter :
      triangles.filter (fun t => markedTriangleDegree markedEdges incident t % 2 = 1) =
        triangles.filter (fun t => trianglePanchromatic (colors t) = true) := by
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ht, hodd⟩
      exact ⟨ht, (hLocal t ht).mp hodd⟩
    · rintro ⟨ht, hpan⟩
      exact ⟨ht, (hLocal t ht).mpr hpan⟩
  have hEdgeFilter :
      markedEdges.filter (fun e => markedEdgeMultiplicity triangles incident e % 2 = 1) =
        boundaryMarkedEdges := by
    ext e
    constructor
    · intro he
      rcases Finset.mem_filter.mp he with ⟨he, hodd⟩
      exact (hEdgeIncidence e he).mp hodd
    · intro he
      have heMarked := hBoundarySubset he
      exact Finset.mem_filter.mpr ⟨heMarked, (hEdgeIncidence e heMarked).mpr he⟩
  have hTriangleSum := sum_mod_two_eq_oddCount triangles (markedTriangleDegree markedEdges incident)
  have hEdgeSum := sum_mod_two_eq_oddCount markedEdges (markedEdgeMultiplicity triangles incident)
  rw [hTriangleFilter] at hTriangleSum
  rw [hEdgeFilter] at hEdgeSum
  have hDouble := markedIncidence_doubleCount triangles markedEdges incident
  calc
    (triangles.filter (fun t => trianglePanchromatic (colors t))).card % 2 =
        (∑ t ∈ triangles, markedTriangleDegree markedEdges incident t) % 2 := hTriangleSum.symm
    _ = (∑ e ∈ markedEdges, markedEdgeMultiplicity triangles incident e) % 2 := by rw [hDouble]
    _ = boundaryMarkedEdges.card % 2 := hEdgeSum
    _ = 1 := hBoundaryOdd

end DiscreteMathematics.AsyncDistributedBFTTopology

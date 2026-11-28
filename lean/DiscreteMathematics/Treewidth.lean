module

public import Mathlib
public meta import WebMeta



@[expose] public section

open SimpleGraph

universe u v

namespace DiscreteMathematics.Treewidth

/-- A finite vertex set is connected in `G` when every pair can be joined by a walk whose vertices stay in the set. This is connectivity of the induced subgraph, not merely connectivity in the ambient graph. -/
def ConnectedOn {V : Type u} [DecidableEq V] (G : SimpleGraph V) (C : Finset V) : Prop :=
  C.Nonempty ∧ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ C

/-- A component of the graph after deleting `S`, represented as a maximal nonempty connected vertex set disjoint from `S`. -/
def IsComponentAfterRemoval {V : Type u} [DecidableEq V] (G : SimpleGraph V)
    (S C : Finset V) : Prop :=
  ConnectedOn G C ∧ Disjoint C S ∧
    ∀ D : Finset V, ConnectedOn G D → Disjoint D S → C ⊆ D → D ⊆ C

/-- The total weight of a finite vertex set. -/
def vertexWeight {V : Type u} [Fintype V] (w : V → NNReal) (S : Finset V) : NNReal :=
  ∑ v ∈ S, w v

/-- A separator is balanced exactly when every component left after its deletion has at most half of the total vertex weight. Nonnegative real weights are represented by `NNReal`. -/
@[book_ref "dm-tw-def-separator"]
def IsBalancedSeparator {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → NNReal) (S : Finset V) : Prop :=
  ∀ C : Finset V, IsComponentAfterRemoval G S C →
    vertexWeight w C ≤ vertexWeight w Finset.univ / 2

/-- A tree decomposition has vertex and edge coverage, and the bags containing a fixed vertex contain every vertex on every simple tree path between them. -/
structure TreeDecomposition {V : Type u} [Fintype V] [DecidableEq V]
    {α : Type v} (G : SimpleGraph V) (T : SimpleGraph α) [Fintype α] [DecidableEq α] where
  isTree : T.IsTree
  bags : α → Finset V
  vertex_cover : ∀ v, ∃ t, v ∈ bags t
  edge_cover : ∀ ⦃x y⦄, G.Adj x y → ∃ t, x ∈ bags t ∧ y ∈ bags t
  running_intersection : ∀ ⦃t s⦄ (v : V), v ∈ bags t → v ∈ bags s →
    ∀ p : T.Walk t s, p.IsPath → ∀ x ∈ p.support, v ∈ bags x

namespace TreeDecomposition

/-- The maximum bag size minus one. For a tree decomposition this is its width. -/
def width {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T : SimpleGraph α} [Fintype α] [DecidableEq α] (D : TreeDecomposition G T) : ℕ :=
  (Finset.univ.sup fun t : α => (D.bags t).card) - 1

/-- Every bag has size at most one plus the decomposition width. -/
theorem bagCard_le_width_add_one {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T : SimpleGraph α} [Fintype α] [DecidableEq α] (D : TreeDecomposition G T) (t : α) :
    (D.bags t).card ≤ D.width + 1 := by
  have hsup : (D.bags t).card ≤ Finset.univ.sup (fun s : α => (D.bags s).card) :=
    Finset.le_sup (f := fun s : α => (D.bags s).card) (Finset.mem_univ t)
  unfold width
  omega

/-! The occurrence nodes of a vertex form a connected subtree, directly by the running-intersection condition. -/
theorem occurrence_walk {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {α : Type v} [Fintype α] [DecidableEq α]
    {T : SimpleGraph α} (D : TreeDecomposition G T) (x : V) {a b : α}
    (ha : x ∈ D.bags a) (hb : x ∈ D.bags b) :
    ∃ p : T.Walk a b, ∀ z ∈ p.support, x ∈ D.bags z := by
  obtain ⟨p, hp, _⟩ := D.isTree.existsUnique_path a b
  exact ⟨p, fun z hz => D.running_intersection x ha hb p hp z hz⟩
/-- Decomposition-tree nodes whose bags meet a specified vertex set. -/
noncomputable def nodesMeeting {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T : SimpleGraph α} [Fintype α] [DecidableEq α] (D : TreeDecomposition G T)
    (X : Finset V) : Finset α := by
  classical
  exact Finset.univ.filter fun t => ∃ x ∈ X, x ∈ D.bags t

/-- A graph walk supported on `X` lifts to a tree walk through bags meeting `X`. -/
private theorem liftWalk {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {α : Type v} [Fintype α] [DecidableEq α] {T : SimpleGraph α}
    (D : TreeDecomposition G T) (X : Finset V) {x y : V}
    (p : G.Walk x y) (hp : ∀ z ∈ p.support, z ∈ X)
    {a b : α} (ha : x ∈ D.bags a) (hb : y ∈ D.bags b) :
    ∃ q : T.Walk a b, ∀ t ∈ q.support, ∃ z, z ∈ X ∧ z ∈ D.bags t := by
  induction p generalizing a b with
  | nil =>
      rename_i u
      have huX : u ∈ X := hp u (by simp)
      obtain ⟨q, hq⟩ := D.occurrence_walk u ha hb
      exact ⟨q, fun t ht => ⟨u, huX, hq t ht⟩⟩
  | @cons u v w huv p ih =>
      have huX : u ∈ X := hp u (by simp [SimpleGraph.Walk.support_cons])
      have hvX : v ∈ X := hp v (by simp [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.start_mem_support])
      have htail : ∀ z ∈ p.support, z ∈ X := by
        intro z hz
        exact hp z (by simp [SimpleGraph.Walk.support_cons, hz])
      obtain ⟨c, hcu, hcv⟩ := D.edge_cover huv
      obtain ⟨q₁, hq₁⟩ := D.occurrence_walk u ha hcu
      obtain ⟨q₂, hq₂⟩ := ih htail (a := c) (b := b) hcv hb
      refine ⟨q₁.append q₂, ?_⟩
      intro t ht
      have ht' : t ∈ q₁.support ∨ t ∈ q₂.support.tail := by
        simpa [SimpleGraph.Walk.support_append] using ht
      rcases ht' with hleft | hright
      · exact ⟨u, huX, hq₁ t hleft⟩
      · exact hq₂ t (List.mem_of_mem_tail hright)

/-- If `X` is connected, the nodes whose bags meet `X` form a connected subtree. -/
theorem nodesMeeting_connected {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T : SimpleGraph α} [Fintype α] [DecidableEq α] (D : TreeDecomposition G T)
    (X : Finset V) (hX : ConnectedOn G X) : ConnectedOn T (D.nodesMeeting X) := by
  classical
  refine ⟨?_, ?_⟩
  · rcases hX.1 with ⟨x, hx⟩
    obtain ⟨t, hxt⟩ := D.vertex_cover x
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hxt⟩⟩
  · intro a ha b hb
    rcases (Finset.mem_filter.mp ha).2 with ⟨x, hxX, hxa⟩
    rcases (Finset.mem_filter.mp hb).2 with ⟨y, hyX, hyb⟩
    obtain ⟨p, hp⟩ := hX.2 hxX hyX
    obtain ⟨q, hq⟩ := D.liftWalk X p hp hxa hyb
    exact ⟨q, fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq t ht⟩⟩
/-- Touching connected graph sets have intersecting subtrees of decomposition bags. -/
theorem nodesMeeting_intersect_of_touches {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {T : SimpleGraph α} [Fintype α] [DecidableEq α] (D : TreeDecomposition G T)
    (X Y : Finset V)
    (hXY : (X ∩ Y).Nonempty ∨ ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y) :
    (D.nodesMeeting X ∩ D.nodesMeeting Y).Nonempty := by
  classical
  rcases hXY with ⟨x, hx⟩ | ⟨x, hxX, y, hyY, hxy⟩
  · have hxX : x ∈ X := (Finset.mem_inter.mp hx).1
    have hxY : x ∈ Y := (Finset.mem_inter.mp hx).2
    obtain ⟨t, hxt⟩ := D.vertex_cover x
    refine ⟨t, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxX, hxt⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxY, hxt⟩
  · obtain ⟨t, hxt, hyt⟩ := D.edge_cover hxy
    refine ⟨t, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxX, hxt⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hyY, hyt⟩
end TreeDecomposition

/-- Every simple path in a tree is a shortest path between its endpoints. -/
theorem treePath_length_eq_dist {α : Type v} [DecidableEq α] (T : SimpleGraph α)
    (hT : T.IsTree) {a b : α} (p : T.Walk a b) (hp : p.IsPath) :
    p.length = T.dist a b := by
  obtain ⟨q, hq, hqLen⟩ := hT.connected.exists_path_of_dist a b
  let pPath : T.Path a b := ⟨p, hp⟩
  let qPath : T.Path a b := ⟨q, hq⟩
  have hEq : pPath = qPath :=
    @Subsingleton.elim (T.Path a b) (hT.isAcyclic.subsingleton_path a b) pPath qPath
  have hWalk : p = q := congrArg Subtype.val hEq
  rw [hWalk, hqLen]

/-- The start of a simple walk does not reappear in the tail of its support. -/
theorem path_start_not_mem_tail {α : Type v} {T : SimpleGraph α} {a b : α}
    (p : T.Walk a b) (hp : p.IsPath) : a ∉ p.support.tail := by
  cases p with
  | nil => simp
  | @cons a b c h q =>
      have hNodup : (a :: q.support).Nodup := by
        simpa [SimpleGraph.Walk.support_cons] using hp.support_nodup
      exact (List.nodup_cons.mp hNodup).1

/-- Every nonterminal vertex of a simple root-to-node path is strictly closer to the root. -/
theorem dist_lt_of_mem_path_not_end {α : Type v} [DecidableEq α] {T : SimpleGraph α}
    (hT : T.IsTree) {r t z : α} (p : T.Walk r t) (hp : p.IsPath)
    (hz : z ∈ p.support) (hzt : z ≠ t) : T.dist r z < T.dist r t := by
  have hpref := treePath_length_eq_dist T hT (p.takeUntil z hz) (hp.takeUntil hz)
  have hfull := treePath_length_eq_dist T hT p hp
  calc
    T.dist r z = (p.takeUntil z hz).length := hpref.symm
    _ < p.length := SimpleGraph.Walk.length_takeUntil_lt_length hz hzt
    _ = T.dist r t := hfull

/-- For a connected vertex set, the path from the root to a minimum-depth bag can be continued into the set without revisiting the root prefix. -/
theorem connectedSet_rooted_path_decomposition {α : Type v} [DecidableEq α]
    (T : SimpleGraph α) (hT : T.IsTree) (r : α) (S : Finset α)
    (hS : ConnectedOn T S) (t : α) (ht : t ∈ S)
    (hmin : ∀ z ∈ S, T.dist r t ≤ T.dist r z) {x : α} (hx : x ∈ S) :
    ∃ p : T.Walk r t, ∃ q : T.Walk t x, p.IsPath ∧ q.IsPath ∧
      (∀ z ∈ q.support, z ∈ S) ∧ (p.append q).IsPath := by
  obtain ⟨p, hp, _⟩ := hT.existsUnique_path r t
  obtain ⟨q, hq⟩ := hS.2 ht hx
  let qPath : T.Walk t x := q.toPath
  have hqPath : qPath.IsPath := q.toPath.property
  have hqSupport : ∀ z ∈ qPath.support, z ∈ S := by
    intro z hz
    exact hq z (SimpleGraph.Walk.support_toPath_subset_support q hz)
  have hinter : ∀ z, z ∈ p.support → z ∈ qPath.support → z = t := by
    intro z hpz hqz
    by_cases hzt : z = t
    · exact hzt
    · have hlt := dist_lt_of_mem_path_not_end hT p hp hpz hzt
      have hminz := hmin z (hqSupport z hqz)
      omega
  have hdis : p.support.Disjoint qPath.support.tail := by
    intro z hpz hqtail
    have hqz : z ∈ qPath.support := List.mem_of_mem_tail hqtail
    have hzt : z ≠ t := by
      intro hz
      subst z
      exact path_start_not_mem_tail qPath hqPath hqtail
    exact hzt (hinter z hpz hqz)
  refine ⟨p, qPath, hp, hqPath, hqSupport, ?_⟩
  exact (SimpleGraph.Walk.isPath_append p qPath).mpr ⟨hp, hqPath.tail, hdis⟩

/-- The finite Helly property for connected vertex sets of a tree. -/
theorem finiteTree_connected_sets_helly {α : Type v} [Fintype α] [DecidableEq α]
    (T : SimpleGraph α) (hT : T.IsTree) (F : Finset (Finset α))
    (hnonempty : ∀ S ∈ F, S.Nonempty)
    (hconnected : ∀ S ∈ F, ConnectedOn T S)
    (hpairwise : ∀ S ∈ F, ∀ U ∈ F, (S ∩ U).Nonempty) :
    ∃ t, ∀ S ∈ F, t ∈ S := by
  classical
  have hα : Nonempty α := (SimpleGraph.isTree_iff_existsUnique_path (G := T)).mp hT |>.1
  let root : α := Classical.choice hα
  by_cases hF : F.Nonempty
  · let top : Finset α → α := fun S =>
      if hS : S.Nonempty then
        Classical.choose (Finset.exists_min_image S (fun z => T.dist root z) hS)
      else root
    have htopSpec : ∀ S ∈ F, top S ∈ S ∧ ∀ z ∈ S, T.dist root (top S) ≤ T.dist root z := by
      intro S hS
      dsimp [top]
      rw [dite_eq_left (hnonempty S hS)]
      exact Classical.choose_spec (Finset.exists_min_image S (fun z => T.dist root z) (hnonempty S hS))
    let depth : Finset α → ℕ := fun S => T.dist root (top S)
    obtain ⟨S₀, hS₀, hMax⟩ := Finset.exists_max_image F depth hF
    refine ⟨top S₀, ?_⟩
    intro S hS
    obtain ⟨x, hx⟩ := hpairwise S hS S₀ hS₀
    have hxS : x ∈ S := (Finset.mem_inter.mp hx).1
    have hxS₀ : x ∈ S₀ := (Finset.mem_inter.mp hx).2
    obtain ⟨p, q, hp, hq, hqS, hpq⟩ :=
      connectedSet_rooted_path_decomposition T hT root S (hconnected S hS)
        (top S) (htopSpec S hS).1 (htopSpec S hS).2 hxS
    obtain ⟨p₀, q₀, hp₀, hq₀, hq₀S, hp₀q₀⟩ :=
      connectedSet_rooted_path_decomposition T hT root S₀ (hconnected S₀ hS₀)
        (top S₀) (htopSpec S₀ hS₀).1 (htopSpec S₀ hS₀).2 hxS₀
    have hPathEq : (⟨p.append q, hpq⟩ : T.Path root x) = ⟨p₀.append q₀, hp₀q₀⟩ :=
      @Subsingleton.elim (T.Path root x) (hT.isAcyclic.subsingleton_path root x) _ _
    have hWalkEq : p.append q = p₀.append q₀ := congrArg Subtype.val hPathEq
    have hTopEnd : top S₀ ∈ p₀.support := SimpleGraph.Walk.end_mem_support p₀
    have hTopConcat₀ : top S₀ ∈ (p₀.append q₀).support :=
      SimpleGraph.Walk.support_subset_support_append_left p₀ q₀ hTopEnd
    have hTopConcat : top S₀ ∈ (p.append q).support := by
      rw [hWalkEq]
      exact hTopConcat₀
    rcases (SimpleGraph.Walk.mem_support_append_iff p q).mp hTopConcat with hpTop | hqTop
    · by_cases hEqTop : top S₀ = top S
      · simpa [hEqTop] using (htopSpec S hS).1
      · have hlt := dist_lt_of_mem_path_not_end hT p hp hpTop hEqTop
        have hMaxDist : T.dist root (top S) ≤ T.dist root (top S₀) := hMax S hS
        omega
    · exact hqS (top S₀) hqTop
  · refine ⟨root, ?_⟩
    intro S hS
    exact False.elim (hF ⟨S, hS⟩)

/-! Treewidth is the minimum width over finite tree decompositions. Restricting the node type to `Fin n` loses no decompositions, since a finite node type can be relabelled by its cardinality. -/
noncomputable def treewidth {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ n : ℕ, ∃ T : SimpleGraph (Fin n),
    ∃ D : TreeDecomposition G T, D.width ≤ k}

inductive NiceNodeKind where
  | leaf
  | introduce
  | forget
  | join
  deriving DecidableEq

/-! A nice decomposition records a rooted orientation of the decomposition tree and the four exact bag/child cases from the text. -/
@[book_ref "dm-tw-def-nice"]
structure NiceTreeDecomposition {V : Type u} [Fintype V] [DecidableEq V]
    {α : Type v} [Fintype α] [DecidableEq α] (G : SimpleGraph V) (T : SimpleGraph α) where
  decomposition : TreeDecomposition G T
  root : α
  children : α → Finset α
  root_has_no_parent : ∀ t, root ∉ children t
  edge_orientation : ∀ ⦃t s⦄, T.Adj t s ↔ s ∈ children t ∨ t ∈ children s
  unique_parent : ∀ ⦃s⦄, s ≠ root → ∃! t, s ∈ children t
  kind : α → NiceNodeKind
  leaf_rule : ∀ t, kind t = .leaf → children t = ∅ ∧ decomposition.bags t = ∅
  introduce_rule : ∀ t, kind t = .introduce →
    ∃ u, u ∈ children t ∧ children t = {u} ∧
      ∃ x, x ∉ decomposition.bags u ∧
        decomposition.bags t = insert x (decomposition.bags u)
  forget_rule : ∀ t, kind t = .forget →
    ∃ u, u ∈ children t ∧ children t = {u} ∧
      ∃ x, x ∈ decomposition.bags u ∧
        decomposition.bags t = (decomposition.bags u).erase x
  join_rule : ∀ t, kind t = .join →
    ∃ u w, u ≠ w ∧ children t = {u, w} ∧
      decomposition.bags t = decomposition.bags u ∧
      decomposition.bags t = decomposition.bags w

/-! The elimination ordering records each current graph, so its fill sets and width are defined from the actual elimination process rather than supplied as proxy data. -/
@[book_ref "dm-tw-def-elimination"]
structure EliminationOrdering {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) where
  order : Fin (Fintype.card V) ≃ V
  nonempty : 0 < Fintype.card V
  states : Fin (Fintype.card V + 1) → SimpleGraph V
  initial : states 0 = G
  step : ∀ i : Fin (Fintype.card V), ∀ x y : V,
    (states i.succ).Adj x y ↔
      x ≠ y ∧ x ≠ order i ∧ y ≠ order i ∧
        ((states i.castSucc).Adj x y ∨
          ((states i.castSucc).Adj x (order i) ∧ (states i.castSucc).Adj (order i) y))

namespace EliminationOrdering

/-- The later neighbors at a step are exactly the still uneliminated vertices adjacent to the current vertex. -/
noncomputable def laterNeighbors {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (E : EliminationOrdering G) (i : Fin (Fintype.card V)) : Finset V := by
  classical
  exact Finset.univ.filter fun x => i.val < (E.order.symm x).val ∧ (E.states i.castSucc).Adj (E.order i) x

/-- The filled graph consists of original edges and all pairs made adjacent when their earlier eliminated vertex is processed. -/
def fillGraphAdj {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (E : EliminationOrdering G) (x y : V) : Prop :=
  G.Adj x y ∨ (x ≠ y ∧ ∃ i : Fin (Fintype.card V),
    x ∈ E.laterNeighbors i ∧ y ∈ E.laterNeighbors i)

/-- The chordal completion produced by an elimination ordering. -/
def fillGraph {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (E : EliminationOrdering G) : SimpleGraph V where
  Adj := E.fillGraphAdj
  symm := ⟨by
    intro x y h
    rcases h with h | ⟨hne, i, hx, hy⟩
    · exact Or.inl (G.symm.symm x y h)
    · exact Or.inr ⟨hne.symm, i, hy, hx⟩⟩
  loopless := ⟨by
    intro x h
    rcases h with h | ⟨hne, _⟩
    · exact G.loopless.irrefl x h
    · exact hne rfl⟩

/-- The width of an elimination ordering is the largest later-neighbor set. -/
noncomputable def width {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (E : EliminationOrdering G) : ℕ := by
  classical
  exact Finset.univ.sup fun i : Fin (Fintype.card V) => (E.laterNeighbors i).card

end EliminationOrdering

/-- The cyclic successor index on a positive-length cycle. -/
def cycleSucc (n : ℕ) (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- A simple cycle of length at least three, with its cyclic edges explicitly present. -/
structure GraphCycle {V : Type u} (G : SimpleGraph V) (n : ℕ) where
  three_le : 3 ≤ n
  vertex : Fin n → V
  injective : Function.Injective vertex
  edge : ∀ i, G.Adj (vertex i) (vertex (cycleSucc n (by omega) i))

/-- Indices are nonconsecutive around a cycle. -/
def Nonconsecutive (n : ℕ) (hn : 0 < n) (i j : Fin n) : Prop :=
  i ≠ j ∧ j ≠ cycleSucc n hn i ∧ i ≠ cycleSucc n hn j

theorem positive_of_cycle_size (n : ℕ) (h : 4 ≤ n) : 0 < n := by omega

/-- A graph is chordal when every simple cycle of length at least four has an edge between two nonconsecutive vertices. -/
@[book_ref "dm-tw-def-chordal"]
def IsChordal {V : Type u} (G : SimpleGraph V) : Prop :=
  ∀ (n : ℕ) (hn : 4 ≤ n), ∀ c : GraphCycle G n,
    ∃ i j, Nonconsecutive n (positive_of_cycle_size n hn) i j ∧
      G.Adj (c.vertex i) (c.vertex j)

/-- An ordering is perfect-elimination exactly when each vertex's later neighbors form a clique. -/
@[book_ref "dm-tw-def-chordal"]
structure PerfectEliminationOrdering {V : Type u} [Fintype V]
    (G : SimpleGraph V) where
  order : Fin (Fintype.card V) ≃ V
  later_neighbors_form_clique : ∀ i, ∀ x y : V,
    i.val < (order.symm x).val → i.val < (order.symm y).val →
    G.Adj (order i) x → G.Adj (order i) y → x ≠ y → G.Adj x y

/-- Two vertex sets touch when they intersect or an edge joins them. -/
def Touches {V : Type u} [DecidableEq V] (G : SimpleGraph V)
    (X Y : Finset V) : Prop :=
  (X ∩ Y).Nonempty ∨ ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y

/-- A bramble is a finite family of pairwise touching nonempty connected vertex sets. -/
@[book_ref "dm-tw-def-bramble"]
def IsBramble {V : Type u} [DecidableEq V] (G : SimpleGraph V)
    (B : Finset (Finset V)) : Prop :=
  ∀ X ∈ B, X.Nonempty ∧ ConnectedOn G X ∧ ∀ Y ∈ B, Touches G X Y

/-- A hitting set meets every member of a bramble. -/
@[book_ref "dm-tw-def-bramble"]
def IsHittingSet {V : Type u} [DecidableEq V]
    (B : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ X ∈ B, (S ∩ X).Nonempty

/-- The bramble order is the least cardinality of a vertex set hitting the family. -/
@[book_ref "dm-tw-def-bramble"]
noncomputable def brambleOrder {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (B : Finset (Finset V)) (_hB : IsBramble G B) : ℕ :=
  sInf {n : ℕ | ∃ S : Finset V, (∀ X ∈ B, (S ∩ X).Nonempty) ∧ S.card = n}

theorem brambleOrder_attained {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (B : Finset (Finset V)) (hB : IsBramble G B) :
    ∃ S : Finset V, IsHittingSet B S ∧ S.card = brambleOrder G B hB := by
  classical
  have huniv : IsHittingSet B Finset.univ := by
    intro X hX
    obtain ⟨x, hx⟩ := (hB X hX).1
    exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  have hne :
      {n : ℕ | ∃ S : Finset V, IsHittingSet B S ∧ S.card = n}.Nonempty :=
    ⟨Fintype.card V, ⟨Finset.univ, huniv, by simp⟩⟩
  have hmin := Nat.sInf_mem hne
  exact hmin

/-- Any bramble hitting set bounds the bramble order by its cardinality. -/
theorem brambleOrder_le_of_hittingSet {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (B : Finset (Finset V)) (hB : IsBramble G B)
    (S : Finset V) (hS : IsHittingSet B S) : brambleOrder G B hB ≤ S.card := by
  unfold brambleOrder
  exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- If a decomposition bag hits a bramble, its width bounds the bramble order. This is the numerical final step of the tree-decomposition/bramble upper bound. -/
theorem brambleOrder_le_width_add_one_of_bag_hitting {V : Type u} [Fintype V] [DecidableEq V]
    {α : Type v} [Fintype α] [DecidableEq α] {G : SimpleGraph V} {T : SimpleGraph α}
    (D : TreeDecomposition G T) (B : Finset (Finset V)) (hB : IsBramble G B)
    (t : α) (hHit : IsHittingSet B (D.bags t)) : brambleOrder G B hB ≤ D.width + 1 := by
  calc
    brambleOrder G B hB ≤ (D.bags t).card := brambleOrder_le_of_hittingSet G B hB (D.bags t) hHit
    _ ≤ D.width + 1 := D.bagCard_le_width_add_one t

/-- A common node of all bramble-member subtrees gives a bag hitting the bramble and the expected width bound. -/
theorem brambleOrder_le_width_add_one_of_common_subtree_node {V : Type u} [Fintype V] [DecidableEq V]
    {α : Type v} [Fintype α] [DecidableEq α] {G : SimpleGraph V} {T : SimpleGraph α}
    (D : TreeDecomposition G T) (B : Finset (Finset V)) (hB : IsBramble G B)
    (hCommon : ∃ t, ∀ X ∈ B, t ∈ D.nodesMeeting X) : brambleOrder G B hB ≤ D.width + 1 := by
  obtain ⟨t, ht⟩ := hCommon
  apply brambleOrder_le_width_add_one_of_bag_hitting D B hB t
  intro X hX
  rcases (Finset.mem_filter.mp (ht X hX)).2 with ⟨x, hxX, hxt⟩
  exact ⟨x, Finset.mem_inter.mpr ⟨hxt, hxX⟩⟩
/-- The bag subtrees of all members of a bramble are pairwise intersecting connected subtrees of the decomposition tree. -/
theorem bramble_subtrees_have_common_node {V : Type u} [Fintype V] [DecidableEq V]
    {α : Type v} [Fintype α] [DecidableEq α] {G : SimpleGraph V} {T : SimpleGraph α}
    (D : TreeDecomposition G T) (B : Finset (Finset V)) (hB : IsBramble G B) :
    ∃ t, ∀ X ∈ B, t ∈ D.nodesMeeting X := by
  classical
  let family : Finset (Finset α) := B.image D.nodesMeeting
  have hnonempty : ∀ U ∈ family, U.Nonempty := by
    intro U hU
    rcases Finset.mem_image.mp hU with ⟨X, hX, rfl⟩
    exact (D.nodesMeeting_connected X (hB X hX).2.1).1
  have hconnected : ∀ U ∈ family, ConnectedOn T U := by
    intro U hU
    rcases Finset.mem_image.mp hU with ⟨X, hX, rfl⟩
    exact D.nodesMeeting_connected X (hB X hX).2.1
  have hpairwise : ∀ U ∈ family, ∀ W ∈ family, (U ∩ W).Nonempty := by
    intro U hU W hW
    rcases Finset.mem_image.mp hU with ⟨X, hX, rfl⟩
    rcases Finset.mem_image.mp hW with ⟨Y, hY, rfl⟩
    exact D.nodesMeeting_intersect_of_touches X Y ((hB X hX).2.2 Y hY)
  obtain ⟨t, ht⟩ := finiteTree_connected_sets_helly T D.isTree family hnonempty hconnected hpairwise
  exact ⟨t, fun X hX => ht (D.nodesMeeting X) (Finset.mem_image.mpr ⟨X, hX, rfl⟩)⟩

/-- A tree decomposition of width at most `k` makes every bramble order at most `k + 1`. -/
@[book_ref "dm-tw-prop-bramble-upper"]
theorem brambleOrder_le_of_tree_decomposition {V : Type u} [Fintype V] [DecidableEq V]
    {α : Type v} [Fintype α] [DecidableEq α] {G : SimpleGraph V} {T : SimpleGraph α}
    (D : TreeDecomposition G T) (k : ℕ) (hwidth : D.width ≤ k)
    (B : Finset (Finset V)) (hB : IsBramble G B) : brambleOrder G B hB ≤ k + 1 := by
  calc
    brambleOrder G B hB ≤ D.width + 1 :=
      brambleOrder_le_width_add_one_of_common_subtree_node D B hB
        (bramble_subtrees_have_common_node D B hB)
    _ ≤ k + 1 := Nat.add_le_add_right hwidth 1

/-- The complete simple graph, with adjacency given by inequality. -/
def completeGraph {V : Type u} [DecidableEq V] : SimpleGraph V where
  Adj x y := x ≠ y
  symm := ⟨by intro x y h; exact h.symm⟩
  loopless := ⟨by intro x h; exact h rfl⟩

/-- The family of all singleton vertex sets. -/
def singletonFamily {V : Type u} [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  Finset.univ.image fun v : V => ({v} : Finset V)

/-- Singleton vertex sets form a bramble in a complete graph. -/
theorem singletonFamily_isBramble {V : Type u} [Fintype V] [DecidableEq V] :
    IsBramble (completeGraph (V := V)) singletonFamily := by
  classical
  intro X hX
  rcases Finset.mem_image.mp hX with ⟨v, _, rfl⟩
  refine ⟨by simp, ?_, ?_⟩
  · refine ⟨by simp, ?_⟩
    intro x hx y hy
    have hxv : x = v := by simpa using hx
    have hyv : y = v := by simpa using hy
    subst x
    subst y
    exact ⟨SimpleGraph.Walk.nil, by simp⟩
  · intro Y hY
    rcases Finset.mem_image.mp hY with ⟨w, _, rfl⟩
    by_cases hvw : v = w
    · left
      subst w
      exact ⟨v, by simp⟩
    · right
      exact ⟨v, by simp, w, by simp, hvw⟩

/-- The bramble of all singletons in `K_n` has order exactly the number of vertices. -/
theorem brambleOrder_singletonFamily_completeGraph {V : Type u} [Fintype V] [DecidableEq V] :
    brambleOrder (completeGraph (V := V)) singletonFamily singletonFamily_isBramble = Fintype.card V := by
  classical
  obtain ⟨S, hS, hcard⟩ := brambleOrder_attained (completeGraph (V := V))
    singletonFamily singletonFamily_isBramble
  have hSuniv : S = Finset.univ := by
    ext v
    constructor
    · intro _
      exact Finset.mem_univ v
    · intro _
      have hsingleton : ({v} : Finset V) ∈ singletonFamily :=
        Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
      obtain ⟨x, hx⟩ := hS {v} hsingleton
      have hxv : x = v := by simpa using (Finset.mem_inter.mp hx).2
      simpa [hxv] using (Finset.mem_inter.mp hx).1
  rw [hSuniv] at hcard
  simpa using hcard.symm
end DiscreteMathematics.Treewidth

module

public import Mathlib
public meta import WebMeta


/-
Copyright: Part V notes.
-/


@[expose]
public section

/-!
# Graph theory: trees, bipartite graphs, Hall, flows, and treewidth

Checked companions to the graph-theory chapters. The finite and infinite
statements are kept apart here too: the edge count assumes `Fintype V` and a
finite edge set, while the unique-path and Hall statements are stated for an
arbitrary vertex type with the local finiteness needed by Hall.
The finite network model also proves weak duality for real-capacity flows.
Tree decompositions are monotone in width under the finite branch-set minor model.
For finite graphs, bipartiteness is equivalent to the absence of odd cycles of length at least three.

Regions displayed in the chapter:

* `p5-graph-tree` — the unique-path property and the edge count;
* `p5-graph-hall` — Hall's marriage theorem, two-sided form;
* `p5-graph-walk` — reachability as reflexive-transitive closure.
-/

namespace DiscreteMathematics.GraphTheory

open SimpleGraph

/-! ## Trees -/

-- BEGIN: p5-graph-tree

/-- In a tree there is exactly one path between any two vertices.  The
existential and the uniqueness halves are both part of the statement: a
connected acyclic graph has neither zero nor two distinct simple paths between
a pair of vertices. -/
theorem tree_unique_path {V : Type*} {G : SimpleGraph V} (h : G.IsTree)
    (v w : V) : ∃! p : G.Walk v w, p.IsPath :=
  h.existsUnique_path v w

/-- A finite tree on `n` vertices has `n - 1` edges, in the form
`card edges + 1 = card vertices` that avoids subtraction.  Finiteness of the
vertex set and of the edge set are explicit hypotheses. -/
theorem tree_edge_count {V : Type*} {G : SimpleGraph V} [Fintype V]
    [Fintype G.edgeSet] (h : G.IsTree) :
    G.edgeFinset.card + 1 = Fintype.card V :=
  h.card_edgeFinset

-- END: p5-graph-tree

/-! ## Hall's theorem -/

-- BEGIN: p5-graph-hall

/-- Hall's marriage theorem in the bipartite form: if every finite set `s` of
vertices on one side has at least `|s|` neighbors, then `G` contains a matching
covering that whole side.  `G.LocallyFinite` is what makes the neighbor-set
cardinality finite; the statement is not restricted to finite vertex types. -/
theorem hall_marriage {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {p₁ p₂ : Set V} (hb : G.IsBipartiteWith p₁ p₂)
    (h : ∀ s ⊆ p₁, s.ncard ≤ (⋃ x ∈ s, G.neighborSet x).ncard) :
    ∃ M : G.Subgraph, p₁ ⊆ M.verts ∧ M.IsMatching :=
  G.exists_isMatching_of_forall_ncard_le hb h

-- END: p5-graph-hall

/-! ## Walks and reachability -/

-- BEGIN: p5-graph-walk

/-- Reachability in a graph is the reflexive-transitive closure of the
adjacency relation, with walks as the explicit witnesses.  This is the bridge
between the combinatorial notion of a walk and the order-theoretic notion of a
reachability relation used in the chapter. -/
theorem reachable_iff {V : Type*} {G : SimpleGraph V} (u v : V) :
    G.Reachable u v ↔ Relation.ReflTransGen G.Adj u v :=
  SimpleGraph.reachable_iff_reflTransGen u v

-- END: p5-graph-walk

end DiscreteMathematics.GraphTheory



@[expose] public section

/-! # Graph theory -/

namespace DiscreteMathematics.GraphTheory

open SimpleGraph Finset

/-- Simple graphs are Mathlib's symmetric, irreflexive adjacency relations. -/
@[book_ref "dm-g-def-graph"]
abbrev SimpleGraphModel (V : Type*) := SimpleGraph V

/-- A directed graph is an arbitrary arc relation, so loops are allowed. -/
@[book_ref "dm-g-def-graph"]
abbrev DirectedGraphModel (V : Type*) := V → V → Prop

/-- A multigraph records edges as distinct objects with unordered endpoints; `Sym2` allows loops. -/
@[book_ref "dm-g-def-graph"]
structure MultigraphModel (V : Type*) where
  Edge : Type*
  endpoints : Edge → Sym2 V

/-- A textbook walk is represented by Mathlib's inductive graph walk. -/
@[book_ref "dm-g-def-walk"]
abbrev GraphWalk {V : Type*} (G : SimpleGraph V) (u v : V) := G.Walk u v

/-- A trail is a walk with no repeated edge. -/
@[book_ref "dm-g-def-walk"]
abbrev Trail {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) := p.IsTrail

/-- A path is a walk with no repeated vertex, including the trivial path. -/
@[book_ref "dm-g-def-walk"]
abbrev Path {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) := p.IsPath

/-- A cycle is a closed trail whose vertices do not repeat except at closure. -/
@[book_ref "dm-g-def-walk"]
abbrev Cycle {V : Type*} {G : SimpleGraph V} {v : V} (p : G.Walk v v) := p.IsCycle

/-- Vertices in the same component are related by a finite graph walk. -/
@[book_ref "dm-g-def-connected"]
abbrev Reachable {V : Type*} (G : SimpleGraph V) (u v : V) : Prop := G.Reachable u v

/-- Mathlib's connectedness convention includes nonemptiness, as in the chapter. -/
@[book_ref "dm-g-def-connected"]
abbrev ConnectedGraph {V : Type*} (G : SimpleGraph V) : Prop := G.Connected

/-- The vertices of the component of `v`; the component graph is induced on this set. -/
@[book_ref "dm-g-def-connected"]
def componentVertices {V : Type*} (G : SimpleGraph V) (v : V) : Set V :=
  {w | G.Reachable v w}

/-- The component of a vertex is the induced graph on its reachability class. -/
@[book_ref "dm-g-def-connected"]
def componentOf {V : Type*} (G : SimpleGraph V) (v : V) : SimpleGraph {w : V // w ∈ componentVertices G v} :=
  G.induce (componentVertices G v)

/-- Reachability in an undirected graph is an equivalence relation. -/
@[book_ref "dm-g-prop-reach"]
theorem reachable_equivalence {V : Type*} (G : SimpleGraph V) : Equivalence G.Reachable :=
  G.reachable_is_equivalence

/-- Reachability is exactly reflexive-transitive closure of adjacency. -/
@[book_ref "dm-g-exer-closure"]
theorem reachable_iff_reflTransGen {V : Type*} (G : SimpleGraph V) (u v : V) :
    G.Reachable u v ↔ Relation.ReflTransGen G.Adj u v :=
  G.reachable_iff_reflTransGen u v

/-- Degree sum and parity of odd-degree vertices for a finite simple graph. -/
@[book_ref "dm-g-thm-handshake"]
theorem handshake_lemma {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
  G.sum_degrees_eq_twice_card_edges

/-- The number of odd-degree vertices in a finite simple graph is even. -/
@[book_ref "dm-g-thm-handshake"]
theorem odd_degree_vertices_even {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    Even #{v | Odd (G.degree v)} :=
  G.even_card_odd_degree_vertices

/-- A forest is a graph with no cycles. -/
@[book_ref "dm-g-def-tree"]
abbrev Forest {V : Type*} (G : SimpleGraph V) : Prop := G.IsAcyclic

/-- A tree is a connected acyclic graph; Mathlib's definition also excludes the empty graph. -/
@[book_ref "dm-g-def-tree"]
abbrev Tree {V : Type*} (G : SimpleGraph V) : Prop := G.IsTree

/-- A leaf has exactly one neighbor (the finite-graph degree-one condition). -/
@[book_ref "dm-g-def-tree"]
def IsLeaf {V : Type*} (G : SimpleGraph V) (v : V) : Prop :=
  ∃! w, G.Adj v w

/-- A spanning tree is a tree on the same vertex set whose edges are contained in `G`. -/
@[book_ref "dm-g-def-tree"]
def IsSpanningTree {V : Type*} (T G : SimpleGraph V) : Prop := T.IsTree ∧ T ≤ G

/-- A rooted tree is a tree with a chosen root vertex. -/
@[book_ref "dm-g-def-rooted"]
def RootedTree {V : Type*} := {p : SimpleGraph V × V // p.1.IsTree}

/-- Every finite nontrivial tree has two distinct degree-one vertices. -/
@[book_ref "dm-g-lem-leaf"]
theorem finite_tree_has_two_leaves {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] [Nontrivial V] (hG : G.IsTree) :
    ∃ u v, u ≠ v ∧ G.degree u = 1 ∧ G.degree v = 1 := by
  exact hG.exists_ne_and_degree_eq_one

/-- In a tree there is exactly one path between every pair of vertices. -/
@[book_ref "dm-g-thm-unique-path"]
theorem tree_iff_unique_paths {V : Type*} (G : SimpleGraph V) :
    G.IsTree ↔ Nonempty V ∧ ∀ v w : V, ∃! p : G.Walk v w, p.IsPath :=
  SimpleGraph.isTree_iff_existsUnique_path

/-- The connected edge-count characterization of finite trees. -/
@[book_ref "dm-g-thm-edge-count"]
theorem finite_tree_iff_connected_edge_count {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.IsTree ↔ G.Connected ∧ Nat.card G.edgeSet + 1 = Nat.card V :=
  SimpleGraph.isTree_iff_connected_and_card

/-- A graph homomorphism preserves adjacency. -/
@[book_ref "dm-g-def-hom"]
def GraphHomomorphism {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) : Prop :=
  ∀ u v, G.Adj u v → H.Adj (f u) (f v)

/-- An isomorphism is a bijective homomorphism that also reflects adjacency. -/
@[book_ref "dm-g-def-hom"]
def GraphIsomorphism {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) : Prop :=
  Function.Bijective f ∧ ∀ u v, G.Adj u v ↔ H.Adj (f u) (f v)

/-- An embedding is injective and preserves and reflects adjacency. -/
@[book_ref "dm-g-def-hom"]
def GraphEmbedding {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) : Prop :=
  Function.Injective f ∧ ∀ u v, G.Adj u v ↔ H.Adj (f u) (f v)

/-- For a bijective homomorphism, being an isomorphism is exactly reflecting adjacency. -/
@[book_ref "dm-g-exer-hom"]
theorem bijective_hom_isomorphism_iff_reflects {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (hbij : Function.Bijective f) (hhom : GraphHomomorphism G H f) :
    GraphIsomorphism G H f ↔ ∀ u v, H.Adj (f u) (f v) → G.Adj u v := by
  constructor
  · intro h u v huv
    exact (h.2 u v).mpr huv
  · intro h
    exact ⟨hbij, fun u v => ⟨fun huv => hhom u v huv, h u v⟩⟩

/-- A subgraph is Mathlib's edge/vertex-restricted subgraph structure. -/
@[book_ref "dm-g-def-subgraph"]
abbrev GraphSubgraph {V : Type*} (G : SimpleGraph V) := G.Subgraph

/-- The induced subgraph on a vertex set. -/
@[book_ref "dm-g-def-subgraph"]
def inducedSubgraph {V : Type*} (G : SimpleGraph V) (U : Set V) : SimpleGraph {v : V // v ∈ U} :=
  G.induce U

/-- Deleting a vertex set retains precisely its complement. -/
@[book_ref "dm-g-def-subgraph"]
def deleteVertices {V : Type*} (G : SimpleGraph V) (U : Set V) : SimpleGraph {v : V // v ∈ Uᶜ} :=
  G.induce Uᶜ

/-- Deleting an edge set leaves all vertices and removes exactly those edges. -/
@[book_ref "dm-g-def-subgraph"]
def deleteEdges {V : Type*} (G : SimpleGraph V) (F : Set (Sym2 V)) : SimpleGraph V :=
  G.deleteEdges F

/-- Finite branch sets give the standard branch-set characterization of graph minors. -/
@[book_ref "dm-g-def-minor"]
def HasBranchSetMinor {V W : Type*} [Finite V] [Finite W]
    (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V,
    (∀ x, (B x).Nonempty ∧ (G.induce (B x)).Connected) ∧
    (∀ x y, x ≠ y → Disjoint (B x) (B y)) ∧
    ∀ ⦃x y⦄, H.Adj x y → ∃ u ∈ B x, ∃ v ∈ B y, G.Adj u v

/-- The identity map from the three-vertex path to the triangle is a bijective homomorphism. -/
@[book_ref "dm-g-example-bijective"]
theorem path_to_triangle_identity_bijective_hom :
    GraphHomomorphism (SimpleGraph.pathGraph 3) (SimpleGraph.completeGraph (Fin 3)) id ∧
      Function.Bijective (id : Fin 3 → Fin 3) := by
  constructor
  · intro u v huv
    change u ≠ v
    exact (SimpleGraph.pathGraph 3).ne_of_adj huv
  · exact ⟨fun _ _ h => h, fun _ => ⟨_, rfl⟩⟩

/-- The identity path-to-triangle map is not an isomorphism because it does not reflect adjacency. -/
@[book_ref "dm-g-example-bijective"]
theorem path_to_triangle_identity_not_iso :
    ¬ GraphIsomorphism (SimpleGraph.pathGraph 3) (SimpleGraph.completeGraph (Fin 3)) id := by
  intro h
  have hadj : (SimpleGraph.completeGraph (Fin 3)).Adj (0 : Fin 3) 2 := by simp
  have hpath : (SimpleGraph.pathGraph 3).Adj (0 : Fin 3) 2 := (h.2 0 2).mpr hadj
  have : ¬ (SimpleGraph.pathGraph 3).Adj (0 : Fin 3) 2 := by
    rw [SimpleGraph.pathGraph_adj]
    norm_num
  exact this hpath

/-- A proper coloring is exactly a homomorphism to a complete graph. -/
@[book_ref "dm-g-prop-coloring"]
def ProperColoring {V : Type*} (G : SimpleGraph V) (n : ℕ) (c : V → Fin n) : Prop :=
  ∀ u v, G.Adj u v → c u ≠ c v

/-- The coloring/homomorphism equivalence is exact for each positive number of colors. -/
@[book_ref "dm-g-prop-coloring"]
theorem proper_coloring_iff_hom {V : Type*} (G : SimpleGraph V) (n : ℕ) (_hn : 1 ≤ n)
    (c : V → Fin n) :
    ProperColoring G n c ↔ GraphHomomorphism G (SimpleGraph.completeGraph (Fin n)) c := by
  constructor
  · intro hc u v huv
    change c u ≠ c v
    exact hc u v huv
  · intro hc u v huv
    exact (hc u v huv)

/-- A bipartition is a disjoint partition into two parts across which every edge runs. -/
@[book_ref "dm-g-def-bipartite"]
def IsBipartition {V : Type*} (G : SimpleGraph V) (A B : Set V) : Prop :=
  Disjoint A B ∧ A ∪ B = Set.univ ∧
    ∀ ⦃u v⦄, G.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)

/-- A graph is bipartite when it admits a bipartition. -/
@[book_ref "dm-g-def-bipartite"]
def IsBipartiteGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V, IsBipartition G A B

private theorem oddClosedWalk_hasOddCycle {V : Type*} (G : SimpleGraph V) {u : V}
    (p : G.Walk u u) (hp : Odd p.length) :
    ∃ v, ∃ q : G.Walk v v, q.IsCycle ∧ Odd q.length := by
  classical
  let P : ℕ → Prop := fun n => ∃ v, ∃ w : G.Walk v v, w.length = n ∧ Odd n
  have hP : ∃ n, P n := ⟨p.length, u, p, rfl, hp⟩
  let n := Nat.find hP
  have hnP : P n := by dsimp [n]; exact Nat.find_spec hP
  obtain ⟨v, w, hwlen, hodd⟩ := hnP
  have hminimal {m : ℕ} (hm : P m) : n ≤ m := by
    dsimp [n]
    exact Nat.find_min' hP hm
  have hlen3 : 3 ≤ w.length := by
    obtain ⟨k, hk⟩ := hodd
    have hlenOdd : w.length = 2 * k + 1 := by omega
    by_cases hk0 : k = 0
    · subst k
      have hadj : G.Adj v v := Walk.adj_of_length_eq_one hlenOdd
      exact False.elim ((G.ne_of_adj hadj) rfl)
    · omega
  by_cases hwc : w.IsCycle
  · exact ⟨v, w, hwc, hwlen.symm ▸ hodd⟩
  · cases w with
    | nil => simp at hlen3
    | @cons a b c hab q =>
        have hqnot : ¬q.IsPath := by
          intro hq
          apply hwc
          rw [Walk.isCycle_iff_isPath_tail_and_le_length]
          exact ⟨by simpa using hq, hlen3⟩
        have hqnodup : ¬q.support.Nodup := by
          simpa [Walk.isPath_def] using hqnot
        obtain ⟨x, hdup⟩ := (List.exists_duplicate_iff_not_nodup).2 hqnodup
        have hfirstPair : ∀ {l : List V}, List.Duplicate x l →
            ∃ pre post, l = pre ++ x :: post ∧ x ∈ post ∧ x ∉ pre := by
          intro l hd
          induction l with
          | nil => cases hd
          | cons y ys ih =>
              by_cases hy : y = x
              · subst y
                exact ⟨[], ys, by simp, hd.mem_cons_self, by simp⟩
              · have hne : x ≠ y := by intro h; exact hy h.symm
                have htail : List.Duplicate x ys := hd.of_duplicate_cons hne
                obtain ⟨pre, post, hEq, hpost, hpre⟩ := ih htail
                refine ⟨y :: pre, post, ?_, hpost, ?_⟩
                · simp [hEq]
                · intro hmem
                  rcases List.mem_cons.mp hmem with hyx | hmem'
                  · exact hy hyx.symm
                  · exact hpre hmem'
        obtain ⟨pre, post, hEq, hpost, hpre⟩ := hfirstPair hdup
        have hfirst : x ∈ q.support := by rw [hEq]; simp
        have hpostPos : 0 < post.length := by
          cases post with
          | nil => simp at hpost
          | cons y ys => simp
        have hpreLe : pre.length ≤ q.length := by
          have hqSupport : q.support.length = pre.length + post.length + 1 := by
            rw [hEq]
            simp [List.length_append]
            omega
          have hqLength := q.length_support
          omega
        let r := q.dropUntil x hfirst
        have hrSupport : r.support = x :: post := by
          have hbase : r.support = q.support.drop (min (q.support.idxOf x) q.length) := by
            dsimp [r]
            rw [q.dropUntil_eq_drop hfirst]
            simp
          rw [hbase, hEq, List.idxOf_append_of_notMem hpre]
          simp only [List.idxOf_cons_self, Nat.add_zero]
          rw [Nat.min_eq_left hpreLe]
          simp
        cases hr : r with
        | nil =>
            have hnil : post = [] := by
              have hh : [v] = v :: post := by
                rw [hr] at hrSupport
                change [v] = v :: post at hrSupport
                exact hrSupport
              exact (List.cons.inj hh).2.symm
            simp [hnil] at hpost
        | @cons x y z hxy s =>
            have hsSupport : s.support = post := by
              have hh : x :: s.support = x :: post := by
                rw [hr] at hrSupport
                change x :: s.support = x :: post at hrSupport
                exact hrSupport
              exact (List.cons.inj hh).2
            have hsecond : x ∈ s.support := by rw [hsSupport]; exact hpost
            let preWalk := q.takeUntil x hfirst
            let middlePrefix := s.takeUntil x hsecond
            let suffix := s.dropUntil x hsecond
            let middle : G.Walk x x := Walk.cons hxy middlePrefix
            let outside : G.Walk v v := (Walk.cons hab preWalk).append suffix
            have hqLen : preWalk.length + r.length = q.length := by
              simpa only [Walk.length_append] using
                congrArg (fun z : G.Walk b v => z.length) (q.take_spec hfirst)
            have hsLen : middlePrefix.length + suffix.length = s.length := by
              simpa only [Walk.length_append] using
                congrArg (fun z : G.Walk y v => z.length) (s.take_spec hsecond)
            have hqLen' : preWalk.length + (s.length + 1) = q.length := by
              rw [hr] at hqLen
              simpa [Walk.length_cons] using hqLen
            have hsplitLen : middle.length + outside.length = n := by
              calc
                middle.length + outside.length =
                    (preWalk.length + middlePrefix.length + suffix.length) + 2 := by
                  simp [middle, outside, Walk.length_append]
                  omega
                _ = q.length + 1 := by omega
                _ = n := by simpa [Walk.length_cons] using hwlen
            have htotalOdd : Odd (middle.length + outside.length) := hsplitLen.symm ▸ hodd
            have hparts : Odd middle.length ∨ Odd outside.length := by
              rcases Nat.even_or_odd middle.length with heven | hmid
              · right
                obtain ⟨j, hj⟩ := htotalOdd
                obtain ⟨k, hk⟩ := heven
                refine ⟨j - k, ?_⟩
                omega
              · exact Or.inl hmid
            have hmiddlePos : 0 < middle.length := by simp [middle]
            have houtsidePos : 0 < outside.length := by simp [outside, Walk.length_append]
            rcases hparts with hmid | hout
            · have hm : P middle.length := ⟨x, middle, rfl, hmid⟩
              have hlt : middle.length < n := by rw [← hsplitLen]; omega
              exact False.elim (Nat.not_lt_of_ge (hminimal hm) hlt)
            · have hm : P outside.length := ⟨v, outside, rfl, hout⟩
              have hlt : outside.length < n := by rw [← hsplitLen]; omega
              exact False.elim (Nat.not_lt_of_ge (hminimal hm) hlt)

@[book_ref "dm-g-thm-odd-cycle"]
theorem bipartite_iff_no_odd_cycle {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsBipartiteGraph G ↔ ∀ n : ℕ, (cycleGraph (2 * n + 3)).Free G := by
  constructor
  · rintro ⟨A, B, hAB⟩ n hcont
    have hbip : G.IsBipartite := (⟨hAB.1, hAB.2.2⟩ : G.IsBipartiteWith A B).isBipartite
    obtain ⟨v, w, hwc, hlen⟩ :=
      (cycleGraph_isContained_iff (G := G) (n := 2 * n + 3) (by omega)).mp hcont
    have hEven : Even w.length :=
      (two_colorable_iff_forall_loop_even (G := G)).1 hbip v w
    have hOdd : Odd w.length := by
      rw [hlen]
      exact ⟨n + 1, by omega⟩
    exact (Nat.not_even_iff_odd.mpr hOdd) hEven
  · intro hNoOddCycle
    have hEven : ∀ u, ∀ (w : G.Walk u u), Even w.length := by
      intro u w
      by_contra hNotEven
      have hOdd : Odd w.length := Nat.not_even_iff_odd.mp hNotEven
      obtain ⟨v, q, hqc, hqOdd⟩ := oddClosedWalk_hasOddCycle G w hOdd
      obtain ⟨k, hk⟩ := hqOdd
      have hkPos : 1 ≤ k := by
        have hthree := hqc.three_le_length
        rw [hk] at hthree
        omega
      let n := k - 1
      have hlen : q.length = 2 * n + 3 := by
        dsimp [n]
        rw [hk]
        omega
      have hcont : cycleGraph (2 * n + 3) ⊑ G :=
        (cycleGraph_isContained_iff (G := G) (n := 2 * n + 3) (by omega)).2
          ⟨v, q, hqc, hlen⟩
      exact hNoOddCycle n hcont
    have hbip : G.Colorable 2 :=
      (two_colorable_iff_forall_loop_even (G := G)).2 hEven
    obtain ⟨A, B, hAB⟩ :=
      (isBipartite_iff_exists_isBipartiteWith (G := G)).mp hbip
    refine ⟨A ∪ (A ∪ B)ᶜ, B, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · apply Set.disjoint_left.mpr
      intro x hxAB hxB
      rcases hxAB with hxA | hxNot
      · exact (Set.disjoint_left.mp hAB.1) hxA hxB
      · exact hxNot (Or.inr hxB)
    · ext x
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
    · intro u v hadj
      rcases hAB.2 hadj with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
      · exact Or.inl ⟨Or.inl huA, hvB⟩
      · exact Or.inr ⟨huB, Or.inl hvA⟩

/-- A matching is a subgraph in which every included vertex meets exactly one matching edge. -/
@[book_ref "dm-g-def-matching"]
abbrev Matching {V : Type*} (G : SimpleGraph V) := {M : G.Subgraph // M.IsMatching}

/-- A matching saturates a set when every vertex in the set belongs to its matched subgraph. -/
@[book_ref "dm-g-def-matching"]
def Saturates {V : Type*} {G : SimpleGraph V} (M : Matching G) (S : Set V) : Prop :=
  S ⊆ M.1.verts

/-- A vertex cover is a set meeting at least one endpoint of every edge. -/
@[book_ref "dm-g-def-matching"]
def VertexCover {V : Type*} (G : SimpleGraph V) (C : Set V) : Prop :=
  ∀ ⦃u v⦄, G.Adj u v → u ∈ C ∨ v ∈ C

/-- A perfect matching saturates every vertex. -/
@[book_ref "dm-g-def-matching"]
def IsPerfectMatching {V : Type*} {G : SimpleGraph V} (M : Matching G) : Prop :=
  M.1.IsPerfectMatching

/-- The matching number is the maximum matching edge count in a finite graph. -/
@[book_ref "dm-g-def-matching"]
noncomputable def matchingNumber {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  sSup {n : ℕ | ∃ M : Matching G, n = Nat.card M.1.edgeSet}

/-- The vertex-cover number is the minimum cover size in a finite graph. -/
@[book_ref "dm-g-def-matching"]
noncomputable def vertexCoverNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {n : ℕ | ∃ C : Set V, VertexCover G C ∧ C.ncard = n}

/-- Hall's condition on one side of a finite bipartite graph yields a matching saturating it. -/
@[book_ref "dm-g-thm-hall"]
theorem hall_marriage_finite {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    {A B : Set V} (hb : IsBipartition G A B)
  (hall : ∀ S ⊆ A, S.ncard ≤ (⋃ x ∈ S, G.neighborSet x).ncard) :
    ∃ M : G.Subgraph, A ⊆ M.verts ∧ M.IsMatching := by
  have hb' : G.IsBipartiteWith A B := by
    refine ⟨hb.1, ?_⟩
    intro u v hadj
    exact hb.2.2 hadj
  exact G.exists_isMatching_of_forall_ncard_le
    hb' hall

/-- Every matching has at most as many edges as any vertex cover. -/
private theorem matching_card_le_cover {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {M : G.Subgraph} (hm : M.IsMatching) {C : Set V}
    (hc : VertexCover G C) : Nat.card M.edgeSet ≤ C.ncard := by
  classical
  let D := {x : V // x ∈ C ∧ x ∈ M.verts}
  let f : D → M.edgeSet := fun x => hm.toEdge ⟨x.1, x.2.2⟩
  have hsurj : Function.Surjective f := by
    intro e
    rcases e with ⟨⟨u, v⟩, huv⟩
    have huvG : G.Adj u v := M.adj_sub huv
    rcases hc huvG with huC | hvC
    · refine ⟨⟨u, huC, huv.fst_mem⟩, ?_⟩
      simpa [f] using hm.toEdge_eq_of_adj huv
    · refine ⟨⟨v, hvC, huv.snd_mem⟩, ?_⟩
      have hedge := hm.toEdge_eq_of_adj huv.symm
      have hs : (⟨s(v, u), huv.symm⟩ : M.edgeSet) = ⟨s(u, v), huv⟩ := by
        apply Subtype.ext
        exact Sym2.eq_swap
      simpa [f] using hedge.trans hs
  have hsurjCard : Fintype.card M.edgeSet ≤ Fintype.card D :=
    Fintype.card_le_of_surjective f hsurj
  have hinj : Function.Injective (fun x : D => (⟨x.1, x.2.1⟩ : {x : V // x ∈ C})) := by
    intro x y hxy
    have hval : x.1 = y.1 := by
      simpa using congrArg (fun z : {x : V // x ∈ C} => z.1) hxy
    exact Subtype.ext hval
  have hsubCard : Fintype.card D ≤ Fintype.card {x : V // x ∈ C} :=
    Fintype.card_le_of_injective _ hinj
  calc
    Nat.card M.edgeSet = Fintype.card M.edgeSet := Nat.card_eq_fintype_card
    _ ≤ Fintype.card D := hsurjCard
    _ ≤ Fintype.card {x : V // x ∈ C} := hsubCard
    _ = C.ncard := by rw [← Nat.card_coe_set_eq C, Nat.card_eq_fintype_card]

/-- A matching that saturates a cover and always joins the cover to its complement
has exactly one edge for each cover vertex. -/
private theorem matching_card_eq_cover_of_saturates {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : G.Subgraph} (hm : M.IsMatching)
    {C : Set V} (hc : VertexCover G C) (hsat : C ⊆ M.verts)
    (hcross : ∀ ⦃u v⦄, M.Adj u v → (u ∈ C ∧ v ∉ C) ∨ (v ∈ C ∧ u ∉ C)) :
    Nat.card M.edgeSet = C.ncard := by
  classical
  let f : V → Sym2 V :=
    fun x => if hx : x ∈ C then s(x, (hm (hsat hx)).choose) else s(x, x)
  have hf : ∀ x ∈ C, f x ∈ M.edgeSet := by
    intro x hx
    simp only [f, dif_pos hx]
    simpa [f] using (hm (hsat hx)).choose_spec.1
  have hinj : Set.InjOn f C := by
    intro x hx y hy hxy
    let x' := (hm (hsat hx)).choose
    let y' := (hm (hsat hy)).choose
    have hxAdj : M.Adj x x' := (hm (hsat hx)).choose_spec.1
    have hyAdj : M.Adj y y' := (hm (hsat hy)).choose_spec.1
    have hedge : s(x, x') = s(y, y') := by simpa [f, hx, hy, x', y'] using hxy
    rcases Sym2.eq_iff.mp hedge with ⟨hxy', _⟩ | ⟨_, hxy'⟩
    · exact hxy'
    · have hx'not : x' ∉ C := by
        rcases hcross hxAdj with ⟨_, hnot⟩ | ⟨_, hxnot⟩
        · exact hnot
        · exact (hxnot hx).elim
      have hynot : y ∉ C := by
        intro hyC
        apply hx'not
        rw [hxy']
        exact hyC
      exact (hynot hy).elim
  have hlow : C.ncard ≤ M.edgeSet.ncard := Set.ncard_le_ncard_of_injOn f hf hinj
  have hhigh : Nat.card M.edgeSet ≤ C.ncard := matching_card_le_cover hm hc
  have hlow' : C.ncard ≤ Nat.card M.edgeSet := by
    rw [Nat.card_coe_set_eq M.edgeSet]
    exact hlow
  exact Nat.le_antisymm hhigh hlow'
open scoped symmDiff in
private theorem symmDiff_edgeSet_iff {V : Type*} {G : SimpleGraph V}
    {M N : G.Subgraph} (e : Sym2 V) :
    e ∈ (M.spanningCoe ∆ N.spanningCoe).edgeSet ↔
      (e ∈ M.edgeSet ∧ e ∉ N.edgeSet) ∨ (e ∈ N.edgeSet ∧ e ∉ M.edgeSet) := by
  induction e using Sym2.ind with
  | h u v => simp [symmDiff_def]

open scoped symmDiff in
private theorem matching_symmDiff_isAlternating {V : Type*} {G : SimpleGraph V}
    {M N : G.Subgraph} (hM : M.IsMatching) (hN : N.IsMatching) :
    (M.spanningCoe ∆ N.spanningCoe).IsAlternating M.spanningCoe := by
  intro v w w' hww' hvw hvw'
  simp only [symmDiff_def, Subgraph.spanningCoe_adj] at hvw hvw' ⊢
  constructor
  · intro hMW hMW'
    exact hww' (hM.eq_of_adj_left hMW hMW')
  · intro hNotMW'
    by_contra hNotMW
    have hNvw : N.Adj v w := by
      rcases hvw with h | h
      · exact (hNotMW h.1).elim
      · exact h.1
    have hNvw' : N.Adj v w' := by
      rcases hvw' with h | h
      · exact (hNotMW' h.1).elim
      · exact h.1
    exact hww' (hN.eq_of_adj_left hNvw hNvw')

private theorem walk_edges_isAlternating {V : Type*} {D K : SimpleGraph V}
    (halt : D.IsAlternating K) {u v : V} (p : D.Walk u v) (hp : p.IsPath) :
    List.IsChain (fun e f : Sym2 V => (e ∈ K.edgeSet ↔ f ∉ K.edgeSet)) p.edges := by
  classical
  revert hp
  induction p with
  | nil => intro hp; simp
  | @cons u v w huv q ih =>
    intro hp
    cases q with
    | nil => simp
    | @cons v w z hvw q' =>
      have htail : List.IsChain (fun e f : Sym2 V => (e ∈ K.edgeSet ↔ f ∉ K.edgeSet)) (Walk.cons hvw q').edges :=
        ih hp.of_cons
      have hNodup : (u :: (Walk.cons hvw q').support).Nodup := by
        simpa only [Walk.support_cons] using hp.support_nodup
      have huNot : u ∉ (Walk.cons hvw q').support := (List.nodup_cons.mp hNodup).1
      have hwMem : w ∈ (Walk.cons hvw q').support := by
        simpa using (Walk.getVert_mem_support (Walk.cons hvw q') 1)
      have huw : u ≠ w := by
        intro h
        exact huNot (by simpa [h] using hwMem)
      have haltPair := halt huw huv.symm hvw
      have hpair : (s(u, v) ∈ K.edgeSet ↔ s(v, w) ∉ K.edgeSet) := by
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
        exact (Iff.intro (fun h => h.symm) (fun h => h.symm)).trans haltPair
      have hfirstRel : ∀ e ∈ (Walk.cons hvw q').edges.head?,
          (s(u, v) ∈ K.edgeSet ↔ e ∉ K.edgeSet) := by
        intro e he
        have heq : e = s(v, w) := by simpa [Walk.edges_cons] using he.symm
        simpa [heq] using hpair
      rw [Walk.edges_cons]
      exact (List.isChain_cons (R := fun e f : Sym2 V => (e ∈ K.edgeSet ↔ f ∉ K.edgeSet))).mpr
        ⟨hfirstRel, htail⟩
open scoped symmDiff in
private theorem matching_symmDiff_neighborSet_card_le_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    {M N : G.Subgraph} (hM : M.IsMatching) (hN : N.IsMatching) (v : V) :
    ((M.spanningCoe ∆ N.spanningCoe).neighborSet v).ncard ≤ 2 := by
  classical
  let D : SimpleGraph V := M.spanningCoe ∆ N.spanningCoe
  have hMsub : (M.neighborSet v).Subsingleton := by
    intro x hx y hy
    exact hM.eq_of_adj_left (Subgraph.mem_neighborSet M v x |>.mp hx)
      (Subgraph.mem_neighborSet M v y |>.mp hy)
  have hNsub : (N.neighborSet v).Subsingleton := by
    intro x hx y hy
    exact hN.eq_of_adj_left (Subgraph.mem_neighborSet N v x |>.mp hx)
      (Subgraph.mem_neighborSet N v y |>.mp hy)
  have hMcard : (M.neighborSet v).ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr hMsub
  have hNcard : (N.neighborSet v).ncard ≤ 1 := Set.ncard_le_one_iff_subsingleton.mpr hNsub
  have hsubset : D.neighborSet v ⊆ M.neighborSet v ∪ N.neighborSet v := by
    intro w hw
    change D.Adj v w at hw
    change M.Adj v w ∨ N.Adj v w
    simp only [D, symmDiff_def] at hw
    rcases hw with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hDcard : (D.neighborSet v).ncard ≤ 2 := by
    calc
      (D.neighborSet v).ncard ≤ (M.neighborSet v ∪ N.neighborSet v).ncard := Set.ncard_le_ncard hsubset
      _ ≤ (M.neighborSet v).ncard + (N.neighborSet v).ncard := Set.ncard_union_le _ _
      _ ≤ 1 + 1 := Nat.add_le_add hMcard hNcard
      _ = 2 := rfl
  simpa [D] using hDcard
/-- An augmenting path is a simple path with unmatched endpoints whose edges alternate, starting and ending outside the matching. -/
def IsAugmentingPath {V : Type*} {G : SimpleGraph V} (M : Matching G) {u v : V}
    (p : G.Walk u v) : Prop :=
  p.IsPath ∧ u ∉ M.1.verts ∧ v ∉ M.1.verts ∧
    ∃ e f, p.edges.head? = some e ∧ p.edges.getLast? = some f ∧
      e ∉ M.1.edgeSet ∧ f ∉ M.1.edgeSet ∧
      List.IsChain (fun e f => (e ∈ M.1.edgeSet ↔ f ∉ M.1.edgeSet)) p.edges
private theorem list_countP_alternating_from_false {α : Type*} (P : α → Bool) (l : List α)
    (hne : l ≠ []) (hc : l.IsChain (fun a b => P a = true ↔ P b = false))
    (hfirst : ∀ a, l.head? = some a → P a = false)
    (hlast : ∀ a, l.getLast? = some a → P a = false) :
    l.countP P + 1 = l.countP (fun a => !P a) := by
  induction l using List.twoStepInduction with
  | nil => exact (hne rfl).elim
  | singleton a =>
      have ha := hfirst a (by simp)
      simp [List.countP_eq_length_filter, ha]
  | cons_cons a b t ih =>
      rcases List.isChain_cons_cons.mp hc with ⟨hab, hbc⟩
      have ha := hfirst a (by simp)
      have hb : P b = true := by
        cases hp : P b with
        | false => exact (Bool.false_ne_true (ha.symm.trans (hab.mpr hp))).elim
        | true => rfl
      cases t with
      | nil =>
          have hlastb := hlast b (by simp)
          exact (Bool.false_ne_true (hlastb.symm.trans hb)).elim
      | cons c cs =>
          rcases List.isChain_cons_cons.mp hbc with ⟨hbc, hrest⟩
          have hc : P c = false := hbc.mp hb
          have hfirstTail : ∀ x, (c :: cs).head? = some x → P x = false := by
            intro x hx
            have hcx : c = x := by simpa using hx
            rw [← hcx]
            exact hc
          have hlastTail : ∀ x, (c :: cs).getLast? = some x → P x = false := by
            intro x hx
            apply hlast x
            have heq : (a :: b :: c :: cs).getLast? = (c :: cs).getLast? := by simp
            exact heq.trans hx
          have hcount := ih (by simp) hrest hfirstTail hlastTail
          simp [List.countP_eq_length_filter, ha, hb, hc] at hcount ⊢
          omega

private theorem list_countP_alternating_false_true {α : Type*} (P : α → Bool) (l : List α)
    (hne : l ≠ []) (hc : l.IsChain (fun a b => P a = true ↔ P b = false))
    (hfirst : ∀ a, l.head? = some a → P a = false)
    (hlast : ∀ a, l.getLast? = some a → P a = true) :
    l.countP P = l.countP (fun a => !P a) := by
  induction l using List.twoStepInduction with
  | nil => exact (hne rfl).elim
  | singleton a =>
      have ha := hfirst a (by simp)
      have ha' := hlast a (by simp)
      exact (Bool.false_ne_true (ha.symm.trans ha')).elim
  | cons_cons a b t ih =>
      rcases List.isChain_cons_cons.mp hc with ⟨hab, hbc⟩
      have ha := hfirst a (by simp)
      have hb : P b = true := by
        cases hp : P b with
        | false => exact (Bool.false_ne_true (ha.symm.trans (hab.mpr hp))).elim
        | true => rfl
      cases t with
      | nil => simp [List.countP_eq_length_filter, ha, hb]
      | cons c cs =>
          rcases List.isChain_cons_cons.mp hbc with ⟨hbc, hrest⟩
          have hcf : P c = false := hbc.mp hb
          have hfirstTail : ∀ x, (c :: cs).head? = some x → P x = false := by
            intro x hx
            have hcx : c = x := by simpa using hx
            rw [← hcx]
            exact hcf
          have hlastTail : ∀ x, (c :: cs).getLast? = some x → P x = true := by
            intro x hx
            apply hlast x
            have heq : (a :: b :: c :: cs).getLast? = (c :: cs).getLast? := by simp
            exact heq.trans hx
          have hcount := ih (by simp) hrest hfirstTail hlastTail
          simp [List.countP_eq_length_filter, ha, hb, hcf] at hcount ⊢
          omega

private theorem isAugmentingPath_edgeCount {V : Type*} {G : SimpleGraph V}
    (M : Matching G) [DecidablePred (fun e : Sym2 V => e ∈ M.1.edgeSet)]
    {u v : V} {p : G.Walk u v} (h : IsAugmentingPath M p) :
    p.edges.countP (fun e => decide (e ∈ M.1.edgeSet)) + 1 =
      p.edges.countP (fun e => decide (e ∉ M.1.edgeSet)) := by
  classical
  rcases h with ⟨hp, hu, hv, e, f, hhead, hlast, he, hf, hchain⟩
  have hne : p.edges ≠ [] := by
    intro hnil
    simp [hnil] at hhead
  have hchainBool : p.edges.IsChain (fun e f =>
      decide (e ∈ M.1.edgeSet) = true ↔ decide (f ∈ M.1.edgeSet) = false) := by
    simpa using hchain
  have hfirst : ∀ x, p.edges.head? = some x → decide (x ∈ M.1.edgeSet) = false := by
    intro x hx
    have hxe : e = x := Option.some.inj (hhead.symm.trans hx)
    subst x
    simp [he]
  have hlastEdge : ∀ x, p.edges.getLast? = some x → decide (x ∈ M.1.edgeSet) = false := by
    intro x hx
    have hxf : f = x := Option.some.inj (hlast.symm.trans hx)
    subst x
    simp [hf]
  simpa using list_countP_alternating_from_false
    (fun e : Sym2 V => decide (e ∈ M.1.edgeSet)) p.edges hne hchainBool hfirst hlastEdge
private theorem isAugmentingPath_edgeLength_odd {V : Type*} {G : SimpleGraph V}
    (M : Matching G) [DecidablePred (fun e : Sym2 V => e ∈ M.1.edgeSet)]
    {u v : V} {p : G.Walk u v} (h : IsAugmentingPath M p) : Odd p.edges.length := by
  let P : Sym2 V → Bool := fun e => decide (e ∈ M.1.edgeSet)
  have hcounts : p.edges.countP P + 1 = p.edges.countP (fun e => !P e) := by
    simpa [P] using isAugmentingPath_edgeCount M h
  have hlength : p.edges.length = p.edges.countP P + p.edges.countP (fun e => !P e) := by
    have h := List.length_eq_length_filter_add (l := p.edges) P
    simpa only [List.countP_eq_length_filter] using h
  have hodd : p.edges.length = 2 * p.edges.countP P + 1 := by omega
  exact ⟨p.edges.countP P, hodd⟩
private def flipAlongPath {V : Type*} {G : SimpleGraph V} (M : Matching G)
    {u v : V} (p : G.Walk u v) : G.Subgraph where
  verts := M.1.verts ∪ p.toSubgraph.verts
  Adj x y := (M.1.Adj x y ∧ ¬ p.toSubgraph.Adj x y) ∨
    (p.toSubgraph.Adj x y ∧ ¬ M.1.Adj x y)
  adj_sub h := by
    rcases h with h | h
    · exact M.1.adj_sub h.1
    · exact p.toSubgraph.adj_sub h.1
  edge_vert h := by
    rcases h with h | h
    · exact Or.inl (M.1.edge_vert h.1)
    · exact Or.inr (p.toSubgraph.edge_vert h.1)
  symm := {
    symm x y h := by
      rcases h with ⟨hM, hP⟩ | ⟨hP, hM⟩
      · exact Or.inl ⟨M.1.adj_symm hM, fun h => hP (p.toSubgraph.adj_symm h)⟩
      · exact Or.inr ⟨p.toSubgraph.adj_symm hP, fun h => hM (M.1.adj_symm h)⟩
  }

private theorem flipAlongPath_isMatching {V : Type*} {G : SimpleGraph V}
    (M : Matching G) {u v : V} {p : G.Walk u v} (h : IsAugmentingPath M p) :
    (flipAlongPath M p).IsMatching := by
  classical
  rcases h with ⟨hp, hu, hv, e, _, hhead, _, _, _, hchain⟩
  let P : G.Subgraph := p.toSubgraph
  let T : G.Subgraph := flipAlongPath M p
  have hpne : ¬ p.Nil := by
    apply Walk.not_nil_iff_lt_length.mpr
    have hEdgesNe : p.edges ≠ [] := by
      intro hnil
      simp [hnil] at hhead
    have hEdgesLen : 0 < p.edges.length := List.length_pos_iff.mpr hEdgesNe
    simpa [Walk.length_edges] using hEdgesLen
  have hNoPathAdj : ∀ ⦃x y⦄, x ∉ P.verts → ¬ P.Adj x y := by
    intro x y hx hxy
    exact hx (P.edge_vert hxy)
  have hNoMStart : ∀ y, ¬ M.1.Adj u y := by
    intro y hy
    exact hu hy.fst_mem
  have hNoMEnd : ∀ y, ¬ M.1.Adj v y := by
    intro y hy
    exact hv hy.fst_mem
  have hStartNeighbors : P.neighborSet u = {p.snd} := by
    simpa [P] using hp.neighborSet_toSubgraph_startpoint hpne
  have hEndNeighbors : P.neighborSet v = {p.penultimate} := by
    simpa [P] using hp.neighborSet_toSubgraph_endpoint hpne
  have hPStart : P.Adj u p.snd := by
    apply (Subgraph.mem_neighborSet P u p.snd).mp
    rw [hStartNeighbors]
    simp
  have hPEnd : P.Adj v p.penultimate := by
    apply (Subgraph.mem_neighborSet P v p.penultimate).mp
    rw [hEndNeighbors]
    simp
  have hStart : ∃! y, T.Adj u y := by
    refine ⟨p.snd, ?_, ?_⟩
    · change (M.1.Adj u p.snd ∧ ¬ P.Adj u p.snd) ∨
          (P.Adj u p.snd ∧ ¬ M.1.Adj u p.snd)
      exact Or.inr ⟨hPStart, hNoMStart p.snd⟩
    · intro y hy
      change (M.1.Adj u y ∧ ¬ P.Adj u y) ∨
          (P.Adj u y ∧ ¬ M.1.Adj u y) at hy
      rcases hy with ⟨hm, _⟩ | ⟨hp', _⟩
      · exact False.elim (hNoMStart y hm)
      · have hyP : y ∈ P.neighborSet u := (Subgraph.mem_neighborSet P u y).mpr hp'
        rw [hStartNeighbors] at hyP
        simpa using hyP
  have hEnd : ∃! y, T.Adj v y := by
    refine ⟨p.penultimate, ?_, ?_⟩
    · change (M.1.Adj v p.penultimate ∧ ¬ P.Adj v p.penultimate) ∨
          (P.Adj v p.penultimate ∧ ¬ M.1.Adj v p.penultimate)
      exact Or.inr ⟨hPEnd, hNoMEnd p.penultimate⟩
    · intro y hy
      change (M.1.Adj v y ∧ ¬ P.Adj v y) ∨
          (P.Adj v y ∧ ¬ M.1.Adj v y) at hy
      rcases hy with ⟨hm, _⟩ | ⟨hp', _⟩
      · exact False.elim (hNoMEnd y hm)
      · have hyP : y ∈ P.neighborSet v := (Subgraph.mem_neighborSet P v y).mpr hp'
        rw [hEndNeighbors] at hyP
        simpa using hyP
  have hPathMatch : ∀ ⦃x⦄, x ∈ P.verts → ∃! y, T.Adj x y := by
    intro x hxP
    have hxSupport : x ∈ p.support := by simpa [P] using hxP
    obtain ⟨i, hix, hiLe⟩ := Walk.mem_support_iff_exists_getVert.mp hxSupport
    subst x
    by_cases hiZero : i = 0
    · subst i
      simpa using hStart
    · by_cases hiEnd : i = p.length
      · subst i
        simpa using hEnd
      · have hiLt : i < p.length := by omega
        let a : V := p.getVert (i - 1)
        let b : V := p.getVert (i + 1)
        have hNeighbors : P.neighborSet (p.getVert i) = {a, b} := by
          simpa [P, a, b] using hp.neighborSet_toSubgraph_internal hiZero hiLt
        have hPrevBound : i - 1 < p.edges.length := by
          rw [Walk.length_edges]
          omega
        have hChainBound : (i - 1) + 1 < p.edges.length := by
          rw [Walk.length_edges]
          omega
        have hNextBound : i < p.edges.length := by
          rw [Walk.length_edges]
          omega
        have hPrevEdge : p.edges[i - 1] = s(p.getVert i, a) := by
          calc
            p.edges[i - 1] = s(p.getVert (i - 1), p.getVert ((i - 1) + 1)) :=
              Walk.getElem_edges (p := p) (i := i - 1) hPrevBound
            _ = s(p.getVert i, a) := by
              rw [show (i - 1) + 1 = i by omega]
              simp [a, Sym2.eq_swap]
        have hNextEdge : p.edges[i] = s(p.getVert i, b) := by
          simpa [b] using Walk.getElem_edges (p := p) (i := i) hNextBound
        have hNextEdge' : p.edges[(i - 1) + 1] = s(p.getVert i, b) := by
          simpa only [show (i - 1) + 1 = i by omega] using hNextEdge
        have hRel : s(p.getVert i, a) ∈ M.1.edgeSet ↔
            s(p.getVert i, b) ∉ M.1.edgeSet := by
          have h := hchain.getElem (i - 1) hChainBound
          rw [hPrevEdge, hNextEdge'] at h
          exact h
        have hPPrev : P.Adj (p.getVert i) a := by
          apply (Subgraph.mem_neighborSet P (p.getVert i) a).mp
          rw [hNeighbors]
          simp [a]
        have hPNext : P.Adj (p.getVert i) b := by
          apply (Subgraph.mem_neighborSet P (p.getVert i) b).mp
          rw [hNeighbors]
          simp [b]
        by_cases hPrevIn : s(p.getVert i, a) ∈ M.1.edgeSet
        · have hNextOut : s(p.getVert i, b) ∉ M.1.edgeSet := hRel.mp hPrevIn
          refine ⟨b, ?_, ?_⟩
          · change (M.1.Adj (p.getVert i) b ∧ ¬ P.Adj (p.getVert i) b) ∨
                (P.Adj (p.getVert i) b ∧ ¬ M.1.Adj (p.getVert i) b)
            refine Or.inr ⟨hPNext, ?_⟩
            intro hAdj
            exact hNextOut (M.1.mem_edgeSet.mpr hAdj)
          · intro z hz
            change (M.1.Adj (p.getVert i) z ∧ ¬ P.Adj (p.getVert i) z) ∨
                (P.Adj (p.getVert i) z ∧ ¬ M.1.Adj (p.getVert i) z) at hz
            rcases hz with ⟨hMz, hNotPz⟩ | ⟨hPz, hNotMz⟩
            · have hMA : M.1.Adj (p.getVert i) a := M.1.mem_edgeSet.mp hPrevIn
              have hzEq : z = a := M.2.eq_of_adj_left hMz hMA
              subst z
              exact False.elim (hNotPz hPPrev)
            · have hzP : z ∈ P.neighborSet (p.getVert i) :=
                (Subgraph.mem_neighborSet P (p.getVert i) z).mpr hPz
              rw [hNeighbors] at hzP
              rcases Set.mem_insert_iff.mp hzP with hzA | hzB
              · subst z
                exact False.elim (hNotMz (M.1.mem_edgeSet.mpr hPrevIn))
              · exact hzB
        · have hNextIn : s(p.getVert i, b) ∈ M.1.edgeSet := by
            by_contra hNotNext
            exact hPrevIn (hRel.mpr hNotNext)
          refine ⟨a, ?_, ?_⟩
          · change (M.1.Adj (p.getVert i) a ∧ ¬ P.Adj (p.getVert i) a) ∨
                (P.Adj (p.getVert i) a ∧ ¬ M.1.Adj (p.getVert i) a)
            refine Or.inr ⟨hPPrev, ?_⟩
            intro hAdj
            exact hPrevIn (M.1.mem_edgeSet.mpr hAdj)
          · intro z hz
            change (M.1.Adj (p.getVert i) z ∧ ¬ P.Adj (p.getVert i) z) ∨
                (P.Adj (p.getVert i) z ∧ ¬ M.1.Adj (p.getVert i) z) at hz
            rcases hz with ⟨hMz, hNotPz⟩ | ⟨hPz, hNotMz⟩
            · have hMB : M.1.Adj (p.getVert i) b := M.1.mem_edgeSet.mp hNextIn
              have hzEq : z = b := M.2.eq_of_adj_left hMz hMB
              subst z
              exact False.elim (hNotPz hPNext)
            · have hzP : z ∈ P.neighborSet (p.getVert i) :=
                (Subgraph.mem_neighborSet P (p.getVert i) z).mpr hPz
              rw [hNeighbors] at hzP
              rcases Set.mem_insert_iff.mp hzP with hzA | hzB
              · exact hzA
              · subst z
                exact False.elim (hNotMz (M.1.mem_edgeSet.mpr hNextIn))
  intro x hx
  change x ∈ M.1.verts ∪ P.verts at hx
  by_cases hxPath : x ∈ P.verts
  · exact hPathMatch hxPath
  · have hxM : x ∈ M.1.verts := by
      rcases (Set.mem_union _ _ _).mp hx with hxM | hxP
      · exact hxM
      · exact (hxPath hxP).elim
    obtain ⟨y, hMy, hMyUnique⟩ := M.2 hxM
    refine ⟨y, ?_, ?_⟩
    · change (M.1.Adj x y ∧ ¬ P.Adj x y) ∨
          (P.Adj x y ∧ ¬ M.1.Adj x y)
      exact Or.inl ⟨hMy, hNoPathAdj hxPath⟩
    · intro z hz
      change (M.1.Adj x z ∧ ¬ P.Adj x z) ∨
          (P.Adj x z ∧ ¬ M.1.Adj x z) at hz
      rcases hz with ⟨hMz, _⟩ | ⟨hPz, hNotMz⟩
      · exact hMyUnique z hMz
      · exact False.elim (hNoPathAdj hxPath hPz)

private theorem flipAlongPath_edgeCard {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : Matching G) {u v : V} {p : G.Walk u v} (h : IsAugmentingPath M p) :
    Nat.card (flipAlongPath M p).edgeSet = Nat.card M.1.edgeSet + 1 := by
  classical
  have hp : p.IsPath := h.1
  let T : G.Subgraph := flipAlongPath M p
  let A : Finset (Sym2 V) := M.1.edgeSet.toFinset
  let E : Finset (Sym2 V) := p.edges.toFinset
  let B : Finset (Sym2 V) := E.filter (fun e => e ∈ A)
  let C : Finset (Sym2 V) := E.filter (fun e => e ∉ A)
  have hPAdj (x y : V) : p.toSubgraph.Adj x y ↔ s(x, y) ∈ p.edges := by
    exact (p.toSubgraph.mem_edgeSet).symm.trans (p.mem_edges_toSubgraph (e := s(x, y)))
  have hTfin : T.edgeSet.toFinset = A \ E ∪ E \ A := by
    ext e
    induction e using Sym2.ind with
    | h x y =>
        simp [T, flipAlongPath, A, E, hPAdj]
  have hBinter : B = E ∩ A := by
    ext e
    simp [B]
  have hCdiff : E \ A = C := by
    ext e
    simp [C]
  have hcardSet (S : Set (Sym2 V)) : Nat.card S = S.toFinset.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  have hMcard : Nat.card M.1.edgeSet = A.card := by
    simpa [A] using hcardSet M.1.edgeSet
  have hTcard : Nat.card T.edgeSet = T.edgeSet.toFinset.card := hcardSet T.edgeSet
  have hBcard : B.card = p.edges.countP (fun e => e ∈ M.1.edgeSet) := by
    simpa [B, E, A] using
      hp.isTrail.edges_nodup.card_eq_countP (P := fun e : Sym2 V => e ∈ M.1.edgeSet)
  have hCcard : C.card = p.edges.countP (fun e => e ∉ M.1.edgeSet) := by
    simpa [C, E, A] using
      hp.isTrail.edges_nodup.card_eq_countP (P := fun e : Sym2 V => e ∉ M.1.edgeSet)
  have hcounts : p.edges.countP (fun e => e ∈ M.1.edgeSet) + 1 =
      p.edges.countP (fun e => e ∉ M.1.edgeSet) := by
    simpa using isAugmentingPath_edgeCount M h
  have hBcount : B.card + 1 = C.card := by omega
  have hBsubset : B ⊆ A := by
    rw [hBinter]
    exact Finset.inter_subset_right
  have hBcardle : B.card ≤ A.card := Finset.card_mono hBsubset
  have hAminus : (A \ E).card = A.card - B.card := by
    rw [Finset.card_sdiff, ← hBinter]
  have hCminus : (E \ A).card = C.card := by rw [hCdiff]
  have hdisj : Disjoint (A \ E) (E \ A) := by
    rw [Finset.disjoint_left]
    intro e heA heE
    exact (Finset.mem_sdiff.mp heA).2 (Finset.mem_sdiff.mp heE).1
  calc
    Nat.card T.edgeSet = T.edgeSet.toFinset.card := hTcard
    _ = (A \ E ∪ E \ A).card := congrArg Finset.card hTfin
    _ = (A \ E).card + (E \ A).card := Finset.card_union_of_disjoint hdisj
    _ = A.card - B.card + C.card := by rw [hAminus, hCminus]
    _ = A.card + 1 := by omega
    _ = Nat.card M.1.edgeSet + 1 := by rw [← hMcard]

private theorem exists_fiber_card_lt {α β : Type*} [Fintype β] [DecidableEq β]
    (A B : Finset α) (f : α → β) (h : B.card < A.card) :
    ∃ b, (A.filter fun a => f a = b).card > (B.filter fun a => f a = b).card := by
  classical
  by_contra hnot
  push_neg at hnot
  have hA : A.card = ∑ b ∈ (Finset.univ : Finset β), #{a ∈ A | f a = b} :=
    Finset.card_eq_sum_card_fiberwise (by simp)
  have hB : B.card = ∑ b ∈ (Finset.univ : Finset β), #{a ∈ B | f a = b} :=
    Finset.card_eq_sum_card_fiberwise (by simp)
  have hsum : (∑ b ∈ (Finset.univ : Finset β), #{a ∈ A | f a = b}) ≤
      ∑ b ∈ (Finset.univ : Finset β), #{a ∈ B | f a = b} := by
    apply Finset.sum_le_sum
    intro b hb
    exact hnot b
  apply h.not_ge
  rw [hA, hB]
  exact hsum

open scoped symmDiff in
private theorem exists_symmDiff_component_surplus {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M N : G.Subgraph}
    (hcard : Nat.card M.edgeSet < Nat.card N.edgeSet) :
    ∃ C : (M.spanningCoe ∆ N.spanningCoe).ConnectedComponent,
      ((N.edgeSet \ M.edgeSet) ∩ {e |
        (M.spanningCoe ∆ N.spanningCoe).connectedComponentMk e.out.1 = C}).ncard >
      ((M.edgeSet \ N.edgeSet) ∩ {e |
        (M.spanningCoe ∆ N.spanningCoe).connectedComponentMk e.out.1 = C}).ncard := by
  classical
  let D : SimpleGraph V := M.spanningCoe ∆ N.spanningCoe
  let A : Finset (Sym2 V) := M.edgeSet.toFinset
  let B : Finset (Sym2 V) := N.edgeSet.toFinset
  let f : Sym2 V → D.ConnectedComponent := fun e => D.connectedComponentMk e.out.1
  have hcardSet (S : Set (Sym2 V)) : Nat.card S = S.toFinset.card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  have hMcard : Nat.card M.edgeSet = A.card := by
    simpa [A] using hcardSet M.edgeSet
  have hNcard : Nat.card N.edgeSet = B.card := by
    simpa [B] using hcardSet N.edgeSet
  have hsize : A.card < B.card := by rw [← hMcard, ← hNcard]; exact hcard
  have hsurplus : (A \ B).card < (B \ A).card :=
    (Finset.card_sdiff_lt_card_sdiff_iff (s := A) (t := B)).2 hsize
  obtain ⟨C, hfiber⟩ := exists_fiber_card_lt (B \ A) (A \ B) f hsurplus
  refine ⟨C, ?_⟩
  let SN : Set (Sym2 V) := (N.edgeSet \ M.edgeSet) ∩ {e | f e = C}
  let SM : Set (Sym2 V) := (M.edgeSet \ N.edgeSet) ∩ {e | f e = C}
  have hSN : SN.Finite := Set.toFinite SN
  have hSM : SM.Finite := Set.toFinite SM
  have hSNfin : hSN.toFinset = (B \ A).filter (fun e => f e = C) := by
    ext e
    rw [hSN.mem_toFinset]
    simp [SN, A, B, D, f]
  have hSMfin : hSM.toFinset = (A \ B).filter (fun e => f e = C) := by
    ext e
    rw [hSM.mem_toFinset]
    simp [SM, A, B, D, f]
  have hSNcard : SN.ncard = ((B \ A).filter (fun e => f e = C)).card :=
    (Set.ncard_eq_toFinset_card SN hSN).trans (congrArg Finset.card hSNfin)
  have hSMcard : SM.ncard = ((A \ B).filter (fun e => f e = C)).card :=
    (Set.ncard_eq_toFinset_card SM hSM).trans (congrArg Finset.card hSMfin)
  change SN.ncard > SM.ncard
  rw [hSNcard, hSMcard]
  exact hfiber

private theorem connectedComponentMk_out_eq {V : Type*} (D : SimpleGraph V)
    {e : Sym2 V} (he : e ∈ D.edgeSet) :
    D.connectedComponentMk e.out.1 = D.connectedComponentMk e.out.2 := by
  have hadj : D.Adj e.out.1 e.out.2 := by
    have he' : s(e.out.1, e.out.2) ∈ D.edgeSet := by
      rw [Sym2.mk_fst_out_snd_out]
      exact he
    exact D.mem_edgeSet.mp he'
  exact ConnectedComponent.connectedComponentMk_eq_of_adj hadj

private theorem edge_fiber_endpoints_in_support {V : Type*} (D : SimpleGraph V)
    (C : D.ConnectedComponent) {e : Sym2 V} (he : e ∈ D.edgeSet)
    (hc : D.connectedComponentMk e.out.1 = C) :
    e.out.1 ∈ C.supp ∧ e.out.2 ∈ C.supp := by
  constructor
  · exact (ConnectedComponent.mem_supp_iff C _).2 hc
  · exact (ConnectedComponent.mem_supp_iff C _).2
      ((connectedComponentMk_out_eq D he).symm.trans hc)

private theorem mem_edge_fiber_component_support {V : Type*} (D : SimpleGraph V)
    (C : D.ConnectedComponent) {e : Sym2 V} (he : e ∈ D.edgeSet)
    (hc : D.connectedComponentMk e.out.1 = C) {x : V} (hx : x ∈ e) : x ∈ C.supp := by
  have hends := edge_fiber_endpoints_in_support D C he hc
  have hxe : x = e.out.1 ∨ x = e.out.2 := by
    have hx' : x ∈ s(e.out.1, e.out.2) := by
      simpa only [Sym2.mk_fst_out_snd_out] using hx
    exact Sym2.mem_iff.mp hx'
  rcases hxe with h | h
  · simpa [h] using hends.1
  · simpa [h] using hends.2

private theorem edge_component_eq_of_vertex_mem_support {V : Type*} (D : SimpleGraph V)
    (C : D.ConnectedComponent) {e : Sym2 V} (he : e ∈ D.edgeSet)
    {x : V} (hx : x ∈ e) (hxC : x ∈ C.supp) :
    D.connectedComponentMk e.out.1 = C := by
  have hcompX : D.connectedComponentMk x = C :=
    (ConnectedComponent.mem_supp_iff C x).mp hxC
  have hxe : x = e.out.1 ∨ x = e.out.2 := by
    have hx' : x ∈ s(e.out.1, e.out.2) := by
      simpa only [Sym2.mk_fst_out_snd_out] using hx
    exact Sym2.mem_iff.mp hx'
  rcases hxe with h | h
  · simpa [h] using hcompX
  · calc
      D.connectedComponentMk e.out.1 = D.connectedComponentMk e.out.2 :=
        connectedComponentMk_out_eq D he
      _ = D.connectedComponentMk x := by rw [h]
      _ = C := hcompX

open scoped symmDiff in
private theorem exists_symmDiff_component_leaf {V : Type*} [Fintype V]
    {G : SimpleGraph V} {M N : G.Subgraph}
    (hM : M.IsMatching) (hN : N.IsMatching)
    (C : (M.spanningCoe ∆ N.spanningCoe).ConnectedComponent)
    (hSurplus :
      ((N.edgeSet \ M.edgeSet) ∩ {e |
        (M.spanningCoe ∆ N.spanningCoe).connectedComponentMk e.out.1 = C}).ncard >
      ((M.edgeSet \ N.edgeSet) ∩ {e |
        (M.spanningCoe ∆ N.spanningCoe).connectedComponentMk e.out.1 = C}).ncard) :
    ∃ v ∈ C.supp,
      Set.ncard ((SimpleGraph.fromEdgeSet ((N.edgeSet \ M.edgeSet) ∩ {e |
        (M.spanningCoe ∆ N.spanningCoe).connectedComponentMk e.out.1 = C})).neighborSet v) = 1 ∧
      Set.ncard ((SimpleGraph.fromEdgeSet ((M.edgeSet \ N.edgeSet) ∩ {e |
        (M.spanningCoe ∆ N.spanningCoe).connectedComponentMk e.out.1 = C})).neighborSet v) = 0 := by
  classical
  let D : SimpleGraph V := M.spanningCoe ∆ N.spanningCoe
  let SN : Set (Sym2 V) := (N.edgeSet \ M.edgeSet) ∩ {e | D.connectedComponentMk e.out.1 = C}
  let SM : Set (Sym2 V) := (M.edgeSet \ N.edgeSet) ∩ {e | D.connectedComponentMk e.out.1 = C}
  let HN : SimpleGraph V := SimpleGraph.fromEdgeSet SN
  let HM : SimpleGraph V := SimpleGraph.fromEdgeSet SM
  letI : LocallyFinite HN := fun v => Subtype.fintype (Membership.mem (HN.neighborSet v))
  letI : LocallyFinite HM := fun v => Subtype.fintype (Membership.mem (HM.neighborSet v))
  letI : Fintype HN.edgeSet := HN.fintypeEdgeSet
  letI : Fintype HM.edgeSet := HM.fintypeEdgeSet
  have hSNedge {e : Sym2 V} (he : e ∈ SN) : e ∈ D.edgeSet := by
    change e ∈ (N.edgeSet \ M.edgeSet) ∩ {e | D.connectedComponentMk e.out.1 = C} at he
    exact (symmDiff_edgeSet_iff e).2 (Or.inr ⟨he.1.1, he.1.2⟩)
  have hSMedge {e : Sym2 V} (he : e ∈ SM) : e ∈ D.edgeSet := by
    change e ∈ (M.edgeSet \ N.edgeSet) ∩ {e | D.connectedComponentMk e.out.1 = C} at he
    exact (symmDiff_edgeSet_iff e).2 (Or.inl ⟨he.1.1, he.1.2⟩)
  have hSNdiag : Disjoint SN Sym2.diagSet := by
    apply Set.disjoint_left.mpr
    intro e he hdiag
    exact (D.not_isDiag_of_mem_edgeSet (hSNedge he)) (Sym2.mem_diagSet.mp hdiag)
  have hSMdiag : Disjoint SM Sym2.diagSet := by
    apply Set.disjoint_left.mpr
    intro e he hdiag
    exact (D.not_isDiag_of_mem_edgeSet (hSMedge he)) (Sym2.mem_diagSet.mp hdiag)
  have hHNedge : HN.edgeSet = SN := by
    change (SimpleGraph.fromEdgeSet SN).edgeSet = SN
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff]
    constructor
    · exact fun h => h.1
    · intro he
      refine ⟨he, ?_⟩
      intro hdiag
      exact (Set.disjoint_left.mp hSNdiag) he hdiag
  have hHMedge : HM.edgeSet = SM := by
    change (SimpleGraph.fromEdgeSet SM).edgeSet = SM
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff]
    constructor
    · exact fun h => h.1
    · intro he
      refine ⟨he, ?_⟩
      intro hdiag
      exact (Set.disjoint_left.mp hSMdiag) he hdiag
  have hSNsub : SN ⊆ N.edgeSet := by
    intro e he
    change e ∈ (N.edgeSet \ M.edgeSet) ∩ {e | D.connectedComponentMk e.out.1 = C} at he
    exact he.1.1
  have hSMsub : SM ⊆ M.edgeSet := by
    intro e he
    change e ∈ (M.edgeSet \ N.edgeSet) ∩ {e | D.connectedComponentMk e.out.1 = C} at he
    exact he.1.1
  have hNadj {x y : V} (hxy : HN.Adj x y) : N.Adj x y := by
    have he : s(x, y) ∈ SN ∧ x ≠ y := by simpa [HN] using hxy
    have heN : s(x, y) ∈ N.edgeSet := hSNsub he.1
    simpa using N.mem_edgeSet.mp heN
  have hMadj {x y : V} (hxy : HM.Adj x y) : M.Adj x y := by
    have he : s(x, y) ∈ SM ∧ x ≠ y := by simpa [HM] using hxy
    have heM : s(x, y) ∈ M.edgeSet := hSMsub he.1
    simpa using M.mem_edgeSet.mp heM
  have hNdegree (x : V) : HN.degree x ≤ 1 := by
    rw [← HN.card_neighborFinset_eq_degree]
    apply Finset.card_le_one_iff.mpr
    intro y z hy hz
    apply hN.eq_of_adj_left
    · exact hNadj ((HN.mem_neighborFinset x y).mp hy)
    · exact hNadj ((HN.mem_neighborFinset x z).mp hz)
  have hMdegree (x : V) : HM.degree x ≤ 1 := by
    rw [← HM.card_neighborFinset_eq_degree]
    apply Finset.card_le_one_iff.mpr
    intro y z hy hz
    apply hM.eq_of_adj_left
    · exact hMadj ((HM.mem_neighborFinset x y).mp hy)
    · exact hMadj ((HM.mem_neighborFinset x z).mp hz)
  have hNcard : HN.edgeFinset.card = SN.ncard := by
    calc
      HN.edgeFinset.card = Fintype.card HN.edgeSet := HN.edgeFinset_card
      _ = Nat.card HN.edgeSet := (Nat.card_eq_fintype_card).symm
      _ = Nat.card SN := congrArg (fun s : Set (Sym2 V) => Nat.card s) hHNedge
      _ = SN.ncard := Nat.card_coe_set_eq SN
  have hMcard : HM.edgeFinset.card = SM.ncard := by
    calc
      HM.edgeFinset.card = Fintype.card HM.edgeSet := HM.edgeFinset_card
      _ = Nat.card HM.edgeSet := (Nat.card_eq_fintype_card).symm
      _ = Nat.card SM := congrArg (fun s : Set (Sym2 V) => Nat.card s) hHMedge
      _ = SM.ncard := Nat.card_coe_set_eq SM
  have hsurplusLocal : SN.ncard > SM.ncard := by
    simpa [SN, SM, D] using hSurplus
  have hsum : (∑ v, HN.degree v) > ∑ v, HM.degree v := by
    calc
      (∑ v, HN.degree v) = 2 * SN.ncard := by
        calc
          (∑ v, HN.degree v) = 2 * #HN.edgeFinset := HN.sum_degrees_eq_twice_card_edges
          _ = 2 * SN.ncard := congrArg (fun n : ℕ => 2 * n) hNcard
      _ > 2 * SM.ncard := by omega
      _ = ∑ v, HM.degree v := by
        calc
          2 * SM.ncard = 2 * #HM.edgeFinset := congrArg (fun n : ℕ => 2 * n) hMcard.symm
          _ = ∑ v, HM.degree v := HM.sum_degrees_eq_twice_card_edges.symm
  have hexists : ∃ v, HN.degree v > HM.degree v := by
    by_contra hno
    have hle : ∀ v, HN.degree v ≤ HM.degree v := by
      intro v
      by_contra hgt
      exact hno ⟨v, Nat.lt_of_not_ge hgt⟩
    have hsumle : (∑ v, HN.degree v) ≤ ∑ v, HM.degree v :=
      Finset.sum_le_sum (fun v _ => hle v)
    omega
  obtain ⟨v, hgt⟩ := hexists
  have hNvle := hNdegree v
  have hMvle := hMdegree v
  have hNone : HN.degree v = 1 := by omega
  have hMzero : HM.degree v = 0 := by omega
  have hvC : v ∈ C.supp := by
    have hcard : 0 < (HN.neighborFinset v).card := by
      rw [HN.card_neighborFinset_eq_degree, hNone]
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hcard
    have hadj : HN.Adj v y := (HN.mem_neighborFinset v y).mp hy
    have he : s(v, y) ∈ SN ∧ v ≠ y := by simpa [HN] using hadj
    have heFiber : s(v, y) ∈ (N.edgeSet \ M.edgeSet) ∩
        {e | D.connectedComponentMk e.out.1 = C} := he.1
    exact mem_edge_fiber_component_support D C (hSNedge heFiber) heFiber.2 (by simp)
  refine ⟨v, hvC, ?_, ?_⟩
  · change (HN.neighborSet v).ncard = 1
    rw [HN.ncard_neighborSet v, hNone]
  · change (HM.neighborSet v).ncard = 0
    rw [HM.ncard_neighborSet v, hMzero]




private theorem exists_isPath_maximal_from {V : Type*} [Fintype V] (D : SimpleGraph V) (u : V) :
    ∃ (v : V) (p : D.Walk u v), p.IsPath ∧
      ∀ v' (p' : D.Walk u v'), p'.IsPath → p'.length ≤ p.length := by
  classical
  let s := {n | ∃ (v : V) (p : D.Walk u v), p.IsPath ∧ p.length = n}
  have hs : s.Finite :=
    Set.Finite.subset (Set.finite_le_nat (Fintype.card V)) (by
      intro n hn
      rcases hn with ⟨v, p, hp, rfl⟩
      exact Nat.le_of_lt hp.length_lt)
  obtain ⟨n, ⟨⟨v, p, hp, hplen⟩, hnmax⟩⟩ :=
    hs.exists_maximal ⟨0, ⟨u, Walk.nil, by simp, rfl⟩⟩
  refine ⟨v, p, hp, ?_⟩
  intro v' p' hp'
  have h := hnmax ⟨v', p', hp', rfl⟩
  omega

private theorem exists_adj_between_walk_support {V : Type*} {D : SimpleGraph V}
    {u v : V} (q : D.Walk u v) (S : Set V) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ x y, D.Adj x y ∧ x ∈ S ∧ y ∉ S := by
  induction q with
  | nil => exact (hv hu).elim
  | @cons u w v hadj q ih =>
    by_cases hw : w ∈ S
    · exact ih hw hv
    · exact ⟨u, w, hadj, hu, hw⟩

private theorem exists_isPath_spanning_component {V : Type*} [Fintype V]
    {D : SimpleGraph V} (C : D.ConnectedComponent) {r : V} (hr : r ∈ C.supp)
    (hroot : (D.neighborSet r).ncard = 1)
    (hdeg : ∀ x, (D.neighborSet x).ncard ≤ 2) :
    ∃ (t : V) (p : D.Walk r t), p.IsPath ∧ 0 < p.length ∧ C.supp ⊆ {x | x ∈ p.support} := by
  classical
  obtain ⟨t, p, hp, hmax⟩ := exists_isPath_maximal_from D r
  have hrootle : (D.neighborSet r).ncard ≤ 1 := by omega
  have hrootSub : (D.neighborSet r).Subsingleton := by
    exact Set.ncard_le_one_iff_subsingleton.mp hrootle
  have hrootPos : 0 < (D.neighborSet r).ncard := by rw [hroot]; omega
  obtain ⟨z, hz⟩ := (Set.ncard_pos).mp hrootPos
  have hAdj : D.Adj r z := (D.mem_neighborSet r z).mp hz
  have hshort : (Walk.cons hAdj (Walk.nil : D.Walk z z)).IsPath := by
    apply (Walk.cons_isPath_iff hAdj Walk.nil).2
    constructor
    · exact Walk.IsPath.nil
    · simpa using hAdj.ne
  have hlenpos : 0 < p.length := by
    have hle := hmax z (Walk.cons hAdj (Walk.nil : D.Walk z z)) hshort
    exact lt_of_lt_of_le (by decide : 0 < 1) hle
  have hpn : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr hlenpos
  have hspan : C.supp ⊆ {x | x ∈ p.support} := by
    intro x hxC
    by_contra hxP
    obtain ⟨q, hq⟩ := (C.reachable_of_mem_supp hr hxC).exists_isPath
    obtain ⟨a, b, hab, haP, hbP⟩ :=
      exists_adj_between_walk_support q {x | x ∈ p.support} (by simpa using (Walk.getVert_mem_support p 0)) hxP
    obtain ⟨i, hget, hiLe⟩ := Walk.mem_support_iff_exists_getVert.mp haP
    subst a
    by_cases hiZero : i = 0
    · subst i
      have hcross : D.Adj r b := by simpa using hab
      have hfirst : D.Adj r (p.getVert 1) := by
        simpa using (Walk.adj_getVert_succ p (i := 0) (by omega : 0 < p.length))
      have hb : b ∈ D.neighborSet r := (D.mem_neighborSet r b).mpr hcross
      have hfirstMem : p.getVert 1 ∈ D.neighborSet r := (D.mem_neighborSet r _).mpr hfirst
      have hEq : b = p.getVert 1 := hrootSub hb hfirstMem
      exact hbP (hEq ▸ Walk.getVert_mem_support p 1)
    · by_cases hiEnd : i = p.length
      · have hend : D.Adj t b := by simpa [hiEnd] using hab
        have hlong : (p.concat hend).IsPath := hp.concat hbP hend
        have hle := hmax b (p.concat hend) hlong
        rw [Walk.length_concat] at hle
        omega
      · have hiLt : i < p.length := by omega
        have hinternal : (p.toSubgraph.neighborSet (p.getVert i)).ncard = 2 :=
          hp.ncard_neighborSet_toSubgraph_internal_eq_two hiZero hiLt
        have hsub : p.toSubgraph.neighborSet (p.getVert i) ⊆ D.neighborSet (p.getVert i) := by
          intro y hy
          have hadj : p.toSubgraph.Adj (p.getVert i) y :=
            (Subgraph.mem_neighborSet p.toSubgraph (p.getVert i) y).mp hy
          exact (D.mem_neighborSet (p.getVert i) y).mpr hadj.adj_sub
        have hbD : b ∈ D.neighborSet (p.getVert i) := (D.mem_neighborSet _ _).mpr hab
        have hbNot : b ∉ p.toSubgraph.neighborSet (p.getVert i) := by
          intro hbs
          have hadj : p.toSubgraph.Adj (p.getVert i) b :=
            (Subgraph.mem_neighborSet p.toSubgraph (p.getVert i) b).mp hbs
          have hbVert : b ∈ p.toSubgraph.verts := p.toSubgraph.edge_vert hadj.symm
          exact hbP (p.mem_verts_toSubgraph.mp hbVert)
        have hinsert : insert b (p.toSubgraph.neighborSet (p.getVert i)) ⊆
            D.neighborSet (p.getVert i) := by
          intro y hy
          rcases Set.mem_insert_iff.mp hy with rfl | hy
          · exact hbD
          · exact hsub hy
        have hle := Set.ncard_le_ncard hinsert
        rw [Set.ncard_insert_of_notMem hbNot, hinternal] at hle
        have hdegI := hdeg (p.getVert i)
        omega
  exact ⟨t, p, hp, hlenpos, hspan⟩

private theorem component_adj_in_spanning_path {V : Type*} [Fintype V]
    {D : SimpleGraph V} (C : D.ConnectedComponent) {r : V}
    (hroot : (D.neighborSet r).ncard = 1)
    (hdeg : ∀ x, (D.neighborSet x).ncard ≤ 2)
    {t : V} (p : D.Walk r t) (hp : p.IsPath) (hlenpos : 0 < p.length)
    (hspan : C.supp ⊆ {x | x ∈ p.support})
    {x y : V} (hx : x ∈ C.supp) (hy : y ∈ C.supp) (hxy : D.Adj x y) :
    p.toSubgraph.Adj x y := by
  classical
  have hrootle : (D.neighborSet r).ncard ≤ 1 := by omega
  have hrootSub : (D.neighborSet r).Subsingleton :=
    Set.ncard_le_one_iff_subsingleton.mp hrootle
  have hfirst : D.Adj (p.getVert 0) (p.getVert 1) := by
    simpa using (Walk.adj_getVert_succ p (i := 0) (by omega : 0 < p.length))
  have hfirstMem : p.getVert 1 ∈ D.neighborSet r := by
    apply (D.mem_neighborSet r _).mpr
    simpa using hfirst
  have root_adj (k : ℕ) (hadj : D.Adj (p.getVert 0) (p.getVert k)) :
      p.toSubgraph.Adj (p.getVert 0) (p.getVert k) := by
    have hk : p.getVert k ∈ D.neighborSet r := by
      apply (D.mem_neighborSet r _).mpr
      simpa using hadj
    have heq := hrootSub hk hfirstMem
    rw [heq]
    simpa using (p.toSubgraph_adj_getVert (i := 0) (by omega : 0 < p.length))
  have internal_adj {i : ℕ} (hi0 : i ≠ 0) (hiLt : i < p.length)
      {z : V} (hadj : D.Adj (p.getVert i) z) :
      p.toSubgraph.Adj (p.getVert i) z := by
    by_contra hNotPath
    have hinternal : (p.toSubgraph.neighborSet (p.getVert i)).ncard = 2 :=
      hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hiLt
    have hsub : p.toSubgraph.neighborSet (p.getVert i) ⊆ D.neighborSet (p.getVert i) := by
      intro w hw
      have hadjSub : p.toSubgraph.Adj (p.getVert i) w :=
        (Subgraph.mem_neighborSet p.toSubgraph (p.getVert i) w).mp hw
      exact (D.mem_neighborSet (p.getVert i) w).mpr hadjSub.adj_sub
    have hzD : z ∈ D.neighborSet (p.getVert i) :=
      (D.mem_neighborSet (p.getVert i) z).mpr hadj
    have hzNot : z ∉ p.toSubgraph.neighborSet (p.getVert i) := by
      intro hzPath
      exact hNotPath ((Subgraph.mem_neighborSet p.toSubgraph (p.getVert i) z).mp hzPath)
    have hinsert : insert z (p.toSubgraph.neighborSet (p.getVert i)) ⊆
        D.neighborSet (p.getVert i) := by
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact hzD
      · exact hsub hw
    have hle := Set.ncard_le_ncard hinsert
    rw [Set.ncard_insert_of_notMem hzNot, hinternal] at hle
    have hdegI := hdeg (p.getVert i)
    omega
  have hxP : x ∈ p.support := hspan hx
  have hyP : y ∈ p.support := hspan hy
  obtain ⟨i, hix, hiLe⟩ := Walk.mem_support_iff_exists_getVert.mp hxP
  obtain ⟨j, hjy, hjLe⟩ := Walk.mem_support_iff_exists_getVert.mp hyP
  subst x
  subst y
  by_cases hi0 : i = 0
  · subst i
    exact root_adj j hxy
  · by_cases hj0 : j = 0
    · subst j
      exact (root_adj i hxy.symm).symm
    · by_cases hiEnd : i = p.length
      · by_cases hjEnd : j = p.length
        · subst i
          subst j
          exact (hxy.ne rfl).elim
        · have hjLt : j < p.length := by omega
          exact (internal_adj hj0 hjLt hxy.symm).symm
      · have hiLt : i < p.length := by omega
        exact internal_adj hi0 hiLt hxy

/-- A matching is maximum when no other matching has more edges. -/
def IsMaximumMatching {V : Type*} [Fintype V] {G : SimpleGraph V} (M : Matching G) : Prop :=
  ∀ N : Matching G, Nat.card N.1.edgeSet ≤ Nat.card M.1.edgeSet

private theorem augmentingPath_implies_notMaximum {V : Type*} [Fintype V]
    {G : SimpleGraph V} (M : Matching G) {u v : V} {p : G.Walk u v}
    (h : IsAugmentingPath M p) : ¬ IsMaximumMatching M := by
  intro hmax
  have hle : Nat.card (flipAlongPath M p).edgeSet ≤ Nat.card M.1.edgeSet :=
    hmax ⟨flipAlongPath M p, flipAlongPath_isMatching M h⟩
  have hcard := flipAlongPath_edgeCard M h
  omega

/-- A finite matching is maximum exactly when its size equals the matching number. -/
theorem isMaximumMatching_iff_matchingNumber_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Matching G) :
    IsMaximumMatching M ↔ Nat.card M.1.edgeSet = matchingNumber G := by
  classical
  let matchSet : Set ℕ := {n : ℕ | ∃ N : Matching G, n = Nat.card N.1.edgeSet}
  have hnonempty : matchSet.Nonempty := ⟨Nat.card M.1.edgeSet, ⟨M, rfl⟩⟩
  have hunivCover : VertexCover G (Set.univ : Set V) := by
    intro u v hadj
    exact Or.inl (Set.mem_univ u)
  have hbound : ∀ n ∈ matchSet, n ≤ Fintype.card V := by
    intro n hn
    rcases hn with ⟨N, rfl⟩
    simpa using matching_card_le_cover N.2 hunivCover
  have hbounded : BddAbove matchSet := ⟨Fintype.card V, hbound⟩
  constructor
  · intro hmax
    change Nat.card M.1.edgeSet = sSup matchSet
    apply le_antisymm
    · exact le_csSup hbounded ⟨M, rfl⟩
    · apply csSup_le hnonempty
      intro n hn
      rcases hn with ⟨N, hN⟩
      rw [hN]
      exact hmax N
  · intro hnum
    change ∀ N : Matching G, Nat.card N.1.edgeSet ≤ Nat.card M.1.edgeSet
    intro N
    change Nat.card N.1.edgeSet ≤ Nat.card M.1.edgeSet
    rw [hnum]
    change Nat.card N.1.edgeSet ≤ sSup matchSet
    exact le_csSup hbounded ⟨N, rfl⟩

private theorem path_edge_count_strict_of_filter_surplus {α : Type*} [DecidableEq α]
    (l : List α) (P : α → Prop) [DecidablePred P] (hnodup : l.Nodup)
    (hsurplus : (l.toFinset.filter (fun e => ¬ P e)).card > (l.toFinset.filter P).card) :
    l.countP (fun e => decide (P e)) < l.countP (fun e => decide (¬ P e)) := by
  have hnot : (l.toFinset.filter (fun e => ¬ P e)).card =
      l.countP (fun e => decide (¬ P e)) := by
    simpa [List.countP_eq_length_filter] using
      (hnodup.card_eq_countP (P := fun e => ¬ P e))
  have hyes : (l.toFinset.filter P).card = l.countP (fun e => decide (P e)) := by
    simpa [List.countP_eq_length_filter] using hnodup.card_eq_countP (P := P)
  rw [hnot, hyes] at hsurplus
  exact hsurplus

private theorem strict_path_edge_count_of_set_surplus {α : Type*} [DecidableEq α]
    (l : List α) (P : α → Prop) [DecidablePred P] (hnodup : l.Nodup)
    (SN SM : Set α) (hSNfinite : SN.Finite) (hSMfinite : SM.Finite)
    (hSNtoFinset : hSNfinite.toFinset = l.toFinset.filter (fun e => ¬ P e))
    (hSMtoFinset : hSMfinite.toFinset = l.toFinset.filter P)
    (hSurplus : SN.ncard > SM.ncard) :
    l.countP (fun e => decide (P e)) < l.countP (fun e => decide (¬ P e)) := by
  have hSNcard : SN.ncard = (l.toFinset.filter (fun e => ¬ P e)).card :=
    (Set.ncard_eq_toFinset_card SN hSNfinite).trans (congrArg Finset.card hSNtoFinset)
  have hSMcard : SM.ncard = (l.toFinset.filter P).card :=
    (Set.ncard_eq_toFinset_card SM hSMfinite).trans (congrArg Finset.card hSMtoFinset)
  rw [hSNcard, hSMcard] at hSurplus
  exact path_edge_count_strict_of_filter_surplus l P hnodup hSurplus

private theorem path_count_surplus_gives_last_edge_outside {α : Type*} (P : α → Bool) (l : List α)
    (hne : l ≠ []) (hc : l.IsChain (fun a b => P a = true ↔ P b = false))
    (hfirst : ∀ a, l.head? = some a → P a = false)
    (hsurplus : l.countP P < l.countP (fun a => !P a)) :
    ∀ a, l.getLast? = some a → P a = false := by
  intro a ha
  cases hPa : P a with
  | false => exact rfl
  | true =>
      have hlast : ∀ b, l.getLast? = some b → P b = true := by
        intro b hb
        have hba : b = a := Option.some.inj (hb.symm.trans ha)
        simpa [hba] using hPa
      have heq := list_countP_alternating_false_true P l hne hc hfirst hlast
      omega

private theorem matching_neighbors_of_component_edge_lie_on_path {V : Type*}
    {G D : SimpleGraph V} {C : D.ConnectedComponent} (M N : G.Subgraph)
    (hN : N.IsMatching) {a b v x : V} (p : D.Walk a b)
    (hvC : v ∈ C.supp)
    (hcomponentPath : ∀ ⦃y z⦄, y ∈ C.supp → z ∈ C.supp → D.Adj y z → p.toSubgraph.Adj y z)
    (hMedgeD : ∀ ⦃y z⦄, M.Adj y z → ¬ N.Adj y z → D.Adj y z)
    (hNedge : N.Adj v x) (hnotM : s(v, x) ∉ M.edgeSet) :
    ∀ w, M.Adj v w → p.toSubgraph.Adj v w := by
  intro w hMw
  obtain ⟨z, hz, hzUnique⟩ := hN hNedge.fst_mem
  have hNnot : ¬ N.Adj v w := by
    intro hNw
    have hwz : w = z := hzUnique w hNw
    have hxz : x = z := hzUnique x hNedge
    have hEdge : s(v, x) ∈ M.edgeSet := by
      have hEdge' : s(v, w) ∈ M.edgeSet := M.mem_edgeSet.mpr hMw
      simpa [hwz.trans hxz.symm] using hEdge'
    exact hnotM hEdge
  have hDAdj : D.Adj v w := hMedgeD hMw hNnot
  have hComp : D.connectedComponentMk v = D.connectedComponentMk w :=
    ConnectedComponent.connectedComponentMk_eq_of_adj hDAdj
  have hwC : w ∈ C.supp := by
    rw [ConnectedComponent.mem_supp_iff C w]
    exact hComp.symm.trans (ConnectedComponent.mem_supp_iff C v |>.mp hvC)
  exact hcomponentPath hvC hwC hDAdj

open scoped symmDiff in
/-- A finite matching is maximum exactly when it has no augmenting path. -/
@[book_ref "dm-g-thm-augmenting-path"]
theorem isMaximumMatching_iff_no_augmentingPath {V : Type*} [Fintype V]
    {G : SimpleGraph V} (M : Matching G) :
    IsMaximumMatching M ↔ ∀ {u v : V} (p : G.Walk u v), ¬ IsAugmentingPath M p := by
  classical
  constructor
  · intro hmax u v p hAug
    exact augmentingPath_implies_notMaximum M hAug hmax
  · intro hno N
    by_contra hle
    have hcard : Nat.card M.1.edgeSet < Nat.card N.1.edgeSet := Nat.lt_of_not_ge hle
    let D : SimpleGraph V := M.1.spanningCoe ∆ N.1.spanningCoe
    obtain ⟨C, hSurplus⟩ := exists_symmDiff_component_surplus (M := M.1) (N := N.1) hcard
    let SN : Set (Sym2 V) := (N.1.edgeSet \ M.1.edgeSet) ∩
      {e | D.connectedComponentMk e.out.1 = C}
    let SM : Set (Sym2 V) := (M.1.edgeSet \ N.1.edgeSet) ∩
      {e | D.connectedComponentMk e.out.1 = C}
    let HN : SimpleGraph V := SimpleGraph.fromEdgeSet SN
    let HM : SimpleGraph V := SimpleGraph.fromEdgeSet SM
    obtain ⟨r, hrC, hNleaf, hMleaf⟩ := exists_symmDiff_component_leaf M.2 N.2 C hSurplus
    have hNdegree : (HN.neighborSet r).ncard = 1 := by
      simpa [HN, SN, D] using hNleaf
    have hMdegree : (HM.neighborSet r).ncard = 0 := by
      simpa [HM, SM, D] using hMleaf
    have hHMempty : HM.neighborSet r = ∅ := by
      ext y
      constructor
      · intro hy
        have hpos : 0 < (HM.neighborSet r).ncard := (Set.ncard_pos).mpr ⟨y, hy⟩
        omega
      · simp
    have hDtoHN {y : V} (hy : D.Adj r y) : HN.Adj r y := by
      have heD : s(r, y) ∈ D.edgeSet := D.mem_edgeSet.mpr hy
      have hDiff := (symmDiff_edgeSet_iff (M := M.1) (N := N.1) (s(r, y))).mp
        (by simpa [D] using heD)
      have hcomp : D.connectedComponentMk (s(r, y)).out.1 = C :=
        edge_component_eq_of_vertex_mem_support D C heD (by simp) hrC
      rcases hDiff with hM | hN
      · have heSM : s(r, y) ∈ SM := ⟨⟨hM.1, hM.2⟩, hcomp⟩
        have hHMAdj : HM.Adj r y := by
          simpa [HM] using (show s(r, y) ∈ SM ∧ r ≠ y from ⟨heSM, hy.ne⟩)
        have hyHM : y ∈ HM.neighborSet r := (HM.mem_neighborSet r y).mpr hHMAdj
        have hfalse : False := by simpa [hHMempty] using hyHM
        exact hfalse.elim
      · have heSN : s(r, y) ∈ SN := ⟨⟨hN.1, hN.2⟩, hcomp⟩
        simpa [HN] using (show s(r, y) ∈ SN ∧ r ≠ y from ⟨heSN, hy.ne⟩)
    have hDneighbor : D.neighborSet r = HN.neighborSet r := by
      ext y
      constructor
      · intro hy
        exact (HN.mem_neighborSet r y).mpr (hDtoHN ((D.mem_neighborSet r y).mp hy))
      · intro hy
        have hHNAdj : HN.Adj r y := (HN.mem_neighborSet r y).mp hy
        have hSNAdj : s(r, y) ∈ SN ∧ r ≠ y := by simpa [HN] using hHNAdj
        have hDedge : s(r, y) ∈ D.edgeSet := by
          have hDiff : s(r, y) ∈ (M.1.spanningCoe ∆ N.1.spanningCoe).edgeSet :=
            (symmDiff_edgeSet_iff (M := M.1) (N := N.1) (s(r, y))).2
              (Or.inr ⟨hSNAdj.1.1.1, hSNAdj.1.1.2⟩)
          simpa [D] using hDiff
        exact (D.mem_neighborSet r y).mpr (D.mem_edgeSet.mp hDedge)
    have hroot : (D.neighborSet r).ncard = 1 := by rw [hDneighbor]; exact hNdegree
    have hdeg : ∀ x, (D.neighborSet x).ncard ≤ 2 := by
      intro x
      simpa [D] using matching_symmDiff_neighborSet_card_le_two M.2 N.2 x
    obtain ⟨t, p, hp, hlen, hspan⟩ := exists_isPath_spanning_component C hrC hroot hdeg
    have hpNotNil : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr hlen
    have hne : p.edges ≠ [] := List.length_pos_iff.mp (by simpa [Walk.length_edges] using hlen)
    have hWalkInC : ∀ {u v : V} (q : D.Walk u v), u ∈ C.supp → ∀ x ∈ q.support, x ∈ C.supp := by
      intro u v q
      induction q with
      | nil =>
          intro hu x hx
          simp only [Walk.support_nil, List.mem_singleton] at hx
          subst x
          exact hu
      | @cons u w v hadj q ih =>
          intro hu x hx
          simp only [Walk.support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hu
          · apply ih
            · exact (ConnectedComponent.mem_supp_iff C w).2
                ((ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans
                  ((ConnectedComponent.mem_supp_iff C u).mp hu))
            · exact hx
    have hPathInC : ∀ x ∈ p.support, x ∈ C.supp := hWalkInC p hrC
    have hPathFiber (e : Sym2 V) : e ∈ p.toSubgraph.edgeSet ↔
        e ∈ D.edgeSet ∧ D.connectedComponentMk e.out.1 = C := by
      constructor
      · intro heP
        have heP' : s(e.out.1, e.out.2) ∈ p.toSubgraph.edgeSet := by
          rw [Sym2.mk_fst_out_snd_out]
          exact heP
        have hAdjP : p.toSubgraph.Adj e.out.1 e.out.2 := p.toSubgraph.mem_edgeSet.mp heP'
        have hAdjD : D.Adj e.out.1 e.out.2 := hAdjP.adj_sub
        have heD' : s(e.out.1, e.out.2) ∈ D.edgeSet := D.mem_edgeSet.mpr hAdjD
        have heD : e ∈ D.edgeSet := by
          rw [Sym2.mk_fst_out_snd_out] at heD'
          exact heD'
        have hxP : e.out.1 ∈ p.support :=
          p.mem_verts_toSubgraph.mp (p.toSubgraph.edge_vert hAdjP)
        have hxC : e.out.1 ∈ C.supp := hPathInC e.out.1 hxP
        exact ⟨heD, edge_component_eq_of_vertex_mem_support D C heD (Sym2.out_fst_mem e) hxC⟩
      · rintro ⟨heD, hcomp⟩
        obtain ⟨hxC, hyC⟩ := edge_fiber_endpoints_in_support D C heD hcomp
        have heD' : s(e.out.1, e.out.2) ∈ D.edgeSet := by
          rw [Sym2.mk_fst_out_snd_out]
          exact heD
        have hAdjD : D.Adj e.out.1 e.out.2 := D.mem_edgeSet.mp heD'
        have hAdjP := component_adj_in_spanning_path C hroot hdeg p hp hlen hspan hxC hyC hAdjD
        have heP' : s(e.out.1, e.out.2) ∈ p.toSubgraph.edgeSet :=
          p.toSubgraph.mem_edgeSet.mpr hAdjP
        have heP : e ∈ p.toSubgraph.edgeSet := by
          rw [Sym2.mk_fst_out_snd_out] at heP'
          exact heP'
        exact heP
    have hSNpath (e : Sym2 V) : e ∈ SN ↔ e ∈ p.toSubgraph.edgeSet ∧ e ∉ M.1.edgeSet := by
      constructor
      · rintro ⟨⟨heN, heNotM⟩, hcomp⟩
        have heD : e ∈ D.edgeSet := by
          have hDiff : e ∈ (M.1.spanningCoe ∆ N.1.spanningCoe).edgeSet :=
            (symmDiff_edgeSet_iff (M := M.1) (N := N.1) e).2 (Or.inr ⟨heN, heNotM⟩)
          simpa [D] using hDiff
        exact ⟨(hPathFiber e).2 ⟨heD, hcomp⟩, heNotM⟩
      · rintro ⟨heP, heNotM⟩
        obtain ⟨heD, hcomp⟩ := (hPathFiber e).1 heP
        have hDiff := (symmDiff_edgeSet_iff (M := M.1) (N := N.1) e).1 (by simpa [D] using heD)
        rcases hDiff with hM | hN
        · exact (heNotM hM.1).elim
        · exact ⟨⟨hN.1, hN.2⟩, hcomp⟩
    have hSMpath (e : Sym2 V) : e ∈ SM ↔ e ∈ p.toSubgraph.edgeSet ∧ e ∈ M.1.edgeSet := by
      constructor
      · rintro ⟨⟨heM, heNotN⟩, hcomp⟩
        have heD : e ∈ D.edgeSet := by
          have hDiff : e ∈ (M.1.spanningCoe ∆ N.1.spanningCoe).edgeSet :=
            (symmDiff_edgeSet_iff (M := M.1) (N := N.1) e).2 (Or.inl ⟨heM, heNotN⟩)
          simpa [D] using hDiff
        exact ⟨(hPathFiber e).2 ⟨heD, hcomp⟩, heM⟩
      · rintro ⟨heP, heM⟩
        obtain ⟨heD, hcomp⟩ := (hPathFiber e).1 heP
        have hDiff := (symmDiff_edgeSet_iff (M := M.1) (N := N.1) e).1 (by simpa [D] using heD)
        rcases hDiff with hM | hN
        · exact ⟨⟨hM.1, hM.2⟩, hcomp⟩
        · exact (hN.2 heM).elim
    have hSNfinite : SN.Finite := Set.toFinite SN
    have hSMfinite : SM.Finite := Set.toFinite SM
    have hSNtoFinset : hSNfinite.toFinset = p.edges.toFinset.filter (fun e => e ∉ M.1.edgeSet) := by
      ext e
      rw [hSNfinite.mem_toFinset]
      simp only [Finset.mem_filter, List.mem_toFinset]
      rw [hSNpath e, p.mem_edges_toSubgraph (e := e)]
    have hSMtoFinset : hSMfinite.toFinset = p.edges.toFinset.filter (fun e => e ∈ M.1.edgeSet) := by
      ext e
      rw [hSMfinite.mem_toFinset]
      simp only [Finset.mem_filter, List.mem_toFinset]
      rw [hSMpath e, p.mem_edges_toSubgraph (e := e)]
    have hcountStrict : p.edges.countP (fun e => decide (e ∈ M.1.edgeSet)) <
        p.edges.countP (fun e => decide (e ∉ M.1.edgeSet)) :=
      strict_path_edge_count_of_set_surplus p.edges (fun e => e ∈ M.1.edgeSet)
        hp.isTrail.edges_nodup SN SM hSNfinite hSMfinite hSNtoFinset hSMtoFinset hSurplus
    let P : Sym2 V → Bool := fun e => decide (e ∈ M.1.edgeSet)
    have hchainProp : p.edges.IsChain (fun e f => (e ∈ M.1.edgeSet ↔ f ∉ M.1.edgeSet)) := by
      simpa using walk_edges_isAlternating (matching_symmDiff_isAlternating M.2 N.2) p hp
    have hchainBool : p.edges.IsChain (fun e f => P e = true ↔ P f = false) := by
      simpa [P] using hchainProp
    have hfirstList : p.edges.head? = some (s(r, p.snd)) := by
      cases p with
      | nil => simp at hlen
      | cons hadj q => simp [Walk.edges_cons]
    have hlastList : p.edges.getLast? = some (s(t, p.penultimate)) := by
      have hwalkHead {u v : V} (q : D.Walk u v) (hneQ : ¬ q.Nil) :
          q.edges.head? = some (s(u, q.snd)) := by
        cases q with
        | nil => simp at hneQ
        | cons hadj q => simp [Walk.edges_cons]
      have hrevNotNil : ¬ p.reverse.Nil := by
        intro hrevNil
        exact hpNotNil ((Walk.nil_reverse (p := p)).mp hrevNil)
      have hrevHead' := hwalkHead p.reverse hrevNotNil
      have hrevHead : p.reverse.edges.head? = some (s(t, p.penultimate)) := by
        calc
          p.reverse.edges.head? = some (s(t, p.reverse.snd)) := hrevHead'
          _ = some (s(t, p.penultimate)) := by rw [Walk.snd_reverse]
      calc
        p.edges.getLast? = p.edges.reverse.head? := by simp
        _ = p.reverse.edges.head? := by rw [Walk.edges_reverse]
        _ = some (s(t, p.penultimate)) := hrevHead
    have hfirstAdjP : p.toSubgraph.Adj r p.snd := by
      simpa using p.toSubgraph_adj_getVert (i := 0) (by omega : 0 < p.length)
    have hfirstAdjD : D.Adj r p.snd := hfirstAdjP.adj_sub
    have hfirstAdjHN : HN.Adj r p.snd := hDtoHN hfirstAdjD
    have hfirstSNpair : s(r, p.snd) ∈ SN ∧ r ≠ p.snd := by simpa [HN] using hfirstAdjHN
    have hfirstSN : s(r, p.snd) ∈ SN := hfirstSNpair.1
    have hfirstNotM : s(r, p.snd) ∉ M.1.edgeSet := hfirstSN.1.2
    have hfirstNedge : s(r, p.snd) ∈ N.1.edgeSet := hfirstSN.1.1
    have hfirstAdjN : N.1.Adj r p.snd := N.1.mem_edgeSet.mp hfirstNedge
    have hfirstBool : P (s(r, p.snd)) = false := by simp [P, hfirstNotM]
    have hfirst : ∀ e, p.edges.head? = some e → P e = false := by
      intro e he
      have heq : e = s(r, p.snd) := Option.some.inj (he.symm.trans hfirstList)
      subst e
      exact hfirstBool
    have hlastFalse := path_count_surplus_gives_last_edge_outside P p.edges hne hchainBool hfirst hcountStrict
    have hlastNotM : s(t, p.penultimate) ∉ M.1.edgeSet := by
      simpa [P] using hlastFalse (s(t, p.penultimate)) hlastList
    have hEndList : s(t, p.penultimate) ∈ p.edges := by
      rw [hp.mk_end_mem_edges_iff]
      exact ⟨rfl, hpNotNil⟩
    have hEndPedge : s(t, p.penultimate) ∈ p.toSubgraph.edgeSet :=
      (p.mem_edges_toSubgraph (e := s(t, p.penultimate))).symm.mp hEndList
    obtain ⟨hEndD, hEndC⟩ := (hPathFiber (s(t, p.penultimate))).1 hEndPedge
    have hEndDiff := (symmDiff_edgeSet_iff (M := M.1) (N := N.1) (s(t, p.penultimate))).mp
      (by simpa [D] using hEndD)
    have hEndNedge : s(t, p.penultimate) ∈ N.1.edgeSet := by
      rcases hEndDiff with hM | hN
      · exact (hlastNotM hM.1).elim
      · exact hN.1
    have hEndAdjN : N.1.Adj t p.penultimate := N.1.mem_edgeSet.mp hEndNedge
    have hEndAdjP : p.toSubgraph.Adj t p.penultimate := p.toSubgraph.mem_edgeSet.mp hEndPedge
    have hMedgeD : ∀ ⦃y z : V⦄, M.1.Adj y z → ¬ N.1.Adj y z → D.Adj y z := by
      intro y z hMAdj hNnot
      have hMedge : s(y, z) ∈ M.1.edgeSet := M.1.mem_edgeSet.mpr hMAdj
      have hNnotEdge : s(y, z) ∉ N.1.edgeSet := by
        intro hEdge
        exact hNnot (N.1.mem_edgeSet.mp hEdge)
      have hDedge : s(y, z) ∈ D.edgeSet := by
        have hDiff : s(y, z) ∈ (M.1.spanningCoe ∆ N.1.spanningCoe).edgeSet :=
          (symmDiff_edgeSet_iff (M := M.1) (N := N.1) (s(y, z))).2 (Or.inl ⟨hMedge, hNnotEdge⟩)
        simpa [D] using hDiff
      exact D.mem_edgeSet.mp hDedge
    have hcomponentPath : ∀ ⦃y z : V⦄, y ∈ C.supp → z ∈ C.supp →
        D.Adj y z → p.toSubgraph.Adj y z := by
      intro y z hy hz hAdj
      exact component_adj_in_spanning_path C hroot hdeg p hp hlen hspan hy hz hAdj
    have hcontrolStart : ∀ w, M.1.Adj r w → p.toSubgraph.Adj r w :=
      matching_neighbors_of_component_edge_lie_on_path M.1 N.1 N.2 p hrC hcomponentPath
        hMedgeD hfirstAdjN hfirstNotM
    have htC : t ∈ C.supp := hPathInC t (by simp)
    have hcontrolEnd : ∀ w, M.1.Adj t w → p.toSubgraph.Adj t w :=
      matching_neighbors_of_component_edge_lie_on_path M.1 N.1 N.2 p htC hcomponentPath
        hMedgeD hEndAdjN hlastNotM
    have hrUnsat : r ∉ M.1.verts := by
      intro hrM
      obtain ⟨w, hMAdj, _⟩ := M.2 hrM
      have hPAdj := hcontrolStart w hMAdj
      have hNeighbors : p.toSubgraph.neighborSet r = {p.snd} :=
        hp.neighborSet_toSubgraph_startpoint hpNotNil
      have hw : w = p.snd := by
        have hw' : w ∈ p.toSubgraph.neighborSet r :=
          (Subgraph.mem_neighborSet p.toSubgraph r w).mpr hPAdj
        rw [hNeighbors] at hw'
        simpa using hw'
      have hMedge : s(r, p.snd) ∈ M.1.edgeSet := by
        have hMedge' : s(r, w) ∈ M.1.edgeSet := M.1.mem_edgeSet.mpr hMAdj
        simpa [hw] using hMedge'
      exact hfirstNotM hMedge
    have htUnsat : t ∉ M.1.verts := by
      intro htM
      obtain ⟨w, hMAdj, _⟩ := M.2 htM
      have hPAdj := hcontrolEnd w hMAdj
      have hNeighbors : p.toSubgraph.neighborSet t = {p.penultimate} :=
        hp.neighborSet_toSubgraph_endpoint hpNotNil
      have hw : w = p.penultimate := by
        have hw' : w ∈ p.toSubgraph.neighborSet t :=
          (Subgraph.mem_neighborSet p.toSubgraph t w).mpr hPAdj
        rw [hNeighbors] at hw'
        simpa using hw'
      have hMedge : s(t, p.penultimate) ∈ M.1.edgeSet := by
        have hMedge' : s(t, w) ∈ M.1.edgeSet := M.1.mem_edgeSet.mpr hMAdj
        simpa [hw] using hMedge'
      exact hlastNotM hMedge
    have hDG : D ≤ G := by
      rw [SimpleGraph.le_iff_adj]
      intro y z hDAdj
      have hDedge : s(y, z) ∈ D.edgeSet := D.mem_edgeSet.mpr hDAdj
      have hDiff := (symmDiff_edgeSet_iff (M := M.1) (N := N.1) (s(y, z))).mp
        (by simpa [D] using hDedge)
      rcases hDiff with hM | hN
      · exact (M.1.mem_edgeSet.mp hM.1).adj_sub
      · exact (N.1.mem_edgeSet.mp hN.1).adj_sub
    let q : G.Walk r t := p.mapLe hDG
    have hqPath : q.IsPath := (Walk.isPath_mapLe hDG).2 hp
    have hfirstListQ : q.edges.head? = some (s(r, p.snd)) := by
      simpa [q] using hfirstList
    have hlastListQ : q.edges.getLast? = some (s(t, p.penultimate)) := by
      simpa [q] using hlastList
    have hchainPropQ : q.edges.IsChain (fun e f => (e ∈ M.1.edgeSet ↔ f ∉ M.1.edgeSet)) := by
      rw [Walk.edges_mapLe_eq_edges hDG p]
      exact hchainProp
    have hAug : IsAugmentingPath M q := by
      exact ⟨hqPath, hrUnsat, htUnsat, s(r, p.snd), s(t, p.penultimate),
        hfirstListQ, hlastListQ, hfirstNotM, hlastNotM, hchainPropQ⟩
    exact hno q hAug





/-- Minimality of a bipartite vertex cover gives Hall's condition in the
crossing-edge subgraph from the covered side to its complement. -/
private theorem hall_crossing_left {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B C : Set V} (hb : IsBipartition G A B)
    (hcover : VertexCover G C) (hmin : ∀ D, VertexCover G D → C.ncard ≤ D.ncard)
    {S : Set V} (hS : S ⊆ A ∩ C) :
    S.ncard ≤ (⋃ x ∈ S, (G.between (A ∩ C) (Set.diff B C)).neighborSet x).ncard := by
  classical
  let N : Set V := ⋃ x ∈ S, G.neighborSet x
  let L : Set V := A ∩ C
  let R : Set V := Set.diff B C
  let H := G.between L R
  let D : Set V := (Set.diff C S) ∪ (Set.diff N C)
  have hSsubC : S ⊆ C := fun x hx => (hS hx).2
  have hSsubA : S ⊆ A := fun x hx => (hS hx).1
  have hDcover : VertexCover G D := by
    intro u v huv
    by_cases huS : u ∈ S
    · have huA : u ∈ A := hSsubA huS
      have hparts := hb.2.2 huv
      have hparts' : u ∈ A ∧ v ∈ B := by
        rcases hparts with h | h
        · exact h
        · exact (Set.disjoint_left.mp hb.1 huA h.1).elim
      have hvN : v ∈ N := by
        simp only [N, Set.mem_iUnion]
        exact ⟨u, huS, by simpa [SimpleGraph.neighborSet] using huv⟩
      by_cases hvC : v ∈ C
      · have hvnotS : v ∉ S := by
          intro hvS
          exact Set.disjoint_left.mp hb.1 (hSsubA hvS) hparts'.2
        simpa only [D, Set.mem_union, Set.mem_sdiff] using
          (Or.inr (Or.inl ⟨hvC, hvnotS⟩) :
            (u ∈ Set.diff C S ∨ u ∈ Set.diff N C) ∨ (v ∈ Set.diff C S ∨ v ∈ Set.diff N C))
      · simpa only [D, Set.mem_union, Set.mem_sdiff] using
          (Or.inr (Or.inr ⟨hvN, hvC⟩) :
            (u ∈ Set.diff C S ∨ u ∈ Set.diff N C) ∨ (v ∈ Set.diff C S ∨ v ∈ Set.diff N C))
    · by_cases hvS : v ∈ S
      · have hvA : v ∈ A := hSsubA hvS
        have hparts := hb.2.2 huv.symm
        have hparts' : v ∈ A ∧ u ∈ B := by
          rcases hparts with h | h
          · exact h
          · exact (Set.disjoint_left.mp hb.1 hvA h.1).elim
        have huN : u ∈ N := by
          simp only [N, Set.mem_iUnion]
          exact ⟨v, hvS, by simpa [SimpleGraph.neighborSet] using huv.symm⟩
        by_cases huC : u ∈ C
        · have hunotS : u ∉ S := by
            intro huS'
            exact (Set.disjoint_left.mp hb.1 (hSsubA huS') hparts'.2).elim
          simpa only [D, Set.mem_union, Set.mem_sdiff] using
            (Or.inl (Or.inl ⟨huC, hunotS⟩) :
              (u ∈ Set.diff C S ∨ u ∈ Set.diff N C) ∨ (v ∈ Set.diff C S ∨ v ∈ Set.diff N C))
        · simpa only [D, Set.mem_union, Set.mem_sdiff] using
            (Or.inl (Or.inr ⟨huN, huC⟩) :
              (u ∈ Set.diff C S ∨ u ∈ Set.diff N C) ∨ (v ∈ Set.diff C S ∨ v ∈ Set.diff N C))
      · rcases hcover huv with huC | hvC
        · simpa only [D, Set.mem_union, Set.mem_sdiff] using
            (Or.inl (Or.inl ⟨huC, huS⟩) :
              (u ∈ Set.diff C S ∨ u ∈ Set.diff N C) ∨ (v ∈ Set.diff C S ∨ v ∈ Set.diff N C))
        · simpa only [D, Set.mem_union, Set.mem_sdiff] using
            (Or.inr (Or.inl ⟨hvC, hvS⟩) :
              (u ∈ Set.diff C S ∨ u ∈ Set.diff N C) ∨ (v ∈ Set.diff C S ∨ v ∈ Set.diff N C))
  have hminD := hmin D hDcover
  have hdisjCS : Disjoint (Set.diff C S) S := by
    apply Set.disjoint_left.mpr
    intro x hx hxS
    exact hx.2 hxS
  have hCdecomp : C = (Set.diff C S) ∪ S := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff]
    constructor
    · intro hx
      by_cases hxS : x ∈ S
      · exact Or.inr hxS
      · exact Or.inl ⟨hx, hxS⟩
    · rintro (⟨hx, _⟩ | hxS)
      · exact hx
      · exact hSsubC hxS
  have hCcard : C.ncard = (Set.diff C S).ncard + S.ncard := by
    calc
      C.ncard = ((Set.diff C S) ∪ S).ncard := congrArg Set.ncard hCdecomp
      _ = (Set.diff C S).ncard + S.ncard := Set.ncard_union_eq hdisjCS
  have hdisjDN : Disjoint (Set.diff C S) (Set.diff N C) := by
    apply Set.disjoint_left.mpr
    intro x hx hxN
    exact hxN.2 hx.1
  have hDcard : D.ncard = (Set.diff C S).ncard + (Set.diff N C).ncard := by
    simpa [D] using Set.ncard_union_eq hdisjDN
  rw [hCcard, hDcard] at hminD
  have hHall : S.ncard ≤ (Set.diff N C).ncard := by omega
  have hdisjLR : Disjoint L R := by
    apply Set.disjoint_left.mpr
    intro x hxL hxR
    exact Set.disjoint_left.mp hb.1 hxL.1 hxR.1
  have hneighbors : (⋃ x ∈ S, H.neighborSet x) = Set.diff N C := by
    ext y
    constructor
    · intro hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨x, hxS, hxyN⟩ := hy
      have hxyH : H.Adj x y := by simpa [H, SimpleGraph.neighborSet] using hxyN
      have hbetween := (SimpleGraph.between_adj.mp hxyH).2
      have hxL : x ∈ L := hS hxS
      rcases hbetween with ⟨_, hyR⟩ | ⟨hxR, _⟩
      · have hyG : G.Adj x y := (SimpleGraph.between_adj.mp hxyH).1
        have hyN : y ∈ N := by
          simp only [N, Set.mem_iUnion]
          exact ⟨x, hxS, by simpa [SimpleGraph.neighborSet] using hyG⟩
        exact ⟨hyN, hyR.2⟩
      · exact (Set.disjoint_left.mp hdisjLR hxL hxR).elim
    · rintro ⟨hyN, hyC⟩
      simp only [N, Set.mem_iUnion] at hyN
      obtain ⟨x, hxS, hxyN⟩ := hyN
      have hxyG : G.Adj x y := by simpa [SimpleGraph.neighborSet] using hxyN
      have hxL : x ∈ L := hS hxS
      have hparts := hb.2.2 hxyG
      have hyB : y ∈ B := by
        rcases hparts with h | h
        · exact h.2
        · exact (Set.disjoint_left.mp hb.1 hxL.1 h.1).elim
      have hyR : y ∈ R := ⟨hyB, hyC⟩
      have hxyH : H.Adj x y := (SimpleGraph.between_adj).2 ⟨hxyG, Or.inl ⟨hxL, hyR⟩⟩
      simp only [Set.mem_iUnion]
      exact ⟨x, hxS, by simpa [H, SimpleGraph.neighborSet] using hxyH⟩
  rw [hneighbors]
  exact hHall

/-- A crossing-edge graph is bipartite using its left side and its complement. -/
private theorem between_isBipartition {V : Type*} {G : SimpleGraph V} {L R : Set V}
    (hdisj : Disjoint L R) : IsBipartition (G.between L R) L Lᶜ := by
  refine ⟨?_, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    intro x hxL hxnotL
    exact hxnotL hxL
  · ext x
    simp
  · intro u v hadj
    rcases (SimpleGraph.between_adj.mp hadj).2 with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
    · exact Or.inl ⟨huL, fun hvL => (Set.disjoint_left.mp hdisj hvL hvR).elim⟩
    · exact Or.inr ⟨fun huL => (Set.disjoint_left.mp hdisj huL huR).elim, hvL⟩

/-- König's theorem: in a finite bipartite graph, the maximum matching size equals
the minimum vertex-cover size. -/
@[book_ref "dm-g-thm-konig"]
theorem bipartiteMatchingNumber_eq_vertexCoverNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Set V}
    (hb : IsBipartition G A B) : matchingNumber G = vertexCoverNumber G := by
  classical
  have hnonempty :
      {n : ℕ | ∃ C : Set V, VertexCover G C ∧ C.ncard = n}.Nonempty := by
    refine ⟨(Set.univ : Set V).ncard, ?_⟩
    exact ⟨Set.univ, (by intro u v hadj; exact Or.inl (Set.mem_univ u)), rfl⟩
  obtain ⟨C, hCcover, hCcard⟩ := Nat.sInf_mem hnonempty
  have hCmin : ∀ D, VertexCover G D → C.ncard ≤ D.ncard := by
    intro D hD
    have hDmem : D.ncard ∈ {n : ℕ | ∃ C : Set V, VertexCover G C ∧ C.ncard = n} :=
      ⟨D, hD, rfl⟩
    calc
      C.ncard = sInf {n : ℕ | ∃ C : Set V, VertexCover G C ∧ C.ncard = n} := hCcard
      _ ≤ D.ncard := Nat.sInf_le hDmem
  let LA : Set V := A ∩ C
  let RA : Set V := Set.diff B C
  let LB : Set V := B ∩ C
  let RB : Set V := Set.diff A C
  let H1 : SimpleGraph V := G.between LA RA
  let H2 : SimpleGraph V := G.between LB RB
  have hdisjLA_RA : Disjoint LA RA := by
    apply Set.disjoint_left.mpr
    intro x hxL hxR
    exact (Set.disjoint_left.mp hb.1 hxL.1 hxR.1).elim
  have hdisjLB_RB : Disjoint LB RB := by
    apply Set.disjoint_left.mpr
    intro x hxL hxR
    exact (Set.disjoint_left.mp hb.1.symm hxL.1 hxR.1).elim
  have hbBA : IsBipartition G B A := by
    refine ⟨hb.1.symm, ?_, ?_⟩
    · rw [Set.union_comm]
      exact hb.2.1
    · intro u v hadj
      rcases hb.2.2 hadj with h | h
      · exact Or.inr h
      · exact Or.inl h
  have hHall1 : ∀ S ⊆ LA, S.ncard ≤ (⋃ x ∈ S, H1.neighborSet x).ncard := by
    intro S hS
    have h := hall_crossing_left hb hCcover hCmin hS
    simpa [H1, LA, RA] using h
  have hHall2 : ∀ S ⊆ LB, S.ncard ≤ (⋃ x ∈ S, H2.neighborSet x).ncard := by
    intro S hS
    have h := hall_crossing_left hbBA hCcover hCmin hS
    simpa [H2, LB, RB] using h
  obtain ⟨K1, hK1sat, hK1match⟩ :=
    hall_marriage_finite H1 (between_isBipartition hdisjLA_RA) hHall1
  obtain ⟨K2, hK2sat, hK2match⟩ :=
    hall_marriage_finite H2 (between_isBipartition hdisjLB_RB) hHall2
  let M1 : G.Subgraph := K1.map (Hom.ofLE (SimpleGraph.between_le (G := G) (s := LA) (t := RA)))
  let M2 : G.Subgraph := K2.map (Hom.ofLE (SimpleGraph.between_le (G := G) (s := LB) (t := RB)))
  have hM1match : M1.IsMatching := by
    dsimp [M1]
    exact hK1match.map_ofLE (SimpleGraph.between_le (G := G) (s := LA) (t := RA))
  have hM2match : M2.IsMatching := by
    dsimp [M2]
    exact hK2match.map_ofLE (SimpleGraph.between_le (G := G) (s := LB) (t := RB))
  have hLAsat : LA ⊆ M1.verts := by
    intro x hx
    simpa [M1, SimpleGraph.Subgraph.map_verts] using hK1sat hx
  have hLBsat : LB ⊆ M2.verts := by
    intro x hx
    simpa [M2, SimpleGraph.Subgraph.map_verts] using hK2sat hx
  have hM1verts : M1.verts ⊆ LA ∪ RA := by
    intro x hx
    have hxK : x ∈ K1.verts := by
      simpa [M1, SimpleGraph.Subgraph.map_verts] using hx
    obtain ⟨y, hy⟩ := hK1match hxK
    have hxy : H1.Adj x y := K1.adj_sub hy.1
    rcases (SimpleGraph.between_adj.mp hxy).2 with ⟨hxL, hyR⟩ | ⟨hxR, hyL⟩
    · exact Or.inl hxL
    · exact Or.inr hxR
  have hM2verts : M2.verts ⊆ LB ∪ RB := by
    intro x hx
    have hxK : x ∈ K2.verts := by
      simpa [M2, SimpleGraph.Subgraph.map_verts] using hx
    obtain ⟨y, hy⟩ := hK2match hxK
    have hxy : H2.Adj x y := K2.adj_sub hy.1
    rcases (SimpleGraph.between_adj.mp hxy).2 with ⟨hxL, hyR⟩ | ⟨hxR, hyL⟩
    · exact Or.inl hxL
    · exact Or.inr hxR
  have hdisjParts : Disjoint (LA ∪ RA) (LB ∪ RB) := by
    apply Set.disjoint_left.mpr
    intro x hx1 hx2
    rcases hx1 with hxLA | hxRA
    · rcases hx2 with hxLB | hxRB
      · exact (Set.disjoint_left.mp hb.1 hxLA.1 hxLB.1).elim
      · exact hxRB.2 hxLA.2
    · rcases hx2 with hxLB | hxRB
      · exact hxRA.2 hxLB.2
      · exact (Set.disjoint_left.mp hb.1 hxRB.1 hxRA.1).elim
  have hdisjSupport : Disjoint M1.support M2.support := by
    apply Set.disjoint_left.mpr
    intro x hx1 hx2
    have hx1v : x ∈ M1.verts := by simpa [hM1match.support_eq_verts] using hx1
    have hx2v : x ∈ M2.verts := by simpa [hM2match.support_eq_verts] using hx2
    exact (Set.disjoint_left.mp hdisjParts (hM1verts hx1v) (hM2verts hx2v)).elim
  let M : G.Subgraph := M1 ⊔ M2
  have hMmatch : M.IsMatching := by
    dsimp [M]
    exact hM1match.sup hM2match hdisjSupport
  have hCparts : C ⊆ LA ∪ LB := by
    intro x hxC
    have hxAB : x ∈ A ∪ B := by rw [hb.2.1]; simp
    rcases hxAB with hxA | hxB
    · exact Or.inl ⟨hxA, hxC⟩
    · exact Or.inr ⟨hxB, hxC⟩
  have hMvertsEq : M.verts = M1.verts ∪ M2.verts := SimpleGraph.Subgraph.verts_sup M1 M2
  have hMcoverSat : C ⊆ M.verts := by
    intro x hxC
    rw [hMvertsEq]
    rcases hCparts hxC with hxLA | hxLB
    · exact Or.inl (hLAsat hxLA)
    · exact Or.inr (hLBsat hxLB)
  have hcross1 : ∀ ⦃u v⦄, K1.Adj u v →
      (u ∈ C ∧ v ∉ C) ∨ (v ∈ C ∧ u ∉ C) := by
    intro u v hadj
    have hbase : H1.Adj u v := K1.adj_sub hadj
    rcases (SimpleGraph.between_adj.mp hbase).2 with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
    · exact Or.inl ⟨by simpa [LA] using huL.2, by simpa [RA] using hvR.2⟩
    · exact Or.inr ⟨by simpa [LA] using hvL.2, by simpa [RA] using huR.2⟩
  have hcross2 : ∀ ⦃u v⦄, K2.Adj u v →
      (u ∈ C ∧ v ∉ C) ∨ (v ∈ C ∧ u ∉ C) := by
    intro u v hadj
    have hbase : H2.Adj u v := K2.adj_sub hadj
    rcases (SimpleGraph.between_adj.mp hbase).2 with ⟨huL, hvR⟩ | ⟨huR, hvL⟩
    · exact Or.inl ⟨by simpa [LB] using huL.2, by simpa [RB] using hvR.2⟩
    · exact Or.inr ⟨by simpa [LB] using hvL.2, by simpa [RB] using huR.2⟩
  have hcross : ∀ ⦃u v⦄, M.Adj u v →
      (u ∈ C ∧ v ∉ C) ∨ (v ∈ C ∧ u ∉ C) := by
    intro u v hadj
    rcases SimpleGraph.Subgraph.sup_adj.mp (show (M1 ⊔ M2).Adj u v from by simpa [M] using hadj) with h1 | h2
    · have hk1 : K1.Adj u v := by simpa [M1, SimpleGraph.Subgraph.map_adj] using h1
      exact hcross1 hk1
    · have hk2 : K2.Adj u v := by simpa [M2, SimpleGraph.Subgraph.map_adj] using h2
      exact hcross2 hk2
  have hMcard : Nat.card M.edgeSet = C.ncard :=
    matching_card_eq_cover_of_saturates hMmatch hCcover hMcoverSat hcross
  let matchSet : Set ℕ := {n : ℕ | ∃ M : Matching G, n = Nat.card M.1.edgeSet}
  have hmatchBound : ∀ n ∈ matchSet, n ≤ C.ncard := by
    intro n hn
    rcases hn with ⟨M', hcard⟩
    rw [hcard]
    exact matching_card_le_cover M'.2 hCcover
  have hmatchNonempty : matchSet.Nonempty := ⟨Nat.card M.edgeSet, ⟨⟨M, hMmatch⟩, rfl⟩⟩
  have hmatchBounded : BddAbove matchSet := ⟨C.ncard, hmatchBound⟩
  have hupper : matchingNumber G ≤ C.ncard := by
    change sSup matchSet ≤ C.ncard
    exact csSup_le hmatchNonempty hmatchBound
  have hlower : C.ncard ≤ matchingNumber G := by
    change C.ncard ≤ sSup matchSet
    exact le_csSup hmatchBounded ⟨⟨M, hMmatch⟩, hMcard.symm⟩
  have hmatching : matchingNumber G = C.ncard := le_antisymm hupper hlower
  have hcoverNumber : vertexCoverNumber G = C.ncard := by
    unfold vertexCoverNumber
    exact hCcard.symm
  rw [hcoverNumber]
  exact hmatching

/-- A vertex cut disconnects the graph or leaves a one-vertex graph after deletion. -/
@[book_ref "dm-g-def-connectivity"]
def VertexCut {V : Type*} [Fintype V] (G : SimpleGraph V) (X : Set V) : Prop :=
  ¬ (G.induce Xᶜ).Connected ∨ Nat.card {v : V // v ∈ Xᶜ} = 1

/-- An edge cut is a set of edges whose deletion disconnects the graph. -/
@[book_ref "dm-g-def-connectivity"]
def EdgeCut {V : Type*} (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧ ¬ (G.deleteEdges F).Connected

/-- The textbook k-connected predicate, with finite vertex cardinality. -/
@[book_ref "dm-g-def-connectivity"]
def IsKConnected {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ X : Set V, X.ncard < k → (G.induce Xᶜ).Connected

/-- Vertex connectivity, with the chapter's complete and disconnected conventions. -/
@[book_ref "dm-g-def-connectivity"]
noncomputable def vertexConnectivity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  by
    classical
    exact if G = ⊤ then Fintype.card V - 1
      else if G.Connected then
        sInf {k : ℕ | ∃ X : Set V, X.ncard = k ∧ VertexCut G X}
      else 0

/-- Edge connectivity, with the chapter's complete, singleton, and disconnected conventions. -/
@[book_ref "dm-g-def-connectivity"]
noncomputable def edgeConnectivity {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  by
    classical
    exact if Fintype.card V ≤ 1 then 0
      else if G.Connected then
        if G = ⊤ then Fintype.card V - 1
        else sInf {k : ℕ | ∃ F : Set (Sym2 V), F.ncard = k ∧ EdgeCut G F}
      else 0

/-- Deleting the edges incident to a minimum-degree vertex gives an edge cut, so edge connectivity is at most minimum degree. -/
theorem edgeConnectivity_le_minDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : edgeConnectivity G ≤ G.minDegree := by
  classical
  by_cases hcard : Fintype.card V ≤ 1
  · simp [edgeConnectivity, hcard]
  by_cases hconn : G.Connected
  · by_cases htop : G = ⊤
    · simp [edgeConnectivity, hcard, htop, minDegree_top]
    · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
      let F : Set (Sym2 V) := G.incidenceSet v
      have hcut : EdgeCut G F := by
        refine ⟨?_, ?_⟩
        · simpa [F] using G.incidenceSet_subset v
        · intro hdel
          letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          obtain ⟨w, hw⟩ := exists_ne v
          have hIso : (G.deleteEdges F).IsIsolated v := by
            intro w hadj
            rw [SimpleGraph.deleteEdges_adj] at hadj
            apply hadj.2
            change s(v, w) ∈ G.incidenceSet v
            exact G.mk'_mem_incidenceSet_left_iff.mpr hadj.1
          have hzero : (G.deleteEdges F).degree v = 0 := hIso.degree_eq_zero
          exact (SimpleGraph.not_reachable_of_left_degree_zero hw.symm hzero)
            (hdel.preconnected v w)
      have hFcard : F.ncard = G.degree v := by
        simpa [F, ← Set.fintypeCard_eq_ncard] using G.card_incidenceSet_eq_degree v
      have hle : edgeConnectivity G ≤ F.ncard := by
        simp only [edgeConnectivity, hcard, hconn, htop]
        exact Nat.sInf_le ⟨F, rfl, hcut⟩
      exact le_trans hle (le_of_eq (hFcard.trans hv.symm))
  · simp [edgeConnectivity, hcard, hconn]

/-- Reachability preserves any set closed under adjacency. -/
private theorem reachable_preserves_of_adj_closed {V : Type*} (G : SimpleGraph V) (S : Set V)
    (hclosed : ∀ ⦃u v : V⦄, u ∈ S → G.Adj u v → v ∈ S)
    {u v : V} (h : G.Reachable u v) (hu : u ∈ S) : v ∈ S := by
  rw [G.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hu
  | @tail a b c hbc ih => exact hclosed ih hbc

/-- Any finite edge cut yields a vertex cut of no larger size. -/
private theorem vertexCut_card_le_of_edgeCut {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (F : Set (Sym2 V)) (hF : EdgeCut G F) :
    ∃ X : Set V, VertexCut G X ∧ X.ncard ≤ F.ncard := by
  classical
  let H := G.deleteEdges F
  have hHnot : ¬ H.Connected := by simpa [H] using hF.2
  let r : V := Classical.choice ‹Nonempty V›
  have hmissing : ∃ w, ¬ H.Reachable r w := by
    by_contra h
    apply hHnot
    rw [H.connected_iff_exists_forall_reachable]
    exact ⟨r, fun w => by
      by_contra hw
      exact h ⟨w, hw⟩⟩
  obtain ⟨s, hs⟩ := hmissing
  let A : Set V := {x | H.Reachable r x}
  have hrA : r ∈ A := by simp [A]
  have hsA : s ∉ A := by simpa [A] using hs
  let B : Set V := {x | x ∈ A ∧ ∃ y, y ∉ A ∧ G.Adj x y}
  have hBsub : B ⊆ A := fun _ hx => hx.1
  have hcross {x y : V} (hx : x ∈ A) (hy : y ∉ A) (hxy : G.Adj x y) :
      s(x, y) ∈ F := by
    by_contra hnot
    have hxR : H.Reachable r x := by simpa [A] using hx
    have hxyH : H.Adj x y := by
      change (G.deleteEdges F).Adj x y
      rw [SimpleGraph.deleteEdges_adj]
      exact ⟨hxy, hnot⟩
    exact hy (by simpa [A] using hxR.trans hxyH.reachable)
  by_cases hAB : A ⊆ B
  · let X : Set V := (A \ {r}) ∪ {x | x ∉ A ∧ G.Adj r x}
    have hrnotX : r ∉ X := by simp [X, hrA]
    let f : V → Sym2 V := fun x =>
      if hx : x ∈ A then s(x, Classical.choose (hAB hx).2) else s(r, x)
    have hf : ∀ x ∈ X, f x ∈ F := by
      intro x hxX
      by_cases hxA : x ∈ A
      · simp only [f, dif_pos hxA]
        exact hcross hxA (Classical.choose_spec (hAB hxA).2).1
          (Classical.choose_spec (hAB hxA).2).2
      · have hxW : x ∉ A ∧ G.Adj r x := by simpa [X, hxA] using hxX
        simp only [f, dif_neg hxA]
        exact hcross hrA hxW.1 hxW.2
    have hinj : Set.InjOn f X := by
      intro x hxX y hyX hxy
      by_cases hxA : x ∈ A
      · have hxNe : x ≠ r := by
          intro hxr
          subst x
          exact hrnotX hxX
        by_cases hyA : y ∈ A
        · have hyNe : y ≠ r := by
            intro hyr
            subst y
            exact hrnotX hyX
          have hedge : s(x, Classical.choose (hAB hxA).2) =
              s(y, Classical.choose (hAB hyA).2) := by
            simpa [f, hxA, hyA] using hxy
          rcases Sym2.eq_iff.mp hedge with ⟨hxy, _⟩ | ⟨hcross, _⟩
          · exact hxy
          · have hyout := (Classical.choose_spec (hAB hyA).2).1
            exact False.elim (hyout (hcross ▸ hxA))
        · have hedge : s(x, Classical.choose (hAB hxA).2) = s(r, y) := by
            simpa [f, hxA, hyA] using hxy
          rcases Sym2.eq_iff.mp hedge with ⟨hxr, _⟩ | ⟨hxy, _⟩
          · exact False.elim (hxNe hxr)
          · exact False.elim (hyA (hxy ▸ hxA))
      · by_cases hyA : y ∈ A
        · have hyNe : y ≠ r := by
            intro hyr
            subst y
            exact hrnotX hyX
          have hedge : s(r, x) = s(y, Classical.choose (hAB hyA).2) := by
            simpa [f, hxA, hyA] using hxy
          rcases Sym2.eq_iff.mp hedge with ⟨hry, _⟩ | ⟨hrz, _⟩
          · exact False.elim (hyNe hry.symm)
          · have hzout := (Classical.choose_spec (hAB hyA).2).1
            exact False.elim (hzout (hrz ▸ hrA))
        · have hedge : s(r, x) = s(r, y) := by
            simpa [f, hxA, hyA] using hxy
          exact (Sym2.congr_right).mp hedge
    have hXcard : X.ncard ≤ F.ncard := Set.ncard_le_ncard_of_injOn f hf hinj
    have hXcut : VertexCut G X := by
      by_cases hmore : ∃ y, y ∈ Xᶜ ∧ y ≠ r
      · left
        let K : SimpleGraph {y : V // y ∈ Xᶜ} := G.induce Xᶜ
        let r' : {y : V // y ∈ Xᶜ} := ⟨r, hrnotX⟩
        obtain ⟨y, hyX, hyr⟩ := hmore
        let y' : {y : V // y ∈ Xᶜ} := ⟨y, hyX⟩
        have hnotA (z : V) (hz : z ∈ Xᶜ) (hzr : z ≠ r) : z ∉ A := by
          intro hzA
          apply hz
          simp [X, hzA, hzr]
        have hnoAdj (z : V) (hz : z ∈ Xᶜ) (hzr : z ≠ r) : ¬ G.Adj r z := by
          intro hAdj
          apply hz
          simp [X, hnotA z hz hzr, hAdj]
        have hIso : K.IsIsolated r' := by
          intro z hadj
          have hzNe : z.1 ≠ r := by
            intro hz
            apply hadj.ne
            exact Subtype.ext hz.symm
          have hadjG : G.Adj r z.1 := by simpa [K] using hadj
          exact hnoAdj z.1 z.2 hzNe hadjG
        have hzero : K.degree r' = 0 := hIso.degree_eq_zero
        have hr'y' : r' ≠ y' := by
          intro heq
          exact hyr (congrArg Subtype.val heq).symm
        have hnotConn : ¬ K.Connected := by
          intro hconn
          exact (SimpleGraph.not_reachable_of_left_degree_zero hr'y' hzero)
            (hconn.preconnected r' y')
        exact hnotConn
      · right
        have hunique (y : V) (hy : y ∈ Xᶜ) : y = r := by
          by_contra hyne
          exact hmore ⟨y, hy, hyne⟩
        have hcard : Fintype.card {y : V // y ∈ Xᶜ} = 1 := by
          rw [Fintype.card_eq_one_iff]
          exact ⟨⟨r, hrnotX⟩, fun y => Subtype.ext (hunique y.1 y.2)⟩
        simpa [Nat.card_eq_fintype_card] using hcard
    exact ⟨X, hXcut, hXcard⟩
  · obtain ⟨a, haA, haNotB⟩ := Set.not_subset.mp hAB
    have hsNotB : s ∉ B := fun hsB => hsA (hBsub hsB)
    have hXcut : VertexCut G B := by
      left
      let K : SimpleGraph {y : V // y ∈ Bᶜ} := G.induce Bᶜ
      let a' : {y : V // y ∈ Bᶜ} := ⟨a, haNotB⟩
      let s' : {y : V // y ∈ Bᶜ} := ⟨s, hsNotB⟩
      intro hconn
      let A' : Set {y : V // y ∈ Bᶜ} := {y | y.1 ∈ A}
      have hclosed (u v : {y : V // y ∈ Bᶜ}) (hu : u.1 ∈ A) (huv : K.Adj u v) :
          v.1 ∈ A := by
        have huvG : G.Adj u.1 v.1 := by simpa [K] using huv
        by_contra hv
        have huB : u.1 ∈ B := ⟨hu, v.1, hv, huvG⟩
        exact u.2 huB
      have hclosed' : ∀ ⦃u v : {y : V // y ∈ Bᶜ}⦄, u ∈ A' → K.Adj u v → v ∈ A' := by
        intro u v hu huv
        exact hclosed u v (by simpa [A'] using hu) huv
      have haA' : a' ∈ A' := by simpa [A'] using haA
      have hsA' : s' ∈ A' :=
        reachable_preserves_of_adj_closed K A' hclosed' (hconn.preconnected a' s') haA'
      exact hsA (by simpa [A', s'] using hsA')
    let f : V → Sym2 V := fun x =>
      if hx : x ∈ B then s(x, Classical.choose hx.2) else s(x, x)
    have hf : ∀ x ∈ B, f x ∈ F := by
      intro x hx
      simp only [f, dif_pos hx]
      exact hcross hx.1 (Classical.choose_spec hx.2).1 (Classical.choose_spec hx.2).2
    have hinj : Set.InjOn f B := by
      intro x hx y hy hxy
      have hedge : s(x, Classical.choose hx.2) = s(y, Classical.choose hy.2) := by
        simpa [f, hx, hy] using hxy
      rcases Sym2.eq_iff.mp hedge with ⟨hxy, _⟩ | ⟨hcross, _⟩
      · exact hxy
      · have hyout := (Classical.choose_spec hy.2).1
        exact False.elim (hyout (hcross ▸ hx.1))
    have hBcard : B.ncard ≤ F.ncard := Set.ncard_le_ncard_of_injOn f hf hinj
    exact ⟨B, hXcut, hBcard⟩
/-- For every nonempty finite graph, vertex connectivity is at most edge connectivity, which is at most minimum degree. -/
@[book_ref "dm-g-thm-connectivity-ineq"]
theorem vertexConnectivity_le_edgeConnectivity_le_minDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    vertexConnectivity G ≤ edgeConnectivity G ∧ edgeConnectivity G ≤ G.minDegree := by
  constructor
  · classical
    by_cases htop : G = ⊤
    · by_cases hsmall : Fintype.card V ≤ 1
      · have hpos : 0 < Fintype.card V := Fintype.card_pos
        have hcard : Fintype.card V = 1 := by omega
        simp [vertexConnectivity, edgeConnectivity, htop, hsmall, hcard]
      · simp [vertexConnectivity, edgeConnectivity, htop, hsmall]
    · by_cases hconn : G.Connected
      · have hlarge : 1 < Fintype.card V := by
          by_contra h
          have hcard : Fintype.card V ≤ 1 := by omega
          have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
          have hG : G = ⊤ := by
            ext u v
            by_cases huv : u = v
            · subst v
              simp
            · exact (huv (hsub.elim u v)).elim
          exact htop hG
        have hsmall : ¬ Fintype.card V ≤ 1 := by omega
        letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hlarge
        have hdel : G.deleteEdges G.edgeSet = (⊥ : SimpleGraph V) := by
          apply SimpleGraph.deleteEdges_eq_bot.mpr
          exact Set.Subset.rfl
        have hAllCut : EdgeCut G G.edgeSet := by
          refine ⟨Set.Subset.rfl, ?_⟩
          rw [hdel]
          exact SimpleGraph.not_connected_bot
        have hcuts :
            {k : ℕ | ∃ F : Set (Sym2 V), F.ncard = k ∧ EdgeCut G F}.Nonempty :=
          ⟨G.edgeSet.ncard, ⟨G.edgeSet, rfl, hAllCut⟩⟩
        obtain ⟨Fmin, hFmin, hFcut⟩ := Nat.sInf_mem hcuts
        have hminValue : edgeConnectivity G = Fmin.ncard := by
          simpa [edgeConnectivity, hsmall, hconn, htop] using hFmin.symm
        obtain ⟨X, hXcut, hXle⟩ := vertexCut_card_le_of_edgeCut G Fmin hFcut
        have hκ : vertexConnectivity G ≤ X.ncard := by
          simp [vertexConnectivity, htop, hconn]
          exact Nat.sInf_le ⟨X, rfl, hXcut⟩
        exact le_trans hκ (le_trans hXle (le_of_eq hminValue.symm))
      · simp [vertexConnectivity, edgeConnectivity, htop, hconn]
  · exact edgeConnectivity_le_minDegree G
/-- An A-B path is a simple path with endpoints in the specified disjoint terminal sets and
no internal vertex in either terminal set. -/
@[book_ref "dm-g-def-separator"]
def IsABPath {V : Type*} {G : SimpleGraph V} (A B : Set V) {u v : V}
    (p : G.Walk u v) : Prop :=
  Disjoint A B ∧ p.IsPath ∧ u ∈ A ∧ v ∈ B ∧
    ∀ w, w ∈ p.support → w ≠ u → w ≠ v → w ∉ A ∪ B

/-- A vertex set separates A from B if it meets every A-B path. -/
@[book_ref "dm-g-def-separator"]
def Separates {V : Type*} {G : SimpleGraph V} (A B X : Set V) : Prop :=
  Disjoint A B ∧ ∀ ⦃u v⦄ (p : G.Walk u v), IsABPath A B p →
    ∃ w, w ∈ p.support ∧ w ∈ X

/-- Internally vertex-disjoint paths may share endpoints but no internal vertex. -/
@[book_ref "dm-g-def-separator"]
def InternallyVertexDisjoint {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (p : G.Walk u v) (q : G.Walk x y) : Prop :=
  p.IsPath ∧ q.IsPath ∧
    (∀ z, z ∈ p.support → z ≠ u → z ≠ v → z ∉ q.support) ∧
    (∀ z, z ∈ q.support → z ≠ x → z ≠ y → z ∉ p.support)

/-- Paths are vertex-disjoint when their vertex supports do not meet. -/
@[book_ref "dm-g-def-separator"]
def VertexDisjoint {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (p : G.Walk u v) (q : G.Walk x y) : Prop :=
  p.IsPath ∧ q.IsPath ∧ ∀ z, z ∈ p.support → z ∉ q.support

/-- Paths are edge-disjoint when their edge lists have no common edge. -/
@[book_ref "dm-g-def-separator"]
def EdgeDisjoint {V : Type*} {G : SimpleGraph V} {u v x y : V}
    (p : G.Walk u v) (q : G.Walk x y) : Prop :=
  p.IsPath ∧ q.IsPath ∧ ∀ e, e ∈ p.edges → e ∉ q.edges
/-- A finite family of pairwise edge-disjoint walks meeting a finite edge set has size at most that set. -/
theorem edgeDisjointWalkFamily_le_separatorCard {V : Type*} {G : SimpleGraph V} {u v : V}
    (P : Finset (G.Walk u v)) (F : Finset (Sym2 V))
    (hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ e, e ∈ p.edges → e ∉ q.edges)
    (hmeets : ∀ p ∈ P, ∃ e, e ∈ p.edges ∧ e ∈ F) :
    P.card ≤ F.card := by
  classical
  let D := {p : G.Walk u v // p ∈ P}
  let E := {e : Sym2 V // e ∈ F}
  let edgeOf (p : D) : Sym2 V := Classical.choose (hmeets p.1 p.2)
  have hEdge (p : D) : edgeOf p ∈ p.1.edges := (Classical.choose_spec (hmeets p.1 p.2)).1
  have hInF (p : D) : edgeOf p ∈ F := (Classical.choose_spec (hmeets p.1 p.2)).2
  let f : D → E := fun p => ⟨edgeOf p, hInF p⟩
  have hf : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    by_contra hne
    have hnot := hdisj p.1 p.2 q.1 q.2 hne (edgeOf p) (hEdge p)
    apply hnot
    have heq : edgeOf p = edgeOf q := congrArg Subtype.val hpq
    rw [heq]
    exact hEdge q
  have hcard := Fintype.card_le_of_injective f hf
  simpa [D, E] using hcard

/-- A walk avoiding a deleted finite edge set remains in the edge-deleted graph. -/
theorem walkReachable_of_avoiding_removedEdges {V : Type*} {G : SimpleGraph V}
    (F : Finset (Sym2 V)) {u v : V} :
    ∀ p : G.Walk u v, (∀ e, e ∈ p.edges → e ∉ F) → (G.deleteEdges F).Reachable u v := by
  intro p
  induction p with
  | nil =>
      intro _
      exact (Walk.nil : (G.deleteEdges F).Walk _ _).reachable
  | @cons u v w huv p ih =>
      intro havoid
      have hfirstmem : s(u, v) ∈ (Walk.cons huv p).edges := by simp [Walk.edges_cons]
      have hfirst : s(u, v) ∉ F := havoid _ hfirstmem
      have hAdj : (G.deleteEdges F).Adj u v := by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨huv, hfirst⟩
      have htail : ∀ e, e ∈ p.edges → e ∉ F := by
        intro e he
        apply havoid e
        rw [Walk.edges_cons]
        exact List.mem_cons_of_mem _ he
      exact (Walk.cons hAdj Walk.nil).reachable.trans (ih htail)

/-- A separator edge set meets every walk if deleting it destroys reachability. -/
theorem walk_meets_separator_of_no_deleted_reachability {V : Type*} {G : SimpleGraph V}
    (F : Finset (Sym2 V)) {u v : V} (p : G.Walk u v)
    (hno : ¬ (G.deleteEdges F).Reachable u v) : ∃ e, e ∈ p.edges ∧ e ∈ F := by
  by_contra h
  apply hno
  apply walkReachable_of_avoiding_removedEdges F p
  intro e he
  by_contra hF
  exact h ⟨e, he, hF⟩

/-- Edge-disjoint walks never outnumber a finite edge set whose deletion separates their endpoints. -/
theorem edgeDisjointWalkFamily_le_deletedSeparatorCard {V : Type*} {G : SimpleGraph V} {u v : V}
    (P : Finset (G.Walk u v)) (F : Finset (Sym2 V))
    (hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ e, e ∈ p.edges → e ∉ q.edges)
    (hno : ¬ (G.deleteEdges F).Reachable u v) : P.card ≤ F.card := by
  apply edgeDisjointWalkFamily_le_separatorCard P F hdisj
  intro p hp
  exact walk_meets_separator_of_no_deleted_reachability F p hno


/-- A network has finitely many vertices and a finite set of directed arcs with nonnegative capacities. -/
@[book_ref "dm-g-def-network"]
structure Network (V : Type*) [Fintype V] where
  arcs : Finset (V × V)
  sourceVertex : V
  sinkVertex : V
  source_ne_sink : sourceVertex ≠ sinkVertex
  capacity : {a : V × V // a ∈ arcs} → ℝ
  capacity_nonnegative : ∀ a, 0 ≤ capacity a

namespace Network

universe u

variable {V : Type u} [Fintype V] (N : Network V)

/-- The arc type of a network, with tail and head taken from the ordered pair. -/
abbrev Arc := {a : V × V // a ∈ N.arcs}

/-- Flow conservation and capacity bounds for an arc flow. -/
@[book_ref "dm-g-def-network"]
noncomputable def FeasibleFlow (f : N.Arc → ℝ) : Prop := by
  classical
  exact (∀ a, 0 ≤ f a ∧ f a ≤ N.capacity a) ∧
    ∀ v, v ≠ N.sourceVertex → v ≠ N.sinkVertex →
      (∑ a : N.Arc, if a.1.2 = v then f a else 0) =
        ∑ a : N.Arc, if a.1.1 = v then f a else 0

/-- The flow value is the source's outgoing flow minus incoming flow. -/
@[book_ref "dm-g-def-network"]
noncomputable def flowValue (f : N.Arc → ℝ) : ℝ := by
  classical
  exact (∑ a : N.Arc, if a.1.1 = N.sourceVertex then f a else 0) -
    ∑ a : N.Arc, if a.1.2 = N.sourceVertex then f a else 0

/-- A source-sink cut is the partition determined by a source-containing vertex set. -/
@[book_ref "dm-g-def-cut"]
def IsCut (S : Set V) : Prop := N.sourceVertex ∈ S ∧ N.sinkVertex ∉ S

/-- The cut capacity counts only arcs leaving the source side. -/
@[book_ref "dm-g-def-cut"]
noncomputable def cutCapacity (S : Set V) : ℝ := by
  classical
  exact ∑ a : N.Arc, if a.1.1 ∈ S ∧ a.1.2 ∉ S then N.capacity a else 0

/-- Flow across a cut is forward flow minus reverse flow. -/
@[book_ref "dm-g-def-cut"]
noncomputable def flowAcross (f : N.Arc → ℝ) (S : Set V) : ℝ := by
  classical
  exact (∑ a : N.Arc, if a.1.1 ∈ S ∧ a.1.2 ∉ S then f a else 0) -
    ∑ a : N.Arc, if a.1.1 ∉ S ∧ a.1.2 ∈ S then f a else 0

/-- For any feasible flow and source-sink cut, the net flow across the cut is the
flow value and is at most the cut capacity. -/
@[book_ref "dm-g-thm-weak-duality"]
theorem weakDuality (f : N.Arc → ℝ) (hf : N.FeasibleFlow f) {S : Set V}
    (hS : N.IsCut S) :
    N.flowValue f = N.flowAcross f S ∧ N.flowAcross f S ≤ N.cutCapacity S := by
  classical
  let verts : Finset V := Finset.univ.filter fun v => v ∈ S
  let out : V → ℝ := fun v => ∑ a : N.Arc, if a.1.1 = v then f a else 0
  let inc : V → ℝ := fun v => ∑ a : N.Arc, if a.1.2 = v then f a else 0
  have hcut : (∑ v ∈ verts, (out v - inc v)) = N.flowAcross f S := by
    change
      (∑ v ∈ verts, ((∑ a : N.Arc, if a.1.1 = v then f a else 0) -
        ∑ a : N.Arc, if a.1.2 = v then f a else 0)) = _
    rw [Finset.sum_sub_distrib]
    conv_lhs =>
      congr
      · rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    unfold flowAcross
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases htail : a.1.1 ∈ S
    · by_cases hhead : a.1.2 ∈ S
      · simp [verts, htail, hhead, eq_comm]
      · simp [verts, htail, hhead, eq_comm]
    · by_cases hhead : a.1.2 ∈ S
      · simp [verts, htail, hhead, eq_comm]
      · simp [verts, htail, hhead, eq_comm]
  have hsource : (∑ v ∈ verts, (out v - inc v)) = N.flowValue f := by
    rw [Finset.sum_eq_single N.sourceVertex]
    · simp [flowValue, out, inc]
    · intro v hv hvs
      have hvS : v ∈ S := by simpa [verts] using hv
      have hvt : v ≠ N.sinkVertex := by
        intro h
        subst v
        exact hS.2 hvS
      have hbalance := hf.2 v hvs hvt
      simp only [out, inc]
      linarith [hbalance]
    · simp [verts, hS.1]
  have hvalue : N.flowValue f = N.flowAcross f S := hsource.symm.trans hcut
  have hbound : N.flowAcross f S ≤ N.cutCapacity S := by
    unfold flowAcross cutCapacity
    have hout :
        (∑ a : N.Arc, if a.1.1 ∈ S ∧ a.1.2 ∉ S then f a else 0) ≤
          ∑ a : N.Arc, if a.1.1 ∈ S ∧ a.1.2 ∉ S then N.capacity a else 0 := by
      apply Finset.sum_le_sum
      intro a ha
      by_cases h : a.1.1 ∈ S ∧ a.1.2 ∉ S
      · simp [h, (hf.1 a).2]
      · simp [h]
    have hin :
        0 ≤ ∑ a : N.Arc, if a.1.1 ∉ S ∧ a.1.2 ∈ S then f a else 0 := by
      apply Finset.sum_nonneg
      intro a ha
      by_cases h : a.1.1 ∉ S ∧ a.1.2 ∈ S
      · simp [h, (hf.1 a).1]
      · simp [h]
    linarith
  exact ⟨hvalue, hbound⟩

/-- The total flow on arcs leaving a vertex. -/
noncomputable def outflow (f : N.Arc → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ a : N.Arc, if a.1.1 = v then f a else 0

/-- The total flow on arcs entering a vertex. -/
noncomputable def inflow (f : N.Arc → ℝ) (v : V) : ℝ := by
  classical
  exact ∑ a : N.Arc, if a.1.2 = v then f a else 0

private theorem continuous_outflow (v : V) :
    Continuous (fun f : N.Arc → ℝ => N.outflow f v) := by
  classical
  unfold outflow
  exact continuous_finsetSum _ (fun a ha => by
    by_cases h : a.1.1 = v
    · simpa [h] using (continuous_apply (A := fun _ : N.Arc => ℝ) a)
    · simpa [h] using (continuous_const : Continuous (fun _ : N.Arc → ℝ => (0 : ℝ))))

private theorem continuous_inflow (v : V) :
    Continuous (fun f : N.Arc → ℝ => N.inflow f v) := by
  classical
  unfold inflow
  exact continuous_finsetSum _ (fun a ha => by
    by_cases h : a.1.2 = v
    · simpa [h] using (continuous_apply (A := fun _ : N.Arc => ℝ) a)
    · simpa [h] using (continuous_const : Continuous (fun _ : N.Arc → ℝ => (0 : ℝ))))

/-- The feasible real-capacity flows form a compact set. -/
private theorem feasibleFlowSet_isCompact : IsCompact {f : N.Arc → ℝ | N.FeasibleFlow f} := by
  classical
  let box : Set (N.Arc → ℝ) := Set.pi Set.univ (fun a => Set.Icc 0 (N.capacity a))
  let balances : Set (N.Arc → ℝ) := ⋂ v : V,
    if v ≠ N.sourceVertex ∧ v ≠ N.sinkVertex then
      {f : N.Arc → ℝ | N.inflow f v = N.outflow f v}
    else Set.univ
  have hbox : IsCompact box := by
    dsimp [box]
    exact isCompact_univ_pi (fun a => isCompact_Icc)
  have hbalances : IsClosed balances := by
    dsimp [balances]
    apply isClosed_iInter
    intro v
    by_cases h : v ≠ N.sourceVertex ∧ v ≠ N.sinkVertex
    · simp [h]
      exact isClosed_eq (N.continuous_inflow v) (N.continuous_outflow v)
    · simp [h]
  have hset : {f : N.Arc → ℝ | N.FeasibleFlow f} = box ∩ balances := by
    ext f
    simp [FeasibleFlow, box, balances, outflow, inflow, Pi.le_def, forall_and, and_comm]
  rw [hset]
  exact hbox.inter_right hbalances

/-- A feasible flow of maximum value exists for every finite network with real capacities. -/
private theorem exists_maximumFlow :
    ∃ f : N.Arc → ℝ, N.FeasibleFlow f ∧
      ∀ g, N.FeasibleFlow g → N.flowValue g ≤ N.flowValue f := by
  classical
  have hzero : N.FeasibleFlow (fun _ => 0) := by
    constructor
    · intro a
      exact ⟨le_rfl, N.capacity_nonnegative a⟩
    · intro v hvs hvt
      simp [inflow, outflow]
  have hvalue : Continuous (fun f : N.Arc → ℝ => N.flowValue f) := by
    unfold flowValue
    exact (N.continuous_outflow N.sourceVertex).sub
      (N.continuous_inflow N.sourceVertex)
  obtain ⟨f, hf, hmax⟩ := N.feasibleFlowSet_isCompact.exists_isMaxOn
    ⟨fun _ => 0, hzero⟩ hvalue.continuousOn
  refine ⟨f, hf, ?_⟩
  intro g hg
  exact hmax hg

/-- The unused capacity on a forward residual move, or the cancellable flow on a backward one. -/
def residualCapacity (f : N.Arc → ℝ) (a : N.Arc) (forward : Bool) : ℝ :=
  if forward then N.capacity a - f a else f a

/-- A residual move records both the original arc and whether it is used forward or backward. -/
structure ResidualMove (f : N.Arc → ℝ) where
  arc : N.Arc
  forward : Bool
  residual_positive : 0 < N.residualCapacity f arc forward

/-- The tail of a provenance-labelled residual move. -/
def residualTail {f : N.Arc → ℝ} (m : N.ResidualMove f) : V :=
  if m.forward then m.arc.1.1 else m.arc.1.2

/-- The head of a provenance-labelled residual move. -/
def residualHead {f : N.Arc → ℝ} (m : N.ResidualMove f) : V :=
  if m.forward then m.arc.1.2 else m.arc.1.1

/-- One directed step in the residual network of a flow. -/
def ResidualStep (f : N.Arc → ℝ) (u v : V) : Prop :=
  ∃ m : N.ResidualMove f, N.residualTail m = u ∧ N.residualHead m = v

/-- Reachability in the directed residual network, retaining action provenance per step. -/
def ResidualReachable (f : N.Arc → ℝ) (u v : V) : Prop :=
  Relation.ReflTransGen (N.ResidualStep f) u v

/-- The set of vertices residual-reachable from the source. -/
def residualReachableSet (f : N.Arc → ℝ) : Set V :=
  {v | N.ResidualReachable f N.sourceVertex v}

/-- A finite directed residual walk, storing each original arc and its use direction. -/
inductive ResidualPath (f : N.Arc → ℝ) : V → V → Type u
  | nil (v : V) : ResidualPath f v v
  | cons {u w : V} (move : N.ResidualMove f)
      (tail_eq : N.residualTail move = u)
      (path : ResidualPath f (N.residualHead move) w) :
      ResidualPath f u w

private theorem residualPath_of_reachable {f : N.Arc → ℝ} {u v : V}
    (h : N.ResidualReachable f u v) : ∃ p : ResidualPath N f u v, True := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨ResidualPath.nil v, trivial⟩
  | head hstep hrest ih =>
    obtain ⟨m, htail, hhead⟩ := hstep
    obtain ⟨p, _⟩ := ih
    cases hhead
    exact ⟨ResidualPath.cons m htail p, trivial⟩

/-- The number of residual moves in a finite residual path. -/
def residualPathLength {f : N.Arc → ℝ} {u v : V} :
    N.ResidualPath f u v → ℕ
  | .nil _ => 0
  | .cons _ _ p => residualPathLength p + 1

/-- The provenance-labelled moves in a residual path, in traversal order. -/
def residualPathMoves {f : N.Arc → ℝ} {u v : V} :
    N.ResidualPath f u v → List (N.ResidualMove f)
  | .nil _ => []
  | .cons m _ p => m :: residualPathMoves p

/-- A lower bound on all residual slacks occurring on a path. -/
def residualPathMinSlack {f : N.Arc → ℝ} {u v : V} :
    N.ResidualPath f u v → ℝ
  | .nil _ => 1
  | .cons m _ p => min (N.residualCapacity f m.arc m.forward)
      (residualPathMinSlack p)

private theorem residualPathMinSlack_pos {f : N.Arc → ℝ} {u v : V}
    (p : N.ResidualPath f u v) : 0 < residualPathMinSlack N p := by
  induction p with
  | nil _ => norm_num [residualPathMinSlack]
  | cons m _ p ih => exact lt_min m.residual_positive ih

private theorem residualPathMinSlack_le {f : N.Arc → ℝ} {u v : V}
    (p : N.ResidualPath f u v) (m : N.ResidualMove f)
    (hm : m ∈ residualPathMoves N p) :
    residualPathMinSlack N p ≤ N.residualCapacity f m.arc m.forward := by
  induction p with
  | nil _ => simp [residualPathMoves] at hm
  | cons m' _ p ih =>
    simp only [residualPathMoves, List.mem_cons] at hm
    rcases hm with hEq | hm
    · subst m
      exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hm)

/-- Augment by a positive fraction of the smallest residual slack, so repeated actions on one arc
    remain within capacity bounds. -/
noncomputable def residualPathAugmentAmount {f : N.Arc → ℝ} {u v : V}
    (p : N.ResidualPath f u v) : ℝ :=
  residualPathMinSlack N p / ((residualPathLength N p + 1 : ℕ) : ℝ)

private theorem residualPathAugmentAmount_pos {f : N.Arc → ℝ} {u v : V}
    (p : N.ResidualPath f u v) : 0 < residualPathAugmentAmount N p := by
  exact div_pos (residualPathMinSlack_pos N p) (by positivity)

private theorem residualPathLength_mul_augmentAmount_le_minSlack
    {f : N.Arc → ℝ} {u v : V} (p : N.ResidualPath f u v) :
    (residualPathLength N p : ℝ) * residualPathAugmentAmount N p ≤
      residualPathMinSlack N p := by
  have hlen : (residualPathLength N p : ℝ) ≤
      ((residualPathLength N p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ _
  have hden : 0 < ((residualPathLength N p + 1 : ℕ) : ℝ) := by positivity
  have hmin := residualPathMinSlack_pos N p
  unfold residualPathAugmentAmount
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hden).2
  nlinarith

private theorem sum_update_if {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (f : α → ℝ) (a : α) (b : ℝ) :
    (∑ x, if P x then Function.update f a b x else 0) =
      (∑ x, if P x then f x else 0) + if P a then b - f a else 0 := by
  classical
  have hupdate : ∀ x, Function.update f a b x = f x + if x = a then b - f a else 0 := by
    intro x
    by_cases h : x = a
    · subst x
      simp
    · simp [Function.update, h]
  simp_rw [hupdate]
  have hterm : ∀ x, (if P x then f x + if x = a then b - f a else 0 else 0) =
      (if P x then f x else 0) + if P x then if x = a then b - f a else 0 else 0 := by
    intro x
    by_cases hp : P x
    · by_cases hxa : x = a
      · subst x
        simp [hp]
      · simp [hp, hxa]
    · by_cases hxa : x = a
      · cases hxa
        simp [hp]
      · simp [hp, hxa]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single a]
  · by_cases hp : P a <;> simp [hp]
  · intro x hx hxa
    simp [hxa]
  · simp

/-- Change one original arc by a single forward or backward residual amount. -/
noncomputable def augmentOne {f : N.Arc → ℝ} (g : N.Arc → ℝ)
    (m : N.ResidualMove f) (ε : ℝ) : N.Arc → ℝ := by
  classical
  exact Function.update g m.arc
    (if m.forward then g m.arc + ε else g m.arc - ε)

/-- Apply the provenance-labelled residual moves of a path in traversal order. -/
noncomputable def augmentAlongResidualPath {f : N.Arc → ℝ} {u v : V} :
    N.ResidualPath f u v → (N.Arc → ℝ) → ℝ → N.Arc → ℝ
  | .nil _, g, _ => g
  | .cons m _ path, g, ε =>
      augmentAlongResidualPath path (N.augmentOne g m ε) ε

/-- Net outgoing flow at a vertex. -/
noncomputable def flowBalance (g : N.Arc → ℝ) (v : V) : ℝ :=
  N.outflow g v - N.inflow g v

/-- The real indicator of equality with a fixed vertex. -/
noncomputable def vertexIndicator (v x : V) : ℝ := by
  classical
  exact if x = v then 1 else 0

private theorem outflow_augmentOne {f : N.Arc → ℝ} (g : N.Arc → ℝ)
    (m : N.ResidualMove f) (ε : ℝ) (v : V) :
    N.outflow (N.augmentOne g m ε) v =
      N.outflow g v +
        vertexIndicator v m.arc.1.1 * (if m.forward then ε else -ε) := by
  classical
  unfold outflow augmentOne
  rw [sum_update_if (P := fun a : N.Arc => a.1.1 = v) g m.arc
    (if m.forward then g m.arc + ε else g m.arc - ε)]
  by_cases h : m.arc.1.1 = v
  · simp [h, vertexIndicator]
    cases hm : m.forward <;> simp [hm] <;> ring
  · simp [h, vertexIndicator]

private theorem inflow_augmentOne {f : N.Arc → ℝ} (g : N.Arc → ℝ)
    (m : N.ResidualMove f) (ε : ℝ) (v : V) :
    N.inflow (N.augmentOne g m ε) v =
      N.inflow g v +
        vertexIndicator v m.arc.1.2 * (if m.forward then ε else -ε) := by
  classical
  unfold inflow augmentOne
  rw [sum_update_if (P := fun a : N.Arc => a.1.2 = v) g m.arc
    (if m.forward then g m.arc + ε else g m.arc - ε)]
  by_cases h : m.arc.1.2 = v
  · simp [h, vertexIndicator]
    cases hm : m.forward <;> simp [hm] <;> ring
  · simp [h, vertexIndicator]

private theorem flowBalance_augmentOne {f : N.Arc → ℝ} (g : N.Arc → ℝ)
    (m : N.ResidualMove f) (ε : ℝ) (v : V) :
    N.flowBalance (N.augmentOne g m ε) v =
      N.flowBalance g v +
        vertexIndicator v (N.residualTail m) * ε -
        vertexIndicator v (N.residualHead m) * ε := by
  classical
  rw [flowBalance, flowBalance, outflow_augmentOne, inflow_augmentOne]
  cases hm : m.forward <;> simp [residualTail, residualHead, vertexIndicator, hm] <;> ring

private theorem flowBalance_augmentAlongResidualPath {f : N.Arc → ℝ} {u w : V}
    (p : N.ResidualPath f u w) (g : N.Arc → ℝ) (ε : ℝ) (x : V) :
    N.flowBalance (augmentAlongResidualPath N p g ε) x =
      N.flowBalance g x + vertexIndicator x u * ε - vertexIndicator x w * ε := by
  induction p generalizing g ε x with
  | nil v => simp [augmentAlongResidualPath]
  | cons m htail p ih =>
    simp only [augmentAlongResidualPath]
    rw [ih (N.augmentOne g m ε) ε x, flowBalance_augmentOne, htail]
    ring

private theorem flowValue_augmentAlongResidualPath (f : N.Arc → ℝ)
    (p : N.ResidualPath f N.sourceVertex N.sinkVertex) (ε : ℝ) :
    N.flowValue (augmentAlongResidualPath N p f ε) = N.flowValue f + ε := by
  change N.flowBalance (augmentAlongResidualPath N p f ε) N.sourceVertex =
    N.flowBalance f N.sourceVertex + ε
  rw [flowBalance_augmentAlongResidualPath]
  simp [vertexIndicator, N.source_ne_sink, Ne.symm N.source_ne_sink]

private theorem augmentOne_change_bounds {f : N.Arc → ℝ} (g : N.Arc → ℝ)
    (m : N.ResidualMove f) (ε : ℝ) (hε : 0 ≤ ε) (a : N.Arc) :
    -ε ≤ N.augmentOne g m ε a - g a ∧
      N.augmentOne g m ε a - g a ≤ ε := by
  classical
  by_cases h : a = m.arc
  · subst a
    cases hm : m.forward <;> simp [augmentOne, hm] <;> linarith
  · constructor <;> simp [augmentOne, h] <;> linarith

private theorem augmentAlongResidualPath_change_bounds {f : N.Arc → ℝ} {u v : V}
    (p : N.ResidualPath f u v) (g : N.Arc → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (a : N.Arc) :
    -(residualPathLength N p : ℝ) * ε ≤
        augmentAlongResidualPath N p g ε a - g a ∧
      augmentAlongResidualPath N p g ε a - g a ≤
        (residualPathLength N p : ℝ) * ε := by
  induction p generalizing g ε hε a with
  | nil v => simp [augmentAlongResidualPath, residualPathLength]
  | cons m _ p ih =>
    have hstep := augmentOne_change_bounds N g m ε hε a
    have hrest := ih (N.augmentOne g m ε) ε hε a
    simp only [augmentAlongResidualPath, residualPathLength, Nat.cast_add, Nat.cast_one]
    constructor <;> nlinarith [hstep.1, hstep.2, hrest.1, hrest.2]

private theorem augmentAlongResidualPath_increase_has_forward
    {f : N.Arc → ℝ} {u v : V} (p : N.ResidualPath f u v)
    (g : N.Arc → ℝ) (ε : ℝ) (hε : 0 < ε) (a : N.Arc)
    (hinc : augmentAlongResidualPath N p g ε a > g a) :
    ∃ m : N.ResidualMove f, m ∈ residualPathMoves N p ∧
      m.arc = a ∧ m.forward = true := by
  induction p generalizing g ε hε a with
  | nil v => simp [augmentAlongResidualPath] at hinc
  | cons m htail p ih =>
    simp only [augmentAlongResidualPath] at hinc
    by_cases ha : a = m.arc
    · subst a
      cases hm : m.forward
      · have hcurrent : N.augmentOne g m ε m.arc = g m.arc - ε := by
          simp [augmentOne, hm]
        have htailInc :
            augmentAlongResidualPath N p (N.augmentOne g m ε) ε m.arc >
              N.augmentOne g m ε m.arc := by
          linarith
        obtain ⟨m', hmem, hArc, hForward⟩ :=
          ih (N.augmentOne g m ε) ε hε m.arc htailInc
        refine ⟨m', ?_, hArc, hForward⟩
        simp [residualPathMoves, hmem]
      · refine ⟨m, ?_, rfl, hm⟩
        simp [residualPathMoves]
    · have htailInc :
          augmentAlongResidualPath N p (N.augmentOne g m ε) ε a >
            N.augmentOne g m ε a := by
        simpa [augmentOne, ha] using hinc
      obtain ⟨m', hmem, hArc, hForward⟩ :=
        ih (N.augmentOne g m ε) ε hε a htailInc
      refine ⟨m', ?_, hArc, hForward⟩
      simp [residualPathMoves, hmem]

private theorem augmentAlongResidualPath_decrease_has_backward
    {f : N.Arc → ℝ} {u v : V} (p : N.ResidualPath f u v)
    (g : N.Arc → ℝ) (ε : ℝ) (hε : 0 < ε) (a : N.Arc)
    (hdec : augmentAlongResidualPath N p g ε a < g a) :
    ∃ m : N.ResidualMove f, m ∈ residualPathMoves N p ∧
      m.arc = a ∧ m.forward = false := by
  induction p generalizing g ε hε a with
  | nil v => simp [augmentAlongResidualPath] at hdec
  | cons m htail p ih =>
    simp only [augmentAlongResidualPath] at hdec
    by_cases ha : a = m.arc
    · subst a
      cases hm : m.forward
      · refine ⟨m, ?_, rfl, hm⟩
        simp [residualPathMoves]
      · have hcurrent : N.augmentOne g m ε m.arc = g m.arc + ε := by
          simp [augmentOne, hm]
        have htailDec :
            augmentAlongResidualPath N p (N.augmentOne g m ε) ε m.arc <
              N.augmentOne g m ε m.arc := by
          linarith
        obtain ⟨m', hmem, hArc, hBackward⟩ :=
          ih (N.augmentOne g m ε) ε hε m.arc htailDec
        refine ⟨m', ?_, hArc, hBackward⟩
        simp [residualPathMoves, hmem]
    · have htailDec :
          augmentAlongResidualPath N p (N.augmentOne g m ε) ε a <
            N.augmentOne g m ε a := by
        simpa [augmentOne, ha] using hdec
      obtain ⟨m', hmem, hArc, hBackward⟩ :=
        ih (N.augmentOne g m ε) ε hε a htailDec
      refine ⟨m', ?_, hArc, hBackward⟩
      simp [residualPathMoves, hmem]

private theorem augmentAlongResidualPath_capacity_bounds {f : N.Arc → ℝ}
    (hf : N.FeasibleFlow f)
    (p : N.ResidualPath f N.sourceVertex N.sinkVertex) (ε : ℝ)
    (hε : 0 < ε)
    (hscale : (residualPathLength N p : ℝ) * ε ≤ residualPathMinSlack N p) :
    ∀ a, 0 ≤ augmentAlongResidualPath N p f ε a ∧
      augmentAlongResidualPath N p f ε a ≤ N.capacity a := by
  let g' : N.Arc → ℝ := augmentAlongResidualPath N p f ε
  intro a
  have hchange := augmentAlongResidualPath_change_bounds N p f ε (le_of_lt hε) a
  constructor
  · by_cases hg : f a ≤ g' a
    · exact (hf.1 a).1.trans hg
    · have hdec : g' a < f a := lt_of_not_ge hg
      obtain ⟨m, hm, hArc, hBackward⟩ :=
        augmentAlongResidualPath_decrease_has_backward N p f ε
          hε a (by simpa [g'] using hdec)
      have hmin := residualPathMinSlack_le N p m hm
      have hslack : residualPathMinSlack N p ≤ f a := by
        simpa [residualCapacity, hArc, hBackward] using hmin
      have hchangeLower :
          -(residualPathLength N p : ℝ) * ε ≤ g' a - f a := by
        simpa [g'] using hchange.1
      linarith
  · by_cases hg : g' a ≤ f a
    · exact hg.trans (hf.1 a).2
    · have hinc : f a < g' a := lt_of_not_ge hg
      obtain ⟨m, hm, hArc, hForward⟩ :=
        augmentAlongResidualPath_increase_has_forward N p f ε
          hε a (by simpa [g'] using hinc)
      have hmin := residualPathMinSlack_le N p m hm
      have hslack : residualPathMinSlack N p ≤ N.capacity a - f a := by
        simpa [residualCapacity, hArc, hForward] using hmin
      have hchangeUpper :
          g' a - f a ≤ (residualPathLength N p : ℝ) * ε := by
        simpa [g'] using hchange.2
      linarith

private theorem exists_feasibleFlow_larger_of_residualPath (f : N.Arc → ℝ)
    (hf : N.FeasibleFlow f)
    (hpath : N.ResidualReachable f N.sourceVertex N.sinkVertex) :
    ∃ g, N.FeasibleFlow g ∧ N.flowValue f < N.flowValue g := by
  classical
  obtain ⟨p, _⟩ := residualPath_of_reachable N hpath
  let ε := residualPathAugmentAmount N p
  let g : N.Arc → ℝ := augmentAlongResidualPath N p f ε
  have hε : 0 < ε := residualPathAugmentAmount_pos N p
  have hscale : (residualPathLength N p : ℝ) * ε ≤ residualPathMinSlack N p :=
    residualPathLength_mul_augmentAmount_le_minSlack N p
  have hbounds : ∀ a, 0 ≤ g a ∧ g a ≤ N.capacity a := by
    intro a
    have h := augmentAlongResidualPath_capacity_bounds N hf p ε hε hscale a
    simpa [g] using h
  have hfeasible : N.FeasibleFlow g := by
    constructor
    · exact hbounds
    · intro v hvs hvt
      have hbalanceF : N.flowBalance f v = 0 := by
        have hconservation := hf.2 v hvs hvt
        change N.inflow f v = N.outflow f v at hconservation
        change N.outflow f v - N.inflow f v = 0
        linarith
      have hs : vertexIndicator v N.sourceVertex = 0 := by
        simp [vertexIndicator, hvs.symm]
      have ht : vertexIndicator v N.sinkVertex = 0 := by
        simp [vertexIndicator, hvt.symm]
      have hbalanceG : N.flowBalance g v = 0 := by
        calc
          N.flowBalance g v =
              N.flowBalance f v + vertexIndicator v N.sourceVertex * ε -
                vertexIndicator v N.sinkVertex * ε := by
            simpa [g] using flowBalance_augmentAlongResidualPath N p f ε v
          _ = 0 := by rw [hbalanceF, hs, ht]; ring
      change N.outflow g v - N.inflow g v = 0 at hbalanceG
      exact (sub_eq_zero.mp hbalanceG).symm
  have hvalue : N.flowValue g = N.flowValue f + ε := by
    simpa [g] using flowValue_augmentAlongResidualPath N f p ε
  refine ⟨g, hfeasible, ?_⟩
  rw [hvalue]
  linarith

/-- The residual-reachable set is a source-sink cut when no augmenting residual path exists. -/
private theorem residualReachableSet_isCut (f : N.Arc → ℝ)
    (hNoPath : ¬ N.ResidualReachable f N.sourceVertex N.sinkVertex) :
    N.IsCut (N.residualReachableSet f) := by
  exact ⟨Relation.ReflTransGen.refl, hNoPath⟩

/-- Every original arc leaving the residual-reachable set is saturated, and every arc entering it
    carries zero flow. -/
private theorem residualReachableSet_cutSaturated (f : N.Arc → ℝ)
    (hf : N.FeasibleFlow f) :
    (∀ a, a.1.1 ∈ N.residualReachableSet f → a.1.2 ∉ N.residualReachableSet f →
      f a = N.capacity a) ∧
    (∀ a, a.1.1 ∉ N.residualReachableSet f → a.1.2 ∈ N.residualReachableSet f →
      f a = 0) := by
  constructor
  · intro a htail hhead
    by_contra hnot
    have hlt : f a < N.capacity a := lt_of_le_of_ne (hf.1 a).2 hnot
    have hstep : N.ResidualStep f a.1.1 a.1.2 := by
      refine ⟨⟨a, true, ?_⟩, rfl, rfl⟩
      simpa [residualCapacity] using sub_pos.mpr hlt
    apply hhead
    change N.ResidualReachable f N.sourceVertex a.1.2
    exact Relation.ReflTransGen.tail htail hstep
  · intro a htail hhead
    by_contra hnot
    have hpos : 0 < f a := lt_of_le_of_ne (hf.1 a).1 (Ne.symm hnot)
    have hstep : N.ResidualStep f a.1.2 a.1.1 := by
      refine ⟨⟨a, false, ?_⟩, rfl, rfl⟩
      simpa [residualCapacity] using hpos
    apply htail
    change N.ResidualReachable f N.sourceVertex a.1.1
    exact Relation.ReflTransGen.tail hhead hstep

/-- A flow with no residual source-sink path saturates the cut induced by residual reachability. -/
private theorem residualReachableSet_flowAcross_eq_cutCapacity (f : N.Arc → ℝ)
    (hf : N.FeasibleFlow f) :
    N.flowAcross f (N.residualReachableSet f) =
      N.cutCapacity (N.residualReachableSet f) := by
  classical
  let S := N.residualReachableSet f
  obtain ⟨hforward, hbackward⟩ := N.residualReachableSet_cutSaturated f hf
  have hforwardSum :
      (∑ a : N.Arc, if a.1.1 ∈ S ∧ a.1.2 ∉ S then f a else 0) =
        ∑ a : N.Arc, if a.1.1 ∈ S ∧ a.1.2 ∉ S then N.capacity a else 0 := by
    apply Finset.sum_congr rfl
    intro a ha
    by_cases h : a.1.1 ∈ S ∧ a.1.2 ∉ S
    · simp [h, hforward a h.1 h.2]
    · simp [h]
  have hbackwardSum :
      (∑ a : N.Arc, if a.1.1 ∉ S ∧ a.1.2 ∈ S then f a else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    by_cases h : a.1.1 ∉ S ∧ a.1.2 ∈ S
    · simp [h, hbackward a h.1 h.2]
    · simp [h]
  change
    ((∑ a : N.Arc, if a.1.1 ∈ S ∧ a.1.2 ∉ S then f a else 0) -
      ∑ a : N.Arc, if a.1.1 ∉ S ∧ a.1.2 ∈ S then f a else 0) =
      ∑ a : N.Arc, if a.1.1 ∈ S ∧ a.1.2 ∉ S then N.capacity a else 0
  rw [hforwardSum, hbackwardSum, sub_zero]

/-- A feasible flow is maximum when no feasible flow has larger value. -/
def IsMaximumFlow (f : N.Arc → ℝ) : Prop :=
  N.FeasibleFlow f ∧ ∀ g, N.FeasibleFlow g → N.flowValue g ≤ N.flowValue f

/-- A source-sink cut is minimum when no source-sink cut has smaller capacity. -/
def IsMinimumCut (S : Set V) : Prop :=
  N.IsCut S ∧ ∀ T, N.IsCut T → N.cutCapacity S ≤ N.cutCapacity T

/-- A flow with no augmenting residual path is maximum, and its reachable cut is minimum. -/
theorem maxFlowMinCut_of_noResidualPath (f : N.Arc → ℝ)
    (hf : N.FeasibleFlow f)
    (hNoPath : ¬ N.ResidualReachable f N.sourceVertex N.sinkVertex) :
    (N.FeasibleFlow f ∧ ∀ g, N.FeasibleFlow g → N.flowValue g ≤ N.flowValue f) ∧
    (N.IsCut (N.residualReachableSet f) ∧
      ∀ T, N.IsCut T →
        N.cutCapacity (N.residualReachableSet f) ≤ N.cutCapacity T) ∧
    N.flowValue f = N.cutCapacity (N.residualReachableSet f) := by
  have hcut := N.residualReachableSet_isCut f hNoPath
  have hvalue : N.flowValue f = N.cutCapacity (N.residualReachableSet f) := by
    calc
      N.flowValue f = N.flowAcross f (N.residualReachableSet f) :=
        (N.weakDuality f hf hcut).1
      _ = N.cutCapacity (N.residualReachableSet f) :=
        N.residualReachableSet_flowAcross_eq_cutCapacity f hf
  refine ⟨⟨hf, ?_⟩, ⟨hcut, ?_⟩, hvalue⟩
  · intro g hg
    calc
      N.flowValue g = N.flowAcross g (N.residualReachableSet f) :=
        (N.weakDuality g hg hcut).1
      _ ≤ N.cutCapacity (N.residualReachableSet f) :=
        (N.weakDuality g hg hcut).2
      _ = N.flowValue f := hvalue.symm
  · intro T hT
    calc
      N.cutCapacity (N.residualReachableSet f) = N.flowValue f := hvalue.symm
      _ = N.flowAcross f T := (N.weakDuality f hf hT).1
      _ ≤ N.cutCapacity T := (N.weakDuality f hf hT).2

/-- In every finite network with nonnegative real capacities, a maximum flow and a minimum cut
    exist and have equal value. -/
@[book_ref "dm-g-thm-maxflow"]
theorem maxFlowMinCut :
    ∃ f : N.Arc → ℝ, ∃ S : Set V,
      N.IsMaximumFlow f ∧ N.IsMinimumCut S ∧
        N.flowValue f = N.cutCapacity S := by
  obtain ⟨f, hf, hmax⟩ := exists_maximumFlow N
  have hNoPath : ¬ N.ResidualReachable f N.sourceVertex N.sinkVertex := by
    intro hpath
    obtain ⟨g, hg, hinc⟩ := exists_feasibleFlow_larger_of_residualPath N f hf hpath
    have hle := hmax g hg
    linarith
  obtain ⟨hmaxF, hminC, hvalue⟩ :=
    maxFlowMinCut_of_noResidualPath N f hf hNoPath
  refine ⟨f, N.residualReachableSet f, ?_, ?_, hvalue⟩
  · exact hmaxF
  · exact hminC

/-! ### Simple residual paths -/

/-- The vertices along a residual walk, including both endpoints. -/
def residualPathVertices {f : N.Arc → ℝ} {u v : V} :
    N.ResidualPath f u v → List V
  | .nil _ => [u]
  | .cons _ _ p => u :: residualPathVertices p

/-- A residual walk can be shortened to the suffix beginning at any vertex it visits. -/
private theorem residualPath_suffix_of_vertex {f : N.Arc → ℝ} {u v x : V}
    (p : N.ResidualPath f u v) (hx : x ∈ N.residualPathVertices p) :
    ∃ q : N.ResidualPath f x v,
      N.residualPathLength q ≤ N.residualPathLength p := by
  induction p generalizing x with
  | nil u =>
      simp [residualPathVertices] at hx
      subst x
      exact ⟨.nil u, le_rfl⟩
  | @cons u w m htail p ih =>
      simp only [residualPathVertices, List.mem_cons] at hx
      rcases hx with hfirst | hrest
      · subst x
        exact ⟨.cons m htail p, le_rfl⟩
      · obtain ⟨q, hq⟩ := ih hrest
        exact ⟨q, le_trans hq (by simp [residualPathLength])⟩

/-- A residual walk either has no repeated vertex or can be shortened. -/
private theorem residualPath_nodup_or_shorter {f : N.Arc → ℝ} {u v : V}
    (p : N.ResidualPath f u v) :
    (N.residualPathVertices p).Nodup ∨
      ∃ q : N.ResidualPath f u v,
        N.residualPathLength q < N.residualPathLength p := by
  induction p with
  | nil u =>
      left
      simp [residualPathVertices]
  | @cons u w m htail p ih =>
      rcases ih with htailNodup | ⟨q, hshort⟩
      · by_cases hmem : u ∈ N.residualPathVertices p
        · right
          obtain ⟨q, hq⟩ := residualPath_suffix_of_vertex N p hmem
          exact ⟨q, by simpa [residualPathLength] using Nat.lt_succ_of_le hq⟩
        · left
          simp only [residualPathVertices, List.nodup_cons]
          exact ⟨hmem, htailNodup⟩
      · right
        refine ⟨.cons m htail q, ?_⟩
        simp only [residualPathLength]
        omega

/-- Reachability in a finite network has a residual path with no repeated vertices. -/
private theorem exists_simpleResidualPath_of_reachable {f : N.Arc → ℝ}
    (h : N.ResidualReachable f N.sourceVertex N.sinkVertex) :
    ∃ p : N.ResidualPath f N.sourceVertex N.sinkVertex,
      (N.residualPathVertices p).Nodup := by
  classical
  obtain ⟨p₀, _⟩ := residualPath_of_reachable N h
  let P : ℕ → Prop := fun n =>
    ∃ p : N.ResidualPath f N.sourceVertex N.sinkVertex,
      N.residualPathLength p = n
  have hP : ∃ n, P n := ⟨N.residualPathLength p₀, p₀, rfl⟩
  let k := Nat.find hP
  obtain ⟨p, hp⟩ := Nat.find_spec hP
  have hmin (q : N.ResidualPath f N.sourceVertex N.sinkVertex) :
      k ≤ N.residualPathLength q := by
    exact Nat.find_min' hP ⟨q, rfl⟩
  refine ⟨p, ?_⟩
  rcases residualPath_nodup_or_shorter N p with hsimple | ⟨q, hshort⟩
  · exact hsimple
  · have hminq := hmin q
    rw [hp] at hshort
    omega

/-- Every arc capacity is the real cast of an integer. -/
def HasIntegerCapacities : Prop :=
  ∀ a : N.Arc, ∃ z : ℤ, N.capacity a = (z : ℝ)

/-- A flow is integral when every arc flow is the real cast of an integer. -/
def IsIntegralFlow (f : N.Arc → ℝ) : Prop :=
  ∀ a : N.Arc, ∃ z : ℤ, f a = (z : ℝ)

private theorem exists_nat_eq_of_integral_nonneg {x : ℝ}
    (hx : 0 ≤ x) (hint : ∃ z : ℤ, x = (z : ℝ)) :
    ∃ n : ℕ, x = (n : ℝ) := by
  obtain ⟨z, hz⟩ := hint
  have hz_nonneg : 0 ≤ z := by
    have hreal : (0 : ℝ) ≤ (z : ℝ) := by simpa [hz] using hx
    exact_mod_cast hreal
  refine ⟨z.toNat, ?_⟩
  calc
    x = (z : ℝ) := hz
    _ = (z.toNat : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hz_nonneg).symm

private theorem residualPath_start_mem_vertices {f : N.Arc → ℝ} {u v : V}
    (p : N.ResidualPath f u v) : u ∈ N.residualPathVertices p := by
  cases p <;> simp [residualPathVertices]

private theorem residualMove_endpoints_mem_vertices {f : N.Arc → ℝ} {u v : V}
    (p : N.ResidualPath f u v) (m : N.ResidualMove f)
    (hm : m ∈ N.residualPathMoves p) :
    N.residualTail m ∈ N.residualPathVertices p ∧
      N.residualHead m ∈ N.residualPathVertices p := by
  induction p generalizing m with
  | nil v => simp [residualPathMoves] at hm
  | @cons u v n htail p ih =>
      simp only [residualPathMoves, List.mem_cons] at hm
      rcases hm with hmove | hm
      · subst m
        constructor
        · simpa [residualPathVertices, htail]
        · simp only [residualPathVertices]
          exact List.mem_cons_of_mem _ (residualPath_start_mem_vertices N p)
      · obtain ⟨ht, hh⟩ := ih m hm
        exact ⟨List.mem_cons_of_mem _ ht, List.mem_cons_of_mem _ hh⟩

private theorem residualTail_eq_or_head_eq_of_arc_eq {f : N.Arc → ℝ}
    (m n : N.ResidualMove f) (h : m.arc = n.arc) :
    N.residualTail m = N.residualTail n ∨
      N.residualTail m = N.residualHead n := by
  cases hm : m.forward <;> cases hn : n.forward <;>
    simp [residualTail, residualHead, hm, hn, h]

private theorem residualPathArcList_nodup {f : N.Arc → ℝ} {u v : V}
    (p : N.ResidualPath f u v) (hp : (N.residualPathVertices p).Nodup) :
    (N.residualPathMoves p).map (fun m => m.arc) |>.Nodup := by
  induction p with
  | nil v => simp [residualPathMoves]
  | @cons u v m htail p ih =>
      simp only [residualPathVertices, List.nodup_cons] at hp
      simp only [residualPathMoves, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hp.2⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨n, hn, harc⟩
      obtain ⟨ht, hh⟩ := residualMove_endpoints_mem_vertices N p n hn
      rcases residualTail_eq_or_head_eq_of_arc_eq N m n harc.symm with htailEq | hheadEq
      · apply hp.1
        rw [← htail, htailEq]
        exact ht
      · apply hp.1
        rw [← htail, hheadEq]
        exact hh

private theorem integralFlow_augmentOne {f : N.Arc → ℝ} {g : N.Arc → ℝ}
    (hg : N.IsIntegralFlow g) (m : N.ResidualMove f) :
    N.IsIntegralFlow (N.augmentOne g m 1) := by
  classical
  intro a
  by_cases ha : a = m.arc
  · subst a
    obtain ⟨z, hz⟩ := hg m.arc
    cases hm : m.forward
    · exact ⟨z - 1, by simp [augmentOne, hm, hz]
      ⟩
    · exact ⟨z + 1, by simp [augmentOne, hm, hz]
      ⟩
  · obtain ⟨z, hz⟩ := hg a
    exact ⟨z, by simp [augmentOne, ha, hz]⟩

private theorem residualCapacity_ge_one_of_integral {f : N.Arc → ℝ}
    (hcap : N.HasIntegerCapacities) {g : N.Arc → ℝ}
    (hg : N.IsIntegralFlow g) (m : N.ResidualMove f)
    (hpos : 0 < N.residualCapacity g m.arc m.forward) :
    1 ≤ N.residualCapacity g m.arc m.forward := by
  obtain ⟨z, hz⟩ := hg m.arc
  cases hm : m.forward
  · have hzposReal : (0 : ℝ) < (z : ℝ) := by
      simpa [residualCapacity, hm, hz] using hpos
    have hzpos : (0 : ℤ) < z := by exact_mod_cast hzposReal
    have hzone : (1 : ℤ) ≤ z := by omega
    have hzoneReal : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hzone
    simpa [residualCapacity, hm, hz] using hzoneReal
  · obtain ⟨c, hc⟩ := hcap m.arc
    have hposReal : (0 : ℝ) < ((c - z : ℤ) : ℝ) := by
      have hslack : (0 : ℝ) < N.capacity m.arc - g m.arc := by
        simpa [residualCapacity, hm] using hpos
      have hcast : ((c - z : ℤ) : ℝ) = (c : ℝ) - (z : ℝ) := by norm_cast
      rw [hcast]
      simpa [hc, hz] using hslack
    have hposInt : (0 : ℤ) < c - z := by exact_mod_cast hposReal
    have hOneInt : (1 : ℤ) ≤ c - z := by omega
    have hOneReal : (1 : ℝ) ≤ ((c - z : ℤ) : ℝ) := by exact_mod_cast hOneInt
    have hcast : ((c - z : ℤ) : ℝ) = (c : ℝ) - (z : ℝ) := by norm_cast
    have hOneSlack : (1 : ℝ) ≤ N.capacity m.arc - g m.arc := by
      rw [hcast] at hOneReal
      simpa [hc, hz] using hOneReal
    simpa [residualCapacity, hm] using hOneSlack

private theorem augmentOne_bounds_of_residualCapacity_ge_one
    {f : N.Arc → ℝ} (g : N.Arc → ℝ) (m : N.ResidualMove f)
    (hbound : ∀ a, 0 ≤ g a ∧ g a ≤ N.capacity a)
    (hslack : 1 ≤ N.residualCapacity g m.arc m.forward) :
    ∀ a, 0 ≤ N.augmentOne g m 1 a ∧ N.augmentOne g m 1 a ≤ N.capacity a := by
  classical
  intro a
  by_cases ha : a = m.arc
  · subst a
    cases hm : m.forward
    · have hflow : 1 ≤ g m.arc := by
        simpa [residualCapacity, hm] using hslack
      constructor <;> simp [augmentOne, hm] <;> linarith [hbound m.arc]
    · have hroom : 1 ≤ N.capacity m.arc - g m.arc := by
        simpa [residualCapacity, hm] using hslack
      constructor <;> simp [augmentOne, hm] <;> linarith [hbound m.arc]
  · simp [augmentOne, ha, hbound a]

private theorem augmentAlongResidualPath_integral_bounds {f : N.Arc → ℝ}
    {u v : V} (hcap : N.HasIntegerCapacities)
    (p : N.ResidualPath f u v) (g : N.Arc → ℝ)
    (hgInt : N.IsIntegralFlow g)
    (hgbound : ∀ a, 0 ≤ g a ∧ g a ≤ N.capacity a)
    (hagree : ∀ m, m ∈ N.residualPathMoves p → g m.arc = f m.arc)
    (harcs : (N.residualPathMoves p).map (fun m => m.arc) |>.Nodup) :
    N.IsIntegralFlow (N.augmentAlongResidualPath p g 1) ∧
      ∀ a, 0 ≤ N.augmentAlongResidualPath p g 1 a ∧
        N.augmentAlongResidualPath p g 1 a ≤ N.capacity a := by
  induction p generalizing g hgInt hgbound with
  | nil v => exact ⟨hgInt, hgbound⟩
  | @cons u v m htail p ih =>
      simp only [residualPathMoves, List.map_cons, List.nodup_cons] at harcs
      obtain ⟨hheadArc, htailArcs⟩ := harcs
      have hheadAgree : g m.arc = f m.arc := by
        exact hagree m (by simp [residualPathMoves])
      have hpos : 0 < N.residualCapacity g m.arc m.forward := by
        simpa [residualCapacity, hheadAgree] using m.residual_positive
      have hslack := residualCapacity_ge_one_of_integral N hcap hgInt m hpos
      have hg'Int : N.IsIntegralFlow (N.augmentOne g m 1) :=
        integralFlow_augmentOne N hgInt m
      have hg'bound := augmentOne_bounds_of_residualCapacity_ge_one N g m hgbound hslack
      have hagree' : ∀ n, n ∈ N.residualPathMoves p →
          N.augmentOne g m 1 n.arc = f n.arc := by
        intro n hn
        have hne : n.arc ≠ m.arc := by
          intro heq
          apply hheadArc
          rw [List.mem_map]
          exact ⟨n, hn, heq⟩
        calc
          N.augmentOne g m 1 n.arc = g n.arc := by simp [augmentOne, hne]
          _ = f n.arc := hagree n (by simp [residualPathMoves, hn])
      have hresult := ih (N.augmentOne g m 1) hg'Int hg'bound hagree' htailArcs
      simpa [augmentAlongResidualPath] using hresult
private theorem exists_maximumIntegralFlow
    (hcap : N.HasIntegerCapacities) :
    ∃ f : N.Arc → ℝ, N.IsIntegralFlow f ∧ N.FeasibleFlow f ∧
      ∀ g, N.IsIntegralFlow g → N.FeasibleFlow g →
        N.flowValue g ≤ N.flowValue f := by
  classical
  let capNat : N.Arc → ℕ := fun a =>
    Classical.choose (exists_nat_eq_of_integral_nonneg (N.capacity_nonnegative a) (hcap a))
  have hcapNat (a : N.Arc) : N.capacity a = (capNat a : ℝ) := by
    exact Classical.choose_spec
      (exists_nat_eq_of_integral_nonneg (N.capacity_nonnegative a) (hcap a))
  let box : Finset (∀ a : N.Arc, a ∈ Finset.univ → ℕ) :=
    Finset.univ.pi (fun a => Finset.Icc 0 (capNat a))
  let realFlow : (∀ a : N.Arc, a ∈ Finset.univ → ℕ) → N.Arc → ℝ :=
    fun g a => (g a (Finset.mem_univ a) : ℝ)
  let feasible : Finset (∀ a : N.Arc, a ∈ Finset.univ → ℕ) :=
    box.filter (fun g => N.FeasibleFlow (realFlow g))
  let score : (∀ a : N.Arc, a ∈ Finset.univ → ℕ) → ℝ :=
    fun g => N.flowValue (realFlow g)
  let zero : ∀ a : N.Arc, a ∈ Finset.univ → ℕ := fun _ _ => 0
  have hzeroBox : zero ∈ box := by
    apply Finset.mem_pi.mpr
    intro a ha
    simp [zero]
  have hzeroFlow : N.FeasibleFlow (realFlow zero) := by
    have hzero : N.FeasibleFlow (fun _ : N.Arc => (0 : ℝ)) := by
      constructor
      · intro a
        exact ⟨le_rfl, N.capacity_nonnegative a⟩
      · intro v hvs hvt
        simp
    simpa [realFlow, zero] using hzero
  have hzeroFeasible : zero ∈ feasible :=
    Finset.mem_filter.mpr ⟨hzeroBox, hzeroFlow⟩
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image feasible score ⟨zero, hzeroFeasible⟩
  have hparts := Finset.mem_filter.mp hg
  have hgInt : N.IsIntegralFlow (realFlow g) := by
    intro a
    refine ⟨Int.ofNat (g a (Finset.mem_univ a)), ?_⟩
    simp [realFlow]
  refine ⟨realFlow g, hgInt, hparts.2, ?_⟩
  intro q hqInt hqFeasible
  have hnat (a : N.Arc) : ∃ n : ℕ, q a = (n : ℝ) :=
    exists_nat_eq_of_integral_nonneg (hqFeasible.1 a).1 (hqInt a)
  let qNat : ∀ a : N.Arc, a ∈ Finset.univ → ℕ :=
    fun a _ => Classical.choose (hnat a)
  have hqNatVal (a : N.Arc) (ha : a ∈ Finset.univ) :
      q a = (qNat a ha : ℝ) := by
    exact Classical.choose_spec (hnat a)
  have hqNatBox : qNat ∈ box := by
    apply Finset.mem_pi.mpr
    intro a ha
    simp only [Finset.mem_Icc]
    constructor
    · exact Nat.zero_le _
    · have hreal : (qNat a ha : ℝ) ≤ (capNat a : ℝ) := by
        calc
          (qNat a ha : ℝ) = q a := (hqNatVal a ha).symm
          _ ≤ N.capacity a := (hqFeasible.1 a).2
          _ = (capNat a : ℝ) := hcapNat a
      exact_mod_cast hreal
  have hqNatEq : realFlow qNat = q := by
    funext a
    exact (hqNatVal a (Finset.mem_univ a)).symm
  have hqNatFlow : N.FeasibleFlow (realFlow qNat) := by
    rw [hqNatEq]
    exact hqFeasible
  have hqNatFeasible : qNat ∈ feasible :=
    Finset.mem_filter.mpr ⟨hqNatBox, hqNatFlow⟩
  have hmaxq := hmax qNat hqNatFeasible
  simpa [score, hqNatEq] using hmaxq
/-- With integer capacities, an integer-valued flow can be chosen maximum. -/
@[book_ref "dm-g-cor-integral"]
theorem integralMaximumFlow (hcap : N.HasIntegerCapacities) :
    ∃ f : N.Arc → ℝ, N.IsMaximumFlow f ∧ N.IsIntegralFlow f := by
  obtain ⟨f, hfInt, hf, hmaxInt⟩ := N.exists_maximumIntegralFlow hcap
  have hNoPath : ¬ N.ResidualReachable f N.sourceVertex N.sinkVertex := by
    intro hpath
    obtain ⟨p, hvertices⟩ := N.exists_simpleResidualPath_of_reachable hpath
    have harcs := N.residualPathArcList_nodup p hvertices
    let g : N.Arc → ℝ := N.augmentAlongResidualPath p f 1
    have haug := N.augmentAlongResidualPath_integral_bounds
      hcap p f hfInt hf.1 (by intro m hm; rfl) harcs
    have hgInt : N.IsIntegralFlow g := by
      simpa [g] using haug.1
    have hgbound : ∀ a, 0 ≤ g a ∧ g a ≤ N.capacity a := by
      simpa [g] using haug.2
    have hgf : N.FeasibleFlow g := by
      refine ⟨hgbound, ?_⟩
      intro v hvs hvt
      have hbalanceF : N.flowBalance f v = 0 := by
        have hconservation := hf.2 v hvs hvt
        change N.inflow f v = N.outflow f v at hconservation
        change N.outflow f v - N.inflow f v = 0
        linarith
      have hs : vertexIndicator v N.sourceVertex = 0 := by
        simp [vertexIndicator, hvs.symm]
      have ht : vertexIndicator v N.sinkVertex = 0 := by
        simp [vertexIndicator, hvt.symm]
      have hbalanceG : N.flowBalance g v = 0 := by
        calc
          N.flowBalance g v =
              N.flowBalance f v + vertexIndicator v N.sourceVertex -
                vertexIndicator v N.sinkVertex := by
            simpa [g] using flowBalance_augmentAlongResidualPath N p f 1 v
          _ = 0 := by rw [hbalanceF, hs, ht]; ring
      change N.outflow g v - N.inflow g v = 0 at hbalanceG
      exact (sub_eq_zero.mp hbalanceG).symm
    have hvalue : N.flowValue g = N.flowValue f + 1 := by
      simpa [g] using flowValue_augmentAlongResidualPath N f p 1
    have hle := hmaxInt g hgInt hgf
    linarith
  obtain ⟨hmaximum, _, _⟩ := N.maxFlowMinCut_of_noResidualPath f hf hNoPath
  exact ⟨f, hmaximum, hfInt⟩

end Network

/-- A tree decomposition has a finite tree index, bags covering vertices and edges, and
connected occurrence subtrees for each vertex. -/
@[book_ref "dm-g-def-treedecomp"]
structure TreeDecomposition {V : Type*} (G : SimpleGraph V) where
  Index : Type
  finiteIndex : Fintype Index
  tree : SimpleGraph Index
  isTree : tree.IsTree
  bag : Index → Set V
  coversVertex : ∀ v, ∃ t, v ∈ bag t
  coversEdge : ∀ ⦃u v⦄, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t
  connectedOccurrences : ∀ v, (tree.induce {t | v ∈ bag t}).Connected

/-- Every graph has the one-bag decomposition, so the finite treewidth minimum is nonempty. -/
@[book_ref "dm-g-def-treedecomp"]
def oneBagTreeDecomposition {V : Type*} (G : SimpleGraph V) : TreeDecomposition G where
  Index := Unit
  finiteIndex := inferInstance
  tree := ⊥
  isTree := SimpleGraph.IsTree.of_subsingleton
  bag := fun _ => Set.univ
  coversVertex := fun v => ⟨(), Set.mem_univ v⟩
  coversEdge := by
    intro u v _
    exact ⟨(), ⟨Set.mem_univ u, Set.mem_univ v⟩⟩
  connectedOccurrences := by
    intro v
    change (⊥ : SimpleGraph {t : Unit // True}).Connected
    exact @SimpleGraph.Connected.of_subsingleton
      {t : Unit // True} (⊥ : SimpleGraph {t : Unit // True})
      ⟨⟨(), trivial⟩⟩ inferInstance

/-- The adhesion across an index-tree edge is the intersection of its endpoint bags. -/
@[book_ref "dm-g-def-treedecomp"]
def adhesion {V : Type*} {G : SimpleGraph V} (D : TreeDecomposition G)
    {t t' : D.Index} (_edge : D.tree.Adj t t') : Set V := D.bag t ∩ D.bag t'

/-- The width is the largest bag size minus one. -/
@[book_ref "dm-g-def-treewidth"]
noncomputable def decompositionWidth {V : Type*} [Fintype V] {G : SimpleGraph V}
    (D : TreeDecomposition G) : ℕ :=
  letI := D.finiteIndex
  (Finset.univ.sup fun t => Nat.card {v : V // v ∈ D.bag t}) - 1

/-- Treewidth is the minimum width over tree decompositions of a finite nonempty graph. -/
@[book_ref "dm-g-def-treewidth"]
noncomputable def treewidth {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ D : TreeDecomposition G, decompositionWidth D = k}

private theorem treeDecomposition_occurrenceUnionConnected
    {V : Type*} {G : SimpleGraph V} (D : TreeDecomposition G) {u v : V}
    (p : G.Walk u v) :
    (D.tree.induce {t | ∃ x ∈ p.support, x ∈ D.bag t}).Connected := by
  induction p with
  | @nil u =>
      have hset :
          {t | ∃ x ∈ (Walk.nil : G.Walk u u).support, x ∈ D.bag t} =
            {t | u ∈ D.bag t} := by
        ext t
        simp [Walk.support_nil]
      rw [hset]
      exact D.connectedOccurrences u
  | @cons u v w huv p ih =>
      let s : Set D.Index := {t | u ∈ D.bag t}
      let t : Set D.Index := {t | ∃ x ∈ p.support, x ∈ D.bag t}
      have hset :
          {t | ∃ x ∈ (Walk.cons huv p).support, x ∈ D.bag t} = s ∪ t := by
        ext i
        simp [s, t, Walk.support_cons]
      obtain ⟨i, hui, hvi⟩ := D.coversEdge huv
      have hinter : (s ∩ t).Nonempty := by
        exact ⟨i, hui, v, p.start_mem_support, hvi⟩
      have hc : (D.tree.induce (s ∪ t)).Connected :=
        D.tree.induce_union_connected (D.connectedOccurrences u).preconnected ih.preconnected hinter
      rw [hset]
      exact hc

@[book_ref "dm-g-prop-tw-minor"]
theorem treewidth_monotone_of_branchSetMinor {V W : Type*} [Fintype V] [Nonempty V]
    [Fintype W] [Nonempty W] (H : SimpleGraph W) (G : SimpleGraph V)
    (hminor : HasBranchSetMinor H G) : treewidth H ≤ treewidth G := by
  classical
  obtain ⟨B, hBconn, hBdisj, hBadj⟩ := hminor
  let branchGraph (w : W) : G.Subgraph := (⊤ : G.Subgraph).induce (B w)
  let occ (D : TreeDecomposition G) (w : W) : Set D.Index :=
    {t | ∃ v, v ∈ B w ∧ v ∈ D.bag t}
  let bagOf (D : TreeDecomposition G) (t : D.Index) : Set W :=
    {w | ∃ v, v ∈ B w ∧ v ∈ D.bag t}
  let occurrencesAlong (D : TreeDecomposition G) {u v : V} (p : G.Walk u v) :
      Set D.Index := {t | ∃ x ∈ p.support, x ∈ D.bag t}
  let transfer (D : TreeDecomposition G) : TreeDecomposition H := by
    refine { Index := D.Index, finiteIndex := D.finiteIndex, tree := D.tree, isTree := D.isTree, bag := bagOf D, coversVertex := ?_, coversEdge := ?_, connectedOccurrences := ?_ }
    · intro w
      obtain ⟨v, hv⟩ := (hBconn w).1
      obtain ⟨t, hvt⟩ := D.coversVertex v
      exact ⟨t, ⟨v, hv, hvt⟩⟩
    · intro w z hadj
      obtain ⟨u, huB, v, hvB, huv⟩ := hBadj hadj
      obtain ⟨t, hut, hvt⟩ := D.coversEdge huv
      exact ⟨t, ⟨u, huB, hut⟩, ⟨v, hvB, hvt⟩⟩
    · intro w
      obtain ⟨x, hxB⟩ := (hBconn w).1
      obtain ⟨t₀, hxt₀⟩ := D.coversVertex x
      have ht₀ : t₀ ∈ occ D w := ⟨x, hxB, hxt₀⟩
      change (D.tree.induce {t | w ∈ bagOf D t}).Connected
      have hocc : {t | w ∈ bagOf D t} = occ D w := by
        ext t
        simp [bagOf, occ]
      rw [hocc]
      apply D.tree.induce_connected_of_patches t₀ ht₀
      intro t ht
      obtain ⟨y, hyB, hyt⟩ := ht
      let branch := branchGraph w
      have hbranch : branch.Connected := (G.connected_induce_iff).mp (hBconn w).2
      have hxbranch : x ∈ branch.verts := by change x ∈ B w; exact hxB
      have hybranch : y ∈ branch.verts := by change y ∈ B w; exact hyB
      have hwalk :=
        (branch.preconnected_iff_forall_exists_walk_subgraph).mp hbranch.preconnected
          hxbranch hybranch
      obtain ⟨p, hp⟩ := hwalk
      have hpB : ∀ z, z ∈ p.support → z ∈ B w := by
        intro z hz
        have hz' : z ∈ p.toSubgraph.verts := p.mem_verts_toSubgraph.mpr hz
        have hz'' : z ∈ branch.verts := Subgraph.verts_mono hp hz'
        change z ∈ B w at hz''
        exact hz''
      let pathOcc := occurrencesAlong D p
      have hsub : pathOcc ⊆ occ D w := by
        rintro t ⟨z, hz, hzt⟩
        exact ⟨z, hpB z hz, hzt⟩
      have hstart : t₀ ∈ pathOcc := ⟨x, p.start_mem_support, hxt₀⟩
      have hend : t ∈ pathOcc := ⟨y, p.end_mem_support, hyt⟩
      exact ⟨pathOcc, hsub, hstart, hend,
        (treeDecomposition_occurrenceUnionConnected D p) ⟨t₀, hstart⟩ ⟨t, hend⟩⟩
  let widthsH : Set ℕ := {k | ∃ D : TreeDecomposition H, decompositionWidth D = k}
  let widthsG : Set ℕ := {k | ∃ D : TreeDecomposition G, decompositionWidth D = k}
  have hwidth (D : TreeDecomposition G) :
      decompositionWidth (transfer D) ≤ decompositionWidth D := by
    let D' := transfer D
    let _ := D'.finiteIndex
    have hcard (t : D.Index) :
        Nat.card {w : W // w ∈ D'.bag t} ≤ Nat.card {v : V // v ∈ D.bag t} := by
      let pick : {w : W // w ∈ D'.bag t} → {v : V // v ∈ D.bag t} := fun w =>
        ⟨Classical.choose w.2, (Classical.choose_spec w.2).2⟩
      have hinj : Function.Injective pick := by
        intro w z heq
        apply Subtype.ext
        by_contra hn
        have hval : Classical.choose w.2 = Classical.choose z.2 := congrArg Subtype.val heq
        have hcommon : Classical.choose w.2 ∈ B w.1 ∩ B z.1 := by
          constructor
          · exact (Classical.choose_spec w.2).1
          · rw [hval]
            exact (Classical.choose_spec z.2).1
        exact (Set.disjoint_left.mp (hBdisj w.1 z.1 hn)) hcommon.1 hcommon.2
      simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective pick hinj
    unfold decompositionWidth
    apply Nat.sub_le_sub_right
    apply Finset.sup_le
    intro t ht
    exact le_trans (hcard t)
      (Finset.le_sup (f := fun t : D.Index => Nat.card {v : V // v ∈ D.bag t}) (Finset.mem_univ t))
  have hnonempty : widthsG.Nonempty := by
    exact ⟨decompositionWidth (oneBagTreeDecomposition G), ⟨oneBagTreeDecomposition G, rfl⟩⟩
  have hGmin : treewidth G ∈ widthsG := by
    change sInf widthsG ∈ widthsG
    exact Nat.sInf_mem hnonempty
  obtain ⟨D, hD⟩ := hGmin
  calc
    treewidth H ≤ decompositionWidth (transfer D) := by
      change sInf widthsH ≤ decompositionWidth (transfer D)
      exact Nat.sInf_le
        (show decompositionWidth (transfer D) ∈ widthsH from ⟨transfer D, rfl⟩)
    _ ≤ decompositionWidth D := hwidth D
    _ ≤ treewidth G := le_of_eq hD


namespace MengerFlowScratch

universe u

structure Network (V : Type u) [Fintype V] where
  base : _root_.DiscreteMathematics.GraphTheory.Network V
  capacity : base.Arc → ℕ

namespace Network

variable {V : Type u} [Fintype V] [DecidableEq V] (N : Network V)
abbrev Arc := N.base.Arc
abbrev source : V := N.base.sourceVertex
abbrev sink : V := N.base.sinkVertex
theorem source_ne_sink : N.source ≠ N.sink := N.base.source_ne_sink

noncomputable def outflow (f : N.Arc → ℕ) (v : V) : ℤ := by
  classical
  exact ∑ a : N.Arc, if a.1.1 = v then (f a : ℤ) else 0

noncomputable def inflow (f : N.Arc → ℕ) (v : V) : ℤ := by
  classical
  exact ∑ a : N.Arc, if a.1.2 = v then (f a : ℤ) else 0

noncomputable def balance (f : N.Arc → ℕ) (v : V) : ℤ :=
  N.outflow f v - N.inflow f v

/-- A feasible integral flow with prescribed nonnegative source value. -/
noncomputable def FeasibleFlow (f : N.Arc → ℕ) (k : ℕ) : Prop := by
  classical
  exact (∀ a, f a ≤ N.capacity a) ∧
    ∀ v, N.balance f v = if v = N.source then (k : ℤ) else if v = N.sink then -(k : ℤ) else 0

noncomputable def cutOut (f : N.Arc → ℕ) (S : Set V) : ℤ := by
  classical
  exact ∑ a : N.Arc, if a.1.1 ∈ S ∧ a.1.2 ∉ S then (f a : ℤ) else 0

noncomputable def cutIn (f : N.Arc → ℕ) (S : Set V) : ℤ := by
  classical
  exact ∑ a : N.Arc, if a.1.1 ∉ S ∧ a.1.2 ∈ S then (f a : ℤ) else 0

noncomputable def flowAcross (f : N.Arc → ℕ) (S : Set V) : ℤ :=
  N.cutOut f S - N.cutIn f S

private theorem sum_balance_eq_flowAcross (f : N.Arc → ℕ) (S : Set V)
    [DecidablePred (fun v : V => v ∈ S)] :
    (∑ v ∈ Finset.univ.filter (fun v : V => v ∈ S), N.balance f v) = N.flowAcross f S := by
  classical
  let verts : Finset V := Finset.univ.filter fun v => v ∈ S
  change (∑ v ∈ verts,
    ((∑ a : N.Arc, if a.1.1 = v then (f a : ℤ) else 0) -
      ∑ a : N.Arc, if a.1.2 = v then (f a : ℤ) else 0)) = _
  rw [Finset.sum_sub_distrib]
  conv_lhs =>
    congr
    · rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  unfold flowAcross cutOut cutIn
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases htail : a.1.1 ∈ S
  · by_cases hhead : a.1.2 ∈ S
    · simp [verts, htail, hhead, eq_comm]
    · simp [verts, htail, hhead, eq_comm]
  · by_cases hhead : a.1.2 ∈ S
    · simp [verts, htail, hhead, eq_comm]
    · simp [verts, htail, hhead, eq_comm]

theorem flowAcross_eq_value_of_cut {f : N.Arc → ℕ} {k : ℕ}
    (hf : N.FeasibleFlow f k) {S : Set V} (hs : N.source ∈ S) (ht : N.sink ∉ S) :
    N.flowAcross f S = (k : ℤ) := by
  classical
  let verts : Finset V := Finset.univ.filter fun v => v ∈ S
  have hsum : (∑ v ∈ verts, N.balance f v) = (k : ℤ) := by
    rw [Finset.sum_eq_single N.source]
    · have hsource := hf.2 N.source
      simpa [verts, N.source_ne_sink] using hsource
    · intro v hv hvs
      have hvS : v ∈ S := by simpa [verts] using hv
      have hvt : v ≠ N.sink := by
        intro hEq
        subst v
        exact ht hvS
      have hbal := hf.2 v
      simp [hvs, hvt] at hbal
      simp [hbal]
    · simp [verts, hs]
  have hcut := sum_balance_eq_flowAcross (N := N) f S
  change (∑ v ∈ verts, N.balance f v) = N.flowAcross f S at hcut
  exact hcut.symm.trans hsum

/-- A finite directed walk, recording an arc and its endpoints at each step. -/
inductive Walk : V → V → Type u where
  | nil (v : V) : Walk v v
  | cons {u v w : V} (a : N.Arc) (tail_eq : a.1.1 = u) (head_eq : a.1.2 = v)
      (rest : Walk v w) : Walk u w

namespace Walk

variable {u v w : V}

def edges : {u v : V} → Walk N u v → List N.Arc
  | _, _, .nil _ => []
  | _, _, .cons a _ _ p => a :: edges p

def vertices : {u v : V} → Walk N u v → List V
  | _, _, .nil x => [x]
  | u, _, .cons _ _ _ p => u :: vertices p

def length : {u v : V} → Walk N u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ _ p => length p + 1

def snoc : {u v w : V} → Walk N u v → (a : N.Arc) → a.1.1 = v → a.1.2 = w → Walk N u w
  | _, _, w, .nil _, a, htail, hhead => .cons a htail hhead (.nil w)
  | _, _, _, .cons b htail hhead p, a, hlast, hend => .cons b htail hhead (snoc p a hlast hend)

omit [DecidableEq V] in
theorem edges_snoc {u v w : V} (p : Walk N u v) (a : N.Arc)
    (htail : a.1.1 = v) (hhead : a.1.2 = w) :
    (snoc N p a htail hhead).edges = p.edges ++ [a] := by
  induction p with
  | nil x => simp [snoc, edges]
  | @cons x y z b hb₁ hb₂ p ih => simp [snoc, edges, ih]

omit [DecidableEq V] in
theorem suffix_of_mem_vertices {u v x : V} (p : Walk N u v) (hx : x ∈ p.vertices) :
    ∃ q : Walk N x v, (∀ a, a ∈ q.edges → a ∈ p.edges) ∧ q.length ≤ p.length := by
  induction p with
  | nil v =>
      simp only [vertices, List.mem_singleton] at hx
      subst x
      exact ⟨.nil v, by simp [edges], le_rfl⟩
  | @cons u v w a htail hhead p ih =>
      simp only [vertices, List.mem_cons] at hx
      rcases hx with hx | hx
      · subst x
        exact ⟨.cons a htail hhead p, by simp [edges], le_rfl⟩
      · obtain ⟨q, hsub, hle⟩ := ih hx
        refine ⟨q, ?_, ?_⟩
        · intro e he
          simp only [edges, List.mem_cons]
          exact Or.inr (hsub e he)
        · simp [length]
          omega

end Walk

private theorem sum_count_eq_map_sum {α : Type*} [Fintype α] [DecidableEq α] [BEq α] [LawfulBEq α]
    (l : List α) (P : α → Prop) [DecidablePred P] :
    (∑ a : α, if P a then (l.count a : ℤ) else 0) =
      (l.map fun a => if P a then (1 : ℤ) else 0).sum := by
  classical
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hcount (a : α) : (x :: xs).count a = (if a = x then 1 else 0) + xs.count a := by
        rw [List.count_cons]
        by_cases h : a = x
        · subst a
          simp [Nat.add_comm]
        · have hs : x ≠ a := Ne.symm h
          simp [h, hs]
      have hterm (a : α) :
          (if P a then ((x :: xs).count a : ℤ) else 0) =
            (if P a then (if a = x then 1 else 0 : ℤ) else 0) +
              (if P a then (xs.count a : ℤ) else 0) := by
        by_cases h : P a <;> simp [h, hcount a]
      have hsum :
          (∑ a : α, if P a then ((x :: xs).count a : ℤ) else 0) =
            (∑ a : α, if P a then (if a = x then 1 else 0 : ℤ) else 0) +
              ∑ a : α, if P a then (xs.count a : ℤ) else 0 := by
        calc
          _ = ∑ a : α, ((if P a then (if a = x then 1 else 0 : ℤ) else 0) +
                (if P a then (xs.count a : ℤ) else 0)) := by
                  apply Finset.sum_congr rfl
                  intro a ha
                  exact hterm a
          _ = _ := Finset.sum_add_distrib
      have hfirst :
          (∑ a : α, if P a then (if a = x then 1 else 0 : ℤ) else 0) =
            if P x then 1 else 0 := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro a ha hax
          simp [hax]
        · simp
      rw [hsum, hfirst, ih]
      simp [List.map_cons, List.sum_cons]

/-- Simple paths in the network from source to sink. -/
def Path : Type u := {p : Walk N N.source N.sink // p.vertices.Nodup}

noncomputable def pathMultiplicity (ps : List N.Path) (a : N.Arc) : ℕ := by
  classical
  exact (ps.map fun p => p.1.edges.count a).sum

noncomputable def pathOutflow {u v : V} (p : Walk N u v) (x : V) : ℤ := by
  classical
  exact (p.edges.map fun a => if a.1.1 = x then (1 : ℤ) else 0).sum

noncomputable def pathInflow {u v : V} (p : Walk N u v) (x : V) : ℤ := by
  classical
  exact (p.edges.map fun a => if a.1.2 = x then (1 : ℤ) else 0).sum

noncomputable def pathBalance {u v : V} (p : Walk N u v) (x : V) : ℤ :=
  N.pathOutflow p x - N.pathInflow p x

private theorem pathOutflow_count {u v : V} (p : Walk N u v) (x : V) :
    (∑ a : N.Arc, if a.1.1 = x then (p.edges.count a : ℤ) else 0) = N.pathOutflow p x := by
  classical
  unfold pathOutflow
  exact sum_count_eq_map_sum p.edges (fun a => a.1.1 = x)

private theorem pathInflow_count {u v : V} (p : Walk N u v) (x : V) :
    (∑ a : N.Arc, if a.1.2 = x then (p.edges.count a : ℤ) else 0) = N.pathInflow p x := by
  classical
  unfold pathInflow
  exact sum_count_eq_map_sum p.edges (fun a => a.1.2 = x)

theorem pathBalance_eq_endpoints {u v : V} (p : Walk N u v) (x : V) :
    N.pathBalance p x = (if x = u then 1 else 0) - (if x = v then 1 else 0) := by
  induction p with
  | nil v => simp [pathBalance, pathOutflow, pathInflow, Walk.edges]
  | @cons u v w a htail hhead p ih =>
      have hrec : N.pathBalance (.cons a htail hhead p) x =
          ((if x = u then 1 else 0) - (if x = v then 1 else 0)) + N.pathBalance p x := by
        simp [pathBalance, pathOutflow, pathInflow, Walk.edges, List.map_cons, List.sum_cons,
          htail, hhead, eq_comm]
        ring
      rw [hrec, ih]
      ring

/-- A walk is positive if every one of its arcs carries positive flow. -/
def Positive {u v : V} (f : N.Arc → ℕ) (p : Walk N u v) : Prop :=
  ∀ a, a ∈ p.edges → 0 < f a

/-- Reachability using only positive-flow arcs. -/
def Reachable (f : N.Arc → ℕ) (u v : V) : Prop :=
  ∃ p : Walk N u v, N.Positive f p

omit [DecidableEq V] in
theorem Positive.snoc {u v w : V} {f : N.Arc → ℕ} {p : Walk N u v}
    (a : N.Arc) (htail : a.1.1 = v) (hhead : a.1.2 = w)
    (hp : N.Positive f p) (hpos : 0 < f a) :
    N.Positive f (Walk.snoc N p a htail hhead) := by
  intro b hb
  rw [Walk.edges_snoc N p a htail hhead] at hb
  simp only [List.mem_append, List.mem_singleton] at hb
  rcases hb with hb | rfl
  · exact hp b hb
  · exact hpos

omit [DecidableEq V] in
private theorem Positive.suffix_of_mem_vertices {u v x : V} {f : N.Arc → ℕ}
    {p : Walk N u v} (hp : N.Positive f p) (hx : x ∈ p.vertices) :
    ∃ q : Walk N x v, N.Positive f q ∧ q.length ≤ p.length := by
  obtain ⟨q, hsub, hle⟩ := Walk.suffix_of_mem_vertices N p hx
  refine ⟨q, ?_, hle⟩
  intro a ha
  exact hp a (hsub a ha)

private theorem positive_walk_simple_or_shorter {u v : V} {f : N.Arc → ℕ}
    (p : Walk N u v) (hp : N.Positive f p) :
    p.vertices.Nodup ∨ ∃ q : Walk N u v, N.Positive f q ∧ q.length < p.length := by
  induction p with
  | nil x => left; simp [Walk.vertices]
  | @cons u v w a htail hhead p ih =>
      have hpTail : N.Positive f p := by
        intro b hb
        exact hp b (by simp [Walk.edges, hb])
      rcases ih hpTail with hsimple | ⟨q, hq, hshort⟩
      · by_cases hstart : u ∈ p.vertices
        · right
          obtain ⟨q, hq, hle⟩ := Positive.suffix_of_mem_vertices N hpTail hstart
          exact ⟨q, hq, by simp [Walk.length]; omega⟩
        · left
          simp only [Walk.vertices, List.nodup_cons]
          exact ⟨hstart, hsimple⟩
      · right
        refine ⟨.cons a htail hhead q, ?_, ?_⟩
        · intro b hb
          simp only [Walk.edges, List.mem_cons] at hb
          rcases hb with hb | hb
          · subst b; exact hp a (by simp [Walk.edges])
          · exact hq b hb
        · simp [Walk.length]
          omega

/-- Every positive-flow reachable pair has a positive walk with no repeated vertices. -/
theorem exists_simple_positive_walk {f : N.Arc → ℕ} {u v : V}
    (h : N.Reachable f u v) :
    ∃ p : Walk N u v, N.Positive f p ∧ p.vertices.Nodup := by
  classical
  obtain ⟨p₀, hp₀⟩ := h
  let P : ℕ → Prop := fun n => ∃ p : Walk N u v, N.Positive f p ∧ p.length = n
  have hP : ∃ n, P n := ⟨p₀.length, p₀, hp₀, rfl⟩
  let k := Nat.find hP
  obtain ⟨p, hp, hpk⟩ := Nat.find_spec hP
  have hmin (q : Walk N u v) (hq : N.Positive f q) : k ≤ q.length := by
    exact Nat.find_min' hP ⟨q, hq, rfl⟩
  rcases positive_walk_simple_or_shorter N p hp with hsimple | ⟨q, hq, hshort⟩
  · exact ⟨p, hp, hsimple⟩
  · have := hmin q hq
    omega

/-- Positive source value forces the sink to be reachable along positive-flow arcs.
If not, the positive-reachable set is a cut with no outgoing flow, contradicting its net value. -/
theorem sink_reachable_of_positive_value {f : N.Arc → ℕ} {k : ℕ}
    (hf : N.FeasibleFlow f k) (hk : 0 < k) : N.Reachable f N.source N.sink := by
  classical
  by_contra hnot
  let S : Set V := {v | N.Reachable f N.source v}
  have hs : N.source ∈ S := by
    refine ⟨Walk.nil N.source, ?_⟩
    intro a ha
    simp [Walk.edges] at ha
  have ht : N.sink ∉ S := by simpa [S] using hnot
  have hclosed : ∀ {u v : V} (a : N.Arc), u ∈ S → a.1.1 = u → a.1.2 = v →
      0 < f a → v ∈ S := by
    intro u v a hu htail hhead hpos
    rcases hu with ⟨p, hp⟩
    refine ⟨Walk.snoc N p a htail hhead, ?_⟩
    exact Positive.snoc N a htail hhead hp hpos
  have hout : N.cutOut f S = 0 := by
    unfold cutOut
    apply Finset.sum_eq_zero
    intro a ha
    by_cases hcross : a.1.1 ∈ S ∧ a.1.2 ∉ S
    · have hzero : f a = 0 := by
        by_contra hne
        have hpos : 0 < f a := Nat.pos_of_ne_zero hne
        exact hcross.2 (hclosed a hcross.1 rfl rfl hpos)
      simp [hcross, hzero]
    · simp [hcross]
  have hin : 0 ≤ N.cutIn f S := by
    unfold cutIn
    apply Finset.sum_nonneg
    intro a ha
    by_cases hcross : a.1.1 ∉ S ∧ a.1.2 ∈ S
    · simp [hcross]
    · simp [hcross]
  have hnonpos : N.flowAcross f S ≤ 0 := by
    rw [flowAcross, hout]
    exact sub_nonpos.mpr hin
  have hvalue := N.flowAcross_eq_value_of_cut hf hs ht
  rw [hvalue] at hnonpos
  have hk' : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hk
  omega

/-- A positive-value feasible flow has a simple source-sink path in its positive support. -/
theorem exists_simple_positive_source_sink_path {f : N.Arc → ℕ} {k : ℕ}
    (hf : N.FeasibleFlow f k) (hk : 0 < k) :
    ∃ p : Walk N N.source N.sink, N.Positive f p ∧ p.vertices.Nodup := by
  exact N.exists_simple_positive_walk (N.sink_reachable_of_positive_value hf hk)

omit [DecidableEq V] in
theorem arc_tail_mem_vertices {u v : V} {p : Walk N u v} {a : N.Arc}
    (ha : a ∈ p.edges) : a.1.1 ∈ p.vertices := by
  induction p with
  | nil v => simp [Walk.edges] at ha
  | @cons u v w b htail hhead p ih =>
      simp only [Walk.edges, List.mem_cons] at ha
      rcases ha with rfl | ha
      · simp [Walk.vertices, htail]
      · have h := ih ha
        simp [Walk.vertices, h]

omit [DecidableEq V] in
theorem edges_nodup_of_vertices_nodup {u v : V} (p : Walk N u v)
    (hp : p.vertices.Nodup) : p.edges.Nodup := by
  induction p with
  | nil v => simp [Walk.edges]
  | @cons u v w a htail hhead p ih =>
      simp only [Walk.vertices, List.nodup_cons] at hp
      simp only [Walk.edges, List.nodup_cons]
      refine ⟨?_, ih hp.2⟩
      intro ha
      have hmem := arc_tail_mem_vertices N ha
      exact hp.1 (by simpa [htail] using hmem)

private theorem pathUse_le_flow {f : N.Arc → ℕ} {u v : V} (p : Walk N u v)
    (hp : N.Positive f p) (hsimple : p.vertices.Nodup) (a : N.Arc) :
    p.edges.count a ≤ f a := by
  classical
  have hedges := edges_nodup_of_vertices_nodup N p hsimple
  by_cases ha : a ∈ p.edges
  · have hcount := List.count_eq_one_of_mem hedges ha
    have hpos := hp a ha
    omega
  · have hcount : p.edges.count a = 0 := List.count_eq_zero_of_not_mem ha
    omega

noncomputable def removePath (f : N.Arc → ℕ) {u v : V} (p : Walk N u v) : N.Arc → ℕ :=
  fun a => f a - p.edges.count a

private theorem outflow_removePath {f : N.Arc → ℕ} {u v : V} (p : Walk N u v)
    (hbound : ∀ a, p.edges.count a ≤ f a) (x : V) :
    N.outflow (N.removePath f p) x = N.outflow f x - N.pathOutflow p x := by
  classical
  rw [← N.pathOutflow_count p x]
  unfold outflow removePath
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases htail : a.1.1 = x
  · simp [htail, Nat.cast_sub (hbound a)]
  · simp [htail]

private theorem inflow_removePath {f : N.Arc → ℕ} {u v : V} (p : Walk N u v)
    (hbound : ∀ a, p.edges.count a ≤ f a) (x : V) :
    N.inflow (N.removePath f p) x = N.inflow f x - N.pathInflow p x := by
  classical
  rw [← N.pathInflow_count p x]
  unfold inflow removePath
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hhead : a.1.2 = x
  · simp [hhead, Nat.cast_sub (hbound a)]
  · simp [hhead]

private theorem balance_removePath {f : N.Arc → ℕ} {u v : V} (p : Walk N u v)
    (hbound : ∀ a, p.edges.count a ≤ f a) (x : V) :
    N.balance (N.removePath f p) x = N.balance f x - N.pathBalance p x := by
  unfold balance pathBalance
  rw [outflow_removePath N p hbound x, inflow_removePath N p hbound x]
  ring

private theorem feasible_removePath {f : N.Arc → ℕ} {k : ℕ}
    (hf : N.FeasibleFlow f k) (hk : 0 < k)
    {p : Walk N N.source N.sink} (hp : N.Positive f p) (hsimple : p.vertices.Nodup) :
    N.FeasibleFlow (N.removePath f p) (k - 1) := by
  have hbound : ∀ a, p.edges.count a ≤ f a := fun a => pathUse_le_flow N p hp hsimple a
  constructor
  · intro a
    exact le_trans (Nat.sub_le _ _) (hf.1 a)
  · intro x
    rw [balance_removePath N p hbound x, pathBalance_eq_endpoints N p x]
    have hbal := hf.2 x
    by_cases hs : x = N.source
    · subst x
      have hsource : N.balance f N.source = (k : ℤ) := by
        simpa [N.source_ne_sink] using hf.2 N.source
      simp [N.source_ne_sink, hsource]
      omega
    · by_cases ht : x = N.sink
      · subst x
        have hsink : N.balance f N.sink = -(k : ℤ) := by
          simpa [N.source_ne_sink, eq_comm] using hf.2 N.sink
        simp [N.source_ne_sink, eq_comm, hsink]
        omega
      · have hzero : N.balance f x = 0 := by simpa [hs, ht] using hbal
        simp [hs, ht, hzero]

/-- Decompose an integral flow into exactly its value many simple source-sink paths,
leaving an explicit feasible zero-value residual circulation. -/
theorem integralFlow_decomposition {f : N.Arc → ℕ} {k : ℕ}
    (hf : N.FeasibleFlow f k) :
    ∃ ps : List N.Path, ∃ r : N.Arc → ℕ, ps.length = k ∧ N.FeasibleFlow r 0 ∧
      (∀ a, N.pathMultiplicity ps a + r a = f a) ∧
      (∀ a, N.pathMultiplicity ps a ≤ f a) := by
  classical
  induction k using Nat.strong_induction_on generalizing f with
  | h k ih =>
      by_cases hk : k = 0
      · subst k
        refine ⟨[], f, rfl, hf, ?_, ?_⟩
        · intro a; simp [pathMultiplicity]
        · intro a; simp [pathMultiplicity]
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
        obtain ⟨p, hp, hsimple⟩ := N.exists_simple_positive_source_sink_path hf hkpos
        have hres : N.FeasibleFlow (N.removePath f p) (k - 1) :=
          feasible_removePath N hf hkpos hp hsimple
        obtain ⟨ps, r, hlen, hr, hdecomp, hbound⟩ := ih (k - 1) (by omega) hres
        refine ⟨⟨p, hsimple⟩ :: ps, r, ?_, hr, ?_, ?_⟩
        · change ps.length + 1 = k
          omega
        · intro a
          have hcount : p.edges.count a ≤ f a := pathUse_le_flow N p hp hsimple a
          have htail : N.pathMultiplicity ps a + r a = f a - p.edges.count a := by
            simpa [removePath] using hdecomp a
          change p.edges.count a + N.pathMultiplicity ps a + r a = f a
          omega
        · intro a
          change p.edges.count a + N.pathMultiplicity ps a ≤ f a
          have hcount : p.edges.count a ≤ f a := pathUse_le_flow N p hp hsimple a
          have htail := hdecomp a
          change N.pathMultiplicity ps a + r a = f a - p.edges.count a at htail
          omega

end Network
end MengerFlowScratch





end DiscreteMathematics.GraphTheory

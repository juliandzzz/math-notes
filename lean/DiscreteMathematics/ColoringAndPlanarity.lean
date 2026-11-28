module

public import Mathlib
public import DiscreteMathematics.GraphTheory
public meta import WebMeta



@[expose] public section

/-! # Coloring, Planarity, and Connectivity -/

namespace DiscreteMathematics.ColoringAndPlanarity

open SimpleGraph Finset DiscreteMathematics.GraphTheory

/-- A finite graph is `d`-degenerate when each nonempty induced subgraph has a vertex of degree at most `d`. Since deleting edges cannot increase degrees, this is equivalent to the textbook condition over all nonempty subgraphs. -/
@[book_ref "dm-cp-def-degenerate"]
def Degenerate {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, (G.neighborFinset v ∩ S).card ≤ d

/-- The degeneracy coloring bound: reverse greedy coloring gives `d + 1` colors. -/
@[book_ref "dm-cp-thm-degenerate-coloring"]
theorem degenerate_coloring_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (hdeg : Degenerate G d) :
    ∃ c : V → Fin (d + 1), ProperColoring G (d + 1) c := by
  classical
  have hcolor : ∀ S : Finset V, ∃ c : V → Fin (d + 1),
      ∀ ⦃u v⦄, u ∈ S → v ∈ S → G.Adj u v → c u ≠ c v := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      by_cases hS : S.Nonempty
      · obtain ⟨v, hvS, hvdeg⟩ := hdeg S hS
        obtain ⟨c, hc⟩ := ih (S.erase v) (Finset.erase_ssubset hvS)
        let N : Finset V := G.neighborFinset v ∩ S
        have hNcard : N.card ≤ d := by
          simpa [N] using hvdeg
        let used : Finset (Fin (d + 1)) := N.image c
        have hused : used.card ≤ d := by
          exact Nat.le_trans Finset.card_image_le hNcard
        have hfresh : ∃ k : Fin (d + 1), k ∉ used := by
          by_contra hnone
          have huniv : (Finset.univ : Finset (Fin (d + 1))) ⊆ used := by
            intro k hk
            by_contra hkused
            exact hnone ⟨k, hkused⟩
          have hcard : d + 1 ≤ used.card := by
            simpa using Finset.card_le_card huniv
          omega
        obtain ⟨k, hk⟩ := hfresh
        refine ⟨fun x => if x = v then k else c x, ?_⟩
        intro a b ha hb hab
        by_cases hav : a = v
        · subst a
          have hbne : b ≠ v := Ne.symm (G.ne_of_adj hab)
          have hb' : b ∈ S.erase v := Finset.mem_erase.mpr ⟨hbne, hb⟩
          have hmem : b ∈ N := by
            simp only [N, Finset.mem_inter, G.mem_neighborFinset]
            exact ⟨hab, hb⟩
          have hnot : c b ≠ k := by
            intro heq
            apply hk
            exact Finset.mem_image.mpr ⟨b, hmem, heq⟩
          have hkb : k ≠ c b := Ne.symm hnot
          simpa [hbne] using hkb
        · by_cases hbv : b = v
          · subst b
            have hane : a ≠ v := hav
            have ha' : a ∈ S.erase v := Finset.mem_erase.mpr ⟨hane, ha⟩
            have hmem : a ∈ N := by
              simp only [N, Finset.mem_inter, G.mem_neighborFinset]
              exact ⟨G.symm.symm a v hab, ha⟩
            have hnot : c a ≠ k := by
              intro heq
              apply hk
              exact Finset.mem_image.mpr ⟨a, hmem, heq⟩
            simpa [hav] using hnot
          · have ha' : a ∈ S.erase v := Finset.mem_erase.mpr ⟨hav, ha⟩
            have hb' : b ∈ S.erase v := Finset.mem_erase.mpr ⟨hbv, hb⟩
            have hvalid := hc ha' hb' hab
            simpa [hav, hbv] using hvalid
      · refine ⟨fun _ => 0, ?_⟩
        intro u v hu hv huv
        exact (hS ⟨u, hu⟩).elim
  obtain ⟨c, hc⟩ := hcolor Finset.univ
  refine ⟨c, ?_⟩
  change ∀ u v, G.Adj u v → c u ≠ c v
  intro u v huv
  exact hc (Finset.mem_univ u) (Finset.mem_univ v) huv

/-- Every vertex degree is bounded by the finite graph's maximum degree. -/
theorem degree_le_maxDegree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.degree v ≤ G.maxDegree := by
  classical
  let degrees : Finset ℕ := Finset.univ.image fun w : V => G.degree w
  have hmem : G.degree v ∈ degrees := by
    simp [degrees]
  have hle : (G.degree v : WithBot ℕ) ≤ degrees.max := Finset.le_max hmem
  obtain ⟨m, hm⟩ := Finset.max_of_mem hmem
  have hne : degrees.max ≠ (⊥ : WithBot ℕ) := by
    rw [hm]
    simp
  change G.degree v ≤ WithBot.unbotD 0 degrees.max
  exact (WithBot.le_unbotD_iff hne).2 hle

/-- A graph of maximum degree `Delta` is `Delta`-degenerate. -/
theorem maximum_degree_is_degenerate {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Degenerate G G.maxDegree := by
  intro S hS
  obtain ⟨v, hv⟩ := hS
  refine ⟨v, hv, ?_⟩
  calc
    (G.neighborFinset v ∩ S).card ≤ (G.neighborFinset v).card :=
      Finset.card_mono Finset.inter_subset_left
    _ = G.degree v := G.card_neighborFinset_eq_degree v
    _ ≤ G.maxDegree := degree_le_maxDegree G v

/-- In particular, a finite graph is colorable with one more color than its maximum degree. -/
@[book_ref "dm-cp-thm-degenerate-coloring"]
theorem maximum_degree_coloring_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ c : V → Fin (G.maxDegree + 1), ProperColoring G (G.maxDegree + 1) c :=
  degenerate_coloring_bound G G.maxDegree (maximum_degree_is_degenerate G)

/-- A clique requires pairwise distinct colors, so its size is at most every color palette size. -/
theorem clique_card_le_of_colorable {V : Type*} [Fintype V] (G : SimpleGraph V) (n : ℕ)
    (hc : G.Colorable n) (s : Finset V) (hclique : G.IsClique (s : Set V)) : s.card ≤ n := by
  classical
  let coloring : G.Coloring (Fin n) := hc.toColoring (by simp)
  have hinj : Function.Injective (fun x : s.attach => coloring x.1) := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    have hne' : (x.1 : V) ≠ y.1 := by
      intro heq
      apply hne
      exact Subtype.ext heq
    have hadj : G.Adj (x.1 : V) y.1 := hclique (by simp) (by simp) hne'
    exact (coloring.valid hadj) hxy
  have hcard := Fintype.card_le_of_injective (fun x : s.attach => coloring x.1) hinj
  simpa using hcard

/-- In a finite simple graph, a vertex omits itself from its neighbor set. -/
theorem degree_le_card_sub_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) : G.degree v ≤ Fintype.card V - 1 := by
  classical
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
    intro w hw
    rw [Finset.mem_erase]
    exact ⟨Ne.symm (G.ne_of_adj ((G.mem_neighborFinset v w).1 hw)), Finset.mem_univ w⟩
  calc
    G.degree v = (G.neighborFinset v).card := (G.card_neighborFinset_eq_degree v).symm
    _ ≤ (Finset.univ.erase v).card := Finset.card_le_card hsub
    _ = Fintype.card V - 1 := by simp

/-- A star with one hundred leaves has maximum degree one hundred but admits a two-coloring. -/
@[book_ref "dm-cp-ex-degeneracy"]
theorem star_one_hundred_colorable :
    (SimpleGraph.starGraph (0 : Fin 101)).Colorable 2 ∧
      (SimpleGraph.starGraph (0 : Fin 101)).maxDegree = 100 := by
  classical
  let G : SimpleGraph (Fin 101) := SimpleGraph.starGraph (0 : Fin 101)
  constructor
  · simpa [G] using (SimpleGraph.Coloring.starGraphBool (0 : Fin 101)).colorable
  · have hroot : G.degree (0 : Fin 101) = 100 := by
      have hN : G.neighborFinset 0 = Finset.univ.erase 0 := by
        ext x
        simp only [SimpleGraph.mem_neighborFinset]
        change (SimpleGraph.starGraph (0 : Fin 101)).Adj 0 x ↔
          x ∈ ((Finset.univ : Finset (Fin 101)).erase 0)
        rw [SimpleGraph.starGraph_adj]
        simp [eq_comm]
      calc
        G.degree 0 = (G.neighborFinset 0).card := (G.card_neighborFinset_eq_degree 0).symm
        _ = ((Finset.univ : Finset (Fin 101)).erase (0 : Fin 101)).card := by rw [hN]
        _ = 100 := by norm_num
    let degrees : Finset ℕ := Finset.univ.image fun v : Fin 101 => G.degree v
    have hmem : 100 ∈ degrees := by
      rw [← hroot]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    have hupper : degrees.max ≤ (100 : WithBot ℕ) := by
      apply Finset.max_le
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨v, hv, rfl⟩
      have hdeg : G.degree v ≤ 100 := by
        simpa using degree_le_card_sub_one G v
      change (G.degree v : WithBot ℕ) ≤ (100 : WithBot ℕ)
      exact WithBot.coe_le_coe.mpr hdeg
    have hroot_le : (100 : WithBot ℕ) ≤ degrees.max := Finset.le_max hmem
    have hmax : degrees.max = (100 : WithBot ℕ) := le_antisymm hupper hroot_le
    change WithBot.unbotD 0 degrees.max = 100
    rw [hmax]
    rfl


/-- A star is `1`-degenerate: every nonempty vertex subset either has an isolated center or contains a leaf. -/
@[book_ref "dm-cp-ex-degeneracy"]
theorem star_one_hundred_is_one_degenerate :
    Degenerate (SimpleGraph.starGraph (0 : Fin 101)) 1 := by
  classical
  let G : SimpleGraph (Fin 101) := SimpleGraph.starGraph (0 : Fin 101)
  intro S hS
  by_cases hleaf : ∃ w ∈ S, w ≠ (0 : Fin 101)
  · obtain ⟨w, hw, hwne⟩ := hleaf
    refine ⟨w, hw, ?_⟩
    have hsub : G.neighborFinset w ∩ S ⊆ {0} := by
      intro u hu
      apply Finset.mem_singleton.mpr
      have hadj : G.Adj w u := (G.mem_neighborFinset w u).1 (Finset.mem_inter.mp hu).1
      have hadj' : (SimpleGraph.starGraph (0 : Fin 101)).Adj w u := by simpa [G] using hadj
      rcases (SimpleGraph.starGraph_adj (r := (0 : Fin 101)) (x := w) (y := u)).mp hadj' with ⟨_, hcenter | huCenter⟩
      · exact (hwne hcenter).elim
      · exact huCenter
    calc
      (G.neighborFinset w ∩ S).card ≤ ({(0 : Fin 101)} : Finset (Fin 101)).card :=
        Finset.card_le_card hsub
      _ = 1 := by simp
  · obtain ⟨v, hv⟩ := hS
    have hv0 : v = (0 : Fin 101) := by
      by_contra hvne
      exact hleaf ⟨v, hv, hvne⟩
    subst v
    refine ⟨0, hv, ?_⟩
    have hsub : G.neighborFinset 0 ∩ S ⊆ ∅ := by
      intro u hu
      have huS := (Finset.mem_inter.mp hu).2
      have hu0 : u = (0 : Fin 101) := by
        by_contra huNe
        exact hleaf ⟨u, huS, huNe⟩
      have hadj : G.Adj 0 u := (G.mem_neighborFinset 0 u).1 (Finset.mem_inter.mp hu).1
      exact False.elim ((G.ne_of_adj hadj) hu0.symm)
    calc
      (G.neighborFinset 0 ∩ S).card ≤ (∅ : Finset (Fin 101)).card := Finset.card_le_card hsub
      _ ≤ 1 := by simp

/-- The complete graph on five vertices together with twenty isolated vertices. -/
def fiveCliqueWithIsolates : SimpleGraph (Fin 5 ⊕ Fin 20) :=
  SimpleGraph.completeGraph (Fin 5) ⊕g (⊥ : SimpleGraph (Fin 20))

noncomputable instance fiveCliqueWithIsolatesDecidableRel : DecidableRel fiveCliqueWithIsolates.Adj := by
  classical
  intro u v
  infer_instance

/-- The dense `K₅` core makes this graph `4`- but not `1`-degenerate despite its isolates. -/
@[book_ref "dm-cp-ex-degeneracy"]
theorem five_clique_core_is_four_degenerate :
    Degenerate fiveCliqueWithIsolates 4 ∧ ¬ Degenerate fiveCliqueWithIsolates 1 ∧
      ∃ v, fiveCliqueWithIsolates.degree v = 0 := by
  classical
  let G := fiveCliqueWithIsolates
  let S : Finset (Fin 5 ⊕ Fin 20) := Finset.univ.image Sum.inl
  have hScard : S.card = 5 := by
    change (Finset.univ.image (Sum.inl : Fin 5 → Fin 5 ⊕ Fin 20)).card = 5
    rw [Finset.card_image_of_injective _ (by intro a b h; exact Sum.inl.inj h)]
    simp
  have hdegree : ∀ v, G.degree v ≤ 4 := by
    intro v
    cases v with
    | inl x =>
        have hN : G.neighborFinset (Sum.inl x) = S.erase (Sum.inl x) := by
          ext y
          rw [G.mem_neighborFinset]
          cases y with
          | inl z =>
              simp [G, S, fiveCliqueWithIsolates, SimpleGraph.completeGraph, eq_comm]
          | inr z =>
              simp [G, S, fiveCliqueWithIsolates, SimpleGraph.sum]
        calc
          G.degree (Sum.inl x) = (G.neighborFinset (Sum.inl x)).card :=
            (G.card_neighborFinset_eq_degree (Sum.inl x)).symm
          _ = (S.erase (Sum.inl x)).card := by rw [hN]
          _ ≤ 4 := by
            rw [Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩), hScard]
    | inr x =>
        have hN : G.neighborFinset (Sum.inr x) = ∅ := by
          ext y
          rw [G.mem_neighborFinset]
          cases y with
          | inl z => simp [G, fiveCliqueWithIsolates, SimpleGraph.sum]
          | inr z => simp [G, fiveCliqueWithIsolates, SimpleGraph.bot_adj]
        rw [← G.card_neighborFinset_eq_degree (Sum.inr x), hN]
        simp
  have hdeg4 : Degenerate G 4 := by
    intro S hS
    obtain ⟨v, hv⟩ := hS
    refine ⟨v, hv, ?_⟩
    calc
      (G.neighborFinset v ∩ S).card ≤ (G.neighborFinset v).card :=
        Finset.card_mono Finset.inter_subset_left
      _ = G.degree v := G.card_neighborFinset_eq_degree v
      _ ≤ 4 := hdegree v
  have hzero : ∃ v, G.degree v = 0 := by
    refine ⟨Sum.inr (0 : Fin 20), ?_⟩
    have hN : G.neighborFinset (Sum.inr (0 : Fin 20)) = ∅ := by
      ext y
      rw [G.mem_neighborFinset]
      cases y with
      | inl z => simp [G, fiveCliqueWithIsolates, SimpleGraph.sum]
      | inr z => simp [G, fiveCliqueWithIsolates, SimpleGraph.bot_adj]
    rw [← G.card_neighborFinset_eq_degree (Sum.inr (0 : Fin 20)), hN]
    simp
  have hS : S.Nonempty := by
    exact ⟨Sum.inl (0 : Fin 5), Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hnot : ¬ Degenerate G 1 := by
    intro h
    obtain ⟨v, hv, hvdeg⟩ := h S hS
    rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
    have hclique_degree : (G.neighborFinset (Sum.inl x) ∩ S).card = 4 := by
      have hN : G.neighborFinset (Sum.inl x) = S.erase (Sum.inl x) := by
        ext y
        rw [G.mem_neighborFinset]
        cases y with
        | inl z =>
            simp [G, S, fiveCliqueWithIsolates, SimpleGraph.completeGraph, eq_comm]
        | inr z => simp [G, S, fiveCliqueWithIsolates, SimpleGraph.sum]
      rw [hN]
      have hx : Sum.inl x ∈ S := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
      calc
        (S.erase (Sum.inl x) ∩ S).card = (S.erase (Sum.inl x)).card := by
          congr 1
          exact Finset.inter_eq_left.mpr (Finset.erase_subset _ _)
        _ = S.card - 1 := Finset.card_erase_of_mem hx
        _ = 4 := by rw [hScard]
    omega
  exact ⟨hdeg4, hnot, hzero⟩
/-- Number of connected components of a finite simple graph. -/
noncomputable def componentCount {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  Fintype.card G.ConnectedComponent

/-- A cut vertex is one whose deletion increases the number of connected components. -/
@[book_ref "dm-cp-def-block"]
noncomputable def IsCutVertex {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) : Prop := by
  classical
  exact componentCount (G.induce {w | w ≠ v}) > componentCount G

/-- A bridge is an edge whose deletion increases the number of connected components. -/
@[book_ref "dm-cp-def-block"]
def IsBridge {V : Type*} [Fintype V] (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ componentCount (G.deleteEdges ({e} : Set (Sym2 V))) > componentCount G

/-- A block is a maximal connected subgraph with no cut vertex of its own. -/
@[book_ref "dm-cp-def-block"]
noncomputable def IsBlock {V : Type*} [Fintype V] (G : SimpleGraph V) (B : G.Subgraph) : Prop := by
  classical
  exact B.coe.Connected ∧
    (∀ x : {v : V // v ∈ B.verts}, componentCount (B.coe.induce {w | w ≠ x}) ≤ 1) ∧
    ∀ H : G.Subgraph, B ≤ H → H.coe.Connected →
      (∀ x : {v : V // v ∈ H.verts}, componentCount (H.coe.induce {w | w ≠ x}) ≤ 1) → H = B

/-- `K₃,₃` is 3-regular, meets the `d = 2` edge-count bound with equality, and is not 2-degenerate. -/
theorem complete_bipartite_three_example :
    (∀ v : Fin 2 × Fin 3, (SimpleGraph.completeEquipartiteGraph 2 3).degree v = 3) ∧
      Fintype.card (Fin 2 × Fin 3) = 6 ∧
      (SimpleGraph.completeEquipartiteGraph 2 3).edgeFinset.card = 9 ∧
      (SimpleGraph.completeEquipartiteGraph 2 3).edgeFinset.card =
        2 * Fintype.card (Fin 2 × Fin 3) - 3 ∧
      ¬ Degenerate (SimpleGraph.completeEquipartiteGraph 2 3) 2 := by
  classical
  let G := SimpleGraph.completeEquipartiteGraph 2 3
  have hdegree : ∀ v : Fin 2 × Fin 3, G.degree v = 3 := by
    rintro ⟨a, b⟩
    have hcompl : ({a}ᶜ : Finset (Fin 2)).card = 1 := by
      rw [Finset.card_compl]
      simp
    simp [G, SimpleGraph.degree, SimpleGraph.neighborFinset_completeEquipartiteGraph, hcompl]
  have hcard : Fintype.card (Fin 2 × Fin 3) = 6 := by simp
  have hedge : G.edgeFinset.card = 9 := by
    have hsum : (∑ v : Fin 2 × Fin 3, G.degree v) = 18 := by simp [hdegree]
    have hh := G.sum_degrees_eq_twice_card_edges
    rw [hsum] at hh
    omega
  have hnot : ¬ Degenerate G 2 := by
    intro hdeg
    obtain ⟨v, hv, hvdeg⟩ := hdeg Finset.univ (by simp)
    have hvdegree : (G.neighborFinset v ∩ Finset.univ).card = 3 := by
      rw [Finset.inter_univ, G.card_neighborFinset_eq_degree v, hdegree v]
    omega
  refine ⟨hdegree, hcard, hedge, ?_, hnot⟩
  rw [hcard, hedge]
end DiscreteMathematics.ColoringAndPlanarity

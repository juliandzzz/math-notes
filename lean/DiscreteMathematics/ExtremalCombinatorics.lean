module

public import Mathlib
public meta import WebMeta
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
public import DiscreteMathematics.Combinatorics
public import DiscreteMathematics.GraphTheory
public import DiscreteMathematics.RandomGraphs



@[expose] public section

namespace DiscreteMathematics.ExtremalCombinatorics

open Finset Fintype SimpleGraph

/-- A finite set system on `X` is a family of subsets of `X`. -/
@[book_ref "dm-e-def-antichain"]
abbrev SetSystem (X : Type*) [Fintype X] := Finset (Finset X)

/-- A set system is an antichain when inclusion between two of its members forces equality. -/
@[book_ref "dm-e-def-antichain"]
def IsAntichain {X : Type*} [Fintype X] (F : SetSystem X) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B

private theorem isAntichain_to_mathlib {X : Type*} [Fintype X] {F : SetSystem X}
    (hF : IsAntichain F) : _root_.IsAntichain (· ⊆ ·) (F : Set (Finset X)) := by
  intro A hA B hB hne hAB
  exact hne (hF A hA B hB hAB)

/-- The Lubell sum of a set system on the subsets of `[n]`. -/
def lubellSum (n : ℕ) (F : SetSystem (Fin n)) : ℚ :=
  ∑ A ∈ F, ((Nat.choose n A.card : ℚ)⁻¹)

/-- The LYM inequality: every antichain in the Boolean lattice has Lubell sum at most one. -/
@[book_ref "dm-e-thm-lym"]
theorem lym_inequality (n : ℕ) (F : SetSystem (Fin n)) (hF : IsAntichain F) :
    lubellSum n F ≤ 1 := by
  simpa [lubellSum] using
    (Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose
      (𝒜 := F) (α := Fin n) (isAntichain_to_mathlib hF))

/-- Sperner's sharp cardinality bound, together with its middle-layer equality case. -/
@[book_ref "dm-e-thm-sperner"]
theorem sperner (n : ℕ) (F : SetSystem (Fin n)) (hF : IsAntichain F) :
    F.card ≤ Nat.choose n (n / 2) ∧
      ∃ M : SetSystem (Fin n), IsAntichain M ∧ M.card = Nat.choose n (n / 2) := by
  constructor
  · simpa using (_root_.IsAntichain.sperner (isAntichain_to_mathlib hF))
  · refine ⟨Finset.powersetCard (n / 2) Finset.univ, ?_, ?_⟩
    · intro A hA B hB hAB
      have hA' : A.card = n / 2 := (Finset.mem_powersetCard.mp hA).2
      have hB' : B.card = n / 2 := (Finset.mem_powersetCard.mp hB).2
      have hcard : A.card = B.card := hA'.trans hB'.symm
      exact Finset.eq_of_subset_of_card_le hAB hcard.symm.le
    · simp [Finset.card_powersetCard]

/-- The middle layer and a lopsided inclusion-maximal antichain on four elements. -/
def middleLayerFour : SetSystem (Fin 4) := Finset.powersetCard 2 Finset.univ

def singletonZero : Finset (Fin 4) := {0}
def otherThree : Finset (Fin 4) := {1, 2, 3}
def lopsidedFour : SetSystem (Fin 4) := {singletonZero, otherThree}

/-- Exact sizes and Lubell weights distinguish a middle layer from a smaller maximal antichain. -/
@[book_ref "dm-e-ex-antichain-lym"]
theorem antichain_lym_example :
    middleLayerFour.card = 6 ∧ IsAntichain lopsidedFour ∧ lopsidedFour.card = 2 ∧
      lubellSum 4 middleLayerFour = 1 ∧ lubellSum 4 lopsidedFour = 1 / 2 := by
  constructor
  · norm_num [middleLayerFour, Finset.card_powersetCard, Nat.choose]
  constructor
  · intro A hA B hB hAB
    simp only [lopsidedFour, Finset.mem_insert, Finset.mem_singleton] at hA hB
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · simp [hA, hB]
    · subst A
      subst B
      have h0 : (0 : Fin 4) ∈ singletonZero := by simp [singletonZero]
      have h0' : (0 : Fin 4) ∈ otherThree := hAB h0
      norm_num [otherThree] at h0'
    · subst B
      subst A
      have h1 : (1 : Fin 4) ∈ otherThree := by simp [otherThree]
      have h1' : (1 : Fin 4) ∈ singletonZero := hAB h1
      norm_num [singletonZero] at h1'
    · simp [hA, hB]
  constructor
  · decide
  constructor
  · rw [lubellSum]
    have hcard : middleLayerFour.card = 6 := by
      norm_num [middleLayerFour, Finset.card_powersetCard, Nat.choose]
    calc
      (∑ A ∈ middleLayerFour, ((Nat.choose 4 A.card : ℚ)⁻¹)) =
          ∑ A ∈ middleLayerFour, ((Nat.choose 4 2 : ℚ)⁻¹) := by
            apply Finset.sum_congr rfl
            intro A hA
            rw [(Finset.mem_powersetCard.mp hA).2]
      _ = 1 := by norm_num [hcard, Nat.choose]
  · change (∑ A ∈ (insert singletonZero {otherThree} : SetSystem (Fin 4)),
      ((Nat.choose 4 A.card : ℚ)⁻¹)) = 1 / 2
    have h0 : (0 : Fin 4) ∈ singletonZero := by simp [singletonZero]
    have h0not : (0 : Fin 4) ∉ otherThree := by simp [otherThree]
    rw [Finset.sum_insert (by
      intro hEq
      simp only [Finset.mem_singleton] at hEq
      have hmem : (0 : Fin 4) ∈ otherThree := hEq ▸ h0
      exact h0not hmem)]
    simp only [Finset.sum_singleton]
    norm_num [singletonZero, otherThree, Nat.choose]

def IsMaximalAntichain {X : Type*} [Fintype X] (F : SetSystem X) : Prop :=
  IsAntichain F ∧ ∀ G : SetSystem X, IsAntichain G → F ⊆ G → G ⊆ F

private theorem lopsided_comparable (A : Finset (Fin 4)) (hA : A ∉ lopsidedFour) :
    ∃ B ∈ lopsidedFour, A ≠ B ∧ (A ⊆ B ∨ B ⊆ A) := by
  by_cases h0 : (0 : Fin 4) ∈ A
  · refine ⟨singletonZero, by simp [lopsidedFour, singletonZero, otherThree], ?_, Or.inr ?_⟩
    · intro hEq
      apply hA
      rw [hEq]
      simp [lopsidedFour, singletonZero, otherThree]
    · intro x hx
      simp [singletonZero] at hx
      subst x
      exact h0
  · refine ⟨otherThree, by simp [lopsidedFour, singletonZero, otherThree], ?_, Or.inl ?_⟩
    · intro hEq
      apply hA
      rw [hEq]
      simp [lopsidedFour, singletonZero, otherThree]
    · intro x hx
      fin_cases x <;> simp_all [otherThree]

/-- The two-set family is inclusion-maximal, but smaller than a middle-layer antichain. -/
@[book_ref "dm-e-exer-maximal"]
theorem maximal_lopsided_antichain :
    IsMaximalAntichain lopsidedFour ∧ lopsidedFour.card = 2 ∧
      lopsidedFour.card < Nat.choose 4 2 := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨antichain_lym_example.2.1, ?_⟩
    intro G hG hFG A hA
    by_contra hNotF
    obtain ⟨B, hB, hne, hcomp⟩ := lopsided_comparable A hNotF
    rcases hcomp with hAB | hBA
    · exact hne (hG A hA B (hFG hB) hAB)
    · exact hne ((hG B (hFG hB) A hA hBA).symm)
  · exact antichain_lym_example.2.2.1
  · decide

private theorem choose_mono_rank (n a b : ℕ) (hab : a ≤ b) (hb : b ≤ n / 2) :
    Nat.choose n a ≤ Nat.choose n b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    simp
  | succ b ih =>
    by_cases hab' : a ≤ b
    · exact (ih hab' (by omega)).trans
        (Nat.choose_le_succ_of_lt_half_left (by omega))
    · have ha : a = b + 1 := by omega
      subst a
      exact le_rfl

/-- The restricted-rank LYM bound and its attaining `k`-th layer. -/
@[book_ref "dm-e-exer-lym"]
theorem restricted_rank_lym (n k : ℕ) (_hn : 1 ≤ n) (hk : k ≤ n / 2)
    (F : SetSystem (Fin n)) (hF : IsAntichain F)
    (hrank : ∀ A ∈ F, A.card ≤ k) :
    F.card ≤ Nat.choose n k ∧
      ∃ M : SetSystem (Fin n), IsAntichain M ∧ M.card = Nat.choose n k := by
  constructor
  · have hpos : (0 : ℚ) < (Nat.choose n k : ℚ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    have hlym : (∑ A ∈ F, ((Nat.choose n A.card : ℚ)⁻¹)) ≤ 1 := by
      simpa [lubellSum] using lym_inequality n F hF
    have hsum : (∑ A ∈ F, ((Nat.choose n k : ℚ)⁻¹)) ≤ 1 := by
      calc
        _ ≤ ∑ A ∈ F, ((Nat.choose n A.card : ℚ)⁻¹) := by
          apply Finset.sum_le_sum
          intro A hA
          have hposA : (0 : ℚ) < (Nat.choose n A.card : ℚ) := by
            have hAn : A.card ≤ n := by simpa using A.card_le_univ
            exact_mod_cast Nat.choose_pos hAn
          have hchoose : (Nat.choose n A.card : ℚ) ≤ Nat.choose n k := by
            exact_mod_cast choose_mono_rank n A.card k (hrank A hA) hk
          exact (inv_le_inv₀ hpos hposA).2 hchoose
        _ ≤ 1 := hlym
    have hdiv : (F.card : ℚ) / (Nat.choose n k : ℚ) ≤ 1 := by
      simpa [div_eq_mul_inv] using hsum
    have hrat : (F.card : ℚ) ≤ (Nat.choose n k : ℚ) := by
      simpa using (div_le_iff₀ hpos).mp hdiv
    exact_mod_cast hrat
  · refine ⟨Finset.powersetCard k Finset.univ, ?_, ?_⟩
    · intro A hA B hB hAB
      have hA' : A.card = k := (Finset.mem_powersetCard.mp hA).2
      have hB' : B.card = k := (Finset.mem_powersetCard.mp hB).2
      exact Finset.eq_of_subset_of_card_le hAB (hA'.trans hB'.symm).symm.le
    · simp [Finset.card_powersetCard]

/-- A graph is `H`-free when it has no (not necessarily induced) subgraph isomorphic to `H`. -/
@[book_ref "dm-e-def-ex"]
abbrev HFree {V W : Type*} [Fintype V] [Fintype W]
    (H : SimpleGraph W) (G : SimpleGraph V) : Prop := H.Free G

/-- The extremal number is the largest edge count of an `H`-free simple graph on `n` vertices. -/
@[book_ref "dm-e-def-ex"]
noncomputable abbrev extremalNumber (n : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W) :=
  SimpleGraph.extremalNumber n H

/-- Mantel's theorem, expressed as the exact extremal number for the triangle. -/
@[book_ref "dm-e-thm-mantel"]
theorem mantel (n : ℕ) :
    extremalNumber n (⊤ : SimpleGraph (Fin 3)) = n ^ 2 / 4 := by
  rw [extremalNumber, SimpleGraph.extremalNumber_top]
  change SimpleGraph.turanNumber n 2 = _
  rw [SimpleGraph.turanNumber_two]

private theorem dart_degree_first_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ d : G.Dart, G.degree d.fst = ∑ v : V, G.degree v ^ 2 := by
  classical
  rw [(Fintype.sum_fiberwise (fun d : G.Dart => d.fst) (fun d => G.degree d.fst)).symm]
  simp_rw [show ∀ (v : V) (d : {d : G.Dart // d.fst = v}),
      G.degree d.1.fst = G.degree v by
        intro v d
        exact congrArg (fun x : V => G.degree x) d.2]
  apply Finset.sum_congr rfl
  intro v hv
  simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_subtype,
    G.dart_fst_fiber_card_eq_degree, pow_two, mul_comm]

private abbrev Triangle {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] := {s : Finset V // s ∈ G.cliqueFinset 3}

private abbrev TriangleIncidence {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] := Σ d : G.Dart, G.commonNeighbors d.fst d.snd

private abbrev OrderedTriangle {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] :=
  {p : V × V × V // G.Adj p.1 p.2.1 ∧ G.Adj p.1 p.2.2 ∧ G.Adj p.2.1 p.2.2}

private noncomputable def incidenceOrderedEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : TriangleIncidence G ≃ OrderedTriangle G where
  toFun x :=
    let d := x.1
    let w := x.2
    let hc := G.mem_commonNeighbors.mp w.property
    ⟨(d.fst, d.snd, w.val), ⟨d.adj, hc.1, hc.2⟩⟩
  invFun x :=
    let d : G.Dart := ⟨(x.val.1, x.val.2.1), x.property.1⟩
    ⟨d, ⟨x.val.2.2, G.mem_commonNeighbors.mpr ⟨x.property.2.1, x.property.2.2⟩⟩⟩
  left_inv := by
    rintro ⟨d, w⟩
    apply Sigma.ext
    · apply Dart.ext
      rfl
    · exact heq_of_eq (by apply Subtype.ext; rfl)
  right_inv := by
    intro x
    apply Subtype.ext
    rfl

private abbrev DistinctIndices :=
  {p : Fin 3 × Fin 3 × Fin 3 // p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}

private abbrev TriangleOrientation {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] := Triangle G × DistinctIndices

private noncomputable def triangleEnumeration {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] (t : Triangle G) : Fin 3 ≃ ↥t.1 :=
  (t.1.orderIsoOfFin ((mem_cliqueFinset_iff.mp t.2).card_eq)).toEquiv

private noncomputable def triangleEnumerationVal {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] (t : Triangle G) : Fin 3 → V :=
  fun i => (triangleEnumeration t i).val

@[simp] private theorem triangleEnumerationVal_symm {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj] (t : Triangle G)
    (a : V) (ha : a ∈ t.1) :
    triangleEnumerationVal t ((triangleEnumeration t).symm ⟨a, ha⟩) = a := by
  exact congrArg Subtype.val (Equiv.apply_symm_apply (triangleEnumeration t) ⟨a, ha⟩)

private def triangleSupport {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : OrderedTriangle G) : Triangle G :=
  ⟨{x.val.1, x.val.2.1, x.val.2.2},
    mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr x.property)⟩

private noncomputable def triangleIndices {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : OrderedTriangle G) :
    DistinctIndices := by
  classical
  let t := triangleSupport G x
  let e := triangleEnumeration t
  have hmem1 : x.val.1 ∈ t.1 := by simp [t, triangleSupport]
  have hmem2 : x.val.2.1 ∈ t.1 := by simp [t, triangleSupport]
  have hmem3 : x.val.2.2 ∈ t.1 := by simp [t, triangleSupport]
  have hne (u v : V) (hu : u ∈ t.1) (hv : v ∈ t.1) (h : u ≠ v) :
      e.symm ⟨u, hu⟩ ≠ e.symm ⟨v, hv⟩ := by
    intro he
    apply h
    exact congrArg Subtype.val (e.symm.injective he)
  refine ⟨(e.symm ⟨x.val.1, hmem1⟩, e.symm ⟨x.val.2.1, hmem2⟩,
    e.symm ⟨x.val.2.2, hmem3⟩), ?_⟩
  refine ⟨hne _ _ hmem1 hmem2 (G.ne_of_adj x.property.1),
    hne _ _ hmem1 hmem3 (G.ne_of_adj x.property.2.1),
    hne _ _ hmem2 hmem3 (G.ne_of_adj x.property.2.2)⟩

private noncomputable def orderedTriangleEncode {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : OrderedTriangle G) :
    TriangleOrientation G := (triangleSupport G x, triangleIndices G x)

private theorem orderedTriangleEncode_injective {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Function.Injective (orderedTriangleEncode G) := by
  classical
  intro x y h
  have hs : triangleSupport G x = triangleSupport G y := congrArg Prod.fst h
  have hi : triangleIndices G x = triangleIndices G y := congrArg Prod.snd h
  have hfirstIdx : (triangleIndices G x).val.1 = (triangleIndices G y).val.1 :=
    congrArg (fun q : DistinctIndices => q.val.1) hi
  have hsecondIdx : (triangleIndices G x).val.2.1 = (triangleIndices G y).val.2.1 :=
    congrArg (fun q : DistinctIndices => q.val.2.1) hi
  have hthirdIdx : (triangleIndices G x).val.2.2 = (triangleIndices G y).val.2.2 :=
    congrArg (fun q : DistinctIndices => q.val.2.2) hi
  have hfirst : x.val.1 = y.val.1 := by
    calc
      x.val.1 = triangleEnumerationVal (triangleSupport G x) ((triangleIndices G x).val.1) := by
        simpa [triangleIndices] using
          (triangleEnumerationVal_symm (triangleSupport G x) x.val.1 (by simp [triangleSupport])).symm
      _ = triangleEnumerationVal (triangleSupport G x) ((triangleIndices G y).val.1) := by
        rw [hfirstIdx]
      _ = triangleEnumerationVal (triangleSupport G y) ((triangleIndices G y).val.1) := by
        rw [hs]
      _ = y.val.1 := by
        simpa [triangleIndices] using
          triangleEnumerationVal_symm (triangleSupport G y) y.val.1 (by simp [triangleSupport])
  have hsecond : x.val.2.1 = y.val.2.1 := by
    calc
      x.val.2.1 = triangleEnumerationVal (triangleSupport G x) ((triangleIndices G x).val.2.1) := by
        simpa [triangleIndices] using
          (triangleEnumerationVal_symm (triangleSupport G x) x.val.2.1 (by simp [triangleSupport])).symm
      _ = triangleEnumerationVal (triangleSupport G x) ((triangleIndices G y).val.2.1) := by
        rw [hsecondIdx]
      _ = triangleEnumerationVal (triangleSupport G y) ((triangleIndices G y).val.2.1) := by
        rw [hs]
      _ = y.val.2.1 := by
        simpa [triangleIndices] using
          triangleEnumerationVal_symm (triangleSupport G y) y.val.2.1 (by simp [triangleSupport])
  have hthird : x.val.2.2 = y.val.2.2 := by
    calc
      x.val.2.2 = triangleEnumerationVal (triangleSupport G x) ((triangleIndices G x).val.2.2) := by
        simpa [triangleIndices] using
          (triangleEnumerationVal_symm (triangleSupport G x) x.val.2.2 (by simp [triangleSupport])).symm
      _ = triangleEnumerationVal (triangleSupport G x) ((triangleIndices G y).val.2.2) := by
        rw [hthirdIdx]
      _ = triangleEnumerationVal (triangleSupport G y) ((triangleIndices G y).val.2.2) := by
        rw [hs]
      _ = y.val.2.2 := by
        simpa [triangleIndices] using
          triangleEnumerationVal_symm (triangleSupport G y) y.val.2.2 (by simp [triangleSupport])
  apply Subtype.ext
  apply Prod.ext hfirst
  apply Prod.ext hsecond hthird

private theorem distinctIndices_card : Fintype.card DistinctIndices = 6 := by
  classical
  decide

private theorem triangle_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (Triangle G) = #(G.cliqueFinset 3) := by
  classical
  simp [Triangle, cliqueFinset, Fintype.card_subtype]

private theorem triangleOrientation_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (TriangleOrientation G) = 6 * #(G.cliqueFinset 3) := by
  classical
  rw [Fintype.card_prod, distinctIndices_card, triangle_card, Nat.mul_comm]

private theorem sum_commonNeighbors_eq_card_incidence {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ d : G.Dart, Fintype.card (G.commonNeighbors d.fst d.snd)) =
      Fintype.card (TriangleIncidence G) := by
  classical
  change (∑ d : G.Dart, Fintype.card (G.commonNeighbors d.fst d.snd)) =
    Fintype.card (Σ d : G.Dart, G.commonNeighbors d.fst d.snd)
  rw [Fintype.card_sigma]

private theorem dart_common_neighbor_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ d : G.Dart, Fintype.card (G.commonNeighbors d.fst d.snd)) ≤
      6 * #(G.cliqueFinset 3) := by
  classical
  calc
    _ = Fintype.card (TriangleIncidence G) := sum_commonNeighbors_eq_card_incidence G
    _ = Fintype.card (OrderedTriangle G) := Fintype.card_congr (incidenceOrderedEquiv G)
    _ ≤ Fintype.card (TriangleOrientation G) :=
      Fintype.card_le_of_injective (orderedTriangleEncode G) (orderedTriangleEncode_injective G)
    _ = 6 * #(G.cliqueFinset 3) := triangleOrientation_card G

private noncomputable def commonNeighborFinsetEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    G.commonNeighbors u v ≃ {w : V // w ∈ G.neighborFinset u ∩ G.neighborFinset v} where
  toFun w :=
    ⟨w.val, by
      have hw := G.mem_commonNeighbors.mp w.property
      simpa only [Finset.mem_inter, G.mem_neighborFinset] using hw⟩
  invFun w :=
    ⟨w.val, by
      apply G.mem_commonNeighbors.mpr
      simpa only [Finset.mem_inter, G.mem_neighborFinset] using w.property⟩
  left_inv := by intro w; apply Subtype.ext; rfl
  right_inv := by intro w; apply Subtype.ext; rfl

private theorem card_commonNeighbors_eq_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Fintype.card (G.commonNeighbors u v) = #(G.neighborFinset u ∩ G.neighborFinset v) := by
  classical
  calc
    Fintype.card (G.commonNeighbors u v) =
        Fintype.card {w : V // w ∈ G.neighborFinset u ∩ G.neighborFinset v} :=
      Fintype.card_congr (commonNeighborFinsetEquiv G u v)
    _ = #(G.neighborFinset u ∩ G.neighborFinset v) := by
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp [G.mem_neighborFinset]

private theorem degree_add_degree_le_card_commonNeighbors {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    G.degree u + G.degree v ≤ Fintype.card V + Fintype.card (G.commonNeighbors u v) := by
  classical
  let s := G.neighborFinset u
  let t := G.neighborFinset v
  have hUnion : #(s ∪ t) ≤ Fintype.card V := by
    calc
      #(s ∪ t) ≤ #(Finset.univ : Finset V) := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card V := by simp
  have hInter : #(s ∩ t) = Fintype.card (G.commonNeighbors u v) := by
    simpa [s, t] using (card_commonNeighbors_eq_inter G u v).symm
  calc
    G.degree u + G.degree v = #s + #t := by simp [s, t]
    _ = #(s ∪ t) + #(s ∩ t) := (Finset.card_union_add_card_inter s t).symm
    _ ≤ Fintype.card V + Fintype.card (G.commonNeighbors u v) :=
      Nat.add_le_add hUnion (le_of_eq hInter)

private theorem dart_degree_second_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ d : G.Dart, G.degree d.snd) = ∑ v : V, G.degree v ^ 2 := by
  classical
  let rev : G.Dart ≃ G.Dart :=
    { toFun := Dart.symm
      invFun := Dart.symm
      left_inv := Dart.symm_symm
      right_inv := Dart.symm_symm }
  calc
    (∑ d : G.Dart, G.degree d.snd) = ∑ d : G.Dart, G.degree d.symm.fst := by
      rfl
    _ = ∑ d : G.Dart, G.degree d.fst :=
      Fintype.sum_equiv rev _ _ (by intro d; rfl)
    _ = ∑ v : V, G.degree v ^ 2 := dart_degree_first_sum G

private theorem dart_endpoint_degree_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ d : G.Dart, (G.degree d.fst + G.degree d.snd)) =
      2 * ∑ v : V, G.degree v ^ 2 := by
  rw [Finset.sum_add_distrib, dart_degree_first_sum G, dart_degree_second_sum G]
  ring

private theorem dart_degree_common_sum_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ d : G.Dart, (G.degree d.fst + G.degree d.snd)) ≤
      Fintype.card V * Fintype.card G.Dart +
        ∑ d : G.Dart, Fintype.card (G.commonNeighbors d.fst d.snd) := by
  classical
  calc
    _ ≤ ∑ d : G.Dart,
          (Fintype.card V + Fintype.card (G.commonNeighbors d.fst d.snd)) := by
        apply Finset.sum_le_sum
        intro d hd
        exact degree_add_degree_le_card_commonNeighbors G d.fst d.snd
    _ = Fintype.card V * Fintype.card G.Dart +
          ∑ d : G.Dart, Fintype.card (G.commonNeighbors d.fst d.snd) := by
        simp [Finset.sum_add_distrib, Finset.sum_const, Nat.mul_comm]

private theorem degree_square_le_card_edges_add_triangles {V : Type*} [Fintype V]
    [DecidableEq V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ v : V, G.degree v ^ 2) ≤
      Fintype.card V * #G.edgeFinset + 3 * #(G.cliqueFinset 3) := by
  classical
  have hsum := dart_degree_common_sum_le G
  rw [dart_endpoint_degree_sum G] at hsum
  have htri := dart_common_neighbor_sum_le G
  have hbound :
      2 * (∑ v : V, G.degree v ^ 2) ≤
        Fintype.card V * Fintype.card G.Dart + 6 * #(G.cliqueFinset 3) :=
    le_trans hsum (Nat.add_le_add_left htri _)
  rw [G.dart_card_eq_twice_card_edges] at hbound
  have hdouble :
      2 * (∑ v : V, G.degree v ^ 2) ≤
        2 * (Fintype.card V * #G.edgeFinset + 3 * #(G.cliqueFinset 3)) := by
    calc
      2 * (∑ v : V, G.degree v ^ 2) ≤
          Fintype.card V * (2 * #G.edgeFinset) + 6 * #(G.cliqueFinset 3) := hbound
      _ = 2 * (Fintype.card V * #G.edgeFinset + 3 * #(G.cliqueFinset 3)) := by ring
  omega

private theorem supersaturation_core (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ((#G.edgeFinset : ℕ) : ℝ) *
        (4 * (#G.edgeFinset : ℝ) - (n : ℝ) ^ 2) ≤
      3 * (n : ℝ) * (#(G.cliqueFinset 3) : ℝ) := by
  let m : ℝ := (#G.edgeFinset : ℝ)
  let t : ℝ := (#(G.cliqueFinset 3) : ℝ)
  have hdegreeNat := degree_square_le_card_edges_add_triangles G
  have hdegreeCast :
      ((∑ v : Fin n, G.degree v ^ 2 : ℕ) : ℝ) ≤
        ((Fintype.card (Fin n) * #G.edgeFinset + 3 * #(G.cliqueFinset 3) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hdegreeNat
  have hdegree :
      (∑ v : Fin n, (G.degree v : ℝ) ^ 2) ≤ (n : ℝ) * m + 3 * t := by
    simpa [Nat.cast_sum, Nat.cast_pow, Fintype.card_fin, m, t] using hdegreeCast
  have hdegreeSumCast :
      ((∑ v : Fin n, G.degree v : ℕ) : ℝ) = ((2 * #G.edgeFinset : ℕ) : ℝ) :=
    congrArg (fun z : ℕ => (z : ℝ)) G.sum_degrees_eq_twice_card_edges
  have hdegreeSum : (∑ v : Fin n, (G.degree v : ℝ)) = 2 * m := by
    simpa [Nat.cast_sum, Nat.cast_mul, m] using hdegreeSumCast
  have hcs :
      (∑ v : Fin n, (G.degree v : ℝ)) ^ 2 ≤
        (n : ℝ) * ∑ v : Fin n, (G.degree v : ℝ) ^ 2 := by
    simpa [Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n)))
        (f := fun v : Fin n => (G.degree v : ℝ)))
  have hcs' : 4 * m ^ 2 ≤ (n : ℝ) * ∑ v : Fin n, (G.degree v : ℝ) ^ 2 := by
    calc
      4 * m ^ 2 = (∑ v : Fin n, (G.degree v : ℝ)) ^ 2 := by rw [hdegreeSum]; ring
      _ ≤ (n : ℝ) * ∑ v : Fin n, (G.degree v : ℝ) ^ 2 := hcs
  have htotal : 4 * m ^ 2 ≤ (n : ℝ) * ((n : ℝ) * m + 3 * t) := by
    calc
      4 * m ^ 2 ≤ (n : ℝ) * ∑ v : Fin n, (G.degree v : ℝ) ^ 2 := hcs'
      _ ≤ (n : ℝ) * ((n : ℝ) * m + 3 * t) :=
        mul_le_mul_of_nonneg_left hdegree (by positivity)
  change m * (4 * m - (n : ℝ) ^ 2) ≤ 3 * (n : ℝ) * t
  nlinarith [htotal]

/-- Triangle supersaturation: excess edges above the Mantel threshold force many triangles. -/
@[book_ref "dm-e-thm-supersaturation"]
theorem dm_e_thm_supersaturation (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hn : 1 ≤ n) :
    (((#G.edgeFinset : ℕ) : ℝ) *
        (4 * ((#G.edgeFinset : ℕ) : ℝ) - (n : ℝ) ^ 2) / (3 * (n : ℝ)) ≤
      (#(G.cliqueFinset 3) : ℝ)) ∧
      (∀ ε : ℝ, 0 < ε →
        (1 / 4 + ε) * (n : ℝ) ^ 2 ≤ ((#G.edgeFinset : ℕ) : ℝ) →
          (ε / 3) * (n : ℝ) ^ 3 ≤ (#(G.cliqueFinset 3) : ℝ)) := by
  let m : ℝ := (#G.edgeFinset : ℝ)
  let t : ℝ := (#(G.cliqueFinset 3) : ℝ)
  have hnNat : 0 < n := by omega
  have hnReal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnNat
  have hden : (0 : ℝ) < 3 * (n : ℝ) := by positivity
  have hcore : m * (4 * m - (n : ℝ) ^ 2) ≤ 3 * (n : ℝ) * t := by
    simpa [m, t] using supersaturation_core n G
  refine ⟨?_, ?_⟩
  · apply (div_le_iff₀ hden).2
    simpa [mul_assoc, mul_comm, mul_left_comm] using hcore
  · intro ε hε hdense
    change (ε / 3) * (n : ℝ) ^ 3 ≤ t
    have hdenseM : (1 / 4 + ε) * (n : ℝ) ^ 2 ≤ m := by simpa [m] using hdense
    have hquarter : (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤ m := by
      have hcoeff : (1 / 4 : ℝ) ≤ 1 / 4 + ε := by linarith
      exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (n : ℝ))).trans hdenseM
    have hgap : 4 * ε * (n : ℝ) ^ 2 ≤ 4 * m - (n : ℝ) ^ 2 := by
      nlinarith [hdenseM]
    have hprod :
        ((1 / 4 : ℝ) * (n : ℝ) ^ 2) * (4 * ε * (n : ℝ) ^ 2) ≤
          m * (4 * m - (n : ℝ) ^ 2) := by
      exact (mul_le_mul_of_nonneg_right hquarter (by positivity)).trans
        (mul_le_mul_of_nonneg_left hgap (by positivity))
    have hprod' : ε * (n : ℝ) ^ 4 ≤ m * (4 * m - (n : ℝ) ^ 2) := by
      calc
        ε * (n : ℝ) ^ 4 =
            ((1 / 4 : ℝ) * (n : ℝ) ^ 2) * (4 * ε * (n : ℝ) ^ 2) := by ring
        _ ≤ m * (4 * m - (n : ℝ) ^ 2) := hprod
    apply le_of_mul_le_mul_right ?_ hden
    calc
      ((ε / 3) * (n : ℝ) ^ 3) * (3 * (n : ℝ)) = ε * (n : ℝ) ^ 4 := by ring
      _ ≤ m * (4 * m - (n : ℝ) ^ 2) := hprod'
      _ ≤ 3 * (n : ℝ) * t := hcore
      _ = t * (3 * (n : ℝ)) := by ring

/-- A graph is complete `r`-partite when its vertices split into `r` independent parts and
adjacency holds exactly across distinct parts. Empty parts are permitted. -/
@[book_ref "dm-e-def-turan-graph"]
def IsCompleteRPartite {V : Type*} (G : SimpleGraph V) (r : ℕ) : Prop :=
  ∃ parts : Fin r → Finset V,
    (∀ v, ∃ i, v ∈ parts i) ∧
    (∀ i j, i ≠ j → Disjoint (parts i) (parts j)) ∧
    (∀ u v, G.Adj u v ↔ ∃ i j, i ≠ j ∧ u ∈ parts i ∧ v ∈ parts j)

/-- The balanced complete `r`-partite graph, represented by residue classes on `Fin n`. -/
@[book_ref "dm-e-def-turan-graph"]
abbrev TuranGraph (n r : ℕ) : SimpleGraph (Fin n) := SimpleGraph.turanGraph n r

abbrev TuranNumber (n r : ℕ) : ℕ := SimpleGraph.turanNumber n r

def TuranPart (n r : ℕ) (i : Fin r) : Finset (Fin n) :=
  Finset.univ.filter fun v => v.val % r = i.val

theorem turanGraph_isCompleteRPartite (n r : ℕ) (hr : 0 < r) :
    IsCompleteRPartite (TuranGraph n r) r := by
  refine ⟨TuranPart n r, ?_, ?_, ?_⟩
  · intro v
    refine ⟨⟨v.val % r, Nat.mod_lt _ hr⟩, ?_⟩
    simp [TuranPart]
  · intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp [TuranPart] at hvi hvj
    apply hij
    apply Fin.ext
    omega
  · intro u v
    change (u.val % r ≠ v.val % r) ↔ _
    constructor
    · intro huv
      refine ⟨⟨u.val % r, Nat.mod_lt _ hr⟩, ⟨v.val % r, Nat.mod_lt _ hr⟩, ?_, ?_, ?_⟩
      · intro h
        apply huv
        exact congrArg Fin.val h
      · simp [TuranPart]
      · simp [TuranPart]
    · rintro ⟨i, j, hij, hi, hj⟩ heq
      apply hij
      apply Fin.ext
      simp [TuranPart] at hi hj
      omega

/-- Turán's theorem: the balanced `r`-partite graph maximizes edges among `K_(r+1)`-free graphs. -/
@[book_ref "dm-e-thm-turan"]
theorem turan_theorem (n r : ℕ) (hr : 0 < r) :
    (∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.CliqueFree (r + 1) →
      #G.edgeFinset ≤ TuranNumber n r) ∧
    (∃ G : SimpleGraph (Fin n), ∃ _ : DecidableRel G.Adj,
      G = TuranGraph n r ∧ G.CliqueFree (r + 1) ∧
      #G.edgeFinset = TuranNumber n r) ∧
    TuranNumber n r =
      (n ^ 2 - (n % r) ^ 2) * (r - 1) / (2 * r) + (n % r).choose 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro G inst hG
    simpa [TuranNumber] using (SimpleGraph.CliqueFree.card_edgeFinset_le hG)
  · refine ⟨TuranGraph n r, inferInstance, rfl, SimpleGraph.turanGraph_cliqueFree hr, rfl⟩
  · change SimpleGraph.turanNumber n r = _
    exact SimpleGraph.turanNumber_eq

/-- The balanced three-partite construction on seven vertices has part sizes `3, 2, 2` and sixteen
edges, and contains no four-clique. -/
@[book_ref "dm-e-ex-turan-example"]
theorem turan_example_3_7 :
    7 = 2 * 3 + 1 ∧ IsCompleteRPartite (TuranGraph 7 3) 3 ∧
      (TuranPart 7 3 0).card = 3 ∧ (TuranPart 7 3 1).card = 2 ∧
      (TuranPart 7 3 2).card = 2 ∧ (TuranGraph 7 3).CliqueFree 4 ∧
      TuranNumber 7 3 = 16 := by
  refine ⟨by norm_num, turanGraph_isCompleteRPartite 7 3 (by norm_num), ?_, ?_, ?_,
    SimpleGraph.turanGraph_cliqueFree (by norm_num), ?_⟩
  · decide
  · decide
  · decide
  · change SimpleGraph.turanNumber 7 3 = 16
    rw [SimpleGraph.turanNumber_eq]
    norm_num

/-- The concrete Mantel exercise at order seventeen. -/
@[book_ref "dm-e-exer-mantel"]
theorem mantel_order_seventeen :
    extremalNumber 17 (⊤ : SimpleGraph (Fin 3)) = 72 ∧
      ∃ G : SimpleGraph (Fin 17), ∃ _ : DecidableRel G.Adj,
        G = TuranGraph 17 2 ∧ G.CliqueFree 3 ∧ #G.edgeFinset = 72 ∧
        (TuranPart 17 2 0).card = 9 ∧ (TuranPart 17 2 1).card = 8 ∧
        ∀ v : Fin 17, G.degree v = if v.val % 2 = 0 then 8 else 9 := by
  constructor
  · simpa using mantel 17
  · refine ⟨TuranGraph 17 2, inferInstance, rfl, SimpleGraph.turanGraph_cliqueFree (by norm_num),
      ?_, ?_, ?_, ?_⟩
    · change SimpleGraph.turanNumber 17 2 = 72
      rw [SimpleGraph.turanNumber_two]
      norm_num
    · decide
    · decide
    · intro v
      fin_cases v <;> decide

/-- The Turán number for forbidding a four-clique on ten vertices. -/
@[book_ref "dm-e-exer-turan"]
theorem turan_number_ten_four :
    extremalNumber 10 (⊤ : SimpleGraph (Fin 4)) = 33 ∧
      ∃ G : SimpleGraph (Fin 10), ∃ _ : DecidableRel G.Adj,
        G = TuranGraph 10 3 ∧ IsCompleteRPartite G 3 ∧ G.CliqueFree 4 ∧
        #G.edgeFinset = 33 ∧ (TuranPart 10 3 0).card = 4 ∧
        (TuranPart 10 3 1).card = 3 ∧ (TuranPart 10 3 2).card = 3 ∧
        4 * 3 + 4 * 3 + 3 * 3 = 33 := by
  constructor
  · rw [extremalNumber, SimpleGraph.extremalNumber_top]
    change SimpleGraph.turanNumber 10 3 = 33
    rw [SimpleGraph.turanNumber_eq]
    norm_num
  · refine ⟨TuranGraph 10 3, inferInstance, rfl,
      turanGraph_isCompleteRPartite 10 3 (by norm_num),
      SimpleGraph.turanGraph_cliqueFree (by norm_num), ?_, ?_, ?_, ?_, by norm_num⟩
    · change SimpleGraph.turanNumber 10 3 = 33
      rw [SimpleGraph.turanNumber_eq]
      norm_num
    · decide
    · decide
    · decide

def RamseyProperty (s t N : ℕ) : Prop :=
  ∀ coloring : Sym2 (Fin N) → Bool,
    (∃ S : Finset (Fin N), S.card = s ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → coloring (s(u, v)) = true) ∨
    (∃ T : Finset (Fin N), T.card = t ∧
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → coloring (s(u, v)) = false)

/-- `N` is the graph Ramsey number `R(s,t)` exactly when every red-blue coloring works at `N`,
and no smaller positive order does. -/
@[book_ref "dm-e-def-ramsey"]
def IsRamseyNumber (s t N : ℕ) : Prop :=
  0 < s ∧ 0 < t ∧ 0 < N ∧ RamseyProperty s t N ∧
    ∀ M, 0 < M → RamseyProperty s t M → N ≤ M

/-- A large monochromatic neighborhood contains a monochromatic triangle. -/
private theorem monochromatic_three_of_neighbors
    (c : Sym2 (Fin 6) → Bool) (p : Fin 6) (A : Finset (Fin 6))
    (color : Bool) (hcard : 3 ≤ A.card) (hp : p ∉ A)
    (hcolor : ∀ x ∈ A, c (s(p, x)) = color) :
    (∃ T : Finset (Fin 6), T.card = 3 ∧
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → c (s(u, v)) = true) ∨
    (∃ T : Finset (Fin 6), T.card = 3 ∧
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → c (s(u, v)) = false) := by
  classical
  obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq hcard
  by_cases hedge : ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ c (s(u, v)) = color
  · obtain ⟨u, hu, v, hv, huv, hc⟩ := hedge
    have hpu : p ≠ u := by
      intro h
      apply hp
      rw [h]
      exact hSA hu
    have hpv : p ≠ v := by
      intro h
      apply hp
      rw [h]
      exact hSA hv
    have hpn : p ∉ insert u ({v} : Finset (Fin 6)) := by
      simp [hpu, hpv]
    have hun : u ∉ ({v} : Finset (Fin 6)) := by simp [huv]
    let T : Finset (Fin 6) := insert p (insert u {v})
    have hTcard : T.card = 3 := by
      change Finset.card (insert p (insert u ({v} : Finset (Fin 6)))) = 3
      rw [Finset.card_insert_of_notMem hpn, Finset.card_insert_of_notMem hun]
      simp
    have hpuColor : c (s(p, u)) = color := hcolor u (hSA hu)
    have hpvColor : c (s(p, v)) = color := hcolor v (hSA hv)
    have hTcolor : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c (s(x, y)) = color := by
      intro x hx y hy hxy
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl <;> simp_all [Sym2.eq_swap]
    cases color with
    | false => exact Or.inr ⟨T, hTcard, by simpa using hTcolor⟩
    | true => exact Or.inl ⟨T, hTcard, by simpa using hTcolor⟩
  · have hSnot : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → c (s(u, v)) ≠ color := by
      intro u hu v hv huv hEq
      exact hedge ⟨u, hu, v, hv, huv, hEq⟩
    cases color with
    | false =>
        refine Or.inl ⟨S, hScard, ?_⟩
        intro u hu v hv huv
        have hne := hSnot u hu v hv huv
        cases hc : c (s(u, v)) <;> simp_all
    | true =>
        refine Or.inr ⟨S, hScard, ?_⟩
        intro u hu v hv huv
        have hne := hSnot u hu v hv huv
        cases hc : c (s(u, v)) <;> simp_all

/-- Every red-blue coloring of `K₆` contains a monochromatic triangle. -/
private theorem ramseyProperty_3_3_6 : RamseyProperty 3 3 6 := by
  classical
  intro c
  let p : Fin 6 := 0
  let A : Finset (Fin 6) := Finset.univ.erase p
  let R : Finset (Fin 6) := A.filter (fun x => c (s(p, x)) = true)
  let B : Finset (Fin 6) := A.filter (fun x => c (s(p, x)) ≠ true)
  have hpart : R.card + B.card = 5 := by
    have h := Finset.card_filter_add_card_filter_not (s := A)
      (p := fun x => c (s(p, x)) = true)
    simpa [R, B, A, p] using h
  have hlarge : 3 ≤ R.card ∨ 3 ≤ B.card := by omega
  have hpR : p ∉ R := by simp [R, A, p]
  have hpB : p ∉ B := by simp [B, A, p]
  have hRcolor : ∀ x ∈ R, c (s(p, x)) = true := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hBcolor : ∀ x ∈ B, c (s(p, x)) = false := by
    intro x hx
    have hn := (Finset.mem_filter.mp hx).2
    cases hc : c (s(p, x)) <;> simp_all
  rcases hlarge with hR | hB
  · exact monochromatic_three_of_neighbors c p R true hR hpR hRcolor
  · exact monochromatic_three_of_neighbors c p B false hB hpB hBcolor

/-- Restrict a Ramsey coloring to a finite subset, reindex it by `Fin k`,
and transfer the resulting monochromatic set back to the ambient vertices. -/
private theorem ramseyProperty_on_finset {s t k N : ℕ}
    (h : RamseyProperty s t k) (S : Finset (Fin N)) (hcard : S.card = k)
    (coloring : Sym2 (Fin N) → Bool) :
    (∃ T : Finset (Fin N), T ⊆ S ∧ T.card = s ∧
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → coloring (s(u, v)) = true) ∨
    (∃ T : Finset (Fin N), T ⊆ S ∧ T.card = t ∧
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → coloring (s(u, v)) = false) := by
  classical
  let e : S ≃ Fin k := S.equivFinOfCardEq hcard
  let fVal : Fin k → Fin N := fun i => ((Equiv.symm e) i).val
  have hfVal : Function.Injective fVal := by
    intro i j hij
    apply (Equiv.symm e).injective
    exact Subtype.ext hij
  let f : Fin k ↪ Fin N := ⟨fVal, hfVal⟩
  let c : Sym2 (Fin k) → Bool := fun edge => coloring (Sym2.map f edge)
  rcases h c with hred | hblue
  · rcases hred with ⟨T, hTcard, hTmono⟩
    let U : Finset (Fin N) := T.map f
    left
    refine ⟨U, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
      exact ((Equiv.symm e) i).property
    · simpa [U] using hTcard
    · intro u hu v hv huv
      rcases Finset.mem_map.mp hu with ⟨i, hi, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨j, hj, rfl⟩
      have hij : i ≠ j := by
        intro heq
        apply huv
        exact congrArg f heq
      simpa [c] using hTmono i hi j hj hij
  · rcases hblue with ⟨T, hTcard, hTmono⟩
    let U : Finset (Fin N) := T.map f
    right
    refine ⟨U, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, hi, rfl⟩
      exact ((Equiv.symm e) i).property
    · simpa [U] using hTcard
    · intro u hu v hv huv
      rcases Finset.mem_map.mp hu with ⟨i, hi, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨j, hj, rfl⟩
      have hij : i ≠ j := by
        intro heq
        apply huv
        exact congrArg f heq
      simpa [c] using hTmono i hi j hj hij

/-- The Ramsey property obeys the pivot-neighborhood recurrence. -/
private theorem ramseyProperty_step {s t a b : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (ha : 0 < a) (hb : 0 < b)
    (hA : RamseyProperty (s - 1) t a) (hB : RamseyProperty s (t - 1) b) :
    RamseyProperty s t (a + b) := by
  classical
  intro coloring
  let p : Fin (a + b) := ⟨0, by omega⟩
  let rest : Finset (Fin (a + b)) := Finset.univ.erase p
  let red : Finset (Fin (a + b)) := rest.filter (fun x => coloring (s(p, x)) = true)
  let blue : Finset (Fin (a + b)) := rest.filter (fun x => coloring (s(p, x)) ≠ true)
  have hpart : red.card + blue.card = a + b - 1 := by
    calc
      red.card + blue.card = rest.card := by
        have h := Finset.card_filter_add_card_filter_not (s := rest)
          (p := fun x => coloring (s(p, x)) = true)
        simpa [red, blue] using h
      _ = a + b - 1 := by simp [rest, p]
  have hpRest : p ∉ rest := by simp [rest]
  have hpRed : p ∉ red := by
    intro h
    exact hpRest (Finset.mem_filter.mp h).1
  have hpBlue : p ∉ blue := by
    intro h
    exact hpRest (Finset.mem_filter.mp h).1
  have hRedColor : ∀ x ∈ red, coloring (s(p, x)) = true := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hBlueColor : ∀ x ∈ blue, coloring (s(p, x)) = false := by
    intro x hx
    have hn := (Finset.mem_filter.mp hx).2
    cases hc : coloring (s(p, x)) <;> simp_all
  have hlarge : a ≤ red.card ∨ b ≤ blue.card := by omega
  rcases hlarge with hred | hblue
  · obtain ⟨S, hSR, hScard⟩ := Finset.exists_subset_card_eq hred
    rcases ramseyProperty_on_finset hA S hScard coloring with hmonoRed | hmonoBlue
    · rcases hmonoRed with ⟨T, hTS, hTcard, hTmono⟩
      have hTneighbor : ∀ x ∈ T, coloring (s(p, x)) = true := by
        intro x hx
        exact hRedColor x (hSR (hTS hx))
      have hpT : p ∉ T := by
        intro hp
        apply hpRest
        exact (Finset.mem_filter.mp (hSR (hTS hp))).1
      have hTcard' : (insert p T).card = s := by
        rw [Finset.card_insert_of_notMem hpT, hTcard]
        omega
      left
      refine ⟨insert p T, hTcard', ?_⟩
      intro u hu v hv huv
      simp only [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu
      · rcases hv with rfl | hv
        · exact (huv rfl).elim
        · exact hTneighbor v hv
      · rcases hv with rfl | hv
        · simpa [Sym2.eq_swap] using hTneighbor u hu
        · exact hTmono u hu v hv huv
    · rcases hmonoBlue with ⟨T, hTS, hTcard, hTmono⟩
      right
      exact ⟨T, hTcard, hTmono⟩
  · obtain ⟨S, hSB, hScard⟩ := Finset.exists_subset_card_eq hblue
    rcases ramseyProperty_on_finset hB S hScard coloring with hmonoRed | hmonoBlue
    · rcases hmonoRed with ⟨T, hTS, hTcard, hTmono⟩
      left
      exact ⟨T, hTcard, hTmono⟩
    · rcases hmonoBlue with ⟨T, hTS, hTcard, hTmono⟩
      have hTneighbor : ∀ x ∈ T, coloring (s(p, x)) = false := by
        intro x hx
        exact hBlueColor x (hSB (hTS hx))
      have hpT : p ∉ T := by
        intro hp
        apply hpRest
        exact (Finset.mem_filter.mp (hSB (hTS hp))).1
      have hTcard' : (insert p T).card = t := by
        rw [Finset.card_insert_of_notMem hpT, hTcard]
        omega
      right
      refine ⟨insert p T, hTcard', ?_⟩
      intro u hu v hv huv
      simp only [Finset.mem_insert] at hu hv
      rcases hu with rfl | hu
      · rcases hv with rfl | hv
        · exact (huv rfl).elim
        · exact hTneighbor v hv
      · rcases hv with rfl | hv
        · simpa [Sym2.eq_swap] using hTneighbor u hu
        · exact hTmono u hu v hv huv

/-- Ramsey's theorem for two colors: a finite Ramsey threshold exists for every positive pair. -/
private theorem ramseyProperty_exists (s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    ∃ N, 0 < N ∧ RamseyProperty s t N := by
  suffices h : ∀ n, ∀ s t, s + t = n → 0 < s → 0 < t →
      ∃ N, 0 < N ∧ RamseyProperty s t N by
    exact h (s + t) s t rfl hs ht
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro s t hst hs ht
      by_cases hs1 : s = 1
      · subst s
        refine ⟨1, by omega, ?_⟩
        intro coloring
        left
        refine ⟨{0}, by simp, ?_⟩
        intro u hu v hv huv
        simp at hu hv
        subst u
        subst v
        exact (huv rfl).elim
      · by_cases ht1 : t = 1
        · subst t
          refine ⟨1, by omega, ?_⟩
          intro coloring
          right
          refine ⟨{0}, by simp, ?_⟩
          intro u hu v hv huv
          simp at hu hv
          subst u
          subst v
          exact (huv rfl).elim
        · have hs2 : 2 ≤ s := by omega
          have ht2 : 2 ≤ t := by omega
          obtain ⟨a, ha, hA⟩ := ih ((s - 1) + t) (by omega) (s - 1) t rfl (by omega) ht
          obtain ⟨b, hb, hB⟩ := ih (s + (t - 1)) (by omega) s (t - 1) rfl hs (by omega)
          refine ⟨a + b, by omega, ?_⟩
          exact ramseyProperty_step hs2 ht2 ha hb hA hB

/-- The least positive Ramsey order exists whenever both target clique sizes are positive. -/
private theorem isRamseyNumber_exists (s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    ∃ N, IsRamseyNumber s t N := by
  classical
  obtain ⟨N, hN, hP⟩ := ramseyProperty_exists s t hs ht
  let H : ∃ n : ℕ, 0 < n ∧ RamseyProperty s t n := ⟨N, hN, hP⟩
  let R := Nat.find H
  have hR : 0 < R ∧ RamseyProperty s t R := by
    simpa [R] using Nat.find_spec H
  refine ⟨R, hs, ht, hR.1, hR.2, ?_⟩
  intro M hM hPM
  exact Nat.find_min' H ⟨hM, hPM⟩

private theorem isRamseyNumber_one_left (t : ℕ) (ht : 0 < t) :
    IsRamseyNumber 1 t 1 := by
  refine ⟨by omega, ht, by omega, ?_, ?_⟩
  · intro coloring
    left
    refine ⟨{0}, by simp, ?_⟩
    intro u hu v hv huv
    simp at hu hv
    subst u
    subst v
    exact (huv rfl).elim
  · intro M hM hP
    omega

private theorem isRamseyNumber_one_right (s : ℕ) (hs : 0 < s) :
    IsRamseyNumber s 1 1 := by
  refine ⟨hs, by omega, by omega, ?_, ?_⟩
  · intro coloring
    right
    refine ⟨{0}, by simp, ?_⟩
    intro u hu v hv huv
    simp at hu hv
    subst u
    subst v
    exact (huv rfl).elim
  · intro M hM hP
    omega

private theorem isRamseyNumber_two_left (t : ℕ) (ht : 2 ≤ t) :
    IsRamseyNumber 2 t t := by
  have htpos : 0 < t := by omega
  refine ⟨by omega, htpos, htpos, ?_, ?_⟩
  · intro coloring
    by_cases hred : ∃ u v : Fin t, u ≠ v ∧ coloring (s(u, v)) = true
    · obtain ⟨u, v, huv, hc⟩ := hred
      left
      refine ⟨{u, v}, ?_, ?_⟩
      · simp [huv]
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [Sym2.eq_swap]
    · right
      refine ⟨Finset.univ, by simp, ?_⟩
      intro u hu v hv huv
      have hne : coloring (s(u, v)) ≠ true := by
        intro hc
        exact hred ⟨u, v, huv, hc⟩
      cases hc : coloring (s(u, v)) <;> simp_all
  · intro M hM hP
    by_contra hnot
    have hMt : M < t := by omega
    let coloring : Sym2 (Fin M) → Bool := fun _ => false
    rcases hP coloring with hred | hblue
    · obtain ⟨S, hScard, hSmono⟩ := hred
      obtain ⟨u, v, huv, hS⟩ := Finset.card_eq_two.mp hScard
      have hu : u ∈ S := by rw [hS]; simp
      have hv : v ∈ S := by rw [hS]; simp
      have hfalse : false = true := by simpa [coloring] using hSmono u hu v hv huv
      cases hfalse
    · obtain ⟨S, hScard, hSmono⟩ := hblue
      have hSle : S.card ≤ M := by
        calc
          S.card ≤ Fintype.card (Fin M) := Finset.card_le_univ S
          _ = M := by simp
      omega

private theorem isRamseyNumber_recurrence_bound {s t a b : ℕ}
    (hs : 2 ≤ s) (ht : 2 ≤ t)
    (ha : IsRamseyNumber (s - 1) t a) (hb : IsRamseyNumber s (t - 1) b) :
    ∃ c, IsRamseyNumber s t c ∧ c ≤ a + b := by
  have hspos : 0 < s := by omega
  have htpos : 0 < t := by omega
  obtain ⟨c, hc⟩ := isRamseyNumber_exists s t hspos htpos
  have hstep : RamseyProperty s t (a + b) :=
    ramseyProperty_step hs ht ha.2.2.1 hb.2.2.1 ha.2.2.2.1 hb.2.2.2.1
  have haPos : 0 < a := ha.2.2.1
  have hbPos : 0 < b := hb.2.2.1
  have habpos : 0 < a + b := by omega
  have hbound : c ≤ a + b := hc.2.2.2.2 (a + b) habpos hstep
  exact ⟨c, hc, hbound⟩

/-- Ramsey numbers are finite, have the stated boundary values, and satisfy the recurrence. -/
@[book_ref "dm-e-thm-ramsey-rec"]
theorem dm_e_thm_ramsey_rec :
    (∀ s t, 0 < s → 0 < t → ∃ N, IsRamseyNumber s t N) ∧
    (∀ t, 0 < t → IsRamseyNumber 1 t 1) ∧
    (∀ s, 0 < s → IsRamseyNumber s 1 1) ∧
    (∀ t, 2 ≤ t → IsRamseyNumber 2 t t) ∧
    (∀ s t, 2 ≤ s → 2 ≤ t →
      ∀ a b, IsRamseyNumber (s - 1) t a → IsRamseyNumber s (t - 1) b →
        ∃ c, IsRamseyNumber s t c ∧ c ≤ a + b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s t hs ht
    exact isRamseyNumber_exists s t hs ht
  · intro t ht
    exact isRamseyNumber_one_left t ht
  · intro s hs
    exact isRamseyNumber_one_right s hs
  · intro t ht
    exact isRamseyNumber_two_left t ht
  · intro s t hs ht a b ha hb
    exact isRamseyNumber_recurrence_bound hs ht ha hb

/-- Potential edges induced by a finite vertex set, represented by the complete graph on its subtype. -/
private def kCliquePattern {n : ℕ} (S : Finset (Fin n)) :
    Finset (DiscreteMathematics.RandomGraphs.PotentialEdge n) := by
  classical
  let f : S ↪ Fin n := ⟨fun x => x.val, fun x y h => Subtype.ext h⟩
  let g : {e : Sym2 S // e ∈ (⊤ : SimpleGraph S).edgeFinset} ↪
      DiscreteMathematics.RandomGraphs.PotentialEdge n :=
    ⟨fun e => ⟨Sym2.map f e.val, by
      have hnot : ¬e.val.IsDiag :=
        (⊤ : SimpleGraph S).not_isDiag_of_mem_edgeFinset e.property
      exact fun hdiag => hnot ((Sym2.isDiag_map f.injective).mp hdiag)⟩,
     by
      intro e e' h
      apply Subtype.ext
      apply Sym2.map.injective f.injective
      exact congrArg Subtype.val h⟩
  exact ((⊤ : SimpleGraph S).edgeFinset.attach).map g

private theorem kCliquePattern_card {n : ℕ} (S : Finset (Fin n)) :
    (kCliquePattern S).card = Nat.choose S.card 2 := by
  classical
  calc
    (kCliquePattern S).card = ((⊤ : SimpleGraph S).edgeFinset).card := by
      simp [kCliquePattern]
    _ = Nat.choose (Fintype.card S) 2 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two
    _ = Nat.choose S.card 2 := by simp

private def kCliquePatterns (n k : ℕ) :
    Finset (Finset (DiscreteMathematics.RandomGraphs.PotentialEdge n)) :=
  (Finset.univ.powersetCard k).image kCliquePattern

private theorem kCliquePatterns_card_le (n k : ℕ) :
    (kCliquePatterns n k).card ≤ Nat.choose n k := by
  classical
  calc
    (kCliquePatterns n k).card ≤ (Finset.univ.powersetCard k).card := Finset.card_image_le
    _ = Nat.choose n k := by simp

private theorem kCliquePatterns_pattern_card {n k : ℕ}
    {F : Finset (DiscreteMathematics.RandomGraphs.PotentialEdge n)}
    (hF : F ∈ kCliquePatterns n k) : F.card = Nat.choose k 2 := by
  classical
  rcases Finset.mem_image.mp hF with ⟨S, hS, rfl⟩
  have hScard : S.card = k := by simpa using (Finset.mem_powersetCard.mp hS).2
  simpa [hScard] using kCliquePattern_card S

private def kCliqueRedCount {n k : ℕ}
    (config : Finset (DiscreteMathematics.RandomGraphs.PotentialEdge n)) : ℕ :=
  (kCliquePatterns n k).filter (fun F => F ⊆ config) |>.card

private def kCliqueBlueCount {n k : ℕ}
    (config : Finset (DiscreteMathematics.RandomGraphs.PotentialEdge n)) : ℕ :=
  (kCliquePatterns n k).filter (fun F => Disjoint F config) |>.card

private def kCliqueBadCount {n k : ℕ}
    (config : Finset (DiscreteMathematics.RandomGraphs.PotentialEdge n)) : ℕ :=
  kCliqueRedCount (n := n) (k := k) config + kCliqueBlueCount (n := n) (k := k) config

private theorem kCliqueBlueCount_eq_red_compl {n k : ℕ}
    (config : Finset (DiscreteMathematics.RandomGraphs.PotentialEdge n)) :
    kCliqueBlueCount (n := n) (k := k) config =
      kCliqueRedCount (n := n) (k := k) configᶜ := by
  classical
  unfold kCliqueBlueCount kCliqueRedCount
  congr 1
  ext F
  simp [Finset.disjoint_left, Finset.subset_iff]

set_option maxHeartbeats 500000 in
private theorem fairGraph_expectation_compl (n : ℕ)
    (stat : Finset (DiscreteMathematics.RandomGraphs.PotentialEdge n) → ℝ) :
    DiscreteMathematics.ProbabilisticCombinatorics.FiniteProbabilitySpace.expectation
      (DiscreteMathematics.RandomGraphs.GnpEdgeSpace n (1 / 2 : ℝ) (by norm_num) (by norm_num))
      (fun S => stat Sᶜ) =
    DiscreteMathematics.ProbabilisticCombinatorics.FiniteProbabilitySpace.expectation
      (DiscreteMathematics.RandomGraphs.GnpEdgeSpace n (1 / 2 : ℝ) (by norm_num) (by norm_num)) stat := by
  classical
  let P := DiscreteMathematics.RandomGraphs.GnpEdgeSpace n (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hweight (S : Finset (DiscreteMathematics.RandomGraphs.PotentialEdge n)) :
      P.weight S = P.weight Sᶜ := by
    change DiscreteMathematics.RandomGraphs.configMass (1 / 2 : ℝ) (1 - 1 / 2) S =
      DiscreteMathematics.RandomGraphs.configMass (1 / 2 : ℝ) (1 - 1 / 2) Sᶜ
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]
    rw [DiscreteMathematics.RandomGraphs.configMass_fair,
      DiscreteMathematics.RandomGraphs.configMass_fair]
  unfold DiscreteMathematics.ProbabilisticCombinatorics.FiniteProbabilitySpace.expectation
  refine Finset.sum_bij (s := Finset.univ) (t := Finset.univ)
    (f := fun S => P.weight S * stat Sᶜ)
    (g := fun S => P.weight S * stat S)
    (fun S _ => Sᶜ) ?_ ?_ ?_ ?_
  · intro S hS
    simp
  · intro S hS T hT hST
    calc
      S = (Sᶜ)ᶜ := by simp
      _ = (Tᶜ)ᶜ := by rw [hST]
      _ = T := by simp
  · intro T hT
    exact ⟨Tᶜ, by simp, by simp⟩
  · intro S hS
    rw [hweight S]

set_option maxHeartbeats 500000 in
private theorem kCliqueBadCount_expectation (n k : ℕ) :
    DiscreteMathematics.ProbabilisticCombinatorics.FiniteProbabilitySpace.expectation
      (DiscreteMathematics.RandomGraphs.GnpEdgeSpace n (1 / 2 : ℝ) (by norm_num) (by norm_num))
      (fun S => (kCliqueBadCount (n := n) (k := k) S : ℝ)) =
    2 * ((kCliquePatterns n k).card : ℝ) * (1 / 2 : ℝ) ^ Nat.choose k 2 := by
  classical
  let P := DiscreteMathematics.RandomGraphs.GnpEdgeSpace n (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hcard : ∀ F ∈ kCliquePatterns n k, F.card = Nat.choose k 2 := by
    intro F hF
    exact kCliquePatterns_pattern_card hF
  have hred := DiscreteMathematics.RandomGraphs.Gnp_pattern_family_expectation
    n (1 / 2 : ℝ) (by norm_num) (by norm_num) (kCliquePatterns n k) (Nat.choose k 2) hcard
  have hblue :
      DiscreteMathematics.ProbabilisticCombinatorics.FiniteProbabilitySpace.expectation P
        (fun S => (kCliqueBlueCount (n := n) (k := k) S : ℝ)) =
      DiscreteMathematics.ProbabilisticCombinatorics.FiniteProbabilitySpace.expectation P
        (fun S => (kCliqueRedCount (n := n) (k := k) S : ℝ)) := by
    calc
      _ = DiscreteMathematics.ProbabilisticCombinatorics.FiniteProbabilitySpace.expectation P
          (fun S => (kCliqueRedCount (n := n) (k := k) Sᶜ : ℝ)) := by
        congr 1
        funext S
        exact_mod_cast kCliqueBlueCount_eq_red_compl (n := n) (k := k) S
      _ = _ := by
        simpa [P] using fairGraph_expectation_compl n
          (fun S => (kCliqueRedCount (n := n) (k := k) S : ℝ))
  have hredP :
      DiscreteMathematics.ProbabilisticCombinatorics.FiniteProbabilitySpace.expectation P
        (fun S => (kCliqueRedCount (n := n) (k := k) S : ℝ)) =
      ((kCliquePatterns n k).card : ℝ) * (1 / 2 : ℝ) ^ Nat.choose k 2 := by
    simpa [P, kCliqueRedCount] using hred
  have hcast :
      (fun S => (kCliqueBadCount (n := n) (k := k) S : ℝ)) =
      (fun S => (kCliqueRedCount (n := n) (k := k) S : ℝ) +
        (kCliqueBlueCount (n := n) (k := k) S : ℝ)) := by
    funext S
    simp [kCliqueBadCount]
  rw [hcast, DiscreteMathematics.ProbabilisticCombinatorics.FiniteProbabilitySpace.expectation_add,
    hblue, hredP]
  ring

private theorem half_triangular_exponent (k : ℕ) (hk : 1 ≤ k) :
    (((k - 1 : ℕ) : ℝ) / 2) * (k : ℝ) = (Nat.choose k 2 : ℝ) := by
  have hdvd : 2 ∣ k * (k - 1) := by
    by_cases heven : k % 2 = 0
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero heven) (k - 1)
    · have hodd : k % 2 = 1 := by omega
      have hpred : (k - 1) % 2 = 0 := by omega
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hpred) k
  have hchoose : 2 * Nat.choose k 2 = k * (k - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' hdvd
  have hcast : (2 : ℝ) * (Nat.choose k 2 : ℝ) =
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hchoose
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    simp
  rw [hsub]
  nlinarith [hcast]

private theorem diagonal_rpow_power (k : ℕ) (hk : 1 ≤ k) :
    (Real.rpow 2 (((k - 1 : ℕ) : ℝ) / 2)) ^ k = 2 ^ Nat.choose k 2 := by
  calc
    (Real.rpow 2 (((k - 1 : ℕ) : ℝ) / 2)) ^ k =
        Real.rpow (Real.rpow 2 (((k - 1 : ℕ) : ℝ) / 2)) (k : ℝ) :=
      (Real.rpow_natCast _ _).symm
    _ = Real.rpow 2 ((((k - 1 : ℕ) : ℝ) / 2) * (k : ℝ)) :=
      (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
    _ = 2 ^ Nat.choose k 2 := by
      rw [half_triangular_exponent k hk]
      exact Real.rpow_natCast 2 (Nat.choose k 2)

private theorem factorial_ge_six {k : ℕ} (hk : 3 ≤ k) : 6 ≤ Nat.factorial k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h3 : k = 3
    · subst k
      norm_num
    · have h4 : 4 ≤ k := by omega
      have hprev : 6 ≤ Nat.factorial (k - 1) := ih (k - 1) (by omega) (by omega)
      rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
      calc
        6 ≤ Nat.factorial (k - 1) := hprev
        _ = 1 * Nat.factorial (k - 1) := by simp
        _ ≤ (k - 1 + 1) * Nat.factorial (k - 1) :=
          Nat.mul_le_mul_right _ (by omega)

private theorem kCliqueBadCount_expectation_lt_one {k : ℕ} (hk : 3 ≤ k) :
    DiscreteMathematics.ProbabilisticCombinatorics.FiniteProbabilitySpace.expectation
      (DiscreteMathematics.RandomGraphs.GnpEdgeSpace
        (Nat.floor (Real.rpow 2 (((k - 1 : ℕ) : ℝ) / 2)))
        (1 / 2 : ℝ) (by norm_num) (by norm_num))
      (fun S => (kCliqueBadCount
        (n := Nat.floor (Real.rpow 2 (((k - 1 : ℕ) : ℝ) / 2))) (k := k) S : ℝ)) < 1 := by
  let n := Nat.floor (Real.rpow 2 (((k - 1 : ℕ) : ℝ) / 2))
  let E := Nat.choose k 2
  have hfloor : (n : ℝ) ≤ Real.rpow 2 (((k - 1 : ℕ) : ℝ) / 2) := by
    exact Nat.floor_le (Real.rpow_nonneg (by norm_num) _)
  have hpow : (n : ℝ) ^ k ≤ 2 ^ E := by
    calc
      (n : ℝ) ^ k ≤ (Real.rpow 2 (((k - 1 : ℕ) : ℝ) / 2)) ^ k := by gcongr
      _ = 2 ^ E := diagonal_rpow_power k (by omega)
  have hchoose : (Nat.choose n k : ℝ) ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) :=
    Nat.choose_le_pow_div (α := ℝ) k n
  have hpatterns : ((kCliquePatterns n k).card : ℝ) ≤ (Nat.choose n k : ℝ) := by
    exact_mod_cast kCliquePatterns_card_le n k
  have hfactorial : 6 ≤ (Nat.factorial k : ℝ) := by exact_mod_cast factorial_ge_six hk
  have hfactpos : (0 : ℝ) < (Nat.factorial k : ℝ) := by positivity
  have hfrac : 2 / (Nat.factorial k : ℝ) ≤ 1 / 3 := by
    rw [div_le_iff₀ hfactpos]
    nlinarith [hfactorial]
  have hpatternProb :
      ((kCliquePatterns n k).card : ℝ) * (1 / 2 : ℝ) ^ E ≤
        1 / (Nat.factorial k : ℝ) := by
    calc
      ((kCliquePatterns n k).card : ℝ) * (1 / 2 : ℝ) ^ E ≤
          (Nat.choose n k : ℝ) * (1 / 2 : ℝ) ^ E := by gcongr
      _ ≤ ((n : ℝ) ^ k / (Nat.factorial k : ℝ)) * (1 / 2 : ℝ) ^ E := by gcongr
      _ ≤ (2 ^ E / (Nat.factorial k : ℝ)) * (1 / 2 : ℝ) ^ E := by gcongr
      _ = 1 / (Nat.factorial k : ℝ) := by
        have hmul : (2 : ℝ) ^ E * (1 / 2 : ℝ) ^ E = 1 := by
          rw [← mul_pow]
          norm_num
        calc
          _ = (2 ^ E * (1 / 2 : ℝ) ^ E) / (Nat.factorial k : ℝ) := by ring
          _ = 1 / (Nat.factorial k : ℝ) := by rw [hmul]
  rw [kCliqueBadCount_expectation n k]
  calc
    2 * ((kCliquePatterns n k).card : ℝ) * (1 / 2 : ℝ) ^ E ≤
        2 * (1 / (Nat.factorial k : ℝ)) := by
      simpa [mul_assoc] using
        mul_le_mul_of_nonneg_left hpatternProb (by norm_num : (0 : ℝ) ≤ 2)
    _ = 2 / (Nat.factorial k : ℝ) := by ring
    _ ≤ 1 / 3 := hfrac
    _ < 1 := by norm_num

private def edgeConfigColoring {n : ℕ}
    (config : Finset (DiscreteMathematics.RandomGraphs.PotentialEdge n)) : Sym2 (Fin n) → Bool :=
  fun e => if h : ¬ e.IsDiag then decide ((⟨e, h⟩ : DiscreteMathematics.RandomGraphs.PotentialEdge n) ∈ config) else false

private theorem edgeConfigColoring_true {n : ℕ}
    (config : Finset (DiscreteMathematics.RandomGraphs.PotentialEdge n))
    (e : DiscreteMathematics.RandomGraphs.PotentialEdge n) :
    edgeConfigColoring config e.val = true ↔ e ∈ config := by
  simp [edgeConfigColoring, e.property]

private theorem edgeConfigColoring_false {n : ℕ}
    (config : Finset (DiscreteMathematics.RandomGraphs.PotentialEdge n))
    (e : DiscreteMathematics.RandomGraphs.PotentialEdge n) :
    edgeConfigColoring config e.val = false ↔ e ∉ config := by
  simp [edgeConfigColoring, e.property]

private theorem edgeConfigColoring_map_eq_of_mono {n : ℕ} (V : Finset (Fin n))
    (config : Finset (DiscreteMathematics.RandomGraphs.PotentialEdge n)) (color : Bool)
    (hcolor : ∀ u ∈ V, ∀ v ∈ V, u ≠ v → edgeConfigColoring config (s(u, v)) = color)
    (x : Sym2 V) (hx : ¬ x.IsDiag) :
    edgeConfigColoring config (Sym2.map (fun y : V => y.val) x) = color := by
  revert hx
  refine Sym2.inductionOn x ?_
  intro u v huv
  have huv' : u ≠ v := by
    intro heq
    apply huv
    simp [heq]
  have huvFin : (u : Fin n) ≠ v := by
    intro heq
    exact huv' (Subtype.ext heq)
  simpa using hcolor (u : Fin n) u.property (v : Fin n) v.property huvFin

private theorem kCliquePattern_subset_red {n : ℕ} (V : Finset (Fin n))
    (config : Finset (DiscreteMathematics.RandomGraphs.PotentialEdge n))
    (hcolor : ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
      edgeConfigColoring config (s(u, v)) = true) :
    kCliquePattern V ⊆ config := by
  classical
  intro e he
  unfold kCliquePattern at he
  rcases Finset.mem_map.mp he with ⟨x, hx, hxe⟩
  have hmap := congrArg Subtype.val hxe
  change Sym2.map (fun y : V => y.val) x.val = e.val at hmap
  have hnot : ¬ x.val.IsDiag := (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeFinset x.property
  have hred : edgeConfigColoring config (Sym2.map (fun y : V => y.val) x.val) = true :=
    edgeConfigColoring_map_eq_of_mono V config true hcolor x.val hnot
  rw [hmap] at hred
  exact (edgeConfigColoring_true config e).mp hred

private theorem kCliquePattern_disjoint_blue {n : ℕ} (V : Finset (Fin n))
    (config : Finset (DiscreteMathematics.RandomGraphs.PotentialEdge n))
    (hcolor : ∀ u ∈ V, ∀ v ∈ V, u ≠ v →
      edgeConfigColoring config (s(u, v)) = false) :
    Disjoint (kCliquePattern V) config := by
  classical
  rw [Finset.disjoint_left]
  intro e he heconfig
  unfold kCliquePattern at he
  rcases Finset.mem_map.mp he with ⟨x, hx, hxe⟩
  have hmap := congrArg Subtype.val hxe
  change Sym2.map (fun y : V => y.val) x.val = e.val at hmap
  have hnot : ¬ x.val.IsDiag := (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeFinset x.property
  have hblue : edgeConfigColoring config (Sym2.map (fun y : V => y.val) x.val) = false :=
    edgeConfigColoring_map_eq_of_mono V config false hcolor x.val hnot
  rw [hmap] at hblue
  exact (edgeConfigColoring_false config e).mp hblue heconfig

private theorem kCliquePatterns_mem_of_card {n k : ℕ} (V : Finset (Fin n))
    (hV : V.card = k) : kCliquePattern V ∈ kCliquePatterns n k := by
  classical
  unfold kCliquePatterns
  apply Finset.mem_image.mpr
  refine ⟨V, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ V, hV⟩, rfl⟩

private theorem not_ramseyProperty_at_diagonal_floor {k : ℕ} (hk : 3 ≤ k) :
    ¬ RamseyProperty k k (Nat.floor (Real.rpow 2 (((k - 1 : ℕ) : ℝ) / 2))) := by
  classical
  let n := Nat.floor (Real.rpow 2 (((k - 1 : ℕ) : ℝ) / 2))
  let P := DiscreteMathematics.RandomGraphs.GnpEdgeSpace n
    (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hzero := DiscreteMathematics.ProbabilisticCombinatorics.first_moment_exists_zero
    P (kCliqueBadCount (n := n) (k := k))
      (by simpa [P, n] using kCliqueBadCount_expectation_lt_one hk)
  obtain ⟨config, hconfig⟩ := hzero.2
  have hredzero : kCliqueRedCount (n := n) (k := k) config = 0 := by
    change kCliqueRedCount (n := n) (k := k) config +
      kCliqueBlueCount (n := n) (k := k) config = 0 at hconfig
    omega
  have hbluezero : kCliqueBlueCount (n := n) (k := k) config = 0 := by
    change kCliqueRedCount (n := n) (k := k) config +
      kCliqueBlueCount (n := n) (k := k) config = 0 at hconfig
    omega
  intro hR
  let coloring := edgeConfigColoring config
  rcases hR coloring with hred | hblue
  · obtain ⟨V, hVcard, hVcolor⟩ := hred
    have hmem : kCliquePattern V ∈ kCliquePatterns n k :=
      kCliquePatterns_mem_of_card V hVcard
    have hsub : kCliquePattern V ⊆ config := by
      apply kCliquePattern_subset_red V config
      intro u hu v hv huv
      simpa [coloring] using hVcolor u hu v hv huv
    have hfiltered : kCliquePattern V ∈
        (kCliquePatterns n k).filter (fun F => F ⊆ config) :=
      Finset.mem_filter.mpr ⟨hmem, hsub⟩
    have hpos : 0 < kCliqueRedCount (n := n) (k := k) config :=
      Finset.card_pos.mpr ⟨kCliquePattern V, hfiltered⟩
    omega
  · obtain ⟨V, hVcard, hVcolor⟩ := hblue
    have hmem : kCliquePattern V ∈ kCliquePatterns n k :=
      kCliquePatterns_mem_of_card V hVcard
    have hdisj : Disjoint (kCliquePattern V) config := by
      apply kCliquePattern_disjoint_blue V config
      intro u hu v hv huv
      simpa [coloring] using hVcolor u hu v hv huv
    have hfiltered : kCliquePattern V ∈
        (kCliquePatterns n k).filter (fun F => Disjoint F config) :=
      Finset.mem_filter.mpr ⟨hmem, hdisj⟩
    have hpos : 0 < kCliqueBlueCount (n := n) (k := k) config :=
      Finset.card_pos.mpr ⟨kCliquePattern V, hfiltered⟩
    omega








/-- The red cycle and its blue complement on five vertices have no triangle. -/
private def pentagonColoring : Sym2 (Fin 5) → Bool :=
  fun e => decide (e ∈ (SimpleGraph.cycleGraph 5).edgeSet)

private theorem pentagon_no_mono_triangle :
    ∀ a b d : Fin 5, a ≠ b → a ≠ d → b ≠ d →
      ¬ ((pentagonColoring s(a, b) = true ∧ pentagonColoring s(a, d) = true ∧
          pentagonColoring s(b, d) = true) ∨
        (pentagonColoring s(a, b) = false ∧ pentagonColoring s(a, d) = false ∧
          pentagonColoring s(b, d) = false)) := by
  decide

private theorem not_ramseyProperty_3_3_5 : ¬ RamseyProperty 3 3 5 := by
  classical
  intro h
  rcases h pentagonColoring with hred | hblue
  · obtain ⟨S, hcard, hmono⟩ := hred
    obtain ⟨a, b, d, hab, had, hbd, hS⟩ := Finset.card_eq_three.mp hcard
    have ha : a ∈ S := by rw [hS]; simp
    have hb : b ∈ S := by rw [hS]; simp
    have hd : d ∈ S := by rw [hS]; simp
    apply (pentagon_no_mono_triangle a b d hab had hbd).elim
    exact Or.inl ⟨hmono a ha b hb hab, hmono a ha d hd had, hmono b hb d hd hbd⟩
  · obtain ⟨S, hcard, hmono⟩ := hblue
    obtain ⟨a, b, d, hab, had, hbd, hS⟩ := Finset.card_eq_three.mp hcard
    have ha : a ∈ S := by rw [hS]; simp
    have hb : b ∈ S := by rw [hS]; simp
    have hd : d ∈ S := by rw [hS]; simp
    apply (pentagon_no_mono_triangle a b d hab had hbd).elim
    exact Or.inr ⟨hmono a ha b hb hab, hmono a ha d hd had, hmono b hb d hd hbd⟩

/-- Ramsey property is monotone under enlarging the vertex set. -/
private theorem ramseyProperty_mono {s t m n : ℕ} (hmn : m ≤ n)
    (h : RamseyProperty s t m) : RamseyProperty s t n := by
  classical
  intro coloring
  let e : Fin m ↪ Fin n := Fin.castLEEmb hmn
  let c : Sym2 (Fin m) → Bool := fun edge => coloring (Sym2.map e edge)
  rcases h c with hred | hblue
  · rcases hred with ⟨S, hScard, hSmono⟩
    left
    refine ⟨S.map e, ?_, ?_⟩
    · simpa using hScard
    · intro u hu v hv huv
      rcases Finset.mem_map.mp hu with ⟨u₀, hu₀, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨v₀, hv₀, rfl⟩
      have huv₀ : u₀ ≠ v₀ := by
        intro heq
        apply huv
        rw [heq]
      simpa [c] using hSmono u₀ hu₀ v₀ hv₀ huv₀
  · rcases hblue with ⟨S, hScard, hSmono⟩
    right
    refine ⟨S.map e, ?_, ?_⟩
    · simpa using hScard
    · intro u hu v hv huv
      rcases Finset.mem_map.mp hu with ⟨u₀, hu₀, rfl⟩
      rcases Finset.mem_map.mp hv with ⟨v₀, hv₀, rfl⟩
      have huv₀ : u₀ ≠ v₀ := by
        intro heq
        apply huv
        rw [heq]
      simpa [c] using hSmono u₀ hu₀ v₀ hv₀ huv₀

private theorem ramseyProperty_binomial_bound :
    ∀ s t : ℕ, 0 < s → 0 < t →
      RamseyProperty s t (Nat.choose (s + t - 2) (s - 1)) := by
  have hmain : ∀ m, ∀ s t : ℕ, s + t = m → 0 < s → 0 < t →
      RamseyProperty s t (Nat.choose (s + t - 2) (s - 1)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro s t hst hs ht
      by_cases hs1 : s = 1
      · subst s
        simpa using (isRamseyNumber_one_left t ht).2.2.2.1
      · by_cases ht1 : t = 1
        · subst t
          simpa using (isRamseyNumber_one_right s hs).2.2.2.1
        · have hs2 : 2 ≤ s := by omega
          have ht2 : 2 ≤ t := by omega
          have hA : RamseyProperty (s - 1) t (Nat.choose (s + t - 3) (s - 2)) := by
            have hrec := ih ((s - 1) + t) (by omega) (s - 1) t rfl (by omega) ht
            have hidx₁ : (s - 1) + t - 2 = s + t - 3 := by omega
            have hidx₂ : (s - 1) - 1 = s - 2 := by omega
            simpa only [hidx₁, hidx₂] using hrec
          have hB : RamseyProperty s (t - 1) (Nat.choose (s + t - 3) (s - 1)) := by
            have hrec := ih (s + (t - 1)) (by omega) s (t - 1) rfl hs (by omega)
            have hidx : s + (t - 1) - 2 = s + t - 3 := by omega
            simpa only [hidx] using hrec
          have hpascal : Nat.choose (s + t - 2) (s - 1) =
              Nat.choose (s + t - 3) (s - 2) + Nat.choose (s + t - 3) (s - 1) := by
            calc
              Nat.choose (s + t - 2) (s - 1) =
                  Nat.choose ((s + t - 3) + 1) ((s - 2) + 1) := by
                congr 2 <;> omega
              _ = Nat.choose (s + t - 3) (s - 2) +
                  Nat.choose (s + t - 3) ((s - 2) + 1) := Nat.choose_succ_succ _ _
              _ = Nat.choose (s + t - 3) (s - 2) +
                  Nat.choose (s + t - 3) (s - 1) := by rw [show (s - 2) + 1 = s - 1 by omega]
          rw [hpascal]
          have hapos : 0 < Nat.choose (s + t - 3) (s - 2) := by
            apply Nat.choose_pos
            omega
          have hbpos : 0 < Nat.choose (s + t - 3) (s - 1) := by
            apply Nat.choose_pos
            omega
          exact ramseyProperty_step hs2 ht2 hapos hbpos hA hB
  intro s t hs ht
  exact hmain (s + t) s t rfl hs ht

private theorem isRamseyNumber_binomial_upper {s t N : ℕ}
    (hs : 0 < s) (ht : 0 < t) (hN : IsRamseyNumber s t N) :
    N ≤ Nat.choose (s + t - 2) (s - 1) := by
  have hpos : 0 < Nat.choose (s + t - 2) (s - 1) := by
    apply Nat.choose_pos
    omega
  exact hN.2.2.2.2 _ hpos (ramseyProperty_binomial_bound s t hs ht)

private theorem diagonal_choose_lt_four_pow {k : ℕ} (hk : 2 ≤ k) :
    Nat.choose (2 * k - 2) (k - 1) < 4 ^ (k - 1) := by
  let m := 2 * k - 2
  let j := k - 1
  have hjpos : 0 < j := by omega
  have hjle : j ≤ m := by omega
  have hjmem : j ∈ Finset.range (m + 1) := by simp [j, m]; omega
  have hjne : j ≠ 0 := by omega
  have hzero : 0 ∈ (Finset.range (m + 1)).erase j := by
    apply Finset.mem_erase.mpr
    exact ⟨Ne.symm hjne, by simp⟩
  have hsumErase : 1 ≤ ∑ i ∈ (Finset.range (m + 1)).erase j, Nat.choose m i := by
    calc
      1 = Nat.choose m 0 := by simp
      _ ≤ ∑ i ∈ (Finset.range (m + 1)).erase j, Nat.choose m i :=
        Finset.single_le_sum (fun i hi => Nat.zero_le _) hzero
  have hsumAll : Nat.choose m j + 1 ≤ ∑ i ∈ Finset.range (m + 1), Nat.choose m i := by
    rw [← Finset.sum_erase_add (Finset.range (m + 1)) (fun i => Nat.choose m i) hjmem]
    have h := Nat.add_le_add_left hsumErase (Nat.choose m j)
    simpa [Nat.choose_zero_right, Nat.add_comm] using h
  have hsum := DiscreteMathematics.Combinatorics.sum_choose m
  have hstrict : Nat.choose m j < 2 ^ m := by omega
  have hpow : 2 ^ m = 4 ^ (k - 1) := by
    rw [show m = 2 * (k - 1) by dsimp [m]; omega, pow_mul]
    norm_num
  simpa [m, j, hpow] using hstrict

private theorem isRamseyNumber_lower_diagonal_floor {k N : ℕ}
    (hk : 2 ≤ k) (hN : IsRamseyNumber k k N) :
    Nat.floor (Real.rpow 2 (((k - 1 : ℕ) : ℝ) / 2)) < N := by
  by_cases hk3 : 3 ≤ k
  · by_contra hnot
    have hle : N ≤ Nat.floor (Real.rpow 2 (((k - 1 : ℕ) : ℝ) / 2)) := Nat.le_of_not_gt hnot
    exact not_ramseyProperty_at_diagonal_floor hk3
      (ramseyProperty_mono hle hN.2.2.2.1)
  · have hk2 : k = 2 := by omega
    subst k
    have hleast := isRamseyNumber_two_left 2 (by omega)
    have hNge : 2 ≤ N := hleast.2.2.2.2 N hN.2.2.1 hN.2.2.2.1
    have hqpow : (Real.rpow 2 (1 / 2 : ℝ)) ^ 2 = 2 := by
      have h := diagonal_rpow_power 2 (by omega)
      norm_num at h
      simpa using h
    have hqnonneg : 0 ≤ Real.rpow 2 (1 / 2 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have hqlt : Real.rpow 2 (1 / 2 : ℝ) < 2 := by nlinarith [hqpow, hqnonneg]
    have hfloorlt : Nat.floor (Real.rpow 2 (1 / 2 : ℝ)) < 2 := by
      have hfloor := Nat.floor_le hqnonneg
      exact_mod_cast lt_of_le_of_lt hfloor hqlt
    have hfloorlt' :
        Nat.floor (Real.rpow 2 (((2 - 1 : ℕ) : ℝ) / 2)) < 2 := by
      simpa using hfloorlt
    exact lt_of_lt_of_le hfloorlt' hNge

/-- The exact textbook exponential lower and binomial upper bounds for diagonal Ramsey numbers. -/
@[book_ref "dm-e-thm-ramsey-bounds"]
theorem dm_e_thm_ramsey_bounds :
    ∀ k, 2 ≤ k →
      ∃ N, IsRamseyNumber k k N ∧
        Nat.floor (Real.rpow 2 (((k - 1 : ℕ) : ℝ) / 2)) < N ∧
        N ≤ Nat.choose (2 * k - 2) (k - 1) ∧
        Nat.choose (2 * k - 2) (k - 1) < 4 ^ (k - 1) := by
  intro k hk
  have hkpos : 0 < k := by omega
  obtain ⟨N, hN⟩ := isRamseyNumber_exists k k hkpos hkpos
  have hlow := isRamseyNumber_lower_diagonal_floor hk hN
  have hup := isRamseyNumber_binomial_upper hkpos hkpos hN
  have hindex : k + k - 2 = 2 * k - 2 := by omega
  have hup' : N ≤ Nat.choose (2 * k - 2) (k - 1) := by
    simpa [hindex] using hup
  exact ⟨N, hN, hlow, hup', diagonal_choose_lt_four_pow hk⟩



/-- The exact small Ramsey number: every coloring of `K₆` has a monochromatic triangle,
and the least order with this property is six. -/
@[book_ref "dm-e-thm-r33"]
theorem dm_e_thm_r33 : IsRamseyNumber 3 3 6 := by
  refine ⟨by omega, by omega, by omega, ramseyProperty_3_3_6, ?_⟩
  intro M hM hR
  by_contra hnot
  have hM5 : M ≤ 5 := by omega
  exact (not_ramseyProperty_3_3_5 (ramseyProperty_mono hM5 hR)).elim

end DiscreteMathematics.ExtremalCombinatorics

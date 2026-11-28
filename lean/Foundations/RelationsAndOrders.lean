module

public meta import WebMeta
public import Mathlib



@[expose]
public section

/-! # Relations and orders -/
namespace Foundations.RelationsAndOrders

/-! ## Relations as subsets of products -/

/-- A relation from `A` to `B` is a subset of `A × B`, represented by its set of ordered pairs. -/
@[book_ref "co3-def-relation"]
abbrev Relation (A B : Type*) := Set (A × B)

/-- The domain of a relation consists of inputs occurring in at least one related pair. -/
@[book_ref "co3-def-domain-range"]
def relationDomain {A B : Type*} (R : Relation A B) : Set A := {a | ∃ b, (a, b) ∈ R}

/-- The range of a relation consists of outputs occurring in at least one related pair. -/
@[book_ref "co3-def-domain-range"]
def relationRange {A B : Type*} (R : Relation A B) : Set B := {b | ∃ a, (a, b) ∈ R}

/-- The converse swaps the two coordinates of each related ordered pair. -/
@[book_ref "co3-def-inverse-relation"]
def converse {A B : Type*} (R : Relation A B) : Relation B A := {p | (p.2, p.1) ∈ R}

/-- Composition first follows `R : A → B`, then `S : B → C`. -/
@[book_ref "co3-def-composition"]
def compose {A B C : Type*} (S : Relation B C) (R : Relation A B) : Relation A C :=
  {p | ∃ b, (p.1, b) ∈ R ∧ (b, p.2) ∈ S}

/-- The identity relation contains exactly the diagonal pairs. -/
@[book_ref "co3-def-identity-relation"]
def identityRelation (A : Type*) : Relation A A := {p | p.1 = p.2}

/-- A relation is reflexive when it contains every diagonal pair. -/
@[book_ref "co3-def-reflexive"]
def IsReflexive {A : Type*} (R : Relation A A) : Prop := ∀ a, (a, a) ∈ R

/-- A relation is symmetric when each pair occurs together with its reverse. -/
@[book_ref "co3-def-symmetric"]
def IsSymmetric {A : Type*} (R : Relation A A) : Prop := ∀ a b, (a, b) ∈ R → (b, a) ∈ R

/-- A relation is antisymmetric when mutual relatedness forces equality. -/
@[book_ref "co3-def-antisymmetric"]
def IsAntisymmetric {A : Type*} (R : Relation A A) : Prop :=
  ∀ a b, (a, b) ∈ R → (b, a) ∈ R → a = b

/-- A relation is transitive when a two-step chain implies the corresponding direct pair. -/
@[book_ref "co3-def-transitive"]
def IsTransitive {A : Type*} (R : Relation A A) : Prop :=
  ∀ a b c, (a, b) ∈ R → (b, c) ∈ R → (a, c) ∈ R

/-- A relation is irreflexive when it contains no diagonal pair. -/
@[book_ref "co3-def-irreflexive"]
def IsIrreflexive {A : Type*} (R : Relation A A) : Prop := ∀ a, (a, a) ∉ R

/-- An equivalence relation is exactly a reflexive, symmetric, transitive relation. -/
@[book_ref "co3-def-equivalence"]
def IsEquivalenceRelation {A : Type*} (R : Relation A A) : Prop :=
  IsReflexive R ∧ IsSymmetric R ∧ IsTransitive R

/-- The equivalence class of `a` consists of the elements related to `a`. -/
@[book_ref "co3-def-class"]
def equivalenceClass {A : Type*} (R : Relation A A) (a : A) : Set A := {x | (x, a) ∈ R}

/-- A family of subsets is a partition when its blocks are nonempty, cover the universe, and are pairwise disjoint. -/
@[book_ref "co3-def-partition"]
def IsPartition {A : Type*} (blocks : Set (Set A)) : Prop :=
  (∀ B ∈ blocks, B.Nonempty) ∧ ⋃₀ blocks = Set.univ ∧
    (∀ B ∈ blocks, ∀ C ∈ blocks, B ≠ C → Disjoint B C)

/-- The family of equivalence classes of a relation. -/
def equivalenceClasses {A : Type*} (R : Relation A A) : Set (Set A) :=
  {B | ∃ a, B = equivalenceClass R a}

/-- The relation induced by a partition relates two elements exactly when they lie in a common block. -/
def partitionRelation {A : Type*} (blocks : Set (Set A)) : Relation A A :=
  {p | ∃ B ∈ blocks, p.1 ∈ B ∧ p.2 ∈ B}

/-- Convert a relation satisfying the three equivalence axioms to Mathlib's canonical `Setoid`. -/
def relationSetoid {A : Type*} (R : Relation A A) (h : IsEquivalenceRelation R) : Setoid A where
  r a b := (a, b) ∈ R
  iseqv := {
    refl := by intro a; exact h.1 a
    symm := by intro a b hab; exact h.2.1 a b hab
    trans := by intro a b c hab hbc; exact h.2.2 a b c hab hbc
  }

/-- The quotient set is represented by Mathlib's quotient of the corresponding setoid. -/
@[book_ref "co3-def-quotient"]
def quotientSet {A : Type*} (R : Relation A A) (h : IsEquivalenceRelation R) :=
  Quotient (relationSetoid R h)

/-- The canonical map sends an element to its equivalence class in the quotient. -/
@[book_ref "co3-def-quotient"]
def quotientMap {A : Type*} (R : Relation A A) (h : IsEquivalenceRelation R) :
    A → quotientSet R h := Quotient.mk (relationSetoid R h)

/-! ## Order relations -/

/-- A preorder is reflexive and transitive. -/
@[book_ref "co3-def-preorder"]
def IsPreorder {A : Type*} (R : Relation A A) : Prop := IsReflexive R ∧ IsTransitive R

/-- A partial order is a reflexive, antisymmetric, transitive relation. -/
@[book_ref "co3-def-partial-order"]
def IsPartialOrder {A : Type*} (R : Relation A A) : Prop :=
  IsReflexive R ∧ IsAntisymmetric R ∧ IsTransitive R

/-- A total order is a partial order in which every pair is comparable. -/
@[book_ref "co3-def-total-order"]
def IsTotalOrder {A : Type*} (R : Relation A A) : Prop :=
  IsPartialOrder R ∧ ∀ a b, (a, b) ∈ R ∨ (b, a) ∈ R

/-- A partial order is a lattice when every pair has a meet and join with the defining universal bounds. -/
@[book_ref "co3-def-lattice"]
def IsLattice {A : Type*} (R : Relation A A) : Prop :=
  IsPartialOrder R ∧
    ∃ meet join : A → A → A,
      (∀ x y z, ((z, x) ∈ R ∧ (z, y) ∈ R) ↔ (z, meet x y) ∈ R) ∧
        (∀ x y z, ((x, z) ∈ R ∧ (y, z) ∈ R) ↔ (join x y, z) ∈ R)

/-- The strict part of a relation removes equal diagonal pairs. -/
@[book_ref "co3-def-strict-order"]
abbrev strictPart {A : Type*} (R : Relation A A) : Relation A A :=
  {p | p ∈ R ∧ p.1 ≠ p.2}

/-- The non-strict relation generated by a strict relation adds equality. -/
def nonStrictPart {A : Type*} (R : Relation A A) : Relation A A :=
  {p | p ∈ R ∨ p.1 = p.2}

/-- Two elements are comparable when at least one order direction holds. -/
def Comparable {A : Type*} (R : Relation A A) (x y : A) : Prop :=
  (x, y) ∈ R ∨ (y, x) ∈ R

/-- A subset is a chain when all pairs of its elements are comparable. -/
@[book_ref "co3-def-chain-antichain"]
def IsChain {A : Type*} (R : Relation A A) (C : Set A) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, Comparable R x y

/-- A subset is an antichain when distinct elements are incomparable. -/
@[book_ref "co3-def-chain-antichain"]
def IsAntichain {A : Type*} (R : Relation A A) (C : Set A) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, (x, y) ∈ R → x = y

/-- The product order compares both coordinates in their respective orders. -/
@[book_ref "co3-def-product-order"]
def productOrder {A B : Type*} (R : Relation A A) (S : Relation B B) :
    Relation (A × B) (A × B) :=
  {p | (p.1.1, p.2.1) ∈ R ∧ (p.1.2, p.2.2) ∈ S}

/-- The lexicographic order compares the first coordinates strictly, or uses the second order when they agree. -/
@[book_ref "co3-def-lexicographic-order"]
def lexicographicOrder {A B : Type*} (R : Relation A A) (S : Relation B B) :
    Relation (A × B) (A × B) :=
  {p | ((p.1.1, p.2.1) ∈ strictPart R) ∨ (p.1.1 = p.2.1 ∧ (p.1.2, p.2.2) ∈ S)}

/-- The dual order reverses every comparison. -/
@[book_ref "co3-def-dual-order"]
def dualOrder {A : Type*} (R : Relation A A) : Relation A A := converse R

/-- An element of the ambient poset is an upper bound of `S` when every member lies below it. -/
@[book_ref "co3-def-bounds"]
def IsUpperBound {A : Type*} (R : Relation A A) (S : Set A) (u : A) : Prop :=
  ∀ s ∈ S, (s, u) ∈ R

/-- An element of the ambient poset is a lower bound of `S` when it lies below every member. -/
@[book_ref "co3-def-bounds"]
def IsLowerBound {A : Type*} (R : Relation A A) (S : Set A) (l : A) : Prop :=
  ∀ s ∈ S, (l, s) ∈ R

/-- `S` is bounded above in the ambient order. -/
def BoundedAbove (R : Relation A A) (S : Set A) : Prop := ∃ u, IsUpperBound R S u

/-- `S` is bounded below in the ambient order. -/
def BoundedBelow (R : Relation A A) (S : Set A) : Prop := ∃ l, IsLowerBound R S l

/-- An element of `S` is least when it lies below every element of `S`. -/
@[book_ref "co3-def-least-greatest"]
def IsLeast (R : Relation A A) (S : Set A) (l : A) : Prop :=
  l ∈ S ∧ ∀ s ∈ S, (l, s) ∈ R

/-- An element of `S` is greatest when every element of `S` lies below it. -/
@[book_ref "co3-def-least-greatest"]
def IsGreatest (R : Relation A A) (S : Set A) (g : A) : Prop :=
  g ∈ S ∧ ∀ s ∈ S, (s, g) ∈ R

/-- An element of `S` is minimal when no member of `S` lies strictly below it. -/
@[book_ref "co3-def-minimal-maximal"]
def IsMinimal (R : Relation A A) (S : Set A) (m : A) : Prop :=
  m ∈ S ∧ ¬ ∃ s ∈ S, (s, m) ∈ strictPart R

/-- An element of `S` is maximal when no member of `S` lies strictly above it. -/
@[book_ref "co3-def-minimal-maximal"]
def IsMaximal (R : Relation A A) (S : Set A) (m : A) : Prop :=
  m ∈ S ∧ ¬ ∃ s ∈ S, (m, s) ∈ strictPart R

/-- The cover relation contains a strict comparison with no strict intermediate element. -/
@[book_ref "co3-def-hasse"]
abbrev Covers {A : Type*} (R : Relation A A) (x y : A) : Prop :=
  (x, y) ∈ strictPart R ∧ ¬ ∃ z, (x, z) ∈ strictPart R ∧ (z, y) ∈ strictPart R

/-- The Hasse diagram of a finite poset is the directed edge relation of its cover pairs. -/
def hasseDiagram {A : Type*} [Fintype A] (R : Relation A A) : Relation A A :=
  {p | Covers R p.1 p.2}

/-! ## Relational algebra -/

/-- The converse of a composite relational chain reverses its direction and the order of its factors. -/
@[book_ref "co3-exer-relational-algebra"]
theorem converse_compose {A B C : Type*} (R : Relation A B) (S : Relation B C) :
    converse (compose S R) = compose (converse R) (converse S) := by
  ext p
  rcases p with ⟨c, a⟩
  simp only [converse, compose, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, hR, hS⟩
    exact ⟨b, hS, hR⟩
  · rintro ⟨b, hS, hR⟩
    exact ⟨b, hR, hS⟩

/-- Composing a relation after the identity on its source leaves the relation unchanged. -/
@[book_ref "co3-exer-relational-algebra"]
theorem compose_identity_left {A B : Type*} (R : Relation A B) :
    compose R (identityRelation A) = R := by
  ext p
  rcases p with ⟨a, b⟩
  simp [compose, identityRelation]

/-- Composing the identity on a relation's target after it leaves the relation unchanged. -/
@[book_ref "co3-exer-relational-algebra"]
theorem compose_identity_right {A B : Type*} (R : Relation A B) :
    compose (identityRelation B) R = R := by
  ext p
  rcases p with ⟨a, b⟩
  simp [compose, identityRelation]

/-! ## Equivalence classes and quotients -/

/-- Two equivalence classes are equal exactly when their representatives are related. -/
@[book_ref "co3-thm-classes-partition"]
theorem equivalenceClass_eq_iff {A : Type*} {R : Relation A A}
    (h : IsEquivalenceRelation R) (a b : A) :
    equivalenceClass R a = equivalenceClass R b ↔ (a, b) ∈ R := by
  constructor
  · intro hab
    have haa : a ∈ equivalenceClass R a := h.1 a
    rw [hab] at haa
    exact haa
  · intro hab
    apply Set.ext
    intro x
    constructor
    · intro hx
      exact h.2.2 x a b hx hab
    · intro hx
      exact h.2.2 x b a hx (h.2.1 a b hab)

/-- Every equivalence class is nonempty, the classes cover the carrier, and distinct classes are disjoint. -/
@[book_ref "co3-thm-classes-partition"]
theorem equivalenceClasses_form_partition {A : Type*} {R : Relation A A}
    (h : IsEquivalenceRelation R) : IsPartition (equivalenceClasses R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro B hB
    rcases hB with ⟨a, rfl⟩
    exact ⟨a, h.1 a⟩
  · apply Set.eq_univ_iff_forall.mpr
    intro x
    rw [Set.mem_sUnion]
    refine ⟨equivalenceClass R x, ?_, h.1 x⟩
    exact ⟨x, rfl⟩
  · intro B hB C hC hne
    rcases hB with ⟨a, rfl⟩
    rcases hC with ⟨b, rfl⟩
    rw [Set.disjoint_left]
    intro x hxa hxb
    have hab : (a, b) ∈ R := h.2.2 a x b (h.2.1 x a hxa) hxb
    exact hne ((equivalenceClass_eq_iff h a b).2 hab)

theorem partitionRelation_equivalence {A : Type*} {blocks : Set (Set A)}
    (h : IsPartition blocks) : IsEquivalenceRelation (partitionRelation blocks) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    have ha : a ∈ ⋃₀ blocks := by rw [h.2.1]; simp
    rcases Set.mem_sUnion.mp ha with ⟨B, hB, haB⟩
    exact ⟨B, hB, haB, haB⟩
  · intro a b hab
    rcases hab with ⟨B, hB, ha, hb⟩
    exact ⟨B, hB, hb, ha⟩
  · intro a b c hab hbc
    rcases hab with ⟨B, hB, ha, hb⟩
    rcases hbc with ⟨C, hC, hbC, hc⟩
    have hBC : B = C := by
      by_contra hne
      exact (Set.disjoint_left.mp (h.2.2 B hB C hC hne)) hb hbC
    subst C
    exact ⟨B, hB, ha, hc⟩

theorem partitionRelation_class_eq {A : Type*} {blocks : Set (Set A)}
    (h : IsPartition blocks) {B : Set A} (hB : B ∈ blocks) {a : A} (ha : a ∈ B) :
    equivalenceClass (partitionRelation blocks) a = B := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    rcases hx with ⟨C, hC, hxC, haC⟩
    by_contra hxB
    have hne : B ≠ C := by
      intro hEq
      subst C
      exact hxB hxC
    exact (Set.disjoint_left.mp (h.2.2 B hB C hC hne)) ha haC
  · intro hx
    exact ⟨B, hB, hx, ha⟩

/-- A partition induces an equivalence relation whose classes are exactly the partition blocks. -/
@[book_ref "co3-thm-partition-equivalence"]
theorem partition_determines_equivalence {A : Type*} {blocks : Set (Set A)}
    (h : IsPartition blocks) :
    IsEquivalenceRelation (partitionRelation blocks) ∧
      equivalenceClasses (partitionRelation blocks) = blocks := by
  refine ⟨partitionRelation_equivalence h, Set.ext fun B => ?_⟩
  constructor
  · rintro ⟨a, rfl⟩
    have ha : a ∈ ⋃₀ blocks := by rw [h.2.1]; simp
    rcases Set.mem_sUnion.mp ha with ⟨C, hC, haC⟩
    rw [partitionRelation_class_eq h hC haC]
    exact hC
  · intro hB
    rcases h.1 B hB with ⟨a, ha⟩
    refine ⟨a, ?_⟩
    exact (partitionRelation_class_eq h hB ha).symm

/-- A relation-respecting function factors uniquely through the quotient map. -/
@[book_ref "co3-thm-quotient-universal"]
theorem quotient_universal_property {A B : Type*} {R : Relation A A}
    (hR : IsEquivalenceRelation R) (f : A → B)
    (hf : ∀ a b, (a, b) ∈ R → f a = f b) :
    ∃! g : quotientSet R hR → B, ∀ a, g (quotientMap R hR a) = f a := by
  let g : quotientSet R hR → B := Quotient.lift f (by
    intro a b hab
    exact hf a b hab)
  refine ⟨g, ?_, ?_⟩
  · intro a
    rfl
  · intro g' hg'
    funext q
    refine Quotient.inductionOn q ?_
    intro a
    exact hg' a

/-! ## Strict, product, and lexicographic orders -/

def ExactlyOneThree (p q r : Prop) : Prop :=
  (p ∨ q ∨ r) ∧ ¬ (p ∧ q) ∧ ¬ (p ∧ r) ∧ ¬ (q ∧ r)

theorem strictPart_of_partialOrder {A : Type*} {R : Relation A A}
    (hR : IsPartialOrder R) : IsIrreflexive (strictPart R) ∧ IsTransitive (strictPart R) := by
  constructor
  · intro a ha
    change (a, a) ∈ R ∧ a ≠ a at ha
    exact ha.2 rfl
  · intro a b c hab hbc
    change (a, b) ∈ R ∧ a ≠ b at hab
    change (b, c) ∈ R ∧ b ≠ c at hbc
    change (a, c) ∈ R ∧ a ≠ c
    refine ⟨hR.2.2 a b c hab.1 hbc.1, ?_⟩
    intro hac
    change a = c at hac
    subst c
    exact hab.2 (hR.2.1 a b hab.1 hbc.1)

theorem nonStrictPart_of_strictOrder {A : Type*} {S : Relation A A}
    (hS : IsIrreflexive S ∧ IsTransitive S) : IsPartialOrder (nonStrictPart S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    change (a, a) ∈ S ∨ a = a
    exact Or.inr rfl
  · intro a b hab hba
    change (a, b) ∈ S ∨ a = b at hab
    change (b, a) ∈ S ∨ b = a at hba
    by_cases heq : a = b
    · exact heq
    · have habS := hab.resolve_right heq
      have hbaS := hba.resolve_right (Ne.symm heq)
      exact False.elim (hS.1 a (hS.2 a b a habS hbaS))
  · intro a b c hab hbc
    change (a, b) ∈ S ∨ a = b at hab
    change (b, c) ∈ S ∨ b = c at hbc
    change (a, c) ∈ S ∨ a = c
    rcases hab with habS | habEq
    · rcases hbc with hbcS | hbcEq
      · exact Or.inl (hS.2 a b c habS hbcS)
      · subst c; exact Or.inl habS
    · subst b
      rcases hbc with hbcS | hbcEq
      · exact Or.inl hbcS
      · exact Or.inr hbcEq

/-- The strict part of a partial order is irreflexive and transitive, while its equality closure is a partial order; totality gives trichotomy. -/
@[book_ref "co3-prop-strict-nonstrict"]
theorem strict_nonstrict_partial_order_correspondence {A : Type*} {R : Relation A A}
    (hR : IsPartialOrder R) :
    IsIrreflexive (strictPart R) ∧ IsTransitive (strictPart R) ∧
      (∀ S : Relation A A, (IsIrreflexive S ∧ IsTransitive S) → IsPartialOrder (nonStrictPart S)) ∧
      (IsTotalOrder R → ∀ x y, ExactlyOneThree ((x, y) ∈ strictPart R) (x = y)
        ((y, x) ∈ strictPart R)) := by
  refine ⟨(strictPart_of_partialOrder hR).1, (strictPart_of_partialOrder hR).2,
    (fun _ hS => nonStrictPart_of_strictOrder hS), ?_⟩
  intro htotal x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases htotal.2 x y with hxy | hyx
    · by_cases heq : x = y
      · exact Or.inr (Or.inl heq)
      · exact Or.inl (show (x, y) ∈ strictPart R from ⟨hxy, heq⟩)
    · by_cases heq : y = x
      · exact Or.inr (Or.inl heq.symm)
      · exact Or.inr (Or.inr (show (y, x) ∈ strictPart R from ⟨hyx, heq⟩))
  · rintro ⟨hxy, heq⟩
    change (x, y) ∈ R ∧ x ≠ y at hxy
    exact hxy.2 (by simpa using heq)
  · rintro ⟨hxy, hyx⟩
    change (x, y) ∈ R ∧ x ≠ y at hxy
    change (y, x) ∈ R ∧ y ≠ x at hyx
    exact hxy.2 (hR.2.1 x y hxy.1 hyx.1)
  · rintro ⟨heq, hyx⟩
    change (y, x) ∈ R ∧ y ≠ x at hyx
    exact hyx.2 (by simpa using heq.symm)

/-- The coordinatewise and lexicographic product relations are partial orders; lexicographic totality and product incomparability follow under the stated hypotheses. -/
@[book_ref "co3-prop-product-lex-orders"]
theorem product_lexicographic_order_properties {A B : Type*} {R : Relation A A} {S : Relation B B}
    (hR : IsPartialOrder R) (hS : IsPartialOrder S) :
    IsPartialOrder (productOrder R S) ∧ IsPartialOrder (lexicographicOrder R S) ∧
      ((IsTotalOrder R ∧ IsTotalOrder S) → IsTotalOrder (lexicographicOrder R S)) ∧
      ((∃ a a', a ≠ a' ∧ Comparable R a a') → (∃ b b', b ≠ b' ∧ Comparable S b b') →
        ¬ IsTotalOrder (productOrder R S)) := by
  have hProd : IsPartialOrder (productOrder R S) := by
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨a, b⟩; exact ⟨hR.1 a, hS.1 b⟩
    · intro ⟨a, b⟩ ⟨c, d⟩ hab hba
      apply Prod.ext
      · exact hR.2.1 a c hab.1 hba.1
      · exact hS.2.1 b d hab.2 hba.2
    · intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ hab hbc
      exact ⟨hR.2.2 a c e hab.1 hbc.1, hS.2.2 b d f hab.2 hbc.2⟩
  have hLex : IsPartialOrder (lexicographicOrder R S) := by
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨a, b⟩; exact Or.inr ⟨rfl, hS.1 b⟩
    · intro ⟨a, b⟩ ⟨c, d⟩ hxy hyx
      change (((a, c) ∈ R ∧ a ≠ c) ∨ (a = c ∧ (b, d) ∈ S)) at hxy
      change (((c, a) ∈ R ∧ c ≠ a) ∨ (c = a ∧ (d, b) ∈ S)) at hyx
      rcases hxy with ⟨hxyR, hxyNe⟩ | ⟨hac, hbd⟩
      · rcases hyx with ⟨hyxR, _⟩ | ⟨hca, _⟩
        · exact False.elim (hxyNe (hR.2.1 a c hxyR hyxR))
        · exact False.elim (hxyNe hca.symm)
      · rcases hyx with ⟨hyxR, hyxNe⟩ | ⟨hca, hdb⟩
        · exact False.elim (hyxNe hac.symm)
        · have hbdEq := hS.2.1 b d hbd hdb
          exact Prod.ext hac hbdEq
    · intro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ hxy hyz
      change (((a, c) ∈ R ∧ a ≠ c) ∨ (a = c ∧ (b, d) ∈ S)) at hxy
      change (((c, e) ∈ R ∧ c ≠ e) ∨ (c = e ∧ (d, f) ∈ S)) at hyz
      change (((a, e) ∈ R ∧ a ≠ e) ∨ (a = e ∧ (b, f) ∈ S))
      rcases hxy with ⟨hxyR, hxyNe⟩ | ⟨hac, hbd⟩
      · rcases hyz with ⟨hyzR, hyzNe⟩ | ⟨hce, _⟩
        · have hae : (a, e) ∈ R := hR.2.2 a c e hxyR hyzR
          have hne : a ≠ e := by
            intro heq; subst e
            exact hxyNe (hR.2.1 a c hxyR (by simpa using hyzR))
          exact Or.inl ⟨hae, hne⟩
        · subst e; exact Or.inl ⟨hxyR, hxyNe⟩
      · rcases hyz with ⟨hyzR, hyzNe⟩ | ⟨hce, hdf⟩
        · subst c; exact Or.inl ⟨hyzR, hyzNe⟩
        · exact Or.inr ⟨hac.trans hce, hS.2.2 b d f hbd hdf⟩
  have hLexTotal : (IsTotalOrder R ∧ IsTotalOrder S) → IsTotalOrder (lexicographicOrder R S) := by
    rintro ⟨hRt, hSt⟩
    refine ⟨hLex, ?_⟩
    intro ⟨a, b⟩ ⟨c, d⟩
    change (((a, c) ∈ strictPart R) ∨ (a = c ∧ (b, d) ∈ S)) ∨
      (((c, a) ∈ strictPart R) ∨ (c = a ∧ (d, b) ∈ S))
    rcases hRt.2 a c with hac | hca
    · by_cases heq : a = c
      · subst c; rcases hSt.2 b d with hbd | hdb
        · exact Or.inl (Or.inr ⟨rfl, hbd⟩)
        · exact Or.inr (Or.inr ⟨rfl, hdb⟩)
      · exact Or.inl (Or.inl (show (a, c) ∈ strictPart R from ⟨hac, heq⟩))
    · by_cases heq : c = a
      · subst c; rcases hSt.2 b d with hbd | hdb
        · exact Or.inl (Or.inr ⟨rfl, hbd⟩)
        · exact Or.inr (Or.inr ⟨rfl, hdb⟩)
      · exact Or.inr (Or.inl (show (c, a) ∈ strictPart R from ⟨hca, heq⟩))
  refine ⟨hProd, hLex, hLexTotal, ?_⟩
  intro hA hB
  have hFail : ∀ a a' b b', a ≠ a' → (a, a') ∈ R → b ≠ b' → (b, b') ∈ S →
      ¬ IsTotalOrder (productOrder R S) := by
    intro a a' b b' haa haaR hbb hbbS htotal
    have hnot1 : ¬ ((a, b'), (a', b)) ∈ productOrder R S := by
      intro hpair
      change (a, a') ∈ R ∧ (b', b) ∈ S at hpair
      exact hbb (hS.2.1 b b' hbbS hpair.2)
    have hnot2 : ¬ ((a', b), (a, b')) ∈ productOrder R S := by
      intro hpair
      change (a', a) ∈ R ∧ (b, b') ∈ S at hpair
      exact haa (hR.2.1 a a' haaR hpair.1)
    exact (Or.elim (htotal.2 (a, b') (a', b)) hnot1 hnot2)
  rcases hA with ⟨a, a', haa, hcmpA⟩
  rcases hB with ⟨b, b', hbb, hcmpB⟩
  rcases hcmpA with haaR | haaR
  · rcases hcmpB with hbbS | hbbS
    · exact hFail a a' b b' haa haaR hbb hbbS
    · exact hFail a a' b' b haa haaR hbb.symm hbbS
  · rcases hcmpB with hbbS | hbbS
    · exact hFail a' a b b' haa.symm haaR hbb hbbS
    · exact hFail a' a b' b haa.symm haaR hbb.symm hbbS

/-! ## Bounds and extrema -/

/-- Least and greatest elements are unique in a partial order and respectively minimal and maximal. -/
@[book_ref "co3-prop-unique-extrema"]
theorem uniqueness_and_minimality_of_extrema {A : Type*} {R : Relation A A}
    (hR : IsPartialOrder R) (S : Set A) :
    (∀ l l', IsLeast R S l → IsLeast R S l' → l = l') ∧
      (∀ g g', IsGreatest R S g → IsGreatest R S g' → g = g') ∧
      (∀ l, IsLeast R S l → IsMinimal R S l) ∧
      (∀ g, IsGreatest R S g → IsMaximal R S g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l l' hl hl'
    exact hR.2.1 l l' (hl.2 l' hl'.1) (hl'.2 l hl.1)
  · intro g g' hg hg'
    exact hR.2.1 g g' (hg'.2 g hg.1) (hg.2 g' hg'.1)
  · intro l hl
    refine ⟨hl.1, ?_⟩
    rintro ⟨s, hs, hsl⟩
    exact hsl.2 (hR.2.1 s l hsl.1 (hl.2 s hs))
  · intro g hg
    refine ⟨hg.1, ?_⟩
    rintro ⟨s, hs, hgs⟩
    exact hgs.2 (hR.2.1 g s hgs.1 (hg.2 s hs))

/-! ## Concrete relations -/

def PositiveNat := {n : ℕ // 0 < n}

instance positiveNat_neZero (n : PositiveNat) : NeZero n.1 := ⟨Nat.ne_of_gt n.2⟩

def functionGraph {A B : Type*} (f : A → B) : Relation A B := {p | f p.1 = p.2}

def IsFunctionRelation {A B : Type*} (R : Relation A B) : Prop :=
  ∀ a, ∃! b, (a, b) ∈ R

def realLeRelation : Relation ℝ ℝ := {p | p.1 ≤ p.2}

def positiveNatDivides : Relation PositiveNat PositiveNat := {p | p.1.1 ∣ p.2.1}

def positiveNatGcd (a b : PositiveNat) : PositiveNat :=
  ⟨Nat.gcd a.1 b.1, Nat.gcd_pos_of_pos_left _ a.2⟩

def positiveNatLcm (a b : PositiveNat) : PositiveNat :=
  ⟨Nat.lcm a.1 b.1, Nat.lcm_pos a.2 b.2⟩

def integerDivides : Relation ℤ ℤ := {p | p.1 ∣ p.2}

/-- For positive-natural divisibility, gcd and lcm are the meet and join. -/
@[book_ref "co3-ex-lattice-nonlattice"]
theorem positive_natural_divisibility_is_gcd_lcm_lattice : IsLattice positiveNatDivides := by
  have hposet : IsPartialOrder positiveNatDivides := by
    refine ⟨?_, ?_, ?_⟩
    · intro a; exact dvd_refl a.1
    · intro a b hab hba
      apply Subtype.ext
      exact Nat.dvd_antisymm hab hba
    · intro a b c hab hbc; exact dvd_trans hab hbc
  refine ⟨hposet, ?_⟩
  refine ⟨positiveNatGcd, positiveNatLcm, ?_, ?_⟩
  · intro x y z
    change (z.1 ∣ x.1 ∧ z.1 ∣ y.1) ↔ z.1 ∣ Nat.gcd x.1 y.1
    exact ⟨fun h => Nat.dvd_gcd h.1 h.2, fun h =>
      ⟨h.trans (Nat.gcd_dvd_left _ _), h.trans (Nat.gcd_dvd_right _ _)⟩⟩
  · intro x y z
    change (x.1 ∣ z.1 ∧ y.1 ∣ z.1) ↔ Nat.lcm x.1 y.1 ∣ z.1
    exact ⟨fun h => Nat.lcm_dvd h.1 h.2, fun h =>
      ⟨(Nat.dvd_lcm_left _ _).trans h, (Nat.dvd_lcm_right _ _).trans h⟩⟩

/-- The textbook's equality, real comparison, and positive-integer divisibility examples are these exact relations. -/
@[book_ref "co3-ex-relations"]
theorem standard_relation_examples_have_expected_membership {A : Type*} :
    (∀ a b : A, (a, b) ∈ identityRelation A ↔ a = b) ∧
      (∀ x y : ℝ, (x, y) ∈ realLeRelation ↔ x ≤ y) ∧
      (∀ x y : PositiveNat, (x, y) ∈ positiveNatDivides ↔ x.1 ∣ y.1) := by
  constructor
  · intro a b; rfl
  · constructor <;> intro x y <;> rfl

/-- The graph of every function is a relation with exactly one output for each input. -/
@[book_ref "co3-ex-relations"]
theorem basic_relation_examples : ∀ {A B : Type*} (f : A → B), IsFunctionRelation (functionGraph f) := by
  intro A B f a
  refine ⟨f a, ?_, ?_⟩
  · rfl
  · intro b hb
    change f a = b at hb
    exact hb.symm

/-- Real comparison and positive-natural divisibility each relate one input to multiple outputs. -/
@[book_ref "co3-ex-relations"]
theorem order_and_divisibility_relations_are_not_function_graphs :
    ¬ IsFunctionRelation realLeRelation ∧ ¬ IsFunctionRelation positiveNatDivides := by
  constructor
  · intro h
    obtain ⟨y, hy, huniq⟩ := h 0
    have hzero : (0, 0) ∈ realLeRelation := by norm_num [realLeRelation]
    have hone : (0, 1) ∈ realLeRelation := by norm_num [realLeRelation]
    have hy0 := huniq 0 hzero
    have hy1 := huniq 1 hone
    have h01 : (0 : ℝ) = 1 := hy0.trans hy1.symm
    norm_num at h01
  · intro h
    obtain ⟨y, hy, huniq⟩ := h ⟨1, by norm_num⟩
    have hone : (⟨1, by norm_num⟩, ⟨1, by norm_num⟩) ∈ positiveNatDivides := by
      exact ⟨1, by norm_num⟩
    have htwo : (⟨1, by norm_num⟩, ⟨2, by norm_num⟩) ∈ positiveNatDivides := by
      exact ⟨2, by norm_num⟩
    have heq1 := huniq ⟨1, by norm_num⟩ hone
    have heq2 := huniq ⟨2, by norm_num⟩ htwo
    have hneq : (1 : ℕ) ≠ 2 := by norm_num
    exact hneq (congrArg Subtype.val (heq1.trans heq2.symm))

def symmetricPairRelation : Relation (Fin 3) (Fin 3) := {(0, 1), (1, 0)}
def oneWayPairRelation : Relation (Fin 3) (Fin 3) := {(0, 1)}
def diagonalFinThree : Relation (Fin 3) (Fin 3) := {p | p.1 = p.2}
def neitherPairRelation : Relation (Fin 3) (Fin 3) := {(0, 1), (1, 0), (0, 2)}

/-- Finite relations exhibit symmetry without antisymmetry, antisymmetry without symmetry, both, and neither. -/
@[book_ref "co3-ex-sym-antisym"]
theorem symmetry_and_antisymmetry_examples :
    (IsSymmetric symmetricPairRelation ∧ ¬ IsAntisymmetric symmetricPairRelation) ∧
      (IsAntisymmetric oneWayPairRelation ∧ ¬ IsSymmetric oneWayPairRelation) ∧
      IsSymmetric diagonalFinThree ∧ IsAntisymmetric diagonalFinThree ∧
      (¬ IsSymmetric neitherPairRelation ∧ ¬ IsAntisymmetric neitherPairRelation) := by
  have hSym : IsSymmetric symmetricPairRelation := by
    intro a b hab
    simp only [symmetricPairRelation, Set.mem_insert_iff, Set.mem_singleton_iff] at hab ⊢
    rcases hab with h | h
    · exact Or.inr (congrArg Prod.swap h)
    · exact Or.inl (congrArg Prod.swap h)
  have hNotAnti : ¬ IsAntisymmetric symmetricPairRelation := by
    intro h
    have hne : (0 : Fin 3) ≠ 1 := by norm_num
    apply hne
    exact h 0 1 (by simp [symmetricPairRelation]) (by simp [symmetricPairRelation])
  have hAntiOne : IsAntisymmetric oneWayPairRelation := by
    intro a b hab hba
    have hleft : a = 0 ∧ b = 1 := by simpa [oneWayPairRelation] using hab
    have hright : b = 0 ∧ a = 1 := by simpa [oneWayPairRelation] using hba
    rcases hleft with ⟨ha, hb⟩
    subst a
    subst b
    norm_num at hright
  have hNotSymOne : ¬ IsSymmetric oneWayPairRelation := by
    intro h
    have h10 := h 0 1 (by simp [oneWayPairRelation])
    simp [oneWayPairRelation] at h10
  have hDiagSym : IsSymmetric diagonalFinThree := by
    intro a b hab
    change a = b at hab
    change b = a
    exact hab.symm
  have hDiagAnti : IsAntisymmetric diagonalFinThree := by
    intro a b hab hba
    exact hab
  have hNotSymNeither : ¬ IsSymmetric neitherPairRelation := by
    intro h
    have h20 := h 0 2 (by simp [neitherPairRelation])
    simp [neitherPairRelation] at h20
  have hNotAntiNeither : ¬ IsAntisymmetric neitherPairRelation := by
    intro h
    have hne : (0 : Fin 3) ≠ 1 := by norm_num
    apply hne
    exact h 0 1 (by simp [neitherPairRelation]) (by simp [neitherPairRelation])
  exact ⟨⟨hSym, hNotAnti⟩, ⟨hAntiOne, hNotSymOne⟩, hDiagSym, hDiagAnti,
    ⟨hNotSymNeither, hNotAntiNeither⟩⟩

theorem symmetric_antisymmetric_relations_are_diagonal {A : Type*} {R : Relation A A}
    (hs : IsSymmetric R) (ha : IsAntisymmetric R) : R ⊆ identityRelation A := by
  intro p hp
  rcases p with ⟨a, b⟩
  change (a, b) ∈ R at hp
  have hba := hs a b hp
  have habEq := ha a b hp hba
  change a = b
  exact habEq

/-- A relation that is both symmetric and antisymmetric contains only diagonal pairs. -/
@[book_ref "co3-ex-sym-antisym"]
theorem jointly_symmetric_and_antisymmetric_are_diagonal {A : Type*} {R : Relation A A}
    (hs : IsSymmetric R) (ha : IsAntisymmetric R) : R ⊆ identityRelation A :=
  symmetric_antisymmetric_relations_are_diagonal hs ha

/-- Integer divisibility is reflexive and transitive but fails antisymmetry on 2 and −2. -/
@[book_ref "co3-ex-equivalence-examples"]
theorem integer_divisibility_is_preorder_not_antisymmetric :
    IsPreorder integerDivides ∧ ¬ IsAntisymmetric integerDivides := by
  refine ⟨?_, ?_⟩
  · constructor
    · intro a; exact dvd_refl a
    · intro a b c hab hbc; exact dvd_trans hab hbc
  · intro h
    have h12 : (2 : ℤ) ∣ -2 := ⟨-1, by ring⟩
    have h21 : (-2 : ℤ) ∣ 2 := ⟨-1, by ring⟩
    have heq := h 2 (-2) h12 h21
    norm_num at heq

/-- Divisibility is a preorder on integers and a partial order on positive naturals. -/
@[book_ref "co3-ex-preorder-vs-poset"]
theorem integer_and_positive_divisibility_orders :
    IsPreorder integerDivides ∧ ¬ IsAntisymmetric integerDivides ∧ IsPartialOrder positiveNatDivides := by
  refine ⟨integer_divisibility_is_preorder_not_antisymmetric.1, ?_, ?_⟩
  · exact integer_divisibility_is_preorder_not_antisymmetric.2
  · refine ⟨?_, ?_, ?_⟩
    · intro a; exact dvd_refl a.1
    · intro a b hab hba
      apply Subtype.ext
      exact Nat.dvd_antisymm hab hba
    · intro a b c hab hbc; exact dvd_trans hab hbc

def parityRelation : Relation (Fin 4) (Fin 4) :=
  {p | p.1.val % 2 = p.2.val % 2}

/-- Parity on four residues has the even and odd equivalence classes, which form a partition. -/
@[book_ref "co3-ex-finite-partition"]
theorem parity_classes_partition_four_elements :
    IsEquivalenceRelation parityRelation ∧
      equivalenceClass parityRelation (0 : Fin 4) = {x | x.val % 2 = 0} ∧
      equivalenceClass parityRelation (2 : Fin 4) = {x | x.val % 2 = 0} ∧
      equivalenceClass parityRelation (1 : Fin 4) = {x | x.val % 2 = 1} ∧
      equivalenceClass parityRelation (3 : Fin 4) = {x | x.val % 2 = 1} ∧
      IsPartition (equivalenceClasses parityRelation) := by
  have heq : IsEquivalenceRelation parityRelation := by
    refine ⟨?_, ?_, ?_⟩
    · intro a; rfl
    · intro a b hab; exact hab.symm
    · intro a b c hab hbc; exact hab.trans hbc
  refine ⟨heq, ?_, ?_, ?_, ?_, equivalenceClasses_form_partition heq⟩
  · ext x; simp [equivalenceClass, parityRelation]
  · ext x; simp [equivalenceClass, parityRelation]
  · ext x; simp [equivalenceClass, parityRelation]
  · ext x; simp [equivalenceClass, parityRelation]

/-! ## Congruences and quotient constructions -/

def integerCongruence (n : ℤ) : Relation ℤ ℤ := {p | n ∣ p.1 - p.2}
def realLtRelation : Relation ℝ ℝ := {p | p.1 < p.2}

/-- Integer congruence modulo any integer is reflexive, symmetric, and transitive. -/
@[book_ref "co3-ex-equivalence-examples"]
theorem integerCongruence_equivalence (n : ℤ) : IsEquivalenceRelation (integerCongruence n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a; exact ⟨0, by ring⟩
  · intro a b hab
    rcases hab with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    calc
      b - a = -(a - b) := by ring
      _ = -(n * k) := by rw [hk]
      _ = n * -k := by ring
  · intro a b c hab hbc
    rcases hab with ⟨k, hk⟩
    rcases hbc with ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    calc
      a - c = (a - b) + (b - c) := by ring
      _ = n * k + n * l := by rw [hk, hl]
      _ = n * (k + l) := by ring

/-- Adding two congruent pairs preserves congruence of their sums. -/
@[book_ref "co3-ex-residues"]
theorem integer_congruence_respects_addition {n a b c d : ℤ}
    (hab : (a, b) ∈ integerCongruence n) (hcd : (c, d) ∈ integerCongruence n) :
    (a + c, b + d) ∈ integerCongruence n := by
  rcases hab with ⟨k, hk⟩
  rcases hcd with ⟨l, hl⟩
  refine ⟨k + l, ?_⟩
  calc
    (a + c) - (b + d) = (a - b) + (c - d) := by ring
    _ = n * k + n * l := by rw [hk, hl]
    _ = n * (k + l) := by ring

def paritySign (a : ℤ) : ℤ := if a % 2 = 0 then 1 else -1

theorem paritySign_is_integer_power (a : ℤ) : paritySign a = (Int.negOnePow a : ℤ) := by
  have hpow : (Int.negOnePow a : ℤ) = if Even a then 1 else -1 := by
    by_cases he : Even a
    · simp [he, Int.negOnePow_even a he]
    · have ho : Odd a := Int.not_even_iff_odd.mp he
      simp [he, Int.negOnePow_odd a ho]
  unfold paritySign
  by_cases he : Even a
  · have hnot : ¬ Odd a := Int.not_odd_iff_even.mpr he
    have hrem : a % 2 = 0 := Int.not_odd_iff.mp hnot
    simp [hrem, he, hpow]
  · have hodd : Odd a := Int.not_even_iff_odd.mp he
    have hrem : a % 2 = 1 := Int.odd_iff.mp hodd
    simp [hrem, he, hpow]

theorem congruent_mod_two_have_equal_remainders {a b : ℤ}
    (hab : (a, b) ∈ integerCongruence 2) : a % 2 = b % 2 := by
  have hmod : Int.ModEq 2 b a := Int.modEq_iff_dvd.mpr hab
  change b % 2 = a % 2 at hmod
  exact hmod.symm

theorem paritySign_respects_congruence {a b : ℤ}
    (hab : (a, b) ∈ integerCongruence 2) : paritySign a = paritySign b := by
  unfold paritySign
  rw [congruent_mod_two_have_equal_remainders hab]

/-- Congruence modulo two is an equivalence relation, whereas strict real order is not. -/
@[book_ref "co3-ex-equivalence-examples"]
theorem congruence_is_equivalence_and_strict_order_is_not :
    IsEquivalenceRelation (integerCongruence 2) ∧ ¬ IsEquivalenceRelation realLtRelation := by
  constructor
  · exact integerCongruence_equivalence 2
  · intro h
    have hrr := h.1 0
    change (0 : ℝ) < 0 at hrr
    exact (lt_irrefl 0) hrr

/-- Parity-equivalent representatives share a class, the representative identity map is ill-defined, and the parity sign is well-defined. -/
@[book_ref "co3-ex-ill-defined"]
theorem parity_quotient_representative_tests :
    equivalenceClass (integerCongruence 2) 0 = equivalenceClass (integerCongruence 2) 2 ∧
      (¬ ∃ g : quotientSet (integerCongruence 2) (integerCongruence_equivalence 2) → ℤ,
        ∀ a, g (quotientMap (integerCongruence 2) (integerCongruence_equivalence 2) a) = a) ∧
      (∀ a b, (a, b) ∈ integerCongruence 2 → paritySign a = paritySign b) := by
  have h02 : ((0 : ℤ), 2) ∈ integerCongruence 2 := ⟨-1, by norm_num⟩
  have hclass := (equivalenceClass_eq_iff (integerCongruence_equivalence 2) 0 2).2 h02
  refine ⟨hclass, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have hq : quotientMap (integerCongruence 2) (integerCongruence_equivalence 2) 0 =
        quotientMap (integerCongruence 2) (integerCongruence_equivalence 2) 2 := Quotient.sound h02
    have hEq : (0 : ℤ) = 2 := by
      calc
        0 = g (quotientMap (integerCongruence 2) (integerCongruence_equivalence 2) 0) := (hg 0).symm
        _ = g (quotientMap (integerCongruence 2) (integerCongruence_equivalence 2) 2) := congrArg g hq
        _ = 2 := hg 2
    norm_num at hEq
  · intro a b hab; exact paritySign_respects_congruence hab

def natPairEquivalent (x y : ℕ × ℕ) : Prop := x.1 + y.2 = y.1 + x.2
def natPairRelation : Relation (ℕ × ℕ) (ℕ × ℕ) := {p | natPairEquivalent p.1 p.2}
def natPairAddition (x y : ℕ × ℕ) : ℕ × ℕ := (x.1 + y.1, x.2 + y.2)

/-- Natural-number pairs are equivalent exactly when their formal integer differences agree, and componentwise addition respects equivalence. -/
@[book_ref "co3-ex-integers"]
theorem natural_pair_integer_construction :
    IsEquivalenceRelation natPairRelation ∧
      (∀ x y, natPairEquivalent x y ↔ (x.1 : ℤ) - x.2 = (y.1 : ℤ) - y.2) ∧
      (∀ x x' y y', natPairEquivalent x x' → natPairEquivalent y y' →
        natPairEquivalent (natPairAddition x y) (natPairAddition x' y')) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x; simp [natPairRelation, natPairEquivalent]
    · intro x y hxy; simp [natPairRelation, natPairEquivalent] at hxy ⊢; omega
    · intro x y z hxy hyz; simp [natPairRelation, natPairEquivalent] at hxy hyz ⊢; omega
  · intro x y
    change (x.1 + y.2 = y.1 + x.2) ↔ (x.1 : ℤ) - x.2 = (y.1 : ℤ) - y.2
    constructor
    · intro h; omega
    · intro h; omega
  · intro x x' y y' hxx' hyy'; simp [natPairEquivalent, natPairAddition] at *; omega

theorem natPairRelation_equivalence : IsEquivalenceRelation natPairRelation :=
  natural_pair_integer_construction.1

/-- The set-theoretic quotient of natural pairs by equality of their formal differences. -/
@[book_ref "co3-ex-integers"]
def natPairQuotient := quotientSet natPairRelation natPairRelation_equivalence

def natPairQuotientMap : (ℕ × ℕ) → natPairQuotient :=
  quotientMap natPairRelation natPairRelation_equivalence

/-- Addition on pair classes is induced by componentwise addition of representatives. -/
@[book_ref "co3-ex-integers"]
def natPairQuotientAddition : natPairQuotient → natPairQuotient → natPairQuotient :=
  Quotient.lift₂ (fun x y => Quotient.mk (relationSetoid natPairRelation natPairRelation_equivalence)
      (natPairAddition x y)) (by
    intro x x' y y' hxx hyy
    apply Quotient.sound
    change natPairEquivalent (natPairAddition x x') (natPairAddition y y')
    change natPairEquivalent x y at hxx
    change natPairEquivalent x' y' at hyy
    exact natural_pair_integer_construction.2.2 x y x' y' hxx hyy)

/-- The quotient addition of two represented pairs is represented by their componentwise sum. -/
@[book_ref "co3-ex-integers"]
theorem natPairQuotientAddition_formula (x y : ℕ × ℕ) :
    natPairQuotientAddition (natPairQuotientMap x) (natPairQuotientMap y) =
      natPairQuotientMap (natPairAddition x y) := by
  rfl

/-! ## A map from a quotient to its range -/

def kernelRelation {A C : Type*} (h : A → C) : Relation A A := {p | h p.1 = h p.2}

theorem kernelRelation_equivalence {A C : Type*} (h : A → C) :
    IsEquivalenceRelation (kernelRelation h) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a; rfl
  · intro a b hab; exact hab.symm
  · intro a b c hab hbc; exact hab.trans hbc

def quotientRangeMap {A C : Type*} (h : A → C) :
    quotientSet (kernelRelation h) (kernelRelation_equivalence h) → Set.range h :=
  Quotient.lift (fun a => ⟨h a, ⟨a, rfl⟩⟩) (by
    intro a b hab
    change h a = h b at hab
    apply Subtype.ext
    exact hab)

/-- The map induced by a function's equality kernel is a bijection from the quotient onto its range. -/
@[book_ref "co3-exer-quotient-map"]
theorem quotient_map_to_range_is_bijective {A C : Type*} (h : A → C) :
    Function.Bijective (quotientRangeMap h) := by
  constructor
  · intro q r hEq
    revert hEq
    refine Quotient.inductionOn₂ q r ?_
    intro a b hEq
    simp [quotientRangeMap] at hEq
    apply Quotient.sound
    change h a = h b
    exact congrArg Subtype.val hEq
  · intro y
    rcases y with ⟨c, a, rfl⟩
    exact ⟨quotientMap (kernelRelation h) (kernelRelation_equivalence h) a, by simp [quotientRangeMap, quotientMap]⟩

/-! ## Residue classes as a finite quotient -/

def integerResidues (n : PositiveNat) :=
  quotientSet (integerCongruence (n.1 : ℤ)) (integerCongruence_equivalence (n.1 : ℤ))

def residueToZMod (n : PositiveNat) : integerResidues n → ZMod n.1 := by
  exact Quotient.lift (fun a => (a : ZMod n.1)) (by
    intro a b hab
    change (n.1 : ℤ) ∣ a - b at hab
    rcases hab with ⟨k, hk⟩
    have hba : (n.1 : ℤ) ∣ b - a := by
      refine ⟨-k, ?_⟩
      calc
        b - a = -(a - b) := by ring
        _ = -((n.1 : ℤ) * k) := by rw [hk]
        _ = (n.1 : ℤ) * -k := by ring
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub a b n.1).2 hba)

theorem residueToZMod_bijective (n : PositiveNat) : Function.Bijective (residueToZMod n) := by
  constructor
  · intro q r hEq
    revert hEq
    refine Quotient.inductionOn₂ q r ?_
    intro a b hEq
    apply Quotient.sound
    change (n.1 : ℤ) ∣ a - b
    have hba : (n.1 : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b n.1).1 hEq
    rcases hba with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    calc
      a - b = -(b - a) := by ring
      _ = -((n.1 : ℤ) * k) := by rw [hk]
      _ = (n.1 : ℤ) * -k := by ring
  · intro z
    refine ⟨quotientMap (integerCongruence (n.1 : ℤ)) (integerCongruence_equivalence _) (z.val : ℤ), ?_⟩
    simp [residueToZMod, quotientMap, ZMod.natCast_val]

/-- The quotient of the integers by congruence modulo a positive n is finite with exactly n classes. -/
@[book_ref "co3-ex-residues", book_ref "co3-exer-modulo-n"]
theorem positive_integer_modulus_has_exactly_n_classes (n : PositiveNat) :
    ∃I : Fintype (integerResidues n), @Fintype.card (integerResidues n) I = n.1 := by
  let e : integerResidues n ≃ ZMod n.1 := Equiv.ofBijective (residueToZMod n) (residueToZMod_bijective n)
  let inst : Fintype (integerResidues n) := Fintype.ofEquiv (ZMod n.1) e.symm
  refine ⟨inst, ?_⟩
  calc
    @Fintype.card (integerResidues n) inst = Fintype.card (ZMod n.1) :=
      @Fintype.card_congr (integerResidues n) (ZMod n.1) inst inferInstance e
    _ = n.1 := ZMod.card n.1

/-- Congruence modulo n agrees with equality of Euclidean remainders. -/
@[book_ref "co3-ex-residues", book_ref "co3-exer-modulo-n"]
theorem integer_congruence_is_equality_of_remainders (n : PositiveNat) (a b : ℤ) :
    (a, b) ∈ integerCongruence (n.1 : ℤ) ↔ a % (n.1 : ℤ) = b % (n.1 : ℤ) := by
  constructor
  · intro hab
    have hmod : Int.ModEq (n.1 : ℤ) b a := Int.modEq_iff_dvd.mpr hab
    change b % (n.1 : ℤ) = a % (n.1 : ℤ) at hmod
    exact hmod.symm
  · intro hab
    have hmod : Int.ModEq (n.1 : ℤ) b a := by change b % (n.1 : ℤ) = a % (n.1 : ℤ); exact hab.symm
    exact Int.modEq_iff_dvd.mp hmod

/-- Modulo two, the class of zero is the even integers and the class of one is the odd integers. -/
@[book_ref "co3-ex-residues"]
theorem parity_quotient_classes_are_even_and_odd :
    equivalenceClass (integerCongruence 2) 0 = {x : ℤ | x % 2 = 0} ∧
      equivalenceClass (integerCongruence 2) 1 = {x : ℤ | x % 2 = 1} := by
  constructor
  · ext x
    change (x, 0) ∈ integerCongruence 2 ↔ x % 2 = 0
    simpa using integer_congruence_is_equality_of_remainders ⟨2, by norm_num⟩ x 0
  · ext x
    change (x, 1) ∈ integerCongruence 2 ↔ x % 2 = 1
    simpa using integer_congruence_is_equality_of_remainders ⟨2, by norm_num⟩ x 1

/-! ## Mutual divisibility on the integers -/

def mutuallyDivides : Relation ℤ ℤ := {p | p.1 ∣ p.2 ∧ p.2 ∣ p.1}

theorem mutuallyDivides_equivalence : IsEquivalenceRelation mutuallyDivides := by
  refine ⟨?_, ?_, ?_⟩
  · intro a; exact ⟨dvd_refl a, dvd_refl a⟩
  · intro a b hab; exact ⟨hab.2, hab.1⟩
  · intro a b c hab hbc; exact ⟨dvd_trans hab.1 hbc.1, dvd_trans hbc.2 hab.2⟩

theorem mutuallyDivides_iff_natAbs_eq (a b : ℤ) :
    (a, b) ∈ mutuallyDivides ↔ a.natAbs = b.natAbs := by
  change a ∣ b ∧ b ∣ a ↔ a.natAbs = b.natAbs
  rw [dvd_dvd_iff_associated, Int.associated_iff_natAbs]

def mutualDivQuotient := quotientSet mutuallyDivides mutuallyDivides_equivalence

def mutualQuotientNatAbs : mutualDivQuotient → ℕ :=
  Quotient.lift Int.natAbs (by intro a b hab; exact (mutuallyDivides_iff_natAbs_eq a b).1 hab)

def mutualQuotientOrder : Relation mutualDivQuotient mutualDivQuotient :=
  {p | mutualQuotientNatAbs p.1 ∣ mutualQuotientNatAbs p.2}

theorem mutualQuotientNatAbs_bijective : Function.Bijective mutualQuotientNatAbs := by
  constructor
  · intro q r hEq
    revert hEq
    refine Quotient.inductionOn₂ q r ?_
    intro a b hEq
    apply Quotient.sound
    exact (mutuallyDivides_iff_natAbs_eq a b).2 hEq
  · intro n
    exact ⟨quotientMap mutuallyDivides mutuallyDivides_equivalence (n : ℤ), by
      simp [mutualQuotientNatAbs, quotientMap]⟩

/-- Mutual divisibility classes are classified by absolute value, and the quotient order is natural-number divisibility. -/
@[book_ref "co3-exer-mutual-divisibility"]
theorem mutual_divisibility_quotient_is_nat_divisibility :
    IsEquivalenceRelation mutuallyDivides ∧
      (∀ a, equivalenceClass mutuallyDivides a = {b | b.natAbs = a.natAbs}) ∧
      IsPartialOrder mutualQuotientOrder ∧ Function.Bijective mutualQuotientNatAbs ∧
      (∀ a b, (a, b) ∈ integerDivides ↔
        (quotientMap mutuallyDivides mutuallyDivides_equivalence a,
          quotientMap mutuallyDivides mutuallyDivides_equivalence b) ∈ mutualQuotientOrder) := by
  refine ⟨mutuallyDivides_equivalence, ?_, ?_, mutualQuotientNatAbs_bijective, ?_⟩
  · intro a; ext b; exact mutuallyDivides_iff_natAbs_eq b a
  · refine ⟨?_, ?_, ?_⟩
    · intro q; exact Nat.dvd_refl _
    · intro q r hqr hrq
      apply mutualQuotientNatAbs_bijective.1
      exact Nat.dvd_antisymm hqr hrq
    · intro q r s hqr hrs; exact Nat.dvd_trans hqr hrs
  · intro a b
    change a ∣ b ↔ a.natAbs ∣ b.natAbs
    exact Int.natAbs_dvd_natAbs.symm

/-! ## Orders on natural-number pairs -/

def naturalLeRelation : Relation ℕ ℕ := {p | p.1 ≤ p.2}

theorem naturalLe_partialOrder : IsPartialOrder naturalLeRelation := by
  refine ⟨?_, ?_, ?_⟩
  · intro a; exact Nat.le_refl a
  · intro a b hab hba; exact Nat.le_antisymm hab hba
  · intro a b c hab hbc; exact Nat.le_trans hab hbc

/-- On natural-number pairs, both orders are partial, lexicographic order is total, and a cross pair separates them. -/
@[book_ref "co3-exer-orders-on-pairs"]
theorem natural_pairs_product_and_lex_orders :
    IsPartialOrder (productOrder naturalLeRelation naturalLeRelation) ∧
      ¬ IsTotalOrder (productOrder naturalLeRelation naturalLeRelation) ∧
      IsTotalOrder (lexicographicOrder naturalLeRelation naturalLeRelation) ∧
      (((0, 1), (1, 0)) ∈ lexicographicOrder naturalLeRelation naturalLeRelation ∧
        ((0, 1), (1, 0)) ∉ productOrder naturalLeRelation naturalLeRelation) := by
  have hprops := product_lexicographic_order_properties naturalLe_partialOrder naturalLe_partialOrder
  have htotal : IsTotalOrder naturalLeRelation :=
    ⟨naturalLe_partialOrder, fun a b => Nat.le_total a b⟩
  have hcomp : ∃ a a', a ≠ a' ∧ Comparable naturalLeRelation a a' :=
    ⟨0, 1, by norm_num, Or.inl (by norm_num [naturalLeRelation])⟩
  refine ⟨hprops.1, ?_⟩
  refine ⟨hprops.2.2.2 hcomp hcomp, ?_⟩
  refine ⟨hprops.2.2.1 ⟨htotal, htotal⟩, ?_⟩
  constructor
  · change (((0 : ℕ), 1) ∈ strictPart naturalLeRelation) ∨
      ((0 : ℕ) = 1 ∧ (((1 : ℕ), 0) ∈ naturalLeRelation))
    exact Or.inl ⟨by norm_num [naturalLeRelation], by norm_num⟩
  · change ¬ (((0 : ℕ), 1) ∈ naturalLeRelation ∧ ((1 : ℕ), 0) ∈ naturalLeRelation)
    norm_num [naturalLeRelation]

/-! ## Lattices and finite divisibility examples -/

def subsetRelation {A : Type*} : Relation (Set A) (Set A) := {p | p.1 ⊆ p.2}

theorem powerset_is_lattice (A : Type*) : IsLattice (@subsetRelation A) := by
  have hposet : IsPartialOrder (@subsetRelation A) := by
    refine ⟨?_, ?_, ?_⟩
    · intro X; change X ⊆ X; exact Set.Subset.rfl
    · intro X Y hXY hYX
      change X ⊆ Y at hXY
      change Y ⊆ X at hYX
      exact Set.Subset.antisymm hXY hYX
    · intro X Y Z hXY hYZ
      change X ⊆ Y at hXY
      change Y ⊆ Z at hYZ
      change X ⊆ Z
      exact Set.Subset.trans hXY hYZ
  refine ⟨hposet, ?_⟩
  refine ⟨fun X Y => X ∩ Y, fun X Y => X ∪ Y, ?_, ?_⟩
  · intro X Y Z
    change (Z ⊆ X ∧ Z ⊆ Y) ↔ Z ⊆ X ∩ Y
    exact Set.subset_inter_iff.symm
  · intro X Y Z
    change (X ⊆ Z ∧ Y ⊆ Z) ↔ X ∪ Y ⊆ Z
    exact Set.union_subset_iff.symm

def divisibilityOnThree : Relation (Fin 3) (Fin 3) := {p | p.1.val + 1 ∣ p.2.val + 1}

theorem divisibilityOnThree_partialOrder : IsPartialOrder divisibilityOnThree := by
  refine ⟨?_, ?_, ?_⟩
  · intro a; exact dvd_refl (a.val + 1)
  · intro a b hab hba
    apply Fin.ext
    have heq := Nat.dvd_antisymm hab hba
    exact Nat.add_right_cancel heq
  · intro a b c hab hbc; exact dvd_trans hab hbc

theorem two_three_have_no_upper_bound_in_divisors_three :
    ¬ ∃ u : Fin 3, ((1 : Fin 3), u) ∈ divisibilityOnThree ∧ ((2 : Fin 3), u) ∈ divisibilityOnThree := by
  rintro ⟨u, hu2, hu3⟩
  fin_cases u
  · norm_num [divisibilityOnThree] at hu2
  · norm_num [divisibilityOnThree] at hu3
  · norm_num [divisibilityOnThree] at hu2

/-- Power sets have intersection and union as meet and join, while 2 and 3 have no common upper bound among the divisors 1, 2, and 3. -/
@[book_ref "co3-ex-lattice-nonlattice"]
theorem powersets_are_lattices_but_divisors_three_is_not :
    IsLattice (@subsetRelation (Fin 2)) ∧ IsPartialOrder divisibilityOnThree ∧
      (∀ z : Fin 3, (((z, (1 : Fin 3)) ∈ divisibilityOnThree ∧
        (z, (2 : Fin 3)) ∈ divisibilityOnThree) ↔ z = 0)) ∧
      ¬ IsLattice divisibilityOnThree := by
  have hmeet : ∀ z : Fin 3, (((z, (1 : Fin 3)) ∈ divisibilityOnThree ∧
      (z, (2 : Fin 3)) ∈ divisibilityOnThree) ↔ z = 0) := by
    intro z; fin_cases z <;> norm_num [divisibilityOnThree]
  refine ⟨powerset_is_lattice (Fin 2), divisibilityOnThree_partialOrder, hmeet, ?_⟩
  intro hLat
  rcases hLat with ⟨_, ⟨meet, join, hmeetLaw, hjoinLaw⟩⟩
  have hself : (join (1 : Fin 3) 2, join 1 2) ∈ divisibilityOnThree := by
    exact dvd_refl ((join 1 2).val + 1)
  have hupper := (hjoinLaw 1 2 (join 1 2)).2 hself
  exact two_three_have_no_upper_bound_in_divisors_three ⟨join 1 2, hupper.1, hupper.2⟩

/-! ## Divisors of twelve and ambient bounds -/

abbrev d12Value (i : Fin 6) : ℕ :=
  if i.val = 0 then 1 else if i.val = 1 then 2 else if i.val = 2 then 3 else
    if i.val = 3 then 4 else if i.val = 4 then 6 else 12

abbrev d12Divisibility : Relation (Fin 6) (Fin 6) := {p | d12Value p.1 ∣ d12Value p.2}
def d12HasseEdges : Set (Fin 6 × Fin 6) := { (0, 1), (0, 2), (1, 3), (1, 4), (2, 4), (3, 5), (4, 5) }
abbrev d12ComputedCovers : Set (Fin 6 × Fin 6) := {p | Covers d12Divisibility p.1 p.2}
def d12BoundsSubset : Set (Fin 6) := {1, 2}

set_option maxHeartbeats 1000000
/-- The divisor poset of twelve has the seven listed cover edges, bottom 1, top 12, and no direct cover from 1 to 6. -/
@[book_ref "co3-ex-divisors-12"]
theorem divisors_of_twelve_cover_edges_and_extrema :
    d12ComputedCovers = d12HasseEdges ∧
      (∀ x : Fin 6, (0, x) ∈ d12Divisibility) ∧
      (∀ x : Fin 6, (x, 5) ∈ d12Divisibility) ∧ ¬ Covers d12Divisibility 0 4 := by
  have hedges : d12ComputedCovers = d12HasseEdges := by
    ext p
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b
    all_goals norm_num [d12ComputedCovers, d12HasseEdges, Covers, strictPart, d12Divisibility, d12Value]
    all_goals decide
  refine ⟨hedges, ?_, ?_, ?_⟩
  · intro x; fin_cases x <;> norm_num [d12Divisibility, d12Value]
  · intro x; fin_cases x <;> norm_num [d12Divisibility, d12Value]
  · intro hcover
    exact hcover.2 ⟨1, by norm_num [strictPart, d12Divisibility, d12Value],
      by norm_num [strictPart, d12Divisibility, d12Value]⟩

set_option maxHeartbeats 200000

/-- The bounds of 2 and 3 in the divisors of twelve and of the open unit interval lie in the ambient order, not necessarily in the subset. -/
@[book_ref "co3-ex-bounds-outside", book_ref "co3-ex-powerset-reals"]
theorem bounds_of_two_and_three_in_divisors_twelve :
    (∀ u : Fin 6, IsUpperBound d12Divisibility d12BoundsSubset u ↔ u = 4 ∨ u = 5) ∧
      (∀ l : Fin 6, IsLowerBound d12Divisibility d12BoundsSubset l ↔ l = 0) ∧
      (∀ u : ℝ, IsUpperBound realLeRelation (Set.Ioo (0 : ℝ) 1) u ↔ 1 ≤ u) ∧
      (∀ l : ℝ, IsLowerBound realLeRelation (Set.Ioo (0 : ℝ) 1) l ↔ l ≤ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u; fin_cases u <;> norm_num [IsUpperBound, d12BoundsSubset, d12Divisibility, d12Value]
  · intro l; fin_cases l <;> norm_num [IsLowerBound, d12BoundsSubset, d12Divisibility, d12Value]
  · intro u; constructor
    · intro hu
      by_contra hnot
      have hu1 : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
      have hhalf := hu (1 / 2) hu1
      change (1 / 2 : ℝ) ≤ u at hhalf
      have hlt : u < 1 := lt_of_not_ge hnot
      have hv : (u + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> linarith
      have hvu := hu ((u + 1) / 2) hv
      change (u + 1) / 2 ≤ u at hvu
      linarith
    · intro hu s hs
      exact le_trans hs.2.le hu
  · intro l; constructor
    · intro hl
      by_contra hnot
      have hl1 : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
      have hhalf := hl (1 / 2) hl1
      change l ≤ (1 / 2 : ℝ) at hhalf
      have hgt : 0 < l := lt_of_not_ge hnot
      have hv : l / 2 ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> linarith
      have hvl := hl (l / 2) hv
      change l ≤ l / 2 at hvl
      linarith
    · intro hl s hs
      exact le_trans hl hs.1.le

/-! ## Exercise: the divisor poset of thirty -/

abbrev d30Value (i : Fin 8) : ℕ :=
  if i.val = 0 then 1 else if i.val = 1 then 2 else if i.val = 2 then 3 else
    if i.val = 3 then 5 else if i.val = 4 then 6 else if i.val = 5 then 10 else
      if i.val = 6 then 15 else 30
abbrev d30Divisibility : Relation (Fin 8) (Fin 8) := {p | d30Value p.1 ∣ d30Value p.2}
def d30HasseEdges : Set (Fin 8 × Fin 8) :=
  {(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 6), (3, 5), (3, 6), (4, 7), (5, 7), (6, 7)}
abbrev d30ComputedCovers : Set (Fin 8 × Fin 8) := {p | Covers d30Divisibility p.1 p.2}
def d30ExerciseSubset : Set (Fin 8) := {1, 2, 3}

set_option maxHeartbeats 1000000
/-- The divisor poset of thirty has the listed covers; the subset {2,3,5} has bounds 1 and 30, all members are minimal and maximal, and it has no extrema. -/
@[book_ref "co3-exer-bounds-divisors"]
theorem exercise_divisors_of_thirty :
    d30ComputedCovers = d30HasseEdges ∧
      (∀ u : Fin 8, IsUpperBound d30Divisibility d30ExerciseSubset u ↔ u = 7) ∧
      (∀ l : Fin 8, IsLowerBound d30Divisibility d30ExerciseSubset l ↔ l = 0) ∧
      (∀ x ∈ d30ExerciseSubset, IsMinimal d30Divisibility d30ExerciseSubset x ∧
        IsMaximal d30Divisibility d30ExerciseSubset x) ∧
      (¬ ∃ l, IsLeast d30Divisibility d30ExerciseSubset l) ∧
      ¬ ∃ g, IsGreatest d30Divisibility d30ExerciseSubset g := by
  have hedges : d30ComputedCovers = d30HasseEdges := by
    ext p
    rcases p with ⟨a, b⟩
    fin_cases a <;> fin_cases b
    all_goals norm_num [d30ComputedCovers, d30HasseEdges, Covers, strictPart, d30Divisibility, d30Value]
    all_goals decide
  refine ⟨hedges, ?_, ?_, ?_, ?_, ?_⟩
  · intro u; fin_cases u <;> norm_num [IsUpperBound, d30ExerciseSubset, d30Divisibility, d30Value]
  · intro l; fin_cases l <;> norm_num [IsLowerBound, d30ExerciseSubset, d30Divisibility, d30Value]
  · intro x hx
    have hx' : x = 1 ∨ x = 2 ∨ x = 3 := by simpa [d30ExerciseSubset] using hx
    rcases hx' with rfl | rfl | rfl
    · constructor
      · constructor; simp [d30ExerciseSubset]
        rintro ⟨s, hs, hsl⟩
        have hs' : s = 1 ∨ s = 2 ∨ s = 3 := by simpa [d30ExerciseSubset] using hs
        rcases hs' with rfl | rfl | rfl <;> norm_num [strictPart, d30Divisibility, d30Value] at hsl
      · constructor; simp [d30ExerciseSubset]
        rintro ⟨s, hs, hls⟩
        have hs' : s = 1 ∨ s = 2 ∨ s = 3 := by simpa [d30ExerciseSubset] using hs
        rcases hs' with rfl | rfl | rfl <;> norm_num [strictPart, d30Divisibility, d30Value] at hls
    · constructor
      · constructor; simp [d30ExerciseSubset]
        rintro ⟨s, hs, hsl⟩
        have hs' : s = 1 ∨ s = 2 ∨ s = 3 := by simpa [d30ExerciseSubset] using hs
        rcases hs' with rfl | rfl | rfl <;> norm_num [strictPart, d30Divisibility, d30Value] at hsl
      · constructor; simp [d30ExerciseSubset]
        rintro ⟨s, hs, hls⟩
        have hs' : s = 1 ∨ s = 2 ∨ s = 3 := by simpa [d30ExerciseSubset] using hs
        rcases hs' with rfl | rfl | rfl <;> norm_num [strictPart, d30Divisibility, d30Value] at hls
    · constructor
      · constructor; simp [d30ExerciseSubset]
        rintro ⟨s, hs, hsl⟩
        have hs' : s = 1 ∨ s = 2 ∨ s = 3 := by simpa [d30ExerciseSubset] using hs
        rcases hs' with rfl | rfl | rfl <;> norm_num [strictPart, d30Divisibility, d30Value] at hsl
      · constructor; simp [d30ExerciseSubset]
        rintro ⟨s, hs, hls⟩
        have hs' : s = 1 ∨ s = 2 ∨ s = 3 := by simpa [d30ExerciseSubset] using hs
        rcases hs' with rfl | rfl | rfl <;> norm_num [strictPart, d30Divisibility, d30Value] at hls
  · rintro ⟨l, hl⟩
    have hmem : l = 1 ∨ l = 2 ∨ l = 3 := by simpa [d30ExerciseSubset] using hl.1
    have h2 := hl.2 1 (by norm_num [d30ExerciseSubset])
    have h3 := hl.2 2 (by norm_num [d30ExerciseSubset])
    rcases hmem with rfl | rfl | rfl
    · norm_num [d30Divisibility, d30Value] at h3
    · norm_num [d30Divisibility, d30Value] at h2
    · norm_num [d30Divisibility, d30Value] at h2
  · rintro ⟨g, hg⟩
    have hmem : g = 1 ∨ g = 2 ∨ g = 3 := by simpa [d30ExerciseSubset] using hg.1
    have h2 := hg.2 1 (by norm_num [d30ExerciseSubset])
    have h3 := hg.2 2 (by norm_num [d30ExerciseSubset])
    rcases hmem with rfl | rfl | rfl
    · norm_num [d30Divisibility, d30Value] at h3
    · norm_num [d30Divisibility, d30Value] at h2
    · norm_num [d30Divisibility, d30Value] at h2

set_option maxHeartbeats 200000

/-! ## The powerset of two elements and the real interval -/

abbrev powerTwoValue (i : Fin 4) : Finset (Fin 2) :=
  if i.val = 0 then ∅ else if i.val = 1 then {0} else if i.val = 2 then {1} else {0, 1}
abbrev powerTwoOrder : Relation (Fin 4) (Fin 4) := {p | powerTwoValue p.1 ⊆ powerTwoValue p.2}
def powerTwoHasseEdges : Set (Fin 4 × Fin 4) := {(0, 1), (0, 2), (1, 3), (2, 3)}
abbrev powerTwoComputedCovers : Set (Fin 4 × Fin 4) := {p | Covers powerTwoOrder p.1 p.2}
def powerTwoMiddleFamily : Set (Fin 4) := {1, 2}

set_option maxHeartbeats 1000000
theorem powerset_two_hasse_edges : powerTwoComputedCovers = powerTwoHasseEdges := by
  ext p
  rcases p with ⟨a, b⟩
  fin_cases a <;> fin_cases b
  all_goals norm_num [powerTwoComputedCovers, powerTwoHasseEdges, Covers, strictPart, powerTwoOrder, powerTwoValue]
  all_goals decide
set_option maxHeartbeats 200000

/-- The two-element powerset is a four-node lattice, and the open unit interval has bounds but neither endpoint as an extremum. -/
@[book_ref "co3-ex-powerset-reals"]
theorem powerset_two_and_open_interval_extrema :
    IsLattice (@subsetRelation (Fin 2)) ∧ powerTwoComputedCovers = powerTwoHasseEdges ∧
      (∀ x ∈ powerTwoMiddleFamily, IsMinimal powerTwoOrder powerTwoMiddleFamily x ∧
        IsMaximal powerTwoOrder powerTwoMiddleFamily x) ∧
      (IsLowerBound powerTwoOrder powerTwoMiddleFamily 0 ∧
        IsUpperBound powerTwoOrder powerTwoMiddleFamily 3) ∧
      (¬ ∃ x, IsLeast powerTwoOrder powerTwoMiddleFamily x) ∧
      (¬ ∃ x, IsGreatest powerTwoOrder powerTwoMiddleFamily x) ∧
      (¬ ∃ l, IsLeast realLeRelation (Set.Ioo (0 : ℝ) 1) l) ∧
      ¬ ∃ g, IsGreatest realLeRelation (Set.Ioo (0 : ℝ) 1) g := by
  have hmin1 : IsMinimal powerTwoOrder powerTwoMiddleFamily 1 := by
    refine ⟨by simp [powerTwoMiddleFamily], ?_⟩
    rintro ⟨s, hs, hstrict⟩
    have hs' : s = 1 ∨ s = 2 := by simpa [powerTwoMiddleFamily] using hs
    rcases hs' with hs' | hs'
    · subst s; norm_num [strictPart, powerTwoOrder, powerTwoValue] at hstrict
    · subst s; norm_num [strictPart, powerTwoOrder, powerTwoValue] at hstrict
  have hmax1 : IsMaximal powerTwoOrder powerTwoMiddleFamily 1 := by
    refine ⟨by simp [powerTwoMiddleFamily], ?_⟩
    rintro ⟨s, hs, hstrict⟩
    have hs' : s = 1 ∨ s = 2 := by simpa [powerTwoMiddleFamily] using hs
    rcases hs' with hs' | hs'
    · subst s; norm_num [strictPart, powerTwoOrder, powerTwoValue] at hstrict
    · subst s; norm_num [strictPart, powerTwoOrder, powerTwoValue] at hstrict
  have hmin2 : IsMinimal powerTwoOrder powerTwoMiddleFamily 2 := by
    refine ⟨by simp [powerTwoMiddleFamily], ?_⟩
    rintro ⟨s, hs, hstrict⟩
    have hs' : s = 1 ∨ s = 2 := by simpa [powerTwoMiddleFamily] using hs
    rcases hs' with hs' | hs'
    · subst s; norm_num [strictPart, powerTwoOrder, powerTwoValue] at hstrict
    · subst s; norm_num [strictPart, powerTwoOrder, powerTwoValue] at hstrict
  have hmax2 : IsMaximal powerTwoOrder powerTwoMiddleFamily 2 := by
    refine ⟨by simp [powerTwoMiddleFamily], ?_⟩
    rintro ⟨s, hs, hstrict⟩
    have hs' : s = 1 ∨ s = 2 := by simpa [powerTwoMiddleFamily] using hs
    rcases hs' with hs' | hs'
    · subst s; norm_num [strictPart, powerTwoOrder, powerTwoValue] at hstrict
    · subst s; norm_num [strictPart, powerTwoOrder, powerTwoValue] at hstrict
  refine ⟨powerset_is_lattice (Fin 2), powerset_two_hasse_edges, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x = 1 ∨ x = 2 := by simpa [powerTwoMiddleFamily] using hx
    rcases hx' with hx' | hx'
    · subst x; exact ⟨hmin1, hmax1⟩
    · subst x; exact ⟨hmin2, hmax2⟩
  · constructor
    · intro x hx
      change powerTwoValue 0 ⊆ powerTwoValue x
      simp [powerTwoValue]
    · intro x hx
      change powerTwoValue x ⊆ powerTwoValue 3
      fin_cases x <;> simp [powerTwoValue]
  · rintro ⟨x, hx⟩
    have hx' : x = 1 ∨ x = 2 := by simpa [powerTwoMiddleFamily] using hx.1
    rcases hx' with rfl | rfl
    · have hnot : ((1 : Fin 4), 2) ∉ powerTwoOrder := by norm_num [powerTwoOrder, powerTwoValue]
      exact hnot (hx.2 2 (by simp [powerTwoMiddleFamily]))
    · have hnot : ((2 : Fin 4), 1) ∉ powerTwoOrder := by norm_num [powerTwoOrder, powerTwoValue]
      exact hnot (hx.2 1 (by simp [powerTwoMiddleFamily]))
  · rintro ⟨x, hx⟩
    have hx' : x = 1 ∨ x = 2 := by simpa [powerTwoMiddleFamily] using hx.1
    rcases hx' with rfl | rfl
    · have hnot : ((2 : Fin 4), 1) ∉ powerTwoOrder := by norm_num [powerTwoOrder, powerTwoValue]
      exact hnot (hx.2 2 (by simp [powerTwoMiddleFamily]))
    · have hnot : ((1 : Fin 4), 2) ∉ powerTwoOrder := by norm_num [powerTwoOrder, powerTwoValue]
      exact hnot (hx.2 1 (by simp [powerTwoMiddleFamily]))
  · rintro ⟨l, hl⟩
    have hm : 0 < l := hl.1.1
    have hlt : l < 1 := hl.1.2
    have hhalf : l / 2 ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> linarith
    have hsmall := hl.2 (l / 2) hhalf
    change l ≤ l / 2 at hsmall
    linarith
  · rintro ⟨g, hg⟩
    have hgt : 0 < g := hg.1.1
    have hlt : g < 1 := hg.1.2
    have hbig : (g + 1) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> linarith
    have hlarge := hg.2 ((g + 1) / 2) hbig
    change (g + 1) / 2 ≤ g at hlarge
    linarith






end Foundations.RelationsAndOrders

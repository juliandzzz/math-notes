module

public import Mathlib.Order.Closure
public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.Zorn
public import Mathlib.Order.WellFounded
public import Mathlib
public meta import WebMeta


/-
Copyright: Part V notes.
-/


@[expose]
public section

/-!
# Order theory: closure operators, Knaster–Tarski, well-foundedness

Checked companions to Part II's Extended Note F. The file does not develop
order theory from scratch: mathlib already has preorders, lattices, Galois
connections and the fixed-point theorems. What is here is the exact bridge from
the textbook's statements to those interfaces, so that a displayed declaration
and the prose around it cannot drift apart.

The `p5-order-galois` and `p5-order-tarski` regions are displayed in Part II's
Extended Note F. The `p5-order-wellfounded` region is retained as a checked
companion source but is not displayed there:

* `p5-order-galois` — a Galois connection yields a closure operator;
* `p5-order-tarski` — least and greatest fixed points of a monotone map;
* `p5-order-wellfounded` — well-founded induction and Zorn's maximal element.
-/

namespace Categories.OrderTheory

/-! ## Galois connections and closure operators -/

-- BEGIN: p5-order-galois

section Galois

variable {α β : Type*}

/-- The closure operator attached to a Galois connection `l ⊣ u` is
`x ↦ u (l x)`.  The adjunction implies all three closure-operator laws
(monotonicity, inflationarity, and idempotence), packaged here as a
`ClosureOperator` definition. -/
def galoisClosure [PartialOrder α] [Preorder β]
    {l : α → β} {u : β → α} (gc : GaloisConnection l u) : ClosureOperator α :=
  gc.closureOperator

/-- The closure of `x` is `u (l x)`: the right adjoint applied to the image of
`x` under the left adjoint. -/
theorem galoisClosure_apply [PartialOrder α] [Preorder β]
    {l : α → β} {u : β → α} (gc : GaloisConnection l u) (x : α) :
    galoisClosure gc x = u (l x) :=
  GaloisConnection.closureOperator_apply gc x

/-- Every element lies below its closure.  This is the `le_closure` law,
obtained here from the connection rather than assumed. -/
theorem le_galoisClosure [PartialOrder α] [Preorder β]
    {l : α → β} {u : β → α} (gc : GaloisConnection l u) (x : α) :
    x ≤ galoisClosure gc x :=
  (galoisClosure gc).le_closure x

end Galois

-- END: p5-order-galois

/-! ## Knaster–Tarski fixed points -/

-- BEGIN: p5-order-tarski

section Tarski

variable {α : Type*} [CompleteLattice α]

/-- The least fixed point of a monotone map is a fixed point, and it is below
every pre-fixed point.  Both halves are the content of the Knaster–Tarski
theorem for the least fixed point; the greatest fixed point is dual. -/
theorem tarski_lfp (f : α →o α) :
    f (OrderHom.lfp f) = OrderHom.lfp f ∧
      ∀ a : α, f a ≤ a → OrderHom.lfp f ≤ a :=
  ⟨f.map_lfp, fun _a ha => f.lfp_le ha⟩

/-- The greatest fixed point of a monotone map is a fixed point, and it is
above every post-fixed point. -/
theorem tarski_gfp (f : α →o α) :
    f (OrderHom.gfp f) = OrderHom.gfp f ∧
      ∀ a : α, a ≤ f a → a ≤ OrderHom.gfp f :=
  ⟨f.map_gfp, fun _a ha => f.le_gfp ha⟩

end Tarski

-- END: p5-order-tarski

/-! ## Well-foundedness and Zorn -/

-- BEGIN: p5-order-wellfounded

section WellFounded

/-- Well-founded induction: to prove `C x` for every `x`, it is enough to prove
it for an arbitrary `x` under the hypothesis that it holds for every
predecessor `y` with `r y x`.  No totality of `r` is assumed. -/
theorem wf_induction {α : Type*} {r : α → α → Prop} (h : WellFounded r)
    {C : α → Prop} (step : ∀ x, (∀ y, r y x → C y) → C x) : ∀ x, C x :=
  fun x => h.induction x step

/-- Zorn's lemma in the form used in Part II's Extended Note F: a nonempty
preorder in which
every nonempty chain has an upper bound has a maximal element.  The hypothesis
is stated for nonempty chains, and `Nonempty α` is not derivable from it, so it
is a separate assumption. -/
theorem zorn_maximal {α : Type*} [Preorder α] [Nonempty α]
    (h : ∀ c : Set α, IsChain (· ≤ ·) c → c.Nonempty → BddAbove c) :
    ∃ m : α, IsMax m :=
  zorn_le_nonempty h

end WellFounded

-- END: p5-order-wellfounded

end Categories.OrderTheory



@[expose] public section

set_option linter.style.haveILetI false

namespace Categories.OrderTheory

open Set
universe u v

abbrev BinaryRelation (α : Type u) := α → α → Prop

def IsReflexiveRelation {α : Type u} (r : BinaryRelation α) : Prop := ∀ a, r a a
def IsIrreflexiveRelation {α : Type u} (r : BinaryRelation α) : Prop := ∀ a, ¬ r a a
def IsSymmetricRelation {α : Type u} (r : BinaryRelation α) : Prop := ∀ ⦃a b⦄, r a b → r b a
def IsAntisymmetricRelation {α : Type u} (r : BinaryRelation α) : Prop := ∀ ⦃a b⦄, r a b → r b a → a = b
def IsTransitiveRelation {α : Type u} (r : BinaryRelation α) : Prop := ∀ ⦃a b c⦄, r a b → r b c → r a c
def IsAsymmetricRelation {α : Type u} (r : BinaryRelation α) : Prop := ∀ ⦃a b⦄, r a b → ¬ r b a

/-- The six basic relation properties, kept as six predicates rather than imposed as hypotheses. -/
@[book_ref "extF-def-relation"]
def RelationPropertyPredicates {α : Type u} (r : BinaryRelation α) : Prop × Prop × Prop × Prop × Prop × Prop :=
  (IsReflexiveRelation r, IsIrreflexiveRelation r, IsSymmetricRelation r,
    IsAntisymmetricRelation r, IsTransitiveRelation r, IsAsymmetricRelation r)

def IsStrictPartialOrder {α : Type u} (r : BinaryRelation α) : Prop :=
  IsIrreflexiveRelation r ∧ IsTransitiveRelation r

def IsStrictTotalOrder {α : Type u} (r : BinaryRelation α) : Prop :=
  IsStrictPartialOrder r ∧ ∀ a b, a ≠ b → r a b ∨ r b a

/-- Strict partial orders are irreflexive and transitive; strict total orders also compare distinct points. -/
@[book_ref "extF-def-order"]
def StrictOrderConventions {α : Type u} (r : BinaryRelation α) : Prop × Prop :=
  (IsStrictPartialOrder r, IsStrictTotalOrder r)

/-- Order-reversing maps, alongside Mathlib's `Monotone` order-preserving maps. -/
@[book_ref "extF-def-monotone"]
def MonotonicityNotions {α : Type u} {β : Type v} [Preorder α] [Preorder β] (f : α → β) : Prop × Prop :=
  (Monotone f, Antitone f)

abbrev DualOrder (α : Type u) := OrderDual α

def CoverRelation {α : Type u} [PartialOrder α] (x y : α) : Prop :=
  x < y ∧ ∀ z, ¬ (x < z ∧ z < y)

def HasseEdges {α : Type u} [PartialOrder α] : Set (α × α) :=
  {p | CoverRelation p.1 p.2}
def DualHasseEdges {α : Type u} [PartialOrder α] : Set (α × α) :=
  {p | CoverRelation p.2 p.1}

structure DualOrderHasseDiagram (α : Type u) [PartialOrder α] [Finite α] where
  dualOrder : Type u
  coverEdges : Set (α × α)
  dualCoverEdges : Set (α × α)

/-- The reversed order and the cover-edge sets defining the two finite Hasse diagrams. -/
@[book_ref "extF-def-dual"]
def dualOrderHasseDiagram (α : Type u) [PartialOrder α] [Finite α] : DualOrderHasseDiagram α :=
  ⟨OrderDual α, HasseEdges (α := α), DualHasseEdges (α := α)⟩

def IsUpperBoundFor {α : Type u} [Preorder α] (S : Set α) (b : α) : Prop := ∀ s ∈ S, s ≤ b
def IsLowerBoundFor {α : Type u} [Preorder α] (S : Set α) (b : α) : Prop := ∀ s ∈ S, b ≤ s
def IsBoundedAboveFor {α : Type u} [Preorder α] (S : Set α) : Prop := ∃ b, IsUpperBoundFor S b
def IsBoundedBelowFor {α : Type u} [Preorder α] (S : Set α) : Prop := ∃ b, IsLowerBoundFor S b
def IsBoundedSet {α : Type u} [Preorder α] (S : Set α) : Prop := IsBoundedAboveFor S ∧ IsBoundedBelowFor S

/-- Upper/lower-bound predicates and the derived notions of boundedness for a subset. -/
@[book_ref "extF-def-bounds"]
def BoundsNotions {α : Type u} [Preorder α] (S : Set α) :
    (α → Prop) × (α → Prop) × Prop × Prop × Prop :=
  (IsUpperBoundFor S, IsLowerBoundFor S, IsBoundedAboveFor S, IsBoundedBelowFor S, IsBoundedSet S)

def IsLeastIn {α : Type u} [Preorder α] (S : Set α) (a : α) : Prop := a ∈ S ∧ ∀ b ∈ S, a ≤ b
def IsGreatestIn {α : Type u} [Preorder α] (S : Set α) (a : α) : Prop := a ∈ S ∧ ∀ b ∈ S, b ≤ a
def IsMinimalIn {α : Type u} [PartialOrder α] (S : Set α) (a : α) : Prop :=
  a ∈ S ∧ ∀ b ∈ S, b ≤ a → a ≤ b
def IsMaximalIn {α : Type u} [PartialOrder α] (S : Set α) (a : α) : Prop :=
  a ∈ S ∧ ∀ b ∈ S, a ≤ b → b ≤ a

/-- Least, greatest, minimal, and maximal elements of a subset. -/
@[book_ref "extF-def-extremal"]
def ExtremalNotions {α : Type u} [PartialOrder α] (S : Set α) :
    (α → Prop) × (α → Prop) × (α → Prop) × (α → Prop) :=
  (IsLeastIn S, IsGreatestIn S, IsMinimalIn S, IsMaximalIn S)

def IsInfimumOf {α : Type u} [Preorder α] (S : Set α) (m : α) : Prop :=
  IsLowerBoundFor S m ∧ ∀ b, IsLowerBoundFor S b → b ≤ m
def IsSupremumOf {α : Type u} [Preorder α] (S : Set α) (m : α) : Prop :=
  IsUpperBoundFor S m ∧ ∀ b, IsUpperBoundFor S b → m ≤ b

/-- Infima and suprema are greatest lower bounds and least upper bounds. -/
@[book_ref "extF-def-infsup"]
def InfimumSupremumNotions {α : Type u} [Preorder α] (S : Set α) :
    (α → Prop) × (α → Prop) := (IsInfimumOf S, IsSupremumOf S)

@[book_ref "extF-prop-unique-extrema"]
theorem least_greatest_infimum_supremum_unique {α : Type u} [PartialOrder α] (S : Set α) :
    (∀ l l', IsLeastIn S l → IsLeastIn S l' → l = l') ∧
      (∀ g g', IsGreatestIn S g → IsGreatestIn S g' → g = g') ∧
      (∀ m m', IsInfimumOf S m → IsInfimumOf S m' → m = m') ∧
      ∀ s s', IsSupremumOf S s → IsSupremumOf S s' → s = s' := by
  constructor
  · intro l l' hl hl'
    exact le_antisymm (hl.2 l' hl'.1) (hl'.2 l hl.1)
  constructor
  · intro g g' hg hg'
    exact le_antisymm (hg'.2 g hg.1) (hg.2 g' hg'.1)
  constructor
  · intro m m' hm hm'
    exact le_antisymm (hm'.2 m hm.1) (hm.2 m' hm'.1)
  · intro s s' hs hs'
    exact le_antisymm (hs.2 s' hs'.1) (hs'.2 s hs.1)

def IsMeetSemilatticeOrder (α : Type u) [PartialOrder α] : Prop :=
  ∀ x y : α, ∃ m, IsInfimumOf ({x, y} : Set α) m
def IsJoinSemilatticeOrder (α : Type u) [PartialOrder α] : Prop :=
  ∀ x y : α, ∃ j, IsSupremumOf ({x, y} : Set α) j
def IsLatticeOrder (α : Type u) [PartialOrder α] : Prop :=
  IsMeetSemilatticeOrder α ∧ IsJoinSemilatticeOrder α
def IsCompleteLatticeOrder (α : Type u) [PartialOrder α] : Prop :=
  ∀ S : Set α, (∃ m, IsInfimumOf S m) ∧ (∃ j, IsSupremumOf S j)

@[book_ref "extF-exer-complete-sup"]
theorem complete_lattice_iff_every_set_has_supremum (α : Type u) [PartialOrder α] :
    IsCompleteLatticeOrder α ↔ ∀ S : Set α, ∃ j, IsSupremumOf S j := by
  constructor
  · intro h S
    exact (h S).2
  · intro h S
    constructor
    · let lowerBounds : Set α := {b | IsLowerBoundFor S b}
      obtain ⟨m, hm⟩ := h lowerBounds
      refine ⟨m, ?_⟩
      constructor
      · intro s hs
        apply hm.2
        intro b hb
        exact hb s hs
      · intro b hb
        exact hm.1 b hb
    · exact h S

/-- Pairwise meets, pairwise joins, and arbitrary infima and suprema. -/
@[book_ref "extF-def-lattice"]
def LatticeNotions (α : Type u) [PartialOrder α] :
    Prop × Prop × Prop × Prop :=
  (IsMeetSemilatticeOrder α, IsJoinSemilatticeOrder α, IsLatticeOrder α, IsCompleteLatticeOrder α)

def HasLeastElement (α : Type u) [PartialOrder α] : Prop := ∃ b : α, ∀ x, b ≤ x
def HasGreatestElement (α : Type u) [PartialOrder α] : Prop := ∃ t : α, ∀ x, x ≤ t
def IsBoundedPoset (α : Type u) [PartialOrder α] : Prop := HasLeastElement α ∧ HasGreatestElement α
def IsBoundedLatticeOrder (α : Type u) [PartialOrder α] : Prop := IsLatticeOrder α ∧ IsBoundedPoset α

/-- A bounded poset has a least and a greatest element; a bounded lattice additionally is a lattice. -/
@[book_ref "extF-def-bounded"]
def BoundedOrderNotions (α : Type u) [PartialOrder α] : Prop × Prop :=
  (IsBoundedPoset α, IsBoundedLatticeOrder α)

@[book_ref "extF-thm-finite-complete"]
theorem nonempty_finite_lattice_is_complete (α : Type u) [Lattice α] [Finite α] [Nonempty α] :
    Nonempty (CompleteLattice α) := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  exact ⟨Fintype.toCompleteLatticeOfNonempty α⟩

def IsSublatticeSubset {L : Type u} [Lattice L] (S : Set L) : Prop :=
  S.Nonempty ∧ ∀ ⦃x y⦄, x ∈ S → y ∈ S → x ⊓ y ∈ S ∧ x ⊔ y ∈ S
def IsBoundedSublatticeSubset {L : Type u} [Lattice L] [OrderBot L] [OrderTop L] (S : Set L) : Prop :=
  IsSublatticeSubset S ∧ (⊥ : L) ∈ S ∧ (⊤ : L) ∈ S
def IsLatticeHomomorphism {L : Type u} {M : Type v} [Lattice L] [Lattice M] (f : L → M) : Prop :=
  ∀ x y, f (x ⊓ y) = f x ⊓ f y ∧ f (x ⊔ y) = f x ⊔ f y
def IsBoundedLatticeHomomorphism {L : Type u} {M : Type v} [Lattice L] [OrderBot L] [OrderTop L]
    [Lattice M] [OrderBot M] [OrderTop M]
    (f : L → M) : Prop := IsLatticeHomomorphism f ∧ f ⊥ = ⊥ ∧ f ⊤ = ⊤
def IsLatticeIsomorphism {L : Type u} {M : Type v} [Lattice L] [Lattice M] (f : L → M) : Prop :=
  Function.Bijective f ∧ ∃ g : M → L, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
    IsLatticeHomomorphism f ∧ IsLatticeHomomorphism g

/-- Sublattices and lattice homomorphisms preserve the operations stated in the chapter. -/
@[book_ref "extF-def-sublattice"]
def SublatticeAndHomomorphismNotions {L : Type u} {M : Type v} [Lattice L] [Lattice M]
    (S : Set L) (f : L → M) : Prop × Prop × Prop :=
  (IsSublatticeSubset S, IsLatticeHomomorphism f, IsLatticeIsomorphism f)

def IsDistributiveLatticeLaw (α : Type u) [Lattice α] : Prop :=
  ∀ x y z : α, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)
def IsModularLatticeLaw (α : Type u) [Lattice α] : Prop :=
  ∀ ⦃x y : α⦄, x ≤ y → ∀ z, x ⊔ (z ⊓ y) = (x ⊔ z) ⊓ y

/-- Distributivity and the modular identity as predicates on a lattice. -/
@[book_ref "extF-def-distributive-modular"]
def DistributiveAndModularNotions {α : Type u} [Lattice α] : Prop × Prop :=
  (IsDistributiveLatticeLaw α, IsModularLatticeLaw α)

@[book_ref "extF-prop-distributive-modular"]
theorem distributive_lattices_are_modular (α : Type u) [DistribLattice α] : IsModularLatticeLaw α := by
  intro x y hxy z
  calc
    x ⊔ z ⊓ y = (x ⊔ z) ⊓ (x ⊔ y) := by simpa using (sup_inf_left x z y)
    _ = (x ⊔ z) ⊓ y := by rw [sup_eq_right.mpr hxy]

def IsBooleanAlgebraLaw (α : Type u) [Lattice α] [OrderBot α] [OrderTop α] : Prop :=
  IsDistributiveLatticeLaw α ∧ ∀ x : α, ∃ y, x ⊓ y = ⊥ ∧ x ⊔ y = ⊤
def IsHeytingImplication (α : Type u) [Lattice α] [OrderBot α] [OrderTop α] (imp : α → α → α) : Prop :=
  ∀ x y z : α, z ≤ imp x y ↔ z ⊓ x ≤ y
def HasHeytingOperation (α : Type u) [Lattice α] [OrderBot α] [OrderTop α] : Prop :=
  ∃ imp, IsHeytingImplication α imp

/-- Boolean complementation and Heyting implication are recorded by their defining laws. -/
@[book_ref "extF-def-boolean-heyting"]
def BooleanAndHeytingNotions (α : Type u) [Lattice α] [OrderBot α] [OrderTop α] : Prop × Prop :=
  (IsBooleanAlgebraLaw α, HasHeytingOperation α)

@[book_ref "extF-lem-complement-unique"]
theorem boolean_complement_unique {α : Type u} [BooleanAlgebra α] (x y : α)
    (h₁ : x ⊓ y = ⊥) (h₂ : x ⊔ y = ⊤) : y = xᶜ := by
  exact (IsCompl.of_eq h₁ h₂).compl_eq.symm

@[book_ref "extF-prop-demorgan"]
theorem boolean_de_morgan {α : Type u} [BooleanAlgebra α] (x y : α) :
    (x ⊓ y)ᶜ = xᶜ ⊔ yᶜ ∧ (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ := by
  constructor
  · exact compl_inf
  · exact compl_sup

@[book_ref "extF-def-galois"]
abbrev GaloisConnectionNotion {α : Type u} {β : Type v} [Preorder α] [Preorder β]
    (l : α → β) (u : β → α) : Prop := GaloisConnection l u

@[book_ref "extF-thm-galois-closure"]
theorem galois_connections_and_closure_operators {α : Type u} {β : Type v}
    [PartialOrder α] [Preorder β] {l : α → β} {u : β → α} (gc : GaloisConnection l u) :
    (∀ x, gc.closureOperator x = u (l x)) ∧
      (∀ x y, x ≤ y → gc.closureOperator x ≤ gc.closureOperator y) ∧
      (∀ x, x ≤ gc.closureOperator x) ∧
      (∀ x, gc.closureOperator (gc.closureOperator x) = gc.closureOperator x) ∧
      ∀ c : ClosureOperator α, GaloisConnection c.toCloseds (↑) ∧ c.gi.gc.closureOperator = c := by
  refine ⟨fun _ => rfl, gc.closureOperator.monotone, gc.closureOperator.le_closure,
    gc.closureOperator.idempotent, fun c => ⟨c.gi.gc, closureOperator_gi_self c⟩⟩

def FixedPointsSet {α : Type u} (f : α → α) : Set α := {x | f x = x}

def IsClosureOperatorLaw {α : Type u} [Preorder α] (c : α → α) : Prop :=
  Monotone c ∧ (∀ x, x ≤ c x) ∧ (∀ x, c (c x) = c x)
def IsInteriorOperatorLaw {α : Type u} [Preorder α] (i : α → α) : Prop :=
  Monotone i ∧ (∀ x, i x ≤ x) ∧ (∀ x, i (i x) = i x)
def IsClosureSystem {α : Type u} [CompleteLattice α] (C : Set α) : Prop :=
  ∀ S : Set α, S ⊆ C → sInf S ∈ C

/-- Closure, interior, and closure-system laws, with arbitrary infima including the empty one. -/
@[book_ref "extF-def-closure-system"]
def ClosureSystemNotions {α : Type u} [CompleteLattice α]
    (c i : α → α) (C : Set α) : Prop × Prop × Prop :=
  (IsClosureOperatorLaw c, IsInteriorOperatorLaw i, IsClosureSystem C)

theorem closureOperator_fixedPoints_isClosureSystem {α : Type u} [CompleteLattice α]
    (c : ClosureOperator α) : IsClosureSystem (FixedPointsSet c) := by
  intro S hS
  change c (sInf S) = sInf S
  apply le_antisymm
  · apply le_sInf
    intro x hx
    have hmono := c.monotone (sInf_le hx)
    rw [hS hx] at hmono
    exact hmono
  · exact c.le_closure _

theorem closureOperator_eq_sInf_fixedAbove {α : Type u} [CompleteLattice α]
    (c : ClosureOperator α) (x : α) :
    c x = sInf {y | c y = y ∧ x ≤ y} := by
  apply le_antisymm
  · apply le_sInf
    intro y hy
    exact (c.monotone hy.2).trans_eq hy.1
  · exact sInf_le ⟨c.idempotent x, c.le_closure x⟩

noncomputable def closureFromSystem {α : Type u} [CompleteLattice α]
    (C : Set α) (hC : IsClosureSystem C) : ClosureOperator α where
  toFun x := sInf {y | y ∈ C ∧ x ≤ y}
  monotone' := by
    intro x y hxy
    apply le_sInf
    intro z hz
    apply sInf_le
    exact ⟨hz.1, hxy.trans hz.2⟩
  le_closure' := by
    intro x
    apply le_sInf
    intro y hy
    exact hy.2
  idempotent' := by
    intro x
    let A : Set α := {z | z ∈ C ∧ x ≤ z}
    have hAC : sInf A ∈ C := hC A (by intro y hy; exact hy.1)
    change sInf {y | y ∈ C ∧ sInf A ≤ y} = sInf A
    apply le_antisymm
    · exact sInf_le ⟨hAC, le_rfl⟩
    · apply le_sInf
      intro y hy
      exact hy.2

theorem closureFromSystem_mem {α : Type u} [CompleteLattice α]
    (C : Set α) (hC : IsClosureSystem C) (x : α) : closureFromSystem C hC x ∈ C := by
  change sInf {y | y ∈ C ∧ x ≤ y} ∈ C
  exact hC _ (by intro y hy; exact hy.1)

theorem closureFromSystem_isClosed_iff {α : Type u} [CompleteLattice α]
    (C : Set α) (hC : IsClosureSystem C) (x : α) :
    (closureFromSystem C hC).IsClosed x ↔ x ∈ C := by
  constructor
  · intro hx
    change closureFromSystem C hC x = x at hx
    have hclosed := closureFromSystem_mem C hC x
    simpa [hx] using hclosed
  · intro hx
    change sInf {y | y ∈ C ∧ x ≤ y} = x
    apply le_antisymm
    · exact sInf_le ⟨hx, le_rfl⟩
    · apply le_sInf
      intro y hy
      exact hy.2

theorem closureFromSystem_fixedPoints_apply {α : Type u} [CompleteLattice α]
    (c : ClosureOperator α) (x : α) :
    closureFromSystem (FixedPointsSet c) (closureOperator_fixedPoints_isClosureSystem c) x = c x := by
  change sInf {y | c y = y ∧ x ≤ y} = c x
  exact (closureOperator_eq_sInf_fixedAbove c x).symm

@[book_ref "extF-thm-closure-systems"]
theorem closure_operators_and_closure_systems_equivalent {α : Type u} [CompleteLattice α] :
    (∀ c : ClosureOperator α, IsClosureSystem (FixedPointsSet c) ∧
      (∀ x, c x = sInf {y | c y = y ∧ x ≤ y}) ∧
      ∀ x, closureFromSystem (FixedPointsSet c) (closureOperator_fixedPoints_isClosureSystem c) x = c x) ∧
      ∀ (C : Set α) (hC : IsClosureSystem C) (x : α),
        (closureFromSystem C hC).IsClosed x ↔ x ∈ C := by
  constructor
  · intro c
    exact ⟨closureOperator_fixedPoints_isClosureSystem c, closureOperator_eq_sInf_fixedAbove c,
      closureFromSystem_fixedPoints_apply c⟩
  · exact closureFromSystem_isClosed_iff

@[book_ref "extF-ex-generated-subgroup"]
theorem generated_subgroups_form_a_closure_system (G : Type u) [Group G] :
    GaloisConnection (Subgroup.closure : Set G → Subgroup G) (↑) ∧
      (∀ H : Subgroup G, Subgroup.closure (H : Set G) = H) ∧
      ∀ S : Set G, (Subgroup.closure S : Set G) = S ↔ ∃ H : Subgroup G, (H : Set G) = S := by
  constructor
  · exact (Subgroup.gi G).gc
  constructor
  · intro H
    simp
  · intro S
    constructor
    · intro h
      exact ⟨Subgroup.closure S, h⟩
    · rintro ⟨H, hH⟩
      ext x
      rw [← hH]
      simp

def PreFixedPointsSet {α : Type u} [Preorder α] (f : α → α) : Set α := {x | f x ≤ x}
def PostFixedPointsSet {α : Type u} [Preorder α] (f : α → α) : Set α := {x | x ≤ f x}

/-- Fixed, pre-fixed, and post-fixed points of a self-map of a preorder. -/
@[book_ref "extF-def-fixed-points"]
def FixedPointNotions {α : Type u} [Preorder α] (f : α → α) : Set α × Set α × Set α :=
  (FixedPointsSet f, PreFixedPointsSet f, PostFixedPointsSet f)

@[book_ref "extF-thm-tarski"]
theorem knaster_tarski {α : Type u} [CompleteLattice α] (f : α →o α) :
    f (OrderHom.lfp f) = OrderHom.lfp f ∧ f (OrderHom.gfp f) = OrderHom.gfp f ∧
      (∀ x, f x = x → OrderHom.lfp f ≤ x ∧ x ≤ OrderHom.gfp f) := by
  obtain ⟨hlfp, hlfp_le⟩ := Categories.OrderTheory.tarski_lfp f
  obtain ⟨hgfp, hgfp_ge⟩ := Categories.OrderTheory.tarski_gfp f
  refine ⟨hlfp, hgfp, ?_⟩
  intro x hx
  exact ⟨hlfp_le x hx.le, hgfp_ge x hx.ge⟩

@[book_ref "extF-prop-fixed-lattice"]
theorem fixed_points_form_complete_lattice {α : Type u} [CompleteLattice α] (f : α →o α) :
    Nonempty (CompleteLattice (Function.fixedPoints f)) :=
  ⟨fixedPoints.completeLattice f⟩

def IsDirectedSubset {α : Type u} [Preorder α] (D : Set α) : Prop :=
  D.Nonempty ∧ ∀ ⦃x y⦄, x ∈ D → y ∈ D → ∃ z ∈ D, x ≤ z ∧ y ≤ z
def IsCPO (α : Type u) [PartialOrder α] : Prop :=
  ∀ D : Set α, IsDirectedSubset D → ∃ s, IsSupremumOf D s
def IsPointedCPO (α : Type u) [PartialOrder α] : Prop := IsCPO α ∧ HasLeastElement α
def IsScottContinuousMap {α : Type u} {β : Type v} [PartialOrder α] [PartialOrder β] (f : α → β) : Prop :=
  Monotone f ∧ ∀ D s, IsDirectedSubset D → IsSupremumOf D s → IsSupremumOf (f '' D) (f s)

/-- Directed completeness, pointed directed completeness, and preservation of directed suprema. -/
@[book_ref "extF-def-cpo"]
def CpoAndScottContinuityNotions {α : Type u} {β : Type v} [PartialOrder α] [PartialOrder β]
    (f : α → β) : Prop × Prop × Prop :=
  (IsCPO α, IsPointedCPO α, IsScottContinuousMap f)

@[book_ref "extF-thm-wf-induction"]
theorem well_founded_induction_exact {α : Type u} {r : α → α → Prop} (h : WellFounded r)
    {C : α → Prop} (step : ∀ x, (∀ y, r y x → C y) → C x) : ∀ x, C x :=
  Categories.OrderTheory.wf_induction h step

@[book_ref "extF-thm-zorn"]
theorem zorn_maximal_element {α : Type u} [Preorder α] [Nonempty α]
    (h : ∀ c : Set α, IsChain (· ≤ ·) c → c.Nonempty → BddAbove c) : ∃ m : α, IsMax m :=
  Categories.OrderTheory.zorn_maximal h

@[book_ref "extF-ex-powerset"]
theorem powerset_complete_boolean_lattice (X : Type u) :
    Nonempty (CompleteBooleanAlgebra (Set X)) ∧ ∀ A B : Set X,
      (A ⊓ B = A ∩ B) ∧ (A ⊔ B = A ∪ B) ∧ (⊥ : Set X) = ∅ ∧ (⊤ : Set X) = Set.univ ∧
      ∀ 𝒜 : Set (Set X), sSup 𝒜 = ⋃₀ 𝒜 ∧ sInf 𝒜 = ⋂₀ 𝒜 := by
  constructor
  · exact ⟨inferInstance⟩
  · intro A B
    constructor
    · simp
    constructor
    · simp
    constructor
    · simp
    constructor
    · simp
    · intro 𝒜
      constructor <;> ext x <;> simp

@[book_ref "extF-ex-image-preimage"]
theorem image_preimage_galois_and_fiber_closure {X : Type u} {Y : Type v} (f : X → Y) :
    GaloisConnection (fun A : Set X => f '' A) (fun B : Set Y => f ⁻¹' B) ∧
      ∀ A : Set X, f ⁻¹' (f '' A) = A ↔ ∀ x ∈ A, ∀ y, f y = f x → y ∈ A := by
  constructor
  · intro A B
    show f '' A ⊆ B ↔ A ⊆ f ⁻¹' B
    exact Set.image_subset_iff
  · intro A
    constructor
    · intro h x hx y hxy
      have hy : y ∈ f ⁻¹' (f '' A) := by
        change f y ∈ f '' A
        exact ⟨x, hx, hxy.symm⟩
      rw [h] at hy
      exact hy
    · intro h
      ext y
      constructor
      · intro hy
        change f y ∈ f '' A at hy
        rcases hy with ⟨x, hx, hxy⟩
        exact h x hx y hxy.symm
      · intro hy
        change f y ∈ f '' A
        exact ⟨y, hy, rfl⟩

end Categories.OrderTheory

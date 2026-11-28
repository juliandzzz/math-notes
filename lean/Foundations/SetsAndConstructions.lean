module

public meta import WebMeta
public import Mathlib



@[expose]
public section

universe u v

namespace Foundations.SetsAndConstructions

variable {α : Type u}

/-- The sets whose elements are drawn from the fixed ambient set `U`. -/
@[book_ref "co2-def-set"]
def BoundedSet (U : Set α) : Type u := {A : Set α // A ⊆ U}

/-- Set-builder notation, with its comprehension bounded by `U`. -/
@[book_ref "co2-def-set"]
def boundedBuilder (U : Set α) (P : α → Prop) : Set α := {x | x ∈ U ∧ P x}

/-- Subset inclusion is the usual pointwise membership implication. -/
@[book_ref "co2-def-subset"]
def IsSubset (A B : Set α) : Prop := A ⊆ B

/-- Extensionality for two subsets of `U`, with membership tested in `U`. -/
@[book_ref "co2-thm-extensionality"]
theorem extensionality (U A B : Set α) (hA : A ⊆ U) (hB : B ⊆ U) :
    A = B ↔ ∀ x ∈ U, (x ∈ A ↔ x ∈ B) := by
  constructor
  · intro h x hxU
    rw [h]
  · intro h
    ext x
    by_cases hxU : x ∈ U
    · exact h x hxU
    · have hxA : x ∉ A := fun hx => hxU (hA hx)
      have hxB : x ∉ B := fun hx => hxU (hB hx)
      simp [hxA, hxB]

/-- Equality of sets is equivalent to inclusion in both directions. -/
@[book_ref "co2-prop-mutual-inclusion", book_ref "co2-exer-mutual-inclusion"]
theorem eq_iff_mutual_subset (A B : Set α) : A = B ↔ A ⊆ B ∧ B ⊆ A := by
  constructor
  · intro h
    subst B
    exact ⟨fun _ hx => hx, fun _ hx => hx⟩
  · rintro ⟨hAB, hBA⟩
    ext x
    exact ⟨fun hx => hAB hx, fun hx => hBA hx⟩

/-- Union restricted to the ambient universe, as in bounded separation. -/
@[book_ref "co2-def-union"]
def unionIn (U A B : Set α) : Set α := {x | x ∈ U ∧ (x ∈ A ∨ x ∈ B)}

/-- Intersection restricted to the ambient universe. -/
@[book_ref "co2-def-intersection"]
def intersectionIn (U A B : Set α) : Set α := {x | x ∈ U ∧ x ∈ A ∧ x ∈ B}

/-- Difference restricted to the ambient universe. -/
@[book_ref "co2-def-difference"]
def differenceIn (U A B : Set α) : Set α := {x | x ∈ U ∧ x ∈ A ∧ x ∉ B}

/-- Complement relative to the specified universe. -/
@[book_ref "co2-def-complement"]
def complementIn (U A : Set α) : Set α := {x | x ∈ U ∧ x ∉ A}

/-- The distributive laws for the universe-bounded operations. -/
@[book_ref "co2-thm-distributive"]
theorem distributiveLaws (U A B C : Set α) (_hA : A ⊆ U) (_hB : B ⊆ U) (_hC : C ⊆ U) :
    intersectionIn U A (unionIn U B C) =
        unionIn U (intersectionIn U A B) (intersectionIn U A C) ∧
      unionIn U A (intersectionIn U B C) =
        intersectionIn U (unionIn U A B) (unionIn U A C) := by
  constructor <;> ext x <;> simp [intersectionIn, unionIn] <;> tauto

/-- De Morgan's laws for complements relative to `U`. -/
@[book_ref "co2-thm-de-morgan"]
theorem deMorganLaws (U A B : Set α) (_hA : A ⊆ U) (_hB : B ⊆ U) :
    complementIn U (unionIn U A B) = intersectionIn U (complementIn U A) (complementIn U B) ∧
      complementIn U (intersectionIn U A B) = unionIn U (complementIn U A) (complementIn U B) := by
  constructor <;> ext x <;> simp [complementIn, unionIn, intersectionIn] <;> tauto

/-- The absorption identities for union and intersection. -/
@[book_ref "co2-prop-absorption"]
theorem absorptionLaws (U A B : Set α) (_hA : A ⊆ U) (_hB : B ⊆ U) :
    unionIn U A (intersectionIn U A B) = A ∧
      intersectionIn U A (unionIn U A B) = A := by
  constructor <;> ext x <;> simp [unionIn, intersectionIn] <;> tauto

/-- The power set of `A`, obtained by bounded separation inside `P(U)`. -/
@[book_ref "co2-def-power-set"]
def powerSetIn (U A : Set α) : Set (Set α) := {X | X ⊆ U ∧ X ⊆ A}

/-- Inclusion on the power set is reflexive, antisymmetric, and transitive. -/
@[book_ref "co2-prop-subset-order"]
theorem powerSetInclusionOrder (U A : Set α) :
    (∀ X ∈ powerSetIn U A, X ⊆ X) ∧
      (∀ X Y, X ∈ powerSetIn U A → Y ∈ powerSetIn U A → X ⊆ Y → Y ⊆ X → X = Y) ∧
      (∀ X Y Z, X ∈ powerSetIn U A → Y ∈ powerSetIn U A → Z ∈ powerSetIn U A →
        X ⊆ Y → Y ⊆ Z → X ⊆ Z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hX x hx
    exact hx
  · intro X Y hX hY hXY hYX
    ext x
    exact ⟨fun hx => hXY hx, fun hx => hYX hx⟩
  · intro X Y Z hX hY hZ hXY hYZ x hx
    exact hYZ (hXY hx)

/-- A two-element type used to calculate the power set example. -/
inductive PowerPoint where
  | p | q
  deriving DecidableEq, Repr

/-- The two-element set has exactly four subsets. -/
@[book_ref "co2-ex-powerset-two"]
theorem powerSetOfTwoPoints :
    powerSetIn (Set.univ : Set PowerPoint) ({PowerPoint.p, PowerPoint.q} : Set PowerPoint) =
      ({(∅ : Set PowerPoint), {PowerPoint.p}, {PowerPoint.q}, {PowerPoint.p, PowerPoint.q}} : Set (Set PowerPoint)) := by
  classical
  ext X
  constructor
  · rintro ⟨hU, hA⟩
    by_cases hp : PowerPoint.p ∈ X <;> by_cases hq : PowerPoint.q ∈ X
    · right; right; right
      ext x; cases x <;> simp [hp, hq]
    · right; left
      ext x; cases x <;> simp [hp, hq]
    · right; right; left
      ext x; cases x <;> simp [hp, hq]
    · left
      ext x; cases x <;> simp [hp, hq]
  · intro hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with hX | hX | hX | hX
    · subst X; constructor <;> intro x hx <;> simp_all
    · subst X; constructor <;> intro x hx <;> simp_all
    · subst X; constructor <;> intro x hx <;> simp_all
    · subst X; constructor <;> intro x hx <;> simp_all

/- The four-point universe used for the finite operations example. -/
inductive BasicOperationPoint where
  | a | b | c | d
  deriving DecidableEq, Repr

/-- The example's union, intersection, difference, and relative complement. -/
@[book_ref "co2-ex-basic-operations"]
theorem basicFiniteOperations :
    unionIn ({BasicOperationPoint.a, BasicOperationPoint.b, BasicOperationPoint.c, BasicOperationPoint.d} : Set BasicOperationPoint)
        ({BasicOperationPoint.a, BasicOperationPoint.c} : Set BasicOperationPoint)
        {BasicOperationPoint.c, BasicOperationPoint.d} = {BasicOperationPoint.a, BasicOperationPoint.c, BasicOperationPoint.d} ∧
      intersectionIn ({BasicOperationPoint.a, BasicOperationPoint.b, BasicOperationPoint.c, BasicOperationPoint.d} : Set BasicOperationPoint)
        ({BasicOperationPoint.a, BasicOperationPoint.c} : Set BasicOperationPoint)
        {BasicOperationPoint.c, BasicOperationPoint.d} = {BasicOperationPoint.c} ∧
      differenceIn ({BasicOperationPoint.a, BasicOperationPoint.b, BasicOperationPoint.c, BasicOperationPoint.d} : Set BasicOperationPoint)
        ({BasicOperationPoint.a, BasicOperationPoint.c} : Set BasicOperationPoint)
        {BasicOperationPoint.c, BasicOperationPoint.d} = {BasicOperationPoint.a} ∧
      complementIn ({BasicOperationPoint.a, BasicOperationPoint.b, BasicOperationPoint.c, BasicOperationPoint.d} : Set BasicOperationPoint)
        ({BasicOperationPoint.a, BasicOperationPoint.c} : Set BasicOperationPoint) = {BasicOperationPoint.b, BasicOperationPoint.d} := by
  constructor
  · ext x; cases x <;> simp [unionIn]
  · constructor
    · ext x; cases x <;> simp [intersectionIn]
    · constructor
      · ext x; cases x <;> simp [differenceIn]
      · ext x; cases x <;> simp [complementIn]

/-- An indexed family assigns a subset of `U` to each index. -/
@[book_ref "co2-def-indexed-family"]
def IndexedFamily (U : Set α) (I : Type v) : Type (max u v) :=
  {A : I → Set α // ∀ i, A i ⊆ U}

/-- The union of a family, with membership bounded by `U`. -/
@[book_ref "co2-def-arbitrary-union"]
def indexedUnion (U : Set α) {I : Type v} (A : IndexedFamily U I) : Set α :=
  {x | x ∈ U ∧ ∃ i, x ∈ A.1 i}

/-- The intersection of a family, with membership bounded by `U`. -/
@[book_ref "co2-def-arbitrary-intersection"]
def indexedIntersection (U : Set α) {I : Type v} (A : IndexedFamily U I) : Set α :=
  {x | x ∈ U ∧ ∀ i, x ∈ A.1 i}

/-- The unique family indexed by the empty type. -/
def emptyFamily (U : Set α) : IndexedFamily U PEmpty :=
  ⟨fun i => PEmpty.elim i, fun i => PEmpty.elim i⟩

/-- The empty family has empty union and intersection equal to `U`. -/
@[book_ref "co2-def-arbitrary-union", book_ref "co2-def-arbitrary-intersection"]
theorem emptyIndexedFamily (U : Set α) :
    indexedUnion U (emptyFamily U) = ∅ ∧ indexedIntersection U (emptyFamily U) = U := by
  constructor
  · ext x; simp [indexedUnion, emptyFamily]
  · ext x; simp [indexedIntersection, emptyFamily]

/-- A finite universe for the indexed-family calculation. -/
inductive IndexedPoint where
  | a | b | c | d
  deriving DecidableEq, Repr

/-- The three members of the finite indexed family. -/
def finiteIndexedFamily : IndexedFamily (Set.univ : Set IndexedPoint) (Fin 3) :=
  ⟨fun i => if i.val = 0 then {IndexedPoint.a, IndexedPoint.b}
    else if i.val = 1 then {IndexedPoint.b, IndexedPoint.c} else {IndexedPoint.b, IndexedPoint.d},
    by intro i x hx; trivial⟩

/-- The finite indexed-family example has the stated union and intersection. -/
@[book_ref "co2-ex-indexed"]
theorem finiteIndexedFamilyCalculation :
    indexedUnion (Set.univ : Set IndexedPoint) finiteIndexedFamily =
        ({IndexedPoint.a, IndexedPoint.b, IndexedPoint.c, IndexedPoint.d} : Set IndexedPoint) ∧
      indexedIntersection (Set.univ : Set IndexedPoint) finiteIndexedFamily = {IndexedPoint.b} := by
  constructor
  · ext x
    constructor
    · rintro ⟨_, i, hi⟩
      fin_cases i <;> (simp [finiteIndexedFamily] at hi ⊢; tauto)
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨Set.mem_univ _, ⟨⟨0, by decide⟩, by simp [finiteIndexedFamily]⟩⟩
      · exact ⟨Set.mem_univ _, ⟨⟨0, by decide⟩, by simp [finiteIndexedFamily]⟩⟩
      · exact ⟨Set.mem_univ _, ⟨⟨1, by decide⟩, by simp [finiteIndexedFamily]⟩⟩
      · exact ⟨Set.mem_univ _, ⟨⟨2, by decide⟩, by simp [finiteIndexedFamily]⟩⟩
  · ext x
    constructor
    · rintro ⟨_, hforall⟩
      have ha := hforall ⟨0, by decide⟩
      have hb := hforall ⟨1, by decide⟩
      have hc := hforall ⟨2, by decide⟩
      cases x <;> simp [finiteIndexedFamily] at ha hb hc ⊢
    · intro hx
      simp only [Set.mem_singleton_iff] at hx
      subst x
      constructor
      · exact Set.mem_univ _
      · intro i
        fin_cases i <;> simp [finiteIndexedFamily]

/-- A family of natural-number tails. -/
def naturalTailFamily : IndexedFamily (Set.univ : Set Nat) Nat :=
  ⟨fun n => {m | n ≤ m}, by intro n m hm; trivial⟩

/-- The union of the tails is `NN`, while their intersection is empty. -/
@[book_ref "co2-ex-indexed", book_ref "co2-exer-tail-family"]
theorem naturalTailsUnionIntersection :
    indexedUnion (Set.univ : Set Nat) naturalTailFamily = Set.univ ∧
      indexedIntersection (Set.univ : Set Nat) naturalTailFamily = ∅ := by
  constructor
  · ext m
    constructor
    · intro _; trivial
    · intro _
      exact ⟨Set.mem_univ _, ⟨0, by simp [naturalTailFamily]⟩⟩
  · ext m
    constructor
    · rintro ⟨_, hforall⟩
      have h := hforall (m + 1)
      simp [naturalTailFamily] at h
    · intro hm; simp at hm

/-- The Kuratowski ordered pair `{ {a}, {a,b} }`. -/
@[book_ref "co2-def-ordered-pair"]
def orderedPair (a b : α) : Set (Set α) := {{a}, {a, b}}

/-- The characteristic property of Kuratowski ordered pairs. -/
@[book_ref "co2-thm-pair-characterization"]
theorem orderedPair_eq_iff (a b c d : α) :
    orderedPair a b = orderedPair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have hInterAB : Set.sInter (orderedPair a b) = ({a} : Set α) := by
      ext x; simp [orderedPair]
    have hInterCD : Set.sInter (orderedPair c d) = ({c} : Set α) := by
      ext x; simp [orderedPair]
    have hUnionAB : Set.sUnion (orderedPair a b) = ({a, b} : Set α) := by
      ext x; simp [orderedPair]; tauto
    have hUnionCD : Set.sUnion (orderedPair c d) = ({c, d} : Set α) := by
      ext x; simp [orderedPair]; tauto
    have hInter : Set.sInter (orderedPair a b) = Set.sInter (orderedPair c d) := congrArg Set.sInter h
    have hUnion : Set.sUnion (orderedPair a b) = Set.sUnion (orderedPair c d) := congrArg Set.sUnion h
    have hFirst : ({a} : Set α) = {c} := hInterAB.symm.trans (hInter.trans hInterCD)
    have hac : a = c := Set.singleton_injective hFirst
    have hSecond : ({a, b} : Set α) = {c, d} := hUnionAB.symm.trans (hUnion.trans hUnionCD)
    have hbd : b = d := by
      subst c
      have hbd_or : b = a ∨ b = d := by
        have hbmem : b ∈ ({a, d} : Set α) := by rw [← hSecond]; simp
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hbmem
      rcases hbd_or with hba | hbd
      · have hdmem : d ∈ ({a, b} : Set α) := by rw [hSecond]; simp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hdmem
        rcases hdmem with hda | hdb
        · exact hba.trans hda.symm
        · exact hdb.symm
      · exact hbd
    exact ⟨hac, hbd⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A pair's intersection and union recover its coordinates when they agree. -/
inductive PairPoint where
  | zero | one
  deriving DecidableEq, Repr

/-- Reversed unequal coordinates give distinct pairs; equal coordinates collapse. -/
@[book_ref "co2-ex-kuratowski"]
theorem kuratowskiPairCalculations :
    orderedPair PairPoint.zero PairPoint.one ≠ orderedPair PairPoint.one PairPoint.zero ∧
      ({PairPoint.zero, PairPoint.one} : Set PairPoint) = {PairPoint.one, PairPoint.zero} ∧
      orderedPair PairPoint.zero PairPoint.zero = {{PairPoint.zero}} ∧
      Set.sInter (orderedPair PairPoint.zero PairPoint.zero) = {PairPoint.zero} ∧
      Set.sUnion (orderedPair PairPoint.zero PairPoint.zero) = {PairPoint.zero} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have heq := (orderedPair_eq_iff _ _ _ _).mp h
    cases heq.1
  · ext x; simp [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · ext X; simp [orderedPair]
  · ext x; simp [orderedPair]
  · ext x; simp [orderedPair]

/-- The Cartesian product as the set of Kuratowski ordered pairs. -/
@[book_ref "co2-def-product"]
def cartesianProduct (A B : Set α) : Set (Set (Set α)) :=
  {p | ∃ a ∈ A, ∃ b ∈ B, p = orderedPair a b}

/-- A typed index-value pair, encoded by the same Kuratowski construction. -/
def indexValuePair {ι : Type v} (i : ι) (x : α) : Set (Set (ι ⊕ α)) :=
  orderedPair (Sum.inl i) (Sum.inr x)

/-- A tuple is a set of index-value pairs with exactly one value per index. -/
@[book_ref "co2-def-product"]
def IsIndexedTuple {ι : Type v} (I : Set ι) (U : Set α)
    (t : Set (Set (Set (ι ⊕ α)))) : Prop :=
  t ⊆ {p | ∃ i ∈ I, ∃ x ∈ U, p = indexValuePair i x} ∧
    ∀ i ∈ I, ∃! x, x ∈ U ∧ indexValuePair i x ∈ t

/-- The set of all indexed tuples whose `i`th value belongs to `A i`. -/
@[book_ref "co2-def-product"]
def indexedProduct {ι : Type v} (I : Set ι) (U : Set α) (A : ι → Set α) :
    Set (Set (Set (Set (ι ⊕ α)))) :=
  {t | IsIndexedTuple I U t ∧
    (∀ i ∈ I, ∃! x, x ∈ A i ∧ indexValuePair i x ∈ t) ∧
    (∀ i ∈ I, ∀ x ∈ U, indexValuePair i x ∈ t → x ∈ A i)}

/-- The empty indexed product consists of the single empty tuple. -/
@[book_ref "co2-def-product"]
theorem emptyIndexedProduct (U : Set α) :
    indexedProduct (∅ : Set PEmpty) U (fun i : PEmpty => nomatch i) =
      ({(∅ : Set (Set (Set (PEmpty ⊕ α))))} : Set (Set (Set (Set (PEmpty ⊕ α))))) := by
  ext t
  constructor
  · intro ht
    have htEmpty : t ⊆ (∅ : Set (Set (Set (PEmpty ⊕ α)))) := by
      intro p hp
      have hp' := ht.1.1 hp
      simp at hp'
    have hEq : t = (∅ : Set (Set (Set (PEmpty ⊕ α)))) :=
      Set.Subset.antisymm htEmpty (Set.empty_subset _)
    simp [hEq]
  · intro ht
    simp only [Set.mem_singleton_iff] at ht
    subst t
    simp [indexedProduct, IsIndexedTuple, indexValuePair]

/-- Difference distributes over union in its subtracted argument. -/
@[book_ref "co2-prop-difference-union", book_ref "co2-exer-difference-union"]
theorem differenceOverUnion (U A B C : Set α) (_hA : A ⊆ U) (_hB : B ⊆ U) (_hC : C ⊆ U) :
    differenceIn U A (unionIn U B C) =
      intersectionIn U (differenceIn U A B) (differenceIn U A C) := by
  ext x
  simp [differenceIn, unionIn, intersectionIn]; tauto

/-- Power set commutes with binary intersection. -/
@[book_ref "co2-exer-powerset-intersection"]
theorem powerSetIntersection (U A B : Set α) :
    powerSetIn U (A ∩ B) = powerSetIn U A ∩ powerSetIn U B := by
  ext X
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨hU, hAB⟩
    exact ⟨⟨hU, fun x hx => (hAB hx).1⟩, ⟨hU, fun x hx => (hAB hx).2⟩⟩
  · rintro ⟨⟨hU, hA⟩, ⟨_, hB⟩⟩
    exact ⟨hU, fun x hx => ⟨hA hx, hB hx⟩⟩

/-- Difference over a union, restated with the chapter's bounded operations. -/
@[book_ref "co2-exer-difference-union"]
theorem differenceExerciseSolution (U A B C : Set α) (hA : A ⊆ U) (hB : B ⊆ U) (hC : C ⊆ U) :
    differenceIn U A (unionIn U B C) =
      intersectionIn U (differenceIn U A B) (differenceIn U A C) := differenceOverUnion U A B C hA hB hC

/- A rule on `U` is a function that maps every member of `U` back into `U`. -/
def RuleOn (U : Set α) : Type u := {s : α → α // ∀ x ∈ U, s x ∈ U}

/-- The closure-generating admissible subsets, including the ambient bound. -/
@[book_ref "co2-def-closure"]
def admissibleSubsets (U : Set α) (e : α) (s : RuleOn U) : Set (Set α) :=
  {B | B ⊆ U ∧ e ∈ B ∧ ∀ x ∈ U, x ∈ B → s.1 x ∈ B}

/-- The admissible-subset collection is nonempty because `U` is admissible. -/
@[book_ref "co2-def-closure"]
theorem admissibleSubsetsNonempty (U : Set α) (e : α) (s : RuleOn U) (he : e ∈ U) :
    ∃ B, B ∈ admissibleSubsets U e s := by
  refine ⟨U, ?_⟩
  refine ⟨fun _ hx => hx, he, ?_⟩
  intro x hxU _hxB
  exact s.2 x hxU

/-- The closure is the intersection of all admissible subsets. -/
@[book_ref "co2-def-closure"]
def generatedClosure (U : Set α) (e : α) (s : RuleOn U) : Set α :=
  ⋂₀ admissibleSubsets U e s

/-- The generated closure contains the seed, is closed under the rule, and is least. -/
@[book_ref "co2-thm-closure-minimal"]
theorem generatedClosureIsLeast (U : Set α) (e : α) (s : RuleOn U) (_he : e ∈ U) :
    e ∈ generatedClosure U e s ∧
      (∀ x ∈ U, x ∈ generatedClosure U e s → s.1 x ∈ generatedClosure U e s) ∧
      (∀ B, B ∈ admissibleSubsets U e s → generatedClosure U e s ⊆ B) := by
  constructor
  · change ∀ B, B ∈ admissibleSubsets U e s → e ∈ B
    intro B hB
    exact hB.2.1
  · constructor
    · intro x hxU hxClosure
      change ∀ B, B ∈ admissibleSubsets U e s → x ∈ B at hxClosure
      change ∀ B, B ∈ admissibleSubsets U e s → s.1 x ∈ B
      intro B hB
      exact hB.2.2 x hxU (hxClosure B hB)
    · intro B hB x hxClosure
      change ∀ C, C ∈ admissibleSubsets U e s → x ∈ C at hxClosure
      exact hxClosure B hB

/-- A finite universe used to calculate one generated closure. -/
inductive ClosurePoint where
  | a | b | c | d
  deriving DecidableEq, Repr

/-- The rule in the four-point closure example, viewed as a self-map of `U`. -/
def finiteClosureRule : RuleOn (Set.univ : Set ClosurePoint) :=
  ⟨fun x => match x with | .a => .b | .b => .c | .c => .c | .d => .d,
    by intro x hx; exact Set.mem_univ _⟩

/-- The closure of `a` under the rule `a ↦ b ↦ c ↦ c` is `{a,b,c}`. -/
@[book_ref "co2-ex-closure"]
theorem finiteGeneratedClosure :
    generatedClosure (Set.univ : Set ClosurePoint) ClosurePoint.a finiteClosureRule =
      ({ClosurePoint.a, ClosurePoint.b, ClosurePoint.c} : Set ClosurePoint) := by
  let step : RuleOn (Set.univ : Set ClosurePoint) := finiteClosureRule
  have hseed : ClosurePoint.a ∈ generatedClosure Set.univ ClosurePoint.a step :=
    (generatedClosureIsLeast Set.univ ClosurePoint.a step (Set.mem_univ _)).1
  have hclosed := (generatedClosureIsLeast Set.univ ClosurePoint.a step (Set.mem_univ _)).2.1
  have hadm : ({ClosurePoint.a, ClosurePoint.b, ClosurePoint.c} : Set ClosurePoint) ∈
      admissibleSubsets Set.univ ClosurePoint.a step := by
    constructor
    · intro x hx; exact Set.mem_univ x
    · constructor
      · simp
      · intro x hxU hxA
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxA
        rcases hxA with rfl | rfl | rfl <;> simp [step, finiteClosureRule]
  apply Set.Subset.antisymm
  · exact (generatedClosureIsLeast Set.univ ClosurePoint.a step (Set.mem_univ _)).2.2 _ hadm
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hseed
    · exact hclosed ClosurePoint.a (Set.mem_univ _) hseed
    · exact hclosed ClosurePoint.b (Set.mem_univ _) (hclosed ClosurePoint.a (Set.mem_univ _) hseed)

/-- A small universe with five named elements for the roster exercise. -/
inductive RosterPoint where
  | a | b | c | d | e
  deriving DecidableEq, Repr

/-- For the given five-element universe and two subsets, all four operations. -/
@[book_ref "co2-exer-compute-operations"]
theorem computeFiniteOperations :
    unionIn (Set.univ : Set RosterPoint) ({RosterPoint.a, RosterPoint.b, RosterPoint.c} : Set RosterPoint)
      {RosterPoint.b, RosterPoint.d} = {RosterPoint.a, RosterPoint.b, RosterPoint.c, RosterPoint.d} ∧
      intersectionIn (Set.univ : Set RosterPoint) ({RosterPoint.a, RosterPoint.b, RosterPoint.c} : Set RosterPoint)
        {RosterPoint.b, RosterPoint.d} = {RosterPoint.b} ∧
      differenceIn (Set.univ : Set RosterPoint) ({RosterPoint.a, RosterPoint.b, RosterPoint.c} : Set RosterPoint)
        {RosterPoint.b, RosterPoint.d} = {RosterPoint.a, RosterPoint.c} ∧
      complementIn (Set.univ : Set RosterPoint) ({RosterPoint.b, RosterPoint.d} : Set RosterPoint) =
        {RosterPoint.a, RosterPoint.c, RosterPoint.e} := by
  constructor
  · ext x; cases x <;> simp [unionIn]
  · constructor
    · ext x; cases x <;> simp [intersectionIn]
    · constructor
      · ext x; cases x <;> simp [differenceIn]
      · ext x; cases x <;> simp [complementIn]

/-- The roster of even natural numbers from one through six. -/
def rosterUniverse : Set Nat := {1, 2, 3, 4, 5, 6}

/-- The condition-selected even roster in the exercise. -/
def evenRoster : Set Nat := {n | n ∈ rosterUniverse ∧ n % 2 = 0}

/-- The set-builder condition selects exactly the even roster `{2,4,6}`. -/
@[book_ref "co2-exer-roster-build"]
theorem evenRosterCalculation : evenRoster = ({2, 4, 6} : Set Nat) := by
  ext n
  simp [evenRoster, rosterUniverse]; omega

/-- The products of `{0,1}` and `{u,v}` and the unequal-coordinate witness. -/
inductive ProductPoint where
  | zero | one | u | v
  deriving DecidableEq, Repr

/-- The Cartesian product lists all four coordinate pairs, with distinct first coordinates. -/
@[book_ref "co2-exer-product-coordinates"]
theorem finiteProductCoordinates :
    cartesianProduct ({ProductPoint.zero, ProductPoint.one} : Set ProductPoint)
        {ProductPoint.u, ProductPoint.v} =
      ({orderedPair ProductPoint.zero ProductPoint.u, orderedPair ProductPoint.zero ProductPoint.v,
        orderedPair ProductPoint.one ProductPoint.u, orderedPair ProductPoint.one ProductPoint.v} :
        Set (Set (Set ProductPoint))) ∧
      orderedPair ProductPoint.zero ProductPoint.u ≠ orderedPair ProductPoint.one ProductPoint.u := by
  constructor
  · ext p
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
    · intro hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp | hp | hp | hp
      · subst p; exact ⟨_, by simp, _, by simp, rfl⟩
      · subst p; exact ⟨_, by simp, _, by simp, rfl⟩
      · subst p; exact ⟨_, by simp, _, by simp, rfl⟩
      · subst p; exact ⟨_, by simp, _, by simp, rfl⟩
  · intro h
    have hcoords := (orderedPair_eq_iff _ _ _ _).mp h
    exact (by cases hcoords.1 : False)

/-- The difference-union identity in the finite operation example. -/
@[book_ref "co2-exer-difference-union"]
theorem differenceUnionExercise (U A B C : Set α) (hA : A ⊆ U) (hB : B ⊆ U) (hC : C ⊆ U) :
    differenceIn U A (unionIn U B C) =
      intersectionIn U (differenceIn U A B) (differenceIn U A C) := differenceOverUnion U A B C hA hB hC

/-- The closure exercise's five-point rule and its least generated subset. -/
inductive ExerciseClosurePoint where
  | p | q | r | s | t
  deriving DecidableEq, Repr

/-- The rule in the five-point closure exercise, as a self-map of `U`. -/
def exerciseClosureRule : RuleOn (Set.univ : Set ExerciseClosurePoint) :=
  ⟨fun x => match x with | .p => .q | .q => .r | .r => .r | .s => .t | .t => .t,
    by intro x hx; exact Set.mem_univ _⟩

/-- The five-point rule generates `{p,q,r}`, the least admissible subset containing `p`. -/
@[book_ref "co2-exer-closure"]
theorem exerciseGeneratedClosure :
    generatedClosure (Set.univ : Set ExerciseClosurePoint) ExerciseClosurePoint.p exerciseClosureRule =
      ({ExerciseClosurePoint.p, ExerciseClosurePoint.q, ExerciseClosurePoint.r} : Set ExerciseClosurePoint) := by
  let step : RuleOn (Set.univ : Set ExerciseClosurePoint) := exerciseClosureRule
  have hseed : ExerciseClosurePoint.p ∈ generatedClosure Set.univ ExerciseClosurePoint.p step :=
    (generatedClosureIsLeast Set.univ ExerciseClosurePoint.p step (Set.mem_univ _)).1
  have hclosed := (generatedClosureIsLeast Set.univ ExerciseClosurePoint.p step (Set.mem_univ _)).2.1
  have hadm : ({ExerciseClosurePoint.p, ExerciseClosurePoint.q, ExerciseClosurePoint.r} : Set ExerciseClosurePoint) ∈
      admissibleSubsets Set.univ ExerciseClosurePoint.p step := by
    constructor
    · intro x hx; exact Set.mem_univ x
    · constructor
      · simp
      · intro x hxU hxA
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hxA
        rcases hxA with rfl | rfl | rfl <;> simp [step, exerciseClosureRule]
  apply Set.Subset.antisymm
  · exact (generatedClosureIsLeast Set.univ ExerciseClosurePoint.p step (Set.mem_univ _)).2.2 _ hadm
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hseed
    · exact hclosed ExerciseClosurePoint.p (Set.mem_univ _) hseed
    · exact hclosed ExerciseClosurePoint.q (Set.mem_univ _) (hclosed ExerciseClosurePoint.p (Set.mem_univ _) hseed)

end Foundations.SetsAndConstructions

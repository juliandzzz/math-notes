module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Tactic
public meta import WebMeta
public import Mathlib



@[expose]
public section

/-!
# Inductive types, recursion, and quotient constructions

This file is the authoritative source for the formal content of the chapter
*Inductive types and mathematical structures*. The Typst chapter includes
selected regions of this file by marker name; it does not copy them.

The declarations fall into five groups:

* a user-defined recursive data type (`Tree`) together with its recursor and a
  structural-induction theorem;
* inductively defined propositions (`Even`, the reflexive-transitive closure
  `Star`) with checked introduction and elimination rules;
* recursion on the natural numbers: the primitive recursor `Nat.rec`, strong
  (course-of-values) recursion `Nat.strongRecOn`, and well-founded recursion
  with an explicit termination obligation (Euclid's algorithm);
* a quotient type: integer differences as a quotient of `Nat × Nat`, with a
  checked instance of the quotient lift principle;
* structures and type classes, exhibiting the same theorem in both
  presentations, and sets as predicates.
-/

namespace Foundations.InductionAndRecursion

/-! ## A recursive data type and its recursor -/

/-- Binary trees with labels at the internal nodes. -/
inductive Tree (α : Type) : Type where
  | leaf : Tree α
  | node : Tree α → α → Tree α → Tree α

namespace Tree

variable {α : Type}

/-- The number of internal nodes of a tree. -/
def size : Tree α → Nat
  | leaf => 0
  | node l _ r => size l + size r + 1

-- BEGIN: ch08-recursor
/-- The recursor `Tree.rec`, applied explicitly, computes the size function.

The `node` case receives the two recursive arguments *and* the values of the
motive at those arguments, which is what makes the recursor an induction
principle as well as a recursion principle. -/
theorem rec_size (t : Tree α) :
    Tree.rec (motive := fun _ => Nat) 0 (fun _ _ _ ihl ihr => 1 + ihl + ihr) t = size t := by
  induction t with
  | leaf => rfl
  | node l a r ihl ihr =>
      show 1 + Tree.rec (motive := fun _ => Nat) 0 (fun _ _ _ ihl ihr => 1 + ihl + ihr) l
        + Tree.rec (motive := fun _ => Nat) 0 (fun _ _ _ ihl ihr => 1 + ihl + ihr) r
        = size l + size r + 1
      rw [ihl, ihr]
      omega

/-- Mirror image of a tree. -/
def mirror : Tree α → Tree α
  | leaf => leaf
  | node l a r => node (mirror r) a (mirror l)

/-- A proof by structural induction: mirroring preserves the number of nodes. -/
theorem size_mirror : ∀ t : Tree α, size (mirror t) = size t
  | leaf => rfl
  | node l a r => by
      simp only [mirror, size]
      rw [size_mirror l, size_mirror r]
      omega
-- END: ch08-recursor

/-- The constructors are disjoint: a node is not a leaf. -/
theorem node_ne_leaf (l : Tree α) (a : α) (r : Tree α) : node l a r ≠ leaf := by
  intro h
  nomatch h

/-- The constructors are injective. -/
theorem node_inj {l l' : Tree α} {a a' : α} {r r' : Tree α}
    (h : node l a r = node l' a' r') : l = l' ∧ a = a' ∧ r = r' := by
  injection h with h1 h2 h3
  exact ⟨h1, h2, h3⟩

end Tree

/-! ## Inductively defined propositions -/

/-- The even natural numbers, as an inductively defined proposition. -/
inductive Even : Nat → Prop where
  | zero : Even 0
  | add_two : ∀ n, Even n → Even (n + 2)

namespace Even

/-- Introduction rule for `Even 0`. -/
theorem zero' : Even 0 := Even.zero

/-- Introduction rule for `Even (n + 2)`. -/
theorem add_two' {n : Nat} (h : Even n) : Even (n + 2) := Even.add_two n h

/-- Every doubled number is even. -/
theorem two_mul : ∀ n : Nat, Even (2 * n)
  | 0 => Even.zero
  | n + 1 => by
      have h : 2 * (n + 1) = 2 * n + 2 := by omega
      rw [h]
      exact Even.add_two (2 * n) (two_mul n)

/-- Elimination: the sum of two even numbers is even. -/
theorem add {m n : Nat} (hm : Even m) (hn : Even n) : Even (m + n) := by
  induction hn with
  | zero => simpa using hm
  | add_two k _ ih =>
      have h : m + (k + 2) = (m + k) + 2 := by omega
      rw [h]
      exact Even.add_two (m + k) ih

/-- A full characterization of the inductively defined proposition. -/
theorem iff_exists (n : Nat) : Even n ↔ ∃ k, n = 2 * k := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨0, rfl⟩
    | add_two k _ ih =>
        obtain ⟨j, hj⟩ := ih
        exact ⟨j + 1, by omega⟩
  · rintro ⟨k, rfl⟩
    exact two_mul k

end Even

/-- The reflexive-transitive closure of a relation, defined inductively. -/
inductive Star {α : Type} (r : α → α → Prop) : α → α → Prop where
  | refl (a : α) : Star r a a
  | tail {a b c : α} : Star r a b → r b c → Star r a c

namespace Star

variable {α : Type} {r : α → α → Prop}

/-- A single step is a case of the closure. -/
theorem single {a b : α} (h : r a b) : Star r a b := Star.tail (Star.refl a) h

/-- The closure is transitive; the proof is an induction on the derivation. -/
theorem trans {a b c : α} (hab : Star r a b) (hbc : Star r b c) : Star r a c := by
  induction hbc with
  | refl => exact hab
  | tail _ hcd hac => exact hac.tail hcd

end Star

/-! ## Recursion on the natural numbers -/

/-- Sum of the first `n` natural numbers, defined with `Nat.rec` explicitly. -/
def sumTo (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih => ih + (k + 1)) n

/-- The computation rule of `Nat.rec` at a successor, definitionally. -/
theorem sumTo_succ (n : Nat) : sumTo (n + 1) = sumTo n + (n + 1) := rfl

/-- A theorem proved by induction on the same recursor. -/
theorem two_mul_sumTo : ∀ n : Nat, 2 * sumTo n = n * (n + 1)
  | 0 => rfl
  | n + 1 => by
      rw [sumTo_succ, Nat.mul_add, two_mul_sumTo n]
      ring

/-- A function defined by strong (course-of-values) recursion on `Nat`.

`Nat.strongRecOn` is noncomputable, since it is derived from well-founded
recursion: the definition does not reduce by computation, and its defining
equation has to be recovered as a theorem. -/
noncomputable def halves (n : Nat) : Nat :=
  Nat.strongRecOn n fun k ih =>
    if h : k < 2 then k else ih (k / 2) (by omega) + 1

/-- The defining equation of `halves`, obtained from the well-founded fixpoint. -/
theorem halves_eq (n : Nat) : halves n = if n < 2 then n else halves (n / 2) + 1 := by
  rw [halves, Nat.strongRecOn_eq]
  split <;> rfl

/-- A lemma about `halves`, proved by strong induction. -/
theorem halves_le : ∀ n : Nat, halves n ≤ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      rw [halves_eq]
      split
      · omega
      · rename_i h
        have h1 : n / 2 < n := by omega
        have := ih (n / 2) h1
        omega

/-! ## Well-founded recursion with a termination obligation -/

-- BEGIN: ch08-wellfounded
/-- Euclid's algorithm, defined by well-founded recursion on the second
argument. The recursive call is legitimate because a remainder is smaller
than the divisor; Lean asks for that inequality as a proof obligation. -/
def gcd : Nat → Nat → Nat
  | a, 0 => a
  | a, b + 1 => gcd (b + 1) (a % (b + 1))
termination_by _a b => b
decreasing_by
  simp_wf
  exact Nat.le_of_lt_succ (Nat.mod_lt a (Nat.succ_pos b))

/-- The equation lemma generated by the well-founded definition. -/
theorem gcd_succ (a b : Nat) :
    gcd a (b + 1) = gcd (b + 1) (a % (b + 1)) := by
  rw [gcd.eq_2]

/-- A proof by well-founded induction, using the induction principle that Lean
generates from the recursive definition. -/
theorem gcd_pos : ∀ a b : Nat, 0 < a ∨ 0 < b → 0 < gcd a b := by
  intro a b
  induction a, b using gcd.induct with
  | case1 a =>
      intro h
      rw [gcd.eq_1]
      omega
  | case2 a b ih =>
      intro _
      rw [gcd.eq_2]
      exact ih (Or.inl (Nat.succ_pos b))
-- END: ch08-wellfounded

/-! ## Quotient types -/

-- BEGIN: ch08-quotient
/-- Two pairs of naturals are equivalent when they have the same difference. -/
def diffSetoid : Setoid (Nat × Nat) where
  r p q := p.1 + q.2 = q.1 + p.2
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      rfl
    · intro p q h
      omega
    · intro p q s hpq hqs
      omega

/-- The quotient type of differences of natural numbers. -/
def MyInt : Type := Quot diffSetoid

namespace MyInt

/-- The class of a pair of naturals. -/
def mk (p : Nat × Nat) : MyInt := Quot.mk _ p

/-- The difference of the two entries, lifted to the quotient. The argument in
parentheses is the well-definedness obligation of the lift principle: the value
on a pair depends only on the equivalence class. -/
def toInt : MyInt → Int :=
  Quot.lift (fun p : Nat × Nat => (p.1 : Int) - (p.2 : Int)) (by
    intro p q h
    have h' : p.1 + q.2 = q.1 + p.2 := h
    omega)

/-- Computation rule of the lifted map. -/
theorem toInt_mk (p : Nat × Nat) : toInt (mk p) = (p.1 : Int) - (p.2 : Int) := rfl

/-- Negation is well defined on classes: swapping the entries respects the
relation. -/
def neg : MyInt → MyInt :=
  Quot.lift (fun p : Nat × Nat => mk (p.2, p.1)) (by
    intro p q h
    apply Quot.sound
    have h' : p.1 + q.2 = q.1 + p.2 := h
    show p.2 + q.1 = q.2 + p.1
    omega)

/-- Elimination from a quotient: a proof about all classes may assume a
representative. -/
theorem neg_neg (x : MyInt) : neg (neg x) = x := by
  induction x using Quot.ind with
  | _ p =>
      show mk ((p.2, p.1).swap) = mk p
      apply Quot.sound
      show p.1 + p.2 = p.1 + p.2
      rfl

/-- The lifted map commutes with negation. -/
theorem toInt_neg (x : MyInt) : toInt (neg x) = -toInt x := by
  induction x using Quot.ind with
  | _ p =>
      show (p.2 : Int) - (p.1 : Int) = -((p.1 : Int) - (p.2 : Int))
      omega

end MyInt
-- END: ch08-quotient

/-! ## Structures and type classes -/

/-- A type with a binary operation: the datum of a structure. -/
structure OpStructure (α : Type) where
  op : α → α → α

/-- A semigroup extends a magma by an associativity axiom. -/
structure Semigroup (α : Type) extends OpStructure α where
  assoc : ∀ a b c : α, op (op a b) c = op a (op b c)

namespace Semigroup

variable {α : Type} (S : Semigroup α)

/-- Fourfold associativity, for a bundled structure: the structure is an
explicit argument. -/
theorem assoc4 (a b c d : α) :
    S.op (S.op (S.op a b) c) d = S.op a (S.op b (S.op c d)) := by
  rw [S.assoc (S.op a b) c d, S.assoc a b (S.op c d)]

end Semigroup

/-- The same data as a type class: the carrier is implicit and the operation is
found by instance search. -/
class AssocOp (α : Type) where
  op : α → α → α
  assoc : ∀ a b c : α, op (op a b) c = op a (op b c)

/-- An infix notation for the class operation. -/
infixl:70 " ⋆ " => AssocOp.op

/-- The natural numbers with addition form an instance. -/
instance : AssocOp Nat where
  op := Nat.add
  assoc := Nat.add_assoc

/-- The same fourfold associativity, for a class: the carrier is an implicit
argument and the instance is synthesised at the use site. -/
theorem assoc4_class {α : Type} [AssocOp α] (a b c d : α) :
    ((a ⋆ b) ⋆ c) ⋆ d = a ⋆ (b ⋆ (c ⋆ d)) := by
  rw [AssocOp.assoc (a ⋆ b) c d, AssocOp.assoc a b (c ⋆ d)]

/-- The class version applies to `Nat` without further argument. -/
example : ((1 ⋆ 2) ⋆ 3) ⋆ 4 = (1 : Nat) ⋆ (2 ⋆ (3 ⋆ 4)) :=
  assoc4_class 1 2 3 4

/-! ## Sets as predicates -/

/-- Membership in a union is definitionally a disjunction. -/
theorem set_mem_union {α : Type} (A B : Set α) (x : α) :
    x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B := Iff.rfl

/-- Extensionality for sets is function extensionality plus propositional
extensionality. -/
theorem set_ext_iff {α : Type} (A B : Set α) : A = B ↔ ∀ x, x ∈ A ↔ x ∈ B :=
  Set.ext_iff

/-- Set algebra is predicate algebra. -/
example : (Set.univ : Set Nat) ∩ ∅ = ∅ := by
  ext x
  simp

end Foundations.InductionAndRecursion



@[expose]
public section

set_option autoImplicit false

universe u v w

namespace Foundations.InductionAndRecursion

open Foundations.InductionAndRecursion

/-! # Induction, recursion, generated sets, and type formers -/

/-- The textbook natural numbers are Lean's canonical inductive `Nat`. -/
@[book_ref "co5-def-natural-numbers"]
abbrev NaturalNumbers := Nat

/-- Peano no-confusion, predecessor, and least-closure properties of `Nat`. -/
@[book_ref "co5-def-natural-numbers"]
theorem naturalNumbers_peano_properties :
    (∀ n : NaturalNumbers, 0 ≠ Nat.succ n) ∧
    (∀ m n : NaturalNumbers, Nat.succ m = Nat.succ n → m = n) ∧
    (∀ n : NaturalNumbers, n = 0 ∨ ∃ m, n = Nat.succ m) ∧
    (∀ C : Set NaturalNumbers, 0 ∈ C →
      (∀ n, n ∈ C → Nat.succ n ∈ C) → ∀ n, n ∈ C) := by
  constructor
  · intro n
    exact Ne.symm (Nat.succ_ne_zero n)
  constructor
  · intro m n h
    exact Nat.succ.inj h
  constructor
  · intro n
    cases n with
    | zero => exact Or.inl rfl
    | succ n => exact Or.inr ⟨n, rfl⟩
  · intro C hzero hsuccessor n
    induction n with
    | zero => exact hzero
    | succ n ih => exact hsuccessor n ih

/-- The usual induction principle, derived from the leastness of `Nat`. -/
@[book_ref "co5-thm-induction"]
theorem naturalNumberInduction (P : Nat → Prop) (hzero : P 0)
    (hsuccessor : ∀ n, P n → P (n + 1)) : ∀ n, P n := by
  intro n
  induction n with
  | zero => exact hzero
  | succ n ih => exact hsuccessor n ih

/-- For every starting value and step function, primitive recursion has a unique solution. -/
@[book_ref "co5-thm-recursion"]
theorem natRecursion_exists_unique {A : Type u} (a : A) (g : Nat → A → A) :
    ∃! f : Nat → A, f 0 = a ∧ ∀ n, f (n + 1) = g n (f n) := by
  let f : Nat → A := Nat.rec a (fun n previous => g n previous)
  refine ⟨f, ?_, ?_⟩
  · constructor
    · rfl
    · intro n
      rfl
  · intro other hother
    funext n
    induction n with
    | zero =>
      calc
        other 0 = a := hother.1
        _ = f 0 := by rfl
    | succ n ih =>
      calc
        other (n + 1) = g n (other n) := hother.2 n
        _ = g n (f n) := congrArg (g n) ih
        _ = f (n + 1) := by rfl

/-- A duplicate-free listing of length `m`, represented by a bijection from its index type. -/
def HasDuplicateFreeListing (A : Type u) (m : Nat) : Prop := Nonempty (Fin m ≃ A)

/-- The finite pigeonhole principle for two sets with duplicate-free listings. -/
@[book_ref "co5-thm-pigeonhole"]
theorem finitePigeonhole {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    {m n : Nat} (hA : HasDuplicateFreeListing A m) (hB : HasDuplicateFreeListing B n)
    (f : A → B) :
    (m > n → ¬ Function.Injective f) ∧
    (m < n → ¬ Function.Surjective f) ∧
    (m = n → (Function.Injective f ↔ Function.Surjective f)) := by
  have hcardA : Fintype.card A = m := by
    simpa using (Fintype.card_congr (Classical.choice hA)).symm
  have hcardB : Fintype.card B = n := by
    simpa using (Fintype.card_congr (Classical.choice hB)).symm
  constructor
  · intro hmn hinj
    have hle : Fintype.card A ≤ Fintype.card B := Fintype.card_le_of_injective f hinj
    rw [hcardA, hcardB] at hle
    omega
  constructor
  · intro hmn hsurj
    have hle : Fintype.card B ≤ Fintype.card A := Fintype.card_le_of_surjective f hsurj
    rw [hcardA, hcardB] at hle
    omega
  · intro hmn
    have hcard : Fintype.card A = Fintype.card B := by
      calc
        Fintype.card A = m := hcardA
        _ = n := hmn
        _ = Fintype.card B := hcardB.symm
    constructor
    · intro hinj
      exact ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩).2
    · intro hsurj
      exact ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hsurj, hcard⟩).1

/-- The sum of the first `n` positive integers, defined by its successor clause. -/
def triangularSum : Nat → Nat
  | 0 => 0
  | n + 1 => triangularSum n + (n + 1)

/-- The triangular-sum identity from the textbook example. -/
@[book_ref "co5-ex-sum"]
theorem triangularSum_formula (n : Nat) : 2 * triangularSum n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      2 * triangularSum (n + 1) = 2 * triangularSum n + 2 * (n + 1) := by
        simp [triangularSum]
        ring
      _ = n * (n + 1) + 2 * (n + 1) := by rw [ih]
      _ = (n + 1) * (n + 2) := by ring

/-- Every natural number is at most twice itself. -/
@[book_ref "co5-ex-inequality"]
theorem natural_le_double (n : Nat) : n ≤ 2 * n := by omega

/-- The polynomial `n^3 + 2n` is divisible by three for every natural number. -/
@[book_ref "co5-ex-divisibility"]
theorem three_dvd_cube_add_twice (n : Nat) : 3 ∣ n ^ 3 + 2 * n := by
  induction n with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
    rcases ih with ⟨k, hk⟩
    refine ⟨k + (n ^ 2 + n + 1), ?_⟩
    calc
      (n + 1) ^ 3 + 2 * (n + 1) = (n ^ 3 + 2 * n) + 3 * (n ^ 2 + n + 1) := by ring
      _ = 3 * (k + (n ^ 2 + n + 1)) := by rw [hk]; ring

/-- Ordinary induction as a rule over every proposition on `Nat`. -/
def OrdinaryInduction : Prop :=
  ∀ P : Nat → Prop, P 0 → (∀ n, P n → P (n + 1)) → ∀ n, P n

/-- Strong induction as a rule over every proposition on `Nat`. -/
def StrongInduction : Prop :=
  ∀ P : Nat → Prop, (∀ n, (∀ m, m < n → P m) → P n) → ∀ n, P n

/-- Strong and ordinary induction are equivalent principles on the natural numbers. -/
@[book_ref "co5-thm-strong-induction"]
theorem strong_induction_iff_ordinary : OrdinaryInduction ↔ StrongInduction := by
  constructor
  · intro hOrdinary P hStrongStep
    let Q : Nat → Prop := fun n => ∀ m, m < n → P m
    have hQzero : Q 0 := by
      intro m hm
      omega
    have hQstep : ∀ n, Q n → Q (n + 1) := by
      intro n hqn m hmn
      by_cases hlt : m < n
      · exact hqn m hlt
      · have hEq : m = n := by omega
        subst m
        exact hStrongStep n hqn
    have hQall : ∀ n, Q n := hOrdinary Q hQzero hQstep
    intro n
    exact hStrongStep n (hQall n)
  · intro hStrong P hzero hstep
    apply hStrong P
    intro n hprevious
    cases n with
    | zero => exact hzero
    | succ n => exact hstep n (hprevious n (by omega))

/-- Structural induction steps use exactly the immediate recursive subobjects. -/
@[book_ref "co5-def-structural-induction"]
def StructuralInductionStep (I : Type u) (sub : I → I → Prop) (P : I → Prop) : Prop :=
  ∀ x, (∀ y, sub y x → P y) → P x

/-- Structural recursion steps compute from constructor data and recursive results. -/
@[book_ref "co5-def-structural-induction"]
def StructuralRecursionStep (I : Type u) (sub : I → I → Prop) (β : I → Sort v) :=
  ∀ x, (∀ y, sub y x → β y) → β x

/-- Well-founded immediate-substructure recursion realizes structural recursion. -/
@[book_ref "co5-def-structural-induction"]
def structuralRecursor {I : Type u} {sub : I → I → Prop} (wf : WellFounded sub)
    {β : I → Sort v} (step : StructuralRecursionStep I sub β) : ∀ x, β x :=
  @WellFounded.fix I β sub wf step

/-- The proposition-valued instance of the structural recursor is structural induction. -/
@[book_ref "co5-def-structural-induction"]
theorem structuralInduction {I : Type u} {sub : I → I → Prop} (wf : WellFounded sub)
    (P : I → Prop) (step : StructuralInductionStep I sub P) : ∀ x, P x :=
  structuralRecursor wf (fun x ih => step x ih)

/-- Mirroring a labeled binary tree preserves its number of internal nodes. -/
@[book_ref "co5-prop-mirror-size"]
theorem treeMirror_preserves_size {A : Type}
    (t : Foundations.InductionAndRecursion.Tree A) :
    Foundations.InductionAndRecursion.Tree.size (Foundations.InductionAndRecursion.Tree.mirror t) =
      Foundations.InductionAndRecursion.Tree.size t :=
  Foundations.InductionAndRecursion.Tree.size_mirror t

/-- A computation-tree node records one input and the recursive calls made from it. -/
@[book_ref "co5-def-computation-tree"]
inductive ComputationTree (Input : Type u) : Type u where
  | call : Input → List (ComputationTree Input) → ComputationTree Input

/-- A rule on `U` has premises and a conclusion, all lying in the ambient set. -/
@[book_ref "co5-def-inductive-set"]
structure RuleOn {α : Type u} (U : Set α) where
  premises : Set α
  premises_subset : premises ⊆ U
  conclusion : α
  conclusion_mem : conclusion ∈ U

/-- Closedness means containment in `U` and closure under every rule. -/
@[book_ref "co5-def-inductive-set"]
def RuleClosedUnder {α : Type u} (U : Set α) (R : Set (RuleOn U)) (B : Set α) : Prop :=
  B ⊆ U ∧ ∀ r ∈ R, r.premises ⊆ B → r.conclusion ∈ B

/-- The family intersected to form the least rule-closed subset of `U`. -/
@[book_ref "co5-def-inductive-set"]
def RuleClosedSets {α : Type u} (U : Set α) (R : Set (RuleOn U)) : Set (Set α) :=
  {B | RuleClosedUnder U R B}

/-- The rule-generated set, defined as the intersection of all closed supersets. -/
@[book_ref "co5-def-inductive-set"]
def RuleGeneratedSet {α : Type u} (U : Set α) (R : Set (RuleOn U)) : Set α :=
  ⋂₀ RuleClosedSets U R

/-- The generated set is closed under the rules and contained in every closed set. -/
@[book_ref "co5-thm-least-closed"]
theorem ruleGeneratedSet_least {α : Type u} (U : Set α) (R : Set (RuleOn U)) :
    RuleClosedUnder U R (RuleGeneratedSet U R) ∧
    ∀ B : Set α, RuleClosedUnder U R B → RuleGeneratedSet U R ⊆ B := by
  have hUclosed : RuleClosedUnder U R U := by
    constructor
    · exact subset_rfl
    · intro r hr hpremises
      exact r.conclusion_mem
  have hUmem : U ∈ RuleClosedSets U R := hUclosed
  constructor
  · constructor
    · intro x hx
      exact (Set.mem_sInter.mp hx) U hUmem
    · intro r hr hpremises
      apply Set.mem_sInter.mpr
      intro B hB
      apply hB.2 r hr
      intro x hx
      exact (Set.mem_sInter.mp (hpremises hx)) B hB
  · intro B hB x hx
    exact (Set.mem_sInter.mp hx) B hB

/-- Rule induction: if each rule preserves `P` from its premises, then every generated element has `P`. -/
@[book_ref "co5-thm-generated-induction"]
theorem ruleGeneratedSet_induction {α : Type u} (U : Set α) (R : Set (RuleOn U))
    (P : α → Prop)
    (step : ∀ r ∈ R, r.premises ⊆ RuleGeneratedSet U R →
      (∀ s ∈ r.premises, P s) → P r.conclusion) :
    ∀ x ∈ RuleGeneratedSet U R, P x := by
  let B : Set α := {x | x ∈ RuleGeneratedSet U R ∧ P x}
  have hclosed : RuleClosedUnder U R B := by
    constructor
    · intro x hx
      exact (ruleGeneratedSet_least U R).1.1 hx.1
    · intro r hr hpremises
      have hpremisesGenerated : r.premises ⊆ RuleGeneratedSet U R := by
        intro s hs
        exact (hpremises hs).1
      have hconclusionGenerated : r.conclusion ∈ RuleGeneratedSet U R :=
        (ruleGeneratedSet_least U R).1.2 r hr hpremisesGenerated
      have hproperty : P r.conclusion := step r hr hpremisesGenerated (by
        intro s hs
        exact (hpremises hs).2)
      exact ⟨hconclusionGenerated, hproperty⟩
  intro x hx
  exact (ruleGeneratedSet_least U R).2 B hclosed hx |>.2

/-- The even numbers generated from zero by repeatedly adding two. -/
@[book_ref "co5-ex-generated-sets"]
inductive RuleGeneratedEven : Nat → Prop where
  | zero : RuleGeneratedEven 0
  | add_two {n : Nat} : RuleGeneratedEven n → RuleGeneratedEven (n + 2)

/-- The generated even set is exactly the set of doubles. -/
@[book_ref "co5-ex-generated-sets"]
theorem ruleGeneratedEven_iff_double (n : Nat) :
    RuleGeneratedEven n ↔ ∃ k, n = 2 * k := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨0, rfl⟩
    | add_two _ ih =>
      rcases ih with ⟨k, hk⟩
      exact ⟨k + 1, by omega⟩
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => simpa using RuleGeneratedEven.zero
    | succ k ih =>
      have heq : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [heq]
      exact RuleGeneratedEven.add_two ih

/-- The relation generated by edge rules and two-premise transitivity rules. -/
@[book_ref "co5-ex-generated-sets"]
inductive RuleGeneratedTransitiveClosure {α : Type u} (r : α → α → Prop) : α → α → Prop where
  | edge {a b : α} : r a b → RuleGeneratedTransitiveClosure r a b
  | compose {a b c : α} : RuleGeneratedTransitiveClosure r a b →
      RuleGeneratedTransitiveClosure r b c → RuleGeneratedTransitiveClosure r a c

/-- This generated relation is the least transitive relation containing the original edges. -/
@[book_ref "co5-ex-generated-sets"]
theorem generatedTransitiveClosure_least {α : Type u} {r s : α → α → Prop}
    (hContains : ∀ a b, r a b → s a b)
    (hTransitive : ∀ a b c, s a b → s b c → s a c) :
    ∀ a b, RuleGeneratedTransitiveClosure r a b → s a b := by
  intro a b h
  induction h with
  | edge hab => exact hContains _ _ hab
  | compose _ _ ih₁ ih₂ => exact hTransitive _ _ _ ih₁ ih₂

/-- The generated relation consists exactly of finite nonempty sequences of edges. -/
@[book_ref "co5-exer-paths"]
theorem generatedTransitiveClosure_iff_finitePath {α : Type u} {r : α → α → Prop}
    {a b : α} : RuleGeneratedTransitiveClosure r a b ↔ Relation.TransGen r a b := by
  constructor
  · intro h
    induction h with
    | edge hab => exact Relation.TransGen.single hab
    | compose _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    induction h with
    | single hab => exact RuleGeneratedTransitiveClosure.edge hab
    | tail hab hbc ih => exact RuleGeneratedTransitiveClosure.compose ih (.edge hbc)

/-! The formula grammar below is the same finite syntax of atoms, falsum, conjunction, disjunction,
and implication used for propositional formulas in the preceding chapter. -/
inductive PropositionalFormula : Type where
  | atom : Nat → PropositionalFormula
  | falsum : PropositionalFormula
  | conj : PropositionalFormula → PropositionalFormula → PropositionalFormula
  | disj : PropositionalFormula → PropositionalFormula → PropositionalFormula
  | impl : PropositionalFormula → PropositionalFormula → PropositionalFormula
  deriving DecidableEq, Repr

/-- Theorems generated by axiom rules and modus ponens over the chapter's formula syntax. -/
@[book_ref "co5-ex-generated-sets"]
inductive DerivableFrom (axioms : Set PropositionalFormula) : PropositionalFormula → Prop where
  | axiomRule {φ : PropositionalFormula} : φ ∈ axioms → DerivableFrom axioms φ
  | modusPonens {φ ψ : PropositionalFormula} : DerivableFrom axioms φ →
      DerivableFrom axioms (.impl φ ψ) → DerivableFrom axioms ψ

/-- Rule induction for derivability: properties of axioms preserved by modus ponens hold for every theorem. -/
@[book_ref "co5-ex-generated-sets"]
theorem derivation_induction (axioms : Set PropositionalFormula) (P : PropositionalFormula → Prop)
    (hAxiom : ∀ φ ∈ axioms, P φ)
    (hMP : ∀ φ ψ, P φ → P (.impl φ ψ) → P ψ) :
    ∀ φ, DerivableFrom axioms φ → P φ := by
  intro φ h
  induction h with
  | axiomRule hφ => exact hAxiom _ hφ
  | modusPonens _ _ ihφ ihImp => exact hMP _ _ ihφ ihImp

/-- A term of a type is represented by an inhabitant of that Lean type. -/
@[book_ref "co5-def-type"]
abbrev TypedTerm (A : Type u) := A

/-- The function type contains functions whose application sends `A`-terms to `B`-terms. -/
@[book_ref "co5-def-function-type"]
abbrev FunctionType (A : Type u) (B : Type v) := A → B

/-- The product type has paired terms with first and second projections. -/
@[book_ref "co5-def-product-type"]
abbrev ProductType (A : Type u) (B : Type v) := A × B

/-- The sum type distinguishes its left and right tagged constructors. -/
@[book_ref "co5-def-sum-type"]
abbrev SumType (A : Type u) (B : Type v) := A ⊕ B

/-- A proof term of `P` is exactly an inhabitant of the proposition `P : Prop`. -/
@[book_ref "co5-def-prop"]
abbrev PropositionEvidence (P : Prop) := P

/-- The sum of two copies of `Nat` is encoded by even and odd natural numbers. -/
def encodeSumNat : Nat ⊕ Nat → Nat
  | .inl n => 2 * n
  | .inr n => 2 * n + 1

/-- The even/odd encoding is injective. -/
theorem encodeSumNat_injective : Function.Injective encodeSumNat := by
  intro x y h
  cases x <;> cases y <;> simp_all [encodeSumNat] <;> omega

/-- Every natural number is either an even or an odd output of the encoding. -/
theorem encodeSumNat_surjective : Function.Surjective encodeSumNat := by
  intro n
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨Sum.inl k, ?_⟩
    simp [encodeSumNat]
    omega
  · refine ⟨Sum.inr k, ?_⟩
    simp [encodeSumNat]
    omega

/- The sum example uses the same pair and tagged-sum constructors as the textbook. -/
def swapPair (p : Nat × Nat) : Nat × Nat := (p.2, p.1)

/-- Pairs swap, tagged alternatives form a bijection with `Nat`, and evidence duplicates. -/
@[book_ref "co5-ex-type-terms"]
theorem pairs_sums_and_evidence_example :
    (∀ p : Nat × Nat, swapPair p = (p.2, p.1)) ∧
    Function.Bijective encodeSumNat ∧
    (Sum.inl 3 : Nat ⊕ Nat) ≠ Sum.inr 3 ∧
    (∀ {P : Prop}, PropositionEvidence P → P ∧ P) := by
  constructor
  · intro p
    rfl
  constructor
  · exact ⟨encodeSumNat_injective, encodeSumNat_surjective⟩
  constructor
  · simp
  · intro P h
    exact ⟨h, h⟩

/-- The natural-number recursor shape: a base case and a successor case with its recursive result. -/
@[book_ref "co5-def-lean-inductive"]
def NatRecursorShape (P : Nat → Sort u) :=
  P 0 → (∀ n, P n → P (n + 1)) → ∀ n, P n

/-- The recursor for a binary tree receives results at both recursive subtrees. -/
@[book_ref "co5-def-lean-inductive"]
def BinaryTreeRecursorShape {A : Type}
    (P : Foundations.InductionAndRecursion.Tree A → Sort v) :=
  P Foundations.InductionAndRecursion.Tree.leaf →
    (∀ l a r, P l → P r → P (Foundations.InductionAndRecursion.Tree.node l a r)) → ∀ t, P t

/-- Lean's generated binary-tree recursor proves the stated dependent elimination principle. -/
@[book_ref "co5-def-lean-inductive"]
theorem binaryTree_recursion_principle {A : Type}
    (P : Foundations.InductionAndRecursion.Tree A → Prop)
    (hleaf : P Foundations.InductionAndRecursion.Tree.leaf)
    (hnode : ∀ l a r, P l → P r → P (Foundations.InductionAndRecursion.Tree.node l a r)) :
    ∀ t, P t := by
  intro t
  induction t with
  | leaf => exact hleaf
  | node l a r ihl ihr => exact hnode l a r ihl ihr

/-- Factorial defined by its recursion equations. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- Natural-number exponentiation defined by its recursion equations. -/
def recursivePower (a : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => recursivePower a n * a

/-- The factorial and power examples satisfy their recursive specifications uniquely. -/
@[book_ref "co5-ex-factorial-power"]
theorem factorial_and_power_example :
    (∃! f : Nat → Nat, f 0 = 1 ∧ ∀ n, f (n + 1) = (n + 1) * f n) ∧
    (∀ a, ∃! f : Nat → Nat, f 0 = 1 ∧ ∀ n, f (n + 1) = f n * a) ∧
    factorial 4 = 24 ∧ ∀ a, recursivePower a 3 = a * a * a := by
  constructor
  · exact natRecursion_exists_unique 1 (fun n previous => (n + 1) * previous)
  constructor
  · intro a
    exact natRecursion_exists_unique 1 (fun _ previous => previous * a)
  constructor
  · norm_num [factorial]
  · intro a
    simp [recursivePower]

/-- The odd partial sums are the squares. -/
def oddPartialSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddPartialSum n + (2 * n + 1)

/-- Induction proves the odd-partial-sum identity from the exercise. -/
@[book_ref "co5-exer-odd-sums"]
theorem oddPartialSum_eq_square (n : Nat) : oddPartialSum n = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      oddPartialSum (n + 1) = oddPartialSum n + (2 * n + 1) := rfl
      _ = n ^ 2 + (2 * n + 1) := by rw [ih]
      _ = (n + 1) ^ 2 := by ring

/-- The textbook definition of prime: at least two, with no divisors other than one and itself. -/
def TextbookPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Every natural number at least two has a prime divisor, by strong induction. -/
@[book_ref "co5-exer-prime-divisor"]
theorem every_number_at_least_two_has_prime_divisor (n : Nat) (hn : 2 ≤ n) :
    ∃ p, TextbookPrime p ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : Nat.Prime n
    · exact ⟨n, Nat.prime_def.mp hp, dvd_rfl⟩
    · obtain ⟨d, hdn, hd_two, hd_lt⟩ := (Nat.not_prime_iff_exists_dvd_lt hn).mp hp
      obtain ⟨p, hpTextbook, hpd⟩ := ih d hd_lt hd_two
      exact ⟨p, hpTextbook, dvd_trans hpd hdn⟩

/-- The recursive sequence `b₀ = 1`, `bₙ₊₁ = 3bₙ + 2`. -/
def recursiveSequence : Nat → Nat
  | 0 => 1
  | n + 1 => 3 * recursiveSequence n + 2

/-- The recursion theorem gives the unique sequence, and its closed form is `2·3^n - 1`. -/
@[book_ref "co5-exer-recursive-sequence"]
theorem recursiveSequence_exists_unique :
    (∃! b : Nat → Nat, b 0 = 1 ∧ ∀ n, b (n + 1) = 3 * b n + 2) ∧
    ∀ n, recursiveSequence n = 2 * 3 ^ n - 1 := by
  constructor
  · exact natRecursion_exists_unique 1 (fun _ previous => 3 * previous + 2)
  · intro n
    induction n with
    | zero => norm_num [recursiveSequence]
    | succ n ih =>
      change 3 * recursiveSequence n + 2 = 2 * 3 ^ (n + 1) - 1
      rw [ih, pow_succ]
      have hpos : 0 < 3 ^ n := pow_pos (by norm_num) n
      omega

/-- Fibonacci numbers regarded as integers for identities involving negative values. -/
def fibonacciInt (n : Nat) : Int := Nat.fib n

/-- Fibonacci recursion after embedding the natural numbers into the integers. -/
theorem fibonacciInt_add_two (n : Nat) :
    fibonacciInt (n + 2) = fibonacciInt n + fibonacciInt (n + 1) := by
  change (Nat.fib (n + 2) : Int) = (Nat.fib n : Int) + (Nat.fib (n + 1) : Int)
  exact_mod_cast Nat.fib_add_two (n := n)

/-- Cassini's identity, with all subtraction and powers interpreted in the integers. -/
@[book_ref "co5-exer-fibonacci-identity"]
theorem fibonacci_cassini_identity : ∀ n : Nat,
    fibonacciInt (n + 1) ^ 2 - fibonacciInt n * fibonacciInt (n + 2) = (-1 : Int) ^ n := by
  intro n
  induction n with
  | zero => norm_num [fibonacciInt]
  | succ n ih =>
    change fibonacciInt (n + 2) ^ 2 - fibonacciInt (n + 1) * fibonacciInt (n + 3) =
      (-1 : Int) ^ (n + 1)
    have h₁ := fibonacciInt_add_two n
    have h₂ : fibonacciInt (n + 3) = fibonacciInt (n + 1) + fibonacciInt (n + 2) := by
      simpa [Nat.add_assoc] using fibonacciInt_add_two (n + 1)
    calc
      fibonacciInt (n + 2) ^ 2 - fibonacciInt (n + 1) * fibonacciInt (n + 3) =
          -(fibonacciInt (n + 1) ^ 2 - fibonacciInt n * fibonacciInt (n + 2)) := by
        rw [h₂, h₁]
        ring
      _ = -((-1 : Int) ^ n) := by rw [ih]
      _ = (-1 : Int) ^ (n + 1) := by rw [pow_succ]; ring

/-- List length distributes over append, as requested in the exercise. -/
@[book_ref "co5-exer-list-length"]
theorem list_length_append {α : Type u} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  simp

/-- A list-case eliminator out of a sum, with one function for each tagged case. -/
@[book_ref "co5-exer-sum-cases"]
def sumCaseFunction {A : Type u} {B : Type v} {C : Type w}
    (onLeft : A → C) (onRight : B → C) : A ⊕ B → C := Sum.elim onLeft onRight

/-- The dependent recursor shape for lists: a nil case and a cons case using the tail result. -/
@[book_ref "co5-exer-sum-cases"]
def ListRecursorShape (A : Type u) (P : List A → Sort v) :=
  P [] → (∀ a xs, P xs → P (a :: xs)) → ∀ xs, P xs

end Foundations.InductionAndRecursion

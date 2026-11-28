module

public meta import WebMeta
public import Foundations.InductionAndRecursion
public import Mathlib.Tactic
public import Mathlib.Data.Int.Basic



@[expose]
public section

set_option autoImplicit false
universe u v w

namespace Foundations.InductiveTypes

open Foundations.InductionAndRecursion
open Foundations.InductionAndRecursion

/-! # Inductive types and mathematical structures -/

/-- The family of rule-closed subsets of an ambient universe. -/
@[book_ref "ch08-def-inductive-set"]
def ClosedSets {α : Type u} (U : Set α) (R : Set (RuleOn U)) : Set (Set α) := RuleClosedSets U R

/-- The rule-generated set, defined as the intersection of all closed supersets. -/
@[book_ref "ch08-def-inductive-set"]
def GeneratedSet {α : Type u} (U : Set α) (R : Set (RuleOn U)) : Set α := RuleGeneratedSet U R

/-- Rule induction for the least generated set. -/
@[book_ref "ch08-thm-generated-induction"]
theorem generatedSet_induction {α : Type u} (U : Set α) (R : Set (RuleOn U)) (P : α → Prop)
  (step : ∀ r ∈ R, r.premises ⊆ GeneratedSet U R → (∀ s ∈ r.premises, P s) → P r.conclusion) :
    ∀ x ∈ GeneratedSet U R, P x := ruleGeneratedSet_induction U R P step

/-- The one-step rule operator maps a premise set to conclusions of applicable rules. -/
def RuleOperator {α : Type u} (U : Set α) (R : Set (RuleOn U)) (B : Set α) : Set α :=
  {x | ∃ r ∈ R, r.conclusion = x ∧ r.premises ⊆ B}

private theorem ruleOperator_mono {α : Type u} (U : Set α) (R : Set (RuleOn U)) :
    Monotone (RuleOperator U R) := by
  intro A B hAB x hx
  rcases hx with ⟨r, hr, rfl, hp⟩
  exact ⟨r, hr, rfl, fun y hy => hAB (hp hy)⟩

/-- The rule-generated set is the least fixed point of its one-step rule operator. -/
@[book_ref "ch08-prop-least-fixed"]
theorem generatedSet_is_least_fixedPoint {α : Type u} (U : Set α) (R : Set (RuleOn U)) :
    RuleOperator U R (GeneratedSet U R) = GeneratedSet U R ∧
      ∀ B : Set α, RuleOperator U R B = B → GeneratedSet U R ⊆ B := by
  let A := GeneratedSet U R
  have hAclosed : RuleClosedUnder U R A := by simpa [A, GeneratedSet] using (ruleGeneratedSet_least U R).1
  have hOpA : RuleOperator U R A ⊆ A := by
    intro x hx
    rcases hx with ⟨r, hr, rfl, hp⟩
    exact hAclosed.2 r hr hp
  have hOpOp : RuleOperator U R (RuleOperator U R A) ⊆ RuleOperator U R A := ruleOperator_mono U R hOpA
  have hOpClosed : RuleClosedUnder U R (RuleOperator U R A) := by
    constructor
    · intro x hx
      rcases hx with ⟨r, hr, rfl, _⟩
      exact r.conclusion_mem
    · intro r hr hp
      exact hOpOp ⟨r, hr, rfl, hp⟩
  have hAOp : A ⊆ RuleOperator U R A := by
    simpa [A, GeneratedSet] using (ruleGeneratedSet_least U R).2 (RuleOperator U R A) hOpClosed
  have hfixed : RuleOperator U R A = A := Set.Subset.antisymm hOpA hAOp
  have hleast : ∀ B : Set α, RuleOperator U R B = B → A ⊆ B := by
    intro B hB
    have hBU : B ⊆ U := by
      intro x hx
      rw [← hB] at hx
      rcases hx with ⟨r, hr, rfl, _⟩
      exact r.conclusion_mem
    have hBclosed : RuleClosedUnder U R B := by
      constructor
      · exact hBU
      · intro r hr hp
        rw [← hB]
        exact ⟨r, hr, rfl, hp⟩
    simpa [A, GeneratedSet] using (ruleGeneratedSet_least U R).2 B hBclosed
  exact ⟨by simpa [A] using hfixed, hleast⟩

/-- A finite list is a formation sequence when each entry follows from an earlier rule. -/
@[book_ref "ch08-def-derivation"]
def FormationSequence {α : Type u} (U : Set α) (R : Set (RuleOn U)) (xs : List α) : Prop :=
  ∀ i (hi : i < xs.length), ∃ r ∈ R, r.conclusion = xs[i] ∧ r.premises ⊆ {x | x ∈ xs.take i}

/-- An element is derivable when it occurs in a finite formation sequence. -/
@[book_ref "ch08-def-derivation"]
def Derivable {α : Type u} (U : Set α) (R : Set (RuleOn U)) (x : α) : Prop :=
  ∃ xs : List α, FormationSequence U R xs ∧ x ∈ xs

/-- Evenness is generated from zero by repeated addition of two. -/
@[book_ref "ch08-ex-even"]
theorem even_iff_exists_double (n : Nat) : Foundations.InductionAndRecursion.Even n ↔ ∃ k, n = 2 * k := Foundations.InductionAndRecursion.Even.iff_exists n

/-- A rule system has the nullary rule for zero and one-premise rules adding two. -/
def NatEvenRule (premises : Set Nat) (conclusion : Nat) : Prop := (premises = ∅ ∧ conclusion = 0) ∨ ∃ n, premises = {n} ∧ conclusion = n + 2

/-- A set is closed under the even-number rules. -/
def ClosedUnderNatEvenRules (B : Set Nat) : Prop := ∀ S n, NatEvenRule S n → S ⊆ B → n ∈ B

/-- The full set of naturals is closed under the even-number rules, but evenness does not hold everywhere. -/
@[book_ref "ch08-ex-closed-not-generated"]
theorem closed_universe_not_generated_even : ClosedUnderNatEvenRules Set.univ ∧ (∀ S n, NatEvenRule S n → S ⊆ {n | Foundations.InductionAndRecursion.Even n} → n ∈ {n | Foundations.InductionAndRecursion.Even n}) ∧ ∃ n, n ∈ (Set.univ : Set Nat) ∧ n ∉ {n | Foundations.InductionAndRecursion.Even n} := by
  refine ⟨?_, ?_, ?_⟩
  · intro S n hRule _
    rcases hRule with ⟨_, rfl⟩ | ⟨k, _, rfl⟩ <;> simp
  · intro S n hRule hS
    rcases hRule with ⟨_, rfl⟩ | ⟨k, hS', rfl⟩
    · simpa using Foundations.InductionAndRecursion.Even.zero
    · have hk : Foundations.InductionAndRecursion.Even k := hS (show k ∈ S by simp [hS'])
      exact Foundations.InductionAndRecursion.Even.add_two k hk
  · refine ⟨1, Set.mem_univ _, ?_⟩
    intro h
    obtain ⟨k, hk⟩ := (even_iff_exists_double 1).mp h
    omega

/-- A dependent recursor for the Nat constructor signature. -/
@[book_ref "ch08-def-recursor", book_ref "ch08-def-lean-recursor"]
def NatRecursor {M : Nat → Sort u} (zero : M 0) (succ : ∀ n, M n → M (n + 1)) : ∀ n, M n := Nat.rec zero succ

/-- The successor computation rule of `Nat.rec` is definitional. -/
theorem natRecursor_succ {M : Nat → Sort u} (zero : M 0) (succ : ∀ n, M n → M (n + 1)) (n : Nat) : NatRecursor zero succ (n + 1) = succ n (NatRecursor zero succ n) := rfl

/-- The propositional instance of the recursor is ordinary induction. -/
@[book_ref "ch08-def-induction-principle", book_ref "ch08-prop-nat-induction"]
theorem natInductionPrinciple (P : Nat → Prop) (hz : P 0) (hs : ∀ n, P n → P (n + 1)) : ∀ n, P n := Nat.rec hz hs

/-- The strong induction principle on natural numbers. -/
@[book_ref "ch08-def-complete-induction"]
def CompleteInduction : Prop := ∀ P : Nat → Prop, (∀ n, (∀ m, m < n → P m) → P n) → ∀ n, P n

/-- Complete induction follows from ordinary induction using the auxiliary property of all smaller values. -/
@[book_ref "ch08-thm-complete-from-ordinary", book_ref "ch08-exer-strong"]
theorem ordinary_induction_implies_complete : OrdinaryInduction → CompleteInduction := by
  intro hOrdinary P hStep
  let Q : Nat → Prop := fun n => ∀ m, m < n → P m
  have hQzero : Q 0 := by intro m hm; omega
  have hQsucc : ∀ n, Q n → Q (n + 1) := by
    intro n hqn m hmn
    by_cases hlt : m < n
    · exact hqn m hlt
    · have heq : m = n := by omega
      subst m
      exact hStep n hqn
  have hQ : ∀ n, Q n := hOrdinary Q hQzero hQsucc
  intro n
  exact hStep n (hQ n)

/-- Complete induction implies ordinary induction, so the two principles are equivalent. -/
@[book_ref "ch08-exer-strong"]
theorem complete_induction_iff_ordinary : CompleteInduction ↔ OrdinaryInduction := strong_induction_iff_ordinary.symm

/-- A set on a type is a predicate on its elements, and membership is predicate application. -/
@[book_ref "ch08-def-set"]
abbrev PredicateSet (α : Type u) := α → Prop

/-- The reflexive-transitive closure generated by reflexivity and relation steps. -/
@[book_ref "ch08-def-star"]
abbrev ReflexiveTransitiveClosure {α : Type} (r : α → α → Prop) := Foundations.InductionAndRecursion.Star r

/-- The closure is reflexive, transitive, contains the given relation, and is least with those properties. -/
@[book_ref "ch08-prop-star-least"]
theorem star_is_least {α : Type} {r s : α → α → Prop}
    (href : ∀ a, s a a) (hstep : ∀ a b, r a b → s a b)
    (htrans : ∀ a b c, s a b → s b c → s a c) :
    (∀ a, Foundations.InductionAndRecursion.Star r a a) ∧ (∀ a b, r a b → Foundations.InductionAndRecursion.Star r a b) ∧
      (∀ a b c, Foundations.InductionAndRecursion.Star r a b → Foundations.InductionAndRecursion.Star r b c → Foundations.InductionAndRecursion.Star r a c) ∧ (∀ a b, Foundations.InductionAndRecursion.Star r a b → s a b) := by
  refine ⟨Foundations.InductionAndRecursion.Star.refl, ?_, ?_, ?_⟩
  · intro a b hab
    exact Foundations.InductionAndRecursion.Star.single hab
  · intro a b c hab hbc
    exact Foundations.InductionAndRecursion.Star.trans hab hbc
  · intro a b hab
    induction hab with
    | refl => exact href _
    | tail _ hbc ih => exact htrans _ _ _ ih (hstep _ _ hbc)

/-- Proper immediate subterms of binary trees. -/
inductive ImmediateSubterm {α : Type} : Foundations.InductionAndRecursion.Tree α → Foundations.InductionAndRecursion.Tree α → Prop where
  | left {l r : Foundations.InductionAndRecursion.Tree α} {a : α} : ImmediateSubterm l (Foundations.InductionAndRecursion.Tree.node l a r)
  | right {l r : Foundations.InductionAndRecursion.Tree α} {a : α} : ImmediateSubterm r (Foundations.InductionAndRecursion.Tree.node l a r)

/-- The proper-subterm relation is the transitive closure of immediate subterms. -/
@[book_ref "ch08-def-subterm"]
def TreeSubterm {α : Type} : Foundations.InductionAndRecursion.Tree α → Foundations.InductionAndRecursion.Tree α → Prop := Relation.TransGen ImmediateSubterm

/-- Height on binary trees, with zero at leaves and one plus the maximum at nodes. -/
def treeHeight {α : Type} : Foundations.InductionAndRecursion.Tree α → Nat
  | Foundations.InductionAndRecursion.Tree.leaf => 0
  | Foundations.InductionAndRecursion.Tree.node l _ r => 1 + max (treeHeight l) (treeHeight r)

private theorem treeHeight_decreases_immediate {α : Type} {s t : Foundations.InductionAndRecursion.Tree α} (h : ImmediateSubterm s t) : treeHeight s < treeHeight t := by
  cases h <;> simp [treeHeight] <;> omega

/-- Tree height strictly decreases along the transitive proper-subterm relation. -/
@[book_ref "ch08-lem-height-decrease"]
theorem treeHeight_decreases_subterm {α : Type} {s t : Foundations.InductionAndRecursion.Tree α} (h : TreeSubterm s t) : treeHeight s < treeHeight t := by
  induction h with
  | single h => exact treeHeight_decreases_immediate h
  | tail hst htu ih => exact lt_trans ih (treeHeight_decreases_immediate htu)

/-- The proper-subterm relation on trees is well-founded, witnessed by tree height. -/
theorem treeSubterm_wellFounded {α : Type} : WellFounded (@TreeSubterm α) := by
  refine (WellFounded.onFun (r := Nat.lt) (f := treeHeight) Nat.lt_wfRel.wf).mono ?_
  intro s t h
  exact treeHeight_decreases_subterm h

/- The user-defined tree recursor and its corresponding induction rule. -/

/-- The dependent type of `Tree.rec` for a motive on binary trees. -/
@[book_ref "ch08-exer-recursor"]
def TreeRecursorType {α : Type} (M : Foundations.InductionAndRecursion.Tree α → Sort u) : Sort u :=
  M Foundations.InductionAndRecursion.Tree.leaf →
    (∀ l a r, M l → M r → M (Foundations.InductionAndRecursion.Tree.node l a r)) → ∀ t, M t

/-- The depth function defined directly by the `Tree` recursor. -/
@[book_ref "ch08-exer-recursor"]
noncomputable def treeDepthByRec {α : Type} : Foundations.InductionAndRecursion.Tree α → Nat :=
  Foundations.InductionAndRecursion.Tree.rec (motive := fun _ => Nat) 0 (fun _ _ _ ihl ihr => 1 + max ihl ihr)

/-- Tree induction has one induction hypothesis for each recursive child. -/
@[book_ref "ch08-exer-recursor"]
theorem treeInductionPrinciple {α : Type} (P : Foundations.InductionAndRecursion.Tree α → Prop)
    (hleaf : P Foundations.InductionAndRecursion.Tree.leaf)
    (hnode : ∀ l a r, P l → P r → P (Foundations.InductionAndRecursion.Tree.node l a r)) : ∀ t, P t :=
  Foundations.InductionAndRecursion.Tree.rec hleaf hnode

/-- The recursor-defined tree depth agrees with the pattern-matching height. -/
@[book_ref "ch08-exer-recursor"]
theorem treeDepthByRec_eq_height {α : Type} (t : Foundations.InductionAndRecursion.Tree α) : treeDepthByRec t = treeHeight t := by
  induction t with
  | leaf => rfl
  | node l a r ihl ihr =>
      simp [treeDepthByRec, treeHeight]
      change max (treeDepthByRec l) (treeDepthByRec r) = max (treeHeight l) (treeHeight r)
      rw [ihl, ihr]

/-- The accessibility formulation of a well-founded relation. -/
@[book_ref "ch08-def-well-founded"]
def IsWellFounded {α : Type u} (r : α → α → Prop) : Prop := WellFounded r

/-- Accessibility yields well-founded induction. -/
@[book_ref "ch08-thm-wf-induction"]
theorem wellFoundedInduction {α : Type u} {r : α → α → Prop} (hwf : WellFounded r)
    (P : α → Prop) (step : ∀ a, (∀ b, r b a → P b) → P a) : ∀ a, P a := by
  intro a
  exact hwf.induction (C := P) a step

/-- A type with nullary and unary recursive constructors and their dependent recursor. -/
structure UnaryInductive where
  I : Type u
  zero : I
  succ : I → I
  exhaustive : ∀ x, x = zero ∨ ∃ y, x = succ y
  elim : {M : I → Sort (u + 1)} → M zero → (∀ n, M n → M (succ n)) → ∀ n, M n
  elim_zero : ∀ {M : I → Sort (u + 1)} (z : M zero) (s : ∀ n, M n → M (succ n)), elim z s zero = z
  elim_succ : ∀ {M : I → Sort (u + 1)} (z : M zero) (s : ∀ n, M n → M (succ n)) n, elim z s (succ n) = s n (elim z s n)

/-- No confusion means constructors are disjoint and injective and every element is a constructor application. -/
@[book_ref "ch08-def-no-confusion"]
def UnaryNoConfusion (I : UnaryInductive.{u}) : Prop :=
  (∀ t, I.zero ≠ I.succ t) ∧ Function.Injective I.succ ∧ (∀ x, x = I.zero ∨ ∃ y, x = I.succ y)

/-- The dependent recursor gives disjointness of constructors and injectivity of the recursive constructor. -/
@[book_ref "ch08-prop-no-confusion"]
theorem unaryInductive_noConfusion (I : UnaryInductive.{u}) : UnaryNoConfusion I := by
  refine ⟨?_, ?_, I.exhaustive⟩
  · intro t h
    let discriminator : I.I → Bool := fun x => (I.elim (M := fun _ => ULift.{u, 0} Bool) (ULift.up true) (fun _ _ => ULift.up false) x).down
    have hb : discriminator I.zero = discriminator (I.succ t) := congrArg discriminator h
    have hzero : discriminator I.zero = true := by simp [discriminator, I.elim_zero]
    have hsucc : discriminator (I.succ t) = false := by simp [discriminator, I.elim_succ]
    rw [hzero, hsucc] at hb
    cases hb
  · intro s t h
    let pred : I.I → I.I := I.elim (M := fun _ => I.I) I.zero (fun n _ => n)
    have hp : pred (I.succ s) = pred (I.succ t) := congrArg pred h
    simpa [pred, I.elim_succ] using hp

/-- A unary algebra consists of an object and the operations for the zero/successor signature. -/
structure NatAlgebra where
  Carrier : Type u
  zero : Carrier
  succ : Carrier → Carrier

/-- The eliminator of `Nat` is the unique homomorphism into every unary algebra. -/
theorem natAlgebra_initial (A : NatAlgebra.{u}) :
    ∃! f : Nat → A.Carrier, f 0 = A.zero ∧ ∀ n, f (n + 1) = A.succ (f n) := by
  let recursor : Nat → A.Carrier := Nat.rec A.zero (fun _ ih => A.succ ih)
  refine ⟨recursor, ⟨rfl, ?_⟩, ?_⟩
  · intro n
    rfl
  · intro f hf
    funext n
    induction n with
    | zero => exact hf.1
    | succ n ih =>
        change f (n + 1) = A.succ (recursor n)
        rw [hf.2 n, ih]

/-- A category of algebras for a fixed signature, with homomorphisms as morphisms. -/
structure AlgebraCategory where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z} (f : Hom Y Z) (g : Hom X Y) (h : Hom W X), comp f (comp g h) = comp (comp f g) h

/-- Initiality is existence and uniqueness of a homomorphism into every algebra of the signature. -/
@[book_ref "ch08-def-initial-algebra"]
def IsInitial (C : AlgebraCategory.{u, v}) (I : C.Obj) : Prop := ∀ X, ∃ f : C.Hom I X, ∀ g : C.Hom I X, g = f

/-- Any two initial algebras for one signature have mutually inverse homomorphisms. -/
@[book_ref "ch08-prop-initial-iso"]
theorem initial_algebras_isomorphic (C : AlgebraCategory.{u, v}) (I J : C.Obj)
    (hI : IsInitial C I) (hJ : IsInitial C J) :
    ∃ f : C.Hom I J, ∃ g : C.Hom J I, C.comp g f = C.id I ∧ C.comp f g = C.id J := by
  obtain ⟨f, hf⟩ := hI J
  obtain ⟨g, hg⟩ := hJ I
  refine ⟨f, g, ?_, ?_⟩
  · calc
      C.comp g f = Classical.choose (hI I) := (Classical.choose_spec (hI I)) (C.comp g f)
      _ = C.id I := ((Classical.choose_spec (hI I)) (C.id I)).symm
  · calc
      C.comp f g = Classical.choose (hJ J) := (Classical.choose_spec (hJ J)) (C.comp f g)
      _ = C.id J := ((Classical.choose_spec (hJ J)) (C.id J)).symm

/-- A setoid quotient is the type of classes generated by its equivalence relation. -/
@[book_ref "ch08-def-quotient"]
abbrev QuotientType {α : Type u} (s : Setoid α) := Quotient s

/-- A function respecting a setoid descends uniquely to its quotient. -/
@[book_ref "ch08-thm-quot-lift"]
theorem quotient_lift_unique {α : Type u} {β : Sort (max (u + 1) v)} (s : Setoid α)
    (f : α → β) (hrespects : ∀ a b, s.r a b → f a = f b) :
    ∃! g : Quotient s → β, ∀ a, g (Quotient.mk s a) = f a := by
  refine ⟨Quotient.lift f (fun a b h => hrespects a b h), ?_, ?_⟩
  · intro a
    rfl
  · intro g hg
    funext q
    induction q using Quotient.ind with
    | _ a => simpa using hg a

/-- A structure extension retains every parent field and adds an associativity law. -/
@[book_ref "ch08-def-structure-extension"]
abbrev ExtendedSemigroup := Foundations.InductionAndRecursion.Semigroup

/-- Elements generated by the identity, the chosen subset, inverses, and products. -/
inductive GeneratedSubgroup {G : Type u} [Group G] (S : Set G) : G → Prop where
  | one : GeneratedSubgroup S 1
  | generator {x} : x ∈ S → GeneratedSubgroup S x
  | inv {x} : GeneratedSubgroup S x → GeneratedSubgroup S x⁻¹
  | mul {x y} : GeneratedSubgroup S x → GeneratedSubgroup S y → GeneratedSubgroup S (x * y)

/-- A subset is a subgroup when it contains the identity and is closed under inverse and product. -/
def IsSubgroupSet {G : Type u} [Group G] (H : Set G) : Prop :=
  1 ∈ H ∧ (∀ x, x ∈ H → x⁻¹ ∈ H) ∧ (∀ x y, x ∈ H → y ∈ H → x * y ∈ H)

/-- The rule-generated subgroup is a subgroup and is contained in every subgroup containing the generators. -/
@[book_ref "ch08-exer-closure"]
theorem generatedSubgroup_is_least {G : Type u} [Group G] (S : Set G) :
    IsSubgroupSet {x | GeneratedSubgroup S x} ∧
      ∀ H : Set G, IsSubgroupSet H → S ⊆ H → {x | GeneratedSubgroup S x} ⊆ H := by
  constructor
  · refine ⟨GeneratedSubgroup.one, ?_, ?_⟩
    · intro x hx
      exact GeneratedSubgroup.inv hx
    · intro x y hx hy
      exact GeneratedSubgroup.mul hx hy
  · intro H hH hS x hx
    induction hx with
    | one => exact hH.1
    | generator hx => exact hS hx
    | inv _ ih => exact hH.2.1 _ ih
    | mul _ _ ihx ihy => exact hH.2.2 _ _ ihx ihy

/-- The imported Euclidean algorithm is the well-founded recursion on the second argument. -/
@[book_ref "ch08-ex-euclid"]
theorem euclidGcd_positive (a b : Nat) (h : 0 < a ∨ 0 < b) : 0 < Foundations.InductionAndRecursion.gcd a b := Foundations.InductionAndRecursion.gcd_pos a b h

/-- The equation `f n = f (n+1)+1` has no solution in natural-valued functions. -/
@[book_ref "ch08-ex-no-solution", book_ref "ch08-exer-wf"]
theorem no_succ_decreasing_function : ¬ ∃ f : Nat → Nat, ∀ n, f n = f (n + 1) + 1 := by
  rintro ⟨f, hf⟩
  have hiter : ∀ k, f 0 = f k + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          f 0 = f k + k := ih
          _ = (f (k + 1) + 1) + k := by rw [hf k]
          _ = f (k + 1) + (k + 1) := by omega
  have h := hiter (f 0 + 1)
  omega

/-- Binary exponentiation recurses on the exponent halved at each step. -/
@[book_ref "ch08-exer-wf"]
def binaryPower (a : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => if (n + 1) % 2 = 0 then binaryPower (a * a) ((n + 1) / 2) else a * binaryPower (a * a) ((n + 1) / 2)
termination_by n => n
decreasing_by
  all_goals
    apply Nat.div_lt_self
    · omega
    · omega

/-- Halving strictly decreases each positive exponent, so it is a valid recursion measure. -/
@[book_ref "ch08-exer-wf"]
theorem half_measure_decreases {n : Nat} (hn : 0 < n) : n / 2 < n := by omega

/-- The usual strict order on the integers is not well-founded. -/
@[book_ref "ch08-exer-wf"]
theorem int_lt_not_wellFounded : ¬ WellFounded (fun a b : Int => a < b) := by
  intro hwf
  have hnot : ∀ a : Int, Acc (fun x y : Int => x < y) a → False := fun a ha =>
    Acc.rec (motive := fun _ _ => False) (fun x _ ih => ih (x - 1) (by omega)) ha
  exact hnot 0 (hwf.apply 0)

/-- A structurally recursive append operation on lists. -/
def listAppend {α : Type u} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: listAppend xs ys

/-- A structurally recursive list reversal. -/
def listReverse {α : Type u} : List α → List α
  | [] => []
  | x :: xs => listAppend (listReverse xs) [x]

private theorem listAppend_assoc {α : Type u} (xs ys zs : List α) :
    listAppend (listAppend xs ys) zs = listAppend xs (listAppend ys zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listAppend, ih]

private theorem listAppend_nil_right {α : Type u} (xs : List α) : listAppend xs [] = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listAppend, ih]

private theorem listReverse_append {α : Type u} (xs ys : List α) :
    listReverse (listAppend xs ys) = listAppend (listReverse ys) (listReverse xs) := by
  induction xs with
  | nil => simp [listAppend, listReverse, listAppend_nil_right]
  | cons x xs ih =>
      calc
        listReverse (listAppend (x :: xs) ys) = listAppend (listReverse (listAppend xs ys)) [x] := rfl
        _ = listAppend (listAppend (listReverse ys) (listReverse xs)) [x] := by rw [ih]
        _ = listAppend (listReverse ys) (listAppend (listReverse xs) [x]) := listAppend_assoc _ _ _

/-- Reversing a list twice returns the original list. -/
@[book_ref "ch08-exer-rev"]
theorem listReverse_involutive {α : Type u} (xs : List α) : listReverse (listReverse xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change listReverse (listAppend (listReverse xs) [x]) = x :: xs
      rw [listReverse_append, ih]
      rfl

/-- A monoid represented as a structure with carrier supplied as a parameter. -/
structure MonoidStructure (α : Type u) where
  op : α → α → α
  one : α
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  one_op : ∀ a, op one a = a
  op_one : ∀ a, op a one = a

/-- The same monoid data registered as a type class for instance synthesis. -/
class MonoidClass (α : Type u) where
  op : α → α → α
  one : α
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  one_op : ∀ a, op one a = a
  op_one : ∀ a, op a one = a

namespace MonoidStructure

def pow {α : Type u} (M : MonoidStructure α) (a : α) : Nat → α
  | 0 => M.one
  | n + 1 => M.op (pow M a n) a

/-- In a bundled monoid structure, powers turn addition of exponents into multiplication. -/
@[book_ref "ch08-exer-structures"]
theorem pow_add {α : Type u} (M : MonoidStructure α) (a : α) (m n : Nat) :
    M.pow a (m + n) = M.op (M.pow a m) (M.pow a n) := by
  induction n with
  | zero => simp [pow, M.op_one]
  | succ n ih =>
      rw [Nat.add_succ, pow, pow, ih, M.assoc]

end MonoidStructure

namespace MonoidClass

def pow {α : Type u} [M : MonoidClass α] (a : α) : Nat → α
  | 0 => M.one
  | n + 1 => M.op (pow a n) a

/-- In the type-class presentation, instance search supplies the same monoid laws. -/
@[book_ref "ch08-exer-structures"]
theorem pow_add {α : Type u} [M : MonoidClass α] (a : α) (m n : Nat) :
    pow a (m + n) = M.op (pow a m) (pow a n) := by
  induction n with
  | zero => simp [pow, M.op_one]
  | succ n ih =>
      rw [Nat.add_succ, pow, pow, ih, M.assoc]

end MonoidClass

/-- Full second-order induction quantifies over every predicate on the model. -/
@[book_ref "ch08-def-second-order-induction"]
def FullSecondOrderInduction (α : Type u) (zero : α) (succ : α → α) : Prop :=
  ∀ P : α → Prop, P zero → (∀ n, P n → P (succ n)) → ∀ n, P n

/-- A full second-order Peano model has zero, successor, full induction, and recursively specified arithmetic operations. -/
structure FullNatModel where
  Carrier : Type u
  zero : Carrier
  succ : Carrier → Carrier
  zero_ne_succ : ∀ n, zero ≠ succ n
  succ_injective : Function.Injective succ
  induction : FullSecondOrderInduction Carrier zero succ
  add : Carrier → Carrier → Carrier
  add_zero : ∀ a, add a zero = a
  add_succ : ∀ a b, add a (succ b) = succ (add a b)
  mul : Carrier → Carrier → Carrier
  mul_zero : ∀ a, mul a zero = zero
  mul_succ : ∀ a b, mul a (succ b) = add (mul a b) a

namespace FullNatModel

variable (M : FullNatModel.{u})

def ofNat : Nat → M.Carrier := Nat.rec M.zero (fun _ ih => M.succ ih)

theorem ofNat_injective : Function.Injective M.ofNat := by
  intro n
  induction n with
  | zero =>
      intro m h
      cases m with
      | zero => rfl
      | succ m => exact False.elim (M.zero_ne_succ (M.ofNat m) h)
  | succ n ih =>
      intro m h
      cases m with
      | zero => exact False.elim (M.zero_ne_succ (M.ofNat n) h.symm)
      | succ m => exact congrArg Nat.succ (ih (M.succ_injective h))

theorem ofNat_surjective : Function.Surjective M.ofNat := by
  apply M.induction (fun x => ∃ n, M.ofNat n = x)
  · exact ⟨0, rfl⟩
  · intro x ⟨n, hn⟩
    exact ⟨n + 1, by simpa [ofNat] using congrArg M.succ hn⟩

noncomputable def standardEquiv : Nat ≃ M.Carrier := Equiv.ofBijective M.ofNat ⟨ofNat_injective M, ofNat_surjective M⟩

theorem ofNat_add (m n : Nat) : M.ofNat (m + n) = M.add (M.ofNat m) (M.ofNat n) := by
  induction n with
  | zero => simpa [ofNat] using (M.add_zero (M.ofNat m)).symm
  | succ n ih =>
      change M.succ (M.ofNat (m + n)) = M.add (M.ofNat m) (M.succ (M.ofNat n))
      rw [ih, M.add_succ]

theorem ofNat_mul (m n : Nat) : M.ofNat (m * n) = M.mul (M.ofNat m) (M.ofNat n) := by
  induction n with
  | zero => simpa [ofNat] using (M.mul_zero (M.ofNat m)).symm
  | succ n ih =>
      rw [Nat.mul_succ]
      change M.ofNat (m * n + m) = M.mul (M.ofNat m) (M.succ (M.ofNat n))
      rw [ofNat_add, ih, M.mul_succ]

end FullNatModel

/-- Under full second-order semantics, every model is isomorphic to the standard natural numbers, including arithmetic operations. -/
@[book_ref "ch08-thm-second-order-categorical"]
theorem secondOrderNatModels_categorical (M N : FullNatModel.{u}) :
    ∃ e : M.Carrier ≃ N.Carrier, e M.zero = N.zero ∧ (∀ x, e (M.succ x) = N.succ (e x)) ∧
      (∀ x y, e (M.add x y) = N.add (e x) (e y)) ∧ (∀ x y, e (M.mul x y) = N.mul (e x) (e y)) := by
  let e : M.Carrier ≃ N.Carrier := (M.standardEquiv).symm.trans N.standardEquiv
  have heq (n : Nat) : e (M.ofNat n) = N.ofNat n := by
    calc
      e (M.ofNat n) = N.standardEquiv (M.standardEquiv.symm (M.ofNat n)) := rfl
      _ = N.standardEquiv n := congrArg N.standardEquiv (Equiv.symm_apply_apply M.standardEquiv n)
      _ = N.ofNat n := rfl
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · simpa [FullNatModel.ofNat] using heq 0
  · intro x
    obtain ⟨n, rfl⟩ := M.ofNat_surjective x
    calc
      e (M.succ (M.ofNat n)) = e (M.ofNat (n + 1)) := by congr 1
      _ = N.ofNat (n + 1) := heq _
      _ = N.succ (e (M.ofNat n)) := by rw [heq n]; rfl
  · intro x y
    obtain ⟨m, rfl⟩ := M.ofNat_surjective x
    obtain ⟨n, rfl⟩ := M.ofNat_surjective y
    calc
      e (M.add (M.ofNat m) (M.ofNat n)) = e (M.ofNat (m + n)) := by rw [← M.ofNat_add m n]
      _ = N.ofNat (m + n) := heq _
      _ = N.add (N.ofNat m) (N.ofNat n) := N.ofNat_add m n
      _ = N.add (e (M.ofNat m)) (e (M.ofNat n)) := by rw [heq m, heq n]
  · intro x y
    obtain ⟨m, rfl⟩ := M.ofNat_surjective x
    obtain ⟨n, rfl⟩ := M.ofNat_surjective y
    calc
      e (M.mul (M.ofNat m) (M.ofNat n)) = e (M.ofNat (m * n)) := by rw [← M.ofNat_mul m n]
      _ = N.ofNat (m * n) := heq _
      _ = N.mul (N.ofNat m) (N.ofNat n) := N.ofNat_mul m n
      _ = N.mul (e (M.ofNat m)) (e (M.ofNat n)) := by rw [heq m, heq n]

/-! ## W-types as generic positive signatures -/

/-- A W-type constructor signature has tags and, for each tag, a type of recursive positions. -/
@[book_ref "ch08-def-inductive-type"]
inductive WType (Tag : Type u) (Position : Tag → Type v) : Type (max u v) where
  | sup (tag : Tag) (children : Position tag → WType Tag Position) : WType Tag Position

/-- An algebra for a W-signature interprets each tag using its recursively placed arguments. -/
@[book_ref "ch08-def-initial-algebra"]
structure WAlgebra (Tag : Type u) (Position : Tag → Type v) where
  Carrier : Type w
  op : ∀ tag, (Position tag → Carrier) → Carrier

/-- A homomorphism of W-algebras commutes with every constructor operation. -/
def WAlgebraHom {Tag : Type u} {Position : Tag → Type v} (A B : WAlgebra Tag Position)
    (f : A.Carrier → B.Carrier) : Prop := ∀ tag children, f (A.op tag children) = B.op tag (fun p => f (children p))

namespace WType

variable {Tag : Type u} {Position : Tag → Type v}

/-- The canonical algebra on a W-type, using its constructor as the operation. -/
def canonicalAlgebra : WAlgebra Tag Position where
  Carrier := WType Tag Position
  op := WType.sup

/-- The W-type recursor into an algebra, with the recursor's computation rule. -/
@[book_ref "ch08-def-recursor"]
noncomputable def recursor (A : WAlgebra Tag Position) : WType Tag Position → A.Carrier :=
  WType.rec (motive := fun _ => A.Carrier) (fun tag _ ih => A.op tag ih)

/-- The W-type recursor is the unique homomorphism into every algebra for its signature. -/
@[book_ref "ch08-thm-recursor-initial"]
theorem recursor_is_initial (A : WAlgebra Tag Position) :
    ∃! f : WType Tag Position → A.Carrier, WAlgebraHom canonicalAlgebra A f := by
  refine ⟨recursor A, ?_, ?_⟩
  · change ∀ tag children, recursor A (WType.sup tag children) = A.op tag (fun p => recursor A (children p))
    intro tag children
    rfl
  · intro f hf
    funext t
    induction t with
    | sup tag children ih =>
        calc
          f (WType.sup tag children) = A.op tag (fun p => f (children p)) := hf tag children
          _ = A.op tag (fun p => recursor A (children p)) := by congr 1; funext p; exact ih p
          _ = recursor A (WType.sup tag children) := rfl.symm

end WType

/-- The immediate subterm relation on a W-type follows one recursive child position. -/
inductive WImmediateSubterm {Tag : Type u} {Position : Tag → Type v} : WType Tag Position → WType Tag Position → Prop where
  | child {tag : Tag} {children : Position tag → WType Tag Position} (p : Position tag) :
      WImmediateSubterm (children p) (WType.sup tag children)

/-- Proper W-type subterms are the transitive closure of immediate recursive children. -/
@[book_ref "ch08-def-subterm"]
def WSubterm {Tag : Type u} {Position : Tag → Type v} : WType Tag Position → WType Tag Position → Prop := Relation.TransGen WImmediateSubterm

/-- Every W-type is accessible for its proper-subterm relation. -/
@[book_ref "ch08-thm-subterm-wf"]
theorem wType_subterm_wellFounded {Tag : Type u} {Position : Tag → Type v} : WellFounded (@WSubterm Tag Position) := by
  apply WellFounded.intro
  intro t
  induction t with
  | sup tag children ih =>
      apply Acc.intro
      intro s hs
      cases hs with
      | single h => cases h with | child p => exact ih p
      | tail hst htu => cases htu with | child p => exact (ih p).inv hst


/-- Integers are equivalent when their difference is divisible by two. -/
@[book_ref "ch08-exer-quotient"]
def ParitySetoid : Setoid Int where
  r a b := 2 ∣ a - b
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro a
      exact ⟨0, by ring⟩
    · intro a b h
      rcases h with ⟨k, hk⟩
      exact ⟨-k, by omega⟩
    · intro a b c hab hbc
      rcases hab with ⟨k, hk⟩
      rcases hbc with ⟨l, hl⟩
      exact ⟨k + l, by omega⟩

private theorem parity_add_respects {a a' b b' : Int}
    (ha : 2 ∣ a - a') (hb : 2 ∣ b - b') : 2 ∣ (a + b) - (a' + b') := by
  rcases ha with ⟨k, hk⟩
  rcases hb with ⟨l, hl⟩
  exact ⟨k + l, by omega⟩

abbrev ParityQuotient := Quotient ParitySetoid

/-- Addition on parity classes is the quotient lift of integer addition. -/
@[book_ref "ch08-exer-quotient"]
def parityAdd : ParityQuotient → ParityQuotient → ParityQuotient :=
  Quotient.lift (fun a : Int => Quotient.lift (fun b : Int => Quotient.mk ParitySetoid (a + b)) (by
    intro b b' hb
    apply Quotient.sound
    exact parity_add_respects (a := a) (a' := a) (b := b) (b' := b') (by exact ⟨0, by ring⟩) hb)) (by
    intro a a' ha
    funext q
    induction q using Quotient.ind with
    | _ b =>
        apply Quotient.sound
        exact parity_add_respects (a := a) (a' := a') (b := b) (b' := b) ha (by exact ⟨0, by ring⟩))

/-- The lifted addition computes on representatives and the relation is respected in both inputs. -/
@[book_ref "ch08-exer-quotient"]
theorem parityAdd_wellDefined (a a' b b' : Int) (ha : 2 ∣ a - a') (hb : 2 ∣ b - b') :
    parityAdd (Quotient.mk ParitySetoid a) (Quotient.mk ParitySetoid b) =
      parityAdd (Quotient.mk ParitySetoid a') (Quotient.mk ParitySetoid b') := by
  simp [parityAdd]
  apply Quotient.sound
  exact parity_add_respects ha hb

/-- The parity quotient has exactly the two distinct classes of zero and one. -/
@[book_ref "ch08-exer-quotient"]
theorem parityQuotient_exactly_two :
    Quotient.mk ParitySetoid (0 : Int) ≠ Quotient.mk ParitySetoid 1 ∧
      ∀ q : ParityQuotient, q = Quotient.mk ParitySetoid 0 ∨ q = Quotient.mk ParitySetoid 1 := by
  constructor
  · intro h
    have hdvd : 2 ∣ (0 : Int) - 1 := Quotient.exact h
    rcases hdvd with ⟨k, hk⟩
    omega
  · intro q
    induction q using Quotient.ind with
    | _ z =>
        have hmod : z % 2 = 0 ∨ z % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · left
          apply Quotient.sound
          change 2 ∣ z - 0
          refine ⟨z / 2, ?_⟩
          omega
        · right
          apply Quotient.sound
          change 2 ∣ z - 1
          refine ⟨z / 2, ?_⟩
          omega

end Foundations.InductiveTypes

module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Nat.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic
public meta import WebMeta
public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.Computability.Partrec



@[expose]
public section

/-!
# Induction principles and Gödel codes

The declarations in this module are the checked examples used in the chapter on
arithmetic and incompleteness.  Two ideas are formalized, both elementary:

* `Even` is an inductively defined predicate on `ℕ`.  Its recursor is an
  induction principle that follows the *generation* of the predicate rather
  than the numeral structure; `even_induction` states that principle, and
  `pow2_eq` shows the same mechanism at work for the recursor `Nat.rec`.
* `Form` is a miniature language of propositional formulas, and `code` is an
  injective assignment of natural numbers to formulas whose clauses are given
  by a pairing function.  This is a genuine (if small) Gödel numbering: the
  tags make the three constructors distinguishable modulo 4, so injectivity can
  be checked by elementary arithmetic.
-/

namespace LogicAndComputation.Arithmetic

/-! ## An inductive predicate and its induction principle -/

/-- `Even n` holds when `n` is even.  It is generated from `0` by adding `2`;
this is *not* the same as a definition by a bounded quantifier, and its
induction principle is correspondingly different. -/
inductive Even : ℕ → Prop
  | zero : Even 0
  | add_two : Even n → Even (n + 2)

-- BEGIN: ch06-induction
/-- The induction principle generated for `Even`.  To prove that every even
number has a property it suffices to prove the property at `0` and to prove it
at `n + 2` from its truth at `n`.  This is the recursor `Even.rec`, packaged as
an ordinary theorem. -/
theorem even_induction {P : ℕ → Prop} (h0 : P 0) (h2 : ∀ n, Even n → P n → P (n + 2)) :
    ∀ n, Even n → P n := by
  intro n hn
  induction hn with
  | zero => exact h0
  | @add_two n h ih => exact h2 n h ih

/-- A first application: every even number is divisible by two.  The proof is
an induction that follows the generation of `Even`, not the numeral `n`. -/
theorem Even.two_dvd {n : ℕ} (h : Even n) : 2 ∣ n := by
  induction h with
  | zero => exact ⟨0, rfl⟩
  | @add_two n _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by omega⟩

/-- The map `n ↦ 2 ^ n`, defined with the recursor `Nat.rec` instead of by
pattern matching.  `Nat.rec` is exactly the primitive-recursion schema on `ℕ`:
one value for `0` and one rule that may use the value at the predecessor. -/
def pow2 : ℕ → ℕ := fun n => Nat.rec 1 (fun _ ih => 2 * ih) n

/-- One unfolding step of the recursor. -/
theorem pow2_succ (n : ℕ) : pow2 (n + 1) = 2 * pow2 n := rfl

/-- The recursor computes the expected function. -/
theorem pow2_eq (n : ℕ) : pow2 n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow2_succ, ih, Nat.pow_succ]
    ring
-- END: ch06-induction

/-! ## Gödel codes for a small formula language -/

/-- A miniature language: countably many atoms, negation, and implication. -/
inductive Form : Type
  | atom : ℕ → Form
  | neg : Form → Form
  | imp : Form → Form → Form

/-- The Gödel code of a formula.  The three constructors receive the tags `0`,
`1` and `3` modulo `4`, and the two subcodes of an implication are combined
with the Cantor pairing function, so that a single number carries the whole
syntax tree. -/
def code : Form → ℕ
  | .atom n => 2 * n
  | .neg φ => 4 * code φ + 1
  | .imp φ ψ => 4 * Nat.pair (code φ) (code ψ) + 3

-- BEGIN: ch06-godel-code
/-- The coding is injective: distinct formulas receive distinct codes.  This is
the property that makes the code usable as a name for a formula inside
arithmetic. -/
theorem code_injective : Function.Injective code := by
  intro a b h
  induction a generalizing b with
  | atom n =>
    cases b with
    | atom m =>
      simp only [code] at h
      have : n = m := by omega
      rw [this]
    | neg ψ => simp only [code] at h; omega
    | imp ψ χ => simp only [code] at h; omega
  | neg φ ih =>
    cases b with
    | atom m => simp only [code] at h; omega
    | neg ψ =>
      simp only [code] at h
      have hφ : φ = ψ := ih (by omega)
      rw [hφ]
    | imp ψ χ => simp only [code] at h; omega
  | imp φ ψ ihφ ihψ =>
    cases b with
    | atom m => simp only [code] at h; omega
    | neg χ => simp only [code] at h; omega
    | imp χ δ =>
      simp only [code] at h
      have hpair : Nat.pair (code φ) (code ψ) = Nat.pair (code χ) (code δ) := by omega
      obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp hpair
      rw [ihφ h1, ihψ h2]
-- END: ch06-godel-code

/-- Decoding the code of an atom recovers the atom.  This is the computation
that a primitive-recursive decoder performs, checked here on one constructor. -/
theorem code_atom_iff (n m : ℕ) : code (.atom n) = code (.atom m) ↔ n = m := by
  simp only [code]
  omega

end LogicAndComputation.Arithmetic



@[expose]
public section

namespace LogicAndComputation.Arithmetic

/-!
# Arithmetic theories and models

This module uses Mathlib's first-order syntax and semantics for the arithmetic
signature.  The generic deduction-system interface keeps syntactic provability
separate from semantic consequence; this distinction is essential in the
chapter's comparison of truth and provability.
-/

/-- A first-order deduction relation, together with an injective Gödel coding of sentences. -/
structure DeductionSystem (Sentence : Type*) where
  /-- Syntactic derivability from a set of assumptions. -/
  derives : Set Sentence → Sentence → Prop
  /-- The fixed Gödel coding used to speak of computability of theories. -/
  code : Sentence → ℕ
  code_injective : Function.Injective code

namespace DeductionSystem

variable {Sentence : Type*} (D : DeductionSystem Sentence)

/-- The natural-number codes of sentences in a theory. -/
def codes (T : Set Sentence) : Set ℕ := D.code '' T

/-- A set of natural numbers is computably enumerable when membership has a partial-recursive recognizer. -/
def ComputablyEnumerable (s : Set ℕ) : Prop :=
  ∃ p : ℕ →. ℕ, Nat.Partrec p ∧ ∀ n, n ∈ s ↔ 1 ∈ p n

/-- A set of natural numbers is decidable when its characteristic function is computable. -/
noncomputable def DecidableSet (s : Set ℕ) : Prop := by
  classical
  exact ∃ p : ℕ → Bool, Computable p ∧ ∀ n, p n = decide (n ∈ s)

/-- A theory is closed under the stated deductive consequence relation. -/
@[book_ref "ch06-def-theory"]
def IsClosed (T : Set Sentence) : Prop := ∀ A, D.derives T A → A ∈ T

/-- A set of axioms axiomatizes the deductive closure it generates. -/
@[book_ref "ch06-def-theory"]
def Axiomatizes (Γ T : Set Sentence) : Prop := T = {A | D.derives Γ A}

/-- A theory is computably axiomatized if a c.e. set of sentence codes axiomatizes it. -/
@[book_ref "ch06-def-theory"]
def IsComputablyAxiomatized (T : Set Sentence) : Prop :=
  ∃ Γ : Set Sentence, ComputablyEnumerable (D.codes Γ) ∧ Axiomatizes D Γ T

/-- A theory is finitely axiomatized if some finite set of axioms generates it. -/
@[book_ref "ch06-def-theory"]
def IsFinitelyAxiomatized (T : Set Sentence) : Prop :=
  ∃ Γ : Set Sentence, Γ.Finite ∧ Axiomatizes D Γ T

/-- Decidability refers to the set of Gödel codes of theorems, not to sentence syntax alone. -/
@[book_ref "ch06-def-theory"]
def IsDecidable (T : Set Sentence) : Prop := DecidableSet (D.codes T)

/-- A theory is complete if it contains each sentence or its negation.

The sentence type and negation operation are made explicit by the caller, as is
customary for an abstract deduction relation. -/
@[book_ref "ch06-def-theory"]
def Complete (Sentence : Type*) (T : Set Sentence) (neg : Sentence → Sentence) : Prop :=
  ∀ A, A ∈ T ∨ neg A ∈ T

/-- One theory extends another when every theorem of the latter is already in it. -/
@[book_ref "ch06-def-theory"]
def Extends (T T' : Set Sentence) : Prop := T ⊆ T'

/-- An interpretation translates every theorem of the source into a theorem of the target. -/
@[book_ref "ch06-def-theory"]
def Interprets {Sentence' : Type*} (D' : DeductionSystem Sentence')
    (T : Set Sentence) (T' : Set Sentence') (translate : Sentence → Sentence') : Prop :=
  ∀ A, D.derives T A → D'.derives T' (translate A)

end DeductionSystem

/-- The function symbols in the language of arithmetic: zero, successor, addition, and multiplication. -/
inductive ArithFunction : ℕ → Type
  | zero : ArithFunction 0
  | succ : ArithFunction 1
  | add : ArithFunction 2
  | mul : ArithFunction 2
  deriving DecidableEq

/-- The sole nonlogical relation symbol in the language of arithmetic. -/
inductive ArithRelation : ℕ → Type
  | le : ArithRelation 2
  deriving DecidableEq

/-- The first-order language of arithmetic, with the signature specified in the text. -/
@[book_ref "ch06-def-arith-language"]
abbrev L_A : FirstOrder.Language := ⟨ArithFunction, ArithRelation⟩

open FirstOrder FirstOrder.Language

/-- Interpret the language of arithmetic in the standard natural-number structure. -/
@[instance_reducible]
def standardStructure : L_A.Structure ℕ where
  funMap := by
    intro n f xs
    cases f with
    | zero => exact 0
    | succ => exact Nat.succ (xs 0)
    | add => exact xs 0 + xs 1
    | mul => exact xs 0 * xs 1
  RelMap := by
    intro n r xs
    cases r with
    | le => exact xs 0 ≤ xs 1

local instance : L_A.Structure ℕ := standardStructure

/-- The term denoting the numeral `n`, formed by `n` applications of successor to zero. -/
@[book_ref "ch06-def-arith-language"]
def numeral {α : Type*} : ℕ → L_A.Term α
  | 0 => FirstOrder.Language.Constants.term (L := L_A) ArithFunction.zero
  | n + 1 => FirstOrder.Language.Functions.apply₁ (L := L_A) ArithFunction.succ (numeral n)

/-- Numeral terms have their intended value in the standard model. -/
theorem numeral_realize {α : Type*} (v : α → ℕ) (n : ℕ) :
    (numeral (α := α) n).realize v = n := by
  induction n with
  | zero =>
      rw [numeral, FirstOrder.Language.Term.realize_constants]
      rfl
  | succ n ih =>
      rw [numeral, FirstOrder.Language.Term.realize_functions_apply₁, ih]
      rfl

/-- Arguments for a binary symbol, in Mathlib's `Fin 2` representation. -/
def binaryArgs {M : Type*} (x y : M) : Fin 2 → M :=
  Fin.cases x (fun i => Fin.cases y Fin.elim0 i)

/-- The interpretation of the zero symbol in an arithmetic structure. -/
def arithZero (M : Type*) [L_A.Structure M] : M :=
  Structure.funMap (L := L_A) ArithFunction.zero Fin.elim0

/-- The interpretation of successor in an arithmetic structure. -/
def arithSucc {M : Type*} [L_A.Structure M] (x : M) : M :=
  Structure.funMap (L := L_A) ArithFunction.succ (fun _ => x)

/-- The interpretation of addition in an arithmetic structure. -/
def arithAdd {M : Type*} [L_A.Structure M] (x y : M) : M :=
  Structure.funMap (L := L_A) ArithFunction.add (binaryArgs x y)

/-- The interpretation of multiplication in an arithmetic structure. -/
def arithMul {M : Type*} [L_A.Structure M] (x y : M) : M :=
  Structure.funMap (L := L_A) ArithFunction.mul (binaryArgs x y)

/-- The interpretation of the relation symbol `≤` in an arithmetic structure. -/
def arithLe {M : Type*} [L_A.Structure M] (x y : M) : Prop :=
  Structure.RelMap (L := L_A) ArithRelation.le (binaryArgs x y)

/-- The class of first-order structures satisfying precisely Robinson arithmetic's
successor, addition, multiplication, and order axioms. This is the model-theoretic
presentation of Q; it does not identify semantic consequence with a proof calculus. -/
@[book_ref "ch06-def-q"]
class QModel (M : Type*) [L_A.Structure M] : Prop where
  successor_injective : Function.Injective (arithSucc (M := M))
  zero_not_successor : ∀ x : M, arithZero (M := M) ≠ arithSucc x
  predecessor : ∀ x : M, x ≠ arithZero (M := M) → ∃ y : M, arithSucc y = x
  addition_zero : ∀ x : M, arithAdd x (arithZero (M := M)) = x
  addition_successor : ∀ x y : M, arithAdd x (arithSucc y) = arithSucc (arithAdd x y)
  multiplication_zero : ∀ x : M, arithMul x (arithZero (M := M)) = arithZero (M := M)
  multiplication_successor : ∀ x y : M,
    arithMul x (arithSucc y) = arithAdd (arithMul x y) x
  order_definition : ∀ x y : M, arithLe x y ↔ ∃ z : M, arithAdd z x = y

/-- The value of the numeral with `n` successor symbols in any arithmetic structure. -/
def numeralValue {M : Type*} [L_A.Structure M] : ℕ → M
  | 0 => arithZero (M := M)
  | n + 1 => arithSucc (numeralValue n)

/-- Evaluating the syntactic numeral in an arithmetic structure gives its iterated successor. -/
theorem numeral_realize_in {α M : Type*} [L_A.Structure M] (v : α → M) (n : ℕ) :
    (numeral (α := α) n).realize v = numeralValue (M := M) n := by
  induction n with
  | zero =>
      rw [numeral, FirstOrder.Language.Term.realize_constants]
      rfl
  | succ n ih =>
      rw [numeral, FirstOrder.Language.Term.realize_functions_apply₁, ih]
      rw [numeralValue]
      unfold arithSucc
      apply congrArg (Structure.funMap (L := L_A) ArithFunction.succ)
      funext i
      fin_cases i
      rfl

/-- The term obtained by adding two arithmetic terms in `L_A`. -/
def additionTerm {α : Type*} (x y : L_A.Term α) : L_A.Term α :=
  FirstOrder.Language.Functions.apply₂ (L := L_A) ArithFunction.add x y

/-- The sentence asserting that the sum of the numerals two and three is the numeral five. -/
def twoPlusThreeSentence : L_A.Sentence :=
  FirstOrder.Language.Term.equal
    (additionTerm (numeral (α := Empty) 2) (numeral (α := Empty) 3))
    (numeral (α := Empty) 5)

/-- Evaluate a closed arithmetic term in the structure supplied explicitly. -/
def realizeClosedTerm (S : L_A.Structure ℕ) (t : L_A.Term Empty) : ℕ := by
  letI : L_A.Structure ℕ := S
  exact t.realize (fun e => Empty.elim e)

/-- The concrete addition equation is true in the standard arithmetic structure. -/
theorem twoPlusThree_true_in_standardModel :
    realizeClosedTerm standardStructure
      (additionTerm (numeral (α := Empty) 2) (numeral (α := Empty) 3)) =
    realizeClosedTerm standardStructure (numeral (α := Empty) 5) := by
  simp [realizeClosedTerm, additionTerm, numeral_realize]
  change 2 + 3 = 5
  norm_num

/-- A structure with the usual zero, successor, multiplication, and order but
constant-zero addition, matching the counterinterpretation used for pure logic. -/
@[instance_reducible]
def zeroAdditionStructure : L_A.Structure ℕ where
  funMap := by
    intro n f xs
    cases f with
    | zero => exact 0
    | succ => exact Nat.succ (xs 0)
    | add => exact 0
    | mul => exact xs 0 * xs 1
  RelMap := by
    intro n r xs
    cases r with
    | le => exact xs 0 ≤ xs 1

/-- The same sentence fails in the counterinterpretation where addition is constant zero. -/
theorem twoPlusThree_false_in_zeroAdditionModel :
    realizeClosedTerm zeroAdditionStructure
      (additionTerm (numeral (α := Empty) 2) (numeral (α := Empty) 3)) ≠
        realizeClosedTerm zeroAdditionStructure (numeral (α := Empty) 5) := by
  simp [realizeClosedTerm, additionTerm, numeral_realize_in, numeralValue, arithZero, arithSucc]

/-- A first-order model of PA: the four recursive arithmetic axioms, the two
successor axioms, the definition of order, and induction for each `L_A` formula
with any fixed finite tuple of parameters. -/
@[book_ref "ch06-def-pa"]
class PAModel (M : Type*) [L_A.Structure M] : Prop where
  successor_injective : Function.Injective (arithSucc (M := M))
  zero_not_successor : ∀ x : M, arithZero (M := M) ≠ arithSucc x
  addition_zero : ∀ x : M, arithAdd x (arithZero (M := M)) = x
  addition_successor : ∀ x y : M, arithAdd x (arithSucc y) = arithSucc (arithAdd x y)
  multiplication_zero : ∀ x : M, arithMul x (arithZero (M := M)) = arithZero (M := M)
  multiplication_successor : ∀ x y : M,
    arithMul x (arithSucc y) = arithAdd (arithMul x y) x
  order_definition : ∀ x y : M, arithLe x y ↔ ∃ z : M, arithAdd z x = y
  induction_schema : ∀ {n : ℕ} (φ : L_A.Formula (Fin (n + 1))) (v : Fin n → M),
    φ.Realize (Fin.cases (arithZero (M := M)) v) →
    (∀ x, φ.Realize (Fin.cases x v) → φ.Realize (Fin.cases (arithSucc x) v)) →
    ∀ x, φ.Realize (Fin.cases x v)

/-- The standard natural-number structure satisfies Robinson arithmetic's axioms. -/
instance : QModel ℕ where
  successor_injective := by
    intro x y h
    change Nat.succ x = Nat.succ y at h
    exact Nat.succ.inj h
  zero_not_successor := by
    intro x h
    simp [arithZero, arithSucc] at h
  predecessor := by
    intro x hx
    cases x with
    | zero => exact False.elim (hx rfl)
    | succ n => exact ⟨n, rfl⟩
  addition_zero := by
    intro x
    change x + 0 = x
    exact Nat.add_zero x
  addition_successor := by
    intro x y
    change x + Nat.succ y = Nat.succ (x + y)
    exact Nat.add_succ x y
  multiplication_zero := by
    intro x
    change x * 0 = 0
    exact Nat.mul_zero x
  multiplication_successor := by
    intro x y
    change x * Nat.succ y = x * y + x
    exact Nat.mul_succ x y
  order_definition := by
    intro x y
    change x ≤ y ↔ ∃ z, z + x = y
    constructor
    · intro h
      exact ⟨y - x, by omega⟩
    · rintro ⟨z, hz⟩
      omega

/-- The standard natural numbers satisfy all instances of the first-order PA induction schema. -/
@[book_ref "ch06-def-pa"]
instance : PAModel ℕ where
  successor_injective := QModel.successor_injective
  zero_not_successor := QModel.zero_not_successor
  addition_zero := QModel.addition_zero
  addition_successor := QModel.addition_successor
  multiplication_zero := QModel.multiplication_zero
  multiplication_successor := QModel.multiplication_successor
  order_definition := QModel.order_definition
  induction_schema := by
    intro n φ v hzero hstep x
    induction x with
    | zero => exact hzero
    | succ x ih => exact hstep x ih

section QNumeralFacts

variable {M : Type*}

/-- In every model of Q, adding two numeral values computes the sum of their indices. -/
theorem numeralValue_add [L_A.Structure M] [QModel M] (m n : ℕ) :
    arithAdd (numeralValue (M := M) m) (numeralValue (M := M) n) =
      numeralValue (M := M) (m + n) := by
  induction n with
  | zero =>
      simpa [numeralValue] using QModel.addition_zero (numeralValue (M := M) m)
  | succ n ih =>
      rw [numeralValue, QModel.addition_successor, ih, Nat.add_succ, numeralValue]

/-- In every model of Q, multiplying two numeral values computes the product of their indices. -/
theorem numeralValue_mul [L_A.Structure M] [QModel M] (m n : ℕ) :
    arithMul (numeralValue (M := M) m) (numeralValue (M := M) n) =
      numeralValue (M := M) (m * n) := by
  induction n with
  | zero =>
      simpa [numeralValue] using QModel.multiplication_zero (numeralValue (M := M) m)
  | succ n ih =>
      rw [numeralValue, QModel.multiplication_successor, ih, numeralValue_add, Nat.mul_succ]

/-- Distinct numeral values are unequal in every model of Q. -/
theorem numeralValue_eq_iff [L_A.Structure M] [QModel M] (m n : ℕ) :
    numeralValue (M := M) m = numeralValue (M := M) n ↔ m = n := by
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => simp
      | succ n =>
          constructor
          · intro h
            exact False.elim (QModel.zero_not_successor _ (by simpa [numeralValue] using h))
          · intro h
            cases h
  | succ m ih =>
      cases n with
      | zero =>
          constructor
          · intro h
            exact False.elim (QModel.zero_not_successor _ (by simpa [numeralValue] using h.symm))
          · intro h
            cases h
      | succ n =>
          constructor
          · intro h
            exact congrArg Nat.succ ((ih n).1 (QModel.successor_injective h))
          · intro hmn
            have hm : m = n := Nat.succ.inj hmn
            subst n
            rfl

/-- Numeral order in Q follows by supplying the numeral difference as a witness. -/
theorem numeralValue_le [L_A.Structure M] [QModel M] {m n : ℕ} (h : m ≤ n) :
    arithLe (numeralValue (M := M) m) (numeralValue (M := M) n) := by
  apply (QModel.order_definition _ _).2
  refine ⟨numeralValue (M := M) (n - m), ?_⟩
  rw [numeralValue_add, Nat.sub_add_cancel h]

/-- A Q-model satisfies the finite-disjunction characterization of elements below a numeral. -/
theorem q_le_numeral_iff [L_A.Structure M] [QModel M] (n : ℕ) (x : M) :
    arithLe x (numeralValue (M := M) n) ↔
      ∃ k, k ≤ n ∧ x = numeralValue (M := M) k := by
  induction n generalizing x with
  | zero =>
      constructor
      · intro hx
        obtain ⟨z, hz⟩ := (QModel.order_definition x _).1 hx
        by_cases hx0 : x = arithZero (M := M)
        · exact ⟨0, Nat.le_refl 0, by simpa [numeralValue] using hx0⟩
        · obtain ⟨y, hy⟩ := QModel.predecessor x hx0
          have hzero : arithSucc (arithAdd z y) = arithZero (M := M) := by
            rw [← QModel.addition_successor z y, hy]
            simpa [numeralValue] using hz
          exact False.elim (QModel.zero_not_successor _ hzero.symm)
      · rintro ⟨k, hk, hx⟩
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst k
        rw [hx, numeralValue]
        exact numeralValue_le (M := M) (m := 0) (n := 0) (Nat.le_refl 0)
  | succ n ih =>
      constructor
      · intro hx
        obtain ⟨z, hz⟩ := (QModel.order_definition x _).1 hx
        by_cases hx0 : x = arithZero (M := M)
        · exact ⟨0, Nat.zero_le _, by simpa [numeralValue] using hx0⟩
        · obtain ⟨y, hy⟩ := QModel.predecessor x hx0
          have hs : arithSucc (arithAdd z y) = arithSucc (numeralValue (M := M) n) := by
            rw [← QModel.addition_successor z y, hy]
            simpa [numeralValue] using hz
          have hzy : arithAdd z y = numeralValue (M := M) n :=
            QModel.successor_injective hs
          obtain ⟨k, hk, hky⟩ := (ih y).1 ((QModel.order_definition y (numeralValue (M := M) n)).2 ⟨z, hzy⟩)
          refine ⟨k + 1, by omega, ?_⟩
          rw [← hy, numeralValue, hky]
      · rintro ⟨k, hk, hx⟩
        rw [hx]
        exact numeralValue_le (M := M) hk

end QNumeralFacts

/-- Successor on the disjoint union of the standard naturals and a separate integer copy. -/
def counterSucc : Sum ℕ ℤ → Sum ℕ ℤ
  | .inl n => .inl (n + 1)
  | .inr z => .inr (z + 1)

/-- Addition in the two-copy countermodel described in the chapter. -/
def counterAdd : Sum ℕ ℤ → Sum ℕ ℤ → Sum ℕ ℤ
  | .inl m, .inl n => .inl (m + n)
  | .inl _, .inr z => .inr (z + 1)
  | .inr z, .inl n => .inr (z + n)
  | .inr _, .inr z => .inr (z + 1)

/-- Multiplication in the two-copy countermodel described in the chapter. -/
def counterMul : Sum ℕ ℤ → Sum ℕ ℤ → Sum ℕ ℤ
  | .inl m, .inl n => .inl (m * n)
  | .inl 0, .inr _ => .inl 0
  | .inl (m + 1), .inr z => .inr ((m + 1 : ℕ) * z)
  | .inr _, .inl 0 => .inl 0
  | .inr z, .inl (_ + 1) => .inr (z + 1)
  | .inr z, .inr _ => .inr (z + 1)

/-- The arithmetic signature interpreted on the disjoint union model. -/
@[instance_reducible]
def counterStructure : L_A.Structure (Sum ℕ ℤ) where
  funMap := by
    intro n f xs
    cases f with
    | zero => exact Sum.inl 0
    | succ => exact counterSucc (xs 0)
    | add => exact counterAdd (xs 0) (xs 1)
    | mul => exact counterMul (xs 0) (xs 1)
  RelMap := by
    intro n r xs
    cases r with
    | le => exact ∃ z, counterAdd z (xs 0) = xs 1

local instance : L_A.Structure (Sum ℕ ℤ) := counterStructure

/-- The chapter's disjoint-union structure is a model of every axiom of Q. -/
instance : QModel (Sum ℕ ℤ) where
  successor_injective := by
    intro x y h
    change counterSucc x = counterSucc y at h
    cases x <;> cases y <;> simp [counterSucc] at h ⊢ <;> assumption
  zero_not_successor := by
    intro x h
    change Sum.inl 0 = counterSucc x at h
    cases x <;> simp [counterSucc] at h
  predecessor := by
    intro x hx
    cases x with
    | inl n =>
        cases n with
        | zero => exact False.elim (hx rfl)
        | succ n => exact ⟨Sum.inl n, rfl⟩
    | inr z =>
        refine ⟨Sum.inr (z - 1), ?_⟩
        change Sum.inr (z - 1 + 1) = Sum.inr z
        congr 1
        omega
  addition_zero := by
    intro x
    change counterAdd x (Sum.inl 0) = x
    cases x <;> simp [counterAdd]
  addition_successor := by
    intro x y
    change counterAdd x (counterSucc y) = counterSucc (counterAdd x y)
    cases x <;> cases y <;> simp [counterAdd, counterSucc] <;> omega
  multiplication_zero := by
    intro x
    change counterMul x (Sum.inl 0) = Sum.inl 0
    cases x <;> simp [counterMul]
  multiplication_successor := by
    intro x y
    change counterMul x (counterSucc y) = counterAdd (counterMul x y) x
    cases x with
    | inl m =>
        cases y with
        | inl n =>
            cases m with
            | zero => simp [counterMul, counterAdd, counterSucc]
            | succ m => simp [counterMul, counterAdd, counterSucc, Nat.mul_succ]
        | inr z =>
            cases m with
            | zero => simp [counterMul, counterAdd, counterSucc]
            | succ m =>
                simp [counterMul, counterAdd, counterSucc]
                ring
    | inr z =>
        cases y with
        | inl n =>
            cases n with
            | zero => simp [counterMul, counterAdd, counterSucc]
            | succ n => simp [counterMul, counterAdd, counterSucc]
        | inr w => simp [counterMul, counterAdd, counterSucc]
  order_definition := by
    intro x y
    rfl

/-- The constructed structure satisfies Q's axioms and has an element refuting
`0 + x = x`; soundness of first-order logic therefore rules out a Q proof of
that universal identity. -/
@[book_ref "ch06-ex-q-model"]
theorem q_countermodel_refutes_left_add_zero :
    QModel (Sum ℕ ℤ) ∧ ∃ x : Sum ℕ ℤ, arithAdd (arithZero (M := Sum ℕ ℤ)) x ≠ x := by
  refine ⟨inferInstance, Sum.inr 0, ?_⟩
  change Sum.inr (1 : ℤ) ≠ Sum.inr 0
  simp

end LogicAndComputation.Arithmetic

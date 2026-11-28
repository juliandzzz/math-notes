module

public meta import WebMeta
public import LogicAndComputation.Arithmetic
public import Mathlib.Tactic



@[expose]
public section

namespace LogicAndComputation.Incompleteness

open LogicAndComputation.Arithmetic
open LogicAndComputation.Arithmetic

/-! ## Bounded formulas -/

/-- Terms in the language of arithmetic, with variables named by naturals. -/
inductive ArithTerm where
  | var : ℕ → ArithTerm
  | zero : ArithTerm
  | succ : ArithTerm → ArithTerm
  | add : ArithTerm → ArithTerm → ArithTerm
  | mul : ArithTerm → ArithTerm → ArithTerm
  deriving DecidableEq

/-- Whether a variable occurs in a term. -/
def ArithTerm.occurs (x : ℕ) : ArithTerm → Bool
  | .var y => x == y
  | .zero => false
  | .succ t => t.occurs x
  | .add s t | .mul s t => s.occurs x || t.occurs x

/-- Evaluate an arithmetic term under a variable assignment. -/
def ArithTerm.eval : ArithTerm → (ℕ → ℕ) → ℕ
  | .var x, ρ => ρ x
  | .zero, _ => 0
  | .succ t, ρ => t.eval ρ + 1
  | .add s t, ρ => s.eval ρ + t.eval ρ
  | .mul s t, ρ => s.eval ρ * t.eval ρ

/-- The numeral term denoting `n`. -/
def arithNumeral : ℕ → ArithTerm
  | 0 => .zero
  | n + 1 => .succ (arithNumeral n)

/-- Formulas of the arithmetic language, including explicit bounded quantifiers. -/
inductive ArithFormula where
  | equal : ArithTerm → ArithTerm → ArithFormula
  | lessEqual : ArithTerm → ArithTerm → ArithFormula
  | neg : ArithFormula → ArithFormula
  | conj : ArithFormula → ArithFormula → ArithFormula
  | disj : ArithFormula → ArithFormula → ArithFormula
  | imp : ArithFormula → ArithFormula → ArithFormula
  | all : ℕ → ArithFormula → ArithFormula
  | exists : ℕ → ArithFormula → ArithFormula
  | boundedAll : ℕ → ArithTerm → ArithFormula → ArithFormula
  | boundedExists : ℕ → ArithTerm → ArithFormula → ArithFormula
  deriving DecidableEq

/-- Tarski satisfaction for the arithmetic formula syntax. Bounded quantifiers
range over exactly the values strictly below the value of their bound term. -/
def ArithFormula.realize : ArithFormula → (ℕ → ℕ) → Prop
  | .equal s t, ρ => s.eval ρ = t.eval ρ
  | .lessEqual s t, ρ => s.eval ρ ≤ t.eval ρ
  | .neg A, ρ => ¬ A.realize ρ
  | .conj A B, ρ => A.realize ρ ∧ B.realize ρ
  | .disj A B, ρ => A.realize ρ ∨ B.realize ρ
  | .imp A B, ρ => A.realize ρ → B.realize ρ
  | .all x A, ρ => ∀ n, A.realize (Function.update ρ x n)
  | .exists x A, ρ => ∃ n, A.realize (Function.update ρ x n)
  | .boundedAll x t A, ρ => ∀ n, n < t.eval ρ → A.realize (Function.update ρ x n)
  | .boundedExists x t A, ρ => ∃ n, n < t.eval ρ ∧ A.realize (Function.update ρ x n)

/-- The least syntactic class containing the atomic arithmetic formulas and
closed under Boolean connectives and quantifiers bounded by a term in which
the quantified variable does not occur. -/
@[book_ref "ch06-def-delta0"]
inductive Delta0 : ArithFormula → Prop where
  | equal (s t : ArithTerm) : Delta0 (.equal s t)
  | lessEqual (s t : ArithTerm) : Delta0 (.lessEqual s t)
  | neg {A : ArithFormula} : Delta0 A → Delta0 (.neg A)
  | conj {A B : ArithFormula} : Delta0 A → Delta0 B → Delta0 (.conj A B)
  | disj {A B : ArithFormula} : Delta0 A → Delta0 B → Delta0 (.disj A B)
  | imp {A B : ArithFormula} : Delta0 A → Delta0 B → Delta0 (.imp A B)
  | boundedAll {x : ℕ} {t : ArithTerm} {A : ArithFormula}
      (hbound : t.occurs x = false) : Delta0 A → Delta0 (.boundedAll x t A)
  | boundedExists {x : ℕ} {t : ArithTerm} {A : ArithFormula}
      (hbound : t.occurs x = false) : Delta0 A → Delta0 (.boundedExists x t A)

/-- A finite prefix of unbounded existential quantifiers. -/
def existentialPrefix : List ℕ → ArithFormula → ArithFormula
  | [], A => A
  | x :: xs, A => .exists x (existentialPrefix xs A)

/-- The `Σ₁` formulas are existential prefixes over `Δ₀` matrices. -/
@[book_ref "ch06-def-delta0"]
def Sigma1 (A : ArithFormula) : Prop :=
  ∃ xs B, Delta0 B ∧ A = existentialPrefix xs B

/-- The `Π₁` formulas are negations of `Σ₁` formulas. -/
@[book_ref "ch06-def-delta0"]
def Pi1 (A : ArithFormula) : Prop := ∃ B, Sigma1 B ∧ A = .neg B

/-- Extend a `k`-tuple assignment to the named-variable assignment used by
`ArithFormula`, assigning zero to variables outside `Fin k`. -/
def finAssignment {k : ℕ} (n : Fin k → ℕ) : ℕ → ℕ :=
  fun i => if h : i < k then n ⟨i, h⟩ else 0

/-- Append the output value after the `k` input values, matching the variable
order `x₀, …, xₖ₋₁, y` in a representable function's graph formula. -/
def appendTuple {k : ℕ} (n : Fin k → ℕ) (y : ℕ) : Fin (k + 1) → ℕ :=
  fun i => if h : i.val < k then n ⟨i.val, h⟩ else y

/-- A relation is `Δ₀` when some `Δ₀` formula defines it in the standard
natural-number structure. -/
@[book_ref "ch06-def-delta0"]
def Delta0Relation {k : ℕ} (R : (Fin k → ℕ) → Prop) : Prop :=
  ∃ A : ArithFormula, Delta0 A ∧ ∀ n, R n ↔ A.realize (finAssignment n)

/-- A relation is `Σ₁` when some `Σ₁` formula defines it in the standard
natural-number structure. -/
@[book_ref "ch06-def-delta0"]
def Sigma1Relation {k : ℕ} (R : (Fin k → ℕ) → Prop) : Prop :=
  ∃ A : ArithFormula, Sigma1 A ∧ ∀ n, R n ↔ A.realize (finAssignment n)

/-- The closed bounded square equation below four is a `Δ₀` formula and is
true in the standard natural numbers, witnessed by three. -/
@[book_ref "ch06-ex-delta0-q"]
theorem bounded_square_example_is_delta0_and_true :
    Delta0 (.boundedExists 0 (arithNumeral 4)
      (.equal (.mul (.var 0) (.var 0)) (arithNumeral 9))) ∧
      ∀ ρ : ℕ → ℕ,
        (ArithFormula.boundedExists 0 (arithNumeral 4)
          (.equal (.mul (.var 0) (.var 0)) (arithNumeral 9))).realize ρ := by
  constructor
  · apply Delta0.boundedExists
    · simp [ArithTerm.occurs, arithNumeral]
    · exact Delta0.equal _ _
  · intro ρ
    refine ⟨3, ?_, ?_⟩
    · simp [ArithTerm.eval, arithNumeral]
    · simp [ArithFormula.realize, ArithTerm.eval, arithNumeral, Function.update]

/-- The bounded divisibility formula in the textbook is in `Δ₀`: its witness
variable does not occur in the bound `succ(y)`. -/
def divisibilityExampleFormula : ArithFormula :=
  .boundedExists 2 (.succ (.var 1))
    (.equal (.mul (.var 0) (.var 2)) (.var 1))

@[book_ref "ch06-ex-delta0-q"]
theorem divisibility_example_is_delta0 : Delta0 divisibilityExampleFormula := by
  unfold divisibilityExampleFormula
  apply Delta0.boundedExists
  · simp [ArithTerm.occurs]
  · exact Delta0.equal _ _

/-- The displayed bounded-quantifier formula for primality is `Δ₀`. -/
def primalityExampleFormula : ArithFormula :=
  .conj
    (.neg (.lessEqual (.var 0) (arithNumeral 1)))
    (.boundedAll 1 (.var 0)
      (.imp
        (.neg (.lessEqual (.var 1) (arithNumeral 1)))
        (.neg (.boundedExists 2 (.succ (.var 0))
          (.equal (.mul (.var 1) (.var 2)) (.var 0))))))

@[book_ref "ch06-ex-delta0-q"]
theorem primality_example_is_delta0 : Delta0 primalityExampleFormula := by
  unfold primalityExampleFormula
  apply Delta0.conj
  · exact Delta0.neg (Delta0.lessEqual _ _)
  · apply Delta0.boundedAll
    · simp [ArithTerm.occurs]
    · apply Delta0.imp
      · exact Delta0.neg (Delta0.lessEqual _ _)
      · apply Delta0.neg
        apply Delta0.boundedExists
        · simp [ArithTerm.occurs]
        · exact Delta0.equal _ _

/-! ## Abstract presentation of coded arithmetic theories

The following interface isolates only the syntactic operations used by the
chapter's definitions. It leaves proof calculi and coding implementations
explicit, rather than assuming any metatheorem about them. -/

/-- An arithmetic proof theory with formulas indexed by their free-variable
arity, numeral instantiation, and the formula constructors needed in the
definitions of representability, omega-consistency, and derivability conditions. -/
structure ArithmeticProofTheory where
  /-- Formulas with the indicated finite number of free variables. -/
  Formula : ℕ → Type
  /-- The axiom set of the theory. -/
  axioms : Set (Formula 0)
  /-- The actual derivability relation of its proof calculus. -/
  derives : Set (Formula 0) → Formula 0 → Prop
  /-- Replace all free variables by their numeral instances. -/
  instantiate : {k : ℕ} → Formula k → (Fin k → ℕ) → Formula 0
  /-- Syntactic negation of a sentence. -/
  negate : Formula 0 → Formula 0
  /-- The sentence existentially closing the sole free variable. -/
  existsNat : Formula 1 → Formula 0
  /-- The sentence universally quantifying a variable over the naturals. -/
  forallNat : (ℕ → Formula 0) → Formula 0
  /-- Syntactic implication. -/
  implies : Formula 0 → Formula 0 → Formula 0
  /-- The sentence asserting equality of the two displayed numerals. -/
  numeralEquality : ℕ → ℕ → Formula 0
  /-- Syntactic biconditional. -/
  iff : Formula 0 → Formula 0 → Formula 0

/-- `T` proves a sentence using the specified axiom set and derivation relation. -/
def ArithmeticProofTheory.proves (T : ArithmeticProofTheory) (A : T.Formula 0) : Prop :=
  T.derives T.axioms A

/-- The closed formula `∀ y, (A(n̄,y) ↔ y = m̄)`. -/
def ArithmeticProofTheory.uniqueOutput (T : ArithmeticProofTheory) {k : ℕ}
    (A : T.Formula (k + 1)) (n : Fin k → ℕ) (m : ℕ) : T.Formula 0 :=
  T.forallNat (fun y =>
    T.iff (T.instantiate A (appendTuple n y)) (T.numeralEquality y m))

/-- Instance-by-instance representability: true numeral instances are provable
and false numeral instances are refutable in the theory. -/
@[book_ref "ch06-def-representable-relation"]
def RepresentsRelation (T : ArithmeticProofTheory) {k : ℕ}
    (R : (Fin k → ℕ) → Prop) : Prop :=
  ∃ A : T.Formula k, ∀ n : Fin k → ℕ,
    (R n → T.proves (T.instantiate A n)) ∧
    (¬ R n → T.proves (T.negate (T.instantiate A n)))

/-- Function representability: the theory proves, at each numeral input, the
universal biconditional identifying the unique output with the function value. -/
@[book_ref "ch06-def-representable-function"]
def RepresentsFunction (T : ArithmeticProofTheory) {k : ℕ}
    (f : (Fin k → ℕ) → ℕ) : Prop :=
  ∃ A : T.Formula (k + 1), ∀ n : Fin k → ℕ,
    T.proves (T.uniqueOutput A n (f n))

/-- Omega-consistency excludes a formula whose existential closure is provable
while every standard numeral instance is refutable. -/
@[book_ref "ch06-def-omega-consistent"]
def OmegaConsistent (T : ArithmeticProofTheory) : Prop :=
  ¬ ∃ A : T.Formula 1, T.proves (T.existsNat A) ∧
    ∀ n : ℕ, T.proves (T.negate (T.instantiate A (fun _ => n)))

/-- The three Hilbert–Bernays–Löb derivability conditions for the displayed
provability formula. -/
@[book_ref "ch06-def-hbl"]
def HilbertBernaysLobConditions (T : ArithmeticProofTheory)
    (Prov : T.Formula 0 → T.Formula 0) : Prop :=
  (∀ A, T.proves A → T.proves (Prov A)) ∧
  (∀ A B, T.proves (T.implies (Prov (T.implies A B))
    (T.implies (Prov A) (Prov B)))) ∧
  (∀ A, T.proves (T.implies (Prov A) (Prov (Prov A))))

/-- The certified provability predicate at sentence code `y`: some natural
number codes a finite proof together with its certificates. -/
@[book_ref "ch06-def-provability-predicate"]
def CertifiedProvabilityPredicate (PrfStar : ℕ → ℕ → Prop) (y : ℕ) : Prop :=
  ∃ p : ℕ, PrfStar p y

/-- The associated consistency sentence is the failure of certified provability
of the code for falsehood. -/
@[book_ref "ch06-def-provability-predicate"]
def CertifiedConsistencyPredicate (PrfStar : ℕ → ℕ → Prop) (falseCode : ℕ) : Prop :=
  ¬ CertifiedProvabilityPredicate PrfStar falseCode

/-! # Incompleteness -/

/-- The toy formula `¬(p₀ → p₁)` used in the chapter's explicit Gödel-code calculation. -/
def toyFormula : Form := .neg (.imp (.atom 0) (.atom 1))

/-- Cantor's pairing function used in the displayed toy calculation. -/
def toyPair (a b : ℕ) : ℕ := (a + b) * (a + b + 1) / 2 + b

/-- The constructor-tagged coding from the displayed Cantor-pair example. -/
def toyCode : Form → ℕ
  | .atom n => 2 * n
  | .neg φ => 4 * toyCode φ + 1
  | .imp φ ψ => 4 * toyPair (toyCode φ) (toyCode ψ) + 3

/-- The constructor-tagged toy Gödel numbering computes the code 93, and the
Cantor-pair encoding and residue/division steps recover the intermediate values
5, 23, and 93 displayed in the textbook example. -/
@[book_ref "ch06-ex-godel-toy"]
theorem toy_godel_number_calculation :
    toyCode toyFormula = 93 ∧ toyPair 0 2 = 5 ∧
      93 % 4 = 1 ∧ (93 - 1) / 4 = 23 ∧ 23 % 4 = 3 ∧ (23 - 3) / 4 = 5 := by
  decide

/-- Successor on the naturals with one extra element fixed by successor. -/
def fixedPointSucc : Option ℕ → Option ℕ
  | none => none
  | some n => some (n + 1)

/-- Robinson-arithmetic addition on `ℕ` together with an absorbing infinite element. -/
def fixedPointAdd : Option ℕ → Option ℕ → Option ℕ
  | _, none => none
  | none, some _ => none
  | some m, some n => some (m + n)

/-- Multiplication on the fixed-point model, defined so that the recursive
multiplication axioms hold even at the extra element. -/
def fixedPointMul : Option ℕ → Option ℕ → Option ℕ
  | some m, some n => some (m * n)
  | none, some 0 => some 0
  | none, some (_ + 1) => none
  | some 0, none => some 0
  | some (_ + 1), none => none
  | none, none => none

/-- The arithmetic signature interpreted by the fixed-point structure. -/
@[instance_reducible]
def fixedPointStructure : L_A.Structure (Option ℕ) where
  funMap := by
    intro n f xs
    cases f with
    | zero => exact some 0
    | succ => exact fixedPointSucc (xs 0)
    | add => exact fixedPointAdd (xs 0) (xs 1)
    | mul => exact fixedPointMul (xs 0) (xs 1)
  RelMap := by
    intro n r xs
    cases r with
    | le => exact ∃ z, fixedPointAdd z (xs 0) = xs 1

local instance : L_A.Structure (Option ℕ) := fixedPointStructure

/-- The fixed-point structure satisfies all eight axioms of Robinson arithmetic Q. -/
instance fixedPointModel : QModel (Option ℕ) where
  successor_injective := by
    intro x y h
    change fixedPointSucc x = fixedPointSucc y at h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some y => simp [fixedPointSucc] at h
    | some x =>
      cases y with
      | none => simp [fixedPointSucc] at h
      | some y =>
        simp [fixedPointSucc] at h
        simp [h]
  zero_not_successor := by
    intro x
    change (some 0 : Option ℕ) ≠ fixedPointSucc x
    cases x <;> simp [fixedPointSucc]
  predecessor := by
    intro x hx
    cases x with
    | none => exact ⟨none, rfl⟩
    | some n =>
      cases n with
      | zero => exact False.elim (hx rfl)
      | succ n => exact ⟨some n, rfl⟩
  addition_zero := by
    intro x
    change fixedPointAdd x (some 0) = x
    cases x <;> rfl
  addition_successor := by
    intro x y
    change fixedPointAdd x (fixedPointSucc y) = fixedPointSucc (fixedPointAdd x y)
    cases x with
    | none => cases y <;> rfl
    | some m =>
      cases y with
      | none => rfl
      | some n =>
        change some (m + (n + 1)) = some ((m + n) + 1)
        rfl
  multiplication_zero := by
    intro x
    change fixedPointMul x (some 0) = some 0
    cases x with
    | none => rfl
    | some n => rfl
  multiplication_successor := by
    intro x y
    change fixedPointMul x (fixedPointSucc y) = fixedPointAdd (fixedPointMul x y) x
    cases x with
    | none => cases y with
      | none => rfl
      | some n => cases n with
        | zero => rfl
        | succ n => rfl
    | some m => cases y with
      | none => cases m with
        | zero => rfl
        | succ m => rfl
      | some n =>
        change some (m * (n + 1)) = some (m * n + m)
        rw [Nat.mul_succ]
  order_definition := by
    intro x y
    rfl

/-- In this model the extra element is fixed by successor, so the universal
law that successor has no fixed points is false. -/
@[book_ref "ch06-exer-q-model"]
theorem fixedPoint_model_refutes_successor_no_fixed_points :
    QModel (Option ℕ) ∧ ∃ x : Option ℕ, fixedPointSucc x = x := by
  refine ⟨fixedPointModel, none, rfl⟩

/-- Every finite model of Q would make its injective successor surjective,
contradicting that zero is not a successor; hence every Q-model is infinite. -/
@[book_ref "ch06-exer-q-model"]
theorem q_model_not_finite {M : Type*} [Fintype M] [L_A.Structure M] [QModel M] : False := by
  have hsurj : Function.Surjective (arithSucc (M := M)) := by
    apply Finite.injective_iff_surjective.mp
    exact QModel.successor_injective
  obtain ⟨x, hx⟩ := hsurj (arithZero (M := M))
  exact QModel.zero_not_successor x hx.symm

end LogicAndComputation.Incompleteness

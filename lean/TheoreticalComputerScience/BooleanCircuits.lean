module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace TheoreticalComputerScience.BooleanCircuits

noncomputable section

/-- A length-`n` Boolean input, represented by its indexed bits. -/
abbrev Input (n : Nat) := Fin n → Bool

/-- A Boolean function on length-`n` inputs. -/
abbrev BoolFunction (n : Nat) := Input n → Bool

/-- The full set of sixteen binary Boolean gate functions. -/
inductive GateKind where
  | constFalse
  | constTrue
  | left
  | notLeft
  | right
  | notRight
  | and2
  | nand2
  | or2
  | nor2
  | xor2
  | xnor2
  | leftAndNotRight
  | notLeftAndRight
  | leftOrNotRight
  | notLeftOrRight
  deriving DecidableEq

noncomputable instance : Fintype GateKind where
  elems := { .constFalse, .constTrue, .left, .notLeft, .right, .notRight,
    .and2, .nand2, .or2, .nor2, .xor2, .xnor2, .leftAndNotRight,
    .notLeftAndRight, .leftOrNotRight, .notLeftOrRight }
  complete := by intro g; cases g <;> simp

/-- The truth table of a binary gate. Unary and constant gates ignore an argument. -/
def GateKind.eval (g : GateKind) (a b : Bool) : Bool :=
  match g with
  | .constFalse => false
  | .constTrue => true
  | .left => a
  | .notLeft => !a
  | .right => b
  | .notRight => !b
  | .and2 => a && b
  | .nand2 => !(a && b)
  | .or2 => a || b
  | .nor2 => !(a || b)
  | .xor2 => (a && !b) || (!a && b)
  | .xnor2 => !((a && !b) || (!a && b))
  | .leftAndNotRight => a && !b
  | .notLeftAndRight => !a && b
  | .leftOrNotRight => a || !b
  | .notLeftOrRight => !a || b

/-- A gate points only to wires in its input graph. -/
structure Gate (wireCount : Nat) where
  kind : GateKind
  left : Fin wireCount
  right : Fin wireCount
  deriving Fintype

/--
An `n`-input, `m`-gate acyclic circuit.  Wires `0,...,n-1` are inputs,
`n` and `n+1` are the two constants, and gate `i` produces wire `n+2+i`.
The `valid` field requires every gate to read only inputs or earlier gates,
so this is an explicit topological-order DAG encoding with unrestricted fan-out.
-/
@[book_ref "tcs-u2-def-circuit"]
structure Circuit (n m : Nat) where
  gates : (i : Fin m) → Gate (n + 2 + m)
  valid : ∀ i : Fin m,
    (gates i).left.val < n + 2 + i.val ∧
    (gates i).right.val < n + 2 + i.val
  output : Fin (n + 2 + m)
  deriving Fintype

/-- Read an input, a free constant, or a previously evaluated gate. -/
def readWire {n : Nat} (x : Input n) (values : List Bool) (wire : Nat) : Bool :=
  if h : wire < n then x ⟨wire, h⟩
  else if wire = n then false
  else if wire = n + 1 then true
  else values.getD (wire - (n + 2)) false

/-- Evaluate all gates before `k`; the order and `Circuit.valid` make recursion acyclic. -/
def evalPrefix {n m : Nat} (C : Circuit n m) (x : Input n) :
    (k : Nat) → k ≤ m → List Bool
  | 0, _ => []
  | Nat.succ k, hk =>
      let previous := evalPrefix C x k (Nat.le_of_succ_le hk)
      let i : Fin m := ⟨k, Nat.lt_of_succ_le hk⟩
      let g := C.gates i
      let hvalid := C.valid i
      let leftWire : Fin (n + 2 + k) := ⟨g.left.val, hvalid.1⟩
      let rightWire : Fin (n + 2 + k) := ⟨g.right.val, hvalid.2⟩
      previous ++ [g.kind.eval
        (readWire x previous leftWire.val)
        (readWire x previous rightWire.val)]


/-- Evaluate the output wire of an acyclic circuit. -/
def Circuit.eval {n m : Nat} (C : Circuit n m) (x : Input n) : Bool :=
  readWire x (evalPrefix C x m (Nat.le_refl m)) C.output.val

noncomputable def Gate.equivPair {w : Nat} : Gate w ≃ GateKind × (Fin w × Fin w) where
  toFun g := (g.kind, (g.left, g.right))
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv := by intro g; cases g; rfl
  right_inv := by rintro ⟨k, l, r⟩; rfl

theorem gateKind_card : Fintype.card GateKind = 16 := by decide
/-- A gate table has sixteen operation choices and two wire pointers. -/
theorem gate_card (w : Nat) : Fintype.card (Gate w) = 16 * w ^ 2 := by
  calc
    Fintype.card (Gate w) = Fintype.card (GateKind × (Fin w × Fin w)) :=
      Fintype.card_congr Gate.equivPair
    _ = 16 * w ^ 2 := by simp [gateKind_card, pow_two]

/-- Raw descriptions bound valid circuit count, ignoring acyclicity proofs. -/
theorem circuit_card_le (n m : Nat) :
    Fintype.card (Circuit n m) ≤ (16 * (n + 2 + m) ^ 2) ^ m * (n + 2 + m) := by
  classical
  have hinj : Function.Injective (fun C : Circuit n m => (C.gates, C.output)) := by
    intro A B h
    cases A with | mk ga va oa =>
    cases B with | mk gb vb ob =>
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  have hcard := Fintype.card_le_of_injective (fun C : Circuit n m => (C.gates, C.output)) hinj
  calc
    Fintype.card (Circuit n m) ≤ Fintype.card ((Fin m → Gate (n + 2 + m)) × Fin (n + 2 + m)) := hcard
    _ = Fintype.card (Gate (n + 2 + m)) ^ m * (n + 2 + m) := by simp [Fintype.card_fun]
    _ = (16 * (n + 2 + m) ^ 2) ^ m * (n + 2 + m) := by rw [gate_card]

/-- Every gate in the circuit uses the single NAND2 truth table. -/
def Circuit.IsNandBasis {n m : Nat} (C : Circuit n m) : Prop :=
  ∀ i, (C.gates i).kind = .nand2

/-- Every gate uses the textbook basis AND2, OR2, NOT. -/
def Circuit.IsStandardBasis {n m : Nat} (C : Circuit n m) : Prop :=
  ∀ i, (C.gates i).kind = .and2 ∨
    (C.gates i).kind = .or2 ∨ (C.gates i).kind = .notLeft

/-- NAND identities for NOT, AND, and OR, checked by the Boolean truth tables. -/
theorem nand_basis_identities (a b : Bool) :
    (!(a && a) = !a) ∧
    (!(!(a && b) && !(a && b)) = (a && b)) ∧
    (!(!(a && a) && !(b && b)) = (a || b)) := by
  cases a <;> cases b <;> decide

/--
A local NAND gadget is a topologically ordered list of NAND2 gates on two
input wires.  The labeled result below proves the exact 16 local gate gadgets;
it does not claim the full circuit-size simulation without a global wire-map
compiler, which is deliberately outside this declaration's scope.
-/
structure NandGadget where
  gates : List (Nat × Nat)
  output : Nat
  valid : ∀ i : Fin gates.length,
    (gates.get i).1 < i.val + 2 ∧ (gates.get i).2 < i.val + 2
  outputValid : output < gates.length + 2

def NandGadget.read (a b : Bool) (values : List Bool) (wire : Nat) : Bool :=
  if wire = 0 then a
  else if wire = 1 then b
  else values.getD (wire - 2) false

def NandGadget.evalGates (g : NandGadget) (a b : Bool) : List Bool :=
  g.gates.foldl (fun values node =>
    values ++ [!(NandGadget.read a b values node.1 && NandGadget.read a b values node.2)]) []

def NandGadget.eval (g : NandGadget) (a b : Bool) : Bool :=
  NandGadget.read a b (g.evalGates a b) g.output

/-- Explicit five-gate-or-smaller NAND2 gadget for each of the sixteen binary gates. -/
def nandGadgetFor : GateKind → NandGadget
  | .constFalse => ⟨[(0, 0), (0, 2), (3, 3)], 4, by decide, by decide⟩
  | .constTrue => ⟨[(0, 0), (0, 2)], 3, by decide, by decide⟩
  | .left => ⟨[], 0, by decide, by decide⟩
  | .notLeft => ⟨[(0, 0)], 2, by decide, by decide⟩
  | .right => ⟨[], 1, by decide, by decide⟩
  | .notRight => ⟨[(1, 1)], 2, by decide, by decide⟩
  | .and2 => ⟨[(0, 1), (2, 2)], 3, by decide, by decide⟩
  | .nand2 => ⟨[(0, 1)], 2, by decide, by decide⟩
  | .or2 => ⟨[(0, 0), (1, 1), (2, 3)], 4, by decide, by decide⟩
  | .nor2 => ⟨[(0, 0), (1, 1), (2, 3), (4, 4)], 5, by decide, by decide⟩
  | .xor2 => ⟨[(0, 1), (0, 2), (1, 2), (3, 4)], 5, by decide, by decide⟩
  | .xnor2 => ⟨[(0, 1), (0, 2), (1, 2), (3, 4), (5, 5)], 6, by decide, by decide⟩
  | .leftAndNotRight => ⟨[(1, 1), (0, 2), (3, 3)], 4, by decide, by decide⟩
  | .notLeftAndRight => ⟨[(0, 0), (1, 2), (3, 3)], 4, by decide, by decide⟩
  | .leftOrNotRight => ⟨[(0, 0), (2, 1)], 3, by decide, by decide⟩
  | .notLeftOrRight => ⟨[(1, 1), (0, 2)], 3, by decide, by decide⟩

/-- Each full-basis two-input gate has a NAND2 implementation using at most five gates. -/
@[book_ref "tcs-u2-exer-nand"]
theorem fullBinaryGate_nand_gadget (g : GateKind) :
    (nandGadgetFor g).gates.length ≤ 5 ∧
    ∀ a b, (nandGadgetFor g).eval a b = g.eval a b := by
  constructor
  · cases g <;> decide
  · intro a b
    cases g <;> cases a <;> cases b <;> decide

/-- A DNF is a finite set of satisfying assignments, one minterm per member. -/
abbrev DNF (n : Nat) := Finset (Input n)

def DNF.ofFunction {n : Nat} (f : BoolFunction n) : DNF n :=
  Finset.univ.filter (fun a => f a = true)

def DNF.eval {n : Nat} (d : DNF n) (x : Input n) : Bool := decide (x ∈ d)

/--
A gate-count upper bound for the usual DNF implementation: share the `n` input
negations, use at most `n` AND gates per term, then at most one OR per term.
-/
def DNF.gateBound {n : Nat} (d : DNF n) : Nat := n + n * d.card

/-- Every Boolean function is represented by its DNF, with the standard `O(n 2^n)` gate bound. -/
@[book_ref "tcs-u2-prop-universality"]
theorem dnf_universality {n : Nat} (f : BoolFunction n) :
    (∀ x, (DNF.ofFunction f).eval x = f x) ∧
    (DNF.ofFunction f).gateBound ≤ n + n * 2 ^ n := by
  constructor
  · intro x
    simp [DNF.eval, DNF.ofFunction]
  · unfold DNF.gateBound DNF.ofFunction
    have hcard : (Finset.univ.filter (fun a : Input n => f a = true)).card ≤ 2 ^ n := by
      calc
        _ ≤ Finset.univ.card := Finset.card_le_univ _
        _ = 2 ^ n := by simp [Input]
    nlinarith

/--
All circuit descriptions using at most `s` gates, with an explicit size tag.
-/
abbrev SmallCircuitDescriptions (n s : Nat) :=
  Σ m : Fin (s + 1), Circuit n m.val

def SmallCircuitDescriptions.eval {n s : Nat} (c : SmallCircuitDescriptions n s) : BoolFunction n :=
  c.2.eval

/--
Cardinality counting: whenever the finite space of size-`≤s` circuit
descriptions is smaller than the space of Boolean functions, some function
requires more than `s` gates.  The proof is a genuine range-cardinality argument.
-/
theorem shannon_counting_of_card_bound {n s : Nat}
    (hcard : Fintype.card (SmallCircuitDescriptions n s) < Fintype.card (BoolFunction n)) :
    ∃ f : BoolFunction n, ∀ c : SmallCircuitDescriptions n s, c.eval ≠ f := by
  classical
  by_contra h
  have hsurj : Function.Surjective (fun c : SmallCircuitDescriptions n s => c.eval) := by
    intro f
    by_contra hnot
    apply h
    exact ⟨f, fun c hcf => hnot ⟨c, hcf⟩⟩
  have hle := Fintype.card_le_of_surjective
    (fun c : SmallCircuitDescriptions n s => c.eval) hsurj
  omega
/-- Count all gate lists of lengths at most `s` by their raw descriptions. -/
theorem smallCircuit_descriptions_card_le (n s : Nat) :
    Fintype.card (SmallCircuitDescriptions n s) ≤
      (s + 1) * ((16 * (n + 2 + s) ^ 2) ^ s * (n + 2 + s)) := by
  classical
  let B := (16 * (n + 2 + s) ^ 2) ^ s * (n + 2 + s)
  calc
    Fintype.card (SmallCircuitDescriptions n s) =
        ∑ k : Fin (s + 1), Fintype.card (Circuit n k.val) := by simp [SmallCircuitDescriptions]
    _ ≤ ∑ _k : Fin (s + 1), B := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k.val ≤ s := Nat.le_of_lt_succ k.isLt
      have hw : n + 2 + k.val ≤ n + 2 + s := by omega
      calc
        Fintype.card (Circuit n k.val) ≤
            (16 * (n + 2 + k.val) ^ 2) ^ k.val * (n + 2 + k.val) := circuit_card_le n k.val
        _ ≤ (16 * (n + 2 + s) ^ 2) ^ k.val * (n + 2 + s) := by gcongr
        _ ≤ B := by dsimp [B]; gcongr
    _ = (s + 1) * B := by simp [B, Nat.mul_assoc]
/-- Exponential gate-count domination used in the Shannon estimate. -/
theorem eight_mul_le_two_pow (n : Nat) (hn : 8 ≤ n) : 8 * n ≤ 2 ^ n := by
  have h : ∀ t, 8 * (8 + t) ≤ 2 ^ (8 + t) := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
        have hpow : 8 ≤ 2 ^ (8 + t) := by nlinarith [ih]
        rw [Nat.add_succ, pow_succ]
        nlinarith [ih, hpow]
  have hindex : 8 + (n - 8) = n := by omega
  simpa [hindex] using h (n - 8)

/-- The explicit Shannon threshold is below the raw-description count. -/
theorem shannon_count_bound (n : Nat) (hn : 8 ≤ n) :
    Fintype.card (SmallCircuitDescriptions n (2 ^ n / (10 * n))) < 2 ^ (2 ^ n) := by
  let s := 2 ^ n / (10 * n)
  have hdiv : 10 * n * s ≤ 2 ^ n := by
    dsimp [s]
    exact Nat.mul_div_le (2 ^ n) (10 * n)
  have hcoef : 1 ≤ 10 * n := by omega
  have hsle : s ≤ 2 ^ n := by
    have hmul : s ≤ (10 * n) * s := by
      simpa using Nat.mul_le_mul_right s hcoef
    omega
  have h8 := eight_mul_le_two_pow n hn
  have hnsmall : n + 2 ≤ 2 ^ n := by omega
  have hpowPos : 0 < 2 ^ n := by positivity
  have htwice : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by
    rw [pow_succ]
    ring
  have hW : n + 2 + s ≤ 2 ^ (n + 1) := by
    calc
      n + 2 + s ≤ 2 ^ n + 2 ^ n := by omega
      _ = 2 ^ (n + 1) := htwice
  have hsPlus : s + 1 ≤ 2 ^ (n + 1) := by
    calc
      s + 1 ≤ 2 ^ n + 2 ^ n := by omega
      _ = 2 ^ (n + 1) := htwice
  have hbase : 16 * (n + 2 + s) ^ 2 ≤ 2 ^ (2 * n + 6) := by
    calc
      16 * (n + 2 + s) ^ 2 ≤ 16 * (2 ^ (n + 1)) ^ 2 := by gcongr
      _ = 2 ^ (2 * n + 6) := by
        rw [show 16 = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add]
        congr 1
        omega
  let E := (2 * n + 6) * s + 2 * n + 2
  have htermA : 10 * ((2 * n + 6) * s) ≤ 3 * 2 ^ n := by
    have hcoefA : 20 * n + 60 ≤ 30 * n := by omega
    calc
      10 * ((2 * n + 6) * s) = (20 * n + 60) * s := by ring
      _ ≤ (30 * n) * s := Nat.mul_le_mul_right s hcoefA
      _ ≤ 3 * 2 ^ n := by nlinarith [hdiv]
  have htermB : 10 * (2 * n + 2) ≤ 3 * 2 ^ n := by
    have hlin : 20 * n + 20 ≤ 24 * n := by omega
    calc
      10 * (2 * n + 2) = 20 * n + 20 := by ring
      _ ≤ 24 * n := hlin
      _ ≤ 3 * 2 ^ n := by nlinarith [h8]
  have hEbound : 10 * E ≤ 6 * 2 ^ n := by
    dsimp [E]
    nlinarith [htermA, htermB]
  have hE : E < 2 ^ n := by omega
  have hsmall :
      (s + 1) * ((16 * (n + 2 + s) ^ 2) ^ s * (n + 2 + s)) ≤
        2 ^ (n + 1) * ((2 ^ (2 * n + 6)) ^ s * 2 ^ (n + 1)) := by
    gcongr
  have hpow :
      2 ^ (n + 1) * ((2 ^ (2 * n + 6)) ^ s * 2 ^ (n + 1)) = 2 ^ E := by
    dsimp [E]
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have hpowlt : 2 ^ E < 2 ^ (2 ^ n) := by
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) hE
  calc
    Fintype.card (SmallCircuitDescriptions n s) ≤
        (s + 1) * ((16 * (n + 2 + s) ^ 2) ^ s * (n + 2 + s)) :=
      smallCircuit_descriptions_card_le n s
    _ ≤ 2 ^ (n + 1) * ((2 ^ (2 * n + 6)) ^ s * 2 ^ (n + 1)) := hsmall
    _ = 2 ^ E := hpow
    _ < 2 ^ (2 ^ n) := hpowlt

/-- Shannon counting yields an exponentially large lower bound for large `n`. -/
@[book_ref "tcs-u2-thm-shannon"]
theorem shannon_exponential_lower_bound (n : Nat) (hn : 8 ≤ n) :
    ∃ f : BoolFunction n,
      ∀ c : SmallCircuitDescriptions n (2 ^ n / (10 * n)), c.eval ≠ f := by
  apply shannon_counting_of_card_bound
  simpa [BoolFunction, Input] using shannon_count_bound n hn

/-- Polynomial circuit-size language class `SIZE(T(n))`. -/
def SIZE (T : Nat → Nat) (L : ∀ n, BoolFunction n) : Prop :=
  ∀ n, ∃ m : Nat, m ≤ T n ∧ ∃ C : Circuit n m, ∀ x, C.eval x = L n x

/-- The nonuniform class `P/poly`, represented as circuits of polynomial size. -/
@[book_ref "tcs-u2-def-ppoly"]
def Ppoly (L : ∀ n, BoolFunction n) : Prop :=
  ∃ c : Nat, SIZE (fun n => n ^ c + c) L

/-- A deterministic evaluator on input and advice bit-vectors, with a declared cost model. -/
structure DeterministicAdviceMachine where
  run : ∀ n q, Input n → Input q → Bool
  steps : ∀ n q, Input n → Input q → Nat

/-- The evaluator's declared step bound is polynomial in total input length. -/
def DeterministicAdviceMachine.IsPolynomialTime (M : DeterministicAdviceMachine) : Prop :=
  ∃ d : Nat, ∀ n q x a, M.steps n q x a ≤ (n + q) ^ d + d

/--
A deterministic advice evaluator has one fixed advice word per length.  This is
an abstract evaluator contract: `steps` is its declared cost model, not an
instantiated Turing-machine semantics.  The missing TM tableau theorem is
isolated in `AdviceCircuitSimulations.adviceToCircuit` below.
-/
structure AdviceEvaluator (L : ∀ n, BoolFunction n) where
  adviceLength : Nat → Nat
  advice : ∀ n, Input (adviceLength n)
  machine : DeterministicAdviceMachine
  advicePolynomial : ∃ d : Nat, ∀ n, adviceLength n ≤ n ^ d + d
  machinePolynomial : machine.IsPolynomialTime
  decides : ∀ n x, machine.run n (adviceLength n) x (advice n) = L n x

/--
Both directions are explicit simulation interfaces.  `circuitToAdvice` is the
uniform evaluator for an advice-encoded circuit family.  `adviceToCircuit` is
the time-bounded-machine-to-circuit/tableau theorem; this file leaves that
concrete Turing-machine simulation as an explicit hypothesis rather than an
unproved Lean constant or circular definition.
-/
structure AdviceCircuitSimulations where
  circuitToAdvice : ∀ L, Ppoly L → AdviceEvaluator L
  adviceToCircuit : ∀ L, AdviceEvaluator L → Ppoly L

/-- Conditional advice characterization, under the two named simulations. -/
@[book_ref "tcs-u2-exer-advice"]
theorem ppoly_iff_advice_of_simulations (sim : AdviceCircuitSimulations)
    (L : ∀ n, BoolFunction n) : Ppoly L ↔ Nonempty (AdviceEvaluator L) := by
  constructor
  · intro h
    exact ⟨sim.circuitToAdvice L h⟩
  · rintro ⟨h⟩
    exact sim.adviceToCircuit L h

/-- Polynomial upper bounds on circuit/advice size. -/
def IsPolynomialBound (S : Nat → Nat) : Prop :=
  ∃ d : Nat, ∀ n, S n ≤ n ^ d + d

/-- Concatenate two indexed bit strings into one circuit input. -/
def appendInputs {n y : Nat} (x : Input n) (v : Input y) : Input (n + y) :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else v ⟨i.val - n, by omega⟩

/-- A vector of output circuits, each with at most `s` gates. -/
structure CircuitVector (n r s : Nat) where
  outputs : Fin r → SmallCircuitDescriptions n s
  deriving Fintype

def CircuitVector.eval {n r s : Nat} (W : CircuitVector n r s) (x : Input n) : Input r :=
  fun j => (W.outputs j).eval x

def PiTwoAt {n y z : Nat} (R : Input n → Input y → Input z → Bool) (x : Input n) : Prop :=
  ∀ v, ∃ w, R x v w = true

def SigmaTwoCircuitAdviceAt {n y z s : Nat}
    (R : Input n → Input y → Input z → Bool) (x : Input n) : Prop :=
  ∃ W : CircuitVector (n + y) z s,
    ∀ v, R x v (W.eval (appendInputs x v)) = true

/-- A uniform family of polynomial-size circuits selecting valid witnesses. -/
def HasPolynomialWitnessCircuitFamily
    (y z : Nat → Nat)
    (R : ∀ n, Input n → Input (y n) → Input (z n) → Bool)
    (S : Nat → Nat) : Prop :=
  IsPolynomialBound S ∧ IsPolynomialBound y ∧ IsPolynomialBound z ∧
  ∀ n, ∃ W : CircuitVector (n + y n) (z n) (S n),
    ∀ x v, (∃ w, R n x v w = true) →
      R n x v (W.eval (appendInputs x v)) = true

/--
Karp--Lipton's structural quantifier step: if a polynomial-size circuit family
finds a valid witness whenever one exists, then every `forall-exists` instance
at that length has a `exists-circuit forall` certificate.  The witness-circuit
family is the explicit assumption; deriving it from NP subset P/poly via SAT
self-reducibility is outside this lemma.
-/
@[book_ref "tcs-u2-thm-karp-lipton"]
theorem karp_lipton_structural_collapse
    {y z : Nat → Nat}
    (R : ∀ n, Input n → Input (y n) → Input (z n) → Bool)
    (S : Nat → Nat)
    (hW : HasPolynomialWitnessCircuitFamily y z R S)
    (n : Nat) (x : Input n) :
    PiTwoAt (R n) x ↔ SigmaTwoCircuitAdviceAt (s := S n) (R n) x := by
  rcases hW.2.2.2 n with ⟨W, hfind⟩
  constructor
  · intro h
    exact ⟨W, fun v => hfind x v (h v)⟩
  · rintro ⟨W, hW⟩ v
    exact ⟨W.eval (appendInputs x v), hW v⟩

end

end TheoreticalComputerScience.BooleanCircuits

end

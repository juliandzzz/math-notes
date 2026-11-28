module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace TheoreticalComputerScience.TimeComplexityAndNP

abbrev Language := String → Prop
def stringSize (x : String) : Nat := x.length

/-- Polynomial bounds are syntax, so their closure under composition is definitional. -/
inductive PolyExpr where
  | const : Nat → PolyExpr
  | id : PolyExpr
  | add : PolyExpr → PolyExpr → PolyExpr
  | mul : PolyExpr → PolyExpr → PolyExpr
  deriving DecidableEq, Repr

namespace PolyExpr

def eval : PolyExpr → Nat → Nat
  | .const c, _ => c
  | .id, n => n
  | .add p q, n => eval p n + eval q n
  | .mul p q, n => eval p n * eval q n

def comp : PolyExpr → PolyExpr → PolyExpr
  | .const c, _ => .const c
  | .id, q => q
  | .add p r, q => .add (comp p q) (comp r q)
  | .mul p r, q => .mul (comp p q) (comp r q)

theorem eval_comp (p q : PolyExpr) (n : Nat) :
    eval (comp p q) n = eval p (eval q n) := by
  induction p with
  | const c => rfl
  | id => rfl
  | add p r hp hr => simp [comp, eval, hp, hr]
  | mul p r hp hr => simp [comp, eval, hp, hr]

theorem eval_monotone (p : PolyExpr) : Monotone (eval p) := by
  induction p with
  | const c => intro a b hab; exact le_rfl
  | id => intro a b hab; exact hab
  | add p q hp hq => intro a b hab; exact Nat.add_le_add (hp hab) (hq hab)
  | mul p q hp hq =>
      intro a b hab
      calc
        eval p a * eval q a ≤ eval p b * eval q a := Nat.mul_le_mul_right _ (hp hab)
        _ ≤ eval p b * eval q b := Nat.mul_le_mul_left _ (hq hab)

end PolyExpr

/--
`PolyTimeModel` is the explicit computational-model interface used below. Its three predicates
must come from an operational semantics (for example, a bounded machine interpreter); the fields
are the model's closure laws, not independent cost claims. This module proves the class and reduction
theorems conditionally for every such model, without asserting a particular machine implementation.
-/
structure PolyTimeModel where
  IsPolyMap : {α β : Type} → (α → Nat) → (β → Nat) → (α → β) → Prop
  IsPolyDecider : (String → Bool) → Prop
  IsPolyVerifier : (String → String → Bool) → Prop
  map_id : ∀ {α : Type} (size : α → Nat), IsPolyMap size size id
  map_comp : ∀ {α β γ : Type} {sizeA : α → Nat} {sizeB : β → Nat} {sizeC : γ → Nat}
    {f : α → β} {g : β → γ}, IsPolyMap sizeA sizeB f → IsPolyMap sizeB sizeC g →
      IsPolyMap sizeA sizeC (g ∘ f)
  decider_comp : ∀ {f : String → String} {d : String → Bool},
    IsPolyMap stringSize stringSize f → IsPolyDecider d → IsPolyDecider (fun x => d (f x))
  decider_neg : ∀ {d : String → Bool}, IsPolyDecider d → IsPolyDecider (fun x => !d x)
  decider_as_verifier : ∀ {d : String → Bool}, IsPolyDecider d →
    IsPolyVerifier (fun x _ => d x)
  verifier_precompose : ∀ {f : String → String} {p : PolyExpr} {v : String → String → Bool},
    IsPolyMap stringSize stringSize f → IsPolyVerifier v →
      IsPolyVerifier (fun x y => if y.length ≤ p.eval (f x).length then v (f x) y else false)

/-- A polynomial-time map carries a model computation and a polynomial output-length bound. -/
structure PolynomialTimeMap (M : PolyTimeModel) {α β : Type}
    (sizeIn : α → Nat) (sizeOut : β → Nat) where
  run : α → β
  poly : M.IsPolyMap sizeIn sizeOut run
  outputBound : PolyExpr
  output_size_bound : ∀ x, sizeOut (run x) ≤ outputBound.eval (sizeIn x)

namespace PolynomialTimeMap

def comp {M : PolyTimeModel} {α β γ : Type} {sizeA : α → Nat} {sizeB : β → Nat} {sizeC : γ → Nat}
    (f : PolynomialTimeMap M sizeA sizeB) (g : PolynomialTimeMap M sizeB sizeC) :
    PolynomialTimeMap M sizeA sizeC where
  run := fun x => g.run (f.run x)
  poly := M.map_comp f.poly g.poly
  outputBound := PolyExpr.comp g.outputBound f.outputBound
  output_size_bound := by
    intro x
    calc
      sizeC (g.run (f.run x)) ≤ g.outputBound.eval (sizeB (f.run x)) := g.output_size_bound (f.run x)
      _ ≤ g.outputBound.eval (f.outputBound.eval (sizeA x)) :=
        g.outputBound.eval_monotone (f.output_size_bound x)
      _ = (PolyExpr.comp g.outputBound f.outputBound).eval (sizeA x) :=
        (PolyExpr.eval_comp g.outputBound f.outputBound (sizeA x)).symm

end PolynomialTimeMap

/-- Karp many-one reducibility between typed decision problems. -/
@[book_ref "tcs-u3-def-karp"]
structure KarpReduction (M : PolyTimeModel) {α β : Type}
    (sizeA : α → Nat) (sizeB : β → Nat) (A : α → Prop) (B : β → Prop) where
  map : PolynomialTimeMap M sizeA sizeB
  preserves : ∀ x, A x ↔ B (map.run x)

namespace KarpReduction

def refl (M : PolyTimeModel) {α : Type} (size : α → Nat) (A : α → Prop) :
    KarpReduction M size size A A where
  map := { run := id, poly := M.map_id size, outputBound := .id, output_size_bound := by intro x; rfl }
  preserves := by intro x; rfl

def trans {M : PolyTimeModel} {α β γ : Type} {sizeA : α → Nat} {sizeB : β → Nat} {sizeC : γ → Nat}
    {A : α → Prop} {B : β → Prop} {C : γ → Prop}
    (r : KarpReduction M sizeA sizeB A B) (s : KarpReduction M sizeB sizeC B C) :
    KarpReduction M sizeA sizeC A C where
  map := r.map.comp s.map
  preserves := by intro x; exact (r.preserves x).trans (s.preserves (r.map.run x))

end KarpReduction

/-- A deterministic polynomial-time decision procedure in an explicit `PolyTimeModel`. -/
structure PolyTimeDecider (M : PolyTimeModel) (L : Language) where
  decide : String → Bool
  poly : M.IsPolyDecider decide
  correct : ∀ x, decide x = true ↔ L x

/-- A verifier with a polynomial certificate bound and model-certified polynomial running time. -/
structure PolyVerifier (M : PolyTimeModel) (L : Language) where
  verify : String → String → Bool
  certificateBound : PolyExpr
  poly : M.IsPolyVerifier verify
  correct : ∀ x, L x ↔ ∃ y, y.length ≤ certificateBound.eval x.length ∧ verify x y = true

def complementLanguage (L : Language) : Language := fun x => ¬ L x

/-- Deterministic polynomial time, relative to the supplied operational model. -/
@[book_ref "tcs-u3-def-dtime"]
def P (M : PolyTimeModel) : Set Language := {L | Nonempty (PolyTimeDecider M L)}

/-- NP by polynomially bounded certificates and polynomial-time verification; coNP is its complement class. -/
@[book_ref "tcs-u3-def-np"]
def NP (M : PolyTimeModel) : Set Language := {L | Nonempty (PolyVerifier M L)}

def coNP (M : PolyTimeModel) : Set Language := {L | complementLanguage L ∈ NP M}

theorem P_subset_NP (M : PolyTimeModel) : P M ⊆ NP M := by
  intro L hL
  rcases hL with ⟨d⟩
  refine ⟨{
    verify := fun x _ => d.decide x
    certificateBound := .const 0
    poly := M.decider_as_verifier d.poly
    correct := ?_ }⟩
  intro x
  constructor
  · intro hx
    exact ⟨"", by simp [PolyExpr.eval], d.correct x |>.2 hx⟩
  · rintro ⟨y, hy, hydec⟩
    exact d.correct x |>.1 hydec

theorem P_subset_coNP (M : PolyTimeModel) : P M ⊆ coNP M := by
  intro L hL
  rcases hL with ⟨d⟩
  change complementLanguage L ∈ NP M
  refine ⟨{
    verify := fun x _ => !d.decide x
    certificateBound := .const 0
    poly := M.decider_as_verifier (M.decider_neg d.poly)
    correct := ?_ }⟩
  intro x
  constructor
  · intro hnot
    have hfalse : d.decide x = false := by
      cases hd : d.decide x with
      | false => rfl
      | true => exact False.elim (hnot ((d.correct x).1 hd))
    exact ⟨"", by simp [PolyExpr.eval], by simp [hfalse]⟩
  · rintro ⟨y, hy, haccept⟩ hL
    have htrue : d.decide x = true := (d.correct x).2 hL
    simp [htrue] at haccept

@[book_ref "tcs-u3-exer-np-conp"]
theorem P_subset_NP_inter_coNP (M : PolyTimeModel) : P M ⊆ NP M ∩ coNP M := by
  intro L hL
  exact ⟨P_subset_NP M hL, P_subset_coNP M hL⟩

abbrev LanguageKarpReduction (M : PolyTimeModel) (A B : Language) :=
  Nonempty (KarpReduction M stringSize stringSize A B)

theorem karp_reduction_refl (M : PolyTimeModel) (A : Language) : LanguageKarpReduction M A A :=
  ⟨KarpReduction.refl M stringSize A⟩

theorem karp_reduction_trans {M : PolyTimeModel} {A B C : Language}
    (hAB : LanguageKarpReduction M A B) (hBC : LanguageKarpReduction M B C) :
    LanguageKarpReduction M A C := by
  rcases hAB with ⟨r⟩
  rcases hBC with ⟨s⟩
  exact ⟨KarpReduction.trans r s⟩

theorem P_of_karp_reduction {M : PolyTimeModel} {A B : Language}
    (r : KarpReduction M stringSize stringSize A B) (hB : B ∈ P M) : A ∈ P M := by
  rcases hB with ⟨d⟩
  refine ⟨{
    decide := fun x => d.decide (r.map.run x)
    poly := M.decider_comp r.map.poly d.poly
    correct := ?_ }⟩
  intro x
  exact (d.correct (r.map.run x)).trans (r.preserves x).symm

theorem NP_of_karp_reduction {M : PolyTimeModel} {A B : Language}
    (r : KarpReduction M stringSize stringSize A B) (hB : B ∈ NP M) : A ∈ NP M := by
  rcases hB with ⟨v⟩
  let verifyA : String → String → Bool := fun x y =>
    if y.length ≤ v.certificateBound.eval (r.map.run x).length then v.verify (r.map.run x) y else false
  have hpolyA := M.verifier_precompose (f := r.map.run) (p := v.certificateBound) (v := v.verify) r.map.poly v.poly
  refine ⟨{
    verify := verifyA
    certificateBound := PolyExpr.comp v.certificateBound r.map.outputBound
    poly := hpolyA
    correct := ?_ }⟩
  intro x
  constructor
  · intro hA
    have hB : B (r.map.run x) := (r.preserves x).1 hA
    rcases (v.correct (r.map.run x)).1 hB with ⟨y, hy, hv⟩
    refine ⟨y, ?_, ?_⟩
    · calc
        y.length ≤ v.certificateBound.eval (r.map.run x).length := hy
        _ ≤ v.certificateBound.eval (r.map.outputBound.eval x.length) :=
          v.certificateBound.eval_monotone (r.map.output_size_bound x)
        _ = (PolyExpr.comp v.certificateBound r.map.outputBound).eval x.length :=
          (PolyExpr.eval_comp v.certificateBound r.map.outputBound x.length).symm
    · simp [verifyA, hy, hv]
  · rintro ⟨y, hy, hv⟩
    have hparts : y.length ≤ v.certificateBound.eval (r.map.run x).length ∧ v.verify (r.map.run x) y = true := by
      simpa [verifyA] using hv
    have hbound : y.length ≤ v.certificateBound.eval (r.map.run x).length := hparts.1
    have hverify : v.verify (r.map.run x) y = true := hparts.2
    have hB : B (r.map.run x) := (v.correct (r.map.run x)).2 ⟨y, hbound, hverify⟩
    exact (r.preserves x).2 hB

def NPHard (M : PolyTimeModel) (B : Language) : Prop :=
  ∀ A, A ∈ NP M → LanguageKarpReduction M A B

def NPComplete (M : PolyTimeModel) (B : Language) : Prop := B ∈ NP M ∧ NPHard M B

theorem P_eq_NP_of_NPHard_in_P {M : PolyTimeModel} {B : Language}
    (hHard : NPHard M B) (hBP : B ∈ P M) : P M = NP M := by
  apply Set.ext
  intro L
  constructor
  · intro hL; exact P_subset_NP M hL
  · intro hL
    rcases hHard L hL with ⟨r⟩
    exact P_of_karp_reduction r hBP

theorem coNP_of_karp_reduction {M : PolyTimeModel} {A B : Language}
    (r : KarpReduction M stringSize stringSize A B) (hB : B ∈ coNP M) : A ∈ coNP M := by
  change complementLanguage B ∈ NP M at hB
  let rcomp : KarpReduction M stringSize stringSize (complementLanguage A) (complementLanguage B) :=
    { map := r.map, preserves := by
        intro x
        constructor
        · intro hA hB; exact hA ((r.preserves x).2 hB)
        · intro hB hA; exact hB ((r.preserves x).1 hA) }
  change complementLanguage A ∈ NP M
  exact NP_of_karp_reduction rcomp hB

theorem NP_subset_coNP_of_NPHard_in_coNP {M : PolyTimeModel} {B : Language}
    (hHard : NPHard M B) (hBC : B ∈ coNP M) : NP M ⊆ coNP M := by
  intro A hA
  rcases hHard A hA with ⟨r⟩
  exact coNP_of_karp_reduction r hBC

theorem NP_eq_coNP_of_NPHard_in_coNP {M : PolyTimeModel} {B : Language}
    (hHard : NPHard M B) (hBC : B ∈ coNP M) : NP M = coNP M := by
  apply Set.ext
  intro L
  constructor
  · intro hL; exact NP_subset_coNP_of_NPHard_in_coNP hHard hBC hL
  · intro hL
    have hcomp : complementLanguage L ∈ NP M := by change L ∈ coNP M at hL; exact hL
    have hcomp' : complementLanguage L ∈ coNP M :=
      NP_subset_coNP_of_NPHard_in_coNP hHard hBC hcomp
    change complementLanguage (complementLanguage L) ∈ NP M at hcomp'
    have hdouble : complementLanguage (complementLanguage L) = L := by
      funext x
      apply propext
      by_cases hx : L x <;> simp [complementLanguage, hx]
    rw [hdouble] at hcomp'
    exact hcomp'

/-- A Boolean circuit as a formula tree over input wires. -/
inductive CircuitExpr where
  | input : Nat → CircuitExpr
  | neg : CircuitExpr → CircuitExpr
  | and : CircuitExpr → CircuitExpr → CircuitExpr
  | or : CircuitExpr → CircuitExpr → CircuitExpr
  deriving DecidableEq, Repr

def evalCircuit : CircuitExpr → (Nat → Bool) → Bool
  | .input n, a => a n
  | .neg c, a => !(evalCircuit c a)
  | .and c d, a => evalCircuit c a && evalCircuit d a
  | .or c d, a => evalCircuit c a || evalCircuit d a

/-- Auxiliary variables name either input wires or gate outputs. -/
inductive BooleanVariable where
  | input : Nat → BooleanVariable
  | gate : CircuitExpr → BooleanVariable
  deriving DecidableEq, Repr

def wireName : CircuitExpr → BooleanVariable
  | .input n => .input n
  | c => .gate c

def circuitInputAssignment (a : BooleanVariable → Bool) : Nat → Bool := fun n => a (.input n)

def extendCircuitAssignment (input : Nat → Bool) : BooleanVariable → Bool
  | .input n => input n
  | .gate c => evalCircuit c input

theorem extendCircuitAssignment_wire (input : Nat → Bool) (c : CircuitExpr) :
    extendCircuitAssignment input (wireName c) = evalCircuit c input := by
  cases c <;> rfl

/-- Signed Boolean variable; `positive = false` denotes negation. -/
structure Literal where
  name : BooleanVariable
  positive : Bool
  deriving DecidableEq, Repr

def posLit (v : BooleanVariable) : Literal := ⟨v, true⟩
def negLit (v : BooleanVariable) : Literal := ⟨v, false⟩

def evalLiteral (a : BooleanVariable → Bool) (l : Literal) : Bool :=
  if l.positive then a l.name else !(a l.name)

abbrev CNF := List (List Literal)

def evalClause (a : BooleanVariable → Bool) : List Literal → Bool
  | [] => false
  | l :: clause => evalLiteral a l || evalClause a clause

def SatisfiesCNF (a : BooleanVariable → Bool) : CNF → Prop
  | [] => True
  | clause :: formula => evalClause a clause = true ∧ SatisfiesCNF a formula

theorem satisfiesCNF_append (a : BooleanVariable → Bool) (p q : CNF) :
    SatisfiesCNF a (p ++ q) ↔ SatisfiesCNF a p ∧ SatisfiesCNF a q := by
  induction p with
  | nil => simp [SatisfiesCNF]
  | cons clause p ih => simp [SatisfiesCNF, ih, and_assoc]

/-- SAT is satisfiability of an arbitrary conjunctive-normal-form formula. -/
def SAT : Set CNF := {φ | ∃ a : BooleanVariable → Bool, SatisfiesCNF a φ}

/-- A three-literal clause; repetition pads unit and binary clauses without changing meaning. -/
structure Clause3 where
  first : Literal
  second : Literal
  third : Literal
  deriving DecidableEq, Repr

abbrev ThreeCNF := List Clause3

def evalClause3 (a : BooleanVariable → Bool) (c : Clause3) : Bool :=
  evalClause a [c.first, c.second, c.third]

def Satisfies3 (a : BooleanVariable → Bool) : ThreeCNF → Prop
  | [] => True
  | clause :: formula => evalClause3 a clause = true ∧ Satisfies3 a formula

theorem satisfies3_append (a : BooleanVariable → Bool) (p q : ThreeCNF) :
    Satisfies3 a (p ++ q) ↔ Satisfies3 a p ∧ Satisfies3 a q := by
  induction p with
  | nil => simp [Satisfies3]
  | cons clause p ih => simp [Satisfies3, ih, and_assoc]

/-- 3SAT is satisfiability of a conjunction of clauses with at most three literals. -/
def ThreeSAT : Set ThreeCNF := {φ | ∃ a : BooleanVariable → Bool, Satisfies3 a φ}

def Clause3.toList (c : Clause3) : List Literal := [c.first, c.second, c.third]
def erasePadding (φ : ThreeCNF) : CNF := φ.map Clause3.toList

theorem satisfies3_erasePadding (a : BooleanVariable → Bool) (φ : ThreeCNF) :
    Satisfies3 a φ ↔ SatisfiesCNF a (erasePadding φ) := by
  induction φ with
  | nil => simp [Satisfies3, SatisfiesCNF, erasePadding]
  | cons clause φ ih => simp [Satisfies3, SatisfiesCNF, erasePadding, evalClause3, evalClause, Clause3.toList, ih]

theorem threeSAT_to_SAT (φ : ThreeCNF) (hφ : φ ∈ ThreeSAT) : erasePadding φ ∈ SAT := by
  rcases hφ with ⟨a, ha⟩
  exact ⟨a, (satisfies3_erasePadding a φ).1 ha⟩

def CircuitSAT : Set CircuitExpr := {c | ∃ a : Nat → Bool, evalCircuit c a = true}

def notGateConstraints (c : CircuitExpr) : ThreeCNF :=
  [ ⟨posLit (wireName (.neg c)), posLit (wireName c), posLit (wireName (.neg c))⟩,
    ⟨negLit (wireName (.neg c)), negLit (wireName c), negLit (wireName (.neg c))⟩ ]

def andGateConstraints (c d : CircuitExpr) : ThreeCNF :=
  [ ⟨negLit (wireName (.and c d)), posLit (wireName c), negLit (wireName (.and c d))⟩,
    ⟨negLit (wireName (.and c d)), posLit (wireName d), negLit (wireName (.and c d))⟩,
    ⟨posLit (wireName (.and c d)), negLit (wireName c), negLit (wireName d)⟩ ]

def orGateConstraints (c d : CircuitExpr) : ThreeCNF :=
  [ ⟨posLit (wireName (.or c d)), negLit (wireName c), posLit (wireName (.or c d))⟩,
    ⟨posLit (wireName (.or c d)), negLit (wireName d), posLit (wireName (.or c d))⟩,
    ⟨negLit (wireName (.or c d)), posLit (wireName c), posLit (wireName d)⟩ ]

def gateClauses : CircuitExpr → ThreeCNF
  | .input _ => []
  | .neg c => notGateConstraints c ++ gateClauses c
  | .and c d => andGateConstraints c d ++ gateClauses c ++ gateClauses d
  | .or c d => orGateConstraints c d ++ gateClauses c ++ gateClauses d

theorem notGateConstraints_correct (a : BooleanVariable → Bool) (c : CircuitExpr) :
    Satisfies3 a (notGateConstraints c) ↔
      a (wireName (.neg c)) = !(a (wireName c)) := by
  cases hz : a (wireName (.neg c)) <;> cases hc : a (wireName c) <;>
    simp [notGateConstraints, Satisfies3, evalClause3, evalClause, evalLiteral, posLit, negLit, hz, hc]

theorem andGateConstraints_correct (a : BooleanVariable → Bool) (c d : CircuitExpr) :
    Satisfies3 a (andGateConstraints c d) ↔
      a (wireName (.and c d)) = (a (wireName c) && a (wireName d)) := by
  cases hz : a (wireName (.and c d)) <;> cases hc : a (wireName c) <;> cases hd : a (wireName d) <;>
    simp [andGateConstraints, Satisfies3, evalClause3, evalClause, evalLiteral, posLit, negLit, hz, hc, hd]

theorem orGateConstraints_correct (a : BooleanVariable → Bool) (c d : CircuitExpr) :
    Satisfies3 a (orGateConstraints c d) ↔
      a (wireName (.or c d)) = (a (wireName c) || a (wireName d)) := by
  cases hz : a (wireName (.or c d)) <;> cases hc : a (wireName c) <;> cases hd : a (wireName d) <;>
    simp [orGateConstraints, Satisfies3, evalClause3, evalClause, evalLiteral, posLit, negLit, hz, hc, hd]

/-- Every gate in a circuit agrees with its value under the induced input assignment. -/
def CircuitAgreement (a : BooleanVariable → Bool) : CircuitExpr → Prop
  | .input _ => True
  | .neg c => a (wireName (.neg c)) = !(a (wireName c)) ∧ CircuitAgreement a c
  | .and c d => (a (wireName (.and c d)) = (a (wireName c) && a (wireName d)) ∧ CircuitAgreement a c) ∧ CircuitAgreement a d
  | .or c d => (a (wireName (.or c d)) = (a (wireName c) || a (wireName d)) ∧ CircuitAgreement a c) ∧ CircuitAgreement a d

theorem circuitAgreement_eval (a : BooleanVariable → Bool) : ∀ c, CircuitAgreement a c →
    a (wireName c) = evalCircuit c (circuitInputAssignment a) := by
  intro c
  induction c with
  | input n => intro h; simp [CircuitAgreement, wireName, evalCircuit, circuitInputAssignment]
  | neg c ih =>
      intro h
      have hc := ih h.2
      have hgate := h.1
      rw [hc] at hgate
      simpa [evalCircuit] using hgate
  | and c d ihc ihd =>
      intro h
      have hc := ihc h.1.2
      have hd := ihd h.2
      have hgate := h.1.1
      rw [hc, hd] at hgate
      simpa [evalCircuit] using hgate
  | or c d ihc ihd =>
      intro h
      have hc := ihc h.1.2
      have hd := ihd h.2
      have hgate := h.1.1
      rw [hc, hd] at hgate
      simpa [evalCircuit] using hgate

theorem circuitAgreement_extend (input : Nat → Bool) : ∀ c, CircuitAgreement (extendCircuitAssignment input) c := by
  intro c
  induction c with
  | input n => simp [CircuitAgreement]
  | neg c ih => simp [CircuitAgreement, extendCircuitAssignment_wire, evalCircuit, ih]
  | and c d ihc ihd => simp [CircuitAgreement, extendCircuitAssignment_wire, evalCircuit, ihc, ihd]
  | or c d ihc ihd => simp [CircuitAgreement, extendCircuitAssignment_wire, evalCircuit, ihc, ihd]

theorem gateClauses_correct (c : CircuitExpr) (a : BooleanVariable → Bool) :
    Satisfies3 a (gateClauses c) ↔ CircuitAgreement a c := by
  induction c with
  | input n => simp [gateClauses, Satisfies3, CircuitAgreement]
  | neg c ih =>
      change Satisfies3 a (notGateConstraints c ++ gateClauses c) ↔ _
      rw [satisfies3_append, notGateConstraints_correct, ih]
      rfl
  | and c d ihc ihd =>
      change Satisfies3 a (andGateConstraints c d ++ gateClauses c ++ gateClauses d) ↔ _
      rw [satisfies3_append, satisfies3_append, andGateConstraints_correct, ihc, ihd]
      rfl
  | or c d ihc ihd =>
      change Satisfies3 a (orGateConstraints c d ++ gateClauses c ++ gateClauses d) ↔ _
      rw [satisfies3_append, satisfies3_append, orGateConstraints_correct, ihc, ihd]
      rfl

def rootClause (c : CircuitExpr) : Clause3 :=
  ⟨posLit (wireName c), posLit (wireName c), posLit (wireName c)⟩

/-- Tseitin encoding: one auxiliary variable for each circuit gate, with a unit output clause. -/
def tseitin (c : CircuitExpr) : ThreeCNF := rootClause c :: gateClauses c

/--
This is the scoped Cook–Levin-tagged result proved here: a direct Tseitin encoding preserves
satisfiability from Boolean circuits to 3-CNF. It does not assert NP-hardness or full NP-completeness.
-/
@[book_ref "tcs-u3-thm-cook-levin"]
theorem circuitSAT_iff_tseitin_threeSAT (c : CircuitExpr) : c ∈ CircuitSAT ↔ tseitin c ∈ ThreeSAT := by
  change (∃ input, evalCircuit c input = true) ↔ ∃ a, Satisfies3 a (tseitin c)
  constructor
  · rintro ⟨input, hroot⟩
    refine ⟨extendCircuitAssignment input, ?_⟩
    change evalClause3 (extendCircuitAssignment input) (rootClause c) = true ∧
      Satisfies3 (extendCircuitAssignment input) (gateClauses c)
    constructor
    · simp [rootClause, evalClause3, evalClause, evalLiteral, posLit, extendCircuitAssignment_wire, hroot]
    · exact (gateClauses_correct c (extendCircuitAssignment input)).2 (circuitAgreement_extend input c)
  · rintro ⟨a, hsat⟩
    change evalClause3 a (rootClause c) = true ∧ Satisfies3 a (gateClauses c) at hsat
    have hroot : a (wireName c) = true := by
      simpa [rootClause, evalClause3, evalClause, evalLiteral, posLit] using hsat.1
    have hgate := circuitAgreement_eval a c ((gateClauses_correct c a).1 hsat.2)
    rw [hgate] at hroot
    exact ⟨circuitInputAssignment a, hroot⟩

abbrev PartialAssignment := List (BooleanVariable × Bool)

def assignmentUnits (p : PartialAssignment) : CNF := p.map fun q => [⟨q.1, q.2⟩]
def restrictCNF (φ : CNF) (p : PartialAssignment) : CNF := φ ++ assignmentUnits p

theorem evalUnitClause_iff (a : BooleanVariable → Bool) (v : BooleanVariable) (b : Bool) :
    evalClause a [⟨v, b⟩] = true ↔ a v = b := by
  cases b <;> cases h : a v <;> simp [evalClause, evalLiteral, h]

theorem satisfiesUnits_iff (a : BooleanVariable → Bool) (p : PartialAssignment) :
    SatisfiesCNF a (assignmentUnits p) ↔ ∀ q, q ∈ p → a q.1 = q.2 := by
  induction p with
  | nil => simp [assignmentUnits, SatisfiesCNF]
  | cons q p ih =>
      rcases q with ⟨v, b⟩
      change (evalClause a [⟨v, b⟩] = true ∧ SatisfiesCNF a (assignmentUnits p)) ↔
        ∀ q, q ∈ (v, b) :: p → a q.1 = q.2
      constructor
      · rintro ⟨hunit, hrest⟩ q hq
        rcases List.mem_cons.mp hq with hEq | hq
        · cases hEq; exact (evalUnitClause_iff a v b).1 hunit
        · exact (ih.1 hrest) q hq
      · intro hall
        constructor
        · exact (evalUnitClause_iff a v b).2 (hall (v, b) (by simp))
        · exact ih.2 (fun q hq => hall q (by simp [hq]))

theorem satisfiesRestricted_iff (a : BooleanVariable → Bool) (φ : CNF) (p : PartialAssignment) :
    SatisfiesCNF a (restrictCNF φ p) ↔
      SatisfiesCNF a φ ∧ ∀ q, q ∈ p → a q.1 = q.2 := by
  rw [restrictCNF, satisfiesCNF_append, satisfiesUnits_iff]

theorem restrictedSAT_iff (φ : CNF) (p : PartialAssignment) :
    restrictCNF φ p ∈ SAT ↔
      ∃ a : BooleanVariable → Bool, SatisfiesCNF a φ ∧ ∀ q, q ∈ p → a q.1 = q.2 := by
  change (∃ a : BooleanVariable → Bool, SatisfiesCNF a (restrictCNF φ p)) ↔ _
  simp only [satisfiesRestricted_iff]

theorem restrictedSAT_split (φ : CNF) (p : PartialAssignment) (v : BooleanVariable)
    (h : restrictCNF φ p ∈ SAT) :
    restrictCNF φ (p ++ [(v, false)]) ∈ SAT ∨ restrictCNF φ (p ++ [(v, true)]) ∈ SAT := by
  rcases (restrictedSAT_iff φ p).1 h with ⟨a, hφ, hp⟩
  cases hv : a v with
  | false =>
      left
      apply (restrictedSAT_iff φ (p ++ [(v, false)])).2
      refine ⟨a, hφ, ?_⟩
      intro q hq
      rcases List.mem_append.mp hq with hpq | hq
      · exact hp q hpq
      · simp only [List.mem_singleton] at hq
        rcases hq with rfl
        exact hv
  | true =>
      right
      apply (restrictedSAT_iff φ (p ++ [(v, true)])).2
      refine ⟨a, hφ, ?_⟩
      intro q hq
      rcases List.mem_append.mp hq with hpq | hq
      · exact hp q hpq
      · simp only [List.mem_singleton] at hq
        rcases hq with rfl
        exact hv

/-- An oracle for the SAT decision problem, assumed correct on every CNF formula. -/
structure SATDecisionOracle where
  decide : CNF → Bool
  correct : ∀ φ, decide φ = true ↔ φ ∈ SAT

def formulaVariables (φ : CNF) : List BooleanVariable := φ.flatten.map Literal.name

/-- Query the false extension at each variable; choose true only when the false branch is rejected. -/
def searchPrefix (oracle : SATDecisionOracle) (φ : CNF) :
    List BooleanVariable → PartialAssignment → PartialAssignment
  | [], assigned => assigned
  | v :: remaining, assigned =>
      let low := assigned ++ [(v, false)]
      if oracle.decide (restrictCNF φ low) then
        searchPrefix oracle φ remaining low
      else
        searchPrefix oracle φ remaining (assigned ++ [(v, true)])

theorem searchPrefix_preserves (oracle : SATDecisionOracle) (φ : CNF)
    (remaining : List BooleanVariable) (assigned : PartialAssignment)
    (h : restrictCNF φ assigned ∈ SAT) : restrictCNF φ (searchPrefix oracle φ remaining assigned) ∈ SAT := by
  induction remaining generalizing assigned with
  | nil => simpa [searchPrefix] using h
  | cons v remaining ih =>
      by_cases hlow : oracle.decide (restrictCNF φ (assigned ++ [(v, false)])) = true
      · simp [searchPrefix, hlow]
        exact ih (assigned ++ [(v, false)]) ((oracle.correct _).1 hlow)
      · simp [searchPrefix, hlow]
        rcases restrictedSAT_split φ assigned v h with hfalse | htrue
        · exact False.elim (hlow ((oracle.correct _).2 hfalse))
        · exact ih (assigned ++ [(v, true)]) htrue

/-- One initial SAT query followed by one false-branch query per variable occurrence. -/
def searchToDecision (oracle : SATDecisionOracle) (φ : CNF) : Option PartialAssignment :=
  if oracle.decide φ then some (searchPrefix oracle φ (formulaVariables φ) []) else none

@[book_ref "tcs-u3-prop-search-decision"]
theorem searchToDecision_correct (oracle : SATDecisionOracle) (φ : CNF) :
    φ ∈ SAT ↔ ∃ assignment, searchToDecision oracle φ = some assignment ∧ restrictCNF φ assignment ∈ SAT := by
  constructor
  · intro hφ
    have hdec := (oracle.correct φ).2 hφ
    refine ⟨searchPrefix oracle φ (formulaVariables φ) [], ?_, ?_⟩
    · simp [searchToDecision, hdec]
    · apply searchPrefix_preserves oracle φ (formulaVariables φ)
      simpa [restrictCNF, assignmentUnits] using hφ
  · rintro ⟨assignment, hout, hassigned⟩
    have hdec : oracle.decide φ = true := by
      cases hd : oracle.decide φ with
      | false => simp [searchToDecision, hd] at hout
      | true => rfl
    exact (oracle.correct φ).1 hdec

/-- A finite simple graph; vertex types may vary so reductions can use the natural encoding. -/
structure FiniteGraph where
  Vertex : Type
  fintype : Fintype Vertex
  decEq : DecidableEq Vertex
  Adj : Vertex → Vertex → Prop
  symm : ∀ u v, Adj u v → Adj v u
  irreflexive : ∀ u, ¬ Adj u u

attribute [instance] FiniteGraph.fintype FiniteGraph.decEq

structure GraphInstance where
  graph : FiniteGraph
  k : Nat

def graphComplement (G : FiniteGraph) : FiniteGraph where
  Vertex := G.Vertex
  fintype := G.fintype
  decEq := G.decEq
  Adj := fun u v => u ≠ v ∧ ¬ G.Adj u v
  symm := by
    intro u v h
    exact ⟨h.1.symm, fun hadj => h.2 (G.symm v u hadj)⟩
  irreflexive := by intro u h; exact h.1 rfl

def IsIndependent (G : FiniteGraph) (S : Finset G.Vertex) : Prop :=
  ∀ u, u ∈ S → ∀ v, v ∈ S → u ≠ v → ¬ G.Adj u v

def IsClique (G : FiniteGraph) (S : Finset G.Vertex) : Prop :=
  ∀ u, u ∈ S → ∀ v, v ∈ S → u ≠ v → G.Adj u v

def IsVertexCover (G : FiniteGraph) (S : Finset G.Vertex) : Prop :=
  ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S

/-- The standard finite decision problems: independent/clique size at least `k`, cover size at most `k`. -/
def INDSET (I : GraphInstance) : Prop :=
  ∃ S : Finset I.graph.Vertex, I.k ≤ S.card ∧ IsIndependent I.graph S

def CLIQUE (I : GraphInstance) : Prop :=
  ∃ S : Finset I.graph.Vertex, I.k ≤ S.card ∧ IsClique I.graph S

def VERTEXCOVER (I : GraphInstance) : Prop :=
  ∃ S : Finset I.graph.Vertex, S.card ≤ I.k ∧ IsVertexCover I.graph S

theorem independent_iff_clique_complement (G : FiniteGraph) (S : Finset G.Vertex) :
    IsIndependent G S ↔ IsClique (graphComplement G) S := by
  constructor
  · intro h u hu v hv huv
    exact ⟨huv, h u hu v hv huv⟩
  · intro h u hu v hv huv hadj
    exact (h u hu v hv huv).2 hadj

theorem clique_iff_independent_complement (G : FiniteGraph) (S : Finset G.Vertex) :
    IsClique G S ↔ IsIndependent (graphComplement G) S := by
  constructor
  · intro h u hu v hv huv
    intro hcomp
    exact hcomp.2 (h u hu v hv huv)
  · intro h u hu v hv huv
    by_contra hnot
    exact h u hu v hv huv ⟨huv, hnot⟩

def indsetToClique (I : GraphInstance) : GraphInstance := ⟨graphComplement I.graph, I.k⟩
def cliqueToIndset (I : GraphInstance) : GraphInstance := ⟨graphComplement I.graph, I.k⟩

theorem indset_iff_clique_complement_instance (I : GraphInstance) :
    INDSET I ↔ CLIQUE (indsetToClique I) := by
  constructor
  · rintro ⟨S, hk, hS⟩
    exact ⟨S, hk, (independent_iff_clique_complement I.graph S).1 hS⟩
  · rintro ⟨S, hk, hS⟩
    exact ⟨S, hk, (independent_iff_clique_complement I.graph S).2 hS⟩

theorem clique_iff_indset_complement_instance (I : GraphInstance) :
    CLIQUE I ↔ INDSET (cliqueToIndset I) := by
  constructor
  · rintro ⟨S, hk, hS⟩
    exact ⟨S, hk, (clique_iff_independent_complement I.graph S).1 hS⟩
  · rintro ⟨S, hk, hS⟩
    exact ⟨S, hk, (clique_iff_independent_complement I.graph S).2 hS⟩

theorem independent_iff_complement_vertexCover (G : FiniteGraph) (S : Finset G.Vertex) :
    IsIndependent G S ↔ IsVertexCover G (Finset.univ \ S) := by
  constructor
  · intro h u v hadj
    by_cases hu : u ∈ S
    · by_cases hv : v ∈ S
      · have huv : u ≠ v := by intro heq; subst v; exact G.irreflexive u hadj
        exact False.elim (h u hu v hv huv hadj)
      · right; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
    · left; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩
  · intro h u hu v hv huv hadj
    have hcover := h u v hadj
    rcases hcover with hU | hV
    · exact (Finset.mem_sdiff.mp hU).2 hu
    · exact (Finset.mem_sdiff.mp hV).2 hv

theorem indset_iff_vertexCover_complement_parameter (I : GraphInstance)
    (hk : I.k ≤ Fintype.card I.graph.Vertex) :
    INDSET I ↔ VERTEXCOVER ⟨I.graph, Fintype.card I.graph.Vertex - I.k⟩ := by
  classical
  let n := Fintype.card I.graph.Vertex
  constructor
  · rintro ⟨S, hsize, hind⟩
    let C := Finset.univ \ S
    have hcard : C.card = n - S.card := by
      dsimp [C, n]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]
      simp
    refine ⟨C, ?_, (independent_iff_complement_vertexCover I.graph S).1 hind⟩
    rw [hcard]
    change n - S.card ≤ n - I.k
    exact Nat.sub_le_sub_left hsize n
  · rintro ⟨C, hsize, hcover⟩
    let S := Finset.univ \ C
    have hcard : S.card = n - C.card := by
      dsimp [S, n]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ C)]
      simp
    refine ⟨S, ?_, (independent_iff_complement_vertexCover I.graph S).2 ?_⟩
    · rw [hcard]
      change I.k ≤ n - C.card
      have hsum : C.card + I.k ≤ n := by
        have hsize' : C.card ≤ n - I.k := by simpa [n] using hsize
        omega
      omega
    · simpa [S] using hcover

def clauseLiteral (c : Clause3) (j : Fin 3) : Literal :=
  if j.val = 0 then c.first else if j.val = 1 then c.second else c.third

def literalAtOccurrence (φ : ThreeCNF) (v : Fin φ.length × Fin 3) : Literal :=
  clauseLiteral (φ.get v.1) v.2

theorem satisfies3_get (a : BooleanVariable → Bool) : ∀ φ : ThreeCNF, Satisfies3 a φ →
    ∀ i : Fin φ.length, evalClause3 a (φ.get i) = true := by
  intro φ
  induction φ with
  | nil => intro h i; exact Fin.elim0 i
  | cons clause φ ih =>
      intro h i
      cases i using Fin.cases with
      | zero => simpa using h.1
      | succ i => simpa using ih h.2 i

theorem clause3_has_true_position (a : BooleanVariable → Bool) (c : Clause3)
    (h : evalClause3 a c = true) : ∃ j : Fin 3, evalLiteral a (clauseLiteral c j) = true := by
  by_cases h₁ : evalLiteral a c.first = true
  · exact ⟨0, by simpa [clauseLiteral] using h₁⟩
  · by_cases h₂ : evalLiteral a c.second = true
    · exact ⟨1, by simpa [clauseLiteral] using h₂⟩
    · have h₃ : evalLiteral a c.third = true := by
        have h' := h
        simp [evalClause3, evalClause, h₁, h₂] at h'
        exact h'
      exact ⟨2, by simpa [clauseLiteral] using h₃⟩

def complementaryLiterals (l₁ l₂ : Literal) : Prop :=
  l₁.name = l₂.name ∧ l₁.positive ≠ l₂.positive

theorem complementaryLiterals_not_both_true (a : BooleanVariable → Bool) (l₁ l₂ : Literal)
    (hcomp : complementaryLiterals l₁ l₂) :
    ¬ (evalLiteral a l₁ = true ∧ evalLiteral a l₂ = true) := by
  rcases hcomp with ⟨hname, hsign⟩
  cases h₁ : l₁.positive <;> cases h₂ : l₂.positive <;>
    simp_all [complementaryLiterals, evalLiteral, hname]

/-- A true literal at one of the three positions makes its padded clause true. -/
theorem evalClause3_of_true_position (a : BooleanVariable → Bool) (c : Clause3)
    (j : Fin 3) (h : evalLiteral a (clauseLiteral c j) = true) :
    evalClause3 a c = true := by
  fin_cases j <;> simp_all [evalClause3, evalClause, clauseLiteral]

/-- Vertices are clause-literal occurrences; edges join positions in the same clause
or occurrences bearing complementary literals. -/
def occurrenceGraph (φ : ThreeCNF) : FiniteGraph where
  Vertex := Fin φ.length × Fin 3
  fintype := inferInstance
  decEq := inferInstance
  Adj := fun u v =>
    (u.1 = v.1 ∧ u.2 ≠ v.2) ∨
      complementaryLiterals (literalAtOccurrence φ u) (literalAtOccurrence φ v)
  symm := by
    intro u v h
    rcases h with hsame | hcomp
    · exact Or.inl ⟨hsame.1.symm, hsame.2.symm⟩
    · exact Or.inr ⟨hcomp.1.symm, hcomp.2.symm⟩
  irreflexive := by
    intro u h
    rcases h with hsame | hcomp
    · exact hsame.2 rfl
    · exact hcomp.2 rfl

/-- The occurrence graph reduction uses one independent-set vertex per clause. -/
def threeSATToIndSet (φ : ThreeCNF) : GraphInstance :=
  ⟨occurrenceGraph φ, φ.length⟩

/-- The standard occurrence-graph reduction: a 3-CNF is satisfiable iff its
occurrence graph has an independent set of size at least the number of clauses.
This is the concrete 3SAT-to-INDSET correctness result, not a separate claim
of NP-completeness for all graph problems. -/
@[book_ref "tcs-u3-thm-karp-graph"]
theorem threeSAT_iff_indset_occurrenceGraph (φ : ThreeCNF) :
    φ ∈ ThreeSAT ↔ INDSET (threeSATToIndSet φ) := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    let pos : Fin φ.length → Fin 3 := fun i =>
      Classical.choose (clause3_has_true_position a (φ.get i) (satisfies3_get a φ ha i))
    have hpos (i : Fin φ.length) :
        evalLiteral a (clauseLiteral (φ.get i) (pos i)) = true :=
      Classical.choose_spec (clause3_has_true_position a (φ.get i) (satisfies3_get a φ ha i))
    let selected : Finset (Fin φ.length × Fin 3) :=
      Finset.univ.image (fun i => (i, pos i))
    have hcard : selected.card = φ.length := by
      dsimp [selected]
      rw [Finset.card_image_iff.mpr (by
        intro i hi j hj heq
        exact congrArg Prod.fst heq)]
      simp
    have hind : IsIndependent (occurrenceGraph φ) selected := by
      intro u hu v hv huv hadj
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      have htruei : evalLiteral a (literalAtOccurrence φ (i, pos i)) = true := by
        simpa [literalAtOccurrence] using hpos i
      have htruej : evalLiteral a (literalAtOccurrence φ (j, pos j)) = true := by
        simpa [literalAtOccurrence] using hpos j
      rcases hadj with hsame | hcomp
      · exact hsame.2 (congrArg pos hsame.1)
      · exact complementaryLiterals_not_both_true a _ _ hcomp ⟨htruei, htruej⟩
    refine ⟨selected, ?_, hind⟩
    change φ.length ≤ selected.card
    rw [hcard]
  · rintro ⟨S, hsize, hind⟩
    let G := occurrenceGraph φ
    let projected : Finset (Fin φ.length) := S.image Prod.fst
    have hproj_inj : ∀ u ∈ S, ∀ v ∈ S, u.1 = v.1 → u = v := by
      intro u hu v hv hfirst
      by_contra hne
      have hsecond : u.2 ≠ v.2 := by
        intro hsecond
        apply hne
        exact Prod.ext hfirst hsecond
      have hadj : G.Adj u v := Or.inl ⟨hfirst, hsecond⟩
      exact hind u hu v hv hne hadj
    have hprojcard : projected.card = S.card := by
      change (S.image Prod.fst).card = S.card
      exact Finset.card_image_iff.mpr (by
        intro u hu v hv hfirst
        exact hproj_inj u hu v hv hfirst)
    have hsize' : φ.length ≤ S.card := by
      simpa [threeSATToIndSet] using hsize
    have hsubset : projected ⊆ Finset.univ := Finset.subset_univ _
    have hall : projected = Finset.univ :=
      Finset.eq_of_subset_of_card_le hsubset (by
        simpa [hprojcard] using hsize')
    let a : BooleanVariable → Bool := fun x =>
      decide (∃ v, v ∈ S ∧ (literalAtOccurrence φ v).name = x ∧
        (literalAtOccurrence φ v).positive = true)
    have hselected : ∀ v ∈ S, evalLiteral a (literalAtOccurrence φ v) = true := by
      intro v hv
      let l := literalAtOccurrence φ v
      by_cases hpos : l.positive = true
      · have hassign : a l.name = true := by
          dsimp [a]
          exact decide_eq_true_iff.mpr ⟨v, hv, rfl, hpos⟩
        simp [evalLiteral, l, hpos, hassign]
      · have hneg : l.positive = false := Bool.eq_false_of_not_eq_true hpos
        have hnone : ¬ ∃ w, w ∈ S ∧ (literalAtOccurrence φ w).name = l.name ∧
            (literalAtOccurrence φ w).positive = true := by
          rintro ⟨w, hw, hname, hpositive⟩
          have hcomp : complementaryLiterals l (literalAtOccurrence φ w) := by
            exact ⟨hname.symm, by simp [hneg, hpositive]⟩
          have hne : v ≠ w := by
            intro heq
            subst w
            simp_all [l]
          have hadj : G.Adj v w := Or.inr hcomp
          exact hind v hv w hw hne hadj
        have hassign : a l.name = false := by
          dsimp [a]
          exact decide_eq_false_iff_not.mpr hnone
        simp [evalLiteral, l, hneg, hassign]
    have hallSat : ∀ i : Fin φ.length, evalClause3 a (φ.get i) = true := by
      intro i
      have hi : i ∈ projected := by
        rw [hall]
        exact Finset.mem_univ i
      rcases Finset.mem_image.mp hi with ⟨v, hv, hfirst⟩
      have hv' : (i, v.2) ∈ S := by
        have heq : (i, v.2) = v := Prod.ext hfirst.symm rfl
        rw [heq]
        exact hv
      have htrue := hselected (i, v.2) hv'
      exact evalClause3_of_true_position a (φ.get i) v.2 (by
        simpa [literalAtOccurrence] using htrue)
    have hget : ∀ ψ : ThreeCNF,
        (∀ i : Fin ψ.length, evalClause3 a (ψ.get i) = true) → Satisfies3 a ψ := by
      intro ψ
      induction ψ with
      | nil => intro _; trivial
      | cons c cs ih =>
          intro hψ
          constructor
          · simpa using hψ ⟨0, by simp⟩
          · apply ih
            intro i
            simpa using hψ i.succ
    exact ⟨a, hget φ hallSat⟩

/-- Parameter complement sends an independent-set instance to the corresponding
vertex-cover instance on the same graph. It is exact when the threshold is at most
the number of vertices. -/
def indsetToVertexCover (I : GraphInstance) : GraphInstance :=
  ⟨I.graph, Fintype.card I.graph.Vertex - I.k⟩

theorem indsetToVertexCover_correct (I : GraphInstance)
    (hk : I.k ≤ Fintype.card I.graph.Vertex) :
    INDSET I ↔ VERTEXCOVER (indsetToVertexCover I) := by
  simpa [indsetToVertexCover] using indset_iff_vertexCover_complement_parameter I hk

/-- A clique-to-cover reduction: complement the graph, then complement the size
parameter. -/
def cliqueToVertexCover (I : GraphInstance) : GraphInstance :=
  indsetToVertexCover (cliqueToIndset I)

theorem cliqueToVertexCover_correct (I : GraphInstance)
    (hk : I.k ≤ Fintype.card I.graph.Vertex) :
    CLIQUE I ↔ VERTEXCOVER (cliqueToVertexCover I) := by
  exact (clique_iff_indset_complement_instance I).trans
    (indsetToVertexCover_correct (cliqueToIndset I) hk)

/-- The composite occurrence-graph and complement reduction to CLIQUE. -/
def threeSATToClique (φ : ThreeCNF) : GraphInstance :=
  indsetToClique (threeSATToIndSet φ)

theorem threeSAT_iff_clique_occurrenceGraph (φ : ThreeCNF) :
    φ ∈ ThreeSAT ↔ CLIQUE (threeSATToClique φ) := by
  exact (threeSAT_iff_indset_occurrenceGraph φ).trans
    (indset_iff_clique_complement_instance (threeSATToIndSet φ))

theorem threeSATToIndSet_parameter_le (φ : ThreeCNF) :
    (threeSATToIndSet φ).k ≤ Fintype.card (threeSATToIndSet φ).graph.Vertex := by
  change φ.length ≤ Fintype.card (Fin φ.length × Fin 3)
  simp only [Fintype.card_prod, Fintype.card_fin]
  omega

/-- The composite occurrence-graph and parameter-complement reduction to
VERTEX-COVER. Its threshold bound follows from the three occurrence vertices
provided per clause. -/
def threeSATToVertexCover (φ : ThreeCNF) : GraphInstance :=
  indsetToVertexCover (threeSATToIndSet φ)

theorem threeSAT_iff_vertexCover_occurrenceGraph (φ : ThreeCNF) :
    φ ∈ ThreeSAT ↔ VERTEXCOVER (threeSATToVertexCover φ) := by
  exact (threeSAT_iff_indset_occurrenceGraph φ).trans
    (indsetToVertexCover_correct (threeSATToIndSet φ) (threeSATToIndSet_parameter_le φ))

end TheoreticalComputerScience.TimeComplexityAndNP

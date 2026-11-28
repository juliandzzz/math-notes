module
public import Mathlib
public meta import WebMeta

@[expose] public section

namespace LogicAndComputation.PLSemanticsVerification

universe u v

/-- An order with a bottom element and least upper bounds for ascending omega-chains. -/
@[book_ref "p3-plv-def-cpo"]
class OmegaCPO (α : Type u) extends PartialOrder α, OrderBot α where
  omegaSup : (Nat → α) → α
  le_omegaSup : ∀ {chain : Nat → α}, Monotone chain → ∀ n, chain n ≤ omegaSup chain
  omegaSup_le : ∀ {chain : Nat → α} {a : α}, (∀ n, chain n ≤ a) → omegaSup chain ≤ a

/-- Omega-continuous maps preserve order and suprema of ascending omega-chains. -/
structure OmegaContinuous {α : Type u} [OmegaCPO α] (f : α → α) : Prop where
  monotone : Monotone f
  map_omegaSup : ∀ (chain : Nat → α), Monotone chain →
    f (OmegaCPO.omegaSup chain) = OmegaCPO.omegaSup (fun n => f (chain n))

/-- The nth Kleene approximant, obtained by iterating from bottom. -/
def bottomIterate {α : Type u} [OmegaCPO α] (f : α → α) : Nat → α
  | 0 => ⊥
  | n + 1 => f (bottomIterate f n)

@[simp] theorem bottomIterate_zero {α : Type u} [OmegaCPO α] (f : α → α) :
    bottomIterate f 0 = ⊥ := rfl

@[simp] theorem bottomIterate_succ {α : Type u} [OmegaCPO α] (f : α → α) (n : Nat) :
    bottomIterate f (n + 1) = f (bottomIterate f n) := rfl

theorem bottomIterate_step {α : Type u} [OmegaCPO α] {f : α → α}
    (hf : Monotone f) (n : Nat) : bottomIterate f n ≤ bottomIterate f (n + 1) := by
  induction n with
  | zero => simp [bottomIterate]
  | succ n ih =>
      change f (bottomIterate f n) ≤ f (bottomIterate f (n + 1))
      exact hf ih

theorem bottomIterate_mono {α : Type u} [OmegaCPO α] {f : α → α}
    (hf : Monotone f) : Monotone (bottomIterate f) := by
  intro i j hij
  induction j with
  | zero =>
      have hi : i = 0 := by omega
      subst i
      exact le_rfl
  | succ j ih =>
      by_cases h : i ≤ j
      · exact le_trans (ih h) (bottomIterate_step hf j)
      · have hi : i = j + 1 := by omega
        subst i
        exact le_rfl

/-- The Kleene construction of the least fixed point. -/
def kleeneLfp {α : Type u} [OmegaCPO α] (f : α → α) : α :=
  OmegaCPO.omegaSup (bottomIterate f)

/-- Kleene's theorem: the chain supremum is fixed and below every pre-fixed point. -/
@[book_ref "p3-plv-thm-kleene"]
theorem kleene_fixed_point {α : Type u} [OmegaCPO α] {f : α → α}
    (hf : OmegaContinuous f) :
    f (kleeneLfp f) = kleeneLfp f ∧ ∀ y, f y ≤ y → kleeneLfp f ≤ y := by
  let chain := bottomIterate f
  have hchain : Monotone chain := bottomIterate_mono hf.monotone
  have hshift : Monotone (fun n => f (chain n)) := hf.monotone.comp hchain
  have hfix : f (OmegaCPO.omegaSup chain) = OmegaCPO.omegaSup chain := by
    rw [hf.map_omegaSup chain hchain]
    apply le_antisymm
    · apply OmegaCPO.omegaSup_le
      intro n
      change bottomIterate f (n + 1) ≤ OmegaCPO.omegaSup chain
      exact OmegaCPO.le_omegaSup hchain (n + 1)
    · apply OmegaCPO.omegaSup_le
      intro n
      cases n with
      | zero => exact bot_le
      | succ n =>
          change f (chain n) ≤ OmegaCPO.omegaSup (fun k => f (chain k))
          exact OmegaCPO.le_omegaSup hshift n
  constructor
  · simpa [kleeneLfp] using hfix
  · intro y hy
    apply OmegaCPO.omegaSup_le
    intro n
    induction n with
    | zero => exact bot_le
    | succ n ih =>
        change f (bottomIterate f n) ≤ y
        exact le_trans (hf.monotone ih) hy

abbrev Store := Nat → Nat

inductive AExp where
  | num : Nat → AExp
  | var : Nat → AExp
  | add : AExp → AExp → AExp
  deriving Repr

def aeval : AExp → Store → Nat
  | .num n, _ => n
  | .var x, s => s x
  | .add a b, s => aeval a s + aeval b s

inductive BExp where
  | tt : BExp
  | ff : BExp
  | eq : AExp → AExp → BExp
  | le : AExp → AExp → BExp
  | neg : BExp → BExp
  | and : BExp → BExp → BExp
  deriving Repr

def beval : BExp → Store → Bool
  | .tt, _ => true
  | .ff, _ => false
  | .eq a b, s => decide (aeval a s = aeval b s)
  | .le a b, s => decide (aeval a s ≤ aeval b s)
  | .neg b, s => !(beval b s)
  | .and b c, s => beval b s && beval c s

def storeWrite (s : Store) (x value : Nat) : Store := Function.update s x value

inductive Cmd where
  | skip : Cmd
  | assign : Nat → AExp → Cmd
  | seq : Cmd → Cmd → Cmd
  | ifThenElse : BExp → Cmd → Cmd → Cmd
  | while : BExp → Cmd → Cmd
  deriving Repr

/-- Big-step operational semantics for the core IMP language. -/
inductive IMPExec : Cmd → Store → Store → Prop where
  | skip {s} : IMPExec .skip s s
  | assign {s x a} : IMPExec (.assign x a) s (storeWrite s x (aeval a s))
  | sequence {c₁ c₂ s mid t} : IMPExec c₁ s mid → IMPExec c₂ mid t →
      IMPExec (.seq c₁ c₂) s t
  | ifTrue {guard yes no s t} : beval guard s = true → IMPExec yes s t →
      IMPExec (.ifThenElse guard yes no) s t
  | ifFalse {guard yes no s t} : beval guard s = false → IMPExec no s t →
      IMPExec (.ifThenElse guard yes no) s t
  | whileFalse {guard body s} : beval guard s = false →
      IMPExec (.while guard body) s s
  | whileTrue {guard body s mid t} : beval guard s = true →
      IMPExec body s mid → IMPExec (.while guard body) mid t →
      IMPExec (.while guard body) s t

abbrev Assertion := Store → Prop

/-- Inductive derivability for partial-correctness Hoare logic. -/
@[book_ref "p3-plv-def-hoare"]
inductive Hoare : Assertion → Cmd → Assertion → Prop where
  | skip (P : Assertion) : Hoare P .skip P
  | assign (x : Nat) (a : AExp) (Q : Assertion) :
      Hoare (fun s => Q (storeWrite s x (aeval a s))) (.assign x a) Q
  | sequence {P R Q : Assertion} {c d : Cmd} :
      Hoare P c R → Hoare R d Q → Hoare P (.seq c d) Q
  | conditional {P Q : Assertion} {guard : BExp} {yes no : Cmd} :
      Hoare (fun s => P s ∧ beval guard s = true) yes Q →
      Hoare (fun s => P s ∧ beval guard s = false) no Q →
      Hoare P (.ifThenElse guard yes no) Q
  | whileLoop {I : Assertion} {guard : BExp} {body : Cmd} :
      Hoare (fun s => I s ∧ beval guard s = true) body I →
      Hoare I (.while guard body) (fun s => I s ∧ beval guard s = false)
  | consequence {P P' Q Q' : Assertion} {c : Cmd} :
      (∀ s, P' s → P s) → Hoare P c Q → (∀ s, Q s → Q' s) →
      Hoare P' c Q'

/-- Every derivable IMP triple is valid for all terminating big-step executions. -/
@[book_ref "p3-plv-thm-hoare-sound"]
theorem hoare_sound {P : Assertion} {c : Cmd} {Q : Assertion}
    (h : Hoare P c Q) : ∀ {s t}, P s → IMPExec c s t → Q t := by
  induction h with
  | skip P =>
      intro s t hp hrun
      cases hrun
      exact hp
  | assign x a Q =>
      intro s t hp hrun
      cases hrun
      exact hp
  | sequence h₁ h₂ ih₁ ih₂ =>
      intro s t hp hrun
      cases hrun with
      | sequence hFirst hSecond => exact ih₂ (ih₁ hp hFirst) hSecond
  | conditional hYes hNo ihYes ihNo =>
      intro s t hp hrun
      cases hrun with
      | ifTrue hguard hbody => exact ihYes ⟨hp, hguard⟩ hbody
      | ifFalse hguard hbody => exact ihNo ⟨hp, hguard⟩ hbody
  | @whileLoop I guard body hBody ihBody =>
      intro s t hp hrun
      have invariant : ∀ {command s t}, command = Cmd.while guard body → I s →
          IMPExec command s t → I t ∧ beval guard t = false := by
        intro command s t hCommand hI hloop
        induction hloop with
        | skip => cases hCommand
        | assign => cases hCommand
        | sequence => cases hCommand
        | ifTrue => cases hCommand
        | ifFalse => cases hCommand
        | whileFalse hfalse =>
            cases hCommand
            exact ⟨hI, hfalse⟩
        | whileTrue hguard hbody hrest ihBodyRun ihLoop =>
            cases hCommand
            have hMid : I _ := ihBody ⟨hI, hguard⟩ hbody
            exact ihLoop rfl hMid
      exact invariant rfl hp hrun
  | consequence hPre hDerives hPost ih =>
      intro s t hp hrun
      exact hPost t (ih (hPre s hp) hrun)

namespace HeapModel

abbrev Heap (Loc : Type u) (Val : Type v) := Loc → Option Val
abbrev Assertion (Loc : Type u) (Val : Type v) := Heap Loc Val → Prop

def emptyHeap {Loc : Type u} {Val : Type v} : Heap Loc Val := fun _ => none

def disjoint {Loc : Type u} {Val : Type v} (h k : Heap Loc Val) : Prop :=
  ∀ l, h l = none ∨ k l = none

def heapUnion {Loc : Type u} {Val : Type v} (h k : Heap Loc Val) : Heap Loc Val :=
  fun l => match h l with | some value => some value | none => k l

@[simp] theorem heapUnion_empty_left {Loc : Type u} {Val : Type v} (h : Heap Loc Val) :
    heapUnion emptyHeap h = h := by
  funext l
  rfl

@[simp] theorem heapUnion_empty_right {Loc : Type u} {Val : Type v} (h : Heap Loc Val) :
    heapUnion h emptyHeap = h := by
  funext l
  cases hl : h l <;> simp [heapUnion, emptyHeap, hl]

theorem heapUnion_assoc {Loc : Type u} {Val : Type v} (h k r : Heap Loc Val) :
    heapUnion (heapUnion h k) r = heapUnion h (heapUnion k r) := by
  funext l
  cases hh : h l <;> cases hk : k l <;> cases hr : r l <;>
    simp [heapUnion, hh, hk, hr]

@[simp] theorem heapUnion_eq_none_iff {Loc : Type u} {Val : Type v}
    (h k : Heap Loc Val) (l : Loc) :
    heapUnion h k l = none ↔ h l = none ∧ k l = none := by
  cases hh : h l <;> simp [heapUnion, hh]

theorem disjoint_symm {Loc : Type u} {Val : Type v} {h k : Heap Loc Val}
    (hd : disjoint h k) : disjoint k h := by
  intro l
  exact (hd l).symm

theorem heapUnion_comm_of_disjoint {Loc : Type u} {Val : Type v}
    {h k : Heap Loc Val} (hd : disjoint h k) : heapUnion h k = heapUnion k h := by
  funext l
  cases hh : h l with
  | none =>
      cases hk : k l <;> simp [heapUnion, hh, hk]
  | some value =>
      have hk : k l = none := by
        rcases hd l with hnone | knone
        · simp [hh] at hnone
        · exact knone
      simp [heapUnion, hh, hk]

theorem disjoint_union_left_iff {Loc : Type u} {Val : Type v}
    (h k r : Heap Loc Val) :
    disjoint (heapUnion h k) r ↔ disjoint h r ∧ disjoint k r := by
  constructor
  · intro hd
    constructor
    · intro l
      rcases hd l with hnone | rnone
      · exact Or.inl ((heapUnion_eq_none_iff h k l).mp hnone).1
      · exact Or.inr rnone
    · intro l
      rcases hd l with hnone | rnone
      · exact Or.inl ((heapUnion_eq_none_iff h k l).mp hnone).2
      · exact Or.inr rnone
  · rintro ⟨hdh, hdk⟩ l
    rcases hdh l with hnone | rnone
    · rcases hdk l with knone | rnone'
      · exact Or.inl ((heapUnion_eq_none_iff h k l).mpr ⟨hnone, knone⟩)
      · exact Or.inr rnone'
    · exact Or.inr rnone

def emp {Loc : Type u} {Val : Type v} : Assertion Loc Val := fun h => h = emptyHeap

def sep {Loc : Type u} {Val : Type v} (P Q : Assertion Loc Val) : Assertion Loc Val :=
  fun h => ∃ h₁ h₂, disjoint h₁ h₂ ∧ heapUnion h₁ h₂ = h ∧ P h₁ ∧ Q h₂

def wand {Loc : Type u} {Val : Type v} (P Q : Assertion Loc Val) : Assertion Loc Val :=
  fun h => ∀ frame, disjoint h frame → P frame → Q (heapUnion h frame)

def entails {Loc : Type u} {Val : Type v} (P Q : Assertion Loc Val) : Prop :=
  ∀ h, P h → Q h

@[book_ref "p3-plv-def-seplog"]
theorem sep_comm {Loc : Type u} {Val : Type v} (P Q : Assertion Loc Val) (h : Heap Loc Val) :
    sep P Q h ↔ sep Q P h := by
  constructor
  · rintro ⟨h₁, h₂, hd, hEq, hP, hQ⟩
    refine ⟨h₂, h₁, disjoint_symm hd, ?_, hQ, hP⟩
    calc
      heapUnion h₂ h₁ = heapUnion h₁ h₂ := (heapUnion_comm_of_disjoint hd).symm
      _ = h := hEq
  · rintro ⟨h₂, h₁, hd, hEq, hQ, hP⟩
    refine ⟨h₁, h₂, disjoint_symm hd, ?_, hP, hQ⟩
    calc
      heapUnion h₁ h₂ = heapUnion h₂ h₁ := heapUnion_comm_of_disjoint (disjoint_symm hd)
      _ = h := hEq

@[book_ref "p3-plv-def-seplog"]
theorem sep_assoc {Loc : Type u} {Val : Type v}
    (P Q R : Assertion Loc Val) (h : Heap Loc Val) :
    sep (sep P Q) R h ↔ sep P (sep Q R) h := by
  constructor
  · rintro ⟨h₁₂, h₃, hdOuter, hTotal, hPQ, hR⟩
    rcases hPQ with ⟨h₁, h₂, hd₁₂, h12Eq, hP, hQ⟩
    have hdParts : disjoint h₁ h₃ ∧ disjoint h₂ h₃ := by
      have hOuter : disjoint (heapUnion h₁ h₂) h₃ := by simpa [h12Eq] using hdOuter
      exact (disjoint_union_left_iff h₁ h₂ h₃).mp hOuter
    let h₂₃ := heapUnion h₂ h₃
    have hd₁ : disjoint h₁ h₂₃ := by
      intro l
      rcases hdParts.1 l with h1none | h3none
      · exact Or.inl h1none
      · rcases hd₁₂ l with h1none' | h2none
        · exact Or.inl h1none'
        · exact Or.inr ((heapUnion_eq_none_iff h₂ h₃ l).mpr ⟨h2none, h3none⟩)
    have hTotal' : heapUnion h₁ h₂₃ = h := by
      calc
        heapUnion h₁ h₂₃ = heapUnion (heapUnion h₁ h₂) h₃ := (heapUnion_assoc h₁ h₂ h₃).symm
        _ = heapUnion h₁₂ h₃ := by rw [h12Eq]
        _ = h := hTotal
    refine ⟨h₁, h₂₃, hd₁, hTotal', hP, ?_⟩
    exact ⟨h₂, h₃, hdParts.2, rfl, hQ, hR⟩
  · rintro ⟨h₁, h₂₃, hdOuter, hTotal, hP, hQR⟩
    rcases hQR with ⟨h₂, h₃, hd₂₃, h23Eq, hQ, hR⟩
    have hOuter : disjoint (heapUnion h₂ h₃) h₁ := by
      have hsymm := disjoint_symm hdOuter
      simpa [h23Eq] using hsymm
    have hdParts : disjoint h₂ h₁ ∧ disjoint h₃ h₁ :=
      (disjoint_union_left_iff h₂ h₃ h₁).mp hOuter
    have hd₁₂ : disjoint h₁ h₂ := disjoint_symm hdParts.1
    have hd₁₃ : disjoint h₁ h₃ := disjoint_symm hdParts.2
    have hd₁₂₃ : disjoint (heapUnion h₁ h₂) h₃ :=
      (disjoint_union_left_iff h₁ h₂ h₃).mpr ⟨hd₁₃, hd₂₃⟩
    have hTotal' : heapUnion (heapUnion h₁ h₂) h₃ = h := by
      calc
        heapUnion (heapUnion h₁ h₂) h₃ = heapUnion h₁ (heapUnion h₂ h₃) := heapUnion_assoc h₁ h₂ h₃
        _ = heapUnion h₁ h₂₃ := by rw [h23Eq]
        _ = h := hTotal
    refine ⟨heapUnion h₁ h₂, h₃, hd₁₂₃, hTotal', ?_, hR⟩
    exact ⟨h₁, h₂, hd₁₂, rfl, hP, hQ⟩

@[book_ref "p3-plv-def-seplog"]
theorem emp_sep_iff {Loc : Type u} {Val : Type v} (P : Assertion Loc Val)
    (h : Heap Loc Val) : sep emp P h ↔ P h := by
  constructor
  · rintro ⟨h₁, h₂, _, hEq, hEmp, hP⟩
    subst h₁
    have hh : h₂ = h := by simpa [heapUnion_empty_left] using hEq
    simpa [hh] using hP
  · intro hP
    refine ⟨emptyHeap, h, ?_, ?_, rfl, hP⟩
    · intro l
      exact Or.inl rfl
    · simp [heapUnion_empty_left]

@[book_ref "p3-plv-def-seplog"]
theorem sep_emp_iff {Loc : Type u} {Val : Type v} (P : Assertion Loc Val)
    (h : Heap Loc Val) : sep P emp h ↔ P h := by
  constructor
  · rintro ⟨h₁, h₂, _, hEq, hP, hEmp⟩
    subst h₂
    have hh : h₁ = h := by simpa [heapUnion_empty_right] using hEq
    simpa [hh] using hP
  · intro hP
    refine ⟨h, emptyHeap, ?_, ?_, hP, rfl⟩
    · intro l
      exact Or.inr rfl
    · simp [heapUnion_empty_right]

@[book_ref "p3-plv-def-seplog"]
theorem magic_wand_adjunction {Loc : Type u} {Val : Type v}
    (P Q R : Assertion Loc Val) : entails (sep P Q) R ↔ entails P (wand Q R) := by
  constructor
  · intro hStar h hP frame hd hQ
    exact hStar (heapUnion h frame) ⟨h, frame, hd, rfl, hP, hQ⟩
  · intro hW h hSep
    rcases hSep with ⟨h₁, h₂, hd, hEq, hP, hQ⟩
    subst h
    exact hW h₁ hP h₂ hd hQ

/-- A local action is safe under disjoint extension and admits frame decomposition of runs. -/
@[book_ref "p3-plv-def-local-action"]
structure LocalAction (Loc : Type u) (Val : Type v) where
  safe : Heap Loc Val → Prop
  step : Heap Loc Val → Heap Loc Val → Prop
  safety_mono : ∀ {h frame}, disjoint h frame → safe h → safe (heapUnion h frame)
  frame_decompose : ∀ {h frame output}, disjoint h frame → safe h →
    step (heapUnion h frame) output →
    ∃ coreOutput, disjoint coreOutput frame ∧ step h coreOutput ∧
      output = heapUnion coreOutput frame

def tightTriple {Loc : Type u} {Val : Type v} (action : LocalAction Loc Val)
    (P Q : Assertion Loc Val) : Prop :=
  ∀ h, P h → action.safe h ∧ ∀ h', action.step h h' → Q h'

/-- Soundness of the Frame Rule, including the safety obligation, for local actions. -/
@[book_ref "p3-plv-thm-frame"]
theorem frame_rule_sound {Loc : Type u} {Val : Type v} (action : LocalAction Loc Val)
    (P Q R : Assertion Loc Val) (hTriple : tightTriple action P Q) :
    tightTriple action (sep P R) (sep Q R) := by
  intro h hPre
  rcases hPre with ⟨core, frame, hDisjoint, hTotal, hP, hR⟩
  have hCore := hTriple core hP
  have hSafe := action.safety_mono hDisjoint hCore.1
  refine ⟨hTotal ▸ hSafe, ?_⟩
  intro output hRun
  have hRun' : action.step (heapUnion core frame) output := by
    rw [hTotal]
    exact hRun
  obtain ⟨coreOutput, hDisjointOutput, hCoreRun, hOutput⟩ :=
    action.frame_decompose hDisjoint hCore.1 hRun'
  have hQ : Q coreOutput := hCore.2 coreOutput hCoreRun
  exact ⟨coreOutput, frame, hDisjointOutput, hOutput.symm, hQ, hR⟩

end HeapModel

noncomputable def modalDiamond {S : Type u} [Fintype S] [DecidableEq S]
    (transition : S → S → Prop) (X : Finset S) : Finset S := by
  classical
  exact Finset.univ.filter fun s => ∃ t, transition s t ∧ t ∈ X

@[book_ref "p3-plv-def-mucalc"]
theorem modalDiamond_mono {S : Type u} [Fintype S] [DecidableEq S]
    (transition : S → S → Prop) : Monotone (modalDiamond transition) := by
  classical
  intro X Y hXY s hs
  simp only [modalDiamond, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
  rcases hs with ⟨t, hst, ht⟩
  exact ⟨t, hst, hXY ht⟩

/-- The body of the modal mu-calculus formula `mu X. p or diamond X`. -/
@[book_ref "p3-plv-def-mucalc"]
noncomputable def eventuallyBody {S : Type u} [Fintype S] [DecidableEq S]
    (transition : S → S → Prop) (p X : Finset S) : Finset S :=
  p ∪ modalDiamond transition X

@[book_ref "p3-plv-def-mucalc"]
theorem eventuallyBody_mono {S : Type u} [Fintype S] [DecidableEq S]
    (transition : S → S → Prop) (p : Finset S) :
    Monotone (eventuallyBody transition p) := by
  intro X Y hXY s hs
  simp only [eventuallyBody, Finset.mem_union] at hs ⊢
  rcases hs with hp | hDiamond
  · exact Or.inl hp
  · exact Or.inr (modalDiamond_mono transition hXY hDiamond)

/-- Ascending finite approximants for a monotone powerset transformer. -/
def muApprox {S : Type u} [Fintype S] [DecidableEq S]
    (F : Finset S → Finset S) : Nat → Finset S
  | 0 => ∅
  | n + 1 => F (muApprox F n)

@[simp] theorem muApprox_zero {S : Type u} [Fintype S] [DecidableEq S]
    (F : Finset S → Finset S) : muApprox F 0 = ∅ := rfl

@[simp] theorem muApprox_succ {S : Type u} [Fintype S] [DecidableEq S]
    (F : Finset S → Finset S) (n : Nat) :
    muApprox F (n + 1) = F (muApprox F n) := rfl

theorem muApprox_step {S : Type u} [Fintype S] [DecidableEq S]
    {F : Finset S → Finset S} (hF : Monotone F) (n : Nat) :
    muApprox F n ≤ muApprox F (n + 1) := by
  induction n with
  | zero => simp [muApprox]
  | succ n ih =>
      change F (muApprox F n) ≤ F (muApprox F (n + 1))
      exact hF ih

theorem muApprox_mono {S : Type u} [Fintype S] [DecidableEq S]
    {F : Finset S → Finset S} (hF : Monotone F) : Monotone (muApprox F) := by
  intro i j hij
  induction j with
  | zero =>
      have hi : i = 0 := by omega
      subst i
      exact le_rfl
  | succ j ih =>
      by_cases h : i ≤ j
      · exact le_trans (ih h) (muApprox_step hF j)
      · have hi : i = j + 1 := by omega
        subst i
        exact le_rfl

theorem muApprox_stableAfter {S : Type u} [Fintype S] [DecidableEq S]
    {F : Finset S → Finset S} {k : Nat}
    (hfix : F (muApprox F k) = muApprox F k) (m : Nat) :
    muApprox F (k + m) = muApprox F k := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.add_succ, muApprox_succ, ih, hfix]

theorem muApprox_stable_of_eq {S : Type u} [Fintype S] [DecidableEq S]
    {F : Finset S → Finset S} {k : Nat}
    (heq : muApprox F k = muApprox F (k + 1)) : ∀ m, muApprox F (k + m) = muApprox F k := by
  have hfix : F (muApprox F k) = muApprox F k := by
    simpa [muApprox_succ] using heq.symm
  exact muApprox_stableAfter hfix

theorem muApprox_stabilizes {S : Type u} [Fintype S] [DecidableEq S]
    (F : Finset S → Finset S) (hF : Monotone F) :
    muApprox F (Fintype.card S) = muApprox F (Fintype.card S + 1) := by
  let N := Fintype.card S
  let a := muApprox F
  have hmono : Monotone a := by simpa [a] using muApprox_mono hF
  have strictCard : ∀ {X Y : Finset S}, X ≤ Y → X ≠ Y → X.card < Y.card := by
    intro X Y hXY hne
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hXY, hne⟩
  by_contra hStable
  have hnoEarly : ∀ i, i < N → a i ≠ a (i + 1) := by
    intro i hi heq
    have hstable := muApprox_stable_of_eq (F := F) heq
    have hiN : i ≤ N := Nat.le_of_lt hi
    have hidx : i + (N - i) = N := Nat.add_sub_of_le hiN
    have hidx' : i + (N - i + 1) = N + 1 := by omega
    have hleft : a N = a i := by simpa [a, hidx] using hstable (N - i)
    have hright : a (N + 1) = a i := by simpa [a, hidx'] using hstable (N - i + 1)
    exact hStable (hleft.trans hright.symm)
  have hstrict : ∀ i, i < N → (a i).card < (a (i + 1)).card := by
    intro i hi
    apply strictCard
    · exact hmono (Nat.le_succ i)
    · exact hnoEarly i hi
  have hcount : ∀ i, i ≤ N → i ≤ (a i).card := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        have hstep := hstrict i (by omega)
        omega
  have hfinal : (a N).card < (a (N + 1)).card :=
    strictCard (hmono (Nat.le_succ N)) hStable
  have hupper : (a (N + 1)).card ≤ N := by
    calc
      (a (N + 1)).card ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
      _ = N := by simp [N]
  have hlower := hcount N le_rfl
  omega

/-- Descending finite approximants for a monotone powerset transformer. -/
def nuApprox {S : Type u} [Fintype S] [DecidableEq S]
    (F : Finset S → Finset S) : Nat → Finset S
  | 0 => Finset.univ
  | n + 1 => F (nuApprox F n)

@[simp] theorem nuApprox_zero {S : Type u} [Fintype S] [DecidableEq S]
    (F : Finset S → Finset S) : nuApprox F 0 = Finset.univ := rfl

@[simp] theorem nuApprox_succ {S : Type u} [Fintype S] [DecidableEq S]
    (F : Finset S → Finset S) (n : Nat) :
    nuApprox F (n + 1) = F (nuApprox F n) := rfl

theorem nuApprox_step {S : Type u} [Fintype S] [DecidableEq S]
    {F : Finset S → Finset S} (hF : Monotone F) (n : Nat) :
    nuApprox F (n + 1) ≤ nuApprox F n := by
  induction n with
  | zero => exact Finset.subset_univ _
  | succ n ih =>
      change F (nuApprox F (n + 1)) ≤ F (nuApprox F n)
      exact hF ih

theorem nuApprox_antitone {S : Type u} [Fintype S] [DecidableEq S]
    {F : Finset S → Finset S} (hF : Monotone F) : Antitone (nuApprox F) := by
  intro i j hij
  induction j with
  | zero =>
      have hi : i = 0 := by omega
      subst i
      exact le_rfl
  | succ j ih =>
      by_cases h : i ≤ j
      · exact le_trans (nuApprox_step hF j) (ih h)
      · have hi : i = j + 1 := by omega
        subst i
        exact le_rfl

theorem nuApprox_stableAfter {S : Type u} [Fintype S] [DecidableEq S]
    {F : Finset S → Finset S} {k : Nat}
    (hfix : F (nuApprox F k) = nuApprox F k) (m : Nat) :
    nuApprox F (k + m) = nuApprox F k := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.add_succ, nuApprox_succ, ih, hfix]

theorem nuApprox_stable_of_eq {S : Type u} [Fintype S] [DecidableEq S]
    {F : Finset S → Finset S} {k : Nat}
    (heq : nuApprox F k = nuApprox F (k + 1)) : ∀ m, nuApprox F (k + m) = nuApprox F k := by
  have hfix : F (nuApprox F k) = nuApprox F k := by
    simpa [nuApprox_succ] using heq.symm
  exact nuApprox_stableAfter hfix

theorem nuApprox_stabilizes {S : Type u} [Fintype S] [DecidableEq S]
    (F : Finset S → Finset S) (hF : Monotone F) :
    nuApprox F (Fintype.card S) = nuApprox F (Fintype.card S + 1) := by
  let N := Fintype.card S
  let a := nuApprox F
  have hanti : Antitone a := by simpa [a] using nuApprox_antitone hF
  have strictCard : ∀ {X Y : Finset S}, X ≤ Y → X ≠ Y → X.card < Y.card := by
    intro X Y hXY hne
    apply Finset.card_lt_card
    exact Finset.ssubset_iff_subset_ne.mpr ⟨hXY, hne⟩
  by_contra hStable
  have hnoEarly : ∀ i, i < N → a i ≠ a (i + 1) := by
    intro i hi heq
    have hstable := nuApprox_stable_of_eq (F := F) heq
    have hiN : i ≤ N := Nat.le_of_lt hi
    have hidx : i + (N - i) = N := Nat.add_sub_of_le hiN
    have hidx' : i + (N - i + 1) = N + 1 := by omega
    have hleft : a N = a i := by simpa [a, hidx] using hstable (N - i)
    have hright : a (N + 1) = a i := by simpa [a, hidx'] using hstable (N - i + 1)
    exact hStable (hleft.trans hright.symm)
  have hstrict : ∀ i, i < N → (a (i + 1)).card < (a i).card := by
    intro i hi
    apply strictCard
    · exact hanti (Nat.le_succ i)
    · intro heq
      exact hnoEarly i hi heq.symm
  have hcount : ∀ i, i ≤ N → i + (a i).card ≤ N := by
    intro i
    induction i with
    | zero => intro _; simp [a, N, nuApprox]
    | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        have hdrop := hstrict i (by omega)
        omega
  have hfinal : (a (N + 1)).card < (a N).card := by
    apply strictCard
    · exact hanti (Nat.le_succ N)
    · intro heq
      exact hStable heq.symm
  have hcountN := hcount N le_rfl
  omega

theorem muApprox_le_prefixed {S : Type u} [Fintype S] [DecidableEq S]
    (F : Finset S → Finset S) (hF : Monotone F) {Y : Finset S}
    (hY : F Y ≤ Y) : ∀ n, muApprox F n ≤ Y := by
  intro n
  induction n with
  | zero => exact Finset.empty_subset _
  | succ n ih =>
      rw [muApprox_succ]
      exact le_trans (hF ih) hY

theorem nuApprox_postfixed_le {S : Type u} [Fintype S] [DecidableEq S]
    (F : Finset S → Finset S) (hF : Monotone F) {Y : Finset S}
    (hY : Y ≤ F Y) : ∀ n, Y ≤ nuApprox F n := by
  intro n
  induction n with
  | zero => exact Finset.subset_univ _
  | succ n ih =>
      rw [nuApprox_succ]
      exact le_trans hY (hF ih)

/-- On a finite state space, mu/nu iteration stabilizes by |S| and gives the
    least pre-fixed and greatest post-fixed points (hence the least/greatest
    fixed points used by modal mu-calculus). -/
@[book_ref "p3-plv-thm-mu-conv"]
theorem finiteState_fixedPoint_convergence {S : Type u} [Fintype S] [DecidableEq S]
    (F : Finset S → Finset S) (hF : Monotone F) :
    (F (muApprox F (Fintype.card S)) = muApprox F (Fintype.card S) ∧
      ∀ Y, F Y ≤ Y → muApprox F (Fintype.card S) ≤ Y) ∧
    (F (nuApprox F (Fintype.card S)) = nuApprox F (Fintype.card S) ∧
      ∀ Y, Y ≤ F Y → Y ≤ nuApprox F (Fintype.card S)) := by
  have hMu := muApprox_stabilizes F hF
  have hNu := nuApprox_stabilizes F hF
  constructor
  · constructor
    · simpa [muApprox_succ] using hMu.symm
    · intro Y hY
      exact muApprox_le_prefixed F hF hY (Fintype.card S)
  · constructor
    · simpa [nuApprox_succ] using hNu.symm
    · intro Y hY
      exact nuApprox_postfixed_le F hF hY (Fintype.card S)

end LogicAndComputation.PLSemanticsVerification
module

public meta import WebMeta
public import Mathlib.ModelTheory.Syntax

@[expose]
public section

universe u v

namespace LogicAndComputation.FirstOrderNegativeTranslation

open FirstOrder
open FirstOrder.Language

/-- First-order formulas whose in-scope variables are `Fin n`; quantifiers add a binder at index zero. -/
inductive Formula (L : FirstOrder.Language.{u, v}) : ℕ → Type max u v where
  | bot {n} : Formula L n
  | rel {n k} (R : L.Relations k) (terms : Fin k → L.Term (Fin n)) : Formula L n
  | equal {n} (left right : L.Term (Fin n)) : Formula L n
  | conj {n} (left right : Formula L n) : Formula L n
  | disj {n} (left right : Formula L n) : Formula L n
  | imp {n} (left right : Formula L n) : Formula L n
  | all {n} (body : Formula L (n + 1)) : Formula L n
  | ex {n} (body : Formula L (n + 1)) : Formula L n

namespace Formula

variable {L : FirstOrder.Language.{u, v}}

/-- A parallel substitution from the `n` free variables to terms over `Fin m`. -/
abbrev Subst (n m : ℕ) := Fin n → L.Term (Fin m)

/-- Lift a substitution under a binder: variable zero stays bound and old variables shift. -/
def liftSubst {n m : ℕ} (σ : Subst (L := L) n m) : Subst (L := L) (n + 1) (m + 1) :=
  Fin.cases (.var (0 : Fin (m + 1))) (fun i => (σ i).relabel Fin.succ)

/-- Capture-avoiding parallel substitution on the custom formula syntax. -/
def subst {n m : ℕ} (σ : Subst (L := L) n m) : Formula L n → Formula L m
  | .bot => .bot
  | .rel R terms => .rel R (fun i => (terms i).subst σ)
  | .equal left right => .equal (left.subst σ) (right.subst σ)
  | .conj left right => .conj (subst σ left) (subst σ right)
  | .disj left right => .disj (subst σ left) (subst σ right)
  | .imp left right => .imp (subst σ left) (subst σ right)
  | .all body => .all (subst (liftSubst σ) body)
  | .ex body => .ex (subst (liftSubst σ) body)

/-- Weaken all existing free variables beneath one additional binder. -/
def weaken {n : ℕ} (φ : Formula L n) : Formula L (n + 1) :=
  subst (fun i => .var (Fin.succ i)) φ

/-- Substitute a term for the newly introduced variable, leaving older variables unchanged. -/
def singleSubst {n : ℕ} (t : L.Term (Fin n)) : Subst (L := L) (n + 1) n :=
  Fin.cases t (fun i => .var i)

def instantiate {n : ℕ} (body : Formula L (n + 1)) (t : L.Term (Fin n)) : Formula L n :=
  subst (singleSubst t) body

def weakenContext {n : ℕ} (Γ : Set (Formula L n)) : Set (Formula L (n + 1)) :=
  weaken '' Γ

/-- Negation and double negation in the primitive implication/false fragment. -/
def neg {n : ℕ} (φ : Formula L n) : Formula L n := .imp φ .bot

def nn {n : ℕ} (φ : Formula L n) : Formula L n := neg (neg φ)

/-- The Gödel–Gentzen translation, with disjunction and existence double-negated. -/
def gg {n : ℕ} : Formula L n → Formula L n
  | .bot => .bot
  | .rel R terms => nn (.rel R terms)
  | .equal left right => nn (.equal left right)
  | .conj left right => .conj (gg left) (gg right)
  | .disj left right => nn (.disj (gg left) (gg right))
  | .imp left right => .imp (gg left) (gg right)
  | .all body => .all (gg body)
  | .ex body => nn (.ex (gg body))

theorem gg_subst {n : ℕ} : ∀ {m : ℕ} (σ : Subst (L := L) n m) (φ : Formula L n),
    gg (subst σ φ) = subst σ (gg φ) := by
  intro m σ φ
  induction φ generalizing m with
  | bot => rfl
  | rel R terms => rfl
  | equal left right => rfl
  | conj left right ihLeft ihRight =>
      simp [gg, subst, ihLeft σ, ihRight σ]
  | disj left right ihLeft ihRight =>
      simp [gg, subst, neg, nn, ihLeft σ, ihRight σ]
  | imp left right ihLeft ihRight =>
      simp [gg, subst, ihLeft σ, ihRight σ]
  | all body ih =>
      simpa [gg, subst] using congrArg Formula.all (ih (liftSubst σ))
  | ex body ih =>
      simp [gg, subst, neg, nn, ih (liftSubst σ)]

theorem gg_weaken {n : ℕ} (φ : Formula L n) : gg (weaken φ) = weaken (gg φ) := by
  exact gg_subst (fun i => .var (Fin.succ i)) φ

theorem gg_instantiate {n : ℕ} (body : Formula L (n + 1)) (t : L.Term (Fin n)) :
    gg (instantiate body t) = instantiate (gg body) t :=
  gg_subst (singleSubst t) body

end Formula

inductive Mode where
  | intuitionistic
  | classical
  deriving DecidableEq

/-- A natural-deduction relation; only the classical mode has a DNE rule. -/
inductive Derives : Mode → {n : ℕ} → Set (Formula L n) → Formula L n → Prop where
  | hyp {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} {φ : Formula L n} :
      φ ∈ Γ → Derives mode Γ φ
  | weaken {mode : Mode} {n : ℕ} {Γ Δ : Set (Formula L n)} {φ : Formula L n} :
      Γ ⊆ Δ → Derives mode Γ φ → Derives mode Δ φ
  | botElim {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} {φ : Formula L n} :
      Derives mode Γ .bot → Derives mode Γ φ
  | conjIntro {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} {φ ψ : Formula L n} :
      Derives mode Γ φ → Derives mode Γ ψ → Derives mode Γ (.conj φ ψ)
  | conjLeft {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} {φ ψ : Formula L n} :
      Derives mode Γ (.conj φ ψ) → Derives mode Γ φ
  | conjRight {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} {φ ψ : Formula L n} :
      Derives mode Γ (.conj φ ψ) → Derives mode Γ ψ
  | disjLeft {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} {φ ψ : Formula L n} :
      Derives mode Γ φ → Derives mode Γ (.disj φ ψ)
  | disjRight {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} {φ ψ : Formula L n} :
      Derives mode Γ ψ → Derives mode Γ (.disj φ ψ)
  | disjElim {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} {φ ψ χ : Formula L n} :
      Derives mode Γ (.disj φ ψ) →
      Derives mode (insert φ Γ) χ →
      Derives mode (insert ψ Γ) χ →
      Derives mode Γ χ
  | impIntro {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} {φ ψ : Formula L n} :
      Derives mode (insert φ Γ) ψ → Derives mode Γ (.imp φ ψ)
  | impElim {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} {φ ψ : Formula L n} :
      Derives mode Γ (.imp φ ψ) → Derives mode Γ φ → Derives mode Γ ψ
  | allIntro {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} {body : Formula L (n + 1)} :
      Derives mode (Formula.weakenContext Γ) body → Derives mode Γ (.all body)
  | allElim {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} {body : Formula L (n + 1)}
      {t : L.Term (Fin n)} :
      Derives mode Γ (.all body) → Derives mode Γ (Formula.instantiate body t)
  | exIntro {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} {body : Formula L (n + 1)}
      {t : L.Term (Fin n)} :
      Derives mode Γ (Formula.instantiate body t) → Derives mode Γ (.ex body)
  | exElim {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} {body : Formula L (n + 1)}
      {goal : Formula L n} :
      Derives mode Γ (.ex body) →
      Derives mode (insert body (Formula.weakenContext Γ)) (Formula.weaken goal) →
      Derives mode Γ goal
  | eqRefl {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} {t : L.Term (Fin n)} :
      Derives mode Γ (.equal t t)
  | eqElim {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} {body : Formula L (n + 1)}
      {s t : L.Term (Fin n)} :
      Derives mode Γ (.equal s t) →
      Derives mode Γ (Formula.instantiate body s) →
      Derives mode Γ (Formula.instantiate body t)
  | dne {n : ℕ} {Γ : Set (Formula L n)} {φ : Formula L n} :
      Derives .classical Γ (Formula.nn φ) → Derives .classical Γ φ

namespace Derives

theorem weakening {mode : Mode} {n : ℕ} {Γ Δ : Set (Formula L n)} {φ : Formula L n}
    (hΓΔ : Γ ⊆ Δ) (h : Derives mode Γ φ) : Derives mode Δ φ :=
  Derives.weaken hΓΔ h

theorem hypInsert {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} (φ : Formula L n) :
    Derives mode (insert φ Γ) φ :=
  Derives.hyp (by simp)

theorem impIdentity {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} (φ : Formula L n) :
    Derives mode Γ (.imp φ φ) :=
  Derives.impIntro (hypInsert φ)

theorem notIntro {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} {φ : Formula L n}
    (h : Derives mode (insert φ Γ) .bot) : Derives mode Γ (Formula.neg φ) :=
  Derives.impIntro h

theorem notElim {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} {φ : Formula L n}
    (hn : Derives mode Γ (Formula.neg φ)) (h : Derives mode Γ φ) : Derives mode Γ .bot :=
  Derives.impElim hn h

theorem nnIntro {mode : Mode} {n : ℕ} {Γ : Set (Formula L n)} {φ : Formula L n}
    (h : Derives mode Γ φ) : Derives mode Γ (Formula.nn φ) := by
  apply Derives.impIntro
  have hφ : Derives mode (insert (Formula.neg φ) Γ) φ :=
    Derives.weakening (by intro ψ hψ; simp [hψ]) h
  exact Derives.impElim (hypInsert (Formula.neg φ)) hφ

theorem useStable {n : ℕ} {Γ : Set (Formula L n)} {φ : Formula L n}
    (h : Derives .intuitionistic Γ (Formula.nn φ))
    (stable : Derives .intuitionistic Γ (.imp (Formula.nn φ) φ)) :
    Derives .intuitionistic Γ φ :=
  Derives.impElim stable h

end Derives

theorem ggImageInsert {n : ℕ} (Γ : Set (Formula L n)) (φ : Formula L n) :
    Formula.gg '' insert φ Γ = insert (Formula.gg φ) (Formula.gg '' Γ) := by
  ext ψ
  simp [Set.mem_image]

theorem ggImageWeakenContext {n : ℕ} (Γ : Set (Formula L n)) :
    Formula.gg '' Formula.weakenContext Γ = Formula.weakenContext (Formula.gg '' Γ) := by
  ext ψ
  simp [Formula.weakenContext, Set.mem_image, Formula.gg_weaken]

variable {L : FirstOrder.Language.{u, v}}

theorem termSubstLiftSingle {n : ℕ} (t : L.Term (Fin (n + 1))) :
    Term.subst (Term.subst t (Formula.liftSubst (fun i => .var (Fin.succ i))))
      (Formula.singleSubst (.var (0 : Fin (n + 1)))) = t := by
  induction t with
  | var i =>
      cases i using Fin.cases <;> simp [Formula.liftSubst, Formula.singleSubst]
  | func f terms ih =>
      simp only [Term.subst]
      congr 1
      funext i
      exact ih i

theorem termSubstComp {α β γ : Type*} (t : L.Term α)
    (σ : α → L.Term β) (τ : β → L.Term γ) :
    Term.subst (Term.subst t σ) τ = Term.subst t (fun i => Term.subst (σ i) τ) := by
  induction t with
  | var i => rfl
  | func f terms ih =>
      simp only [Term.subst]
      congr 1
      funext i
      exact ih i

theorem termSubstRelabelDomain {α β γ : Type*} (t : L.Term α) (f : α → β)
    (τ : β → L.Term γ) :
    Term.subst (t.relabel f) τ = Term.subst t (fun i => τ (f i)) := by
  induction t with
  | var i => rfl
  | func g terms ih =>
      simp only [Term.relabel, Term.subst]
      congr 1
      funext i
      exact ih i

theorem termSubstRelabelCodomain {α β γ : Type*} (t : L.Term α)
    (σ : α → L.Term β) (f : β → γ) :
    (Term.subst t σ).relabel f = Term.subst t (fun i => (σ i).relabel f) := by
  induction t with
  | var i => rfl
  | func g terms ih =>
      simp only [Term.subst, Term.relabel]
      congr 1
      funext i
      exact ih i

theorem liftSubstComp {n m k : ℕ} (σ : Formula.Subst (L := L) n m)
    (τ : Formula.Subst (L := L) m k) :
    Formula.liftSubst (fun i => Term.subst (σ i) τ) =
      fun i => Term.subst (Formula.liftSubst σ i) (Formula.liftSubst τ) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
      simp only [Formula.liftSubst, Fin.cases_succ]
      rw [termSubstRelabelDomain]
      simp only [Formula.liftSubst, Fin.cases_succ]
      exact termSubstRelabelCodomain (σ i) τ Fin.succ

theorem formulaSubstComp {n m k : ℕ} (σ : Formula.Subst (L := L) n m)
    (τ : Formula.Subst (L := L) m k) (φ : Formula L n) :
    Formula.subst τ (Formula.subst σ φ) =
      Formula.subst (fun i => Term.subst (σ i) τ) φ := by
  induction φ generalizing m k τ with
  | bot => rfl
  | rel R terms =>
      simp [Formula.subst, termSubstComp]
  | equal left right =>
      simp [Formula.subst, termSubstComp]
  | conj left right ihLeft ihRight =>
      simp [Formula.subst, ihLeft σ τ, ihRight σ τ]
  | disj left right ihLeft ihRight =>
      simp [Formula.subst, ihLeft σ τ, ihRight σ τ]
  | imp left right ihLeft ihRight =>
      simp [Formula.subst, ihLeft σ τ, ihRight σ τ]
  | all body ih =>
      simp only [Formula.subst]
      congr 1
      rw [ih (Formula.liftSubst σ) (Formula.liftSubst τ)]
      rw [liftSubstComp σ τ]
  | ex body ih =>
      simp only [Formula.subst]
      congr 1
      rw [ih (Formula.liftSubst σ) (Formula.liftSubst τ)]
      rw [liftSubstComp σ τ]

theorem termSubstId {α : Type*} (t : L.Term α) :
    Term.subst t (fun i => .var i) = t := by
  induction t with
  | var i => rfl
  | func f terms ih =>
      simp only [Term.subst]
      congr 1
      funext i
      exact ih i

theorem liftSubstId {n : ℕ} :
    Formula.liftSubst (fun i => .var i : Formula.Subst (L := L) n n) =
      (fun i => .var i) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem formulaSubstId {n : ℕ} (φ : Formula L n) :
    Formula.subst (fun i => .var i) φ = φ := by
  induction φ with
  | bot => rfl
  | rel R terms =>
      simp only [Formula.subst]
      congr 1
      funext i
      exact termSubstId (terms i)
  | equal left right =>
      simp only [Formula.subst]
      congr 1 <;> exact termSubstId _
  | conj left right ihLeft ihRight => simp [Formula.subst, ihLeft, ihRight]
  | disj left right ihLeft ihRight => simp [Formula.subst, ihLeft, ihRight]
  | imp left right ihLeft ihRight => simp [Formula.subst, ihLeft, ihRight]
  | all body ih =>
      simp only [Formula.subst]
      congr 1
      rw [liftSubstId]
      exact ih
  | ex body ih =>
      simp only [Formula.subst]
      congr 1
      rw [liftSubstId]
      exact ih

theorem instantiateWeaken {n : ℕ} (φ : Formula L (n + 1)) :
    Formula.instantiate
      (Formula.subst (Formula.liftSubst (fun i => .var (Fin.succ i))) φ)
      (.var (0 : Fin (n + 1))) = φ := by
  rw [Formula.instantiate, formulaSubstComp]
  have hcomp :
      (fun i : Fin (n + 1) => Term.subst
        (Formula.liftSubst (L := L)
          (fun j : Fin n => (Term.var (Fin.succ j) : L.Term (Fin (n + 1)))) i)
        (Formula.singleSubst (L := L) (Term.var (0 : Fin (n + 1))))) =
      (fun i => (Term.var i : L.Term (Fin (n + 1)))) := by
    funext i
    exact termSubstLiftSingle (.var i)
  rw [hcomp, formulaSubstId]

theorem nnAllElim {n : ℕ} {Γ : Set (Formula L n)} {body : Formula L (n + 1)}
    {t : L.Term (Fin n)}
    (h : Derives .intuitionistic Γ (Formula.nn (.all body))) :
    Derives .intuitionistic Γ (Formula.nn (Formula.instantiate body t)) := by
  apply Derives.impIntro
  have hNN : Derives .intuitionistic
      (insert (Formula.neg (Formula.instantiate body t)) Γ) (Formula.nn (.all body)) :=
    Derives.weakening (by intro χ hχ; simp [hχ, Formula.neg]) h
  have hNotAll : Derives .intuitionistic
      (insert (Formula.neg (Formula.instantiate body t)) Γ) (Formula.neg (.all body)) := by
    apply Derives.impIntro
    have hAll : Derives .intuitionistic
        (insert (.all body) (insert (Formula.neg (Formula.instantiate body t)) Γ)) (.all body) :=
      Derives.hyp (by simp)
    have hInst : Derives .intuitionistic
        (insert (.all body) (insert (Formula.neg (Formula.instantiate body t)) Γ))
        (Formula.instantiate body t) := Derives.allElim hAll
    have hNegInst : Derives .intuitionistic
        (insert (.all body) (insert (Formula.neg (Formula.instantiate body t)) Γ))
        (Formula.neg (Formula.instantiate body t)) := Derives.hyp (by simp [Formula.neg])
    exact Derives.notElim hNegInst hInst
  exact Derives.notElim hNN hNotAll


theorem botStable {n : ℕ} {Γ : Set (Formula L n)} :
    Derives .intuitionistic Γ (.imp (Formula.nn .bot) .bot) := by
  apply Derives.impIntro
  have hNN : Derives .intuitionistic (insert (Formula.nn .bot) Γ) (Formula.nn .bot) :=
    Derives.hyp (by simp [Formula.nn, Formula.neg])
  exact Derives.impElim hNN (Derives.impIdentity .bot)

theorem nnStable {n : ℕ} {Γ : Set (Formula L n)} {φ : Formula L n} :
    Derives .intuitionistic Γ (.imp (Formula.nn (Formula.nn φ)) (Formula.nn φ)) := by
  apply Derives.impIntro
  apply Derives.impIntro
  have hNN : Derives .intuitionistic
      (insert (Formula.neg φ) (insert (Formula.nn (Formula.nn φ)) Γ))
      (Formula.nn (Formula.nn φ)) := Derives.hyp (by simp [Formula.nn, Formula.neg])
  have hNotNN : Derives .intuitionistic
      (insert (Formula.neg φ) (insert (Formula.nn (Formula.nn φ)) Γ))
      (Formula.neg (Formula.nn φ)) := by
    apply Derives.impIntro
    have hNNφ : Derives .intuitionistic
        (insert (Formula.nn φ) (insert (Formula.neg φ) (insert (Formula.nn (Formula.nn φ)) Γ)))
        (Formula.nn φ) := Derives.hyp (by simp [Formula.nn, Formula.neg])
    have hNegφ : Derives .intuitionistic
        (insert (Formula.nn φ) (insert (Formula.neg φ) (insert (Formula.nn (Formula.nn φ)) Γ)))
        (Formula.neg φ) := Derives.hyp (by simp [Formula.nn, Formula.neg])
    exact Derives.notElim hNNφ hNegφ
  exact Derives.notElim hNN hNotNN

theorem nnConjLeft {n : ℕ} {Γ : Set (Formula L n)} {φ ψ : Formula L n}
    (h : Derives .intuitionistic Γ (Formula.nn (.conj φ ψ))) :
    Derives .intuitionistic Γ (Formula.nn φ) := by
  apply Derives.impIntro
  have hNN : Derives .intuitionistic (insert (Formula.neg φ) Γ)
      (Formula.nn (.conj φ ψ)) := Derives.weakening (by intro χ hχ; simp [hχ, Formula.neg]) h
  have hNotAnd : Derives .intuitionistic (insert (Formula.neg φ) Γ)
      (Formula.neg (.conj φ ψ)) := by
    apply Derives.impIntro
    have hNegφ : Derives .intuitionistic
        (insert (.conj φ ψ) (insert (Formula.neg φ) Γ)) (Formula.neg φ) :=
      Derives.hyp (by simp [Formula.neg])
    have hAnd : Derives .intuitionistic
        (insert (.conj φ ψ) (insert (Formula.neg φ) Γ)) (.conj φ ψ) :=
      Derives.hyp (by simp)
    exact Derives.notElim hNegφ (Derives.conjLeft hAnd)
  exact Derives.notElim hNN hNotAnd

theorem nnConjRight {n : ℕ} {Γ : Set (Formula L n)} {φ ψ : Formula L n}
    (h : Derives .intuitionistic Γ (Formula.nn (.conj φ ψ))) :
    Derives .intuitionistic Γ (Formula.nn ψ) := by
  apply Derives.impIntro
  have hNN : Derives .intuitionistic (insert (Formula.neg ψ) Γ)
      (Formula.nn (.conj φ ψ)) := Derives.weakening (by intro χ hχ; simp [hχ, Formula.neg]) h
  have hNotAnd : Derives .intuitionistic (insert (Formula.neg ψ) Γ)
      (Formula.neg (.conj φ ψ)) := by
    apply Derives.impIntro
    have hNegψ : Derives .intuitionistic
        (insert (.conj φ ψ) (insert (Formula.neg ψ) Γ)) (Formula.neg ψ) :=
      Derives.hyp (by simp [Formula.neg])
    have hAnd : Derives .intuitionistic
        (insert (.conj φ ψ) (insert (Formula.neg ψ) Γ)) (.conj φ ψ) :=
      Derives.hyp (by simp)
    exact Derives.notElim hNegψ (Derives.conjRight hAnd)
  exact Derives.notElim hNN hNotAnd

theorem nnImpRight {n : ℕ} {Γ : Set (Formula L n)} {φ ψ : Formula L n}
    (h : Derives .intuitionistic Γ (Formula.nn (.imp φ ψ)))
    (hφ : Derives .intuitionistic Γ φ) :
    Derives .intuitionistic Γ (Formula.nn ψ) := by
  apply Derives.impIntro
  have hNN : Derives .intuitionistic (insert (Formula.neg ψ) Γ)
      (Formula.nn (.imp φ ψ)) := Derives.weakening (by intro χ hχ; simp [hχ, Formula.neg]) h
  have hNotImp : Derives .intuitionistic (insert (Formula.neg ψ) Γ)
      (Formula.neg (.imp φ ψ)) := by
    apply Derives.impIntro
    have hImp : Derives .intuitionistic
        (insert (.imp φ ψ) (insert (Formula.neg ψ) Γ)) (.imp φ ψ) :=
      Derives.hyp (by simp [Formula.neg])
    have hφ' : Derives .intuitionistic
        (insert (.imp φ ψ) (insert (Formula.neg ψ) Γ)) φ :=
      Derives.weakening (by intro χ hχ; simp [hχ, Formula.neg]) hφ
    have hNegψ : Derives .intuitionistic
        (insert (.imp φ ψ) (insert (Formula.neg ψ) Γ)) (Formula.neg ψ) :=
      Derives.hyp (by simp [Formula.neg])
    exact Derives.notElim hNegψ (Derives.impElim hImp hφ')
  exact Derives.notElim hNN hNotImp

theorem ggStable {n : ℕ} (φ : Formula L n) :
    ∀ Γ : Set (Formula L n),
      Derives .intuitionistic Γ (.imp (Formula.nn (Formula.gg φ)) (Formula.gg φ)) := by
  induction φ with
  | bot =>
      intro Γ
      exact botStable
  | rel R terms =>
      intro Γ
      exact nnStable
  | equal left right =>
      intro Γ
      exact nnStable
  | conj left right ihLeft ihRight =>
      intro Γ
      apply Derives.impIntro
      have hNN : Derives .intuitionistic
          (insert (Formula.nn (.conj (Formula.gg left) (Formula.gg right))) Γ)
          (Formula.nn (.conj (Formula.gg left) (Formula.gg right))) :=
        Derives.hyp (by simp [Formula.nn, Formula.neg])
      apply Derives.conjIntro
      · exact Derives.impElim (ihLeft (insert (Formula.nn (.conj (Formula.gg left) (Formula.gg right))) Γ))
          (nnConjLeft hNN)
      · exact Derives.impElim (ihRight (insert (Formula.nn (.conj (Formula.gg left) (Formula.gg right))) Γ))
          (nnConjRight hNN)
  | disj left right ihLeft ihRight =>
      intro Γ
      exact nnStable
  | imp left right ihLeft ihRight =>
      intro Γ
      apply Derives.impIntro
      have hNN : Derives .intuitionistic
          (insert (Formula.nn (.imp (Formula.gg left) (Formula.gg right))) Γ)
          (Formula.nn (.imp (Formula.gg left) (Formula.gg right))) :=
        Derives.hyp (by simp [Formula.nn, Formula.neg])
      apply Derives.impIntro
      have hLeft : Derives .intuitionistic
          (insert (Formula.gg left)
            (insert (Formula.nn (.imp (Formula.gg left) (Formula.gg right))) Γ))
          (Formula.gg left) := Derives.hyp (by simp)
      have hNNLeft : Derives .intuitionistic
          (insert (Formula.gg left)
            (insert (Formula.nn (.imp (Formula.gg left) (Formula.gg right))) Γ))
          (Formula.nn (.imp (Formula.gg left) (Formula.gg right))) :=
        Derives.weakening (by
          intro χ hχ
          simp only [Set.mem_insert_iff]
          exact Or.inr hχ) hNN
      exact Derives.impElim
        (ihRight (insert (Formula.gg left)
          (insert (Formula.nn (.imp (Formula.gg left) (Formula.gg right))) Γ)))
        (nnImpRight hNNLeft hLeft)
  | all body ih =>
      intro Γ
      apply Derives.impIntro
      apply Derives.allIntro
      let H := Formula.nn (.all (Formula.gg body))
      let Δ := Formula.weakenContext (insert H Γ)
      have hH : Derives .intuitionistic Δ (Formula.weaken H) :=
        Derives.hyp (by exact ⟨H, by simp, rfl⟩)
      have hAllNN : Derives .intuitionistic Δ
          (Formula.nn (.all (Formula.subst
            (Formula.liftSubst (fun i => .var (Fin.succ i))) (Formula.gg body)))) := by
        simpa [H, Formula.weaken, Formula.subst, Formula.nn, Formula.neg] using hH
      have hBodyNN : Derives .intuitionistic Δ (Formula.nn (Formula.gg body)) := by
        have h := nnAllElim (t := (.var 0)) hAllNN
        simpa only [instantiateWeaken] using h
      exact Derives.impElim (ih Δ) hBodyNN
  | ex body ih =>
      intro Γ
      exact nnStable

theorem insertSubsetInsert {α : Type*} {Γ Δ : Set α} (φ : α) (h : Γ ⊆ Δ) :
    insert φ Γ ⊆ insert φ Δ := by
  intro ψ hψ
  simp only [Set.mem_insert_iff] at hψ ⊢
  rcases hψ with hEq | hψ
  · exact Or.inl hEq
  · exact Or.inr (h hψ)

theorem weakenContextInsert {n : ℕ} (Γ : Set (Formula L n)) (φ : Formula L n) :
    Formula.weakenContext (insert φ Γ) =
      insert (Formula.weaken φ) (Formula.weakenContext Γ) := by
  ext ψ
  simp [Formula.weakenContext, Set.mem_image]

theorem nnDisjElimStable {n : ℕ} {Γ : Set (Formula L n)}
    {φ ψ χ : Formula L n}
    (hDisjNN : Derives .intuitionistic Γ (Formula.nn (.disj φ ψ)))
    (hLeft : Derives .intuitionistic (insert φ Γ) χ)
    (hRight : Derives .intuitionistic (insert ψ Γ) χ)
    (hStable : Derives .intuitionistic Γ (.imp (Formula.nn χ) χ)) :
    Derives .intuitionistic Γ χ := by
  let E := insert (Formula.neg χ) Γ
  have hDisjNN' : Derives .intuitionistic E (Formula.nn (.disj φ ψ)) :=
    Derives.weakening (by
      intro θ hθ
      change θ = Formula.neg χ ∨ θ ∈ Γ
      exact Or.inr hθ) hDisjNN
  have hNotDisj : Derives .intuitionistic E (Formula.neg (.disj φ ψ)) := by
    apply Derives.notIntro
    let Δ := insert (.disj φ ψ) E
    have hDisj : Derives .intuitionistic Δ (.disj φ ψ) := Derives.hyp (by simp [Δ, E, Formula.neg])
    have hΓΔ : Γ ⊆ insert (.disj φ ψ) E := by
      intro θ hθ
      change θ = .disj φ ψ ∨ θ ∈ E
      exact Or.inr (by change θ = Formula.neg χ ∨ θ ∈ Γ; exact Or.inr hθ)
    have hLeftResult : Derives .intuitionistic (insert φ Δ) χ :=
      Derives.weakening (insertSubsetInsert φ hΓΔ) hLeft
    have hNegχLeft : Derives .intuitionistic (insert φ Δ) (Formula.neg χ) :=
      Derives.hyp (by simp [Δ, E, Formula.neg])
    have hLeft' : Derives .intuitionistic (insert φ Δ) .bot :=
      Derives.notElim hNegχLeft hLeftResult
    have hRightResult : Derives .intuitionistic (insert ψ Δ) χ :=
      Derives.weakening (insertSubsetInsert ψ hΓΔ) hRight
    have hNegχRight : Derives .intuitionistic (insert ψ Δ) (Formula.neg χ) :=
      Derives.hyp (by simp [Δ, E, Formula.neg])
    have hRight' : Derives .intuitionistic (insert ψ Δ) .bot :=
      Derives.notElim hNegχRight hRightResult
    exact Derives.disjElim hDisj hLeft' hRight'
  have hNNχ : Derives .intuitionistic Γ (Formula.nn χ) :=
    Derives.notIntro (Derives.notElim hDisjNN' hNotDisj)
  exact Derives.impElim hStable hNNχ

theorem nnExElimStable {n : ℕ} {Γ : Set (Formula L n)}
    {body : Formula L (n + 1)} {χ : Formula L n}
    (hExNN : Derives .intuitionistic Γ (Formula.nn (.ex body)))
    (hBranch : Derives .intuitionistic
      (insert body (Formula.weakenContext Γ)) (Formula.weaken χ))
    (hStable : Derives .intuitionistic Γ (.imp (Formula.nn χ) χ)) :
    Derives .intuitionistic Γ χ := by
  let E := insert (Formula.neg χ) Γ
  have hExNN' : Derives .intuitionistic E (Formula.nn (.ex body)) :=
    Derives.weakening (by
      intro θ hθ
      change θ = Formula.neg χ ∨ θ ∈ Γ
      exact Or.inr hθ) hExNN
  have hNotEx : Derives .intuitionistic E (Formula.neg (.ex body)) := by
    apply Derives.notIntro
    let D := insert (.ex body) E
    have hEx : Derives .intuitionistic D (.ex body) := Derives.hyp (by simp [D, E])
    have hΓD : Γ ⊆ D := by
      intro θ hθ
      change θ = .ex body ∨ θ ∈ E
      exact Or.inr (by change θ = Formula.neg χ ∨ θ ∈ Γ; exact Or.inr hθ)
    have hWeakCtx : Formula.weakenContext Γ ⊆ Formula.weakenContext D := by
      intro θ hθ
      rcases hθ with ⟨φ, hφ, hEq⟩
      exact ⟨φ, hΓD hφ, hEq⟩
    have hBranchIncl : insert body (Formula.weakenContext Γ) ⊆
        insert body (Formula.weakenContext D) := insertSubsetInsert body hWeakCtx
    have hBranch' : Derives .intuitionistic
        (insert body (Formula.weakenContext D)) (Formula.weaken χ) :=
      Derives.weakening hBranchIncl hBranch
    have hNegW : Derives .intuitionistic (Formula.weakenContext D)
        (Formula.weaken (Formula.neg χ)) :=
      Derives.hyp (by exact ⟨Formula.neg χ, by simp [D, E], rfl⟩)
    have hNegW' : Derives .intuitionistic (Formula.weakenContext D)
        (Formula.neg (Formula.weaken χ)) := by
      simpa [Formula.weaken, Formula.subst, Formula.neg] using hNegW
    have hNegBranch : Derives .intuitionistic
        (insert body (Formula.weakenContext D)) (Formula.neg (Formula.weaken χ)) :=
      Derives.weakening (by
        intro θ hθ
        change θ = body ∨ θ ∈ Formula.weakenContext D
        exact Or.inr hθ) hNegW'
    exact Derives.exElim hEx (Derives.notElim hNegBranch hBranch')
  have hNNχ : Derives .intuitionistic Γ (Formula.nn χ) :=
    Derives.notIntro (Derives.notElim hExNN' hNotEx)
  exact Derives.impElim hStable hNNχ

theorem nnEqElimStable {n : ℕ} {Γ : Set (Formula L n)}
    {body : Formula L (n + 1)} {s t : L.Term (Fin n)}
    (hEqNN : Derives .intuitionistic Γ (Formula.nn (.equal s t)))
    (hLeft : Derives .intuitionistic Γ (Formula.instantiate body s))
    (hStable : Derives .intuitionistic Γ
      (.imp (Formula.nn (Formula.instantiate body t)) (Formula.instantiate body t))) :
    Derives .intuitionistic Γ (Formula.instantiate body t) := by
  let E := insert (Formula.neg (Formula.instantiate body t)) Γ
  have hEqNN' : Derives .intuitionistic E (Formula.nn (.equal s t)) :=
    Derives.weakening (by
      intro χ hχ
      change χ = Formula.neg (Formula.instantiate body t) ∨ χ ∈ Γ
      exact Or.inr hχ) hEqNN
  have hNotEq : Derives .intuitionistic E (Formula.neg (.equal s t)) := by
    apply Derives.notIntro
    let D := insert (.equal s t) E
    have hEq : Derives .intuitionistic D (.equal s t) := Derives.hyp (by simp [D, E])
    have hΓD : Γ ⊆ D := by
      intro χ hχ
      change χ = .equal s t ∨ χ ∈ E
      exact Or.inr (by
        change χ = Formula.neg (Formula.instantiate body t) ∨ χ ∈ Γ
        exact Or.inr hχ)
    have hLeft' : Derives .intuitionistic D (Formula.instantiate body s) :=
      Derives.weakening hΓD hLeft
    have hTarget : Derives .intuitionistic D (Formula.instantiate body t) :=
      Derives.eqElim hEq hLeft'
    have hNegTarget : Derives .intuitionistic D
        (Formula.neg (Formula.instantiate body t)) := Derives.hyp (by simp [D, E, Formula.neg])
    exact Derives.notElim hNegTarget hTarget
  have hNNTarget : Derives .intuitionistic Γ
      (Formula.nn (Formula.instantiate body t)) :=
    Derives.notIntro (Derives.notElim hEqNN' hNotEq)
  exact Derives.impElim hStable hNNTarget

theorem ggDerivationAny {mode : Mode} {n₀ : ℕ} {Γ₀ : Set (Formula L n₀)} {φ₀ : Formula L n₀}
    (h : Derives mode Γ₀ φ₀) :
    Derives .intuitionistic (Formula.gg '' Γ₀) (Formula.gg φ₀) := by
  induction h with
  | hyp hφ =>
      exact Derives.hyp ⟨_, hφ, rfl⟩
  | weaken hΓΔ _ ih =>
      apply Derives.weakening ?_ ih
      intro θ hθ
      rcases hθ with ⟨ψ, hψ, rfl⟩
      exact ⟨ψ, hΓΔ hψ, rfl⟩
  | botElim _ ih =>
      exact Derives.botElim ih
  | conjIntro _ _ ihLeft ihRight =>
      exact Derives.conjIntro ihLeft ihRight
  | conjLeft _ ih =>
      exact Derives.conjLeft ih
  | conjRight _ ih =>
      exact Derives.conjRight ih
  | disjLeft _ ih =>
      exact Derives.nnIntro (Derives.disjLeft ih)
  | disjRight _ ih =>
      exact Derives.nnIntro (Derives.disjRight ih)
  | disjElim _ _ _ ihDisj ihLeft ihRight =>
      rw [ggImageInsert] at ihLeft
      rw [ggImageInsert] at ihRight
      exact nnDisjElimStable ihDisj ihLeft ihRight (ggStable _ _)
  | impIntro _ ih =>
      rw [ggImageInsert] at ih
      exact Derives.impIntro ih
  | impElim _ _ ihImp ihArg =>
      exact Derives.impElim ihImp ihArg
  | allIntro _ ih =>
      rw [ggImageWeakenContext] at ih
      exact Derives.allIntro ih
  | allElim _ ih =>
      simpa only [Formula.gg_instantiate] using Derives.allElim ih
  | @exIntro _ _ Γ body t _ ih =>
      have hInst : Derives .intuitionistic (Formula.gg '' Γ)
          (Formula.instantiate (Formula.gg body) t) := by
        simpa only [Formula.gg_instantiate] using ih
      exact Derives.nnIntro (Derives.exIntro hInst)
  | @exElim _ _ Γ body goal _ _ ihEx ihBody =>
      rw [ggImageInsert, ggImageWeakenContext] at ihBody
      have hBranch : Derives .intuitionistic
          (insert (Formula.gg body) (Formula.weakenContext (Formula.gg '' Γ)))
          (Formula.weaken (Formula.gg goal)) := by
        simpa only [Formula.gg_weaken] using ihBody
      exact nnExElimStable ihEx hBranch (ggStable goal (Formula.gg '' Γ))
  | eqRefl =>
      exact Derives.nnIntro Derives.eqRefl
  | @eqElim _ _ Γ body s t _ _ ihEq ihLeft =>
      have hLeft : Derives .intuitionistic (Formula.gg '' Γ)
          (Formula.instantiate (Formula.gg body) s) := by
        simpa only [Formula.gg_instantiate] using ihLeft
      have hStable : Derives .intuitionistic (Formula.gg '' Γ)
          (.imp (Formula.nn (Formula.instantiate (Formula.gg body) t))
            (Formula.instantiate (Formula.gg body) t)) := by
        simpa only [Formula.gg_instantiate] using
          (ggStable (Formula.instantiate body t) (Formula.gg '' Γ))
      simpa only [Formula.gg_instantiate] using
        (nnEqElimStable ihEq hLeft hStable)
  | @dne _ Γ φ _ ih =>
      have hNN : Derives .intuitionistic (Formula.gg '' Γ)
          (Formula.nn (Formula.gg φ)) := by
        simpa [Formula.gg, Formula.nn, Formula.neg] using ih
      exact Derives.impElim (ggStable φ (Formula.gg '' Γ)) hNN

@[book_ref "ch07-thm-double-negation"]
theorem ggDerivation {n : ℕ} {Γ : Set (Formula L n)} {φ : Formula L n}
    (h : Derives .classical Γ φ) :
    Derives .intuitionistic (Formula.gg '' Γ) (Formula.gg φ) := ggDerivationAny h

theorem ggDerivation_empty {φ : Formula L 0}
    (h : Derives .classical (∅ : Set (Formula L 0)) φ) :
    Derives .intuitionistic (∅ : Set (Formula L 0)) (Formula.gg φ) := by
  simpa using ggDerivation h

end LogicAndComputation.FirstOrderNegativeTranslation

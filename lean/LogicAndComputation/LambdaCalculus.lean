module

public import Mathlib.Logic.Function.Basic
public meta import WebMeta
public import Mathlib
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBetaConfluence
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Safety
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.StrongNorm
import Cslib.Languages.CombinatoryLogic.PartrecToSKI
import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.LeftmostReduction




@[expose]
public section

/-!
# Lambda calculus and type theory

Formal companion to the *Lambda calculus and type theory* chapter.  The file
contains

* untyped lambda terms with capture-avoiding substitution and the substitution
  equations that make the renaming step explicit;
* one-step β-reduction, together with checked reductions (the identity applied
  to a free variable, and the self-application term `ω` reducing to itself);
* the simply typed lambda calculus: simple types, contexts, the typing
  judgment, checked typing derivations, inversion lemmas and a preservation
  lemma for the identity redex;
* checked propositions-as-types translations, a dependent pair, a dependent
  function, and the universe and impredicativity facts discussed in the text.
* full beta confluence, typed substitution and subject reduction, closed-term
  safety, weak normalization, the implicational propositions-as-types theorem,
  and its consistency consequence, stated over Cslib's locally nameless syntax
  where alpha-equivalence is built into the representation.

The lambda-definability/partial-computability equivalence is proved below. The
full first-order double-negation translation remains unformalized; no gaps are
represented by assumptions.

The Typst chapter displays selected regions of this file by marker name.
-/

namespace LogicAndComputation.LambdaCalculus

/-! ## Untyped lambda terms -/

/-- Terms of the untyped lambda calculus, with named variables. -/
inductive Term : Type
  | var : Nat → Term
  | app : Term → Term → Term
  | lam : Nat → Term → Term
  deriving DecidableEq, Repr

namespace Term

/-- `occurs x t` is true when the variable `x` occurs in `t`. -/
def occurs (x : Nat) : Term → Bool
  | var y => x == y
  | app t u => occurs x t || occurs x u
  | lam y t => x == y || occurs x t

/-- An upper bound for the variables occurring in a term. -/
def bound : Term → Nat
  | var x => x
  | app t u => max (bound t) (bound u)
  | lam x t => max x (bound t)

/-- A variable larger than every variable occurring in `t`. -/
def fresh (t : Term) : Nat := t.bound + 1

-- BEGIN: ch07-subst
/-- Term size, used to justify termination of capture-avoiding substitution. -/
def size : Term → Nat
  | var _ => 1
  | app t u => size t + size u + 1
  | lam _ t => size t + 1

/-- Rename free occurrences of `y` to `z` in `t`. -/
@[simp] def rename (y z : Nat) : Term → Term
  | var v => if v = y then var z else var v
  | app t u => app (rename y z t) (rename y z u)
  | lam v t => if v = y then lam v t else lam v (rename y z t)

theorem size_rename (y z : Nat) : ∀ t : Term, (rename y z t).size = t.size
  | var v => by unfold rename; split <;> rfl
  | app t u => by simp [size, size_rename y z t, size_rename y z u]
  | lam v t => by
      unfold rename
      split
      · rfl
      · simp [size, size_rename y z t]

/-- Capture-avoiding substitution.  `substAux s x z t` replaces the free
occurrences of `x` in `t` by `s`; a binder `y` that would capture a variable of
`s` is renamed to `z` in both the binder and the body, incrementing `z` for
nested renamings.  The caller must choose `z` strictly larger than `x` and all
variables in `s` and `t`. -/
def substAux (s : Term) (x z : Nat) : Term → Term
  | var y => if y = x then s else var y
  | app t u => app (substAux s x z t) (substAux s x z u)
  | lam y t =>
      if y = x then lam y t
      else if occurs y s then lam z (substAux s x (z + 1) (rename y z t))
      else lam y (substAux s x z t)
termination_by t => t.size
decreasing_by all_goals (simp [size, size_rename]; try omega)

/-- Substitution `t[s/x]`, with a renaming variable chosen internally. -/
def subst (s : Term) (x : Nat) (t : Term) : Term :=
  substAux s x (max (max (fresh s) (fresh t)) (x + 1)) t

/-- Substituting a term for the variable itself. -/
@[simp] theorem substAux_var_same (s : Term) (x z : Nat) :
    substAux s x z (var x) = s := by
  simp [substAux]

/-- Substitution for a different variable leaves a variable unchanged. -/
theorem substAux_var_ne (s : Term) {x y z : Nat} (h : y ≠ x) :
    substAux s x z (var y) = var y := by
  simp [substAux, h]

/-- A binder that does not occur in the substituted term is kept. -/
theorem substAux_lam_ne (s : Term) {x y z : Nat} {t : Term}
    (h : y ≠ x) (hy : occurs y s = false) :
    substAux s x z (lam y t) = lam y (substAux s x z t) := by
  simp [substAux, h, hy]

/-- A binder that occurs in the substituted term is renamed to `z` in both the
binder and the body before substituting. -/
theorem substAux_lam_rename (s : Term) {x y z : Nat} {t : Term}
    (h : y ≠ x) (hy : occurs y s = true) :
    substAux s x z (lam y t) = lam z (substAux s x (z + 1) (rename y z t)) := by
  simp [substAux, h, hy]

/-- Substitution, no renaming needed. -/
example : subst (var 7) 0 (var 0) = var 7 := by
  simp [subst]

/-- Substitution that has to rename: `(λy. x)[y/x]` is `λz. y` for a fresh `z`. -/
example : subst (var 1) 0 (lam 1 (var 0)) = lam 2 (var 1) := by
  simp [subst, substAux, fresh, bound, occurs]

/-- Capture-avoiding renaming updates bound occurrences in the body:
`(λy. x y)[y/x]` is `λz. y z` for a fresh `z`. -/
example : subst (var 1) 0 (lam 1 (app (var 0) (var 1))) =
    lam 2 (app (var 1) (var 2)) := by
  simp [subst, substAux, fresh, bound, occurs]
-- END: ch07-subst

end Term

open Term

-- BEGIN: ch07-beta
/-- One-step β-reduction, closed under application and abstraction. -/
inductive Beta : Term → Term → Prop
  | beta (x : Nat) (t s : Term) : Beta (app (lam x t) s) (subst s x t)
  | app_left {t t' : Term} (u : Term) : Beta t t' → Beta (app t u) (app t' u)
  | app_right (t : Term) {u u' : Term} : Beta u u' → Beta (app t u) (app t u')
  | lam (x : Nat) {t t' : Term} : Beta t t' → Beta (lam x t) (lam x t')

/-- The identity term `λx. x`. -/
def idTerm : Term := lam 0 (var 0)

/-- The K combinator `λx. λy. x`. -/
def K : Term := lam 0 (lam 1 (var 0))

/-- The self-application `ω = (λx. x x) (λx. x x)`, which reduces to itself. -/
def omega : Term := app (lam 0 (app (var 0) (var 0))) (lam 0 (app (var 0) (var 0)))

/-- A checked β-step: the identity applied to a free variable. -/
theorem beta_id (x : Nat) : Beta (app idTerm (var x)) (var x) := by
  simpa [idTerm, subst, substAux] using Beta.beta 0 (var 0) (var x)

/-- `ω` reduces to itself in one step, so the untyped calculus does not
terminate. -/
theorem beta_omega : Beta omega omega := by
  simpa [omega, subst, substAux] using
    Beta.beta 0 (app (var 0) (var 0)) (lam 0 (app (var 0) (var 0)))

/-- Reduction under a binder. -/
theorem beta_lam_id (x y : Nat) :
    Beta (lam y (app idTerm (var x))) (lam y (var x)) :=
  Beta.lam y (beta_id x)

/-- Applying `K` to a variable that collides with its second binder forces a
renaming: the result is `λz. y` with `z` fresh. -/
theorem beta_K_rename : Beta (app K (var 1)) (lam 2 (var 1)) := by
  simpa [K, subst, substAux, fresh, bound, occurs] using
    Beta.beta 0 (lam 1 (var 0)) (var 1)
-- END: ch07-beta

/-! ## The simply typed lambda calculus -/

/-- Simple types over a family of base types. -/
inductive Ty : Type
  | base : Nat → Ty
  | arr : Ty → Ty → Ty
  deriving DecidableEq, Repr

/-- A context assigns types to finitely many variables; `none` is unbound. -/
abbrev Ctx := Nat → Option Ty

namespace Ctx

/-- Extend a context with the hypothesis `x : A`. -/
def update (Γ : Ctx) (x : Nat) (A : Ty) : Ctx := fun y => if y = x then some A else Γ y

@[simp] theorem update_same (Γ : Ctx) (x : Nat) (A : Ty) :
    update Γ x A x = some A := by
  simp [update]

@[simp] theorem update_ne (Γ : Ctx) {y x : Nat} (A : Ty) (h : y ≠ x) :
    update Γ x A y = Γ y := by
  simp [update, h]

end Ctx

/-- The typing judgment `Γ ⊢ t : A` of the simply typed lambda calculus. -/
inductive HasType : Ctx → Term → Ty → Prop
  | var {Γ x A} : Γ x = some A → HasType Γ (Term.var x) A
  | lam {Γ x t A B} :
      HasType (Ctx.update Γ x A) t B → HasType Γ (Term.lam x t) (Ty.arr A B)
  | app {Γ s t A B} :
      HasType Γ s (Ty.arr A B) → HasType Γ t A → HasType Γ (Term.app s t) B

-- BEGIN: ch07-curry-howard
/-- `⊢ λx. x : A → A`. -/
theorem hasType_id (Γ : Ctx) (A : Ty) : HasType Γ idTerm (Ty.arr A A) :=
  HasType.lam (HasType.var (by simp [Ctx.update]))

/-- `⊢ λx. λy. x : A → B → A`. -/
theorem hasType_K (Γ : Ctx) (A B : Ty) :
    HasType Γ K (Ty.arr A (Ty.arr B A)) :=
  HasType.lam (HasType.lam (HasType.var (by simp [Ctx.update])))

/-- `⊢ λf. λg. λx. g (f x) : (A → B) → (B → C) → (A → C)`. -/
theorem hasType_comp (Γ : Ctx) (A B C : Ty) :
    HasType Γ (Term.lam 0 (Term.lam 1 (Term.lam 2
      (Term.app (Term.var 1) (Term.app (Term.var 0) (Term.var 2))))))
      (Ty.arr (Ty.arr A B) (Ty.arr (Ty.arr B C) (Ty.arr A C))) := by
  refine HasType.lam (HasType.lam (HasType.lam ?_))
  refine HasType.app (A := B) ?_ ?_
  · exact HasType.var (by simp [Ctx.update])
  · refine HasType.app (A := A) ?_ ?_
    · exact HasType.var (by simp [Ctx.update])
    · exact HasType.var (by simp [Ctx.update])

/-- Inversion for variables. -/
theorem var_hasType_inv {Γ : Ctx} {x : Nat} {A : Ty}
    (h : HasType Γ (Term.var x) A) : Γ x = some A := by
  cases h with
  | var hx => exact hx

/-- Inversion for abstractions. -/
theorem lam_hasType_inv {Γ : Ctx} {x : Nat} {t : Term} {A B : Ty}
    (h : HasType Γ (Term.lam x t) (Ty.arr A B)) :
    HasType (Ctx.update Γ x A) t B := by
  cases h with
  | lam hb => exact hb

/-- Inversion for applications. -/
theorem app_hasType_inv {Γ : Ctx} {s t : Term} {B : Ty}
    (h : HasType Γ (Term.app s t) B) :
    ∃ A, HasType Γ s (Ty.arr A B) ∧ HasType Γ t A := by
  cases h with
  | app hf ha => exact ⟨_, hf, ha⟩

/-- Preservation for the identity redex: if `(λx. x) s` is typable at `B`,
so is `s`. -/
theorem preservation_id {Γ : Ctx} {x : Nat} {s : Term} {B : Ty}
    (h : HasType Γ (Term.app (Term.lam x (Term.var x)) s) B) :
    HasType Γ s B := by
  obtain ⟨A, hf, ha⟩ := app_hasType_inv h
  have hb : HasType (Ctx.update Γ x A) (Term.var x) B := lam_hasType_inv hf
  have hx : Ctx.update Γ x A x = some B := var_hasType_inv hb
  have hBA : B = A := by
    have h' : some B = some A := by rw [← hx, Ctx.update_same]
    simpa using h'
  rw [hBA]
  exact ha

/-! ## Propositions as types -/

/-- `P → Q → P`, proved by `λp q. p`. -/
theorem CH_K {P Q : Prop} : P → Q → P := fun p _ => p

/-- `(P → Q) → (Q → R) → P → R`, proved by composition. -/
theorem CH_comp {P Q R : Prop} : (P → Q) → (Q → R) → P → R :=
  fun f g p => g (f p)

/-- `P ∧ Q → Q ∧ P`, proved by swapping the components. -/
theorem CH_and_comm {P Q : Prop} : P ∧ Q → Q ∧ P := fun h => ⟨h.2, h.1⟩

/-- Universal instantiation is application. -/
theorem CH_forall_elim {P : Nat → Prop} {a : Nat} : (∀ x, P x) → P a :=
  fun h => h a

/-- Existential introduction is pairing. -/
theorem CH_exists_intro {P : Nat → Prop} {a : Nat} : P a → ∃ x, P x :=
  fun h => ⟨a, h⟩

/-- Double negation introduction. -/
theorem CH_dni {P : Prop} : P → ¬¬P := fun p h => h p

/-- Length-indexed vectors, as functions out of `Fin n`. -/
def Vec (n : Nat) : Type := Fin n → Bool

/-- A dependent pair: a length together with a vector of that length. -/
def sigmaExample : Sigma Vec := ⟨2, fun _ => true⟩

/-- The length component of the dependent pair is `2`. -/
theorem sigmaExample_fst : sigmaExample.1 = 2 := rfl

/-- A dependent function: every `n` gives an element of `Fin (n + 1)`. -/
def zeroFin (n : Nat) : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩

/-- `Prop` is impredicative: quantification over all propositions is again a
proposition. -/
def Impred (P : Prop) : Prop := ∀ Q : Prop, (P → Q) → Q

/-- Impredicative encoding of `P` by its double negation. -/
theorem impred_iff (P : Prop) : Impred P ↔ P := by
  constructor
  · intro h
    exact h P id
  · intro p Q f
    exact f p

/-- Proofs of a proposition are unique. -/
theorem proof_irrel_demo {P : Prop} (h₁ h₂ : P) : h₁ = h₂ :=
  Subsingleton.elim h₁ h₂

/-- Excluded middle is a classical axiom, not a theorem of the constructive
fragment. -/
theorem em_classical (P : Prop) : P ∨ ¬P := Classical.em P

universe u v

#check (Prop : Type)
#check (Type u : Type (u + 1))
#check CH_K
#check CH_comp
#check CH_forall_elim
-- END: ch07-curry-howard

end LogicAndComputation.LambdaCalculus



@[expose]
public section

/-!
# Chapter 5: Lambda calculus and types

Formal companions for the mathematical syntax, concrete reductions, simple-type
examples, and dependent-type examples in the chapter. Alpha-invariant
metatheorems use Cslib's locally nameless lambda calculus, where terms are
identified up to alpha-equivalence. Full beta confluence, typed substitution,
subject reduction, safety, weak normalization, implicational propositions as
types, and consistency are proved rather than assumed. The lambda/partial
computability equivalence and the first-order double-negation translation
remain honest gaps because their simulation and derivation systems are not
formalized here.
-/

namespace LogicAndComputation.LambdaCalculus

open LogicAndComputation.LambdaCalculus
open LogicAndComputation.LambdaCalculus.Term

/-! ## Functions and untyped terms -/

/-- A set-theoretic function graph: totality and single-valuedness on `A`. -/
@[book_ref "ch07-def-graph"]
def GraphFunction (A : Type u) (B : Type v) :=
  {f : Set (A × B) // (∀ a : A, ∃ b : B, (a, b) ∈ f) ∧
    ∀ a : A, ∀ b c : B, (a, b) ∈ f → (a, c) ∈ f → b = c}

/-- The graph of an ordinary total function satisfies the textbook graph axioms. -/
def graphOf {A : Type u} {B : Type v} (f : A → B) : GraphFunction A B := by
  refine ⟨{p | f p.1 = p.2}, ?_⟩
  constructor
  · intro a
    exact ⟨f a, rfl⟩
  · intro a b c hab hac
    exact hab.symm.trans hac

/-- The graph construction recovers the input function pointwise. -/
theorem graphOf_mem_iff {A : Type u} {B : Type v} (f : A → B) (a : A) (b : B) :
    (a, b) ∈ (graphOf f).1 ↔ f a = b := Iff.rfl

/-- Intensional functions are lambda-abstraction syntax, applied by syntax construction. -/
@[book_ref "ch07-def-term-function"]
def IntensionalFunction := {t : Term // ∃ x body, t = Term.lam x body}

/-- Apply a syntactic function to an argument without identifying algorithms by behavior. -/
def applyIntensional (f : IntensionalFunction) (s : Term) : Term := Term.app f.1 s

/-- The chapter's lambda-term grammar, reusing the shared named-variable syntax. -/
@[book_ref "ch07-def-terms"]
abbrev LambdaTerm := Term

/-- Capture-avoiding substitution `t[s/x]` in the shared lambda syntax. -/
@[book_ref "ch07-def-substitution"]
def substitute (t s : Term) (x : Nat) : Term := Term.subst s x t

/-- The two algorithms from the intensional example are syntactically distinct. -/
def identityTerm : Term := Term.lam 0 (Term.var 0)
def identityWithExtraCall : Term := Term.lam 0 (Term.app (Term.lam 1 (Term.var 1)) (Term.var 0))

/-- The longer identity algorithm makes one beta step to the identity syntax. -/
@[book_ref "ch07-ex-intensional"]
theorem extraIdentity_beta : Beta identityWithExtraCall identityTerm := by
  apply Beta.lam
  simpa [identityWithExtraCall, identityTerm, Term.subst, Term.substAux] using
    (Beta.beta 1 (Term.var 1) (Term.var 0))

/-- The two identity algorithms remain distinct as raw lambda-term syntax. -/
@[book_ref "ch07-ex-intensional"]
theorem identityAlgorithms_ne : identityWithExtraCall ≠ identityTerm := by decide

/-! ## Beta and eta reduction -/

/-- A beta step, with compatibility under the three term constructors. -/
@[book_ref "ch07-def-beta"]
abbrev BetaReduction := Beta

/-- The reflexive-transitive closure of a relation, as finite reduction paths. -/
inductive ReflTransitiveClosure {α : Type u} (r : α → α → Prop) : α → α → Prop
  | refl (t : α) : ReflTransitiveClosure r t t
  | tail {t u v : α} : ReflTransitiveClosure r t u → r u v → ReflTransitiveClosure r t v

/-- The reflexive-transitive closure of beta reduction. -/
abbrev BetaStar := ReflTransitiveClosure Beta

theorem betaStar_single {t u : Term} (h : Beta t u) : BetaStar t u := ReflTransitiveClosure.tail (ReflTransitiveClosure.refl t) h

theorem betaStar_trans {t u v : Term} (h : BetaStar t u) (k : BetaStar u v) : BetaStar t v := by
  induction k with
  | refl => exact h
  | tail path step ih => exact ReflTransitiveClosure.tail ih step

theorem betaStar_app_left {t t' s : Term} (h : BetaStar t t') :
    BetaStar (Term.app t s) (Term.app t' s) := by
  induction h with
  | refl => exact ReflTransitiveClosure.refl _
  | tail path step ih => exact ReflTransitiveClosure.tail ih (Beta.app_left s step)

theorem betaStar_app_right {t s s' : Term} (h : BetaStar s s') :
    BetaStar (Term.app t s) (Term.app t s') := by
  induction h with
  | refl => exact ReflTransitiveClosure.refl _
  | tail path step ih => exact ReflTransitiveClosure.tail ih (Beta.app_right t step)

theorem betaStar_lam {x : Nat} {t t' : Term} (h : BetaStar t t') :
    BetaStar (Term.lam x t) (Term.lam x t') := by
  induction h with
  | refl => exact ReflTransitiveClosure.refl _
  | tail path step ih => exact ReflTransitiveClosure.tail ih (Beta.lam x step)

/-- Free occurrence, unlike raw occurrence, stops below a binder for the same variable. -/
def FreeVar (x : Nat) : Term → Prop
  | .var y => x = y
  | .app t s => FreeVar x t ∨ FreeVar x s
  | .lam y t => x ≠ y ∧ FreeVar x t

/-- One-step eta reduction, including compatibility under application and abstraction. -/
inductive EtaReduction : Term → Term → Prop
  | eta (x : Nat) (t : Term) : ¬ FreeVar x t →
      EtaReduction (.lam x (.app t (.var x))) t
  | app_left {t t' : Term} (s : Term) : EtaReduction t t' → EtaReduction (.app t s) (.app t' s)
  | app_right (t : Term) {s s' : Term} : EtaReduction s s' → EtaReduction (.app t s) (.app t s')
  | lam (x : Nat) {t t' : Term} : EtaReduction t t' → EtaReduction (.lam x t) (.lam x t')

/-- Beta-eta reduction is the union of compatible beta and eta one-step rules. -/
def BetaEtaReduction (t t' : Term) : Prop := Beta t t' ∨ EtaReduction t t'

/-- The side condition permits `λx. g x` to contract when `x` is not free in `g`. -/
@[book_ref "ch07-ex-beta-eta"]
theorem eta_g_application (x : Nat) (g : Term) (h : ¬ FreeVar x g) :
    EtaReduction (Term.lam x (Term.app g (Term.var x))) g := EtaReduction.eta x g h

/-- In `λx. x x`, the eta side condition fails because `x` is free in the function position. -/
theorem selfApplication_not_eta (x : Nat) : FreeVar x (Term.var x) := by simp [FreeVar]

def traceIdentity : Term := Term.lam 2 (Term.var 2)
def betaEtaTraceStart : Term :=
  Term.app
    (Term.app
      (Term.lam 0 (Term.lam 1 (Term.app (Term.var 0) (Term.app (Term.var 0) (Term.var 1)))))
      traceIdentity)
    (Term.var 3)
def betaEtaTraceAfterFirst : Term := Term.app
  (Term.lam 1 (Term.app traceIdentity (Term.app traceIdentity (Term.var 1)))) (Term.var 3)
def betaEtaTraceAfterSecond : Term := Term.app traceIdentity (Term.app traceIdentity (Term.var 3))
def betaEtaTraceAfterThird : Term := Term.app traceIdentity (Term.var 3)

/-- The worked nested beta trace contracts the outer redex and then the two identities. -/
@[book_ref "ch07-ex-beta-eta"]
theorem beta_eta_trace : BetaStar betaEtaTraceStart (Term.var 3) := by
  have h1 : Beta betaEtaTraceStart betaEtaTraceAfterFirst := by
    apply Beta.app_left (Term.var 3)
    simpa [betaEtaTraceStart, betaEtaTraceAfterFirst, traceIdentity, Term.subst, Term.substAux,
      Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 0 (Term.lam 1 (Term.app (Term.var 0) (Term.app (Term.var 0) (Term.var 1)))) traceIdentity)
  have h2 : Beta betaEtaTraceAfterFirst betaEtaTraceAfterSecond := by
    simpa [betaEtaTraceAfterFirst, betaEtaTraceAfterSecond, traceIdentity, Term.subst, Term.substAux,
      Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 1 (Term.app traceIdentity (Term.app traceIdentity (Term.var 1))) (Term.var 3))
  have h3 : Beta betaEtaTraceAfterSecond betaEtaTraceAfterThird := by
    simpa [betaEtaTraceAfterSecond, betaEtaTraceAfterThird, traceIdentity, Term.subst, Term.substAux] using
      (Beta.beta 2 (Term.var 2) (Term.app traceIdentity (Term.var 3)))
  have h4 : Beta betaEtaTraceAfterThird (Term.var 3) := by
    simpa [betaEtaTraceAfterThird, traceIdentity, Term.subst, Term.substAux] using
      (Beta.beta 2 (Term.var 2) (Term.var 3))
  exact ReflTransitiveClosure.tail (ReflTransitiveClosure.tail
    (ReflTransitiveClosure.tail (betaStar_single h1) h2) h3) h4


/-- A term is beta-normal exactly when it has no one-step beta reduct. -/
@[book_ref "ch07-def-normal-form"]
def BetaNormal (t : Term) : Prop := ¬ ∃ t', Beta t t'

/-- Normalizing means reaching a beta-normal term by finitely many steps. -/
@[book_ref "ch07-def-normal-form"]
def Normalizing (t : Term) : Prop := ∃ u, BetaStar t u ∧ BetaNormal u

/-- Strong normalization is the absence of an infinite beta-reduction sequence. -/
@[book_ref "ch07-def-normal-form"]
def StronglyNormalizing (t : Term) : Prop :=
  ¬ ∃ sequence : Nat → Term, sequence 0 = t ∧ ∀ n, Beta (sequence n) (sequence (n + 1))

/-- A relation has the Church–Rosser diamond property for its reflexive-transitive closure. -/
@[book_ref "ch07-def-confluence"]
def Confluent {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ t u v, ReflTransitiveClosure r t u → ReflTransitiveClosure r t v →
    ∃ w, ReflTransitiveClosure r u w ∧ ReflTransitiveClosure r v w

/-- A relation is locally confluent when every one-step fork can be joined. -/
def LocallyConfluent {α : Type u} (r : α → α → Prop) : Prop :=
  ∀ t u v, r t u → r t v → ∃ w, ReflTransitiveClosure r u w ∧ ReflTransitiveClosure r v w

/-- Omega is exactly the self-application redex `(λx. x x) (λx. x x)`. -/
def omegaTerm : Term := Term.app (Term.lam 0 (Term.app (Term.var 0) (Term.var 0)))
  (Term.lam 0 (Term.app (Term.var 0) (Term.var 0)))

/-- The omega redex contracts back to itself in one beta step. -/
@[book_ref "ch07-ex-omega"]
theorem omega_beta_loop : Beta omegaTerm omegaTerm := by
  simpa [omegaTerm, Term.subst, Term.substAux] using
    (Beta.beta 0 (Term.app (Term.var 0) (Term.var 0))
      (Term.lam 0 (Term.app (Term.var 0) (Term.var 0))))

theorem noBetaVariable {x : Nat} {u : Term} (h : Beta (.var x) u) : False := by
  cases h

theorem noBetaSelfApplication {x : Nat} {u : Term}
    (h : Beta (.app (.var x) (.var x)) u) : False := by
  cases h with
  | app_left _ h => exact noBetaVariable h
  | app_right _ h => exact noBetaVariable h

theorem noBetaSelfApplicationLam {x : Nat} {u : Term}
    (h : Beta (.lam x (.app (.var x) (.var x))) u) : False := by
  cases h with
  | lam _ hbody => exact noBetaSelfApplication hbody

/-- Every beta successor of omega is omega itself. -/
theorem omega_step_eq {u : Term} (h : Beta omegaTerm u) : u = omegaTerm := by
  cases h with
  | beta x body arg => simp [omegaTerm, Term.subst, Term.substAux] at *
  | app_left _ h => exact False.elim (noBetaSelfApplicationLam h)
  | app_right _ h => exact False.elim (noBetaSelfApplicationLam h)

theorem omega_star_endpoint {u : Term} (h : BetaStar omegaTerm u) : u = omegaTerm := by
  induction h with
  | refl => rfl
  | tail path step ih =>
    rw [ih] at step
    exact omega_step_eq step

/-- Omega has no beta-normal reduct, hence does not normalize. -/
@[book_ref "ch07-ex-omega"]
theorem omega_no_normal_form : ¬ Normalizing omegaTerm := by
  intro h
  obtain ⟨u, steps, hnormal⟩ := h
  have endpoint : u = omegaTerm := omega_star_endpoint steps
  subst u
  exact hnormal ⟨omegaTerm, omega_beta_loop⟩

theorem noBetaLambdaIdentity {x : Nat} {u : Term}
    (h : Beta (.lam x (.var x)) u) : False := by
  cases h with
  | lam _ hbody => exact noBetaVariable hbody

theorem betaNormal_lam {x : Nat} {t : Term} (h : BetaNormal t) : BetaNormal (.lam x t) := by
  intro hstep
  obtain ⟨u, step⟩ := hstep
  cases step with
  | lam _ bodyStep => exact h ⟨_, bodyStep⟩

theorem betaNormal_var_app_identity (x y : Nat) :
    BetaNormal (.app (.var x) (.lam y (.var y))) := by
  intro hstep
  obtain ⟨u, step⟩ := hstep
  cases step with
  | app_left _ leftStep => exact noBetaVariable leftStep
  | app_right _ rightStep => exact noBetaLambdaIdentity rightStep

theorem betaNormal_self_application_lambda (x : Nat) :
    BetaNormal (.lam x (.app (.var x) (.var x))) := by
  apply betaNormal_lam
  intro hstep
  obtain ⟨u, step⟩ := hstep
  exact noBetaSelfApplication step

def reduceExerciseA : Term := Term.app (Term.lam 0 (Term.app (Term.var 0) (Term.var 0)))
  (Term.lam 1 (Term.var 1))
def reduceExerciseA1 : Term := Term.app (Term.lam 1 (Term.var 1)) (Term.lam 1 (Term.var 1))
def reduceExerciseB : Term := Term.app (Term.lam 0 (Term.lam 1 (Term.app (Term.var 1) (Term.var 0))))
  (Term.lam 2 (Term.var 2))
def reduceExerciseBnf : Term := Term.lam 1 (Term.app (Term.var 1) (Term.lam 2 (Term.var 2)))
def reduceExerciseD : Term := Term.app (Term.lam 0 (Term.lam 1 (Term.var 0)))
  (Term.lam 2 (Term.app (Term.var 2) (Term.var 2)))
def reduceExerciseDnf : Term := Term.lam 1 (Term.lam 2 (Term.app (Term.var 2) (Term.var 2)))

/-- Exercise 121(a): self-application of identity reduces to the identity normal form. -/
@[book_ref "ch07-exer-reduce"]
theorem reduce_exercise_a : BetaStar reduceExerciseA (Term.lam 1 (Term.var 1)) ∧
    BetaNormal (Term.lam 1 (Term.var 1)) := by
  have h1 : Beta reduceExerciseA reduceExerciseA1 := by
    simpa [reduceExerciseA, reduceExerciseA1, Term.subst, Term.substAux] using
      (Beta.beta 0 (Term.app (Term.var 0) (Term.var 0)) (Term.lam 1 (Term.var 1)))
  have h2 : Beta reduceExerciseA1 (Term.lam 1 (Term.var 1)) := by
    simpa [reduceExerciseA1, Term.subst, Term.substAux] using
      (Beta.beta 1 (Term.var 1) (Term.lam 1 (Term.var 1)))
  constructor
  · exact ReflTransitiveClosure.tail (betaStar_single h1) h2
  · apply betaNormal_lam
    intro hstep
    obtain ⟨u, step⟩ := hstep
    exact noBetaVariable step

/-- Exercise 121(b): the argument identity leaves a normal lambda application. -/
@[book_ref "ch07-exer-reduce"]
theorem reduce_exercise_b : BetaStar reduceExerciseB reduceExerciseBnf ∧ BetaNormal reduceExerciseBnf := by
  have hstep : Beta reduceExerciseB reduceExerciseBnf := by
    simpa [reduceExerciseB, reduceExerciseBnf, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 0 (Term.lam 1 (Term.app (Term.var 1) (Term.var 0))) (Term.lam 2 (Term.var 2)))
  constructor
  · exact betaStar_single hstep
  · apply betaNormal_lam
    exact betaNormal_var_app_identity 1 2

/-- Exercise 121(c): omega loops and has no normal form. -/
@[book_ref "ch07-exer-reduce"]
theorem reduce_exercise_c : ¬ Normalizing omegaTerm := omega_no_normal_form

/-- Exercise 121(d): discarding omega leaves a beta-normal closed-function body. -/
@[book_ref "ch07-exer-reduce"]
theorem reduce_exercise_d : BetaStar reduceExerciseD reduceExerciseDnf ∧ BetaNormal reduceExerciseDnf := by
  have hstep : Beta reduceExerciseD reduceExerciseDnf := by
    simpa [reduceExerciseD, reduceExerciseDnf, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 0 (Term.lam 1 (Term.var 0)) (Term.lam 2 (Term.app (Term.var 2) (Term.var 2))))
  constructor
  · exact betaStar_single hstep
  · apply betaNormal_lam
    apply betaNormal_self_application_lambda


/-! ## Church encodings -/

/-- Iterating `f` exactly `n` times from `x` gives the Church numeral body. -/
def churchIter : Nat → Term → Term → Term
  | 0, _, x => x
  | n + 1, f, x => Term.app f (churchIter n f x)

/-- Church booleans, connectives, numerals, addition, and ordered pairs. -/
@[book_ref "ch07-def-encodings"]
def churchTrue : Term := Term.lam 20 (Term.lam 21 (Term.var 20))
@[book_ref "ch07-def-encodings"]
def churchFalse : Term := Term.lam 22 (Term.lam 23 (Term.var 23))
@[book_ref "ch07-def-encodings"]
def churchFalseForAnd : Term := Term.lam 24 (Term.lam 25 (Term.var 25))

@[book_ref "ch07-def-encodings"]
def churchAnd : Term := Term.lam 0 (Term.lam 1 (Term.app (Term.app (Term.var 0) (Term.var 1)) churchFalseForAnd))
@[book_ref "ch07-def-encodings"]
def churchNot : Term := Term.lam 0 (Term.app (Term.app (Term.var 0) churchFalse) churchTrue)
@[book_ref "ch07-def-encodings"]
def churchNumeralAt (f x n : Nat) : Term := Term.lam f (Term.lam x (churchIter n (Term.var f) (Term.var x)))

@[book_ref "ch07-def-encodings"]
def churchNumeral (n : Nat) : Term := churchNumeralAt 30 31 n
@[book_ref "ch07-def-encodings"]
def churchPlus : Term := Term.lam 0 (Term.lam 1 (Term.lam 2 (Term.lam 3
  (Term.app (Term.app (Term.var 0) (Term.var 2))
    (Term.app (Term.app (Term.var 1) (Term.var 2)) (Term.var 3))))))
@[book_ref "ch07-def-encodings"]
def churchPair : Term := Term.lam 0 (Term.lam 1 (Term.lam 2
  (Term.app (Term.app (Term.var 2) (Term.var 0)) (Term.var 1))))
@[book_ref "ch07-def-encodings"]
def churchFst : Term := Term.lam 0 (Term.app (Term.var 0) churchTrue)
@[book_ref "ch07-def-encodings"]
def churchSnd : Term := Term.lam 0 (Term.app (Term.var 0) churchFalse)

/-- Church numeral zero is `λf. λx. x`. -/
theorem churchZero_eq : churchNumeral 0 = Term.lam 30 (Term.lam 31 (Term.var 31)) := rfl

/-- Church numeral one is `λf. λx. f x`. -/
theorem churchOne_eq : churchNumeral 1 = Term.lam 30 (Term.lam 31 (Term.app (Term.var 30) (Term.var 31))) := rfl

def andAfterFirst : Term := Term.app (Term.lam 1 (Term.app (Term.app churchTrue (Term.var 1)) churchFalseForAnd)) churchFalse
def andAfterSecond : Term := Term.app (Term.app churchTrue churchFalse) churchFalseForAnd
def andAfterThird : Term := Term.app (Term.lam 21 churchFalse) churchFalseForAnd

/-- The Church encoding computes `true and false` to false by beta steps. -/
@[book_ref "ch07-ex-encodings"]
theorem church_and_true_false :
    BetaStar (Term.app (Term.app churchAnd churchTrue) churchFalse) churchFalse := by
  have h1 : Beta (Term.app (Term.app churchAnd churchTrue) churchFalse) andAfterFirst := by
    apply Beta.app_left churchFalse
    simpa [andAfterFirst, churchAnd, churchTrue, churchFalse, churchFalseForAnd, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 0 (Term.lam 1 (Term.app (Term.app (Term.var 0) (Term.var 1)) churchFalseForAnd)) churchTrue)
  have h2 : Beta andAfterFirst andAfterSecond := by
    simpa [andAfterFirst, andAfterSecond, churchTrue, churchFalse, churchFalseForAnd, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 1 (Term.app (Term.app churchTrue (Term.var 1)) churchFalseForAnd) churchFalse)
  have h3 : Beta andAfterSecond andAfterThird := by
    simpa [andAfterSecond, andAfterThird, churchTrue, churchFalse, churchFalseForAnd, Term.subst, Term.substAux,
      Term.fresh, Term.bound, Term.occurs] using
      (Beta.app_left churchFalseForAnd (Beta.beta 20 (Term.lam 21 (Term.var 20)) churchFalse))
  have h4 : Beta andAfterThird churchFalse := by
    simpa [andAfterThird, churchFalse, churchFalseForAnd, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 21 churchFalse churchFalseForAnd)
  exact ReflTransitiveClosure.tail (ReflTransitiveClosure.tail
    (ReflTransitiveClosure.tail (betaStar_single h1) h2) h3) h4

/-- Church addition of one and one reduces to the two-fold iterator. -/
@[book_ref "ch07-ex-encodings"]
theorem church_plus_one_one :
    BetaStar (Term.app (Term.app churchPlus (churchNumeral 1)) (churchNumeral 1))
      (churchNumeralAt 2 3 2) := by
  let c1 := churchNumeral 1
  let c1Renamed := churchNumeralAt 32 33 1
  let start := Term.app (Term.app churchPlus c1) c1
  let afterM := Term.app
    (Term.lam 1
      (Term.lam 2
        (Term.lam 3
          (Term.app (Term.app c1 (Term.var 2))
            (Term.app (Term.app (Term.var 1) (Term.var 2)) (Term.var 3))))))
    c1
  let afterN := Term.lam 2 (Term.lam 3
    (Term.app (Term.app c1Renamed (Term.var 2))
      (Term.app (Term.app c1 (Term.var 2)) (Term.var 3))))
  let afterInner := Term.lam 2 (Term.lam 3
    (Term.app (Term.app c1Renamed (Term.var 2)) (Term.app (Term.var 2) (Term.var 3))))
  let afterOuterOne := Term.lam 2 (Term.lam 3
    (Term.app (Term.lam 33 (Term.app (Term.var 2) (Term.var 33)))
      (Term.app (Term.var 2) (Term.var 3))))
  have h1 : Beta start afterM := by
    simpa [start, afterM, c1, churchPlus, churchNumeral, churchNumeralAt, churchIter, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.app_left c1 (Beta.beta 0
        (Term.lam 1 (Term.lam 2 (Term.lam 3
          (Term.app (Term.app (Term.var 0) (Term.var 2))
            (Term.app (Term.app (Term.var 1) (Term.var 2)) (Term.var 3)))))) c1))
  have h2 : Beta afterM afterN := by
    simpa [afterM, afterN, c1, c1Renamed, churchNumeral, churchNumeralAt, churchIter, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 1 (Term.lam 2 (Term.lam 3
        (Term.app (Term.app c1 (Term.var 2))
          (Term.app (Term.app (Term.var 1) (Term.var 2)) (Term.var 3))))) c1)
  have hInnerFirst : Beta (Term.app (Term.app c1 (Term.var 2)) (Term.var 3))
      (Term.app (Term.lam 31 (Term.app (Term.var 2) (Term.var 31))) (Term.var 3)) := by
    simpa [c1, churchNumeral, churchNumeralAt, churchIter, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.app_left (Term.var 3) (Beta.beta 30
        (Term.lam 31 (Term.app (Term.var 30) (Term.var 31))) (Term.var 2)))
  have hInnerSecond : Beta
      (Term.app (Term.lam 31 (Term.app (Term.var 2) (Term.var 31))) (Term.var 3))
      (Term.app (Term.var 2) (Term.var 3)) := by
    simpa [Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 31 (Term.app (Term.var 2) (Term.var 31)) (Term.var 3))
  have hRight : BetaStar (Term.app (Term.app c1 (Term.var 2)) (Term.var 3))
      (Term.app (Term.var 2) (Term.var 3)) :=
    ReflTransitiveClosure.tail (betaStar_single hInnerFirst) hInnerSecond
  have h5 : BetaStar afterN afterInner := by
    simpa [afterN, afterInner, c1Renamed] using
      betaStar_lam (x := 2) (betaStar_lam (x := 3)
        (betaStar_app_right (t := Term.app c1Renamed (Term.var 2)) hRight))
  have hC1f : Beta (Term.app c1Renamed (Term.var 2))
      (Term.lam 33 (Term.app (Term.var 2) (Term.var 33))) := by
    simpa [c1Renamed, churchNumeralAt, churchIter, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 32 (Term.lam 33 (Term.app (Term.var 32) (Term.var 33))) (Term.var 2))
  have h6 : BetaStar afterInner afterOuterOne := by
    simpa [afterInner, afterOuterOne] using
      betaStar_lam (x := 2) (betaStar_lam (x := 3)
        (betaStar_app_left (s := Term.app (Term.var 2) (Term.var 3)) (betaStar_single hC1f)))
  have h7 : Beta (afterOuterOne) (churchNumeralAt 2 3 2) := by
    simpa [afterOuterOne, churchNumeralAt, churchIter, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.lam 2 (Beta.lam 3 (Beta.beta 33 (Term.app (Term.var 2) (Term.var 33))
        (Term.app (Term.var 2) (Term.var 3)))))
  have startStar := ReflTransitiveClosure.tail (betaStar_single h1) h2
  exact betaStar_trans (betaStar_trans (betaStar_trans startStar h5) h6) (betaStar_single h7)


/-- Church multiplication iterates the second numeral's iteration using the first. -/
@[book_ref "ch07-exer-church"]
def churchMultiply : Term := Term.lam 0 (Term.lam 1 (Term.lam 2 (Term.lam 3
  (Term.app (Term.app (Term.var 0) (Term.app (Term.var 1) (Term.var 2))) (Term.var 3)))))

/-- Church exponentiation applies the exponent numeral to the base numeral. -/
@[book_ref "ch07-exer-church"]
def churchExponent : Term := Term.lam 0 (Term.lam 1 (Term.app (Term.var 1) (Term.var 0)))

/-- The Church zero test iterates the constant-false function from true. -/
@[book_ref "ch07-exer-church"]
def churchIsZero : Term := Term.lam 0
  (Term.app (Term.app (Term.var 0) (Term.lam 1 churchFalse)) churchTrue)

def zeroTestFunction : Term := Term.lam 1 churchFalse
def zeroTestZeroAfterFirst : Term := Term.app (Term.app (churchNumeral 0) zeroTestFunction) churchTrue
def zeroTestZeroAfterSecond : Term := Term.app (Term.lam 31 (Term.var 31)) churchTrue
def zeroTestOneAfterFirst : Term := Term.app (Term.app (churchNumeral 1) zeroTestFunction) churchTrue
def zeroTestOneAfterSecond : Term := Term.app
  (Term.lam 31 (Term.app zeroTestFunction (Term.var 31))) churchTrue
def zeroTestOneAfterThird : Term := Term.app zeroTestFunction churchTrue

/-- The Church zero test returns true on zero and false on one by beta reduction. -/
@[book_ref "ch07-exer-church"]
theorem church_zero_test_results :
    BetaStar (Term.app churchIsZero (churchNumeral 0)) churchTrue ∧
      BetaStar (Term.app churchIsZero (churchNumeral 1)) churchFalse := by
  have z1 : Beta (Term.app churchIsZero (churchNumeral 0)) zeroTestZeroAfterFirst := by
    simpa [churchIsZero, zeroTestZeroAfterFirst, zeroTestFunction, churchNumeral, churchNumeralAt,
      churchIter, churchTrue, churchFalse, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 0 (Term.app (Term.app (Term.var 0) (Term.lam 1 churchFalse)) churchTrue) (churchNumeral 0))
  have z2 : Beta zeroTestZeroAfterFirst zeroTestZeroAfterSecond := by
    simpa [zeroTestZeroAfterFirst, zeroTestZeroAfterSecond, zeroTestFunction, churchNumeral, churchNumeralAt,
      churchIter, churchTrue, churchFalse, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.app_left churchTrue (Beta.beta 30 (Term.lam 31 (Term.var 31)) zeroTestFunction))
  have z3 : Beta zeroTestZeroAfterSecond churchTrue := by
    simpa [zeroTestZeroAfterSecond, churchTrue, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 31 (Term.var 31) churchTrue)
  have o1 : Beta (Term.app churchIsZero (churchNumeral 1)) zeroTestOneAfterFirst := by
    simpa [churchIsZero, zeroTestOneAfterFirst, zeroTestFunction, churchNumeral, churchNumeralAt,
      churchIter, churchTrue, churchFalse, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 0 (Term.app (Term.app (Term.var 0) (Term.lam 1 churchFalse)) churchTrue) (churchNumeral 1))
  have o2 : Beta zeroTestOneAfterFirst zeroTestOneAfterSecond := by
    simpa [zeroTestOneAfterFirst, zeroTestOneAfterSecond, zeroTestFunction, churchNumeral, churchNumeralAt,
      churchIter, churchTrue, churchFalse, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.app_left churchTrue (Beta.beta 30
        (Term.lam 31 (Term.app (Term.var 30) (Term.var 31))) zeroTestFunction))
  have o3 : Beta zeroTestOneAfterSecond zeroTestOneAfterThird := by
    simpa [zeroTestOneAfterSecond, zeroTestOneAfterThird, zeroTestFunction, churchTrue, churchFalse,
      Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 31 (Term.app zeroTestFunction (Term.var 31)) churchTrue)
  have o4 : Beta zeroTestOneAfterThird churchFalse := by
    simpa [zeroTestOneAfterThird, zeroTestFunction, churchFalse, churchTrue, Term.subst, Term.substAux,
      Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 1 churchFalse churchTrue)
  constructor
  · exact ReflTransitiveClosure.tail (ReflTransitiveClosure.tail (betaStar_single z1) z2) z3
  · exact ReflTransitiveClosure.tail (ReflTransitiveClosure.tail
      (ReflTransitiveClosure.tail (betaStar_single o1) o2) o3) o4


/-- Church multiplication of two and three reduces to the six-fold iterator. -/
@[book_ref "ch07-exer-church"]
theorem church_multiply_two_three :
    BetaStar (Term.app (Term.app churchMultiply (churchNumeralAt 30 31 2))
      (churchNumeralAt 40 41 3)) (churchNumeralAt 2 3 6) := by
  let m := churchNumeralAt 30 31 2
  let n := churchNumeralAt 40 41 3
  let f := Term.app n (Term.var 2)
  let afterM : Term := Term.app
    (Term.lam 1 (Term.lam 2 (Term.lam 3
      (Term.app (Term.app m (Term.app (Term.var 1) (Term.var 2))) (Term.var 3))))) n
  let afterN : Term := Term.lam 2 (Term.lam 3
    (Term.app (Term.app m f) (Term.var 3)))
  have h1 : Beta (Term.app (Term.app churchMultiply m) n) afterM := by
    simpa [afterM, churchMultiply, m, n, churchNumeralAt, churchIter, Term.subst, Term.substAux,
      Term.fresh, Term.bound, Term.occurs] using
      (Beta.app_left n (Beta.beta 0
        (Term.lam 1 (Term.lam 2 (Term.lam 3
          (Term.app (Term.app (Term.var 0) (Term.app (Term.var 1) (Term.var 2))) (Term.var 3))))) m))
  have h2 : Beta afterM afterN := by
    simpa [afterM, afterN, m, n, f, churchNumeralAt, churchIter, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 1 (Term.lam 2 (Term.lam 3
        (Term.app (Term.app m (Term.app (Term.var 1) (Term.var 2))) (Term.var 3)))) n)
  have c2FunctionStep : Beta (Term.app m f)
      (Term.lam 31 (Term.app f (Term.app f (Term.var 31)))) := by
    simpa [m, n, f, churchNumeralAt, churchIter, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 30 (Term.lam 31 (Term.app (Term.var 30) (Term.app (Term.var 30) (Term.var 31)))) f)
  have mFirst : Beta (Term.app (Term.app m f) (Term.var 3))
      (Term.app (Term.lam 31 (Term.app f (Term.app f (Term.var 31)))) (Term.var 3)) :=
    Beta.app_left (Term.var 3) c2FunctionStep
  have mSecond : Beta
      (Term.app (Term.lam 31 (Term.app f (Term.app f (Term.var 31)))) (Term.var 3))
      (Term.app f (Term.app f (Term.var 3))) := by
    simpa [n, f, churchNumeralAt, churchIter, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 31 (Term.app f (Term.app f (Term.var 31))) (Term.var 3))
  have hm : BetaStar (Term.app (Term.app m f) (Term.var 3))
      (Term.app f (Term.app f (Term.var 3))) := ReflTransitiveClosure.tail (betaStar_single mFirst) mSecond
  let afterMiter : Term := Term.lam 2 (Term.lam 3
    (Term.app f (Term.app f (Term.var 3))))
  have hmLift : BetaStar afterN afterMiter := by
    simpa [afterN, afterMiter, f] using betaStar_lam (x := 2) (betaStar_lam (x := 3) hm)
  let nIterBody : Term := Term.app (Term.var 2) (Term.app (Term.var 2) (Term.app (Term.var 2) (Term.var 41)))
  let nIter3 : Term := Term.app (Term.var 2) (Term.app (Term.var 2) (Term.app (Term.var 2) (Term.var 3)))
  let nIterOuter : Term := Term.app (Term.var 2) (Term.app (Term.var 2) (Term.app (Term.var 2) nIter3))
  let afterInner : Term := Term.lam 2 (Term.lam 3 (Term.app f nIter3))
  have c3FunctionStep : Beta (Term.app n (Term.var 2))
      (Term.lam 41 nIterBody) := by
    simpa [n, nIterBody, churchNumeralAt, churchIter, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 40 (Term.lam 41
        (Term.app (Term.var 40) (Term.app (Term.var 40) (Term.app (Term.var 40) (Term.var 41))))) (Term.var 2))
  have nFirst : Beta (Term.app (Term.app n (Term.var 2)) (Term.var 3))
      (Term.app (Term.lam 41 nIterBody) (Term.var 3)) := Beta.app_left (Term.var 3) c3FunctionStep
  have nSecond : Beta
      (Term.app (Term.lam 41 nIterBody) (Term.var 3))
      nIter3 := by
    simpa [nIterBody, nIter3, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 41 (Term.app (Term.var 2) (Term.app (Term.var 2) (Term.app (Term.var 2) (Term.var 41)))) (Term.var 3))
  have hn : BetaStar (Term.app (Term.app n (Term.var 2)) (Term.var 3)) nIter3 :=
    ReflTransitiveClosure.tail (betaStar_single nFirst) nSecond
  have hInner : BetaStar afterMiter afterInner := by
    simpa [afterMiter, afterInner, f, nIter3] using
      betaStar_lam (x := 2) (betaStar_lam (x := 3) (betaStar_app_right (t := f) hn))
  let afterOuter : Term := Term.lam 2 (Term.lam 3 nIterOuter)
  have nOuterFirst : Beta (Term.app (Term.app n (Term.var 2)) nIter3)
      (Term.app (Term.lam 41 nIterBody) nIter3) := Beta.app_left nIter3 c3FunctionStep
  have nOuterSecond : Beta (Term.app (Term.lam 41 nIterBody) nIter3) nIterOuter := by
    simpa [nIterBody, nIterOuter, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 41 nIterBody nIter3)
  have hnOuter : BetaStar (Term.app (Term.app n (Term.var 2)) nIter3) nIterOuter :=
    ReflTransitiveClosure.tail (betaStar_single nOuterFirst) nOuterSecond
  have hOuter : BetaStar afterInner afterOuter := by
    simpa [afterInner, afterOuter, f, nIter3, nIterOuter] using
      betaStar_lam (x := 2) (betaStar_lam (x := 3) hnOuter)
  have hstart := ReflTransitiveClosure.tail (betaStar_single h1) h2
  have hfin : afterOuter = churchNumeralAt 2 3 6 := by
    simp [afterOuter, nIter3, nIterOuter, churchNumeralAt, churchIter]
  rw [← hfin]
  exact betaStar_trans (betaStar_trans (betaStar_trans hstart hmLift) hInner) hOuter


/-- Church exponentiation of two by two reduces to the four-fold iterator. -/
@[book_ref "ch07-exer-church"]
theorem church_exponent_two_two :
    BetaStar (Term.app (Term.app churchExponent (churchNumeralAt 30 31 2))
      (churchNumeralAt 40 41 2)) (churchNumeralAt 41 42 4) := by
  let m := churchNumeralAt 30 31 2
  let n := churchNumeralAt 40 41 2
  let f := Term.lam 31 (Term.app (Term.var 41) (Term.app (Term.var 41) (Term.var 31)))
  let afterM := Term.app (Term.lam 1 (Term.app (Term.var 1) m)) n
  let afterN := Term.app n m
  let afterNStep := Term.lam 41 (Term.app m (Term.app m (Term.var 41)))
  have h1 : Beta (Term.app (Term.app churchExponent m) n) afterM := by
    simpa [afterM, churchExponent, m, n, churchNumeralAt, churchIter, Term.subst, Term.substAux,
      Term.fresh, Term.bound, Term.occurs] using
      (Beta.app_left n (Beta.beta 0 (Term.lam 1 (Term.app (Term.var 1) (Term.var 0))) m))
  have h2 : Beta afterM afterN := by
    simpa [afterM, afterN, m, n, churchNumeralAt, churchIter, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 1 (Term.app (Term.var 1) m) n)
  have h3 : Beta afterN afterNStep := by
    simpa [afterN, afterNStep, m, n, churchNumeralAt, churchIter, Term.subst, Term.substAux,
      Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 40 (Term.lam 41 (Term.app (Term.var 40) (Term.app (Term.var 40) (Term.var 41)))) m)
  have innerStep : Beta (Term.app m (Term.var 41)) f := by
    simpa [m, f, churchNumeralAt, churchIter, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 30 (Term.lam 31 (Term.app (Term.var 30) (Term.app (Term.var 30) (Term.var 31)))) (Term.var 41))
  let afterInner : Term := Term.lam 41 (Term.app m f)
  have hInner : BetaStar afterNStep afterInner := by
    simpa [afterNStep, afterInner, m, f] using
      betaStar_lam (x := 41) (betaStar_app_right (t := m) (betaStar_single innerStep))
  let afterOuterBeta : Term := Term.lam 42 (Term.app f (Term.app f (Term.var 42)))
  have outerStep : Beta (Term.app m f)
      (Term.lam 42 (Term.app f (Term.app f (Term.var 42)))) := by
    simpa [m, f, churchNumeralAt, churchIter, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 30 (Term.lam 31 (Term.app (Term.var 30) (Term.app (Term.var 30) (Term.var 31)))) f)
  have hOuterBeta : BetaStar afterInner (Term.lam 41 afterOuterBeta) := by
    simpa [afterInner, afterOuterBeta] using betaStar_lam (x := 41) (betaStar_single outerStep)
  have fStep : Beta (Term.app f (Term.var 42))
      (Term.app (Term.var 41) (Term.app (Term.var 41) (Term.var 42))) := by
    simpa [f, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 31 (Term.app (Term.var 41) (Term.app (Term.var 41) (Term.var 31))) (Term.var 42))
  let afterFInner : Term := Term.lam 41 (Term.lam 42
    (Term.app f (Term.app (Term.var 41) (Term.app (Term.var 41) (Term.var 42)))))
  have hFInner : BetaStar (Term.lam 41 afterOuterBeta) afterFInner := by
    simpa [afterOuterBeta, afterFInner] using
      betaStar_lam (x := 41) (betaStar_lam (x := 42)
        (betaStar_app_right (t := f) (betaStar_single fStep)))
  let afterF := Term.lam 41 (Term.lam 42
    (Term.app (Term.var 41) (Term.app (Term.var 41)
      (Term.app (Term.var 41) (Term.app (Term.var 41) (Term.var 42))))))
  have fOuterStep : Beta
      (Term.app f (Term.app (Term.var 41) (Term.app (Term.var 41) (Term.var 42))))
      (Term.app (Term.var 41) (Term.app (Term.var 41)
        (Term.app (Term.var 41) (Term.app (Term.var 41) (Term.var 42))))) := by
    simpa [f, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 31 (Term.app (Term.var 41) (Term.app (Term.var 41) (Term.var 31)))
        (Term.app (Term.var 41) (Term.app (Term.var 41) (Term.var 42))))
  have hFOuter : BetaStar afterFInner afterF := by
    simpa [afterFInner, afterF] using
      betaStar_lam (x := 41) (betaStar_lam (x := 42) (betaStar_single fOuterStep))
  have hfirst := ReflTransitiveClosure.tail (betaStar_single h1) h2
  have hbase := ReflTransitiveClosure.tail hfirst h3
  have hfinal : afterF = churchNumeralAt 41 42 4 := by simp [afterF, churchNumeralAt, churchIter]
  rw [← hfinal]
  exact betaStar_trans (betaStar_trans (betaStar_trans (betaStar_trans hbase hInner) hOuterBeta) hFInner) hFOuter


def churchFstStart : Term := Term.app (Term.lam 0 (Term.app (Term.var 0) churchTrue))
  (Term.app (Term.app churchPair (Term.var 40)) (Term.var 41))
def churchFstAfterFirst : Term := Term.app
  (Term.app (Term.app churchPair (Term.var 40)) (Term.var 41)) churchTrue
def churchFstAfterSecond : Term := Term.app (Term.app (Term.lam 1 (Term.lam 2 (Term.app (Term.app (Term.var 2) (Term.var 40)) (Term.var 1)))) (Term.var 41)) churchTrue
def churchFstAfterThird : Term := Term.app
  (Term.lam 2 (Term.app (Term.app (Term.var 2) (Term.var 40)) (Term.var 41))) churchTrue
def churchFstAfterFourth : Term := Term.app (Term.app churchTrue (Term.var 40)) (Term.var 41)
def churchFstAfterFifth : Term := Term.app (Term.lam 21 (Term.var 40)) (Term.var 41)

/-- A Church pair's first projection beta-reduces to its first component. -/
@[book_ref "ch07-ex-encodings"]
theorem church_first_projection : BetaStar churchFstStart (Term.var 40) := by
  have h1 : Beta churchFstStart churchFstAfterFirst := by
    simpa [churchFstStart, churchFstAfterFirst, churchFst, churchPair, churchTrue, Term.subst, Term.substAux,
      Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 0 (Term.app (Term.var 0) churchTrue)
        (Term.app (Term.app churchPair (Term.var 40)) (Term.var 41)))
  have pairStep : Beta (Term.app churchPair (Term.var 40))
      (Term.lam 1 (Term.lam 2 (Term.app (Term.app (Term.var 2) (Term.var 40)) (Term.var 1)))) := by
    simpa [churchPair, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 0 (Term.lam 1 (Term.lam 2 (Term.app (Term.app (Term.var 2) (Term.var 0)) (Term.var 1)))) (Term.var 40))
  have h2 : Beta churchFstAfterFirst churchFstAfterSecond := by
    simpa [churchFstAfterFirst, churchFstAfterSecond] using
      (Beta.app_left churchTrue (Beta.app_left (Term.var 41) pairStep))
  have h3 : Beta churchFstAfterSecond churchFstAfterThird := by
    simpa [churchFstAfterSecond, churchFstAfterThird, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.app_left churchTrue (Beta.beta 1
        (Term.lam 2 (Term.app (Term.app (Term.var 2) (Term.var 40)) (Term.var 1))) (Term.var 41)))
  have h4 : Beta churchFstAfterThird churchFstAfterFourth := by
    simpa [churchFstAfterThird, churchFstAfterFourth, churchTrue, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 2 (Term.app (Term.app (Term.var 2) (Term.var 40)) (Term.var 41)) churchTrue)
  have h5 : Beta churchFstAfterFourth churchFstAfterFifth := by
    simpa [churchFstAfterFourth, churchFstAfterFifth, churchTrue, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.app_left (Term.var 41) (Beta.beta 20 (Term.lam 21 (Term.var 20)) (Term.var 40)))
  have h6 : Beta churchFstAfterFifth (Term.var 40) := by
    simpa [churchFstAfterFifth, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 21 (Term.var 40) (Term.var 41))
  exact ReflTransitiveClosure.tail (ReflTransitiveClosure.tail
    (ReflTransitiveClosure.tail (ReflTransitiveClosure.tail
      (ReflTransitiveClosure.tail (betaStar_single h1) h2) h3) h4) h5) h6


/-! ## Simple types and typing -/

/-- Simple arrow types and finite partial contexts, reusing the chapter's typing syntax. -/
@[book_ref "ch07-def-simple-types"]
abbrev SimpleType := Ty
@[book_ref "ch07-def-simple-types"]
def FiniteContext := {Γ : Ctx // Set.Finite {x | Γ x ≠ none}}

/-- The simply typed lambda-calculus typing judgment is the shared inductive `HasType`. -/
@[book_ref "ch07-def-typing"]
abbrev TypingJudgment := HasType

/-- The simple-type example inhabits `(A → B) → A → B` by function application. -/
@[book_ref "ch07-ex-simple-types"]
theorem arrow_example_term (Γ : Ctx) (A B : Ty) :
    HasType Γ (Term.lam 0 (Term.lam 1 (Term.app (Term.var 0) (Term.var 1))))
      (Ty.arr (Ty.arr A B) (Ty.arr A B)) := by
  refine HasType.lam (A := Ty.arr A B) (B := Ty.arr A B) ?_
  refine HasType.lam (A := A) (B := B) ?_
  exact HasType.app (A := A)
    (HasType.var (by simp [Ctx.update])) (HasType.var (by simp [Ctx.update]))

/-- Identity and self-composition have the types displayed in the derivation example. -/
@[book_ref "ch07-ex-derivations", book_ref "ch07-exer-typing"]
theorem derivation_examples (Γ : Ctx) (A : Ty) :
    HasType Γ identityTerm (Ty.arr A A) ∧
      HasType Γ (Term.lam 0 (Term.lam 1 (Term.app (Term.var 0)
        (Term.app (Term.var 0) (Term.var 1)))))
        (Ty.arr (Ty.arr A A) (Ty.arr A A)) := by
  constructor
  · exact HasType.lam (A := A) (B := A) (HasType.var (by simp [Ctx.update]))
  · exact HasType.lam (A := Ty.arr A A) (B := Ty.arr A A)
      (HasType.lam (A := A) (B := A)
        (HasType.app (A := A)
          (HasType.var (by simp [Ctx.update]))
          (HasType.app (A := A) (HasType.var (by simp [Ctx.update]))
            (HasType.var (by simp [Ctx.update])))))

/-- The type-size measure distinguishes a type from any arrow out of itself. -/
def typeSize : Ty → Nat
  | .base _ => 1
  | .arr A B => typeSize A + typeSize B + 1

@[book_ref "ch07-prop-no-self-type"]
theorem no_type_self_arrow (A B : Ty) : A ≠ Ty.arr A B := by
  intro h
  have hs := congrArg typeSize h
  simp [typeSize] at hs
  omega

/-- The self-application abstraction is untypable in every context. -/
def selfApplication : Term := Term.lam 0 (Term.app (Term.var 0) (Term.var 0))

theorem typedSelfApplication_impossible {Γ : Ctx} {x : Nat} {C : Ty}
    (h : HasType Γ (Term.app (Term.var x) (Term.var x)) C) : False := by
  obtain ⟨A, hfun, harg⟩ := app_hasType_inv h
  have hfun' : Γ x = some (Ty.arr A C) := var_hasType_inv hfun
  have harg' : Γ x = some A := var_hasType_inv harg
  have harrow : Ty.arr A C = A := Option.some.inj (hfun'.symm.trans harg')
  exact (no_type_self_arrow A C) harrow.symm

@[book_ref "ch07-ex-derivations", book_ref "ch07-exer-typing"]
theorem selfApplication_untypable (Γ : Ctx) (C : Ty) : ¬ HasType Γ selfApplication C := by
  intro h
  cases h with
  | lam hbody => exact typedSelfApplication_impossible hbody

/-- The two occurrences of omega contain an untypable self-application function. -/
@[book_ref "ch07-cor-omega-untypable"]
theorem omega_untypable (Γ : Ctx) (A : Ty) : ¬ HasType Γ omegaTerm A := by
  intro h
  obtain ⟨B, hfun, _⟩ := app_hasType_inv h
  exact selfApplication_untypable Γ (Ty.arr B A) hfun

/-- Progress: every closed, well-typed term is an abstraction or has a beta step. -/
def emptyContext : Ctx := fun _ => none

@[book_ref "ch07-thm-progress"]
theorem progress {t : Term} {A : Ty} (h : HasType emptyContext t A) :
    (∃ x body, t = Term.lam x body) ∨ ∃ t', Beta t t' := by
  have aux : ∀ {Γ : Ctx} {t : Term} {A : Ty}, Γ = emptyContext → HasType Γ t A →
      (∃ x body, t = Term.lam x body) ∨ ∃ t', Beta t t' := by
    intro Γ t A hΓ hty
    revert hΓ
    induction hty with
    | var hx =>
      intro hΓ
      rw [hΓ] at hx
      simp [emptyContext] at hx
    | lam hb ih =>
      intro hΓ
      exact Or.inl ⟨_, _, rfl⟩
    | app hf ha ihf iha =>
      intro hΓ
      rcases ihf hΓ with ⟨x, body, heq⟩ | ⟨s', hs⟩
      · rw [heq]
        exact Or.inr ⟨Term.subst _ _ _, Beta.beta x body _⟩
      · exact Or.inr ⟨Term.app s' _, Beta.app_left _ hs⟩
  exact aux rfl h

/-- The identity proof term at any chosen variable name. -/
theorem typing_identity_at (Γ : Ctx) (x : Nat) (A : Ty) :
    HasType Γ (Term.lam x (Term.var x)) (Ty.arr A A) :=
  HasType.lam (HasType.var (by simp [Ctx.update]))

def subjectReductionContext (A : Ty) : Ctx := Ctx.update emptyContext 3 A
def subjectReductionIdentity : Term := Term.lam 2 (Term.var 2)
def subjectReductionDouble : Term := Term.lam 0 (Term.lam 1
  (Term.app (Term.var 0) (Term.app (Term.var 0) (Term.var 1))))
def subjectReductionStart : Term := Term.app
  (Term.app subjectReductionDouble subjectReductionIdentity) (Term.var 3)
def subjectReductionAfterFirst : Term := Term.app
  (Term.lam 1 (Term.app subjectReductionIdentity
    (Term.app subjectReductionIdentity (Term.var 1)))) (Term.var 3)
def subjectReductionAfterSecond : Term := Term.app subjectReductionIdentity
  (Term.app subjectReductionIdentity (Term.var 3))
def subjectReductionAfterThird : Term := Term.app subjectReductionIdentity (Term.var 3)

/-- The worked subject-reduction example preserves its displayed type at every beta step. -/
@[book_ref "ch07-ex-subject-reduction"]
theorem subject_reduction_example (A : Ty) :
    BetaStar subjectReductionStart (Term.var 3) ∧
      HasType (subjectReductionContext A) subjectReductionStart A ∧
      HasType (subjectReductionContext A) subjectReductionAfterFirst A ∧
      HasType (subjectReductionContext A) subjectReductionAfterSecond A ∧
      HasType (subjectReductionContext A) subjectReductionAfterThird A ∧
      HasType (subjectReductionContext A) (Term.var 3) A := by
  let Γ := subjectReductionContext A
  have h1 : Beta subjectReductionStart subjectReductionAfterFirst := by
    simpa [subjectReductionStart, subjectReductionAfterFirst, subjectReductionDouble,
      subjectReductionIdentity, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.app_left (Term.var 3) (Beta.beta 0
        (Term.lam 1 (Term.app (Term.var 0) (Term.app (Term.var 0) (Term.var 1)))) subjectReductionIdentity))
  have h2 : Beta subjectReductionAfterFirst subjectReductionAfterSecond := by
    simpa [subjectReductionAfterFirst, subjectReductionAfterSecond, subjectReductionIdentity,
      Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 1 (Term.app subjectReductionIdentity
        (Term.app subjectReductionIdentity (Term.var 1))) (Term.var 3))
  have h3 : Beta subjectReductionAfterSecond subjectReductionAfterThird := by
    simpa [subjectReductionAfterSecond, subjectReductionAfterThird, subjectReductionIdentity,
      Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs] using
      (Beta.beta 2 (Term.var 2) (Term.app subjectReductionIdentity (Term.var 3)))
  have h4 : Beta subjectReductionAfterThird (Term.var 3) := by
    simpa [subjectReductionAfterThird, subjectReductionIdentity, Term.subst, Term.substAux] using
      (Beta.beta 2 (Term.var 2) (Term.var 3))
  have hpath : BetaStar subjectReductionStart (Term.var 3) :=
    ReflTransitiveClosure.tail (ReflTransitiveClosure.tail
      (ReflTransitiveClosure.tail (betaStar_single h1) h2) h3) h4
  have hvar : HasType Γ (Term.var 3) A := HasType.var (by simp [Γ, subjectReductionContext])
  have hid : HasType Γ subjectReductionIdentity (Ty.arr A A) := typing_identity_at Γ 2 A
  have hdouble : HasType Γ subjectReductionDouble
      (Ty.arr (Ty.arr A A) (Ty.arr A A)) := by
    refine HasType.lam (A := Ty.arr A A) (B := Ty.arr A A) ?_
    refine HasType.lam (A := A) (B := A) ?_
    exact HasType.app (A := A) (HasType.var (by simp [Ctx.update]))
      (HasType.app (A := A) (HasType.var (by simp [Ctx.update])) (HasType.var (by simp [Ctx.update])))
  have hstart : HasType Γ subjectReductionStart A := by
    exact HasType.app (HasType.app hdouble hid) hvar
  have hidUnder : HasType (Ctx.update Γ 1 A) subjectReductionIdentity (Ty.arr A A) :=
    typing_identity_at (Ctx.update Γ 1 A) 2 A
  have hx : HasType (Ctx.update Γ 1 A) (Term.var 1) A := HasType.var (by simp [Ctx.update])
  have hbody : HasType (Ctx.update Γ 1 A)
      (Term.app subjectReductionIdentity (Term.app subjectReductionIdentity (Term.var 1))) A :=
    HasType.app hidUnder (HasType.app hidUnder hx)
  have hfirstFn : HasType Γ
      (Term.lam 1 (Term.app subjectReductionIdentity
        (Term.app subjectReductionIdentity (Term.var 1)))) (Ty.arr A A) :=
    HasType.lam (A := A) (B := A) hbody
  have hfirst : HasType Γ subjectReductionAfterFirst A := HasType.app hfirstFn hvar
  have hsecond : HasType Γ subjectReductionAfterSecond A :=
    HasType.app hid (HasType.app hid hvar)
  have hthird : HasType Γ subjectReductionAfterThird A := HasType.app hid hvar
  exact ⟨hpath, hstart, hfirst, hsecond, hthird, hvar⟩

/-- Exercise 124: the three requested derivations and the self-application obstruction. -/
@[book_ref "ch07-exer-typing"]
theorem typing_exercise_examples (Γ : Ctx) (A B C : Ty) :
    HasType Γ (Term.lam 0 (Term.lam 1 (Term.app (Term.var 0)
      (Term.app (Term.var 0) (Term.var 1)))))
      (Ty.arr (Ty.arr A A) (Ty.arr A A)) ∧
    HasType Γ (Term.lam 0 (Term.lam 1 (Term.lam 2
      (Term.app (Term.var 1) (Term.app (Term.var 0) (Term.var 2))))))
      (Ty.arr (Ty.arr A B) (Ty.arr (Ty.arr B C) (Ty.arr A C))) ∧
    HasType Γ (Term.lam 0 (Term.lam 1 (Term.var 1))) (Ty.arr A (Ty.arr B B)) ∧
    ¬ HasType Γ selfApplication (Ty.arr A B) := by
  refine ⟨?_, ?_, ?_, selfApplication_untypable Γ _⟩
  · exact derivation_examples Γ A |>.2
  · exact hasType_comp Γ A B C
  · exact HasType.lam (A := A) (B := Ty.arr B B)
      (HasType.lam (A := B) (B := B) (HasType.var (by simp [Ctx.update])))

/-- The term-level beta rule preserves the explicit term substitution operation. -/
@[book_ref "ch07-exer-subst"]
theorem substitution_variable_case (s : Term) (x : Nat) : substitute (.var x) s x = s := by
  simp [substitute, Term.subst]

/-- A textbook capture example: substitution renames the colliding binder. -/
@[book_ref "ch07-ex-capture"]
theorem capture_avoiding_example :
    substitute (.lam 1 (.app (.var 0) (.var 1))) (.var 1) 0 =
      .lam 2 (.app (.var 1) (.var 2)) := by
  simp [substitute, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs]

/-- Capture-unaware substitution, retained only to state the exercise's contrast precisely. -/
def naiveSubstitute : Term → Term → Nat → Term
  | .var y, s, x => if y = x then s else .var y
  | .app t u, s, x => .app (naiveSubstitute t s x) (naiveSubstitute u s x)
  | .lam y t, s, x => if y = x then .lam y t else .lam y (naiveSubstitute t s x)

/-- The six substitution exercises, including the unique capture-avoiding change in part (a). -/
@[book_ref "ch07-exer-subst"]
theorem substitution_exercise_results :
    substitute (.lam 1 (.app (.var 0) (.var 1))) (.var 1) 0 =
        .lam 2 (.app (.var 1) (.var 2)) ∧
      substitute (.lam 0 (.lam 1 (.app (.var 0) (.var 1)))) (.var 1) 0 =
        .lam 0 (.lam 1 (.app (.var 0) (.var 1))) ∧
      substitute (.lam 1 (.lam 0 (.app (.var 1) (.var 0)))) (.var 0) 1 =
        .lam 1 (.lam 0 (.app (.var 1) (.var 0))) ∧
      substitute (.lam 0 (.lam 0 (.var 0))) (.var 1) 0 = .lam 0 (.lam 0 (.var 0)) ∧
      substitute (.lam 0 (.lam 1 (.var 0))) (.var 1) 0 = .lam 0 (.lam 1 (.var 0)) ∧
      substitute (.app (.var 0) (.lam 0 (.var 0))) (.lam 2 (.var 2)) 0 =
        .app (.lam 2 (.var 2)) (.lam 0 (.var 0)) ∧
      naiveSubstitute (.lam 1 (.app (.var 0) (.var 1))) (.var 1) 0 =
        .lam 1 (.app (.var 1) (.var 1)) ∧
      naiveSubstitute (.lam 0 (.lam 1 (.app (.var 0) (.var 1)))) (.var 1) 0 =
        .lam 0 (.lam 1 (.app (.var 0) (.var 1)) ) ∧
      naiveSubstitute (.lam 1 (.lam 0 (.app (.var 1) (.var 0)))) (.var 0) 1 =
        .lam 1 (.lam 0 (.app (.var 1) (.var 0))) ∧
      naiveSubstitute (.lam 0 (.lam 0 (.var 0))) (.var 1) 0 = .lam 0 (.lam 0 (.var 0)) ∧
      naiveSubstitute (.lam 0 (.lam 1 (.var 0))) (.var 1) 0 = .lam 0 (.lam 1 (.var 0)) ∧
      naiveSubstitute (.app (.var 0) (.lam 0 (.var 0))) (.lam 2 (.var 2)) 0 =
        .app (.lam 2 (.var 2)) (.lam 0 (.var 0)) ∧
      naiveSubstitute (.lam 1 (.app (.var 0) (.var 1))) (.var 1) 0 ≠
        substitute (.lam 1 (.app (.var 0) (.var 1))) (.var 1) 0 := by
  simp [substitute, Term.subst, Term.substAux, Term.fresh, Term.bound, Term.occurs, naiveSubstitute]

/-- Church–Howard inhabitants for implication, conjunction, negation, and universal elimination. -/
@[book_ref "ch07-exer-curry-howard"]
theorem curryHoward_examples (P Q R : Prop) (S : Nat → Prop) (a : Nat) :
    ((P → Q → R) → (P → Q) → P → R) ∧
      (P ∧ Q → Q ∧ P) ∧ (¬ (P ∧ ¬ P)) ∧ ((∀ n, S n) → S a) := by
  exact ⟨(fun f g p => f p (g p)), (fun h => ⟨h.2, h.1⟩),
    (fun hp => hp.2 hp.1), (fun h => h a)⟩

/-- An inhabitant of the implication composition formula. -/
@[book_ref "ch07-exer-curry-howard", book_ref "lam-exer-ch"]
theorem implication_composition (P Q R : Prop) : (P → Q → R) → (P → Q) → P → R :=
  fun f g p => f p (g p)

/-- Conjunction symmetry is the proof-term translation of conjunction elimination and introduction. -/
@[book_ref "ch07-exer-curry-howard", book_ref "lam-exer-ch"]
theorem conjunction_commutation (P Q : Prop) : P ∧ Q → Q ∧ P := fun h => ⟨h.2, h.1⟩

/-- Intuitionistic double-negation introduction proves the negation of excluded middle impossible. -/
@[book_ref "ch07-exer-classical"]
theorem not_not_excluded_middle (P : Prop) : ¬¬ (P ∨ ¬ P) := by
  intro hn
  apply hn
  exact Or.inr (fun hp => hn (Or.inl hp))

/-- Dependent function types are Lean's `Pi` types. -/
@[book_ref "ch07-def-pi"]
abbrev DependentFunction (A : Sort u) (B : A → Sort v) := (x : A) → B x

/-- Dependent pair types are Lean's `Sigma` types. -/
@[book_ref "ch07-def-sigma"]
abbrev DependentPair (A : Type u) (B : A → Type v) := Sigma B

/-- The polymorphic identity is a dependent function over the universe of types. -/
@[book_ref "ch07-ex-pi-poly"]
def polymorphicIdentity : (α : Type) → α → α := fun _ x => x

/-- Zero inhabits `Fin (n + 1)` for every `n`. -/
@[book_ref "ch07-ex-dependent"]
def finZero (n : Nat) : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩

/-- The finite type `Fin n` has exactly `n` elements. -/
@[book_ref "ch07-ex-dependent"]
theorem dependent_fin_card (n : Nat) : Fintype.card (Fin n) = n := Fintype.card_fin n

/-- A dependent pair stores a length and a vector indexed by that length. -/
@[book_ref "ch07-ex-dependent"]
def dependentVector : Σ n : Nat, Fin n → Bool := ⟨2, fun _ => true⟩

/-- The family `Fin n` witnesses a type of cardinality `n` for every natural number. -/
@[book_ref "ch07-ex-dependent"]
theorem family_of_finite_sets (n : Nat) :
    ∃ (X : Type) (hX : Fintype X), @Fintype.card X hX = n :=
  ⟨Fin n, inferInstance, Fintype.card_fin n⟩

/-- A polymorphic identity instantiated at naturals computes to the input numeral. -/
@[book_ref "ch07-ex-pi-poly"]
theorem polymorphicIdentity_three : polymorphicIdentity Nat 3 = 3 := rfl

/-- A dependent pair of type and equivalence witnesses for each finite cardinality. -/
@[book_ref "ch07-ex-dependent"]
def finiteTypeWithCardinality (n : Nat) : Σ X : Type, X ≃ Fin n := ⟨Fin n, Equiv.refl (Fin n)⟩

/-- The `Pi n, Sigma X` family selecting `Fin n` and its identity equivalence. -/
@[book_ref "ch07-ex-dependent"]
def dependentFamilyOfFiniteTypes : (n : Nat) → Σ X : Type, X ≃ Fin n := finiteTypeWithCardinality

/-- The `Sigma f, Pi n` family is witnessed by the family `n ↦ Fin n`. -/
@[book_ref "ch07-ex-dependent"]
def sigmaFamilyOfFiniteTypes : Σ f : Nat → Type, (n : Nat) → f n ≃ Fin n :=
  ⟨Fin, fun _ => Equiv.refl _⟩

/-- The double-negation image of excluded middle under the Gödel–Gentzen clauses. -/
@[book_ref "ch07-exer-classical"]
def translatedExcludedMiddle (P : Prop) : Prop := ¬¬ (¬¬ P ∨ ¬¬¬ P)

/-- Applying the atomic and disjunction clauses gives `¬¬(¬¬P ∨ ¬¬¬P)`. -/
@[book_ref "ch07-exer-classical"]
theorem translatedExcludedMiddle_shape (P : Prop) :
    translatedExcludedMiddle P = ¬¬ (¬¬ P ∨ ¬¬¬ P) := rfl

/-- The translated excluded-middle formula has an intuitionistic proof. -/
@[book_ref "ch07-exer-classical"]
theorem translatedExcludedMiddle_provable (P : Prop) : translatedExcludedMiddle P :=
  not_not_excluded_middle (¬¬ P)

/-- Excluded middle as a schema over propositions. -/
@[book_ref "ch07-def-em"]
def ExcludedMiddleSchema : Prop := ∀ P : Prop, P ∨ ¬ P

/-- Lean's classical excluded middle inhabits the schema. -/
theorem excludedMiddle_classical : ExcludedMiddleSchema := fun P => Classical.em P

/-! ## Metatheorems -/

/-- Locally nameless terms represent named lambda terms modulo alpha-equivalence. -/
abbrev LNTerm := Cslib.LambdaCalculus.LocallyNameless.Untyped.Term Nat

/-- Simple types over natural-number-indexed base types in the locally nameless calculus. -/
abbrev LNType := Cslib.LambdaCalculus.LocallyNameless.Stlc.Ty Nat

/-- A locally nameless typing context. -/
abbrev LNContext := Cslib.LambdaCalculus.LocallyNameless.Context Nat LNType

/-- Full one-step beta reduction, including reduction under binders and applications. -/
abbrev LNFullBeta : LNTerm → LNTerm → Prop :=
  Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta

/-- Iterate a function `n` times in the locally nameless term syntax. -/
def lnChurchIter (n : Nat) (f x : LNTerm) : LNTerm :=
  match n with
  | 0 => x
  | n + 1 => Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.app f (lnChurchIter n f x)

/-- The canonical locally nameless Church numeral `λf. λx. fⁿ x`. -/
def lnChurchNumeral (n : Nat) : LNTerm :=
  Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.abs
    (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.abs
      (lnChurchIter n
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 1)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 0)))

/-- The Church successor function `λn f x. f (n f x)` in locally nameless syntax. -/
def lnChurchSucc : LNTerm :=
  Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.abs
    (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.abs
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.abs
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.app
          (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 1)
          (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.app
            (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.app
              (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 2)
              (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 1))
            (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 0)))))

/-- A lambda term is closed when it is locally closed and has no free variables. -/
def LNClosed (t : LNTerm) : Prop :=
  Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC t ∧
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv t = ∅

/-- A partial function is lambda-definable when a closed term reduces to the exact
canonical Church numeral exactly at its defined outputs. -/
def LambdaDefinable (f : ℕ →. ℕ) : Prop :=
  ∃ M : LNTerm, LNClosed M ∧ ∀ n m,
    m ∈ f n ↔ Relation.ReflTransGen LNFullBeta
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.app M (lnChurchNumeral n))
      (lnChurchNumeral m)

private theorem lnChurchIter_lcAt (n : Nat) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt 2
      (lnChurchIter n
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 1)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 0)) = true := by
  induction n with
  | zero => simp [lnChurchIter, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt]
  | succ n ih =>
      simp [lnChurchIter, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt, ih]

/-- Canonical Church numerals are locally closed. -/
theorem lnChurchNumeral_lc (n : Nat) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC (lnChurchNumeral n) := by
  apply (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.lcAt_iff_LC _).mp
  simpa [lnChurchNumeral, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt] using
    lnChurchIter_lcAt n

private theorem lnChurchSucc_lc :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC lnChurchSucc := by
  apply (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.lcAt_iff_LC _).mp
  simp [lnChurchSucc, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt]

/-- The open iterator body of a canonical numeral contains no free variables. -/
private theorem lnChurchIter_fv (n : Nat) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv
      (lnChurchIter n
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 1)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 0)) = ∅ := by
  induction n with
  | zero => simp [lnChurchIter]
  | succ n ih => simp [lnChurchIter, ih]

/-- Canonical Church numerals have no free variables. -/
theorem lnChurchNumeral_fv (n : Nat) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv (lnChurchNumeral n) = ∅ := by
  simp [lnChurchNumeral, lnChurchIter_fv]

/-- Canonical Church numerals satisfy the closed-term condition. -/
theorem lnChurchNumeral_closed (n : Nat) : LNClosed (lnChurchNumeral n) :=
  ⟨lnChurchNumeral_lc n, lnChurchNumeral_fv n⟩

/-- The iterator body of a Church numeral contains no beta redex. -/
private theorem lnChurchIter_countRedexes (n : Nat) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes
      (lnChurchIter n
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 1)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 0)) = 0 := by
  induction n with
  | zero => simp [lnChurchIter, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes]
  | succ n ih =>
      simp [lnChurchIter, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes, ih]

/-- Canonical Church numerals are beta-normal. -/
private theorem lnChurchNumeral_betaNormal (n : Nat) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaNormal (lnChurchNumeral n) := by
  simpa [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaNormal,
    lnChurchNumeral, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes] using
    lnChurchIter_countRedexes n

/-- A beta step requires a redex in its source. -/
private theorem lnBeta_no_step_from_zero {s t : LNTerm} (hstep : LNFullBeta s t)
    (hcount : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes s = 0) : False := by
  induction hstep with
  | base h =>
      cases h with
      | beta => simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes] at hcount
  | appL hLC step ih =>
      rename_i Z M N
      have hle := Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes_app_le Z M
      rw [hcount] at hle
      have hchild : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes M = 0 := by omega
      exact ih hchild
  | appR hLC step ih =>
      rename_i Z M N
      have hle := Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes_app_le M Z
      rw [hcount] at hle
      have hchild : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes M = 0 := by omega
      exact ih hchild
  | abs xs cofin ih =>
      rename_i M N
      have hbody : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes M = 0 := by
        simpa [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes] using hcount
      obtain ⟨x, hx⟩ := Cslib.fresh_exists xs
      have hopened : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes
          (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open' M (.fvar x)) = 0 := by
        rw [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes_open_fvar]
        exact hbody
      exact ih x hx hopened

/-- Canonical Church numerals are normal with respect to full beta reduction. -/
private theorem lnChurchNumeral_normal (n : Nat) :
    Relation.Normal LNFullBeta (lnChurchNumeral n) := by
  intro hred
  rcases hred with ⟨t, hstep⟩
  exact lnBeta_no_step_from_zero hstep (lnChurchNumeral_betaNormal n)

/-- The iteration depth is recoverable from a canonical Church numeral's syntax. -/
private theorem lnChurchIter_injective (m n : Nat)
    (h : lnChurchIter m (.bvar 1) (.bvar 0) = lnChurchIter n (.bvar 1) (.bvar 0)) : m = n := by
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => rfl
      | succ n => simp [lnChurchIter] at h
  | succ m ih =>
      cases n with
      | zero => simp [lnChurchIter] at h
      | succ n =>
          have h' : lnChurchIter m (.bvar 1) (.bvar 0) = lnChurchIter n (.bvar 1) (.bvar 0) := by
            injection h with hhead htail
          exact congrArg Nat.succ (ih n h')

/-- Canonical Church numerals are syntactically distinct at distinct indices. -/
private theorem lnChurchNumeral_injective {m n : Nat}
    (h : lnChurchNumeral m = lnChurchNumeral n) : m = n := by
  have hIter : lnChurchIter m (.bvar 1) (.bvar 0) = lnChurchIter n (.bvar 1) (.bvar 0) := by
    injection h with hOuter
    injection hOuter with hIter
  exact lnChurchIter_injective m n hIter

/-- Translate closed SKI expressions into locally nameless lambda terms. -/
private def skiToLN : Cslib.SKI → LNTerm
  | .S => .abs (.abs (.abs (.app (.app (.bvar 2) (.bvar 0)) (.app (.bvar 1) (.bvar 0)))))
  | .K => .abs (.abs (.bvar 1))
  | .I => .abs (.bvar 0)
  | .app f x => .app (skiToLN f) (skiToLN x)

/-- Every SKI expression translates to a locally closed lambda term. -/
private theorem skiToLN_lc (a : Cslib.SKI) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC (skiToLN a) := by
  induction a with
  | S | K | I =>
    apply (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.lcAt_iff_LC _).mp
    simp [skiToLN, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt]
  | app f x ihf ihx => exact .app ihf ihx

private abbrev LNBetaStar := Relation.ReflTransGen LNFullBeta
private abbrev LNLocallyClosed (t : LNTerm) :=
  Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC t
private abbrev lnApp : LNTerm → LNTerm → LNTerm :=
  Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.app
private abbrev lnAbs : LNTerm → LNTerm :=
  Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.abs
private abbrev lnOpen : LNTerm → LNTerm → LNTerm :=
  Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open'

private theorem skiToLN_lcAt (a : Cslib.SKI) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt 0 (skiToLN a) = true :=
  (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.lcAt_iff_LC _).mpr (skiToLN_lc a)

private theorem ln_openRec_eq_of_lcAt {k i : Nat} {t n : LNTerm}
    (hki : k ≤ i)
    (ht : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt k t = true) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec i n t = t := by
  induction t generalizing k i with
  | bvar j =>
      have hj : j < k := by
        simpa [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt] using ht
      have hne : i ≠ j := by omega
      simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec, hne]
  | fvar x => simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec]
  | app l r ihl ihr =>
      simp only [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt, Bool.and_eq_true] at ht
      simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec, ihl hki ht.1, ihr hki ht.2]
  | abs b ih =>
      have hb : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt (k + 1) b = true := by
        simpa [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt] using ht
      simpa [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec] using
        (ih (k := k + 1) (i := i + 1) (by omega) hb)

private theorem lnBetaRoot {M N : LNTerm} (hM : LNLocallyClosed (lnAbs M))
    (hN : LNLocallyClosed N) : LNFullBeta (lnApp (lnAbs M) N) (lnOpen M N) :=
  Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.Xi.base
    (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.Beta.beta hM hN)

private theorem lnChurchIter_openF (n f : Nat) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 1
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar f)
      (lnChurchIter n
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 1)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 0)) =
      lnChurchIter n
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar f)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [lnChurchIter, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec, ih]

private theorem lnChurchIter_openX (n f x : Nat) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar x)
      (lnChurchIter n
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar f)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 0)) =
      lnChurchIter n
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar f)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [lnChurchIter, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec, ih]

private theorem lnChurchIter_closeX (n f x : Nat) (hfx : f ≠ x) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec 0 x
      (lnChurchIter n
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar f)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar x)) =
      lnChurchIter n
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar f)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 0) := by
  induction n with
  | zero => simp [lnChurchIter, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec, hfx.symm]
  | succ n ih =>
      simp [lnChurchIter, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec, hfx.symm, ih]

private theorem lnChurchIter_closeF (n f : Nat) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec 1 f
      (lnChurchIter n
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar f)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 0)) =
      lnChurchIter n
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 1)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 0) := by
  induction n with
  | zero => simp [lnChurchIter, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec]
  | succ n ih =>
      simp [lnChurchIter, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec, ih]

private theorem lnChurchIter_closeRec (n k x : Nat) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec k x
      (lnChurchIter n
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 1)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 0)) =
      lnChurchIter n
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 1)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 0) := by
  induction n with
  | zero => simp [lnChurchIter, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec]
  | succ n ih =>
      simp [lnChurchIter, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec, ih]

private theorem lnChurchNumeral_closeRec (n k x : Nat) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec k x
      (lnChurchNumeral n) = lnChurchNumeral n := by
  simp [lnChurchNumeral, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec,
    lnChurchIter_closeRec]

private theorem lnChurchNumeral_succ (n : Nat) :
    lnChurchNumeral (n + 1) = lnAbs (lnAbs
      (lnApp (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 1)
        (lnChurchIter n
          (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 1)
          (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 0)))) := rfl

private theorem lnChurchApply_open (n f x : Nat) :
    LNBetaStar
      (lnApp (lnApp (lnChurchNumeral n)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar f))
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar x))
      (lnChurchIter n
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar f)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar x)) := by
  let middle : LNTerm := lnAbs (lnChurchIter n
    (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar f)
    (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 0))
  have h1 : LNFullBeta
      (lnApp (lnChurchNumeral n) (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar f))
      middle := by
    simpa [middle, lnChurchNumeral, lnApp, lnAbs, lnOpen,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_abs,
      lnChurchIter_openF] using
      (lnBetaRoot (lnChurchNumeral_lc n)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC.fvar f))
  have hmiddle : LNLocallyClosed middle :=
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.step_lc_r h1
  have h2 : LNFullBeta (lnApp middle (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar x))
      (lnChurchIter n
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar f)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar x)) := by
    simpa [middle, lnApp, lnAbs, lnOpen,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_fvar,
      lnChurchIter_openX] using
      (lnBetaRoot hmiddle
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC.fvar x))
  have p1 : LNBetaStar
      (lnApp (lnApp (lnChurchNumeral n)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar f))
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar x))
      (lnApp middle (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar x)) :=
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_l_cong
      (Relation.ReflTransGen.single h1)
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC.fvar x)
  exact p1.trans (Relation.ReflTransGen.single h2)

/-- Applying the lambda successor to a canonical numeral beta-reduces to the next numeral. -/
private theorem lnChurchSucc_apply (n : Nat) :
    LNBetaStar (lnApp lnChurchSucc (lnChurchNumeral n)) (lnChurchNumeral (n + 1)) := by
  let after : LNTerm := lnAbs (lnAbs
    (lnApp (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 1)
      (lnApp (lnApp (lnChurchNumeral n)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 1))
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.bvar 0))))
  have hroot : LNFullBeta (lnApp lnChurchSucc (lnChurchNumeral n)) after := by
    simpa [after, lnChurchSucc, lnChurchNumeral, lnApp, lnAbs, lnOpen,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_abs,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar] using
      (lnBetaRoot lnChurchSucc_lc (lnChurchNumeral_lc n))
  let f := 100
  let x := 101
  have hbody : LNBetaStar
      (lnApp (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar f)
        (lnApp (lnApp (lnChurchNumeral n)
          (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar f))
          (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar x)))
      (lnApp (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar f)
        (lnChurchIter n
          (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar f)
          (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar x))) := by
    exact Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_r_cong
      (lnChurchApply_open n f x)
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC.fvar f)
  have hcloseX :=
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_abs_close
      (x := x) hbody
  have hcloseF :=
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_abs_close
      (x := f) hcloseX
  have hrest : LNBetaStar after (lnChurchNumeral (n + 1)) := by
    rw [lnChurchNumeral_succ]
    simpa [after, f, x, lnApp, lnAbs,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.close,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec_abs,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec_app,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec_bvar,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec_fvar,
      lnChurchNumeral_closeRec, lnChurchIter_closeX, lnChurchIter_closeF] using hcloseF
  exact (Relation.ReflTransGen.single hroot).trans hrest

private theorem skiToLN_s_red (x y z : Cslib.SKI) :
    LNBetaStar
      (skiToLN (Cslib.SKI.app (Cslib.SKI.app (Cslib.SKI.app .S x) y) z))
      (lnApp (lnApp (skiToLN x) (skiToLN z)) (lnApp (skiToLN y) (skiToLN z))) := by
  let x' := skiToLN x
  let y' := skiToLN y
  let z' := skiToLN z
  let s1 : LNTerm := .abs (.abs (.app (.app x' (.bvar 0)) (.app (.bvar 1) (.bvar 0))))
  let s2 : LNTerm := .abs (.app (.app x' (.bvar 0)) (.app y' (.bvar 0)))
  have h1 : LNFullBeta (lnApp (skiToLN .S) x') s1 := by
    simpa [s1, x', lnApp, lnAbs, lnOpen, skiToLN,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_abs,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar] using
      (lnBetaRoot (skiToLN_lc .S) (skiToLN_lc x))
  have hs1 : LNLocallyClosed s1 :=
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.step_lc_r h1
  have h2 : LNFullBeta (lnApp s1 y') s2 := by
    have hxOpen : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 1 y' x' = x' :=
      ln_openRec_eq_of_lcAt (by omega) (skiToLN_lcAt x)
    simpa [s1, s2, x', y', lnApp, lnAbs, lnOpen,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_abs,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar, hxOpen] using
      (lnBetaRoot hs1 (skiToLN_lc y))
  have hs2 : LNLocallyClosed s2 :=
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.step_lc_r h2
  have h3 : LNFullBeta (lnApp s2 z') (lnApp (lnApp x' z') (lnApp y' z')) := by
    have hxOpen : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0 z' x' = x' :=
      ln_openRec_eq_of_lcAt (by omega) (skiToLN_lcAt x)
    have hyOpen : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0 z' y' = y' :=
      ln_openRec_eq_of_lcAt (by omega) (skiToLN_lcAt y)
    simpa [s2, x', y', z', lnApp, lnAbs, lnOpen,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_abs,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar, hxOpen, hyOpen] using
      (lnBetaRoot hs2 (skiToLN_lc z))
  have p1 : LNBetaStar
      (lnApp (lnApp (lnApp (skiToLN .S) x') y') z')
      (lnApp (lnApp s1 y') z') := by
    exact Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_l_cong
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_l_cong
        (Relation.ReflTransGen.single h1) (skiToLN_lc y)) (skiToLN_lc z)
  have p2 : LNBetaStar (lnApp (lnApp s1 y') z') (lnApp s2 z') := by
    exact Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_l_cong
      (Relation.ReflTransGen.single h2) (skiToLN_lc z)
  change LNBetaStar (lnApp (lnApp (lnApp (skiToLN .S) x') y') z')
    (lnApp (lnApp x' z') (lnApp y' z'))
  exact p1.trans (p2.trans (Relation.ReflTransGen.single h3))

private theorem skiToLN_k_red (x y : Cslib.SKI) :
    LNBetaStar
      (skiToLN (Cslib.SKI.app (Cslib.SKI.app .K x) y))
      (skiToLN x) := by
  let x' := skiToLN x
  let y' := skiToLN y
  let k1 : LNTerm := .abs x'
  have h1 : LNFullBeta (lnApp (skiToLN .K) x') k1 := by
    simpa [k1, x', lnApp, lnAbs, lnOpen, skiToLN,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_abs,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar] using
      (lnBetaRoot (skiToLN_lc .K) (skiToLN_lc x))
  have hk1 : LNLocallyClosed k1 :=
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.step_lc_r h1
  have h2 : LNFullBeta (lnApp k1 y') x' := by
    have hxOpen : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0 y' x' = x' :=
      ln_openRec_eq_of_lcAt (by omega) (skiToLN_lcAt x)
    simpa [k1, x', y', lnApp, lnAbs, lnOpen,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_abs,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar, hxOpen] using
      (lnBetaRoot hk1 (skiToLN_lc y))
  have p1 : LNBetaStar (lnApp (lnApp (skiToLN .K) x') y') (lnApp k1 y') := by
    exact Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_l_cong
      (Relation.ReflTransGen.single h1) (skiToLN_lc y)
  change LNBetaStar (lnApp (lnApp (skiToLN .K) x') y') x'
  exact p1.trans (Relation.ReflTransGen.single h2)

private theorem skiToLN_i_red (x : Cslib.SKI) :
    LNBetaStar (skiToLN (Cslib.SKI.app .I x)) (skiToLN x) := by
  have h : LNFullBeta (lnApp (skiToLN .I) (skiToLN x)) (skiToLN x) := by
    simpa [lnApp, lnAbs, lnOpen, skiToLN,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_abs,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar] using
      (lnBetaRoot (skiToLN_lc .I) (skiToLN_lc x))
  change LNBetaStar (lnApp (skiToLN .I) (skiToLN x)) (skiToLN x)
  exact Relation.ReflTransGen.single h

/-- One SKI reduction step is simulated by a finite full-beta reduction. -/
private theorem skiRed_toLN {a b : Cslib.SKI} (h : Cslib.SKI.Red a b) :
    LNBetaStar (skiToLN a) (skiToLN b) := by
  induction h with
  | red_S x y z => exact skiToLN_s_red x y z
  | red_K x y => exact skiToLN_k_red x y
  | red_I x => exact skiToLN_i_red x
  | red_head x x' y _ ih =>
      exact Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_l_cong
        ih (skiToLN_lc y)
  | red_tail x y y' _ ih =>
      exact Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_r_cong
        ih (skiToLN_lc x)

/-- Every finite SKI reduction sequence is simulated by full beta reduction. -/
private theorem skiMRed_toLN {a b : Cslib.SKI}
    (h : Relation.ReflTransGen Cslib.SKI.Red a b) :
    LNBetaStar (skiToLN a) (skiToLN b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ step ih => exact ih.trans (skiRed_toLN step)

/-- Interpret a combinatory polynomial under a locally nameless environment. -/
private def polyLN {n : Nat} (P : Cslib.SKI.Polynomial n)
    (env : List LNTerm) (hlen : env.length = n) : LNTerm :=
  match P with
  | .term a => skiToLN a
  | .var i => env[i.val]'(by omega)
  | .app p q => .app (polyLN p env hlen) (polyLN q env hlen)

/-- Polynomial interpretations are insensitive to the proof of environment length. -/
private theorem polyLN_congr_env {n : Nat} (P : Cslib.SKI.Polynomial n)
    {env env' : List LNTerm} (heq : env = env')
    (hlen : env.length = n) (hlen' : env'.length = n) :
    polyLN P env hlen = polyLN P env' hlen' := by
  cases heq
  rfl

/-- Locally closed environments yield locally closed polynomial interpretations. -/
private theorem polyLN_lc {n : Nat} (P : Cslib.SKI.Polynomial n)
    (env : List LNTerm) (hlen : env.length = n)
    (henv : ∀ i : Fin n, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC
      (env[i.val]'(by omega))) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC (polyLN P env hlen) := by
  induction P with
  | term a => exact skiToLN_lc a
  | var i => exact henv i
  | app p q ihp ihq => exact .app ihp ihq

/-- Local closure at a larger binder depth follows from local closure at a smaller depth. -/
private theorem lnLcAt_mono {t : LNTerm} {i j : Nat} (hij : i ≤ j)
    (ht : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt i t = true) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt j t = true := by
  induction t generalizing i j with
  | bvar k => simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt] at ht ⊢; omega
  | fvar x => rfl
  | app l r ihl ihr =>
      simp only [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt, Bool.and_eq_true] at ht ⊢
      exact ⟨ihl hij ht.1, ihr hij ht.2⟩
  | abs b ih =>
      simpa only [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt] using
        ih (by omega) ht

/-- Polynomial interpretations preserve local closure at every binder depth. -/
private theorem polyLN_lcAt {n : Nat} (k : Nat) (P : Cslib.SKI.Polynomial n)
    (env : List LNTerm) (hlen : env.length = n)
    (henv : ∀ i : Fin n, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt k
      (env[i.val]'(by omega)) = true) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt k (polyLN P env hlen) = true := by
  induction P with
  | term a => exact lnLcAt_mono (Nat.zero_le k) (skiToLN_lcAt a)
  | var i => exact henv i
  | app p q ihp ihq =>
      simpa [polyLN, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt] using
        And.intro ihp ihq

/-- The locally nameless translation of the S-combinator abstracts its final argument. -/
private theorem lnS_abs (x y : LNTerm)
    (hx : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC x)
    (hy : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC y) :
    LNBetaStar (lnApp (lnApp (skiToLN .S) x) y)
      (lnAbs (lnApp (lnApp x (.bvar 0)) (lnApp y (.bvar 0)))) := by
  let s1 : LNTerm := .abs (.abs (.app (.app x (.bvar 0)) (.app (.bvar 1) (.bvar 0))))
  let s2 : LNTerm := .abs (.app (.app x (.bvar 0)) (.app y (.bvar 0)))
  have h1 : LNFullBeta (lnApp (skiToLN .S) x) s1 := by
    simpa [s1, skiToLN, lnApp, lnAbs, lnOpen,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_abs,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar] using
      (lnBetaRoot (skiToLN_lc .S) hx)
  have hs1 : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC s1 :=
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.step_lc_r h1
  have h2 : LNFullBeta (lnApp s1 y) s2 := by
    have hxAt : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt 0 x = true :=
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.lcAt_iff_LC _).mpr hx
    have hxOpen := ln_openRec_eq_of_lcAt (n := y) (k := 0) (i := 1) (by omega) hxAt
    simpa [s1, s2, lnApp, lnAbs, lnOpen,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_abs,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar, hxOpen] using
      (lnBetaRoot hs1 hy)
  have hp1 : LNBetaStar (lnApp (lnApp (skiToLN .S) x) y) (lnApp s1 y) :=
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_l_cong
      (Relation.ReflTransGen.single h1) hy
  exact hp1.trans (Relation.ReflTransGen.single h2)

/-- Opening the newly abstracted polynomial variable substitutes its environment entry. -/
private theorem polyLN_open_snoc {n : Nat} (P : Cslib.SKI.Polynomial (n + 1))
    (env : List LNTerm) (hlen : env.length = n)
    (henv : ∀ i : Fin n, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC
      (env[i.val]'(by omega))) (x : Nat) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar x)
      (polyLN P (env ++ [.bvar 0]) (by simp [hlen])) =
    polyLN P (env ++ [.fvar x]) (by simp [hlen]) := by
  induction P with
  | term a =>
      exact ln_openRec_eq_of_lcAt (n := .fvar x) (k := 0) (i := 0) (by omega)
        (skiToLN_lcAt a)
  | var i =>
      by_cases hi : i.val < n
      · have hAt : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt 0
            (env[i.val]'(by omega)) = true :=
          (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.lcAt_iff_LC _).mpr
            (henv ⟨i.val, hi⟩)
        have hopen := ln_openRec_eq_of_lcAt (n := .fvar x) (k := 0) (i := 0) (by omega) hAt
        simpa [polyLN, List.getElem_append_left, hlen, hi] using hopen
      · have hiEq : i.val = n := by omega
        simp [polyLN, List.getElem_append_right, hlen, hiEq,
          Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec]
  | app p q ihp ihq =>
      change (lnApp
          (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0
            (.fvar x) (polyLN p (env ++ [.bvar 0]) (by simp [hlen])))
          (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0
            (.fvar x) (polyLN q (env ++ [.bvar 0]) (by simp [hlen])))) =
        lnApp (polyLN p (env ++ [.fvar x]) (by simp [hlen]))
          (polyLN q (env ++ [.fvar x]) (by simp [hlen]))
      rw [ihp, ihq]

/-- Full beta reduction preserves local closure of its right endpoint. -/
private theorem lnBetaStar_lc_r {s t : LNTerm} (h : LNBetaStar s t)
    (hs : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC s) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC t := by
  induction h with
  | refl => exact hs
  | tail _ step ih =>
      exact Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.step_lc_r step

/-- Applying an abstracted polynomial to a fresh leaf instantiates its last variable. -/
private theorem polyElim_abs_apply {n : Nat} (P : Cslib.SKI.Polynomial (n + 1))
    (env : List LNTerm) (hlen : env.length = n)
    (henv : ∀ i : Fin n, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC
      (env[i.val]'(by omega))) (x : Nat)
    (h : LNBetaStar (polyLN P.elimVar env hlen)
      (.abs (polyLN P (env ++ [.bvar 0]) (by simp [hlen])))) :
    LNBetaStar (lnApp (polyLN P.elimVar env hlen)
      (.fvar x)) (polyLN P (env ++ [.fvar x]) (by simp [hlen])) := by
  let body := polyLN P (env ++ [.bvar 0]) (by simp [hlen])
  have hsrc : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC
      (polyLN P.elimVar env hlen) := polyLN_lc _ _ _ henv
  have hbodyAbs : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC (.abs body) :=
    lnBetaStar_lc_r h hsrc
  have happ :=
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_l_cong
      h (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC.fvar x)
  have hroot : LNFullBeta (lnApp (lnAbs body) (.fvar x)) (lnOpen body (.fvar x)) :=
    lnBetaRoot hbodyAbs (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC.fvar x)
  have hopen := polyLN_open_snoc P env hlen henv x
  have hroot' : LNFullBeta
      (lnApp (lnAbs body) (.fvar x))
      (polyLN P (env ++ [.fvar x]) (by simp [hlen])) := by
    rw [← hopen]
    exact hroot
  exact happ.trans (Relation.ReflTransGen.single hroot')

/-- Appending a locally closed term preserves local closure of each environment entry. -/
private theorem polyEnv_snoc_lc {n : Nat} (env : List LNTerm)
    (hlen : env.length = n)
    (henv : ∀ i : Fin n, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC
      (env[i.val]'(by omega))) (t : LNTerm)
    (ht : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC t) :
    ∀ i : Fin (n + 1), Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC
      ((env ++ [t])[i.val]'(by
        rw [List.length_append, List.length_singleton, hlen]
        exact i.isLt)) := by
  intro i
  have hiBound : i.val < n + 1 := i.isLt
  by_cases hi : i.val < n
  · have hget : (env ++ [t])[i.val]'(by
        rw [List.length_append, List.length_singleton, hlen]
        exact i.isLt) = env[i.val]'(by omega) := by
      simp [List.getElem_append_left, hlen, hi]
    rw [hget]
    exact henv ⟨i.val, hi⟩
  · have hiEq : i.val = n := by omega
    simpa [List.getElem_append_right, hlen, hiEq] using ht

/-- Bracket abstraction in SKI has the expected exact lambda normal form. -/
private theorem polyElim_abs {n : Nat} (P : Cslib.SKI.Polynomial (n + 1))
    (env : List LNTerm) (hlen : env.length = n)
    (henv : ∀ i : Fin n, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC
      (env[i.val]'(by omega))) :
    LNBetaStar (polyLN P.elimVar env hlen)
      (.abs (polyLN P (env ++ [.bvar 0]) (by simp [hlen]))) := by
  induction P with
  | term a =>
      have hroot : LNFullBeta (lnApp (skiToLN .K) (skiToLN a))
          (lnAbs (skiToLN a)) := by
        simpa [skiToLN, lnApp, lnAbs, lnOpen,
          Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
          Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_abs,
          Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar] using
          (lnBetaRoot (skiToLN_lc .K) (skiToLN_lc a))
      simpa [polyLN, Cslib.SKI.Polynomial.elimVar] using
        (Relation.ReflTransGen.single hroot)
  | var i =>
      by_cases hi : i.val < n
      · have henvLC : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC
            (env[i.val]'(by omega)) := henv ⟨i.val, hi⟩
        have hroot : LNFullBeta (lnApp (skiToLN .K) (env[i.val]'(by omega)))
            (lnAbs (env[i.val]'(by omega))) := by
          simpa [skiToLN, lnApp, lnAbs, lnOpen,
            Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
            Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_abs,
            Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar] using
            (lnBetaRoot (skiToLN_lc .K) henvLC)
        simpa [polyLN, Cslib.SKI.Polynomial.elimVar, hi, Nat.mod_eq_of_lt hi,
          List.getElem_append_left, hlen] using (Relation.ReflTransGen.single hroot)
      · have hiEq : i.val = n := by have hiBound := i.isLt; omega
        simpa [polyLN, skiToLN, Cslib.SKI.Polynomial.elimVar, hiEq,
          List.getElem_append_right, hlen] using
          (Relation.ReflTransGen.refl : LNBetaStar (.abs (.bvar 0)) (.abs (.bvar 0)))
  | app p q ihp ihq =>
      let a := polyLN p.elimVar env hlen
      let b := polyLN q.elimVar env hlen
      let aSub := polyLN p (env ++ [.bvar 0]) (by simp [hlen])
      let bSub := polyLN q (env ++ [.bvar 0]) (by simp [hlen])
      let aX (x : Nat) := polyLN p (env ++ [.fvar x]) (by simp [hlen])
      let bX (x : Nat) := polyLN q (env ++ [.fvar x]) (by simp [hlen])
      have haLC : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC a :=
        polyLN_lc _ _ _ henv
      have hbLC : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC b :=
        polyLN_lc _ _ _ henv
      have hS : LNBetaStar (lnApp (lnApp (skiToLN .S) a) b)
          (.abs (lnApp (lnApp a (.bvar 0)) (lnApp b (.bvar 0)))) :=
        lnS_abs a b haLC hbLC
      have henvX (x : Nat) : ∀ i : Fin (n + 1),
          Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC
            ((env ++ [.fvar x])[i.val]'(by
              rw [List.length_append, List.length_singleton, hlen]
              exact i.isLt)) :=
        polyEnv_snoc_lc env hlen henv (.fvar x)
          (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC.fvar x)
      have hbody : LNBetaStar
          (lnAbs (lnApp (lnApp a (.bvar 0)) (lnApp b (.bvar 0))))
          (lnAbs (lnApp aSub bSub)) :=
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_abs_cong ∅ (by
          intro x hx
          let aX' := aX x
          let bX' := bX x
          have haApp := polyElim_abs_apply p env hlen henv x ihp
          have hbApp := polyElim_abs_apply q env hlen henv x ihq
          have haXLC : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC aX' :=
            polyLN_lc p (env ++ [.fvar x]) (by simp [hlen]) (henvX x)
          have hbXLC : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC bX' :=
            polyLN_lc q (env ++ [.fvar x]) (by simp [hlen]) (henvX x)
          have hleft :=
            Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_l_cong
              haApp (.app hbLC (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC.fvar x))
          have hright :=
            Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_r_cong
              hbApp haXLC
          have hleftOpen :
              Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0 (.fvar x)
                (lnApp (lnApp a (.bvar 0)) (lnApp b (.bvar 0))) =
              lnApp (lnApp a (.fvar x)) (lnApp b (.fvar x)) := by
            have haAt : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt 0 a = true :=
              (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.lcAt_iff_LC _).mpr haLC
            have hbAt : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt 0 b = true :=
              (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.lcAt_iff_LC _).mpr hbLC
            have haOpen := ln_openRec_eq_of_lcAt (n := .fvar x) (k := 0) (i := 0) (by omega) haAt
            have hbOpen := ln_openRec_eq_of_lcAt (n := .fvar x) (k := 0) (i := 0) (by omega) hbAt
            simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec,
              Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
              Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar, haOpen, hbOpen]
          have hrightOpen :
              Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0 (.fvar x)
                (lnApp aSub bSub) = lnApp aX' bX' := by
            change lnApp
              (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0 (.fvar x) aSub)
              (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0 (.fvar x) bSub) = _
            rw [polyLN_open_snoc p env hlen henv x, polyLN_open_snoc q env hlen henv x]
          change LNBetaStar
            (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0 (.fvar x)
              (lnApp (lnApp a (.bvar 0)) (lnApp b (.bvar 0))))
            (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0 (.fvar x)
              (lnApp aSub bSub))
          rw [hleftOpen, hrightOpen]
          exact hleft.trans hright)
      simpa [polyLN, Cslib.SKI.Polynomial.elimVar, a, b, aSub, bSub, lnApp, lnAbs] using
        hS.trans hbody

/-- Abstract a listed sequence of fresh variables from left to right. -/
private def lnAbstractVars : List Nat → LNTerm → LNTerm
  | [], t => t
  | x :: xs, t => .abs
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec 0 x (lnAbstractVars xs t))

/-- Abstraction preserves finite full-beta reduction. -/
private theorem lnAbstractVars_redex (xs : List Nat) {s t : LNTerm}
    (h : LNBetaStar s t) : LNBetaStar (lnAbstractVars xs s) (lnAbstractVars xs t) := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
      simpa [lnAbstractVars] using
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_abs_close
          (x := x) ih)

/-- Free-variable environments corresponding to the order of polynomial binders. -/
private def polyVarEnv (n : Nat) : List LNTerm :=
  (List.range n).map (fun x => (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar x : LNTerm))

/-- Closing a variable absent from a term leaves the term unchanged. -/
private theorem ln_closeRec_eq_of_not_fv (k x : Nat) (t : LNTerm)
    (h : x ∉ Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv t) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec k x t = t := by
  induction t generalizing k with
  | bvar i => rfl
  | fvar y =>
      simp only [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv, Finset.mem_singleton] at h
      simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec, h]
  | app l r ihl ihr =>
      simp only [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv, Finset.mem_union, not_or] at h
      simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec, ihl k h.1, ihr k h.2]
  | abs b ih =>
      simp only [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv] at h
      simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec, ih (k + 1) h]

/-- The SKI translation is closed with respect to free variables. -/
private theorem skiToLN_fv (a : Cslib.SKI) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv (skiToLN a) = ∅ := by
  induction a with
  | S | K | I => simp [skiToLN, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv]
  | app f x ihf ihx => simp [skiToLN, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv, ihf, ihx]

/-- Polynomial interpretation preserves absence of an environment free variable. -/
private theorem polyLN_not_fv {n : Nat} (P : Cslib.SKI.Polynomial n)
    (env : List LNTerm) (hlen : env.length = n) (x : Nat)
    (hfree : ∀ i : Fin n, x ∉ Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv
      (env[i.val]'(by omega))) :
    x ∉ Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv (polyLN P env hlen) := by
  induction P with
  | term a =>
      have h := skiToLN_fv a
      simp [polyLN, h]
  | var i => exact hfree i
  | app p q ihp ihq =>
      simp only [polyLN, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv, Finset.mem_union, not_or]
      exact ⟨ihp, ihq⟩

/-- Closing the fresh final environment leaf yields its bound-variable representation. -/
private theorem polyLN_close_snoc {n : Nat} (P : Cslib.SKI.Polynomial (n + 1))
    (env : List LNTerm) (hlen : env.length = n) (x : Nat)
    (hfree : ∀ i : Fin n, x ∉ Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv
      (env[i.val]'(by omega))) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec 0 x
        (polyLN P (env ++ [.fvar x]) (by simp [hlen])) =
      polyLN P (env ++ [.bvar 0]) (by simp [hlen]) := by
  induction P with
  | term a =>
      have hnot : x ∉ Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv (skiToLN a) :=
        by simp [skiToLN_fv a]
      simpa [polyLN] using ln_closeRec_eq_of_not_fv 0 x (skiToLN a) hnot
  | var i =>
      by_cases hi : i.val < n
      · have hiNot := hfree ⟨i.val, hi⟩
        have hclose := ln_closeRec_eq_of_not_fv 0 x (env[i.val]'(by omega)) hiNot
        simpa [polyLN, List.getElem_append_left, hlen, hi] using hclose
      · have hiEq : i.val = n := by have hiBound := i.isLt; omega
        simp [polyLN, List.getElem_append_right, hlen, hiEq,
          Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec_fvar]
  | app p q ihp ihq =>
      change lnApp
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec 0 x
          (polyLN p (env ++ [.fvar x]) (by simp [hlen])))
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec 0 x
          (polyLN q (env ++ [.fvar x]) (by simp [hlen]))) =
        lnApp (polyLN p (env ++ [.bvar 0]) (by simp [hlen]))
          (polyLN q (env ++ [.bvar 0]) (by simp [hlen]))
      rw [ihp, ihq]

/-- Appending one abstracted variable nests it immediately inside the existing binders. -/
private theorem lnAbstractVars_append_singleton (xs : List Nat) (x : Nat) (t : LNTerm) :
    lnAbstractVars (xs ++ [x]) t =
      lnAbstractVars xs (.abs
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec 0 x t)) := by
  induction xs with
  | nil => simp [lnAbstractVars]
  | cons y ys ih => simp [lnAbstractVars, ih]

private theorem polyVarEnv_succ (n : Nat) :
    polyVarEnv (n + 1) = polyVarEnv n ++
      [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar n] := by
  simp [polyVarEnv, List.range_succ, List.map_append]

/-- A zero-arity polynomial translates exactly to its closed SKI term. -/
private theorem polyLN_zero_eq {P : Cslib.SKI.Polynomial 0} :
    polyLN P [] (by rfl) = skiToLN P.varFreeToSKI := by
  induction P with
  | term a => rfl
  | var i => exact Fin.elim0 i
  | app p q ihp ihq =>
      simp [polyLN, Cslib.SKI.Polynomial.varFreeToSKI,
        Cslib.SKI.Polynomial.eval, skiToLN, ihp, ihq]

/-- The SKI bracket-abstraction algorithm beta-normalizes to the corresponding lambda term. -/
private theorem polyToSKI_nf {n : Nat} (P : Cslib.SKI.Polynomial n) :
    LNBetaStar (skiToLN P.toSKI)
      (lnAbstractVars (List.range n)
        (polyLN P (polyVarEnv n) (by simp [polyVarEnv]))) := by
  induction n with
  | zero =>
      change LNBetaStar (skiToLN P.varFreeToSKI) (polyLN P [] (by rfl))
      rw [← polyLN_zero_eq (P := P)]
  | succ n ih =>
      let env := polyVarEnv n
      have hlen : env.length = n := by simp [env, polyVarEnv]
      have henvLC : ∀ i : Fin n, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC
          (env[i.val]'(by omega)) := by
        intro i
        simpa [env, polyVarEnv] using
          (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC.fvar i.val)
      have henvFresh : ∀ i : Fin n, n ∉
          Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv (env[i.val]'(by omega)) := by
        intro i
        simp [env, polyVarEnv]
        omega
      have hIH : LNBetaStar (skiToLN P.elimVar.toSKI)
          (lnAbstractVars (List.range n) (polyLN P.elimVar env hlen)) := by
        simpa [env, polyVarEnv] using (ih P.elimVar)
      have hElim : LNBetaStar (polyLN P.elimVar env hlen)
          (.abs (polyLN P (env ++ [.bvar 0]) (by simp [hlen]))) :=
        polyElim_abs P env hlen henvLC
      have hElimAbs := lnAbstractVars_redex (List.range n) hElim
      have hTarget :
          lnAbstractVars (List.range (n + 1))
            (polyLN P (polyVarEnv (n + 1)) (by simp [polyVarEnv])) =
          lnAbstractVars (List.range n)
            (.abs (polyLN P (env ++ [.bvar 0]) (by simp [hlen]))) := by
        have hEnvEq : polyVarEnv (n + 1) = env ++ [.fvar n] := by
          simpa [env] using polyVarEnv_succ n
        have hBodyEq := polyLN_congr_env P hEnvEq
          (by simp [polyVarEnv]) (by simp [hlen])
        rw [hBodyEq, List.range_succ, lnAbstractVars_append_singleton]
        rw [polyLN_close_snoc P env hlen n henvFresh]
      change LNBetaStar (skiToLN P.elimVar.toSKI)
        (lnAbstractVars (List.range (n + 1))
          (polyLN P (polyVarEnv (n + 1)) (by simp [polyVarEnv])))
      rw [hTarget]
      exact hIH.trans hElimAbs

/-- The translated SKI B combinator reduces to `λf g x. f (g x)`. -/
private theorem skiToLN_B_normalizes :
    LNBetaStar (skiToLN Cslib.SKI.B)
      (.abs (.abs (.abs (.app (.bvar 2) (.app (.bvar 1) (.bvar 0)))))) := by
  simpa [Cslib.SKI.B, Cslib.SKI.BPoly, polyVarEnv, lnAbstractVars, polyLN,
    List.range_succ, List.range_zero,
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec,
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec_fvar,
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec_abs,
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec_app] using
    (polyToSKI_nf Cslib.SKI.BPoly)

/-- The normalized B combinator applied twice forms the expected abstraction. -/
private theorem lnB_normalized_apply (f g : LNTerm)
    (hf : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC f)
    (hg : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC g) :
    LNBetaStar (lnApp (lnApp (skiToLN Cslib.SKI.B) f) g)
      (.abs (lnApp f (lnApp g (.bvar 0)))) := by
  let bnf : LNTerm := .abs (.abs (.abs (.app (.bvar 2) (.app (.bvar 1) (.bvar 0)))))
  let b1 : LNTerm := .abs (.abs (.app f (.app (.bvar 1) (.bvar 0))))
  let b2 : LNTerm := .abs (.app f (.app g (.bvar 0)))
  have hB := skiToLN_B_normalizes
  have hB1 :=
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_l_cong hB hf
  have hB2 :=
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_l_cong hB1 hg
  have hbnfLC : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC bnf :=
    lnBetaStar_lc_r skiToLN_B_normalizes (skiToLN_lc Cslib.SKI.B)
  have h1 : LNFullBeta (lnApp bnf f) b1 := by
    simpa [bnf, b1, lnApp, lnAbs, lnOpen,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_abs,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar] using
      (lnBetaRoot hbnfLC hf)
  have hb1LC : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC b1 :=
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.step_lc_r h1
  have h2 : LNFullBeta (lnApp b1 g) b2 := by
    have hfAt : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt 0 f = true :=
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.lcAt_iff_LC _).mpr hf
    have hfOpen := ln_openRec_eq_of_lcAt (n := g) (k := 0) (i := 1) (by omega) hfAt
    simpa [b1, b2, lnApp, lnAbs, lnOpen,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_abs,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar, hfOpen] using
      (lnBetaRoot hb1LC hg)
  have hCong : LNBetaStar (lnApp (lnApp bnf f) g) (lnApp b1 g) :=
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_l_cong
      (Relation.ReflTransGen.single h1) hg
  exact hB2.trans (hCong.trans (Relation.ReflTransGen.single h2))

/-- The translated SKI successor reduces to the canonical lambda successor. -/
private theorem skiToLN_succ_normalizes :
    LNBetaStar (skiToLN Cslib.SKI.Succ) lnChurchSucc := by
  let succBody : LNTerm := .abs (.abs
    (.app (.app (skiToLN Cslib.SKI.B) (.bvar 0)) (.app (.bvar 1) (.bvar 0))))
  have hroot : LNFullBeta (skiToLN Cslib.SKI.Succ) succBody := by
    simpa [Cslib.SKI.Succ, skiToLN, succBody, lnApp, lnAbs, lnOpen,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_abs,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar] using
      (lnBetaRoot (skiToLN_lc .S) (skiToLN_lc Cslib.SKI.B))
  have hInner (y : Nat) : LNBetaStar
      (.abs (.app (.app (skiToLN Cslib.SKI.B) (.bvar 0))
        (.app (.fvar y) (.bvar 0))))
      (.abs (.abs (.app (.bvar 1)
        (.app (.app (.fvar y) (.bvar 1)) (.bvar 0))))) := by
    apply Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_abs_cong ∅
    intro z hz
    have hBAt : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt 0
        (skiToLN Cslib.SKI.B) = true := skiToLN_lcAt Cslib.SKI.B
    have hBOpen := ln_openRec_eq_of_lcAt (n := .fvar z) (k := 0) (i := 0) (by omega) hBAt
    have hSourceOpen :
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0 (.fvar z)
          (.app (.app (skiToLN Cslib.SKI.B) (.bvar 0))
            (.app (.fvar y) (.bvar 0))) =
        .app (.app (skiToLN Cslib.SKI.B) (.fvar z)) (.app (.fvar y) (.fvar z)) := by
      simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar,
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_fvar, hBOpen]
    have hTargetOpen :
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0 (.fvar z)
          (.abs (.app (.bvar 1)
            (.app (.app (.fvar y) (.bvar 1)) (.bvar 0)))) =
        .abs (.app (.fvar z) (.app (.app (.fvar y) (.fvar z)) (.bvar 0))) := by
      simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_abs,
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar,
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_fvar]
    change LNBetaStar
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0 (.fvar z)
        (.app (.app (skiToLN Cslib.SKI.B) (.bvar 0)) (.app (.fvar y) (.bvar 0))))
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0 (.fvar z)
        (.abs (.app (.bvar 1) (.app (.app (.fvar y) (.bvar 1)) (.bvar 0)))))
    rw [hSourceOpen, hTargetOpen]
    exact lnB_normalized_apply (.fvar z) (.app (.fvar y) (.fvar z))
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC.fvar z)
      (.app (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC.fvar y)
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC.fvar z))
  have hOuter : LNBetaStar succBody lnChurchSucc := by
    apply Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_abs_cong ∅
    intro y hy
    have hBAt : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt 0
        (skiToLN Cslib.SKI.B) = true := skiToLN_lcAt Cslib.SKI.B
    have hBOpen := ln_openRec_eq_of_lcAt (n := .fvar y) (k := 0) (i := 1) (by omega) hBAt
    simpa [succBody, lnChurchSucc,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_abs,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar, hBOpen] using hInner y
  exact (Relation.ReflTransGen.single hroot).trans hOuter

/-- The translated SKI zero reduces to the canonical zero numeral. -/
private theorem skiToLN_zero_normalizes :
    LNBetaStar (skiToLN Cslib.SKI.Zero) (lnChurchNumeral 0) := by
  have hroot : LNFullBeta (skiToLN Cslib.SKI.Zero) (lnChurchNumeral 0) := by
    simpa [Cslib.SKI.Zero, skiToLN, lnChurchNumeral, lnChurchIter, lnApp, lnAbs, lnOpen,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_abs,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar] using
      (lnBetaRoot (skiToLN_lc .K) (skiToLN_lc .I))
  exact Relation.ReflTransGen.single hroot

/-- Every Cslib SKI Church numeral reduces to the canonical LN numeral. -/
private theorem skiToLN_toChurch (n : Nat) :
    LNBetaStar (skiToLN (Cslib.SKI.toChurch n)) (lnChurchNumeral n) := by
  induction n with
  | zero => simpa [Cslib.SKI.toChurch_zero] using skiToLN_zero_normalizes
  | succ n ih =>
      change LNBetaStar
        (lnApp (skiToLN Cslib.SKI.Succ) (skiToLN (Cslib.SKI.toChurch n)))
        (lnChurchNumeral (n + 1))
      have hSucc :=
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_l_cong
          skiToLN_succ_normalizes (skiToLN_lc (Cslib.SKI.toChurch n))
      have hArg :=
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_r_cong
          ih lnChurchSucc_lc
      exact hSucc.trans (hArg.trans (lnChurchSucc_apply n))

/-- The locally nameless simply typed lambda-calculus typing judgment. -/
abbrev LNTyping (Γ : LNContext) (t : LNTerm) (A : LNType) : Prop :=
  Cslib.LambdaCalculus.LocallyNameless.Stlc.Typing Γ t A

/-- Beta-reduction on untyped lambda terms is confluent, modulo alpha-equivalence. -/
@[book_ref "ch07-thm-church-rosser"]
theorem church_rosser : Relation.Confluent LNFullBeta :=
  Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.confluent_fullBeta

/-- Any two beta-normal reducts of one term are alpha-equivalent. -/
@[book_ref "ch07-cor-normal-unique-untyped"]
theorem normal_forms_unique {t u v : LNTerm}
    (htu : Relation.ReflTransGen LNFullBeta t u)
    (htv : Relation.ReflTransGen LNFullBeta t v)
    (hu : Relation.Normal LNFullBeta u) (hv : Relation.Normal LNFullBeta v) : u = v := by
  obtain ⟨w, huw, hvw⟩ := church_rosser htu htv
  exact (Relation.Normal.reflTransGen_eq hu huw).trans
    (Relation.Normal.reflTransGen_eq hv hvw).symm


/-- Run an SKI program on a numeral and observe its Church output at successor and zero. -/
private def lnSKIWrapper (t : Cslib.SKI) : LNTerm :=
  .abs (.app (.app (.app (skiToLN t) (.bvar 0)) (skiToLN Cslib.SKI.Succ))
    (skiToLN Cslib.SKI.Zero))

/-- The SKI wrapper is closed. -/
private theorem lnSKIWrapper_closed (t : Cslib.SKI) : LNClosed (lnSKIWrapper t) := by
  constructor
  · have ht := lnLcAt_mono (t := skiToLN t) (i := 0) (j := 1) (by omega) (skiToLN_lcAt t)
    have hs := lnLcAt_mono (t := skiToLN Cslib.SKI.Succ) (i := 0) (j := 1) (by omega)
      (skiToLN_lcAt Cslib.SKI.Succ)
    have hz := lnLcAt_mono (t := skiToLN Cslib.SKI.Zero) (i := 0) (j := 1) (by omega)
      (skiToLN_lcAt Cslib.SKI.Zero)
    apply (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.lcAt_iff_LC _).mp
    simp [lnSKIWrapper, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt, ht, hs, hz]
  · simp [lnSKIWrapper, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv, skiToLN_fv]

/-- Cslib's iterated successor on zero is its canonical SKI numeral. -/
private theorem skiChurch_succ_zero_eq_toChurch (n : Nat) :
    Cslib.SKI.Church n Cslib.SKI.Succ Cslib.SKI.Zero = Cslib.SKI.toChurch n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Cslib.SKI.Church, Cslib.SKI.toChurch, ih]

/-- Defined outputs of an SKI-computable function normalize to canonical LN numerals. -/
private theorem lnSKIWrapper_defined_output {t : Cslib.SKI} {f : Nat →. Nat}
    (hcomp : Cslib.SKI.Computes t f) {n m : Nat} (hm : m ∈ f n) :
    LNBetaStar (lnApp (lnSKIWrapper t) (lnChurchNumeral n)) (lnChurchNumeral m) := by
  have hchurch := hcomp n (Cslib.SKI.toChurch n) (Cslib.SKI.toChurch_correct n) m hm
  have hskired : Relation.ReflTransGen Cslib.SKI.Red
      (Cslib.SKI.app (Cslib.SKI.app (Cslib.SKI.app t (Cslib.SKI.toChurch n)) Cslib.SKI.Succ)
        Cslib.SKI.Zero)
      (Cslib.SKI.Church m Cslib.SKI.Succ Cslib.SKI.Zero) := by
    exact hchurch Cslib.SKI.Succ Cslib.SKI.Zero
  have hchurchOut : LNBetaStar
      (skiToLN (Cslib.SKI.Church m Cslib.SKI.Succ Cslib.SKI.Zero)) (lnChurchNumeral m) := by
    rw [skiChurch_succ_zero_eq_toChurch]
    exact skiToLN_toChurch m
  have hfromSKI : LNBetaStar
      (lnApp (lnApp (lnApp (skiToLN t) (skiToLN (Cslib.SKI.toChurch n)))
        (skiToLN Cslib.SKI.Succ)) (skiToLN Cslib.SKI.Zero)) (lnChurchNumeral m) := by
    exact (skiMRed_toLN hskired).trans hchurchOut
  have hinput := skiToLN_toChurch n
  have hinput1 := Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_r_cong
    hinput (skiToLN_lc t)
  have hinput2 := Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_l_cong
    hinput1 (skiToLN_lc Cslib.SKI.Succ)
  have hinput3 := Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBeta.redex_app_l_cong
    hinput2 (skiToLN_lc Cslib.SKI.Zero)
  have hroot : LNFullBeta
      (lnApp (lnSKIWrapper t) (lnChurchNumeral n))
      (lnApp (lnApp (lnApp (skiToLN t) (lnChurchNumeral n))
        (skiToLN Cslib.SKI.Succ)) (skiToLN Cslib.SKI.Zero)) := by
    have hProgOpen := ln_openRec_eq_of_lcAt (k := 0) (i := 0)
      (n := lnChurchNumeral n) (by omega) (skiToLN_lcAt t)
    have hSuccOpen := ln_openRec_eq_of_lcAt (k := 0) (i := 0)
      (n := lnChurchNumeral n) (by omega) (skiToLN_lcAt Cslib.SKI.Succ)
    have hZeroOpen := ln_openRec_eq_of_lcAt (k := 0) (i := 0)
      (n := lnChurchNumeral n) (by omega) (skiToLN_lcAt Cslib.SKI.Zero)
    have hrootBeta := lnBetaRoot (lnSKIWrapper_closed t).1 (lnChurchNumeral_lc n)
    simpa [lnSKIWrapper, lnOpen, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar,
      hProgOpen, hSuccOpen, hZeroOpen] using hrootBeta
  obtain ⟨w, hactual, hnormal⟩ := church_rosser hinput3 hfromSKI
  have hw : w = lnChurchNumeral m :=
    (Relation.Normal.reflTransGen_eq (lnChurchNumeral_normal m) hnormal).symm
  subst w
  exact (Relation.ReflTransGen.single hroot).trans hactual
/-- Capture-avoiding substitution preserves simple typing in the locally nameless calculus. -/
@[book_ref "ch07-lem-substitution"]
theorem substitution_lemma {Γ : LNContext} {x : Nat} {A B : LNType}
    {t s : LNTerm} (ht : LNTyping (⟨x, A⟩ :: Γ) t B) (hs : LNTyping Γ s A) :
    LNTyping Γ (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.subst t x s) B :=
  Cslib.LambdaCalculus.LocallyNameless.Stlc.Typing.typing_subst_head ht hs

/-- One full beta step preserves the type of a simply typed term. -/
@[book_ref "ch07-thm-subject-reduction"]
theorem subject_reduction {Γ : LNContext} {t t' : LNTerm} {A : LNType}
    (hstep : LNFullBeta t t') (ht : LNTyping Γ t A) : LNTyping Γ t' A :=
  Cslib.LambdaCalculus.LocallyNameless.Stlc.FullBeta.preservation hstep ht

/-- A closed well-typed term and each of its reducts are well-typed and make progress. -/
@[book_ref "ch07-cor-type-safety"]
theorem closed_term_type_safety {t u : LNTerm} {A : LNType}
    (ht : LNTyping [] t A) (hred : Relation.ReflTransGen LNFullBeta t u) :
    LNTyping [] u A ∧
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.Value u ∨
        ∃ u', LNFullBeta u u') := by
  have hu : LNTyping [] u A := by
    induction hred with
    | refl => exact ht
    | tail _ step ih => exact subject_reduction step ih
  exact ⟨hu, Cslib.LambdaCalculus.LocallyNameless.Stlc.FullBeta.progress hu⟩

/-- Every simply typed locally nameless term reaches a beta-normal form. -/
@[book_ref "ch07-thm-weak-normalization"]
theorem weak_normalization {Γ : LNContext} {t : LNTerm} {A : LNType}
    (ht : LNTyping Γ t A) :
    ∃ u, Relation.ReflTransGen LNFullBeta t u ∧ Relation.Normal LNFullBeta u :=
  Relation.SN.normalizable
    (Cslib.LambdaCalculus.LocallyNameless.Stlc.strong_norm ht)

/-- Natural deduction for implication over a context assigning each assumption a distinct variable. -/
inductive ImpDerivable : Ctx → Ty → Prop
  | hyp {Γ : Ctx} {x : Nat} {A : Ty} : Γ x = some A → ImpDerivable Γ A
  | impI {Γ : Ctx} {x : Nat} {A B : Ty} :
      ImpDerivable (Ctx.update Γ x A) B → ImpDerivable Γ (Ty.arr A B)
  | impE {Γ : Ctx} {A B : Ty} :
      ImpDerivable Γ (Ty.arr A B) → ImpDerivable Γ A → ImpDerivable Γ B

/-- The implicational natural-deduction derivations are exactly simple-type inhabitants. -/
@[book_ref "ch07-thm-props-as-types"]
theorem props_as_types (Γ : Ctx) (A : Ty) :
    ImpDerivable Γ A ↔ ∃ t : Term, HasType Γ t A := by
  constructor
  · intro h
    induction h with
    | hyp hx => exact ⟨Term.var _, HasType.var hx⟩
    | impI _ ih =>
        obtain ⟨t, ht⟩ := ih
        exact ⟨Term.lam _ t, HasType.lam ht⟩
    | impE _ _ ihf iha =>
        obtain ⟨f, hf⟩ := ihf
        obtain ⟨a, ha⟩ := iha
        exact ⟨Term.app f a, HasType.app hf ha⟩
  · rintro ⟨t, h⟩
    induction h with
    | var hx => exact ImpDerivable.hyp hx
    | lam hb ih => exact ImpDerivable.impI ih
    | app hf ha ihf iha => exact ImpDerivable.impE ihf iha

/-- Interpret the distinguished atomic bottom as false and all other atoms as true. -/
def ImpSem : Ty → Prop
  | .base 0 => False
  | .base _ => True
  | .arr A B => ImpSem A → ImpSem B

/-- A context is realized when each assigned formula is true in the interpretation. -/
def ImpContextRealizes (Γ : Ctx) : Prop :=
  ∀ x A, Γ x = some A → ImpSem A

/-- Implicational natural deduction is sound for every intuitionistic proposition interpretation. -/
theorem impDerivable_sound {Γ : Ctx} {A : Ty} (h : ImpDerivable Γ A)
    (realizes : ImpContextRealizes Γ) : ImpSem A := by
  induction h with
  | hyp hx => exact realizes _ _ hx
  | @impI Γ' x A' B' hbody ih =>
      intro hA
      apply ih
      intro y B hy
      by_cases hxy : y = x
      · subst y
        simp [Ctx.update] at hy
        cases hy
        exact hA
      · exact realizes y B (by simpa [Ctx.update, hxy] using hy)
  | impE _ _ ihf iha => exact ihf realizes (iha realizes)

/-- The distinguished primitive bottom type and its consistency consequences. -/

def bottomType : Ty := Ty.base 0

private theorem no_closed_bottom_derivation : ¬ ImpDerivable emptyContext bottomType := by
  intro h
  have hfalse : ImpSem bottomType := impDerivable_sound h (by
    intro x A hx
    simp [emptyContext] at hx)
  simp [bottomType, ImpSem] at hfalse

/-- No closed term inhabits bottom; implication-only intuitionistic logic is consistent. -/
@[book_ref "ch07-cor-consistency"]
theorem constructive_consistency :
    (¬ ∃ t : Term, HasType emptyContext t bottomType) ∧
    (¬ ImpDerivable emptyContext bottomType) ∧
    ∀ A : Ty,
      ¬ (ImpDerivable emptyContext A ∧
        ImpDerivable emptyContext (Ty.arr A bottomType)) := by
  refine ⟨?_, no_closed_bottom_derivation, ?_⟩
  · rintro ⟨t, ht⟩
    exact no_closed_bottom_derivation
      ((props_as_types emptyContext bottomType).mpr ⟨t, ht⟩)
  · intro A h
    exact no_closed_bottom_derivation (ImpDerivable.impE h.2 h.1)

/-- A syntax-tree size that ignores the values of variable indices. -/
private def lnTermNodeCount : LNTerm → Nat
  | .bvar _ => 1
  | .fvar _ => 1
  | .abs t => lnTermNodeCount t + 1
  | .app l r => lnTermNodeCount l + lnTermNodeCount r + 1

private theorem lnTermNodeCount_openRec_fvar (i x : Nat) (t : LNTerm) :
    lnTermNodeCount
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec i
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar x) t) =
      lnTermNodeCount t := by
  induction t generalizing i with
  | bvar k =>
      simp only [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar]
      split <;> rfl
  | fvar y =>
      simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec, lnTermNodeCount]
  | abs t ih =>
      simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec, lnTermNodeCount, ih]
  | app l r ihl ihr =>
      simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec, lnTermNodeCount, ihl, ihr]

private def lnFreshNat (t : LNTerm) : Nat :=
  (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv t).sup id + 1

/-- A deterministic full-leftmost beta step, bounded by the structural fuel. -/
private def lnLeftmostStepFuel : Nat → LNTerm → Option LNTerm
  | 0, _ => none
  | fuel + 1, .bvar _ => none
  | fuel + 1, .fvar _ => none
  | fuel + 1, .abs body =>
      let x := lnFreshNat body
      (lnLeftmostStepFuel fuel
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0
          (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar x) body)).map
        (fun body' => Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.abs
          (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec 0 x body'))
  | fuel + 1, .app (.bvar k) arg =>
      (lnLeftmostStepFuel fuel arg).map (.app (.bvar k))
  | fuel + 1, .app (.fvar x) arg =>
      (lnLeftmostStepFuel fuel arg).map (.app (.fvar x))
  | fuel + 1, .app (.abs body) arg =>
      some (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0 arg body)
  | fuel + 1, .app (.app fn₁ fn₂) arg =>
      match lnLeftmostStepFuel fuel (.app fn₁ fn₂) with
      | some fn' => some (.app fn' arg)
      | none => (lnLeftmostStepFuel fuel arg).map (.app (.app fn₁ fn₂))

private def lnLeftmostStep? (t : LNTerm) : Option LNTerm :=
  lnLeftmostStepFuel (lnTermNodeCount t) t

private theorem lnLeftmostStepFuel_none_iff_betaNormal (fuel : Nat)
    (t : LNTerm) (hsize : lnTermNodeCount t ≤ fuel) :
    lnLeftmostStepFuel fuel t = none ↔
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaNormal t := by
  induction fuel generalizing t with
  | zero =>
      have hpos : 0 < lnTermNodeCount t := by
        cases t <;> simp [lnTermNodeCount]
      omega
  | succ fuel ih =>
      cases t with
      | bvar k =>
          simp [lnLeftmostStepFuel,
            Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaNormal,
            Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes]
      | fvar x =>
          simp [lnLeftmostStepFuel,
            Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaNormal,
            Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes]
      | abs body =>
          let x := lnFreshNat body
          let openBody := Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0
            (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar x) body
          have hbody : lnTermNodeCount body ≤ fuel := by
            simp [lnTermNodeCount] at hsize
            omega
          have hopen : lnTermNodeCount openBody ≤ fuel := by
            rw [lnTermNodeCount_openRec_fvar]
            exact hbody
          have hcount : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes openBody =
              Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes body := by
            exact Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes_openRec_fvar
              body 0 x
          change (lnLeftmostStepFuel fuel openBody).map
              (fun body' => Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.abs
                (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec 0 x body')) = none ↔
              Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes body = 0
          constructor
          · intro hnone
            have hrec : lnLeftmostStepFuel fuel openBody = none := by simpa using hnone
            have hnormal := (ih openBody hopen).mp hrec
            change Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes openBody = 0 at hnormal
            rw [hcount] at hnormal
            exact hnormal
          · intro hnormal
            have hrec : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaNormal openBody := by
              change Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes openBody = 0
              rw [hcount]
              exact hnormal
            have hnone := (ih openBody hopen).mpr hrec
            simpa using hnone
      | app fn arg =>
          cases fn with
          | bvar k =>
              have harg : lnTermNodeCount arg ≤ fuel := by
                simp [lnTermNodeCount] at hsize
                omega
              simpa [lnLeftmostStepFuel,
                Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaNormal,
                Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes] using
                (ih arg harg)
          | fvar x =>
              have harg : lnTermNodeCount arg ≤ fuel := by
                simp [lnTermNodeCount] at hsize
                omega
              simpa [lnLeftmostStepFuel,
                Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaNormal,
                Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes] using
                (ih arg harg)
          | abs body =>
              simp [lnLeftmostStepFuel,
                Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaNormal,
                Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes]
          | app fn₁ fn₂ =>
              have hfn : lnTermNodeCount (.app fn₁ fn₂) ≤ fuel := by
                simp [lnTermNodeCount] at hsize ⊢
                omega
              have harg : lnTermNodeCount arg ≤ fuel := by
                simp [lnTermNodeCount] at hsize
                omega
              constructor
              · intro hnone
                cases hfnStep : lnLeftmostStepFuel fuel (.app fn₁ fn₂) with
                | some fn' => simp [lnLeftmostStepFuel, hfnStep] at hnone
                | none =>
                    have hargNone : lnLeftmostStepFuel fuel arg = none := by
                      simpa [lnLeftmostStepFuel, hfnStep] using hnone
                    have hfnNormal := (ih (.app fn₁ fn₂) hfn).mp hfnStep
                    have hargNormal := (ih arg harg).mp hargNone
                    change Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes
                        (.app fn₁ fn₂) +
                        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes arg = 0
                    exact Nat.add_eq_zero.mpr ⟨hfnNormal, hargNormal⟩
              · intro hnormal
                have ⟨_, hfnNormal, hargNormal⟩ :=
                  Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaNormal.app_inv hnormal
                have hfnNone := (ih (.app fn₁ fn₂) hfn).mpr hfnNormal
                have hargNone := (ih arg harg).mpr hargNormal
                simpa [lnLeftmostStepFuel, hfnNone, hargNone]

private theorem lnLeftmostStep_none_iff_betaNormal (t : LNTerm) :
    lnLeftmostStep? t = none ↔
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaNormal t :=
  lnLeftmostStepFuel_none_iff_betaNormal (lnTermNodeCount t) t le_rfl

private theorem lnFreshNat_not_mem (t : LNTerm) :
    lnFreshNat t ∉ Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv t := by
  change (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv t).sup id + 1 ∉
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv t
  intro hx
  have hxle :
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv t).sup
          (fun n : Nat => n) + 1 ≤
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv t).sup
          (fun n : Nat => n) := by
    exact Finset.le_sup (f := fun n : Nat => n) hx
  omega

private theorem lnOpenAbs_lc (body : LNTerm) (x : Nat)
    (h : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC (.abs body)) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar x) body) := by
  apply (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.lcAt_iff_LC _).mp
  rw [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.lcAt_openRec_iff_lcAt
    body (.fvar x) 0 (by simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt])]
  have hAt : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt 1 body = true := by
    have h0 := (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.lcAt_iff_LC _).mpr h
    simpa [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LcAt] using h0
  simpa using hAt

private theorem lnLeftmostStepFuel_sound (fuel : Nat) (t u : LNTerm)
    (hsize : lnTermNodeCount t ≤ fuel)
    (hlc : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC t)
    (hstep : lnLeftmostStepFuel fuel t = some u) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt 0 t u := by
  induction fuel generalizing t u with
  | zero =>
      simp [lnLeftmostStepFuel] at hstep
  | succ fuel ih =>
      cases t with
      | bvar k => simp [lnLeftmostStepFuel] at hstep
      | fvar x => simp [lnLeftmostStepFuel] at hstep
      | abs body =>
          let x := lnFreshNat body
          let openBody := Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0
            (.fvar x) body
          have hbodySize : lnTermNodeCount body ≤ fuel := by
            simp [lnTermNodeCount] at hsize
            omega
          have hopenSize : lnTermNodeCount openBody ≤ fuel := by
            rw [lnTermNodeCount_openRec_fvar]
            exact hbodySize
          have hopenLC := lnOpenAbs_lc body x hlc
          change (lnLeftmostStepFuel fuel openBody).map
              (fun body' => Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.abs
                (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec 0 x body')) = some u at hstep
          cases hbodyStep : lnLeftmostStepFuel fuel openBody with
          | none => simp [hbodyStep] at hstep
          | some body' =>
              simp [hbodyStep] at hstep
              cases hstep
              have hbodyBeta := ih openBody body' hopenSize hopenLC hbodyStep
              have hclose : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec 0 x openBody = body := by
                simpa [openBody] using
                  (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open_close x body 0
                    (lnFreshNat_not_mem body)).symm
              have hAbsBeta :=
                Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt.abs_close
                  (x := x) hbodyBeta hopenLC
              simpa [hclose] using hAbsBeta
      | app fn arg =>
          cases fn with
          | bvar k =>
              cases hlc with
              | app hfn _ => cases hfn
          | fvar x =>
              cases hlc with
              | app _ harg =>
                  have hargSize : lnTermNodeCount arg ≤ fuel := by
                    simp [lnTermNodeCount] at hsize
                    omega
                  change (lnLeftmostStepFuel fuel arg).map (.app (.fvar x)) = some u at hstep
                  cases hargStep : lnLeftmostStepFuel fuel arg with
                  | none => simp [hargStep] at hstep
                  | some arg' =>
                      have hargBeta := ih arg arg' hargSize harg hargStep
                      simp [hargStep] at hstep
                      cases hstep
                      have hAppBeta :=
                        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt.appNoAbsR
                          (N := .fvar x) hargBeta (by intro h; cases h)
                      simpa [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes] using hAppBeta
          | abs body =>
              cases hlc with
              | app hfn harg =>
                  change some (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0 arg body) = some u at hstep
                  cases hstep
                  exact Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt.outer hfn harg
          | app fn₁ fn₂ =>
              cases hlc with
              | app hfn harg =>
                  have hfnSize : lnTermNodeCount (.app fn₁ fn₂) ≤ fuel := by
                    simp [lnTermNodeCount] at hsize ⊢
                    omega
                  have hargSize : lnTermNodeCount arg ≤ fuel := by
                    simp [lnTermNodeCount] at hsize
                    omega
                  change (match lnLeftmostStepFuel fuel (.app fn₁ fn₂) with
                    | some fn' => some (.app fn' arg)
                    | none => (lnLeftmostStepFuel fuel arg).map (.app (.app fn₁ fn₂))) = some u at hstep
                  cases hfnStep : lnLeftmostStepFuel fuel (.app fn₁ fn₂) with
                  | some fn' =>
                      have hfnBeta := ih (.app fn₁ fn₂) fn' hfnSize hfn hfnStep
                      simp [hfnStep] at hstep
                      cases hstep
                      exact Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt.appNoAbsL
                        hfnBeta (by intro h; cases h)
                  | none =>
                      have hfnNormal :=
                        (lnLeftmostStepFuel_none_iff_betaNormal fuel (.app fn₁ fn₂) hfnSize).mp hfnStep
                      change Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes
                        (.app fn₁ fn₂) = 0 at hfnNormal
                      cases hargStep : lnLeftmostStepFuel fuel arg with
                      | none => simp [hfnStep, hargStep] at hstep
                      | some arg' =>
                          have hargBeta := ih arg arg' hargSize harg hargStep
                          simp [hfnStep, hargStep] at hstep
                          cases hstep
                          have hAppBeta :=
                            Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt.appNoAbsR
                              (N := .app fn₁ fn₂) hargBeta (by intro h; cases h)
                          simpa [hfnNormal] using hAppBeta

private def lnTermCode : LNTerm → Nat
  | .bvar i => 4 * i
  | .fvar x => 4 * x + 1
  | .abs t => 4 * lnTermCode t + 2
  | .app l r =>
      4 * Nat.pair (lnTermCode l) (lnTermCode r) + 3

private def lnTermOfCode : Nat → LNTerm
  | 0 => .bvar 0
  | 1 => .fvar 0
  | 2 => .abs (.bvar 0)
  | 3 => .app (.bvar 0) (.bvar 0)
  | n + 4 =>
      let m := n.div2.div2
      match n.bodd, n.div2.bodd with
      | false, false => .bvar (m + 1)
      | true, false => .fvar (m + 1)
      | false, true => .abs (lnTermOfCode (m + 1))
      | true, true =>
          let p := Nat.unpair (m + 1)
          .app (lnTermOfCode p.1) (lnTermOfCode p.2)
termination_by n => n
decreasing_by
  all_goals
    simp_wf
    have hm : n.div2.div2 ≤ n :=
      (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
    have hp1 : (Nat.unpair (n.div2.div2 + 1)).1 ≤ n.div2.div2 + 1 :=
      Nat.unpair_left_le _
    have hp2 : (Nat.unpair (n.div2.div2 + 1)).2 ≤ n.div2.div2 + 1 :=
      Nat.unpair_right_le _
    omega

private theorem lnCodeBits (n : Nat) :
    n + 4 = 4 * (n.div2.div2 + 1) +
      (if n.div2.bodd then 2 else 0) + (if n.bodd then 1 else 0) := by
  have h1 := Nat.bodd_add_div2 n
  have h2 := Nat.bodd_add_div2 n.div2
  cases hb : n.bodd <;> cases hb' : n.div2.bodd <;>
    simp [hb, hb'] at h1 h2 ⊢ <;> omega

private theorem lnTermCode_ofCode (n : Nat) : lnTermCode (lnTermOfCode n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n < 4
      · interval_cases n <;> simp [lnTermOfCode, lnTermCode, Nat.pair]
      · have hn4 : 4 ≤ n := by omega
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
        let m := k.div2.div2
        have hmle : m ≤ k :=
          (Nat.div_le_self _ _).trans (Nat.div_le_self _ _)
        have hm : m + 1 < k + 4 := by omega
        have hbits : k + 4 =
            4 * (m + 1) + (if k.div2.bodd then 2 else 0) + (if k.bodd then 1 else 0) := by
          simpa [m] using lnCodeBits k
        cases hb : k.bodd <;> cases hb' : k.div2.bodd
        · have hbits0 : k + 4 = 4 * (m + 1) := by simpa [hb, hb'] using hbits
          simp only [lnTermOfCode, hb, hb', lnTermCode]
          exact hbits0.symm
        · have hbits2 : k + 4 = 4 * (m + 1) + 2 := by simpa [hb, hb'] using hbits
          simp only [lnTermOfCode, hb, hb', lnTermCode]
          rw [ih (m + 1) hm]
          exact hbits2.symm
        · have hbits1 : k + 4 = 4 * (m + 1) + 1 := by simpa [hb, hb'] using hbits
          simp only [lnTermOfCode, hb, hb', lnTermCode]
          exact hbits1.symm
        · have hm1 : (Nat.unpair (m + 1)).1 < k + 4 := by
            exact lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
          have hm2 : (Nat.unpair (m + 1)).2 < k + 4 := by
            exact lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
          have hbits3 : k + 4 = 4 * (m + 1) + 3 := by
            simpa [hb, hb'] using hbits
          simp only [lnTermOfCode, hb, hb', lnTermCode]
          rw [ih _ hm1, ih _ hm2, Nat.pair_unpair]
          exact hbits3.symm

private theorem lnTermCode_injective {t u : LNTerm} (h : lnTermCode t = lnTermCode u) : t = u := by
  induction t generalizing u with
  | bvar i =>
      cases u with
      | bvar j =>
          simp only [lnTermCode] at h
          congr 1 <;> omega
      | fvar x => simp only [lnTermCode] at h; omega
      | abs b => simp only [lnTermCode] at h; omega
      | app l r => simp only [lnTermCode] at h; omega
  | fvar x =>
      cases u with
      | bvar j => simp only [lnTermCode] at h; omega
      | fvar y =>
          simp only [lnTermCode] at h
          congr 1 <;> omega
      | abs b => simp only [lnTermCode] at h; omega
      | app l r => simp only [lnTermCode] at h; omega
  | abs b ih =>
      cases u with
      | bvar j => simp only [lnTermCode] at h; omega
      | fvar y => simp only [lnTermCode] at h; omega
      | abs c =>
          simp only [lnTermCode] at h
          have hc : lnTermCode b = lnTermCode c := by omega
          exact congrArg Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.abs (ih hc)
      | app l r => simp only [lnTermCode] at h; omega
  | app l r ihl ihr =>
      cases u with
      | bvar j => simp only [lnTermCode] at h; omega
      | fvar y => simp only [lnTermCode] at h; omega
      | abs c => simp only [lnTermCode] at h; omega
      | app l' r' =>
          simp only [lnTermCode] at h
          have hp : Nat.pair (lnTermCode l) (lnTermCode r) =
              Nat.pair (lnTermCode l') (lnTermCode r') := by omega
          have hp' := Nat.pair_eq_pair.mp hp
          exact congrArg₂ Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.app
            (ihl hp'.1) (ihr hp'.2)

private theorem lnTermOfCode_code (t : LNTerm) : lnTermOfCode (lnTermCode t) = t := by
  apply lnTermCode_injective
  exact lnTermCode_ofCode (lnTermCode t)

private def lnTermCodeView (n : Nat) : LNTerm :=
  let q := n.div2.div2
  match n.bodd, n.div2.bodd with
  | false, false => .bvar q
  | true, false => .fvar q
  | false, true => .abs (lnTermOfCode q)
  | true, true =>
      let p := Nat.unpair q
      .app (lnTermOfCode p.1) (lnTermOfCode p.2)

private theorem lnTermOfCode_eq_codeView (n : Nat) :
    lnTermOfCode n = lnTermCodeView n := by
  unfold lnTermCodeView
  by_cases hn : n < 4
  · interval_cases n <;> norm_num [lnTermOfCode, Nat.unpair]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
    have hbit0 : (k + 4).bodd = k.bodd := by
      norm_num [Nat.bodd_add, Nat.bodd_mul]
    have hdiv : (k + 4).div2 = k.div2 + 2 := by
      have hA := Nat.bodd_add_div2 (k + 4)
      have hB := Nat.bodd_add_div2 k
      rw [hbit0] at hA
      omega
    have hbit1 : (k + 4).div2.bodd = k.div2.bodd := by
      rw [hdiv]
      norm_num [Nat.bodd_add, Nat.bodd_two]
    have hquot : (k + 4).div2.div2 = k.div2.div2 + 1 := by
      rw [hdiv]
      have hA := Nat.bodd_add_div2 (k.div2 + 2)
      have hB := Nat.bodd_add_div2 k.div2
      have hbit1' : (k.div2 + 2).bodd = k.div2.bodd := by simpa [hdiv] using hbit1
      rw [hbit1'] at hA
      omega
    cases h0 : k.bodd <;> cases h1 : k.div2.bodd
    all_goals
      rw [hbit0, hbit1, hquot]
      simp [lnTermOfCode, h0, h1]

private def lnTermEquivNat : LNTerm ≃ Nat where
  toFun := lnTermCode
  invFun := lnTermOfCode
  left_inv := lnTermOfCode_code
  right_inv := lnTermCode_ofCode

private instance lnTermDenumerable : Denumerable LNTerm :=
  Denumerable.mk' lnTermEquivNat

private def lnSizeCode : Nat → Nat
  | n =>
      if n < 4 then
        if n = 2 then 2 else if n = 3 then 3 else 1
      else if n.bodd then
        if n.div2.bodd then
          let p := Nat.unpair (n.div2.div2)
          lnSizeCode p.1 + lnSizeCode p.2 + 1
        else 1
      else if n.div2.bodd then lnSizeCode (n.div2.div2) + 1 else 1
termination_by n => n
decreasing_by
  all_goals
    have hhalf : n.div2 < n := by
      rw [Nat.div2_val]
      exact Nat.div_lt_self (by omega) (by decide)
    have hquarter : n.div2.div2 ≤ n.div2 := by
      rw [Nat.div2_val]
      exact Nat.div_le_self _ 2
    have hq : n.div2.div2 < n := lt_of_le_of_lt hquarter hhalf
    have hp1 : (Nat.unpair (n.div2.div2)).1 < n :=
      lt_of_le_of_lt (Nat.unpair_left_le _) hq
    have hp2 : (Nat.unpair (n.div2.div2)).2 < n :=
      lt_of_le_of_lt (Nat.unpair_right_le _) hq
    omega

private theorem lnSizeCode_eq (n : Nat) :
    lnSizeCode n =
      if n < 4 then
        if n = 2 then 2 else if n = 3 then 3 else 1
      else if n.bodd then
        if n.div2.bodd then
          lnSizeCode (Nat.unpair (n.div2.div2)).1 + lnSizeCode (Nat.unpair (n.div2.div2)).2 + 1
        else 1
      else if n.div2.bodd then lnSizeCode (n.div2.div2) + 1 else 1 := by
  rw [lnSizeCode.eq_def]

private def lnCodeChildren (n : Nat) : List Nat :=
  if n.bodd then
    if n.div2.bodd then [(Nat.unpair (n.div2.div2)).1, (Nat.unpair (n.div2.div2)).2] else []
  else if n.div2.bodd then [n.div2.div2] else []

private def lnSizeStep (n : Nat) (sizes : List Nat) : Option Nat :=
  if n < 4 then
    if n = 2 then some 2 else if n = 3 then some 3 else some 1
  else if n.bodd then
    if n.div2.bodd then some (sizes.getD 0 0 + sizes.getD 1 0 + 1) else some 1
  else if n.div2.bodd then some (sizes.getD 0 0 + 1) else some 1

private theorem lnCodeChildren_primrec : Primrec lnCodeChildren := by
  let q : Nat → Nat := fun n => n.div2.div2
  let p1 : Nat → Nat := fun n => (Nat.unpair (q n)).1
  let p2 : Nat → Nat := fun n => (Nat.unpair (q n)).2
  have hq : Primrec q := by
    dsimp [q]
    exact Primrec.nat_div2.comp (Primrec.nat_div2.comp Primrec.id)
  have hp1 : Primrec p1 := by
    dsimp [p1]
    exact Primrec.fst.comp (Primrec.unpair.comp hq)
  have hp2 : Primrec p2 := by
    dsimp [p2]
    exact Primrec.snd.comp (Primrec.unpair.comp hq)
  have happ : Primrec (fun n : Nat => p1 n :: p2 n :: []) := by
    exact Primrec.list_cons.comp hp1 (Primrec.list_cons.comp hp2 (Primrec.const []))
  have habs : Primrec (fun n : Nat => q n :: []) := by
    exact Primrec.list_cons.comp hq (Primrec.const [])
  have htag0 : Primrec (fun n : Nat => n.bodd) := Primrec.nat_bodd
  have htag1 : Primrec (fun n : Nat => n.div2.bodd) :=
    Primrec.nat_bodd.comp Primrec.nat_div2
  have hbranch : Primrec (fun n : Nat =>
      bif n.bodd then (bif n.div2.bodd then p1 n :: p2 n :: [] else [])
      else (bif n.div2.bodd then q n :: [] else [])) := by
    exact Primrec.cond htag0
      (Primrec.cond htag1 happ (Primrec.const []))
      (Primrec.cond htag1 habs (Primrec.const []))
  unfold lnCodeChildren
  simpa [q, p1, p2] using hbranch

private theorem lnSizeStep_primrec : Primrec₂ lnSizeStep := by
  apply Primrec₂.uncurry.mp
  change Primrec (fun p : Nat × List Nat => lnSizeStep p.1 p.2)
  let child0 : Nat × List Nat → Nat := fun p => p.2.getD 0 0
  let child1 : Nat × List Nat → Nat := fun p => p.2.getD 1 0
  have hchild0 : Primrec child0 := by
    dsimp [child0]
    exact (Primrec.list_getD (0 : Nat)).comp Primrec.snd (Primrec.const 0)
  have hchild1 : Primrec child1 := by
    dsimp [child1]
    exact (Primrec.list_getD (0 : Nat)).comp Primrec.snd (Primrec.const 1)
  have hsum : Primrec (fun p : Nat × List Nat => child0 p + child1 p + 1) := by
    exact Primrec.nat_add.comp (Primrec.nat_add.comp hchild0 hchild1) (Primrec.const 1)
  have habsNat : Primrec (fun p : Nat × List Nat => child0 p + 1) :=
    Primrec.nat_add.comp hchild0 (Primrec.const 1)
  have hSome1 : Primrec (fun _ : Nat × List Nat => some (1 : Nat)) :=
    Primrec.option_some.comp (Primrec.const 1)
  have hSome2 : Primrec (fun _ : Nat × List Nat => some (2 : Nat)) :=
    Primrec.option_some.comp (Primrec.const 2)
  have hSome3 : Primrec (fun _ : Nat × List Nat => some (3 : Nat)) :=
    Primrec.option_some.comp (Primrec.const 3)
  have hApp : Primrec (fun p : Nat × List Nat => some (child0 p + child1 p + 1)) :=
    Primrec.option_some.comp hsum
  have hAbs : Primrec (fun p : Nat × List Nat => some (child0 p + 1)) :=
    Primrec.option_some.comp habsNat
  have hlt4 : PrimrecPred (fun p : Nat × List Nat => p.1 < 4) :=
    Primrec.nat_lt.comp Primrec.fst (Primrec.const 4)
  have heq2 : PrimrecPred (fun p : Nat × List Nat => p.1 = 2) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 2)
  have heq3 : PrimrecPred (fun p : Nat × List Nat => p.1 = 3) :=
    Primrec.eq.comp Primrec.fst (Primrec.const 3)
  have htag0 : Primrec (fun p : Nat × List Nat => p.1.bodd) :=
    Primrec.nat_bodd.comp Primrec.fst
  have htag1 : Primrec (fun p : Nat × List Nat => p.1.div2.bodd) :=
    Primrec.nat_bodd.comp (Primrec.nat_div2.comp Primrec.fst)
  have hbase := Primrec.ite heq2 hSome2 (Primrec.ite heq3 hSome3 hSome1)
  have hhigh := Primrec.cond htag0
    (Primrec.cond htag1 hApp hSome1)
    (Primrec.cond htag1 hAbs hSome1)
  simpa [lnSizeStep, child0, child1] using Primrec.ite hlt4 hbase hhigh

private theorem lnSizeCode_primrec : Primrec lnSizeCode := by
  refine Primrec.nat_omega_rec' lnSizeCode (m := id) (l := lnCodeChildren) (g := lnSizeStep)
    Primrec.id lnCodeChildren_primrec lnSizeStep_primrec ?_ ?_
  · intro n child hchild
    by_cases hsmall : n < 2
    · interval_cases n <;> simp [lnCodeChildren] at hchild
    · have hhalf : n.div2 < n := by
        rw [Nat.div2_val]
        exact Nat.div_lt_self (by omega) (by decide)
      have hquarter : n.div2.div2 ≤ n.div2 := by
        rw [Nat.div2_val]
        exact Nat.div_le_self _ 2
      have hq : n.div2.div2 < n := lt_of_le_of_lt hquarter hhalf
      have hp1 : (Nat.unpair (n.div2.div2)).1 < n :=
        lt_of_le_of_lt (Nat.unpair_left_le _) hq
      have hp2 : (Nat.unpair (n.div2.div2)).2 < n :=
        lt_of_le_of_lt (Nat.unpair_right_le _) hq
      by_cases htag0 : n.bodd
      · by_cases htag1 : n.div2.bodd
        · have hchild' : child = (Nat.unpair (n.div2.div2)).1 ∨ child = (Nat.unpair (n.div2.div2)).2 := by
            simpa [lnCodeChildren, htag0, htag1] using hchild
          rcases hchild' with hchild' | hchild'
          · rw [hchild']
            exact hp1
          · rw [hchild']
            exact hp2
        · simp [lnCodeChildren, htag0, htag1] at hchild
      · by_cases htag1 : n.div2.bodd
        · have hchild' : child = n.div2.div2 := by
            simpa [lnCodeChildren, htag0, htag1] using hchild
          rw [hchild']
          exact hq
        · simp [lnCodeChildren, htag0, htag1] at hchild
  · intro n
    by_cases hlt : n < 4
    · interval_cases n <;> simp [lnSizeCode_eq, lnSizeStep, hlt]
    · cases htag0 : n.bodd <;> cases htag1 : n.div2.bodd
      all_goals
        rw [lnSizeCode_eq n]
        simp [lnCodeChildren, lnSizeStep, hlt, htag0, htag1]

private theorem lnSizeCode_four_mul (k : Nat) : lnSizeCode (4 * k) = 1 := by
  rw [lnSizeCode_eq (4 * k)]
  by_cases hk : k = 0
  · subst k
    norm_num
  · have hlarge : ¬ 4 * k < 4 := by omega
    have hbit0 : (4 * k).bodd = false := by norm_num [Nat.bodd_mul]
    have hdiv : (4 * k).div2 = 2 * k := by
      rw [Nat.div2_val]
      omega
    have hbit1 : (4 * k).div2.bodd = false := by
      rw [hdiv]
      norm_num [Nat.bodd_mul]
    rw [ite_eq_right hlarge]
    simp only [hbit0, hbit1, Bool.false_eq_true, ite_false]

private theorem lnSizeCode_four_mul_add_one (k : Nat) :
    lnSizeCode (4 * k + 1) = 1 := by
  by_cases hk : k = 0
  · subst k
    norm_num [lnSizeCode_eq]
  · have hlarge : ¬ 4 * k + 1 < 4 := by omega
    have hbit0 : (4 * k + 1).bodd = true := by
      norm_num [Nat.bodd_add, Nat.bodd_mul]
    have hdiv : (4 * k + 1).div2 = 2 * k := by
      rw [Nat.div2_val]
      omega
    have hbit1 : (4 * k + 1).div2.bodd = false := by
      rw [hdiv]
      norm_num [Nat.bodd_mul]
    rw [lnSizeCode_eq (4 * k + 1)]
    rw [ite_eq_right hlarge]
    simp only [hbit0, hbit1, Bool.false_eq_true, ite_false, ite_true]

private theorem lnSizeCode_four_mul_add_two (k : Nat) :
    lnSizeCode (4 * k + 2) = lnSizeCode k + 1 := by
  by_cases hk : k = 0
  · subst k
    norm_num [lnSizeCode_eq]
  · have hlarge : ¬ 4 * k + 2 < 4 := by omega
    have hbit0 : (4 * k + 2).bodd = false := by
      norm_num [Nat.bodd_add, Nat.bodd_mul]
    have hdiv : (4 * k + 2).div2 = 2 * k + 1 := by
      rw [Nat.div2_val]
      omega
    have hbit1 : (4 * k + 2).div2.bodd = true := by
      rw [hdiv]
      norm_num [Nat.bodd_add, Nat.bodd_mul]
    have hdiv2 : (4 * k + 2).div2.div2 = k := by
      rw [hdiv, Nat.div2_val]
      omega
    rw [lnSizeCode_eq (4 * k + 2)]
    rw [ite_eq_right hlarge]
    simp only [hbit0, hbit1, hdiv2, Bool.false_eq_true, ite_false, ite_true]

private theorem lnSizeCode_pair_add_three (a b : Nat) :
    lnSizeCode (4 * Nat.pair a b + 3) = lnSizeCode a + lnSizeCode b + 1 := by
  by_cases hp : Nat.pair a b = 0
  · have hp' : Nat.pair a b = Nat.pair 0 0 := by simpa [Nat.pair] using hp
    rcases Nat.pair_eq_pair.mp hp' with ⟨rfl, rfl⟩
    change lnSizeCode 3 = lnSizeCode 0 + lnSizeCode 0 + 1
    rw [lnSizeCode_eq 3, lnSizeCode_eq 0]
    norm_num
  · have hlarge : ¬ 4 * Nat.pair a b + 3 < 4 := by omega
    have hbit0 : (4 * Nat.pair a b + 3).bodd = true := by
      norm_num [Nat.bodd_add, Nat.bodd_mul]
    have hdiv : (4 * Nat.pair a b + 3).div2 = 2 * Nat.pair a b + 1 := by
      rw [Nat.div2_val]
      omega
    have hbit1 : (4 * Nat.pair a b + 3).div2.bodd = true := by
      rw [hdiv]
      norm_num [Nat.bodd_add, Nat.bodd_mul]
    have hdiv2 : (4 * Nat.pair a b + 3).div2.div2 = Nat.pair a b := by
      rw [hdiv, Nat.div2_val]
      omega
    rw [lnSizeCode_eq (4 * Nat.pair a b + 3)]
    rw [ite_eq_right hlarge]
    simp only [hbit0, hbit1, hdiv2, Bool.false_eq_true, ite_false, ite_true,
      Nat.unpair_pair]

private theorem lnSizeCode_termNodeCount (t : LNTerm) :
    lnSizeCode (lnTermCode t) = lnTermNodeCount t := by
  induction t with
  | bvar i =>
      change lnSizeCode (4 * i) = 1
      exact lnSizeCode_four_mul i
  | fvar x =>
      change lnSizeCode (4 * x + 1) = 1
      exact lnSizeCode_four_mul_add_one x
  | abs t ih =>
      change lnSizeCode (4 * lnTermCode t + 2) = lnTermNodeCount t + 1
      rw [lnSizeCode_four_mul_add_two, ih]
  | app l r ihl ihr =>
      change lnSizeCode (4 * Nat.pair (lnTermCode l) (lnTermCode r) + 3) =
        lnTermNodeCount l + lnTermNodeCount r + 1
      rw [lnSizeCode_pair_add_three, ihl, ihr]

private theorem lnSizeCode_decodeNodeCount (n : Nat) :
    lnSizeCode n = lnTermNodeCount (lnTermOfCode n) := by
  simpa only [lnTermCode_ofCode n] using lnSizeCode_termNodeCount (lnTermOfCode n)

private theorem lnSizeCode_zero : lnSizeCode 0 = 1 := by
  rw [lnSizeCode_eq 0]
  norm_num

private theorem lnSizeCode_two : lnSizeCode 2 = 2 := by
  rw [lnSizeCode_eq 2]
  norm_num

private theorem lnSizeCode_three : lnSizeCode 3 = 3 := by
  rw [lnSizeCode_eq 3]
  norm_num

private theorem lnSizeCode_pos (n : Nat) : 0 < lnSizeCode n := by
  rw [lnSizeCode_decodeNodeCount]
  cases lnTermOfCode n <;> simp [lnTermNodeCount] <;> omega

private theorem lnCodeChildren_size_lt {n child : Nat}
    (hchild : child ∈ lnCodeChildren n) : lnSizeCode child < lnSizeCode n := by
  by_cases hsmall : n < 4
  · interval_cases n
    · simp [lnCodeChildren] at hchild
    · simp [lnCodeChildren] at hchild
    · have hchild' : child = 0 := by simpa [lnCodeChildren] using hchild
      rw [hchild', lnSizeCode_zero, lnSizeCode_two]
      omega
    · have hchild' : child = 0 := by simpa [lnCodeChildren, Nat.unpair] using hchild
      rw [hchild', lnSizeCode_zero, lnSizeCode_three]
      omega
  · have hlarge : ¬ n < 4 := hsmall
    cases h0 : n.bodd <;> cases h1 : n.div2.bodd
    · simp [lnCodeChildren, h0, h1] at hchild
    · have hchild' : child = n.div2.div2 := by
        simpa [lnCodeChildren, h0, h1] using hchild
      have hparent : lnSizeCode n = lnSizeCode (n.div2.div2) + 1 := by
        rw [lnSizeCode_eq n, ite_eq_right hlarge]
        simp only [h0, h1, Bool.false_eq_true, ite_false, ite_true]
      rw [hchild', hparent]
      omega
    · simp [lnCodeChildren, h0, h1] at hchild
    · let p := Nat.unpair (n.div2.div2)
      have hchild' : child = p.1 ∨ child = p.2 := by
        simpa [lnCodeChildren, p, h0, h1] using hchild
      have hparent : lnSizeCode n = lnSizeCode p.1 + lnSizeCode p.2 + 1 := by
        rw [lnSizeCode_eq n, ite_eq_right hlarge]
        simp only [p, h0, h1, Bool.false_eq_true, ite_false, ite_true]
      rcases hchild' with hchild' | hchild'
      · rw [hchild', hparent]
        have hpos := lnSizeCode_pos p.2
        omega
      · rw [hchild', hparent]
        have hpos := lnSizeCode_pos p.1
        omega

private abbrev LnTermRecState := (Nat × Nat) × Nat

private def lnTermRecChild (s : LnTermRecState) (c : Nat) : LnTermRecState :=
  (if s.2.bodd then s.1 else if s.2.div2.bodd then (s.1.1 + 1, s.1.2) else s.1, c)

private def lnTermRecChildren (s : LnTermRecState) : List LnTermRecState :=
  (lnCodeChildren s.2).map (lnTermRecChild s)

private theorem lnTermRecChild_primrec : Primrec₂ lnTermRecChild := by
  apply Primrec₂.uncurry.mp
  change Primrec (fun p : LnTermRecState × Nat => lnTermRecChild p.1 p.2)
  let index : LnTermRecState × Nat → Nat := fun p => p.1.1.1
  let freeSub : LnTermRecState × Nat → Nat := fun p => p.1.1.2
  let source : LnTermRecState × Nat → Nat := fun p => p.1.2
  let childCode : LnTermRecState × Nat → Nat := fun p => p.2
  have hindex : Primrec index := by
    dsimp [index]
    exact Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hsub : Primrec freeSub := by
    dsimp [freeSub]
    exact Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hsource : Primrec source := by
    dsimp [source]
    exact Primrec.snd.comp Primrec.fst
  have hchildCode : Primrec childCode := by
    dsimp [childCode]
    exact Primrec.snd
  have hindexSucc : Primrec (fun p : LnTermRecState × Nat => index p + 1) :=
    Primrec.nat_add.comp hindex (Primrec.const 1)
  have htag0 : Primrec (fun p : LnTermRecState × Nat => (source p).bodd) :=
    Primrec.nat_bodd.comp hsource
  have htag1 : Primrec (fun p : LnTermRecState × Nat => (source p).div2.bodd) :=
    Primrec.nat_bodd.comp (Primrec.nat_div2.comp hsource)
  let context : LnTermRecState × Nat → Nat × Nat := fun p => p.1.1
  have hcontext : Primrec context := by
    dsimp [context]
    exact Primrec.fst.comp Primrec.fst
  let contextSucc : LnTermRecState × Nat → Nat × Nat := fun p => (index p + 1, freeSub p)
  have hcontextSucc : Primrec contextSucc := Primrec.pair hindexSucc hsub
  let ctx : LnTermRecState × Nat → Nat × Nat := fun p =>
    if (source p).bodd then context p else
      if (source p).div2.bodd then contextSucc p else context p
  have hctx : Primrec ctx := by
    dsimp [ctx]
    simpa [Bool.cond_decide] using Primrec.cond htag0 hcontext
      (Primrec.cond htag1 hcontextSucc hcontext)
  have hstate : Primrec (fun p : LnTermRecState × Nat => (ctx p, childCode p)) :=
    Primrec.pair hctx hchildCode
  simpa [lnTermRecChild, index, freeSub, source, childCode, context, contextSucc, ctx] using hstate

private theorem lnTermRecChildren_primrec : Primrec lnTermRecChildren := by
  unfold lnTermRecChildren
  exact Primrec.list_map (lnCodeChildren_primrec.comp Primrec.snd) lnTermRecChild_primrec

private theorem lnTermRecChildren_size_lt (s : LnTermRecState) {child : LnTermRecState}
    (hchild : child ∈ lnTermRecChildren s) : lnSizeCode child.2 < lnSizeCode s.2 := by
  simp only [lnTermRecChildren, List.mem_map] at hchild
  rcases hchild with ⟨c, hc, hEq⟩
  have hcode : c = child.2 := by simpa [lnTermRecChild] using congrArg Prod.snd hEq
  rw [← hcode]
  exact lnCodeChildren_size_lt hc

private def lnOpenStep (s : LnTermRecState) (outputs : List Nat) : Option Nat :=
  if s.2.bodd then
    if s.2.div2.bodd then
      some (4 * Nat.pair (outputs.getD 0 0) (outputs.getD 1 0) + 3)
    else some (4 * s.2.div2.div2 + 1)
  else if s.2.div2.bodd then
    some (4 * outputs.getD 0 0 + 2)
  else if s.1.1 = s.2.div2.div2 then some s.1.2
    else some (4 * s.2.div2.div2)

private theorem lnOpenStep_primrec : Primrec₂ lnOpenStep := by
  apply Primrec₂.uncurry.mp
  change Primrec (fun p : LnTermRecState × List Nat => lnOpenStep p.1 p.2)
  let index : LnTermRecState × List Nat → Nat := fun p => p.1.1.1
  let subCode : LnTermRecState × List Nat → Nat := fun p => p.1.1.2
  let source : LnTermRecState × List Nat → Nat := fun p => p.1.2
  let outputs : LnTermRecState × List Nat → List Nat := fun p => p.2
  let q : LnTermRecState × List Nat → Nat := fun p => (source p).div2.div2
  let out0 : LnTermRecState × List Nat → Nat := fun p => (outputs p).getD 0 0
  let out1 : LnTermRecState × List Nat → Nat := fun p => (outputs p).getD 1 0
  have hindex : Primrec index := by
    dsimp [index]
    exact Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hsub : Primrec subCode := by
    dsimp [subCode]
    exact Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hsource : Primrec source := by
    dsimp [source]
    exact Primrec.snd.comp Primrec.fst
  have houtputs : Primrec outputs := by
    dsimp [outputs]
    exact Primrec.snd
  have hq : Primrec q := by
    dsimp [q]
    exact Primrec.nat_div2.comp (Primrec.nat_div2.comp hsource)
  have hout0 : Primrec out0 := by
    dsimp [out0, outputs]
    exact (Primrec.list_getD (0 : Nat)).comp Primrec.snd (Primrec.const 0)
  have hout1 : Primrec out1 := by
    dsimp [out1, outputs]
    exact (Primrec.list_getD (0 : Nat)).comp Primrec.snd (Primrec.const 1)
  let fourQ : LnTermRecState × List Nat → Nat := fun p => 4 * q p
  have hfourQ : Primrec fourQ := Primrec.nat_mul.comp (Primrec.const 4) hq
  let fvarCode : LnTermRecState × List Nat → Nat := fun p => fourQ p + 1
  have hFvar : Primrec fvarCode := Primrec.nat_add.comp hfourQ (Primrec.const 1)
  let absCode : LnTermRecState × List Nat → Nat := fun p => 4 * out0 p + 2
  have hAbs : Primrec absCode :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hout0) (Primrec.const 2)
  let appCode : LnTermRecState × List Nat → Nat := fun p =>
    4 * Nat.pair (out0 p) (out1 p) + 3
  have hApp : Primrec appCode := by
    have hp := Primrec₂.natPair.comp hout0 hout1
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hp)
      (Primrec.const 3)
  have hbeq : PrimrecPred (fun p : LnTermRecState × List Nat => index p = q p) :=
    Primrec.eq.comp hindex hq
  let bvarCode : LnTermRecState × List Nat → Nat := fun p =>
    if index p = q p then subCode p else fourQ p
  have hBvar : Primrec bvarCode := Primrec.ite hbeq hsub hfourQ
  have htag0 : Primrec (fun p : LnTermRecState × List Nat => (source p).bodd) :=
    Primrec.nat_bodd.comp hsource
  have htag1 : Primrec (fun p : LnTermRecState × List Nat => (source p).div2.bodd) :=
    Primrec.nat_bodd.comp (Primrec.nat_div2.comp hsource)
  let rootCode : LnTermRecState × List Nat → Nat := fun p =>
    bif (source p).bodd then
      bif (source p).div2.bodd then appCode p else fvarCode p
    else bif (source p).div2.bodd then absCode p else bvarCode p
  have hroot : Primrec rootCode := by
    dsimp [rootCode]
    exact Primrec.cond htag0 (Primrec.cond htag1 hApp hFvar)
      (Primrec.cond htag1 hAbs hBvar)
  have hSome : Primrec (fun p : LnTermRecState × List Nat => some (rootCode p)) :=
    Primrec.option_some.comp hroot
  apply hSome.of_eq
  intro p
  cases h0 : (p.1.2).bodd <;> cases h1 : (p.1.2).div2.bodd
  all_goals
    simp [lnOpenStep, index, subCode, source, outputs, q, out0, out1, fourQ, fvarCode,
      absCode, appCode, bvarCode, rootCode, h0, h1, Bool.cond_decide]
    all_goals split_ifs <;> rfl

private def lnOpenCode (s : LnTermRecState) : Nat :=
  lnTermCode (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec s.1.1
    (lnTermOfCode s.1.2) (lnTermOfCode s.2))

private theorem lnOpenCode_primrec : Primrec lnOpenCode := by
  refine Primrec.nat_omega_rec' lnOpenCode
    (m := fun s : LnTermRecState => lnSizeCode s.2) (l := lnTermRecChildren) (g := lnOpenStep)
    (lnSizeCode_primrec.comp Primrec.snd) lnTermRecChildren_primrec lnOpenStep_primrec ?_ ?_
  · intro s child hchild
    exact lnTermRecChildren_size_lt s hchild
  · intro s
    rcases s with ⟨⟨i, subCode⟩, sourceCode⟩
    change lnOpenStep ((i, subCode), sourceCode)
        ((lnTermRecChildren ((i, subCode), sourceCode)).map lnOpenCode) =
      some (lnTermCode (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec i
        (lnTermOfCode subCode) (lnTermOfCode sourceCode)))
    rw [lnTermOfCode_eq_codeView sourceCode]
    cases h0 : sourceCode.bodd <;> cases h1 : sourceCode.div2.bodd
    all_goals
      simp [lnOpenStep, lnTermRecChildren, lnTermRecChild, lnCodeChildren, lnOpenCode, lnTermCode,
        lnTermCodeView, h0, h1, lnTermCode_ofCode,
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar,
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_fvar,
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_abs]
      all_goals split_ifs <;> simp [lnTermCode_ofCode, lnTermCode]

private def lnCloseStep (s : LnTermRecState) (outputs : List Nat) : Option Nat :=
  if s.2.bodd then
    if s.2.div2.bodd then
      some (4 * Nat.pair (outputs.getD 0 0) (outputs.getD 1 0) + 3)
    else if s.1.2 = s.2.div2.div2 then some (4 * s.1.1)
      else some (4 * s.2.div2.div2 + 1)
  else if s.2.div2.bodd then
    some (4 * outputs.getD 0 0 + 2)
  else some (4 * s.2.div2.div2)

private theorem lnCloseStep_primrec : Primrec₂ lnCloseStep := by
  apply Primrec₂.uncurry.mp
  change Primrec (fun p : LnTermRecState × List Nat => lnCloseStep p.1 p.2)
  let depth : LnTermRecState × List Nat → Nat := fun p => p.1.1.1
  let freeVar : LnTermRecState × List Nat → Nat := fun p => p.1.1.2
  let source : LnTermRecState × List Nat → Nat := fun p => p.1.2
  let outputs : LnTermRecState × List Nat → List Nat := fun p => p.2
  let q : LnTermRecState × List Nat → Nat := fun p => (source p).div2.div2
  let out0 : LnTermRecState × List Nat → Nat := fun p => (outputs p).getD 0 0
  let out1 : LnTermRecState × List Nat → Nat := fun p => (outputs p).getD 1 0
  have hdepth : Primrec depth := by
    dsimp [depth]
    exact Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hfreeVar : Primrec freeVar := by
    dsimp [freeVar]
    exact Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hsource : Primrec source := by
    dsimp [source]
    exact Primrec.snd.comp Primrec.fst
  have houtputs : Primrec outputs := by
    dsimp [outputs]
    exact Primrec.snd
  have hq : Primrec q := by
    dsimp [q]
    exact Primrec.nat_div2.comp (Primrec.nat_div2.comp hsource)
  have hout0 : Primrec out0 := by
    dsimp [out0, outputs]
    exact (Primrec.list_getD (0 : Nat)).comp Primrec.snd (Primrec.const 0)
  have hout1 : Primrec out1 := by
    dsimp [out1, outputs]
    exact (Primrec.list_getD (0 : Nat)).comp Primrec.snd (Primrec.const 1)
  let fourQ : LnTermRecState × List Nat → Nat := fun p => 4 * q p
  have hfourQ : Primrec fourQ := Primrec.nat_mul.comp (Primrec.const 4) hq
  let fvarCode : LnTermRecState × List Nat → Nat := fun p => fourQ p + 1
  have hFvar : Primrec fvarCode := Primrec.nat_add.comp hfourQ (Primrec.const 1)
  let depthCode : LnTermRecState × List Nat → Nat := fun p => 4 * depth p
  have hdepthCode : Primrec depthCode := Primrec.nat_mul.comp (Primrec.const 4) hdepth
  let boundFvarCode : LnTermRecState × List Nat → Nat := fun p =>
    if freeVar p = q p then depthCode p else fvarCode p
  have hboundFvar : Primrec boundFvarCode :=
    Primrec.ite (Primrec.eq.comp hfreeVar hq) hdepthCode hFvar
  let absCode : LnTermRecState × List Nat → Nat := fun p => 4 * out0 p + 2
  have hAbs : Primrec absCode :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hout0) (Primrec.const 2)
  let appCode : LnTermRecState × List Nat → Nat := fun p =>
    4 * Nat.pair (out0 p) (out1 p) + 3
  have hApp : Primrec appCode := by
    have hp := Primrec₂.natPair.comp hout0 hout1
    exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hp)
      (Primrec.const 3)
  have htag0 : Primrec (fun p : LnTermRecState × List Nat => (source p).bodd) :=
    Primrec.nat_bodd.comp hsource
  have htag1 : Primrec (fun p : LnTermRecState × List Nat => (source p).div2.bodd) :=
    Primrec.nat_bodd.comp (Primrec.nat_div2.comp hsource)
  let rootCode : LnTermRecState × List Nat → Nat := fun p =>
    bif (source p).bodd then
      bif (source p).div2.bodd then appCode p else boundFvarCode p
    else bif (source p).div2.bodd then absCode p else fourQ p
  have hroot : Primrec rootCode := by
    dsimp [rootCode]
    exact Primrec.cond htag0 (Primrec.cond htag1 hApp hboundFvar)
      (Primrec.cond htag1 hAbs hfourQ)
  have hSome : Primrec (fun p : LnTermRecState × List Nat => some (rootCode p)) :=
    Primrec.option_some.comp hroot
  apply hSome.of_eq
  intro p
  cases h0 : (p.1.2).bodd <;> cases h1 : (p.1.2).div2.bodd
  all_goals
    simp [lnCloseStep, depth, freeVar, source, outputs, q, out0, out1, fourQ, fvarCode,
      depthCode, boundFvarCode, absCode, appCode, rootCode, h0, h1, Bool.cond_decide]
    all_goals split_ifs <;> rfl

private def lnCloseCode (s : LnTermRecState) : Nat :=
  lnTermCode (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec s.1.1 s.1.2
    (lnTermOfCode s.2))

private theorem lnCloseCode_primrec : Primrec lnCloseCode := by
  refine Primrec.nat_omega_rec' lnCloseCode
    (m := fun s : LnTermRecState => lnSizeCode s.2)
    (l := lnTermRecChildren) (g := lnCloseStep)
    (lnSizeCode_primrec.comp Primrec.snd) lnTermRecChildren_primrec lnCloseStep_primrec ?_ ?_
  · intro s child hchild
    exact lnTermRecChildren_size_lt s hchild
  · intro s
    rcases s with ⟨⟨depth, freeVar⟩, sourceCode⟩
    change lnCloseStep ((depth, freeVar), sourceCode)
        ((lnTermRecChildren ((depth, freeVar), sourceCode)).map lnCloseCode) =
      some (lnTermCode (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec depth freeVar
        (lnTermOfCode sourceCode)))
    rw [lnTermOfCode_eq_codeView sourceCode]
    cases h0 : sourceCode.bodd <;> cases h1 : sourceCode.div2.bodd
    all_goals
      simp [lnCloseStep, lnTermRecChildren, lnTermRecChild, lnCodeChildren, lnCloseCode,
        lnTermCode, lnTermCodeView, h0, h1,
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec_bvar,
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec_fvar,
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec_app,
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec_abs]
      all_goals split_ifs <;> simp [lnTermCode_ofCode, lnTermCode]

private abbrev LnFVState := Nat × Nat

private def lnFVChild (s : LnFVState) (c : Nat) : LnFVState := (s.1, c)

private def lnFVChildren (s : LnFVState) : List LnFVState :=
  (lnCodeChildren s.2).map (lnFVChild s)

private theorem lnFVChild_primrec : Primrec₂ lnFVChild := by
  apply Primrec₂.uncurry.mp
  change Primrec (fun p : LnFVState × Nat => (p.1.1, p.2))
  exact Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd

private theorem lnFVChildren_primrec : Primrec lnFVChildren := by
  unfold lnFVChildren
  exact Primrec.list_map (lnCodeChildren_primrec.comp Primrec.snd) lnFVChild_primrec

private theorem lnFVChildren_size_lt (s : LnFVState) {child : LnFVState}
    (hchild : child ∈ lnFVChildren s) : lnSizeCode child.2 < lnSizeCode s.2 := by
  simp only [lnFVChildren, List.mem_map] at hchild
  rcases hchild with ⟨c, hc, hEq⟩
  have hcode : c = child.2 := by simpa [lnFVChild] using congrArg Prod.snd hEq
  rw [← hcode]
  exact lnCodeChildren_size_lt hc

private def lnFVStep (s : LnFVState) (outputs : List Bool) : Option Bool :=
  if s.2.bodd then
    if s.2.div2.bodd then
      some (outputs.getD 0 false || outputs.getD 1 false)
    else some (decide (s.1 = s.2.div2.div2))
  else if s.2.div2.bodd then
    some (outputs.getD 0 false)
  else some false

private theorem lnFVStep_primrec : Primrec₂ lnFVStep := by
  apply Primrec₂.uncurry.mp
  change Primrec (fun p : LnFVState × List Bool => lnFVStep p.1 p.2)
  let x : LnFVState × List Bool → Nat := fun p => p.1.1
  let source : LnFVState × List Bool → Nat := fun p => p.1.2
  let outputs : LnFVState × List Bool → List Bool := fun p => p.2
  let q : LnFVState × List Bool → Nat := fun p => (source p).div2.div2
  let out0 : LnFVState × List Bool → Bool := fun p => (outputs p).getD 0 false
  let out1 : LnFVState × List Bool → Bool := fun p => (outputs p).getD 1 false
  have hx : Primrec x := by
    dsimp [x]
    exact Primrec.fst.comp Primrec.fst
  have hsource : Primrec source := by
    dsimp [source]
    exact Primrec.snd.comp Primrec.fst
  have houtputs : Primrec outputs := by
    dsimp [outputs]
    exact Primrec.snd
  have hq : Primrec q := by
    dsimp [q]
    exact Primrec.nat_div2.comp (Primrec.nat_div2.comp hsource)
  have hout0 : Primrec out0 := by
    dsimp [out0, outputs]
    exact (Primrec.list_getD false).comp Primrec.snd (Primrec.const 0)
  have hout1 : Primrec out1 := by
    dsimp [out1, outputs]
    exact (Primrec.list_getD false).comp Primrec.snd (Primrec.const 1)
  let fvarBool : LnFVState × List Bool → Bool := fun p => decide (x p = q p)
  have hFvar : Primrec fvarBool := (Primrec.eq.comp hx hq).decide
  let appBool : LnFVState × List Bool → Bool := fun p => out0 p || out1 p
  have hApp : Primrec appBool := Primrec.or.comp hout0 hout1
  have htag0 : Primrec (fun p : LnFVState × List Bool => (source p).bodd) :=
    Primrec.nat_bodd.comp hsource
  have htag1 : Primrec (fun p : LnFVState × List Bool => (source p).div2.bodd) :=
    Primrec.nat_bodd.comp (Primrec.nat_div2.comp hsource)
  let root : LnFVState × List Bool → Bool := fun p =>
    bif (source p).bodd then
      bif (source p).div2.bodd then appBool p else fvarBool p
    else bif (source p).div2.bodd then out0 p else false
  have hroot : Primrec root := by
    dsimp [root]
    exact Primrec.cond htag0 (Primrec.cond htag1 hApp hFvar)
      (Primrec.cond htag1 hout0 (Primrec.const false))
  have hSome : Primrec (fun p : LnFVState × List Bool => some (root p)) :=
    Primrec.option_some.comp hroot
  apply hSome.of_eq
  intro p
  cases h0 : (p.1.2).bodd <;> cases h1 : (p.1.2).div2.bodd <;>
    simp [lnFVStep, x, source, outputs, q, out0, out1, fvarBool, appBool, root, h0, h1,
      Bool.cond_decide]

private def lnFVContains (s : LnFVState) : Bool :=
  decide (s.1 ∈ Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv (lnTermOfCode s.2))

private theorem lnFVContains_primrec : Primrec lnFVContains := by
  refine Primrec.nat_omega_rec' lnFVContains
    (m := fun s : LnFVState => lnSizeCode s.2) (l := lnFVChildren) (g := lnFVStep)
    (lnSizeCode_primrec.comp Primrec.snd) lnFVChildren_primrec lnFVStep_primrec ?_ ?_
  · intro s child hchild
    exact lnFVChildren_size_lt s hchild
  · intro s
    rcases s with ⟨x, sourceCode⟩
    change lnFVStep (x, sourceCode) ((lnFVChildren (x, sourceCode)).map lnFVContains) =
      some (decide (x ∈
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv (lnTermOfCode sourceCode)))
    rw [lnTermOfCode_eq_codeView sourceCode]
    cases h0 : sourceCode.bodd <;> cases h1 : sourceCode.div2.bodd
    all_goals
      simp [lnFVStep, lnFVChildren, lnFVChild, lnCodeChildren, lnFVContains,
        lnTermCodeView, h0, h1,
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv, Bool.cond_decide]

private def lnMaxFVStep (n : Nat) (outputs : List Nat) : Option Nat :=
  if n.bodd then
    if n.div2.bodd then some (max (outputs.getD 0 0) (outputs.getD 1 0))
    else some (n.div2.div2)
  else if n.div2.bodd then some (outputs.getD 0 0)
  else some 0

private theorem lnMaxFVStep_primrec : Primrec₂ lnMaxFVStep := by
  apply Primrec₂.uncurry.mp
  change Primrec (fun p : Nat × List Nat => lnMaxFVStep p.1 p.2)
  let q : Nat × List Nat → Nat := fun p => p.1.div2.div2
  let outputs : Nat × List Nat → List Nat := fun p => p.2
  let out0 : Nat × List Nat → Nat := fun p => (outputs p).getD 0 0
  let out1 : Nat × List Nat → Nat := fun p => (outputs p).getD 1 0
  have hq : Primrec q := by
    dsimp [q]
    exact Primrec.nat_div2.comp (Primrec.nat_div2.comp Primrec.fst)
  have hout0 : Primrec out0 := by
    dsimp [out0, outputs]
    exact (Primrec.list_getD (0 : Nat)).comp Primrec.snd (Primrec.const 0)
  have hout1 : Primrec out1 := by
    dsimp [out1, outputs]
    exact (Primrec.list_getD (0 : Nat)).comp Primrec.snd (Primrec.const 1)
  have hmax : Primrec (fun p : Nat × List Nat => max (out0 p) (out1 p)) :=
    Primrec.nat_max.comp hout0 hout1
  have htag0 : Primrec (fun p : Nat × List Nat => p.1.bodd) :=
    Primrec.nat_bodd.comp Primrec.fst
  have htag1 : Primrec (fun p : Nat × List Nat => p.1.div2.bodd) :=
    Primrec.nat_bodd.comp (Primrec.nat_div2.comp Primrec.fst)
  let root : Nat × List Nat → Nat := fun p =>
    bif p.1.bodd then bif p.1.div2.bodd then max (out0 p) (out1 p) else q p
    else bif p.1.div2.bodd then out0 p else 0
  have hroot : Primrec root := by
    dsimp [root]
    exact Primrec.cond htag0 (Primrec.cond htag1 hmax hq)
      (Primrec.cond htag1 hout0 (Primrec.const 0))
  have hSome : Primrec (fun p : Nat × List Nat => some (root p)) :=
    Primrec.option_some.comp hroot
  apply hSome.of_eq
  intro p
  cases h0 : p.1.bodd <;> cases h1 : p.1.div2.bodd <;>
    simp [lnMaxFVStep, q, outputs, out0, out1, root, h0, h1, Bool.cond_decide]

private def lnMaxFVCode (n : Nat) : Nat :=
  (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv (lnTermOfCode n)).sup id

private theorem lnMaxFVCode_primrec : Primrec lnMaxFVCode := by
  refine Primrec.nat_omega_rec' lnMaxFVCode
    (m := lnSizeCode) (l := lnCodeChildren) (g := lnMaxFVStep)
    lnSizeCode_primrec lnCodeChildren_primrec lnMaxFVStep_primrec ?_ ?_
  · intro n child hchild
    exact lnCodeChildren_size_lt hchild
  · intro n
    change lnMaxFVStep n ((lnCodeChildren n).map lnMaxFVCode) =
      some ((Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv (lnTermOfCode n)).sup id)
    rw [lnTermOfCode_eq_codeView n]
    cases h0 : n.bodd <;> cases h1 : n.div2.bodd
    all_goals
      simp [lnMaxFVStep, lnCodeChildren, lnMaxFVCode, lnTermCodeView, h0, h1,
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv, Finset.sup_union]

private def lnFreshCode (n : Nat) : Nat := lnMaxFVCode n + 1

private theorem lnFreshCode_primrec : Primrec lnFreshCode := by
  unfold lnFreshCode
  exact Primrec.nat_add.comp lnMaxFVCode_primrec (Primrec.const 1)

private theorem lnFreshCode_eq_lnFreshNat (t : LNTerm) :
    lnFreshCode (lnTermCode t) = lnFreshNat t := by
  simp [lnFreshCode, lnMaxFVCode, lnFreshNat, lnTermOfCode_code]

private theorem lnOpenCode_fvar_size (i x c : Nat) :
    lnSizeCode (lnOpenCode ((i, 4 * x + 1), c)) = lnSizeCode c := by
  have hsub : lnTermOfCode (4 * x + 1) =
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar x := by
    change lnTermOfCode (lnTermCode (.fvar x)) = .fvar x
    exact lnTermOfCode_code (.fvar x)
  calc
    lnSizeCode (lnOpenCode ((i, 4 * x + 1), c)) =
        lnTermNodeCount (lnTermOfCode (lnOpenCode ((i, 4 * x + 1), c))) :=
      lnSizeCode_decodeNodeCount _
    _ = lnTermNodeCount (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec i
        (.fvar x) (lnTermOfCode c)) := by
      simp [lnOpenCode, hsub, lnTermOfCode_code]
    _ = lnTermNodeCount (lnTermOfCode c) := lnTermNodeCount_openRec_fvar i x _
    _ = lnSizeCode c := (lnSizeCode_decodeNodeCount c).symm

private def lnLeftmostChildren (n : Nat) : List Nat :=
  if n.bodd then
    if n.div2.bodd then
      let p := Nat.unpair (n.div2.div2)
      if p.1.bodd then
        if p.1.div2.bodd then [p.1, p.2] else [p.2]
      else if p.1.div2.bodd then [] else [p.2]
    else []
  else if n.div2.bodd then
    let body := n.div2.div2
    let x := lnFreshCode body
    [lnOpenCode ((0, 4 * x + 1), body)]
  else []

private theorem lnLeftmostChildren_primrec : Primrec lnLeftmostChildren := by
  let q : Nat → Nat := fun n => n.div2.div2
  let p1 : Nat → Nat := fun n => (Nat.unpair (q n)).1
  let p2 : Nat → Nat := fun n => (Nat.unpair (q n)).2
  have hq : Primrec q := by
    dsimp [q]
    exact Primrec.nat_div2.comp (Primrec.nat_div2.comp Primrec.id)
  have hp1 : Primrec p1 := by
    dsimp [p1]
    exact Primrec.fst.comp (Primrec.unpair.comp hq)
  have hp2 : Primrec p2 := by
    dsimp [p2]
    exact Primrec.snd.comp (Primrec.unpair.comp hq)
  have hBoth : Primrec (fun n : Nat => p1 n :: p2 n :: []) :=
    Primrec.list_cons.comp hp1 (Primrec.list_cons.comp hp2 (Primrec.const []))
  have hRight : Primrec (fun n : Nat => p2 n :: []) :=
    Primrec.list_cons.comp hp2 (Primrec.const [])
  have hNil : Primrec (fun _ : Nat => ([] : List Nat)) := Primrec.const []
  have hfn0 : Primrec (fun n : Nat => (p1 n).bodd) := Primrec.nat_bodd.comp hp1
  have hfn1 : Primrec (fun n : Nat => (p1 n).div2.bodd) :=
    Primrec.nat_bodd.comp (Primrec.nat_div2.comp hp1)
  let appChildren : Nat → List Nat := fun n =>
    if (p1 n).bodd then
      if (p1 n).div2.bodd then p1 n :: p2 n :: [] else p2 n :: []
    else if (p1 n).div2.bodd then [] else p2 n :: []
  have hAppChildren : Primrec appChildren := by
    dsimp [appChildren]
    simpa [Bool.cond_decide] using Primrec.cond hfn0 (Primrec.cond hfn1 hBoth hRight)
      (Primrec.cond hfn1 hNil hRight)
  have hFresh : Primrec (fun n : Nat => lnFreshCode (q n)) :=
    lnFreshCode_primrec.comp hq
  have hFreshCode : Primrec (fun n : Nat => 4 * lnFreshCode (q n) + 1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) hFresh)
      (Primrec.const 1)
  have hContext : Primrec (fun n : Nat => (0, 4 * lnFreshCode (q n) + 1)) :=
    Primrec.pair (Primrec.const 0) hFreshCode
  have hOpenState : Primrec (fun n : Nat => ((0, 4 * lnFreshCode (q n) + 1), q n)) :=
    Primrec.pair hContext hq
  have hOpened : Primrec (fun n : Nat =>
      lnOpenCode ((0, 4 * lnFreshCode (q n) + 1), q n)) := by
    exact lnOpenCode_primrec.comp hOpenState
  let absChildren : Nat → List Nat := fun n =>
    lnOpenCode ((0, 4 * lnFreshCode (q n) + 1), q n) :: []
  have hAbsChildren : Primrec absChildren := by
    dsimp [absChildren]
    exact Primrec.list_cons.comp hOpened (Primrec.const [])
  have htag0 : Primrec (fun n : Nat => n.bodd) := Primrec.nat_bodd
  have htag1 : Primrec (fun n : Nat => n.div2.bodd) :=
    Primrec.nat_bodd.comp Primrec.nat_div2
  let root : Nat → List Nat := fun n =>
    if n.bodd then if n.div2.bodd then appChildren n else []
    else if n.div2.bodd then absChildren n else []
  have hroot : Primrec root := by
    dsimp [root]
    simpa [Bool.cond_decide] using Primrec.cond htag0
      (Primrec.cond htag1 hAppChildren hNil) (Primrec.cond htag1 hAbsChildren hNil)
  change Primrec root
  exact hroot

private theorem lnLeftmostChildren_size_lt {n child : Nat}
    (hchild : child ∈ lnLeftmostChildren n) : lnSizeCode child < lnSizeCode n := by
  cases h0 : n.bodd <;> cases h1 : n.div2.bodd
  · simp [lnLeftmostChildren, h0, h1] at hchild
  · have hchild' : child =
        lnOpenCode ((0, 4 * lnFreshCode (n.div2.div2) + 1), n.div2.div2) := by
      simpa [lnLeftmostChildren, h0, h1] using hchild
    rw [hchild', lnOpenCode_fvar_size]
    have hbody : n.div2.div2 ∈ lnCodeChildren n := by
      simp [lnCodeChildren, h0, h1]
    exact lnCodeChildren_size_lt hbody
  · simp [lnLeftmostChildren, h0, h1] at hchild
  · let p := Nat.unpair (n.div2.div2)
    have hchild' : child = p.1 ∨ child = p.2 := by
      cases hfn0 : p.1.bodd <;> cases hfn1 : p.1.div2.bodd
      · have hchild2 : child = p.2 := by
          simpa [lnLeftmostChildren, p, h0, h1, hfn0, hfn1] using hchild
        exact Or.inr hchild2
      · simp [lnLeftmostChildren, p, h0, h1, hfn0, hfn1] at hchild
      · have hchild2 : child = p.2 := by
          simpa [lnLeftmostChildren, p, h0, h1, hfn0, hfn1] using hchild
        exact Or.inr hchild2
      · simpa [lnLeftmostChildren, p, h0, h1, hfn0, hfn1] using hchild
    have hp1 : p.1 ∈ lnCodeChildren n := by simp [lnCodeChildren, p, h0, h1]
    have hp2 : p.2 ∈ lnCodeChildren n := by simp [lnCodeChildren, p, h0, h1]
    rcases hchild' with h | h
    · rw [h]
      exact lnCodeChildren_size_lt hp1
    · rw [h]
      exact lnCodeChildren_size_lt hp2

private def lnAppCode (p : Nat × Nat) : Nat :=
  4 * Nat.pair p.1 p.2 + 3

private def lnAbsCode (body : Nat) : Nat := 4 * body + 2

private def lnLeftmostStepValue (n : Nat) (outputs : List (Option Nat)) : Option Nat :=
  if n.bodd then
    if n.div2.bodd then
      let p := Nat.unpair (n.div2.div2)
      if p.1.bodd then
        if p.1.div2.bodd then
          Option.casesOn (outputs.getD 0 none)
            ((outputs.getD 1 none).map (fun arg' => lnAppCode (p.1, arg')))
            (fun fn' => some (lnAppCode (fn', p.2)) )
        else (outputs.getD 0 none).map (fun arg' => lnAppCode (p.1, arg'))
      else if p.1.div2.bodd then
        some (lnOpenCode ((0, p.2), p.1.div2.div2))
      else (outputs.getD 0 none).map (fun arg' => lnAppCode (p.1, arg'))
    else none
  else if n.div2.bodd then
    let body := n.div2.div2
    let fresh := lnFreshCode body
    (outputs.getD 0 none).map (fun body' =>
      lnAbsCode (lnCloseCode ((0, fresh), body')))
  else none

private def lnLeftmostStepCode : Nat → Option Nat
  | n => lnLeftmostStepValue n
      ((lnLeftmostChildren n).attach.map fun child => lnLeftmostStepCode child.1)
termination_by n => lnSizeCode n
decreasing_by
  all_goals
    simp_wf
    apply lnLeftmostChildren_size_lt
    exact child.2

private theorem lnAppCode_primrec : Primrec lnAppCode := by
  have hpair : Primrec (fun p : Nat × Nat => Nat.pair p.1 p.2) :=
    Primrec₂.uncurry.mpr Primrec₂.natPair
  change Primrec (fun p : Nat × Nat => 4 * Nat.pair p.1 p.2 + 3)
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4) hpair) (Primrec.const 3)

private theorem lnAbsCode_primrec : Primrec lnAbsCode := by
  unfold lnAbsCode
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 2)

private theorem lnLeftmostStepValue_primrec : Primrec₂ lnLeftmostStepValue := by
  apply Primrec₂.uncurry.mp
  change Primrec (fun s : Nat × List (Option Nat) => lnLeftmostStepValue s.1 s.2)
  let code : Nat × List (Option Nat) → Nat := fun s => s.1
  let outputs : Nat × List (Option Nat) → List (Option Nat) := fun s => s.2
  let q : Nat × List (Option Nat) → Nat := fun s => (code s).div2.div2
  let fn : Nat × List (Option Nat) → Nat := fun s => (Nat.unpair (q s)).1
  let arg : Nat × List (Option Nat) → Nat := fun s => (Nat.unpair (q s)).2
  let body : Nat × List (Option Nat) → Nat := fun s => (fn s).div2.div2
  let out0 : Nat × List (Option Nat) → Option Nat := fun s => (outputs s).getD 0 none
  let out1 : Nat × List (Option Nat) → Option Nat := fun s => (outputs s).getD 1 none
  have hcode : Primrec code := by dsimp [code]; exact Primrec.fst
  have houtputs : Primrec outputs := by dsimp [outputs]; exact Primrec.snd
  have hq : Primrec q := by
    dsimp [q]
    exact Primrec.nat_div2.comp (Primrec.nat_div2.comp hcode)
  have hfn : Primrec fn := by
    dsimp [fn]
    exact Primrec.fst.comp (Primrec.unpair.comp hq)
  have harg : Primrec arg := by
    dsimp [arg]
    exact Primrec.snd.comp (Primrec.unpair.comp hq)
  have hbody : Primrec body := by
    dsimp [body]
    exact Primrec.nat_div2.comp (Primrec.nat_div2.comp hfn)
  have hOut0 : Primrec out0 := by
    dsimp [out0, outputs]
    exact (Primrec.list_getD (none : Option Nat)).comp Primrec.snd (Primrec.const 0)
  have hOut1 : Primrec out1 := by
    dsimp [out1, outputs]
    exact (Primrec.list_getD (none : Option Nat)).comp Primrec.snd (Primrec.const 1)
  have hTag0 : Primrec (fun s : Nat × List (Option Nat) => (code s).bodd) :=
    Primrec.nat_bodd.comp hcode
  have hTag1 : Primrec (fun s : Nat × List (Option Nat) => (code s).div2.bodd) :=
    Primrec.nat_bodd.comp (Primrec.nat_div2.comp hcode)
  have hFnTag0 : Primrec (fun s : Nat × List (Option Nat) => (fn s).bodd) :=
    Primrec.nat_bodd.comp hfn
  have hFnTag1 : Primrec (fun s : Nat × List (Option Nat) => (fn s).div2.bodd) :=
    Primrec.nat_bodd.comp (Primrec.nat_div2.comp hfn)
  let appPairFn : (Nat × List (Option Nat)) × Nat → Nat × Nat :=
    fun p => (p.2, arg p.1)
  let appPairArg : (Nat × List (Option Nat)) × Nat → Nat × Nat :=
    fun p => (fn p.1, p.2)
  have hAppPairFn : Primrec appPairFn := by
    dsimp [appPairFn]
    exact Primrec.pair Primrec.snd (harg.comp Primrec.fst)
  have hAppPairArg : Primrec appPairArg := by
    dsimp [appPairArg]
    exact Primrec.pair (hfn.comp Primrec.fst) Primrec.snd
  have hAppCodeFn : Primrec (fun p : (Nat × List (Option Nat)) × Nat =>
      lnAppCode (p.2, arg p.1)) := by
    exact lnAppCode_primrec.comp hAppPairFn
  have hAppCodeArg : Primrec (fun p : (Nat × List (Option Nat)) × Nat =>
      lnAppCode (fn p.1, p.2)) := by
    exact lnAppCode_primrec.comp hAppPairArg
  have hAppMapFn : Primrec₂ (fun s fn' => lnAppCode (fn', arg s)) := by
    apply Primrec₂.uncurry.mp
    change Primrec (fun p : (Nat × List (Option Nat)) × Nat =>
      lnAppCode (p.2, arg p.1))
    exact hAppCodeFn
  have hAppMapArg : Primrec₂ (fun s arg' => lnAppCode (fn s, arg')) := by
    apply Primrec₂.uncurry.mp
    change Primrec (fun p : (Nat × List (Option Nat)) × Nat =>
      lnAppCode (fn p.1, p.2))
    exact hAppCodeArg
  let appFallback : Nat × List (Option Nat) → Option Nat := fun s =>
    (out1 s).map (fun arg' => lnAppCode (fn s, arg'))
  have hAppFallback : Primrec appFallback := by
    change Primrec (fun s : Nat × List (Option Nat) =>
      (out1 s).map (fun arg' => lnAppCode (fn s, arg')))
    exact Primrec.option_map hOut1 hAppMapArg
  have hAppSuccess : Primrec₂ (fun s fn' => some (lnAppCode (fn', arg s))) := by
    apply Primrec₂.uncurry.mp
    change Primrec (fun p : (Nat × List (Option Nat)) × Nat =>
      some (lnAppCode (p.2, arg p.1)))
    exact Primrec.option_some.comp hAppCodeFn
  let appFunction : Nat × List (Option Nat) → Option Nat := fun s =>
    Option.casesOn (out0 s) (appFallback s) (fun fn' => some (lnAppCode (fn', arg s)))
  have hAppFunction : Primrec appFunction := by
    dsimp [appFunction]
    exact Primrec.option_casesOn hOut0 hAppFallback hAppSuccess
  let appVariable : Nat × List (Option Nat) → Option Nat := fun s =>
    (out0 s).map (fun arg' => lnAppCode (fn s, arg'))
  have hAppVariable : Primrec appVariable := by
    change Primrec (fun s : Nat × List (Option Nat) =>
      (out0 s).map (fun arg' => lnAppCode (fn s, arg')))
    exact Primrec.option_map hOut0 hAppMapArg
  let openState : Nat × List (Option Nat) → LnTermRecState :=
    fun s => ((0, arg s), body s)
  have hOpenState : Primrec openState := by
    dsimp [openState]
    exact Primrec.pair (Primrec.pair (Primrec.const 0) harg) hbody
  let betaBranch : Nat × List (Option Nat) → Option Nat := fun s =>
    some (lnOpenCode (openState s))
  have hBeta : Primrec betaBranch :=
    Primrec.option_some.comp (lnOpenCode_primrec.comp hOpenState)
  let fresh : Nat × List (Option Nat) → Nat := fun s => lnFreshCode (q s)
  have hFresh : Primrec fresh := lnFreshCode_primrec.comp hq
  let closeState : (Nat × List (Option Nat)) × Nat → LnTermRecState :=
    fun p => ((0, fresh p.1), p.2)
  have hCloseState : Primrec closeState := by
    dsimp [closeState]
    exact Primrec.pair (Primrec.pair (Primrec.const 0) (hFresh.comp Primrec.fst)) Primrec.snd
  have hCloseCode : Primrec (fun p : (Nat × List (Option Nat)) × Nat =>
      lnCloseCode (closeState p)) :=
    lnCloseCode_primrec.comp hCloseState
  have hAbsValue : Primrec (fun p : (Nat × List (Option Nat)) × Nat =>
      lnAbsCode (lnCloseCode (closeState p))) :=
    lnAbsCode_primrec.comp hCloseCode
  have hAbsMap : Primrec₂ (fun s body' =>
      lnAbsCode (lnCloseCode ((0, fresh s), body'))) := by
    apply Primrec₂.uncurry.mp
    change Primrec (fun p : (Nat × List (Option Nat)) × Nat =>
      lnAbsCode (lnCloseCode ((0, fresh p.1), p.2)))
    exact hAbsValue
  let absBranch : Nat × List (Option Nat) → Option Nat := fun s =>
    (out0 s).map (fun body' => lnAbsCode (lnCloseCode ((0, fresh s), body')))
  have hAbs : Primrec absBranch := by
    change Primrec (fun s : Nat × List (Option Nat) =>
      (out0 s).map (fun body' => lnAbsCode (lnCloseCode ((0, fresh s), body'))))
    exact Primrec.option_map hOut0 hAbsMap
  let appBranch : Nat × List (Option Nat) → Option Nat := fun s =>
    if (fn s).bodd then
      if (fn s).div2.bodd then appFunction s else appVariable s
    else if (fn s).div2.bodd then betaBranch s else appVariable s
  have hAppBranch : Primrec appBranch := by
    dsimp [appBranch]
    simpa [Bool.cond_decide] using Primrec.cond hFnTag0
      (Primrec.cond hFnTag1 hAppFunction hAppVariable)
      (Primrec.cond hFnTag1 hBeta hAppVariable)
  let root : Nat × List (Option Nat) → Option Nat := fun s =>
    if (code s).bodd then
      if (code s).div2.bodd then appBranch s else none
    else if (code s).div2.bodd then absBranch s else none
  have hRoot : Primrec root := by
    dsimp [root]
    simpa [Bool.cond_decide] using Primrec.cond hTag0
      (Primrec.cond hTag1 hAppBranch (Primrec.const none))
      (Primrec.cond hTag1 hAbs (Primrec.const none))
  simpa [lnLeftmostStepValue, code, outputs, q, fn, arg, body, out0, out1,
    appBranch, root, appFunction, appVariable, appFallback, betaBranch, absBranch, fresh, openState,
    lnAppCode, lnAbsCode, Bool.cond_decide] using hRoot

private theorem lnLeftmostStepStep_primrec : Primrec₂
    (fun n outputs => some (lnLeftmostStepValue n outputs)) := by
  exact Primrec₂.option_some_iff.mpr lnLeftmostStepValue_primrec

private theorem lnLeftmostStepCode_primrec : Primrec lnLeftmostStepCode := by
  refine Primrec.nat_omega_rec' lnLeftmostStepCode
    (m := lnSizeCode) (l := lnLeftmostChildren)
    (g := fun n outputs => some (lnLeftmostStepValue n outputs))
    lnSizeCode_primrec lnLeftmostChildren_primrec lnLeftmostStepStep_primrec ?_ ?_
  · intro n child hchild
    exact lnLeftmostChildren_size_lt hchild
  · intro n
    rw [lnLeftmostStepCode.eq_def]
    congr 1
    exact congrArg (lnLeftmostStepValue n)
      (List.attach_map_val (l := lnLeftmostChildren n) (f := lnLeftmostStepCode)).symm

private theorem lnLeftmostStepCode_eq_value (n : Nat) :
    lnLeftmostStepCode n =
      lnLeftmostStepValue n ((lnLeftmostChildren n).map lnLeftmostStepCode) := by
  rw [lnLeftmostStepCode.eq_def]
  exact congrArg (lnLeftmostStepValue n)
    (List.attach_map_val (l := lnLeftmostChildren n) (f := lnLeftmostStepCode))

private theorem lnTermOfCode_openCode (i sub source : Nat) :
    lnTermOfCode (lnOpenCode ((i, sub), source)) =
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec i
        (lnTermOfCode sub) (lnTermOfCode source) := by
  simp [lnOpenCode, lnTermOfCode_code]

private theorem lnTermOfCode_closeCode (depth freeVar source : Nat) :
    lnTermOfCode (lnCloseCode ((depth, freeVar), source)) =
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec depth freeVar
        (lnTermOfCode source) := by
  simp [lnCloseCode, lnTermOfCode_code]

private theorem lnTermOfCode_appCode (fn arg : Nat) :
    lnTermOfCode (lnAppCode (fn, arg)) =
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.app
        (lnTermOfCode fn) (lnTermOfCode arg) := by
  apply lnTermCode_injective
  calc
    lnTermCode (lnTermOfCode (lnAppCode (fn, arg))) = lnAppCode (fn, arg) :=
      lnTermCode_ofCode _
    _ = lnTermCode (.app (lnTermOfCode fn) (lnTermOfCode arg)) := by
      simp [lnAppCode, lnTermCode, lnTermCode_ofCode]

private theorem lnAppCode_eq_termCode (fn arg : Nat) :
    lnAppCode (fn, arg) =
      lnTermCode (.app (lnTermOfCode fn) (lnTermOfCode arg)) := by
  simp [lnAppCode, lnTermCode, lnTermCode_ofCode]

private theorem lnAbsCloseCode_eq_termCode (depth freeVar : Nat) (body : LNTerm) :
    lnAbsCode (lnCloseCode ((depth, freeVar), lnTermCode body)) =
      lnTermCode (.abs
        (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec depth freeVar body)) := by
  simp [lnAbsCode, lnCloseCode, lnTermOfCode_code, lnTermCode]

private theorem lnLeftmostStepFuel_stable_succ (fuel : Nat) (t : LNTerm)
    (hsize : lnTermNodeCount t ≤ fuel) :
    lnLeftmostStepFuel (fuel + 1) t = lnLeftmostStepFuel fuel t := by
  induction fuel generalizing t with
  | zero =>
      have hpos : 0 < lnTermNodeCount t := by
        cases t <;> simp [lnTermNodeCount]
      omega
  | succ fuel ih =>
      cases t with
      | bvar i => simp [lnLeftmostStepFuel]
      | fvar x => simp [lnLeftmostStepFuel]
      | abs body =>
          let x := lnFreshNat body
          let openBody := Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0
            (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fvar x) body
          have hbody : lnTermNodeCount body ≤ fuel := by
            simp [lnTermNodeCount] at hsize
            omega
          have hopen : lnTermNodeCount openBody ≤ fuel := by
            rw [lnTermNodeCount_openRec_fvar]
            exact hbody
          change (lnLeftmostStepFuel (fuel + 1) openBody).map
              (fun body' => Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.abs
                (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec 0 x body')) =
            (lnLeftmostStepFuel fuel openBody).map
              (fun body' => Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.abs
                (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec 0 x body'))
          exact congrArg (Option.map fun body' =>
            Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.abs
              (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec 0 x body'))
            (ih openBody hopen)
      | app fn arg =>
          cases fn with
          | bvar i =>
              have harg : lnTermNodeCount arg ≤ fuel := by
                simp [lnTermNodeCount] at hsize
                omega
              change (lnLeftmostStepFuel (fuel + 1) arg).map
                  (fun r => Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.app (.bvar i) r) =
                (lnLeftmostStepFuel fuel arg).map
                  (fun r => Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.app (.bvar i) r)
              exact congrArg (Option.map
                (fun r => Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.app (.bvar i) r))
                (ih arg harg)
          | fvar x =>
              have harg : lnTermNodeCount arg ≤ fuel := by
                simp [lnTermNodeCount] at hsize
                omega
              change (lnLeftmostStepFuel (fuel + 1) arg).map
                  (fun r => Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.app (.fvar x) r) =
                (lnLeftmostStepFuel fuel arg).map
                  (fun r => Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.app (.fvar x) r)
              exact congrArg (Option.map
                (fun r => Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.app (.fvar x) r))
                (ih arg harg)
          | abs body => simp [lnLeftmostStepFuel]
          | app fn₁ fn₂ =>
              have hfn : lnTermNodeCount (.app fn₁ fn₂) ≤ fuel := by
                simp [lnTermNodeCount] at hsize ⊢
                omega
              have harg : lnTermNodeCount arg ≤ fuel := by
                simp [lnTermNodeCount] at hsize
                omega
              have hfnEq := ih (.app fn₁ fn₂) hfn
              have hargEq := ih arg harg
              simp [lnLeftmostStepFuel, hfnEq, hargEq]

private theorem lnLeftmostStepFuel_stable (fuel : Nat) (t : LNTerm)
    (hsize : lnTermNodeCount t ≤ fuel) :
    lnLeftmostStepFuel fuel t = lnLeftmostStepFuel (lnTermNodeCount t) t := by
  induction fuel generalizing t with
  | zero =>
      have hpos : 0 < lnTermNodeCount t := by
        cases t <;> simp [lnTermNodeCount]
      omega
  | succ fuel ih =>
      by_cases hsmall : lnTermNodeCount t ≤ fuel
      · calc
          lnLeftmostStepFuel (fuel + 1) t = lnLeftmostStepFuel fuel t :=
            lnLeftmostStepFuel_stable_succ fuel t hsmall
          _ = lnLeftmostStepFuel (lnTermNodeCount t) t := ih t hsmall
      · have hEq : lnTermNodeCount t = fuel + 1 := by omega
        rw [hEq]

private theorem lnLeftmostStepCode_eq_fuel (n : Nat) :
    lnLeftmostStepCode n =
      (lnLeftmostStepFuel (lnSizeCode n) (lnTermOfCode n)).map lnTermCode := by
  have main : ∀ k, ∀ n, lnSizeCode n = k →
      lnLeftmostStepCode n =
        (lnLeftmostStepFuel k (lnTermOfCode n)).map lnTermCode := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro n hk
        have hkTerm : k = lnTermNodeCount (lnTermOfCode n) :=
          hk.symm.trans (lnSizeCode_decodeNodeCount n)
        cases h0 : n.bodd <;> cases h1 : n.div2.bodd
        · have hterm : lnTermOfCode n = .bvar (n.div2.div2) := by
            rw [lnTermOfCode_eq_codeView n, lnTermCodeView]
            simp [h0, h1]
          have hkOne : k = 1 := by
            calc
              k = lnTermNodeCount (lnTermOfCode n) := hkTerm
              _ = 1 := by simp [hterm, lnTermNodeCount]
          rw [lnLeftmostStepCode_eq_value n, hterm, hkOne]
          simp [lnLeftmostStepValue, lnLeftmostChildren, h0, h1,
            lnLeftmostStepFuel, lnTermNodeCount]
        · let bodyCode := n.div2.div2
          let body := lnTermOfCode bodyCode
          have hterm : lnTermOfCode n = .abs body := by
            rw [lnTermOfCode_eq_codeView n, lnTermCodeView]
            simp [body, bodyCode, h0, h1]
          have hkAbs : k = lnTermNodeCount (.abs body) := by
            calc
              k = lnTermNodeCount (lnTermOfCode n) := hkTerm
              _ = lnTermNodeCount (.abs body) := by rw [hterm]
          let openedCode := lnOpenCode ((0, 4 * lnFreshCode bodyCode + 1), bodyCode)
          let openedTerm := Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0
            (.fvar (lnFreshNat body)) body
          have hFresh : lnFreshCode bodyCode = lnFreshNat body := by
            dsimp [body]
            calc
              lnFreshCode bodyCode = lnFreshCode (lnTermCode (lnTermOfCode bodyCode)) :=
                congrArg lnFreshCode (lnTermCode_ofCode bodyCode).symm
              _ = lnFreshNat (lnTermOfCode bodyCode) :=
                lnFreshCode_eq_lnFreshNat (lnTermOfCode bodyCode)
          have hsub : lnTermOfCode (4 * lnFreshCode bodyCode + 1) = .fvar (lnFreshCode bodyCode) := by
            change lnTermOfCode (lnTermCode (.fvar (lnFreshCode bodyCode))) = _
            exact lnTermOfCode_code _
          have hOpenDecode : lnTermOfCode openedCode = openedTerm := by
            change lnTermOfCode (lnOpenCode ((0, 4 * lnFreshCode bodyCode + 1), bodyCode)) = _
            rw [lnTermOfCode_openCode, hsub, hFresh]
          have hOpenSize : lnSizeCode openedCode = lnTermNodeCount body := by
            calc
              lnSizeCode openedCode = lnTermNodeCount (lnTermOfCode openedCode) :=
                lnSizeCode_decodeNodeCount _
              _ = lnTermNodeCount openedTerm := by rw [hOpenDecode]
              _ = lnTermNodeCount body := lnTermNodeCount_openRec_fvar 0 (lnFreshNat body) body
          have hOpenSizeTerm : lnSizeCode openedCode = lnTermNodeCount openedTerm := by
            rw [lnSizeCode_decodeNodeCount, hOpenDecode]
          have hOpenMem : openedCode ∈ lnLeftmostChildren n := by
            simp [lnLeftmostChildren, h0, h1, openedCode, bodyCode]
          have hOpenLt : lnSizeCode openedCode < k := by
            have h := lnLeftmostChildren_size_lt hOpenMem
            rw [hk] at h
            exact h
          have hOpenIH : lnLeftmostStepCode openedCode =
              (lnLeftmostStepFuel (lnTermNodeCount openedTerm) openedTerm).map lnTermCode := by
            have h := ih (lnSizeCode openedCode) hOpenLt openedCode rfl
            simpa [hOpenSizeTerm, hOpenDecode] using h
          have hOpenNodeCount : lnTermNodeCount openedTerm = lnTermNodeCount body := by
            calc
              lnTermNodeCount openedTerm = lnSizeCode openedCode := hOpenSizeTerm.symm
              _ = lnTermNodeCount body := hOpenSize
          have hOpenIHBody : lnLeftmostStepCode openedCode =
              (lnLeftmostStepFuel (lnTermNodeCount body) openedTerm).map lnTermCode := by
            rw [hOpenNodeCount] at hOpenIH
            exact hOpenIH
          have hNum : lnLeftmostStepCode n =
              (lnLeftmostStepCode openedCode).map (fun body' =>
                lnAbsCode (lnCloseCode ((0, lnFreshCode bodyCode), body'))) := by
            rw [lnLeftmostStepCode_eq_value n]
            simp [lnLeftmostStepValue, lnLeftmostChildren, h0, h1, openedCode, bodyCode]
          have hTermStep : lnLeftmostStepFuel k (.abs body) =
              (lnLeftmostStepFuel (lnTermNodeCount body) openedTerm).map
                (fun body' => .abs
                  (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.closeRec 0
                    (lnFreshNat body) body')) := by
            rw [hkAbs]
            simp [lnLeftmostStepFuel, lnTermNodeCount, openedTerm]
          rw [hNum, hterm, hTermStep]
          cases hOpenStep : lnLeftmostStepFuel (lnTermNodeCount body) openedTerm with
          | none =>
              have hOpenNone : lnLeftmostStepCode openedCode = none := by
                rw [hOpenIHBody, hOpenStep]
                rfl
              rw [hOpenNone]
              simp [hOpenStep]
          | some body' =>
              have hOpenSome : lnLeftmostStepCode openedCode = some (lnTermCode body') := by
                rw [hOpenIHBody, hOpenStep]
                rfl
              rw [hOpenSome]
              simp [hOpenStep, lnAbsCloseCode_eq_termCode, hFresh]
        · have hterm : lnTermOfCode n = .fvar (n.div2.div2) := by
            rw [lnTermOfCode_eq_codeView n, lnTermCodeView]
            simp [h0, h1]
          have hkOne : k = 1 := by
            calc
              k = lnTermNodeCount (lnTermOfCode n) := hkTerm
              _ = 1 := by simp [hterm, lnTermNodeCount]
          rw [lnLeftmostStepCode_eq_value n, hterm, hkOne]
          simp [lnLeftmostStepValue, lnLeftmostChildren, h0, h1,
            lnLeftmostStepFuel, lnTermNodeCount]
        · let p := Nat.unpair (n.div2.div2)
          let fnCode := p.1
          let argCode := p.2
          let fn := lnTermOfCode fnCode
          let arg := lnTermOfCode argCode
          have hP1 : (Nat.unpair (n.div2.div2)).1 = fnCode := rfl
          have hP2 : (Nat.unpair (n.div2.div2)).2 = argCode := rfl
          have hterm : lnTermOfCode n = .app fn arg := by
            change lnTermOfCode n = .app
              (lnTermOfCode (Nat.unpair (n.div2.div2)).1)
              (lnTermOfCode (Nat.unpair (n.div2.div2)).2)
            rw [lnTermOfCode_eq_codeView n, lnTermCodeView, h0, h1]
          have hkApp : k = lnTermNodeCount fn + lnTermNodeCount arg + 1 := by
            calc
              k = lnTermNodeCount (lnTermOfCode n) := hkTerm
              _ = lnTermNodeCount (.app fn arg) := by rw [hterm]
              _ = lnTermNodeCount fn + lnTermNodeCount arg + 1 := by simp [lnTermNodeCount]
          have hfnCode : lnTermCode fn = fnCode := by
            simpa [fn] using lnTermCode_ofCode fnCode
          have hargCode : lnTermCode arg = argCode := by
            simpa [arg] using lnTermCode_ofCode argCode
          have hfnMem : fnCode ∈ lnCodeChildren n := by
            simp only [lnCodeChildren, h0, h1]
            change fnCode ∈ [fnCode, argCode]
            simp
          have hargMem : argCode ∈ lnCodeChildren n := by
            simp only [lnCodeChildren, h0, h1]
            change argCode ∈ [fnCode, argCode]
            simp
          have hfnLt : lnSizeCode fnCode < k := by
            have h := lnCodeChildren_size_lt hfnMem
            rw [hk] at h
            exact h
          have hargLt : lnSizeCode argCode < k := by
            have h := lnCodeChildren_size_lt hargMem
            rw [hk] at h
            exact h
          have hfnIH := ih (lnSizeCode fnCode) hfnLt fnCode rfl
          have hargIH := ih (lnSizeCode argCode) hargLt argCode rfl
          rw [lnSizeCode_decodeNodeCount fnCode] at hfnIH
          rw [lnSizeCode_decodeNodeCount argCode] at hargIH
          let appFuel := lnTermNodeCount fn + lnTermNodeCount arg
          have hfnStable : lnLeftmostStepFuel appFuel fn =
              lnLeftmostStepFuel (lnTermNodeCount fn) fn :=
            lnLeftmostStepFuel_stable appFuel fn (by omega)
          have hargStable : lnLeftmostStepFuel appFuel arg =
              lnLeftmostStepFuel (lnTermNodeCount arg) arg :=
            lnLeftmostStepFuel_stable appFuel arg (by omega)
          have hfnParent : lnLeftmostStepCode fnCode =
              (lnLeftmostStepFuel appFuel fn).map lnTermCode := by
            calc
              lnLeftmostStepCode fnCode =
                  (lnLeftmostStepFuel (lnTermNodeCount fn) fn).map lnTermCode := by
                    simpa [fn] using hfnIH
              _ = (lnLeftmostStepFuel appFuel fn).map lnTermCode := by rw [← hfnStable]
          have hargParent : lnLeftmostStepCode argCode =
              (lnLeftmostStepFuel appFuel arg).map lnTermCode := by
            calc
              lnLeftmostStepCode argCode =
                  (lnLeftmostStepFuel (lnTermNodeCount arg) arg).map lnTermCode := by
                    simpa [arg] using hargIH
              _ = (lnLeftmostStepFuel appFuel arg).map lnTermCode := by rw [← hargStable]
          have hAppCodeArg (arg' : LNTerm) :
              lnAppCode (fnCode, lnTermCode arg') = lnTermCode (.app fn arg') := by
            simp [lnAppCode, lnTermCode, hfnCode]
          have hAppCodeFn (fn' : LNTerm) :
              lnAppCode (lnTermCode fn', argCode) = lnTermCode (.app fn' arg) := by
            simp [lnAppCode, lnTermCode, hargCode]
          cases hfn0 : fnCode.bodd <;> cases hfn1 : fnCode.div2.bodd
          · have hfnTerm : fn = .bvar (fnCode.div2.div2) := by
              change lnTermOfCode fnCode = .bvar (fnCode.div2.div2)
              rw [lnTermOfCode_eq_codeView fnCode, lnTermCodeView, hfn0, hfn1]
            have hAppCodeArgVar (arg' : LNTerm) :
                lnAppCode (fnCode, lnTermCode arg') =
                  lnTermCode (.app (.bvar (fnCode.div2.div2)) arg') := by
              simpa [hfnTerm] using hAppCodeArg arg'
            have hcallback :
                (fun code => lnAppCode (fnCode, code)) ∘ lnTermCode =
                  lnTermCode ∘ (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.app
                    (.bvar (fnCode.div2.div2))) := by
              funext arg'
              exact hAppCodeArgVar arg'
            rw [lnLeftmostStepCode_eq_value n, hterm, hkApp, hfnTerm]
            simp [lnLeftmostStepValue, lnLeftmostChildren, lnLeftmostStepFuel,
              h0, h1, p, hP1, hP2, hfn0, hfn1, appFuel, hargParent, hAppCodeArg,
              hAppCodeArgVar, hfnCode, hargCode, hfnTerm, Function.comp_apply, fnCode, argCode]
            rw [hcallback]
          · let bodyCode := fnCode.div2.div2
            let body := lnTermOfCode bodyCode
            have hfnTerm : fn = .abs body := by
              change lnTermOfCode fnCode = .abs (lnTermOfCode (fnCode.div2.div2))
              rw [lnTermOfCode_eq_codeView fnCode, lnTermCodeView, hfn0, hfn1]
            rw [lnLeftmostStepCode_eq_value n, hterm, hkApp, hfnTerm]
            simp [lnLeftmostStepValue, lnLeftmostChildren, lnLeftmostStepFuel,
              lnOpenCode, h0, h1, p, hP1, hP2, hfn0, hfn1, bodyCode, body, arg]
          · have hfnTerm : fn = .fvar (fnCode.div2.div2) := by
              change lnTermOfCode fnCode = .fvar (fnCode.div2.div2)
              rw [lnTermOfCode_eq_codeView fnCode, lnTermCodeView, hfn0, hfn1]
            have hAppCodeArgFvar (arg' : LNTerm) :
                lnAppCode (fnCode, lnTermCode arg') =
                  lnTermCode (.app (.fvar (fnCode.div2.div2)) arg') := by
              simpa [hfnTerm] using hAppCodeArg arg'
            have hcallback :
                (fun code => lnAppCode (fnCode, code)) ∘ lnTermCode =
                  lnTermCode ∘ (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.app
                    (.fvar (fnCode.div2.div2))) := by
              funext arg'
              exact hAppCodeArgFvar arg'
            rw [lnLeftmostStepCode_eq_value n, hterm, hkApp, hfnTerm]
            simp [lnLeftmostStepValue, lnLeftmostChildren, lnLeftmostStepFuel,
              h0, h1, p, hP1, hP2, hfn0, hfn1, appFuel, hargParent, hAppCodeArg,
              hAppCodeArgFvar, hfnCode, hargCode, hfnTerm, Function.comp_apply, fnCode, argCode]
            rw [hcallback]
          · let fnLCode := (Nat.unpair (fnCode.div2.div2)).1
            let fnRCode := (Nat.unpair (fnCode.div2.div2)).2
            let fnL := lnTermOfCode fnLCode
            let fnR := lnTermOfCode fnRCode
            let fnFuel := lnTermNodeCount (.app fnL fnR) + lnTermNodeCount arg
            have hfnTerm : fn = .app fnL fnR := by
              change lnTermOfCode fnCode = .app
                (lnTermOfCode (Nat.unpair (fnCode.div2.div2)).1)
                (lnTermOfCode (Nat.unpair (fnCode.div2.div2)).2)
              rw [lnTermOfCode_eq_codeView fnCode, lnTermCodeView, hfn0, hfn1]
            have hfnParent' := hfnParent
            rw [hfnTerm] at hfnParent'
            have hfnCodeApp : fnCode =
                4 * Nat.pair (lnTermCode fnL) (lnTermCode fnR) + 3 := by
              calc
                fnCode = lnTermCode fn := hfnCode.symm
                _ = lnTermCode (.app fnL fnR) := by rw [hfnTerm]
                _ = 4 * Nat.pair (lnTermCode fnL) (lnTermCode fnR) + 3 := rfl
            have happFuel : appFuel = fnFuel := by
              simp [appFuel, fnFuel, hfnTerm, lnTermNodeCount]
            rw [happFuel] at hfnParent'
            have hargParent' := hargParent
            rw [happFuel] at hargParent'
            rw [lnLeftmostStepCode_eq_value n, hterm, hkApp, hfnTerm]
            simp [lnLeftmostStepValue, lnLeftmostChildren, h0, h1, p, hfn0, hfn1,
              hfnParent', hargParent', fnFuel, lnLeftmostStepFuel, hAppCodeFn, hAppCodeArg,
              fnCode, argCode]
            cases hfnStep : lnLeftmostStepFuel fnFuel (.app fnL fnR) with
            | none =>
                cases hargStep : lnLeftmostStepFuel fnFuel arg with
                | none => simp [hfnStep, hargStep]
                | some arg' => simp [hfnStep, hargStep, hAppCodeArg, hfnCodeApp, hP1, lnAppCode, lnTermCode]
            | some fn' =>
                simp [hfnStep, hAppCodeFn, hP2, hargCode, lnAppCode, lnTermCode]
  exact main (lnSizeCode n) n rfl

private theorem lnLeftmostStepCode_agrees (n : Nat) :
    lnLeftmostStepCode n =
      (lnLeftmostStep? (lnTermOfCode n)).map lnTermCode := by
  rw [lnLeftmostStep?]
  rw [← lnSizeCode_decodeNodeCount n]
  exact lnLeftmostStepCode_eq_fuel n

private theorem lnBetaAt_redexCount_pos {i : Nat} {t u : LNTerm}
    (h : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt i t u) :
    0 < Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes t := by
  induction h with
  | outer => simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes]
  | @appL i' M M' N h ih =>
      have hle := Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes_app_le M N
      omega
  | @appR i' M M' N h ih =>
      have hle := Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes_app_le N M
      omega
  | abs xs h ih =>
      obtain ⟨x, hx⟩ := Cslib.fresh_exists xs
      have hpos := ih x hx
      simpa [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes,
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes_open_fvar] using hpos

private theorem lnBetaAtZero_unique (t u v : LNTerm)
    (h₁ : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt 0 t u)
    (h₂ : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt 0 t v) : u = v := by
  have main : ∀ n, ∀ t u v : LNTerm, lnTermNodeCount t = n →
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt 0 t u →
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt 0 t v → u = v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro t u v hsize h₁ h₂
        generalize h₁idx : (0 : Nat) = i₁ at h₁
        generalize h₂idx : (0 : Nat) = i₂ at h₂
        cases h₁ with
        | @outer M N lcM lcN =>
            cases h₂ with
            | @outer M₂ N₂ lcM₂ lcN₂ => rfl
            | @appL j M₂ M₂' N₂ h₂L =>
                have hAbsM : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.IsAbs (.abs M) := .abs M
                have hidx := h₂idx
                simp [hAbsM] at hidx
            | @appR j M₂ M₂' N₂ h₂R =>
                have hAbsM : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.IsAbs (.abs M) := .abs M
                have hidx := h₂idx
                simp [hAbsM] at hidx
        | @appL i M M' N h₁L =>
            have hMSize : lnTermNodeCount M < n := by
              simp [lnTermNodeCount] at hsize
              omega
            by_cases hAbs : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.IsAbs M
            · have hidx := h₁idx
              simp [hAbs] at hidx
            · have hi : i = 0 := by
                have hidx := h₁idx
                simp [hAbs] at hidx
                omega
              have h₁L0 : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt 0 M M' := by
                simpa [hi] using h₁L
              cases h₂ with
              | @appL j M M₂ N h₂L =>
                  have hj : j = 0 := by
                    have hidx := h₂idx
                    simp [hAbs] at hidx
                    omega
                  have h₂L0 : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt 0 M M₂ := by
                    simpa [hj] using h₂L
                  have hMM₂ := ih _ hMSize M M' M₂ rfl h₁L0 h₂L0
                  exact congrArg (fun z => Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.app z N) hMM₂
              | @appR j N N₂ M h₂R =>
                  have hpos := lnBetaAt_redexCount_pos h₁L0
                  have hzero : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes M = 0 := by
                    have hidx := h₂idx
                    simp [hAbs] at hidx
                    omega
                  omega
              | @outer M₂ N₂ lcM₂ lcN₂ =>
                  exact False.elim (hAbs (.abs _))
        | @appR i M M' N h₁R =>
            have hMSize : lnTermNodeCount M < n := by
              simp [lnTermNodeCount] at hsize
              omega
            by_cases hAbs : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.IsAbs N
            · have hidx := h₁idx
              simp [hAbs] at hidx
            · have hidx : i = 0 ∧
                  Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes N = 0 := by
                have hidx := h₁idx
                simp [hAbs] at hidx
                omega
              have h₁R0 : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt 0 M M' := by
                simpa [hidx.1] using h₁R
              cases h₂ with
              | @appL j N N₂ M h₂L =>
                  have hj : j = 0 := by
                    have hjidx := h₂idx
                    simp [hAbs] at hjidx
                    omega
                  have h₂L0 : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt 0 N N₂ := by
                    simpa [hj] using h₂L
                  have hpos := lnBetaAt_redexCount_pos h₂L0
                  omega
              | @appR j M M₂ N h₂R =>
                  have hj : j = 0 := by
                    have hjidx := h₂idx
                    simp [hAbs, hidx.2] at hjidx
                    omega
                  have h₂R0 : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt 0 M M₂ := by
                    simpa [hj] using h₂R
                  have hMM₂ := ih _ hMSize M M' M₂ rfl h₁R0 h₂R0
                  exact congrArg (fun z => Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.app N z) hMM₂
              | @outer M₂ N₂ lcM₂ lcN₂ =>
                  exact False.elim (hAbs (.abs _))
        | @abs _ M M' xs co₁ =>
            have hMSize : lnTermNodeCount M < n := by
              simp [lnTermNodeCount] at hsize
              omega
            have hi : i₁ = 0 := by omega
            cases h₂ with
            | @abs _ M M₂ ys co₂ =>
                have hj : i₂ = 0 := by omega
                obtain ⟨x, hx⟩ := Cslib.fresh_exists
                  (xs ∪ ys ∪
                    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv M ∪
                    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv M' ∪
                    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv M₂)
                have hx₁ : x ∉ xs := by intro h; exact hx (by simp [h])
                have hx₂ : x ∉ ys := by intro h; exact hx (by simp [h])
                have hxM' : x ∉ Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv M' := by
                  intro h; exact hx (by simp [h])
                have hxM₂ : x ∉ Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv M₂ := by
                  intro h; exact hx (by simp [h])
                let opened := Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0
                  (.fvar x) M
                have hopenSize : lnTermNodeCount opened < n := by
                  dsimp [opened, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open']
                  rw [lnTermNodeCount_openRec_fvar]
                  simp [lnTermNodeCount] at hsize
                  omega
                have h₁x : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt 0 opened
                    (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0 (.fvar x) M') := by
                  simpa [opened, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open', hi] using co₁ x hx₁
                have h₂x : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt 0 opened
                    (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0 (.fvar x) M₂) := by
                  simpa [opened, Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open', hj] using co₂ x hx₂
                have hopenEq := ih (lnTermNodeCount opened) hopenSize opened
                  (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0 (.fvar x) M')
                  (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec 0 (.fvar x) M₂)
                  rfl h₁x h₂x
                have hbodyEq :=
                  Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open_injective
                    x M' M₂ hxM' hxM₂
                    (by simpa [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open'] using hopenEq)
                exact congrArg Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.abs hbodyEq
  exact main (lnTermNodeCount t) t u v rfl h₁ h₂

private theorem lnLeftmostStep?_complete (t u : LNTerm)
    (hlc : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC t)
    (h : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt 0 t u) :
    lnLeftmostStep? t = some u := by
  cases hstep : lnLeftmostStep? t with
  | none =>
      have hnormal := (lnLeftmostStep_none_iff_betaNormal t).mp hstep
      have hpos := lnBetaAt_redexCount_pos h
      change Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.countRedexes t = 0 at hnormal
      omega
  | some v =>
      have hsnd := lnLeftmostStepFuel_sound (lnTermNodeCount t) t v le_rfl hlc
        (by simpa [lnLeftmostStep?] using hstep)
      exact congrArg some (lnBetaAtZero_unique t v u hsnd h)

private def lnChurchIterCode : Nat → Nat
  | 0 => 0
  | n + 1 => lnAppCode (4, lnChurchIterCode n)

private theorem lnChurchIterCode_primrec : Primrec lnChurchIterCode := by
  have hstep : Primrec₂ (fun (_ : Nat) (ih : Nat) => lnAppCode (4, ih)) := by
    apply Primrec₂.uncurry.mp
    exact lnAppCode_primrec.comp (Primrec.pair (Primrec.const 4) Primrec.snd)
  refine (Primrec.nat_rec₁ 0 hstep).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [lnChurchIterCode, ih]

private theorem lnChurchIterCode_eq_term (n : Nat) :
    lnChurchIterCode n = lnTermCode (lnChurchIter n (.bvar 1) (.bvar 0)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change lnAppCode (4, lnChurchIterCode n) =
        lnTermCode (.app (.bvar 1) (lnChurchIter n (.bvar 1) (.bvar 0)))
      rw [ih]
      rfl

private def lnChurchCode (n : Nat) : Nat :=
  lnAbsCode (lnAbsCode (lnChurchIterCode n))

private theorem lnChurchCode_primrec : Primrec lnChurchCode := by
  exact lnAbsCode_primrec.comp (lnAbsCode_primrec.comp lnChurchIterCode_primrec)

private theorem lnChurchCode_eq (n : Nat) :
    lnChurchCode n = lnTermCode (lnChurchNumeral n) := by
  simp [lnChurchCode, lnChurchNumeral, lnAbsCode, lnTermCode, lnChurchIterCode_eq_term]

private def lnLeftmostNextCode (n : Nat) : Nat := (lnLeftmostStepCode n).getD n

private theorem lnLeftmostNextCode_primrec : Primrec lnLeftmostNextCode := by
  exact Primrec.option_getD.comp lnLeftmostStepCode_primrec Primrec.id

private def lnLeftmostNextTerm (t : LNTerm) : LNTerm := (lnLeftmostStep? t).getD t

private theorem lnLeftmostNextCode_agrees (n : Nat) :
    lnLeftmostNextCode n = lnTermCode (lnLeftmostNextTerm (lnTermOfCode n)) := by
  unfold lnLeftmostNextCode lnLeftmostNextTerm
  rw [lnLeftmostStepCode_agrees]
  cases hstep : lnLeftmostStep? (lnTermOfCode n) <;>
    simp [hstep, lnTermCode_ofCode]

private theorem lnLeftmostNextCode_term (t : LNTerm) :
    lnLeftmostNextCode (lnTermCode t) = lnTermCode (lnLeftmostNextTerm t) := by
  simpa [lnTermOfCode_code] using lnLeftmostNextCode_agrees (lnTermCode t)

private def lnLeftmostIterCode (fuel code : Nat) : Nat :=
  fuel.rec code (fun _ ih => lnLeftmostNextCode ih)

private theorem lnLeftmostIterCode_primrec : Primrec₂ lnLeftmostIterCode := by
  apply Primrec₂.uncurry.mp
  unfold lnLeftmostIterCode
  have hstep : Primrec₂ (fun (_ : Nat × Nat) (p : Nat × Nat) => lnLeftmostNextCode p.2) := by
    apply Primrec₂.uncurry.mp
    exact lnLeftmostNextCode_primrec.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_rec' Primrec.fst Primrec.snd hstep

private def lnLeftmostIterTerm (fuel : Nat) (t : LNTerm) : LNTerm :=
  fuel.rec t (fun _ ih => lnLeftmostNextTerm ih)

private theorem lnLeftmostIterCode_agrees (fuel n : Nat) :
    lnLeftmostIterCode fuel n = lnTermCode (lnLeftmostIterTerm fuel (lnTermOfCode n)) := by
  induction fuel with
  | zero => simp [lnLeftmostIterCode, lnLeftmostIterTerm, lnTermCode_ofCode]
  | succ fuel ih =>
      change lnLeftmostNextCode (lnLeftmostIterCode fuel n) =
        lnTermCode (lnLeftmostNextTerm (lnLeftmostIterTerm fuel (lnTermOfCode n)))
      rw [ih]
      exact lnLeftmostNextCode_term _

private theorem lnLeftmostIterTerm_shift (fuel : Nat) (t : LNTerm) :
    lnLeftmostIterTerm fuel (lnLeftmostNextTerm t) =
      lnLeftmostNextTerm (lnLeftmostIterTerm fuel t) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
      change lnLeftmostNextTerm (lnLeftmostIterTerm fuel (lnLeftmostNextTerm t)) =
        lnLeftmostNextTerm (lnLeftmostNextTerm (lnLeftmostIterTerm fuel t))
      rw [ih]

private theorem lnLeftmostStep?_sound (t u : LNTerm)
    (hlc : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC t)
    (hstep : lnLeftmostStep? t = some u) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt 0 t u := by
  exact lnLeftmostStepFuel_sound (lnTermNodeCount t) t u le_rfl hlc
    (by simpa [lnLeftmostStep?] using hstep)

private theorem lnLeftmostNextTerm_lc (t : LNTerm)
    (hlc : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC t) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC (lnLeftmostNextTerm t) := by
  cases hstep : lnLeftmostStep? t with
  | none => simpa [lnLeftmostNextTerm, hstep] using hlc
  | some u =>
      have hBeta := lnLeftmostStep?_sound t u hlc hstep
      simpa [lnLeftmostNextTerm, hstep] using hBeta.lc_r hlc

private theorem lnLeftmostNextTerm_reduces (t : LNTerm)
    (hlc : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC t) :
    Relation.ReflTransGen LNFullBeta t (lnLeftmostNextTerm t) := by
  cases hstep : lnLeftmostStep? t with
  | none =>
      simpa [lnLeftmostNextTerm, hstep] using
        (Relation.ReflTransGen.refl : Relation.ReflTransGen LNFullBeta t t)
  | some u =>
      have hBeta := lnLeftmostStep?_sound t u hlc hstep
      have hFull : LNFullBeta t u := hBeta.to_step hlc
      simpa [lnLeftmostNextTerm, hstep] using
        (Relation.ReflTransGen.single hFull)

private theorem lnLeftmostIterTerm_sound (fuel : Nat) (t : LNTerm)
    (hlc : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC t) :
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC (lnLeftmostIterTerm fuel t) ∧
      Relation.ReflTransGen LNFullBeta t (lnLeftmostIterTerm fuel t) := by
  induction fuel with
  | zero => exact ⟨hlc, Relation.ReflTransGen.refl⟩
  | succ fuel ih =>
      have hlcPrev := ih.1
      have hredPrev := ih.2
      constructor
      · simpa [lnLeftmostIterTerm] using lnLeftmostNextTerm_lc _ hlcPrev
      · simpa [lnLeftmostIterTerm] using
          hredPrev.trans (lnLeftmostNextTerm_reduces _ hlcPrev)

private theorem lnLeftmostIterTerm_of_leftmost_steps (t u : LNTerm)
    (hlc : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC t)
    (h : Relation.ReflTransGen
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.BetaAt 0) t u) :
    ∃ fuel, lnLeftmostIterTerm fuel t = u := by
  refine h.head_induction_on
    (motive := fun a _ =>
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC a → ∃ fuel, lnLeftmostIterTerm fuel a = u)
    ?_ ?_ hlc
  · intro _
    exact ⟨0, rfl⟩
  · intro a c hstep hrest ih hla
    have hlcC := hstep.lc_r hla
    obtain ⟨fuel, hrun⟩ := ih hlcC
    have hnext : lnLeftmostNextTerm a = c := by
      change (lnLeftmostStep? a).getD a = c
      rw [lnLeftmostStep?_complete a c hla hstep]
      rfl
    refine ⟨fuel + 1, ?_⟩
    calc
      lnLeftmostIterTerm (fuel + 1) a = lnLeftmostNextTerm (lnLeftmostIterTerm fuel a) := rfl
      _ = lnLeftmostIterTerm fuel (lnLeftmostNextTerm a) :=
        (lnLeftmostIterTerm_shift fuel a).symm
      _ = lnLeftmostIterTerm fuel c := by rw [hnext]
      _ = u := hrun

private def lnLambdaStartCode (M : LNTerm) (n : Nat) : Nat :=
  lnAppCode (lnTermCode M, lnChurchCode n)

private theorem lnLambdaStartCode_eq_termCode (M : LNTerm) (n : Nat) :
    lnLambdaStartCode M n = lnTermCode (.app M (lnChurchNumeral n)) := by
  simp [lnLambdaStartCode, lnAppCode, lnTermCode, lnChurchCode_eq]

private theorem lnTermOfCode_lambdaStart (M : LNTerm) (n : Nat) :
    lnTermOfCode (lnLambdaStartCode M n) = .app M (lnChurchNumeral n) := by
  rw [lnLambdaStartCode_eq_termCode]
  exact lnTermOfCode_code _

/-- Test whether a coded closed lambda application reaches a Church numeral in finite fuel. -/
private def lnLeftmostCandidateByTermCode (termCode n index : Nat) : Option Nat :=
  let witness := Nat.unpair index
  Option.guard
    (fun m => decide (lnLeftmostIterCode witness.1
      (lnAppCode (termCode, lnChurchCode n)) = lnChurchCode m))
    witness.2

/-- The uniform bounded lambda-numeral candidate is primitive recursive. -/
private theorem lnLeftmostCandidateByTermCode_primrec :
    Primrec (fun p : (Nat × Nat) × Nat =>
      lnLeftmostCandidateByTermCode p.1.1 p.1.2 p.2) := by
  have hTime : Primrec (fun p : (Nat × Nat) × Nat => (Nat.unpair p.2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hOutput : Primrec (fun p : (Nat × Nat) × Nat => (Nat.unpair p.2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hStart : Primrec (fun p : (Nat × Nat) × Nat =>
      lnAppCode (p.1.1, lnChurchCode p.1.2)) := by
    exact lnAppCode_primrec.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (lnChurchCode_primrec.comp (Primrec.snd.comp Primrec.fst)))
  have hIter : Primrec (fun p : Nat × Nat => lnLeftmostIterCode p.1 p.2) :=
    Primrec₂.uncurry.mpr lnLeftmostIterCode_primrec
  let runCode : (Nat × Nat) × Nat → Nat := fun p =>
    lnLeftmostIterCode ((Nat.unpair p.2).1) (lnAppCode (p.1.1, lnChurchCode p.1.2))
  have hRun : Primrec runCode := by
    dsimp [runCode]
    exact hIter.comp (Primrec.pair hTime hStart)
  let outputCode : (Nat × Nat) × Nat → Nat := fun p => (Nat.unpair p.2).2
  have hOutputCode : Primrec outputCode := hOutput
  have hRun₂ : Primrec₂ (fun p : (Nat × Nat) × Nat => fun _ : Nat => runCode p) := by
    apply Primrec₂.uncurry.mp
    exact hRun.comp Primrec.fst
  have hChurch₂ : Primrec₂ (fun (_ : (Nat × Nat) × Nat) (m : Nat) => lnChurchCode m) := by
    apply Primrec₂.uncurry.mp
    exact lnChurchCode_primrec.comp Primrec.snd
  have hEq : PrimrecRel (fun p : (Nat × Nat) × Nat => fun m : Nat =>
      runCode p = lnChurchCode m) := Primrec.eq.comp₂ hRun₂ hChurch₂
  have hOpt : Primrec (fun p : (Nat × Nat) × Nat =>
      Option.guard (fun m => decide (runCode p = lnChurchCode m)) (outputCode p)) :=
    Primrec.option_guard hEq hOutputCode
  simpa [lnLeftmostCandidateByTermCode, runCode, outputCode] using hOpt

/-- Prefer the target code's bounded result; use an observed wrapper result only as a diagonal. -/
private def lambdaDiagonalStage (termCode : Nat.Partrec.Code → Nat)
    (q e : Nat.Partrec.Code) (n index : Nat) : Option Nat :=
  match Nat.Partrec.Code.evaln index q n with
  | some m => some m
  | none => (lnLeftmostCandidateByTermCode (termCode e) n index).map Nat.succ

/-- Every finite diagonal-search stage is primitive recursive when term codes are. -/
private theorem lambdaDiagonalStage_primrec (termCode : Nat.Partrec.Code → Nat)
    (hTermCode : Primrec termCode) :
    Primrec (fun p : ((Nat.Partrec.Code × Nat.Partrec.Code) × Nat) × Nat =>
      lambdaDiagonalStage termCode p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let candidate : ((Nat.Partrec.Code × Nat.Partrec.Code) × Nat) × Nat → Option Nat := fun p =>
    lnLeftmostCandidateByTermCode (termCode p.1.1.2) p.1.2 p.2
  have hCandidate : Primrec candidate := by
    dsimp [candidate]
    exact lnLeftmostCandidateByTermCode_primrec.comp <|
      Primrec.pair (Primrec.pair
        (hTermCode.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hCandidateSucc : Primrec (fun p => (candidate p).map Nat.succ) := by
    exact (Primrec.option_map₁ Primrec.succ).comp hCandidate
  let evalCode : ((Nat.Partrec.Code × Nat.Partrec.Code) × Nat) × Nat → Option Nat := fun p =>
    Nat.Partrec.Code.evaln p.2 p.1.1.1 p.1.2
  have hEval : Primrec evalCode := by
    dsimp [evalCode]
    exact Nat.Partrec.Code.primrec_evaln.comp <|
      Primrec.pair (Primrec.pair Primrec.snd
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst)
  have hSome : Primrec₂ (fun (_ : ((Nat.Partrec.Code × Nat.Partrec.Code) × Nat) × Nat) (m : Nat) =>
      (some m : Option Nat)) := by
    apply Primrec₂.uncurry.mp
    exact Primrec.option_some.comp Primrec.snd
  have hStage := Primrec.option_casesOn hEval hCandidateSucc hSome
  unfold lambdaDiagonalStage
  exact hStage.of_eq fun p => by
    cases h : Nat.Partrec.Code.evaln p.2 p.1.1.1 p.1.2 <;>
      simp [evalCode, candidate, h]

/-- Search the diagonal stage function for its first target or wrapper output. -/
private def lambdaDiagonalSearch (termCode : Nat.Partrec.Code → Nat)
    (q e : Nat.Partrec.Code) (n : Nat) : Part Nat :=
  Nat.rfindOpt (lambdaDiagonalStage termCode q e n)

/-- The diagonal search is partial recursive when code-to-term translation is. -/
private theorem lambdaDiagonalSearch_partrec (termCode : Nat.Partrec.Code → Nat)
    (hTermCode : Primrec termCode) (q : Nat.Partrec.Code) :
    Partrec₂ (fun e n => lambdaDiagonalSearch termCode q e n) := by
  have hAll := lambdaDiagonalStage_primrec termCode hTermCode
  have hInputs : Primrec (fun p : (Nat.Partrec.Code × Nat) × Nat =>
      (((q, p.1.1), p.1.2), p.2)) := by
    exact Primrec.pair (Primrec.pair
      (Primrec.pair (Primrec.const q) (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hStage : Primrec (fun p : (Nat.Partrec.Code × Nat) × Nat =>
      lambdaDiagonalStage termCode q p.1.1 p.1.2 p.2) := by
    exact hAll.comp hInputs
  have hStage₂ : Primrec₂ (fun p : Nat.Partrec.Code × Nat => fun k =>
      lambdaDiagonalStage termCode q p.1 p.2 k) := Primrec₂.uncurry.mp hStage
  have hSearch : Partrec (fun p : Nat.Partrec.Code × Nat =>
      Nat.rfindOpt (fun k => lambdaDiagonalStage termCode q p.1 p.2 k)) :=
    Partrec.rfindOpt hStage₂.to_comp
  simpa [lambdaDiagonalSearch] using Partrec.to₂ hSearch


/-- Kleene fixed point for the self-referential diagonal search. -/
private theorem lambdaDiagonal_fixed_point (termCode : Nat.Partrec.Code → Nat)
    (hTermCode : Primrec termCode) (q : Nat.Partrec.Code) :
    ∃ e : Nat.Partrec.Code, Nat.Partrec.Code.eval e = lambdaDiagonalSearch termCode q e := by
  exact Nat.Partrec.Code.fixed_point₂ (lambdaDiagonalSearch_partrec termCode hTermCode q)




private def lnLeftmostCandidate (M : LNTerm) (n index : Nat) : Option Nat :=
  let witness := Nat.unpair index
  Option.guard
    (fun m => decide (lnLeftmostIterCode witness.1 (lnLambdaStartCode M n) = lnChurchCode m))
    witness.2

private theorem lnLeftmostCandidate_primrec (M : LNTerm) :
    Primrec₂ (lnLeftmostCandidate M) := by
  have hTime : Primrec (fun p : Nat × Nat => (Nat.unpair p.2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hOutput : Primrec (fun p : Nat × Nat => (Nat.unpair p.2).2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hStart : Primrec (fun p : Nat × Nat => lnLambdaStartCode M p.1) := by
    unfold lnLambdaStartCode
    exact lnAppCode_primrec.comp
      (Primrec.pair (Primrec.const (lnTermCode M)) (lnChurchCode_primrec.comp Primrec.fst))
  have hIter : Primrec (fun p : Nat × Nat => lnLeftmostIterCode p.1 p.2) :=
    Primrec₂.uncurry.mpr lnLeftmostIterCode_primrec
  let runCode : Nat × Nat → Nat := fun p =>
    lnLeftmostIterCode ((Nat.unpair p.2).1) (lnLambdaStartCode M p.1)
  have hRun : Primrec runCode := by
    dsimp [runCode]
    exact hIter.comp (hTime.pair hStart)
  let outputCode : Nat × Nat → Nat := fun p => (Nat.unpair p.2).2
  have hOutputCode : Primrec outputCode := by
    exact hOutput
  have hRun₂ : Primrec₂ (fun p : Nat × Nat => fun _ : Nat => runCode p) := by
    apply Primrec₂.uncurry.mp
    exact hRun.comp Primrec.fst
  have hChurch₂ : Primrec₂ (fun (_ : Nat × Nat) (m : Nat) => lnChurchCode m) := by
    apply Primrec₂.uncurry.mp
    exact lnChurchCode_primrec.comp Primrec.snd
  have hEq : PrimrecRel (fun p : Nat × Nat => fun m : Nat => runCode p = lnChurchCode m) :=
    Primrec.eq.comp₂ hRun₂ hChurch₂
  have hOpt : Primrec (fun p : Nat × Nat =>
      Option.guard (fun m => decide (runCode p = lnChurchCode m)) (outputCode p)) :=
    Primrec.option_guard hEq hOutputCode
  apply Primrec₂.uncurry.mp
  change Primrec (fun p : Nat × Nat =>
    Option.guard
      (fun m => decide (lnLeftmostIterCode ((Nat.unpair p.2).1) (lnLambdaStartCode M p.1) =
        lnChurchCode m))
      ((Nat.unpair p.2).2))
  simpa [runCode, outputCode] using hOpt

private theorem lnLeftmostCandidate_eq_some_iff (M : LNTerm) (n index m : Nat) :
    lnLeftmostCandidate M n index = some m ↔
      (Nat.unpair index).2 = m ∧
        lnLeftmostIterCode (Nat.unpair index).1 (lnLambdaStartCode M n) =
          lnChurchCode ((Nat.unpair index).2) := by
  simp [lnLeftmostCandidate, Option.guard, decide_eq_true_eq] <;> exact and_comm

private theorem lnLambdaStart_reduces_to_church (M : LNTerm) (hM : LNClosed M)
    (n m : Nat)
    (hred : Relation.ReflTransGen LNFullBeta (.app M (lnChurchNumeral n))
      (lnChurchNumeral m)) :
    ∃ fuel, lnLeftmostIterTerm fuel (.app M (lnChurchNumeral n)) = lnChurchNumeral m := by
  have hlc : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC
      (.app M (lnChurchNumeral n)) := .app hM.1 (lnChurchNumeral_lc n)
  have hleft := Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.Leftmost.normalization
    hlc hred (lnChurchNumeral_betaNormal m)
  exact lnLeftmostIterTerm_of_leftmost_steps _ _ hlc hleft

private theorem lnLeftmostCandidate_sound (M : LNTerm) (hM : LNClosed M)
    (n index m : Nat) (h : m ∈ lnLeftmostCandidate M n index) :
    Relation.ReflTransGen LNFullBeta (.app M (lnChurchNumeral n)) (lnChurchNumeral m) := by
  have hsome : lnLeftmostCandidate M n index = some m := by simpa using h
  obtain ⟨hOutput, hCode⟩ := (lnLeftmostCandidate_eq_some_iff M n index m).mp hsome
  rw [hOutput] at hCode
  have hAgree := lnLeftmostIterCode_agrees (Nat.unpair index).1 (lnLambdaStartCode M n)
  rw [lnTermOfCode_lambdaStart] at hAgree
  have hTermCode :
      lnTermCode (lnLeftmostIterTerm (Nat.unpair index).1 (.app M (lnChurchNumeral n))) =
        lnTermCode (lnChurchNumeral m) := by
    calc
      _ = lnLeftmostIterCode (Nat.unpair index).1 (lnLambdaStartCode M n) := hAgree.symm
      _ = lnChurchCode m := hCode
      _ = lnTermCode (lnChurchNumeral m) := lnChurchCode_eq m
  have hTerm := lnTermCode_injective hTermCode
  have hlc : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC
      (.app M (lnChurchNumeral n)) := .app hM.1 (lnChurchNumeral_lc n)
  have hReach := (lnLeftmostIterTerm_sound (Nat.unpair index).1 _ hlc).2
  rw [hTerm] at hReach
  exact hReach

private theorem lnLeftmostCandidate_complete (M : LNTerm) (hM : LNClosed M)
    (n m : Nat)
    (hred : Relation.ReflTransGen LNFullBeta (.app M (lnChurchNumeral n))
      (lnChurchNumeral m)) :
    ∃ index, m ∈ lnLeftmostCandidate M n index := by
  obtain ⟨fuel, hFuel⟩ := lnLambdaStart_reduces_to_church M hM n m hred
  have hAgree := lnLeftmostIterCode_agrees fuel (lnLambdaStartCode M n)
  rw [lnTermOfCode_lambdaStart] at hAgree
  have hCode : lnLeftmostIterCode fuel (lnLambdaStartCode M n) = lnChurchCode m := by
    calc
      _ = lnTermCode (lnLeftmostIterTerm fuel (.app M (lnChurchNumeral n))) := hAgree
      _ = lnTermCode (lnChurchNumeral m) := congrArg lnTermCode hFuel
      _ = lnChurchCode m := (lnChurchCode_eq m).symm
  refine ⟨Nat.pair fuel m, ?_⟩
  have hsome : lnLeftmostCandidate M n (Nat.pair fuel m) = some m := by
    apply (lnLeftmostCandidate_eq_some_iff M n (Nat.pair fuel m) m).2
    simp [hCode, Nat.unpair_pair]
  simpa using hsome

/-- The uniform candidate specializes to the term-indexed bounded tester. -/
private theorem lnLeftmostCandidateByTermCode_eq (M : LNTerm) (n index : Nat) :
    lnLeftmostCandidateByTermCode (lnTermCode M) n index = lnLeftmostCandidate M n index := rfl

/-- Any uniform bounded candidate certifies the corresponding lambda reduction. -/
private theorem lnLeftmostCandidateByTermCode_sound (M : LNTerm) (hM : LNClosed M)
    (n index m : Nat)
    (h : m ∈ lnLeftmostCandidateByTermCode (lnTermCode M) n index) :
    Relation.ReflTransGen LNFullBeta (.app M (lnChurchNumeral n)) (lnChurchNumeral m) := by
  apply lnLeftmostCandidate_sound M hM n index m
  simpa only [lnLeftmostCandidateByTermCode_eq] using h

/-- Every finite reduction to a numeral is found by the uniform bounded tester. -/
private theorem lnLeftmostCandidateByTermCode_complete (M : LNTerm) (hM : LNClosed M)
    (n m : Nat)
    (hred : Relation.ReflTransGen LNFullBeta (.app M (lnChurchNumeral n))
      (lnChurchNumeral m)) :
    ∃ index, m ∈ lnLeftmostCandidateByTermCode (lnTermCode M) n index := by
  obtain ⟨index, hcand⟩ := lnLeftmostCandidate_complete M hM n m hred
  exact ⟨index, by simpa only [lnLeftmostCandidateByTermCode_eq] using hcand⟩

/-- Any output found by the diagonal search must come from the target code. -/
private theorem lambdaDiagonalSearch_output_sound {termCode : Nat.Partrec.Code → Nat}
    {q e : Nat.Partrec.Code}
    (hTermCodeE : termCode e = lnTermCode (lnSKIWrapper e.toSKI))
    (hFix : Nat.Partrec.Code.eval e = lambdaDiagonalSearch termCode q e)
    (n m : Nat) (hm : m ∈ lambdaDiagonalSearch termCode q e n) :
    m ∈ Nat.Partrec.Code.eval q n := by
  have hEvalE : m ∈ Nat.Partrec.Code.eval e n := by
    rw [hFix]
    exact hm
  have hComp := Nat.Partrec.Code.toSKI_correct e
  have hWrap := lnSKIWrapper_defined_output hComp hEvalE
  obtain ⟨index, hstage⟩ := Nat.rfindOpt_spec hm
  cases hEvaln : Nat.Partrec.Code.evaln index q n with
  | some output =>
      have hmem : m ∈ (some output : Option Nat) := by
        simpa [lambdaDiagonalStage, hEvaln] using hstage
      have hEq : m = output := by simpa using hmem.symm
      subst m
      have hBounded : output ∈ Nat.Partrec.Code.evaln index q n := by simp [hEvaln]
      exact Nat.Partrec.Code.evaln_sound hBounded
  | none =>
      have hMapMem : m ∈
          (lnLeftmostCandidateByTermCode (termCode e) n index).map Nat.succ := by
        simpa [lambdaDiagonalStage, hEvaln] using hstage
      have hMapEq :
          (lnLeftmostCandidateByTermCode (termCode e) n index).map Nat.succ = some m := by
        simpa only [Option.mem_def] using hMapMem
      obtain ⟨ell, hEllOpt, hSucc⟩ := Option.map_eq_some_iff.mp hMapEq
      have hEll : ell ∈ lnLeftmostCandidateByTermCode (termCode e) n index := by
        rw [hEllOpt]
        simp
      have hEll' : ell ∈
          lnLeftmostCandidateByTermCode (lnTermCode (lnSKIWrapper e.toSKI)) n index := by
        simpa only [hTermCodeE] using hEll
      have hCandidateRed := lnLeftmostCandidateByTermCode_sound
        (lnSKIWrapper e.toSKI) (lnSKIWrapper_closed e.toSKI) n index ell hEll'
      have hNumEq : lnChurchNumeral ell = lnChurchNumeral m :=
        normal_forms_unique hCandidateRed hWrap (lnChurchNumeral_normal ell)
          (lnChurchNumeral_normal m)
      have hIndexEq := lnChurchNumeral_injective hNumEq
      omega

/-- A target-code success forces the diagonal search to produce that value. -/
private theorem lambdaDiagonalSearch_output_complete {termCode : Nat.Partrec.Code → Nat}
    {q e : Nat.Partrec.Code}
    (hTermCodeE : termCode e = lnTermCode (lnSKIWrapper e.toSKI))
    (hFix : Nat.Partrec.Code.eval e = lambdaDiagonalSearch termCode q e)
    (n m : Nat) (hm : m ∈ Nat.Partrec.Code.eval q n) :
    m ∈ lambdaDiagonalSearch termCode q e n := by
  obtain ⟨index, hBounded⟩ := (Nat.Partrec.Code.evaln_complete (c := q) (n := n) (x := m)).mp hm
  have hEvaln : Nat.Partrec.Code.evaln index q n = some m := by
    simpa only [Option.mem_def] using hBounded
  have hStage : m ∈ lambdaDiagonalStage termCode q e n index := by
    simp [lambdaDiagonalStage, hEvaln]
  let result := lambdaDiagonalSearch termCode q e n
  have hDom : result.Dom := by
    simpa [result, lambdaDiagonalSearch] using Nat.rfindOpt_dom.mpr ⟨index, m, hStage⟩
  have hresult : result.get hDom ∈ result := Part.get_mem hDom
  have htarget : result.get hDom ∈ Nat.Partrec.Code.eval q n :=
    lambdaDiagonalSearch_output_sound hTermCodeE hFix n (result.get hDom)
      (by simpa [result] using hresult)
  have hUnique : result.get hDom = m := Part.mem_unique htarget hm
  have hmem : m ∈ result := by simpa [hUnique] using hresult
  simpa [result] using hmem

/-- The self-referential diagonal search defines exactly the target code's partial function. -/
private theorem lambdaDiagonal_fixed_point_lambdaDefinable {termCode : Nat.Partrec.Code → Nat}
    {q e : Nat.Partrec.Code} {f : Nat →. Nat}
    (hq : Nat.Partrec.Code.eval q = f)
    (hTermCodeE : termCode e = lnTermCode (lnSKIWrapper e.toSKI))
    (hFix : Nat.Partrec.Code.eval e = lambdaDiagonalSearch termCode q e) :
    LambdaDefinable f := by
  refine ⟨lnSKIWrapper e.toSKI, lnSKIWrapper_closed e.toSKI, ?_⟩
  intro n m
  constructor
  · intro hm
    have hqmem : m ∈ Nat.Partrec.Code.eval q n := by simpa [hq] using hm
    have hsearch := lambdaDiagonalSearch_output_complete hTermCodeE hFix n m hqmem
    have heval : m ∈ Nat.Partrec.Code.eval e n := by rw [hFix]; exact hsearch
    exact lnSKIWrapper_defined_output (Nat.Partrec.Code.toSKI_correct e) heval
  · intro hred
    have hCandidateM := lnLeftmostCandidateByTermCode_complete
      (lnSKIWrapper e.toSKI) (lnSKIWrapper_closed e.toSKI) n m hred
    obtain ⟨index, hCandidateM⟩ := hCandidateM
    have hCandidateE : m ∈ lnLeftmostCandidateByTermCode (termCode e) n index := by
      simpa only [hTermCodeE] using hCandidateM
    have hStageExists : ∃ r, r ∈ lambdaDiagonalStage termCode q e n index := by
      cases hevaln : Nat.Partrec.Code.evaln index q n with
      | some r => exact ⟨r, by simp [lambdaDiagonalStage, hevaln]⟩
      | none =>
          have hCandidateSome :
              lnLeftmostCandidateByTermCode (termCode e) n index = some m := by
            simpa only [Option.mem_def] using hCandidateE
          exact ⟨m + 1, by simp [lambdaDiagonalStage, hevaln, hCandidateSome]⟩
    obtain ⟨r, hr⟩ := hStageExists
    let result := lambdaDiagonalSearch termCode q e n
    have hDom : result.Dom := by
      simpa [result, lambdaDiagonalSearch] using Nat.rfindOpt_dom.mpr ⟨index, r, hr⟩
    have hResultMem : result.get hDom ∈ result := Part.get_mem hDom
    have hTarget : result.get hDom ∈ Nat.Partrec.Code.eval q n :=
      lambdaDiagonalSearch_output_sound hTermCodeE hFix n (result.get hDom)
        (by simpa [result] using hResultMem)
    have hTargetF : result.get hDom ∈ f n := by simpa [hq] using hTarget
    have hEvalE : result.get hDom ∈ Nat.Partrec.Code.eval e n := by
      rw [hFix]
      simpa [result] using hResultMem
    have hWrap := lnSKIWrapper_defined_output (Nat.Partrec.Code.toSKI_correct e) hEvalE
    have hNumeralEq := normal_forms_unique hred hWrap (lnChurchNumeral_normal m)
      (lnChurchNumeral_normal (result.get hDom))
    have hValueEq : m = result.get hDom := lnChurchNumeral_injective hNumeralEq
    simpa [hValueEq] using hTargetF

/-- Every partial-recursive function is lambda-definable once its diagonal term codes are PR. -/
private theorem partrec_lambdaDefinable_of_termCode
    (termCode : Nat.Partrec.Code → Nat) (hTermCode : Primrec termCode)
    (hTermCodeEq : ∀ e, termCode e = lnTermCode (lnSKIWrapper e.toSKI))
    {f : Nat →. Nat} (hf : Nat.Partrec f) : LambdaDefinable f := by
  obtain ⟨q, hq⟩ := Nat.Partrec.Code.exists_code.mp hf
  obtain ⟨e, hFix⟩ := lambdaDiagonal_fixed_point termCode hTermCode q
  exact lambdaDiagonal_fixed_point_lambdaDefinable hq (hTermCodeEq e) hFix

/-- Encode an SKI term as the locally nameless syntax code. -/
private def skiAppCode (a b : Nat) : Nat := lnAppCode (a, b)

private def skiCode : Cslib.SKI → Nat
  | .S => lnTermCode (skiToLN .S)
  | .K => lnTermCode (skiToLN .K)
  | .I => lnTermCode (skiToLN .I)
  | .app f x => skiAppCode (skiCode f) (skiCode x)

private theorem skiCode_app (f x : Cslib.SKI) :
    skiCode (Cslib.SKI.app f x) = skiAppCode (skiCode f) (skiCode x) := rfl

private theorem skiCode_eq_lnTermCode (t : Cslib.SKI) :
    skiCode t = lnTermCode (skiToLN t) := by
  induction t with
  | S | K | I => rfl
  | app f x ihf ihx =>
      simp [skiCode, skiToLN, lnTermCode, lnAppCode, skiAppCode, ihf, ihx]

attribute [irreducible] skiCode
private def kAppCode (a : Nat) : Nat := skiAppCode (skiCode Cslib.SKI.K) a
private def sAppCode (a b : Nat) : Nat :=
  skiAppCode (skiAppCode (skiCode Cslib.SKI.S) a) b
private def bAppCode (a b : Nat) : Nat :=
  skiAppCode (skiAppCode (skiCode Cslib.SKI.B) a) b

private theorem skiAppCode_pair_primrec :
    Primrec (fun p : Nat × Nat => skiAppCode p.1 p.2) := by
  change Primrec (fun p : Nat × Nat => lnAppCode (p.1, p.2))
  exact lnAppCode_primrec

private theorem kAppCode_primrec : Primrec kAppCode := by
  change Primrec (fun n : Nat => lnAppCode (skiCode Cslib.SKI.K, n))
  exact lnAppCode_primrec.comp (Primrec.pair (Primrec.const (skiCode Cslib.SKI.K)) Primrec.id)

private theorem sAppCode_pair_primrec :
    Primrec (fun p : Nat × Nat => sAppCode p.1 p.2) := by
  change Primrec (fun p : Nat × Nat => lnAppCode (lnAppCode (skiCode Cslib.SKI.S, p.1), p.2))
  exact lnAppCode_primrec.comp (Primrec.pair
    (lnAppCode_primrec.comp (Primrec.pair (Primrec.const (skiCode Cslib.SKI.S)) Primrec.fst))
    Primrec.snd)

private theorem bAppCode_pair_primrec :
    Primrec (fun p : Nat × Nat => bAppCode p.1 p.2) := by
  change Primrec (fun p : Nat × Nat => lnAppCode (lnAppCode (skiCode Cslib.SKI.B, p.1), p.2))
  exact lnAppCode_primrec.comp (Primrec.pair
    (lnAppCode_primrec.comp (Primrec.pair (Primrec.const (skiCode Cslib.SKI.B)) Primrec.fst))
    Primrec.snd)

private theorem kAppCode_comp {α : Type} [Primcodable α] {f : α → Nat}
    (hf : Primrec f) : Primrec (fun a => kAppCode (f a)) :=
  kAppCode_primrec.comp hf

private theorem sAppCode_comp {α : Type} [Primcodable α] {f g : α → Nat}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => sAppCode (f a) (g a)) :=
  sAppCode_pair_primrec.comp (hf.pair hg)

private theorem bAppCode_comp {α : Type} [Primcodable α] {f g : α → Nat}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => bAppCode (f a) (g a)) :=
  bAppCode_pair_primrec.comp (hf.pair hg)

private def precStepCode (tg : Nat) : Nat :=
  sAppCode (sAppCode (kAppCode (skiCode Cslib.SKI.S))
        (sAppCode (sAppCode (kAppCode (skiCode Cslib.SKI.S))
        (sAppCode (kAppCode (skiCode Cslib.SKI.K))
        (kAppCode (skiCode Cslib.SKI.S))))
        (sAppCode (sAppCode (kAppCode (skiCode Cslib.SKI.S))
        (sAppCode (kAppCode (skiCode Cslib.SKI.K))
        (kAppCode (skiCode Cslib.SKI.K))))
        (sAppCode (kAppCode (skiCode Cslib.SKI.K))
        (kAppCode (tg))))))
        (sAppCode (sAppCode (kAppCode (skiCode Cslib.SKI.S))
        (sAppCode (sAppCode (kAppCode (skiCode Cslib.SKI.S))
        (sAppCode (kAppCode (skiCode Cslib.SKI.K))
        (kAppCode (skiCode Cslib.SKI.S))))
        (sAppCode (sAppCode (kAppCode (skiCode Cslib.SKI.S))
        (sAppCode (sAppCode (kAppCode (skiCode Cslib.SKI.S))
        (sAppCode (kAppCode (skiCode Cslib.SKI.K))
        (kAppCode (skiCode Cslib.SKI.S))))
        (sAppCode (sAppCode (kAppCode (skiCode Cslib.SKI.S))
        (sAppCode (kAppCode (skiCode Cslib.SKI.K))
        (kAppCode (skiCode Cslib.SKI.K))))
        (sAppCode (kAppCode (skiCode Cslib.SKI.K))
        (kAppCode (skiCode Cslib.SKI.NatPair))))))
        (sAppCode (sAppCode (kAppCode (skiCode Cslib.SKI.S))
        (sAppCode (kAppCode (skiCode Cslib.SKI.K))
        (kAppCode (skiCode Cslib.SKI.K))))
        (sAppCode (kAppCode (skiCode Cslib.SKI.K))
        (skiCode Cslib.SKI.I))))))
        (sAppCode (sAppCode (kAppCode (skiCode Cslib.SKI.S))
        (sAppCode (sAppCode (kAppCode (skiCode Cslib.SKI.S))
        (sAppCode (kAppCode (skiCode Cslib.SKI.K))
        (kAppCode (skiCode Cslib.SKI.S))))
        (sAppCode (sAppCode (kAppCode (skiCode Cslib.SKI.S))
        (sAppCode (sAppCode (kAppCode (skiCode Cslib.SKI.S))
        (sAppCode (kAppCode (skiCode Cslib.SKI.K))
        (kAppCode (skiCode Cslib.SKI.S))))
        (sAppCode (sAppCode (kAppCode (skiCode Cslib.SKI.S))
        (sAppCode (kAppCode (skiCode Cslib.SKI.K))
        (kAppCode (skiCode Cslib.SKI.K))))
        (sAppCode (kAppCode (skiCode Cslib.SKI.K))
        (kAppCode (skiCode Cslib.SKI.NatPair))))))
        (sAppCode (sAppCode (kAppCode (skiCode Cslib.SKI.S))
        (sAppCode (sAppCode (kAppCode (skiCode Cslib.SKI.S))
        (sAppCode (kAppCode (skiCode Cslib.SKI.K))
        (kAppCode (skiCode Cslib.SKI.S))))
        (sAppCode (sAppCode (kAppCode (skiCode Cslib.SKI.S))
        (sAppCode (kAppCode (skiCode Cslib.SKI.K))
        (kAppCode (skiCode Cslib.SKI.K))))
        (sAppCode (kAppCode (skiCode Cslib.SKI.K))
        (kAppCode (skiCode Cslib.SKI.Pred))))))
        (sAppCode (sAppCode (kAppCode (skiCode Cslib.SKI.S))
        (sAppCode (kAppCode (skiCode Cslib.SKI.K))
        (kAppCode (skiCode Cslib.SKI.K))))
        (kAppCode (skiCode Cslib.SKI.I)))))))
        (sAppCode (kAppCode (skiCode Cslib.SKI.K))
        (kAppCode (skiCode Cslib.SKI.I)))))

private theorem precStepCode_correct (tg : Cslib.SKI) :
    precStepCode (skiCode tg) = skiCode (Cslib.SKI.PrecStep tg) := by
  simp [precStepCode, kAppCode, sAppCode,
    Cslib.SKI.PrecStep, Cslib.SKI.PrecStepPoly, Cslib.SKI.Polynomial.toSKI,
    Cslib.SKI.Polynomial.elimVar, Cslib.SKI.Polynomial.varFreeToSKI,
    Cslib.SKI.Polynomial.eval, skiCode_app]

private theorem precStepCode_primrec : Primrec precStepCode := by
  unfold precStepCode
  exact sAppCode_comp (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))
    (sAppCode_comp (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))
    (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))
    (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))))
    (sAppCode_comp (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))
    (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))
    (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))))
    (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))
    (kAppCode_comp (Primrec.id))))))
    (sAppCode_comp (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))
    (sAppCode_comp (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))
    (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))
    (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))))
    (sAppCode_comp (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))
    (sAppCode_comp (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))
    (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))
    (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))))
    (sAppCode_comp (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))
    (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))
    (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))))
    (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))
    (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.NatPair)))))))
    (sAppCode_comp (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))
    (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))
    (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))))
    (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))
    (Primrec.const (skiCode Cslib.SKI.I)))))))
    (sAppCode_comp (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))
    (sAppCode_comp (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))
    (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))
    (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))))
    (sAppCode_comp (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))
    (sAppCode_comp (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))
    (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))
    (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))))
    (sAppCode_comp (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))
    (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))
    (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))))
    (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))
    (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.NatPair)))))))
    (sAppCode_comp (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))
    (sAppCode_comp (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))
    (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))
    (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))))
    (sAppCode_comp (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))
    (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))
    (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))))
    (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))
    (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.Pred)))))))
    (sAppCode_comp (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.S)))
    (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))
    (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))))
    (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.I))))))))
    (sAppCode_comp (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.K)))
    (kAppCode_comp (Primrec.const (skiCode Cslib.SKI.I))))))

private def precTransArgCode : Nat :=
  sAppCode (kAppCode (skiCode Cslib.SKI.NatUnpairLeft)) (skiCode Cslib.SKI.I)

private def precTransCode (tf tg : Nat) : Nat :=
  sAppCode
    (sAppCode
      (sAppCode (kAppCode (skiCode Cslib.SKI.Rec))
        (sAppCode (kAppCode tf) precTransArgCode))
      (sAppCode (kAppCode (precStepCode tg)) precTransArgCode))
    (sAppCode (kAppCode (skiCode Cslib.SKI.NatUnpairRight))
      (skiCode Cslib.SKI.I))

private theorem precTransCode_correct (tf tg : Cslib.SKI) :
    precTransCode (skiCode tf) (skiCode tg) = skiCode (Cslib.SKI.PrecTrans tf tg) := by
  simp [precTransCode, precTransArgCode, kAppCode, sAppCode,
    Cslib.SKI.PrecTrans, Cslib.SKI.PrecTransPoly, Cslib.SKI.Polynomial.toSKI,
    Cslib.SKI.Polynomial.elimVar, Cslib.SKI.Polynomial.varFreeToSKI,
    Cslib.SKI.Polynomial.eval, skiCode_app, precStepCode_correct]

private theorem precTransCode_pair_primrec :
    Primrec (fun p : Nat × Nat => precTransCode p.1 p.2) := by
  have hArg : Primrec (fun _ : Nat × Nat => precTransArgCode) := Primrec.const precTransArgCode
  have hTfK : Primrec (fun p : Nat × Nat => kAppCode p.1) :=
    kAppCode_primrec.comp Primrec.fst
  have hTfArg := sAppCode_comp hTfK (Primrec.const precTransArgCode)
  have hRec := sAppCode_comp
    (Primrec.const (kAppCode (skiCode Cslib.SKI.Rec))) hTfArg
  have hStep : Primrec (fun p : Nat × Nat => precStepCode p.2) :=
    precStepCode_primrec.comp Primrec.snd
  have hStepK := kAppCode_comp hStep
  have hStepArg := sAppCode_comp hStepK (Primrec.const precTransArgCode)
  have hMiddle := sAppCode_comp hRec hStepArg
  have hRightChurch : Primrec (fun _ : Nat × Nat => skiCode Cslib.SKI.I) :=
    Primrec.const (skiCode Cslib.SKI.I)
  have hRight := sAppCode_comp
    (Primrec.const (kAppCode (skiCode Cslib.SKI.NatUnpairRight))) hRightChurch
  have hWhole := sAppCode_comp hMiddle hRight
  simpa only [precTransCode] using hWhole

private def rfindTransCode (tf : Nat) : Nat :=
  sAppCode
    (sAppCode (kAppCode (skiCode Cslib.SKI.RFindAbove))
      (sAppCode (kAppCode (skiCode Cslib.SKI.NatUnpairRight))
        (skiCode Cslib.SKI.I)))
    (sAppCode
      (sAppCode (kAppCode (skiCode Cslib.SKI.B)) (kAppCode tf))
      (sAppCode (kAppCode (skiCode Cslib.SKI.NatPair))
        (sAppCode (kAppCode (skiCode Cslib.SKI.NatUnpairLeft))
          (skiCode Cslib.SKI.I))))

private theorem rfindTransCode_correct (tf : Cslib.SKI) :
    rfindTransCode (skiCode tf) = skiCode (Cslib.SKI.RFindTrans tf) := by
  simp [rfindTransCode, kAppCode, sAppCode,
    Cslib.SKI.RFindTrans, Cslib.SKI.RFindTransPoly, Cslib.SKI.Polynomial.toSKI,
    Cslib.SKI.Polynomial.elimVar, Cslib.SKI.Polynomial.varFreeToSKI,
    Cslib.SKI.Polynomial.eval, skiCode_app]

private theorem rfindTransCode_primrec : Primrec rfindTransCode := by
  have hChurch : Primrec (fun _ : Nat => skiCode Cslib.SKI.I) :=
    Primrec.const (skiCode Cslib.SKI.I)
  have hUnpairRight := sAppCode_comp
    (Primrec.const (kAppCode (skiCode Cslib.SKI.NatUnpairRight))) hChurch
  have hUnpairLeft := sAppCode_comp
    (Primrec.const (kAppCode (skiCode Cslib.SKI.NatUnpairLeft))) hChurch
  have hPair := sAppCode_comp
    (Primrec.const (kAppCode (skiCode Cslib.SKI.NatPair))) hUnpairLeft
  have hB := sAppCode_comp
    (Primrec.const (kAppCode (skiCode Cslib.SKI.B))) (kAppCode_comp Primrec.id)
  have hRFind := sAppCode_comp
    (Primrec.const (kAppCode (skiCode Cslib.SKI.RFindAbove))) hUnpairRight
  have hBody := sAppCode_comp hB hPair
  have hWhole := sAppCode_comp hRFind hBody
  unfold rfindTransCode
  exact hWhole

private def skiPairCode (p : Nat × Nat) : Nat :=
  sAppCode (bAppCode (skiCode Cslib.SKI.NatPair) p.1) p.2

private def skiCompCode (p : Nat × Nat) : Nat := bAppCode p.1 p.2

private theorem skiPairCode_primrec : Primrec skiPairCode := by
  change Primrec (fun p : Nat × Nat => sAppCode (bAppCode (skiCode Cslib.SKI.NatPair) p.1) p.2)
  exact sAppCode_pair_primrec.comp (Primrec.pair
    (bAppCode_pair_primrec.comp (Primrec.pair (Primrec.const (skiCode Cslib.SKI.NatPair)) Primrec.fst))
    Primrec.snd)

private theorem skiCompCode_primrec : Primrec skiCompCode := by
  change Primrec (fun p : Nat × Nat => bAppCode p.1 p.2)
  exact bAppCode_pair_primrec

private theorem skiCodeOfPartrecCode_primrec :
    Primrec (fun c : Nat.Partrec.Code =>
      Nat.Partrec.Code.recOn (motive := fun _ : Nat.Partrec.Code => Nat) c
        (skiCode (Cslib.SKI.app Cslib.SKI.K Cslib.SKI.Zero))
        (skiCode Cslib.SKI.Succ) (skiCode Cslib.SKI.NatUnpairLeft) (skiCode Cslib.SKI.NatUnpairRight)
        (fun _ _ hf hg => skiPairCode (hf, hg))
        (fun _ _ hf hg => skiCompCode (hf, hg))
        (fun _ _ hf hg => precTransCode hf hg)
        (fun _ hf => rfindTransCode hf)) := by
  have hLeft : Primrec (fun p : Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code × Nat × Nat => p.2.2.2.1) := by
    exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.id)))
  have hRight : Primrec (fun p : Nat.Partrec.Code × Nat.Partrec.Code × Nat.Partrec.Code × Nat × Nat => p.2.2.2.2) := by
    exact Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.id)))
  have hPair := skiPairCode_primrec.comp (Primrec.pair hLeft hRight)
  have hComp := skiCompCode_primrec.comp (Primrec.pair hLeft hRight)
  have hPrec := precTransCode_pair_primrec.comp (Primrec.pair hLeft hRight)
  have hRfind : Primrec (fun p : Nat.Partrec.Code × Nat.Partrec.Code × Nat => rfindTransCode p.2.2) :=
    rfindTransCode_primrec.comp (Primrec.snd.comp Primrec.snd)
  exact Nat.Partrec.Code.primrec_recOn
    (c := fun c : Nat.Partrec.Code => c) Primrec.id
    (z := fun _ : Nat.Partrec.Code => skiCode (Cslib.SKI.app Cslib.SKI.K Cslib.SKI.Zero))
      (Primrec.const (skiCode (Cslib.SKI.app Cslib.SKI.K Cslib.SKI.Zero)))
    (s := fun _ : Nat.Partrec.Code => skiCode Cslib.SKI.Succ) (Primrec.const (skiCode Cslib.SKI.Succ))
    (l := fun _ : Nat.Partrec.Code => skiCode Cslib.SKI.NatUnpairLeft) (Primrec.const (skiCode Cslib.SKI.NatUnpairLeft))
    (r := fun _ : Nat.Partrec.Code => skiCode Cslib.SKI.NatUnpairRight) (Primrec.const (skiCode Cslib.SKI.NatUnpairRight))
    (pr := fun _ _ _ hf hg => skiPairCode (hf, hg)) hPair
    (co := fun _ _ _ hf hg => skiCompCode (hf, hg)) hComp
    (pc := fun _ _ _ hf hg => precTransCode hf hg) hPrec
    (rf := fun _ _ hf => rfindTransCode hf) hRfind

private def skiCodeOfPartrecCode (c : Nat.Partrec.Code) : Nat :=
  Nat.Partrec.Code.recOn (motive := fun _ : Nat.Partrec.Code => Nat) c
    (skiCode (Cslib.SKI.app Cslib.SKI.K Cslib.SKI.Zero))
    (skiCode Cslib.SKI.Succ) (skiCode Cslib.SKI.NatUnpairLeft) (skiCode Cslib.SKI.NatUnpairRight)
    (fun _ _ hf hg => skiPairCode (hf, hg))
    (fun _ _ hf hg => skiCompCode (hf, hg))
    (fun _ _ hf hg => precTransCode hf hg)
    (fun _ hf => rfindTransCode hf)

private theorem skiCodeOfPartrecCode_eq (c : Nat.Partrec.Code) :
    skiCodeOfPartrecCode c = skiCode c.toSKI := by
  induction c with
  | zero | succ | left | right => rfl
  | pair f g ihf ihg =>
      change skiPairCode (skiCodeOfPartrecCode f, skiCodeOfPartrecCode g) =
        skiCode (Cslib.SKI.app
          (Cslib.SKI.app Cslib.SKI.S
            (Cslib.SKI.app (Cslib.SKI.app Cslib.SKI.B Cslib.SKI.NatPair) f.toSKI))
          g.toSKI)
      rw [ihf, ihg]
      simp [skiPairCode, sAppCode, bAppCode, skiAppCode, skiCode_app]
  | comp f g ihf ihg =>
      change skiCompCode (skiCodeOfPartrecCode f, skiCodeOfPartrecCode g) =
        skiCode (Cslib.SKI.app (Cslib.SKI.app Cslib.SKI.B f.toSKI) g.toSKI)
      rw [ihf, ihg]
      simp [skiCompCode, bAppCode, skiAppCode, skiCode_app]
  | prec f g ihf ihg =>
      change precTransCode (skiCodeOfPartrecCode f) (skiCodeOfPartrecCode g) =
        skiCode (Cslib.SKI.PrecTrans f.toSKI g.toSKI)
      rw [ihf, ihg]
      exact precTransCode_correct f.toSKI g.toSKI
  | rfind' f ih =>
      change rfindTransCode (skiCodeOfPartrecCode f) =
        skiCode (Cslib.SKI.RFindTrans f.toSKI)
      rw [ih]
      exact rfindTransCode_correct f.toSKI

private theorem skiCode_toSKI_primrec :
    Primrec (fun c : Nat.Partrec.Code => skiCode c.toSKI) := by
  have hCode : Primrec (fun c : Nat.Partrec.Code => skiCodeOfPartrecCode c) := by
    simpa only [skiCodeOfPartrecCode] using skiCodeOfPartrecCode_primrec
  simpa only [skiCodeOfPartrecCode_eq] using hCode

private def lnSKIWrapperCode (tCode : Nat) : Nat :=
  lnAbsCode (lnAppCode
    (lnAppCode (lnAppCode (tCode, 0), skiCode Cslib.SKI.Succ),
      skiCode Cslib.SKI.Zero))

private theorem lnSKIWrapperCode_primrec : Primrec lnSKIWrapperCode := by
  unfold lnSKIWrapperCode
  have hStart : Primrec (fun t : Nat => lnAppCode (t, 0)) :=
    lnAppCode_primrec.comp (Primrec.pair Primrec.id (Primrec.const 0))
  have hSucc : Primrec (fun t : Nat => lnAppCode (lnAppCode (t, 0), skiCode Cslib.SKI.Succ)) :=
    lnAppCode_primrec.comp (Primrec.pair hStart (Primrec.const (skiCode Cslib.SKI.Succ)))
  have hZero : Primrec (fun t : Nat => lnAppCode (lnAppCode (lnAppCode (t, 0), skiCode Cslib.SKI.Succ), skiCode Cslib.SKI.Zero)) :=
    lnAppCode_primrec.comp (Primrec.pair hSucc (Primrec.const (skiCode Cslib.SKI.Zero)))
  exact lnAbsCode_primrec.comp hZero

private theorem lnTermCode_lnSKIWrapper (t : Cslib.SKI) :
    lnTermCode (lnSKIWrapper t) = lnSKIWrapperCode (skiCode t) := by
  simp [lnSKIWrapperCode, lnSKIWrapper, lnTermCode, lnAbsCode, lnAppCode,
    ← skiCode_eq_lnTermCode]

private theorem lnSKIWrapper_termCode_primrec :
    Primrec (fun e : Nat.Partrec.Code => lnTermCode (lnSKIWrapper e.toSKI)) := by
  have hRaw : Primrec (fun e : Nat.Partrec.Code => skiCode e.toSKI) := skiCode_toSKI_primrec
  have hWrapper : Primrec (fun e : Nat.Partrec.Code => lnSKIWrapperCode (skiCode e.toSKI)) :=
    lnSKIWrapperCode_primrec.comp hRaw
  simpa only [lnTermCode_lnSKIWrapper] using hWrapper

private theorem partrec_lambdaDefinable_from_code {f : Nat →. Nat}
    (hf : Nat.Partrec f) : LambdaDefinable f := by
  exact partrec_lambdaDefinable_of_termCode
    (fun e : Nat.Partrec.Code => lnTermCode (lnSKIWrapper e.toSKI))
    lnSKIWrapper_termCode_primrec (fun _ => rfl) hf

/-- Every lambda-definable partial function on naturals is partial recursive. -/
theorem lambdaDefinable_partrec {f : Nat →. Nat} (hf : LambdaDefinable f) : Nat.Partrec f := by
  obtain ⟨M, hM, hDef⟩ := hf
  have hCandidate : Computable₂ (lnLeftmostCandidate M) :=
    (lnLeftmostCandidate_primrec M).to_comp
  have hSearch : Partrec fun n => Nat.rfindOpt (lnLeftmostCandidate M n) :=
    Partrec.rfindOpt hCandidate
  have hNatSearch : Nat.Partrec (fun n => Nat.rfindOpt (lnLeftmostCandidate M n)) :=
    Partrec.nat_iff.mp hSearch
  apply Nat.Partrec.of_eq hNatSearch
  intro n
  apply Part.ext
  intro m
  constructor
  · intro hmem
    obtain ⟨index, hcandidate⟩ := Nat.rfindOpt_spec hmem
    exact (hDef n m).2 (lnLeftmostCandidate_sound M hM n index m hcandidate)
  · intro hmem
    have hred := (hDef n m).1 hmem
    obtain ⟨index, hcandidate⟩ := lnLeftmostCandidate_complete M hM n m hred
    let result := Nat.rfindOpt (lnLeftmostCandidate M n)
    have hdom : result.Dom := Nat.rfindOpt_dom.mpr ⟨index, m, hcandidate⟩
    have hresult : result.get hdom ∈ result := Part.get_mem hdom
    obtain ⟨index', hcandidate'⟩ := Nat.rfindOpt_spec hresult
    have hred' := lnLeftmostCandidate_sound M hM n index' (result.get hdom) hcandidate'
    have hresultMem : result.get hdom ∈ f n := (hDef n (result.get hdom)).2 hred'
    have hUnique : result.get hdom = m := Part.mem_unique hresultMem hmem
    rw [← hUnique]
    exact hresult

/-- A partial function on naturals is lambda-definable exactly when it is partial recursive. -/
@[book_ref "ch07-thm-lambda-computable"]
theorem lambdaDefinable_iff_partrec {f : Nat →. Nat} :
    LambdaDefinable f ↔ Nat.Partrec f := by
  constructor
  · exact lambdaDefinable_partrec
  · exact partrec_lambdaDefinable_from_code




end LogicAndComputation.LambdaCalculus

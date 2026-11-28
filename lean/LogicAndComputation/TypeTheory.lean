module

public meta import WebMeta
public import LogicAndComputation.LambdaCalculus
public import Mathlib
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Untyped.FullBetaEtaConfluence



@[expose]
public section

/-!
# Extended Chapter 1: Type Theory

Formal companions for universe formation, identity elimination, and the
constructive and eta-conversion results in the advanced chapter.
-/

namespace LogicAndComputation.TypeTheory

open LogicAndComputation.LambdaCalculus
open LogicAndComputation.LambdaCalculus
open LogicAndComputation.LambdaCalculus.Term

universe u v

/-! ## Universe hierarchy -/

/-- Lean's successor universe: `Type u` itself inhabits `Type (u + 1)`. -/
@[book_ref "ch07-def-universes"]
def universeAtSuccessor : Type (u + 1) := Type u

/-- Function spaces are closed at the maximum of endpoint universe levels. -/
@[book_ref "ch07-def-universes"]
def functionSpaceAtMax {A : Type u} {B : Type v} : Type (max u v) := A → B

/-- Dependent products are closed at the maximum of base and fiber levels. -/
@[book_ref "ch07-def-universes"]
def dependentProductAtMax {A : Type u} (B : A → Type v) : Type (max u v) :=
  (a : A) → B a

/-- Dependent sums are closed at the maximum of base and fiber levels. -/
@[book_ref "ch07-def-universes"]
def dependentSumAtMax {A : Type u} (B : A → Type v) : Type (max u v) :=
  Σ a : A, B a

/--
Meta-level Hurkens contradiction from an interface providing `pi`, `lam`, `app`,
and `beta` for every Lean `Type w`-indexed family. This is intentionally kept
separate from the finite object-language λ* derivation in `LambdaStar`; the
interface ranges over all Lean families and is not an embedding of λ* syntax.
It neither asserts `Type w : Type w` in Lean nor identifies λ* with historical
System U.
-/
theorem girard_pi_interface_impossible.{w}
    (pi : (Type w → Type w) → Type w)
    (lam : ∀ {A : Type w → Type w}, (∀ x, A x) → pi A)
    (app : ∀ {A : Type w → Type w}, pi A → ∀ x, A x)
    (beta : ∀ {A : Type w → Type w} (f : ∀ x, A x) (x : Type w),
      app (lam f) x = f x) : False :=
  let F (X : Type w) : Type w := (Set (Set X) → X) → Set (Set X)
  let U := pi F
  let G (T : Set (Set U)) (X : Type w) : F X :=
    fun f => {p | {x : U | f (app x X f) ∈ p} ∈ T}
  let τ (T : Set (Set U)) : U := lam (G T)
  let σ (S : U) : Set (Set U) := app S U τ
  have στ : ∀ {s S}, s ∈ σ (τ S) ↔ {x | τ (σ x) ∈ s} ∈ S := fun {s S} =>
    iff_of_eq (congr_arg (fun f : F U => s ∈ f τ) (beta (G S) U) :)
  let ω : Set (Set U) := {p | ∀ x, p ∈ σ x → x ∈ p}
  let δ (S : Set (Set U)) := ∀ p, p ∈ S → τ S ∈ p
  have hω : δ ω := fun _p d => d (τ ω) <| στ.2 fun x h => d (τ (σ x)) (στ.2 h)
  hω {y | ¬δ (σ y)} (fun _x e f => f _ e fun _p h => f _ (στ.1 h))
    (fun _p h => hω _ (στ.1 h))

/-! ## Object syntax for λ* -/

namespace LambdaStar

/-- Named-variable syntax for the one-sort dependent-product calculus λ*. -/
inductive Expr where
  | sort : Expr
  | var : Nat → Expr
  | pi : Nat → Expr → Expr → Expr
  | lam : Nat → Expr → Expr → Expr
  | app : Expr → Expr → Expr
  deriving DecidableEq, Repr

namespace Expr

def size : Expr → Nat
  | .sort => 1
  | .var _ => 1
  | .pi _ A B => A.size + B.size + 1
  | .lam _ A t => A.size + t.size + 1
  | .app f a => f.size + a.size + 1

def bound : Expr → Nat
  | .sort => 0
  | .var x => x
  | .pi x A B => max x (max A.bound B.bound)
  | .lam x A t => max x (max A.bound t.bound)
  | .app f a => max f.bound a.bound

def freeVars : Expr → Finset Nat
  | .sort => ∅
  | .var x => {x}
  | .pi x A B => A.freeVars ∪ (B.freeVars.erase x)
  | .lam x A t => A.freeVars ∪ (t.freeVars.erase x)
  | .app f a => f.freeVars ∪ a.freeVars

@[simp] def rename (x y : Nat) : Expr → Expr
  | .sort => .sort
  | .var z => if z = x then .var y else .var z
  | .pi z A B => .pi z (rename x y A) (if z = x then B else rename x y B)
  | .lam z A t => .lam z (rename x y A) (if z = x then t else rename x y t)
  | .app f a => .app (rename x y f) (rename x y a)

theorem size_rename (x y : Nat) : ∀ e : Expr, (rename x y e).size = e.size := by
  intro e
  induction e with
  | sort => rfl
  | var z =>
      by_cases h : z = x <;> simp [rename, h, size]
  | pi z A B ihA ihB =>
      by_cases h : z = x <;> simp [rename, h, size, ihA, ihB]
  | lam z A t ihA ihT =>
      by_cases h : z = x <;> simp [rename, h, size, ihA, ihT]
  | app f a ihF ihA => simp [rename, size, ihF, ihA]

def substAux (s : Expr) (x z : Nat) : Expr → Expr
  | .sort => .sort
  | .var y => if y = x then s else .var y
  | .app f a => .app (substAux s x z f) (substAux s x z a)
  | .pi y A B =>
      let A' := substAux s x z A
      if y = x then .pi y A' B
      else if y ∈ s.freeVars then .pi z A' (substAux s x (z + 1) (rename y z B))
      else .pi y A' (substAux s x z B)
  | .lam y A t =>
      let A' := substAux s x z A
      if y = x then .lam y A' t
      else if y ∈ s.freeVars then .lam z A' (substAux s x (z + 1) (rename y z t))
      else .lam y A' (substAux s x z t)
termination_by e => e.size
decreasing_by
  all_goals simp_all [Expr.size, Expr.size_rename]

/-- Capture-avoiding substitution for the free variable `x`. -/
def subst (s : Expr) (x : Nat) (e : Expr) : Expr :=
  substAux s x (max (max (s.bound + 1) (e.bound + 1)) (x + 1)) e

inductive Canonical where
  | sort : Canonical
  | bound : Nat → Canonical
  | free : Nat → Canonical
  | pi : Canonical → Canonical → Canonical
  | lam : Canonical → Canonical → Canonical
  | app : Canonical → Canonical → Canonical
  deriving DecidableEq, Repr

def bindingIndex (x : Nat) : List Nat → Option Nat
  | [] => none
  | y :: ys => if x = y then some 0 else (bindingIndex x ys).map Nat.succ

/-- Canonical syntax erases binder names while preserving free variables. -/
def canonical (env : List Nat) : Expr → Canonical
  | .sort => .sort
  | .var x => match bindingIndex x env with
    | some i => .bound i
    | none => .free x
  | .pi x A B => .pi (canonical env A) (canonical (x :: env) B)
  | .lam x A t => .lam (canonical env A) (canonical (x :: env) t)
  | .app f a => .app (canonical env f) (canonical env a)

def AlphaEquivalent (a b : Expr) : Prop := canonical [] a = canonical [] b

end Expr

/-- Full one-step β-reduction, including type annotations and product bodies. -/
inductive Beta : Expr → Expr → Prop where
  | root (x : Nat) (A body arg : Expr) :
      Beta (.app (.lam x A body) arg) (Expr.subst arg x body)
  | appLeft {f f' : Expr} (a : Expr) : Beta f f' → Beta (.app f a) (.app f' a)
  | appRight (f : Expr) {a a' : Expr} : Beta a a' → Beta (.app f a) (.app f a')
  | piDomain (x : Nat) {A A' B : Expr} : Beta A A' → Beta (.pi x A B) (.pi x A' B)
  | piBody (x : Nat) (A : Expr) {B B' : Expr} : Beta B B' → Beta (.pi x A B) (.pi x A B')
  | lamDomain (x : Nat) {A A' t : Expr} : Beta A A' → Beta (.lam x A t) (.lam x A' t)
  | lamBody (x : Nat) (A : Expr) {t t' : Expr} : Beta t t' → Beta (.lam x A t) (.lam x A t')

/- The step carries its derivation, so a finite normalizer run is a checked β path. -/
def step : (e : Expr) → Option (PSigma fun e' => Beta e e')
  | .sort => none
  | .var _ => none
  | .pi x A B =>
      match step A with
      | some ⟨A', hA⟩ => some ⟨.pi x A' B, .piDomain x hA⟩
      | none => match step B with
        | some ⟨B', hB⟩ => some ⟨.pi x A B', .piBody x A hB⟩
        | none => none
  | .lam x A t =>
      match step A with
      | some ⟨A', hA⟩ => some ⟨.lam x A' t, .lamDomain x hA⟩
      | none => match step t with
        | some ⟨t', ht⟩ => some ⟨.lam x A t', .lamBody x A ht⟩
        | none => none
  | .app (.lam x A t) a => some ⟨Expr.subst a x t, .root x A t a⟩
  | .app f a =>
      match step f with
      | some ⟨f', hf⟩ => some ⟨.app f' a, .appLeft a hf⟩
      | none => match step a with
        | some ⟨a', ha⟩ => some ⟨.app f a', .appRight f ha⟩
        | none => none

/-- Bounded normalization; no termination claim is made for λ*. -/
def normalize : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => match step e with
    | some ⟨e', _⟩ => normalize n e'
    | none => e

inductive Convertible : Expr → Expr → Prop where
  | refl (e : Expr) : Convertible e e
  | beta {e e' : Expr} : Beta e e' → Convertible e e'
  | alpha {e e' : Expr} : Expr.AlphaEquivalent e e' → Convertible e e'
  | symm {e e' : Expr} : Convertible e e' → Convertible e' e
  | trans {e e' e'' : Expr} : Convertible e e' → Convertible e' e'' → Convertible e e''

theorem normalize_sound (fuel : Nat) (e : Expr) : Convertible e (normalize fuel e) := by
  induction fuel generalizing e with
  | zero => simp [normalize, Convertible.refl]
  | succ fuel ih =>
      cases hstep : step e with
      | none => simpa [normalize, hstep] using (Convertible.refl e)
      | some next =>
          rcases next with ⟨e', hBeta⟩
          have hNorm : normalize (fuel + 1) e = normalize fuel e' := by
            simp [normalize, hstep]
          rw [hNorm]
          exact .trans (.beta hBeta) (ih e')

theorem convertible_of_normalize_eq {fuel : Nat} {a b : Expr}
    (h : normalize fuel a = normalize fuel b) : Convertible a b := by
  have hb : Convertible b (normalize fuel a) := by
    simpa [h] using normalize_sound fuel b
  exact .trans (normalize_sound fuel a) (.symm hb)

theorem convertible_of_normalize_alpha_eq {fuel : Nat} {a b : Expr}
    (h : Expr.canonical [] (normalize fuel a) =
      Expr.canonical [] (normalize fuel b)) :
    Convertible a b := by
  exact .trans (normalize_sound fuel a)
    (.trans (.alpha h) (.symm (normalize_sound fuel b)))

@[simp] theorem normalize_sort (fuel : Nat) : normalize fuel Expr.sort = Expr.sort := by
  cases fuel <;> rfl

theorem convertible_to_sort {fuel : Nat} {A : Expr}
    (h : normalize fuel A = Expr.sort) : Convertible A Expr.sort := by
  apply convertible_of_normalize_eq
  simpa using h

abbrev Context := List (Nat × Expr)

def lookup : Context → Nat → Option Expr
  | [], _ => none
  | (x, A) :: Γ, y => if y = x then some A else lookup Γ y

/- Standard one-sort PTS contexts and typing: `Type : Type`, product rule
   `(Type, Type, Type)`, and conversion only to a well-formed type. -/
mutual
  inductive ContextWellFormed : Context → Prop where
    | nil : ContextWellFormed []
    | cons {Γ : Context} {x : Nat} {A : Expr} :
        ContextWellFormed Γ → HasType Γ A Expr.sort →
        ContextWellFormed ((x, A) :: Γ)

  inductive HasType : Context → Expr → Expr → Prop where
    | sort {Γ : Context} : ContextWellFormed Γ →
        HasType Γ Expr.sort Expr.sort
    | var {Γ : Context} {x : Nat} {A : Expr} :
        ContextWellFormed Γ → lookup Γ x = some A → HasType Γ (.var x) A
    | pi {Γ : Context} {x : Nat} {A B : Expr} :
        ContextWellFormed Γ → HasType Γ A Expr.sort →
        HasType ((x, A) :: Γ) B Expr.sort → HasType Γ (.pi x A B) Expr.sort
    | lam {Γ : Context} {x : Nat} {A t B : Expr} :
        ContextWellFormed Γ → HasType Γ A Expr.sort →
        HasType ((x, A) :: Γ) B Expr.sort →
        HasType ((x, A) :: Γ) t B →
        HasType Γ (.lam x A t) (.pi x A B)
    | app {Γ : Context} {f a : Expr} {x : Nat} {A B : Expr} :
        ContextWellFormed Γ → HasType Γ f (.pi x A B) → HasType Γ a A →
        HasType Γ (.app f a) (Expr.subst a x B)
    | conv {Γ : Context} {t A B : Expr} :
        ContextWellFormed Γ → HasType Γ t A → HasType Γ B Expr.sort →
        Convertible A B → HasType Γ t B
end

/-- Proof-producing, fuel-bounded inference in the standard one-sort PTS. The
fuel bounds checking and conversion calls; it is not a normalization theorem
for arbitrary λ* terms. -/
def inferD : Nat → (Γ : Context) → ContextWellFormed Γ → (e : Expr) →
    Option (PSigma fun A => HasType Γ e A)
  | 0, _, _, _ => none
  | n + 1, Γ, hΓ, .sort => some ⟨.sort, .sort hΓ⟩
  | n + 1, Γ, hΓ, .var x =>
      match h : lookup Γ x with
      | none => none
      | some A => some ⟨A, .var hΓ h⟩
  | n + 1, Γ, hΓ, .pi x A B =>
      match inferD n Γ hΓ A with
      | none => none
      | some ⟨Aty, hA⟩ =>
          if hAeq : normalize n Aty = Expr.sort then
            let hA' : HasType Γ A Expr.sort :=
              .conv hΓ hA (.sort hΓ) (convertible_to_sort hAeq)
            let hΓ' : ContextWellFormed ((x, A) :: Γ) := .cons hΓ hA'
            match inferD n ((x, A) :: Γ) hΓ' B with
            | none => none
            | some ⟨Bty, hB⟩ =>
                if hBeq : normalize n Bty = Expr.sort then
                  let hB' : HasType ((x, A) :: Γ) B Expr.sort :=
                    .conv hΓ' hB (.sort hΓ') (convertible_to_sort hBeq)
                  some ⟨Expr.sort, .pi hΓ hA' hB'⟩
                else none
          else none
  | n + 1, Γ, hΓ, .lam x A t =>
      match inferD n Γ hΓ A with
      | none => none
      | some ⟨Aty, hA⟩ =>
          if hAeq : normalize n Aty = Expr.sort then
            let hA' : HasType Γ A Expr.sort :=
              .conv hΓ hA (.sort hΓ) (convertible_to_sort hAeq)
            let hΓ' : ContextWellFormed ((x, A) :: Γ) := .cons hΓ hA'
            match inferD n ((x, A) :: Γ) hΓ' t with
            | none => none
            | some ⟨B, hBody⟩ =>
                match inferD n ((x, A) :: Γ) hΓ' B with
                | none => none
                | some ⟨Bty, hB⟩ =>
                    if hBeq : normalize n Bty = Expr.sort then
                      let hB' : HasType ((x, A) :: Γ) B Expr.sort :=
                        .conv hΓ' hB (.sort hΓ') (convertible_to_sort hBeq)
                      some ⟨.pi x A B, .lam hΓ hA' hB' hBody⟩
                    else none
          else none
  | n + 1, Γ, hΓ, .app f a =>
      match inferD n Γ hΓ f with
      | none => none
      | some ⟨T, hF⟩ =>
          match hNorm : normalize n T with
          | .pi x A B =>
              match inferD n Γ hΓ (.pi x A B) with
              | none => none
              | some ⟨Pty, hP⟩ =>
                  if hPtyeq : normalize n Pty = Expr.sort then
                    let hPiWF : HasType Γ (.pi x A B) Expr.sort :=
                      .conv hΓ hP (.sort hΓ) (convertible_to_sort hPtyeq)
                    have hFConv : Convertible T (.pi x A B) := by
                      rw [← hNorm]
                      exact normalize_sound n T
                    let hF' : HasType Γ f (.pi x A B) :=
                      .conv hΓ hF hPiWF hFConv
                    match inferD n Γ hΓ A with
                    | none => none
                    | some ⟨Aty, hDomain⟩ =>
                        if hAtyeq : normalize n Aty = Expr.sort then
                          let hAwf : HasType Γ A Expr.sort :=
                            .conv hΓ hDomain (.sort hΓ) (convertible_to_sort hAtyeq)
                          match inferD n Γ hΓ a with
                          | none => none
                          | some ⟨A', hA⟩ =>
                              if hAeq : Expr.canonical [] (normalize n A') =
                                  Expr.canonical [] (normalize n A) then
                                let hA' : HasType Γ a A :=
                                  .conv hΓ hA hAwf (convertible_of_normalize_alpha_eq hAeq)
                                some ⟨Expr.subst a x B, .app hΓ hF' hA'⟩
                              else none
                        else none
                  else none
          | _ => none

def inferType (fuel : Nat) (Γ : Context) (hΓ : ContextWellFormed Γ)
    (e : Expr) : Option Expr :=
  (inferD fuel Γ hΓ e).map PSigma.fst

/-- Check the inferred type by finite β-reduction and binder-name-insensitive
comparison. This is a computational certificate checker, not normalization
for arbitrary λ* terms. -/
def inferTypeMatches (fuel : Nat) (Γ : Context) (hΓ : ContextWellFormed Γ)
    (e target : Expr) : Bool :=
  match inferType fuel Γ hΓ e with
  | none => false
  | some inferred =>
      decide (Expr.canonical [] (normalize fuel inferred) =
        Expr.canonical [] (normalize fuel target))

theorem inferType_sound {fuel : Nat} {Γ : Context} {hΓ : ContextWellFormed Γ}
    {e A : Expr} (h : inferType fuel Γ hΓ e = some A) : HasType Γ e A := by
  unfold inferType at h
  cases hD : inferD fuel Γ hΓ e with
  | none => simp [hD] at h
  | some d =>
      simp only [hD, Option.map_some, Option.some.injEq] at h
      cases h
      exact d.2

theorem inferTypeMatches_sound {fuel : Nat} {Γ : Context} {hΓ : ContextWellFormed Γ}
    {e target : Expr} (hTarget : HasType Γ target Expr.sort)
    (h : inferTypeMatches fuel Γ hΓ e target = true) : HasType Γ e target := by
  unfold inferTypeMatches at h
  cases hi : inferType fuel Γ hΓ e with
  | none => simp [hi] at h
  | some inferred =>
      have hEq : Expr.canonical [] (normalize fuel inferred) =
          Expr.canonical [] (normalize fuel target) := by
        have hDecide : decide (Expr.canonical [] (normalize fuel inferred) =
            Expr.canonical [] (normalize fuel target)) = true := by
          simpa [hi] using h
        exact of_decide_eq_true hDecide
      exact .conv hΓ (inferType_sound hi) hTarget
        (convertible_of_normalize_alpha_eq hEq)

/-- Nondependent function types are dependent products with an unused binder. -/
def objectArrow (A B : Expr) : Expr := .pi 0 A B

/-- The object-language powerset constructor `A → Type`. -/
def objectPred (A : Expr) : Expr := objectArrow A Expr.sort

/-- Two iterated object-language powersets. -/
def objectPred2 (A : Expr) : Expr := objectArrow (objectPred A) Expr.sort

/-- Hurkens' family `(Pow² X → X) → Pow² X`, encoded as syntax. -/
def objectFamily (X : Expr) : Expr :=
  objectArrow (objectArrow (objectPred2 X) X) (objectPred2 X)

/-- The object universe `U = Π X : Type, (Pow² X → X) → Pow² X`. -/
def objectUniverse : Expr := .pi 1000 Expr.sort (objectFamily (.var 1000))

def objectUniverse1 : Expr := objectPred objectUniverse
def objectUniverse2 : Expr := objectPred2 objectUniverse

/-- The object-language bottom type `Π A : Type, A`. -/
def objectFalse : Expr := .pi 1001 Expr.sort (.var 1001)

/-- `tau T = λ X f p. T (λ x. p (f (x X f)))`. -/
def objectTau : Expr :=
  .lam 1100 objectUniverse2
    (.lam 1101 Expr.sort
      (.lam 1102 (objectArrow (objectPred2 (.var 1101)) (.var 1101))
        (.lam 1103 (objectPred (.var 1101))
          (.app (.var 1100)
            (.lam 1104 objectUniverse
              (.app (.var 1103)
                (.app (.var 1102)
                  (.app (.app (.var 1104) (.var 1101)) (.var 1102)))))))))

/-- `sigma S = S U tau`. -/
def objectSigma : Expr :=
  .lam 1110 objectUniverse
    (.app (.app (.var 1110) objectUniverse) objectTau)

/-- The closure property used in Hurkens' diagonal argument. -/
def objectOmegaProperty (p : Expr) : Expr :=
  .pi 1121 objectUniverse
    (objectArrow
      (.app (.app objectSigma (.var 1121)) p)
      (.app p (.var 1121)))

/-- `omega = tau (λ p x. sigma x p → p x)`. -/
def objectOmegaSet : Expr :=
  .lam 1120 objectUniverse1 (objectOmegaProperty (.var 1120))

def objectOmega : Expr := .app objectTau objectOmegaSet

/-- `delta S = Π p, S p → p (tau S)`. -/
def objectDeltaOperator : Expr :=
  .lam 1130 objectUniverse2
    (.pi 1131 objectUniverse1
      (objectArrow
        (.app (.var 1130) (.var 1131))
        (.app (.var 1131) (.app objectTau (.var 1130)))))

/-- `deltaSet y = not (delta (sigma y))`. -/
def objectDeltaSet : Expr :=
  .lam 1140 objectUniverse
    (objectArrow
      (.app objectDeltaOperator (.app objectSigma (.var 1140)))
      objectFalse)

/-- `theta = Π p, (Π x, sigma x p → p x) → p omega`. -/
def objectTheta : Expr :=
  .pi 1150 objectUniverse1
    (objectArrow (objectOmegaProperty (.var 1150))
      (.app (.var 1150) objectOmega))

/-- The pullback predicate `λ y. p (tau (sigma y))`. -/
def objectPullback (p : Expr) : Expr :=
  .lam 1160 objectUniverse
    (.app p (.app objectTau (.app objectSigma (.var 1160))))

/-- The first half of Watkins' paradox: a closed predicate contains `tau omega`. -/
def objectPartOne : Expr :=
  .lam 1170 objectUniverse1
    (.lam 1171 (objectOmegaProperty (.var 1170))
      (.app
        (.app (.var 1171) (.app objectTau objectOmegaSet))
        (.lam 1172 objectUniverse
          (.lam 1173
            (.app (.app objectSigma (.var 1172)) (objectPullback (.var 1170)))
            (.app
              (.app (.var 1171) (.app objectTau (.app objectSigma (.var 1172))))
             (.var 1173))))))

/-- A witness that `omega` satisfies the closure hypothesis for `deltaSet`. -/
def objectClosureWitness : Expr :=
  .lam 1181 objectUniverse
    (.lam 1182 (.app (.app objectSigma (.var 1181)) objectDeltaSet)
      (.lam 1183 (.app objectDeltaOperator (.app objectSigma (.var 1181)))
        (.app
          (.app (.app (.var 1183) objectDeltaSet) (.var 1182))
          (.lam 1184 objectUniverse1
            (.lam 1185
              (.app
                (.app objectSigma
                  (.app objectTau (.app objectSigma (.var 1181))))
                (.var 1184))
              (.app (.app (.var 1183) (objectPullback (.var 1184))) (.var 1185)))))))

/-- Given `d : theta`, derive `delta (sigma omega)`. -/
def objectDeltaAtOmega (d : Expr) : Expr :=
  .lam 1186 objectUniverse1
    (.lam 1187 (.app (.app objectSigma (.app objectTau objectOmegaSet)) (.var 1186))
     (.app (.app d (objectPullback (.var 1186))) (.var 1187)))

/-- The second half of Watkins' paradox, refuting `theta`. -/
def objectPartTwo : Expr :=
  .lam 1180 objectTheta
    (.app
      (.app
        (.app (.var 1180) objectDeltaSet)
        objectClosureWitness)
      (objectDeltaAtOmega (.var 1180)))

/-- The closed Watkins/Hurkens term, with target type `Π A : Type, A`. -/
def objectParadox : Expr := .app objectPartTwo objectPartOne

/-- Finite fuel sufficient for the explicit paradox derivation below. -/
def objectParadoxFuel : Nat := 128

/-- The target type is well-formed in the empty context. -/
theorem objectFalse_wellFormed : HasType [] objectFalse Expr.sort := by
  change HasType [] (.pi 1001 Expr.sort (.var 1001)) Expr.sort
  apply HasType.pi ContextWellFormed.nil
  · exact HasType.sort ContextWellFormed.nil
  · apply HasType.var
    · exact ContextWellFormed.cons ContextWellFormed.nil
        (HasType.sort ContextWellFormed.nil)
    · rfl

set_option maxRecDepth 100000 in
/-- The finite Watkins/Hurkens derivation inhabits the λ* bottom type. -/
theorem objectParadox_hasType : HasType [] objectParadox objectFalse := by
  exact inferTypeMatches_sound (fuel := objectParadoxFuel)
    (hΓ := ContextWellFormed.nil) objectFalse_wellFormed (by
    set_option maxHeartbeats 0 in decide +kernel)

/-- Consistency means that the encoded bottom type has no closed inhabitant. -/
def ObjectConsistent : Prop :=
  ∀ t : Expr, HasType [] t objectFalse → False

theorem not_ObjectConsistent : ¬ ObjectConsistent := by
  intro hConsistent
  exact hConsistent objectParadox objectParadox_hasType

/-- A judgment on the same syntax that contains every standard λ* rule. Extra
rules are permitted; conversion still requires a well-formed target type. -/
structure RuleExtension (WF : Context → Prop)
    (J : Context → Expr → Expr → Prop) : Prop where
  empty : WF []
  extend : ∀ {Γ : Context} {x : Nat} {A : Expr},
    WF Γ → J Γ A Expr.sort → WF ((x, A) :: Γ)
  typeAxiom : ∀ {Γ : Context}, WF Γ → J Γ Expr.sort Expr.sort
  varRule : ∀ {Γ : Context} {x : Nat} {A : Expr},
    WF Γ → lookup Γ x = some A → J Γ (.var x) A
  product : ∀ {Γ : Context} {x : Nat} {A B : Expr},
    WF Γ → J Γ A Expr.sort → J ((x, A) :: Γ) B Expr.sort →
    J Γ (.pi x A B) Expr.sort
  abstraction : ∀ {Γ : Context} {x : Nat} {A t B : Expr},
    WF Γ → J Γ A Expr.sort → J ((x, A) :: Γ) B Expr.sort →
    J ((x, A) :: Γ) t B → J Γ (.lam x A t) (.pi x A B)
  application : ∀ {Γ : Context} {f a : Expr} {x : Nat} {A B : Expr},
    WF Γ → J Γ f (.pi x A B) → J Γ a A → J Γ (.app f a) (Expr.subst a x B)
  conversion : ∀ {Γ : Context} {t A B : Expr},
    WF Γ → J Γ t A → J Γ B Expr.sort → Convertible A B → J Γ t B

mutual
  theorem transferContext {WF : Context → Prop}
      {J : Context → Expr → Expr → Prop} (rules : RuleExtension WF J) :
      {Γ : Context} → ContextWellFormed Γ → WF Γ
    | _, .nil => rules.empty
    | _, .cons hΓ hA => rules.extend (transferContext rules hΓ)
        (transferTyping rules hA)

  theorem transferTyping {WF : Context → Prop}
      {J : Context → Expr → Expr → Prop} (rules : RuleExtension WF J) :
      {Γ : Context} → {t A : Expr} → HasType Γ t A → J Γ t A
    | _, _, _, .sort hΓ => rules.typeAxiom (transferContext rules hΓ)
    | _, _, _, .var hΓ hLookup =>
        rules.varRule (transferContext rules hΓ) hLookup
    | _, _, _, .pi hΓ hA hB =>
        rules.product (transferContext rules hΓ)
          (transferTyping rules hA) (transferTyping rules hB)
    | _, _, _, .lam hΓ hA hB ht =>
        rules.abstraction (transferContext rules hΓ)
          (transferTyping rules hA) (transferTyping rules hB)
          (transferTyping rules ht)
    | _, _, _, .app hΓ hf ha =>
        rules.application (transferContext rules hΓ)
          (transferTyping rules hf) (transferTyping rules ha)
    | _, _, _, .conv hΓ ht hB hConvertible =>
        rules.conversion (transferContext rules hΓ)
          (transferTyping rules ht) (transferTyping rules hB) hConvertible
end

/-- Every judgment extending the standard λ* rules contains the closed paradox. -/
theorem objectParadox_in_extension {WF : Context → Prop}
    {J : Context → Expr → Expr → Prop} (rules : RuleExtension WF J) :
    J [] objectParadox objectFalse :=
  transferTyping rules objectParadox_hasType

theorem every_rule_extension_inconsistent {WF : Context → Prop}
    {J : Context → Expr → Expr → Prop} (rules : RuleExtension WF J) :
    ¬ (∀ t : Expr, J [] t objectFalse → False) := by
  intro hConsistent
  exact hConsistent objectParadox (objectParadox_in_extension rules)
end LambdaStar

/-! ## Identity elimination and transport -/

/-- The identity eliminator `J`, stated as path induction with its reflexivity case. -/
@[book_ref "adv05-def-identity-elimination"]
def identityElimination {A : Sort u} {a : A}
    (P : (y : A) → a = y → Sort v) (base : P a rfl) :
    (y : A) → (p : a = y) → P y p := by
  intro y p
  cases p
  exact base

/-- Transport moves an element of a dependent family along an equality. -/
@[book_ref "adv05-def-identity-elimination"]
def transportAlong {A : Sort u} (B : A → Sort v) {x y : A}
    (p : x = y) : B x → B y := by
  intro b
  cases p
  exact b

/-- Transport along reflexivity computes to the original element. -/
@[book_ref "adv05-def-identity-elimination"]
theorem transportAlong_rfl {A : Sort u} (B : A → Sort v) (x : A) (b : B x) :
    transportAlong B rfl b = b := rfl

/-! ## Concrete constructive logic -/

/-- Double-negated excluded middle is provable without classical choice. -/
@[book_ref "ch07-ex-em-not-refutable"]
theorem not_not_excluded_middle (P : Prop) : ¬¬ (P ∨ ¬ P) := by
  intro h
  apply h
  right
  intro hp
  exact h (Or.inl hp)

/-! ## Universe-polymorphic example -/

/-- Lean's library `id` is polymorphic over every universe, not only `Type 0`. -/
@[book_ref "ch07-exer-universe"]
theorem libraryIdentityAtAnySort {α : Sort u} (x : α) : id x = x := rfl

/-- The polymorphic identity also acts on a type-valued element. -/
@[book_ref "ch07-exer-universe"]
theorem identityAtHigherUniverse : id (α := Type) Nat = Nat := rfl

/-! ## Eta conversion -/

/-- The unrestricted eta rule contracts a redex even when its function part
contains the variable being abstracted. -/
inductive UnrestrictedEtaRule : Term → Term → Prop
  | contract (x : Nat) (t : Term) :
      UnrestrictedEtaRule (Term.lam x (Term.app t (Term.var x))) t

/--
For `t = x`, unrestricted eta turns a closed abstraction into the free variable
`x`; this is precisely the capture that the side condition forbids.
-/
@[book_ref "ch07-exer-eta"]
theorem unrestricted_eta_changes_free_variable (x : Nat) :
    UnrestrictedEtaRule (Term.lam x (Term.app (Term.var x) (Term.var x))) (Term.var x) ∧
      ¬ FreeVar x (Term.lam x (Term.app (Term.var x) (Term.var x))) ∧
      FreeVar x (Term.var x) := by
  refine ⟨UnrestrictedEtaRule.contract x (Term.var x), ?_, ?_⟩
  · simp [FreeVar]
  · simp [FreeVar]

/-- Typing is invariant under changing a context only at an absent free variable. -/
theorem typing_context_irrelevance
    (Γ Δ : Ctx) (t : Term) (A : Ty)
    (hctx : ∀ y, FreeVar y t → Γ y = Δ y)
    (ht : HasType Γ t A) : HasType Δ t A := by
  induction t generalizing Γ Δ A with
  | var y =>
      have hfree : FreeVar y (Term.var y) := by simp [FreeVar]
      have hty : Γ y = some A := var_hasType_inv ht
      exact HasType.var ((hctx y hfree).symm.trans hty)
  | app s t ihs iht =>
      obtain ⟨B, hfun, harg⟩ := app_hasType_inv ht
      have hctxS : ∀ y, FreeVar y s → Γ y = Δ y := by
        intro y hy
        exact hctx y (Or.inl hy)
      have hctxT : ∀ y, FreeVar y t → Γ y = Δ y := by
        intro y hy
        exact hctx y (Or.inr hy)
      exact HasType.app
        (ihs Γ Δ (Ty.arr B A) hctxS hfun)
        (iht Γ Δ B hctxT harg)
  | lam y body ih =>
      cases A with
      | base n => cases ht
      | arr input output =>
          cases ht with
          | lam hbody =>
              have hctx' : ∀ z, FreeVar z body →
                  Ctx.update Γ y input z = Ctx.update Δ y input z := by
                intro z hz
                by_cases hzy : z = y
                · simp [Ctx.update, hzy]
                · have hfree : FreeVar z (Term.lam y body) := ⟨hzy, hz⟩
                  have heq := hctx z hfree
                  simpa [Ctx.update, hzy] using heq
              exact HasType.lam
                (ih (Ctx.update Γ y input) (Ctx.update Δ y input) output hctx' hbody)

/-- Eta-equivalent terms have exactly the same simple type when `x` is not free in `t`. -/
@[book_ref "ch07-exer-eta"]
theorem eta_conversion_preserves_typing
    (Γ : Ctx) (x : Nat) (t : Term) (A B : Ty)
    (hfree : ¬ FreeVar x t) :
    HasType Γ (Term.lam x (Term.app t (Term.var x))) (Ty.arr A B) ↔
      HasType Γ t (Ty.arr A B) := by
  constructor
  · intro h
    have hbody := lam_hasType_inv h
    obtain ⟨A', hfun, harg⟩ := app_hasType_inv hbody
    have hvar : Ctx.update Γ x A x = some A' := var_hasType_inv harg
    have hEq : A = A' := by
      have hEq' : some A = some A' := by simpa [Ctx.update] using hvar
      exact Option.some.inj hEq'
    rw [← hEq] at hfun
    have hctx : ∀ y, FreeVar y t → Ctx.update Γ x A y = Γ y := by
      intro y hy
      by_cases hyx : y = x
      · subst y
        exact False.elim (hfree hy)
      · simp [Ctx.update, hyx]
    exact typing_context_irrelevance (Ctx.update Γ x A) Γ t (Ty.arr A B) hctx hfun
  · intro h
    have hctx : ∀ y, FreeVar y t → Γ y = Ctx.update Γ x A y := by
      intro y hy
      by_cases hyx : y = x
      · subst y
        exact False.elim (hfree hy)
      · simp [Ctx.update, hyx]
    have hfun := typing_context_irrelevance Γ (Ctx.update Γ x A) t (Ty.arr A B) hctx h
    exact HasType.lam (HasType.app hfun (HasType.var (by simp [Ctx.update])))


/-! ## Strong normalization and βη-confluence -/

/-- The β part of the strong-normalization claim follows from Cslib's reducibility proof.
This untagged lemma does not claim strong normalization for βη-reduction. -/
theorem strong_normalization_beta {Γ : LNContext} {t : LNTerm} {A : LNType}
    (ht : LNTyping Γ t A) :
    Relation.SN LNFullBeta t :=
  Cslib.LambdaCalculus.LocallyNameless.Stlc.strong_norm ht


open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Cslib.LambdaCalculus.LocallyNameless.Stlc
open Cslib.LambdaCalculus.LocallyNameless.Stlc.Typing

private abbrev LNFullEta : LNTerm → LNTerm → Prop :=
  Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullEta

private abbrev LNFullBetaEta : LNTerm → LNTerm → Prop :=
  Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBetaEta

private theorem ln_full_beta_eta_step_abs_close
    {x : Nat} {t u : LNTerm} (hstep : LNFullBetaEta t u) :
    LNFullBetaEta ((t ^* x).abs) ((u ^* x).abs) := by
  rcases hstep with hβ | hη
  · exact Relation.join_inl (FullBeta.step_abs_close hβ)
  · exact Relation.join_inr (FullEta.step_abs_close hη)

private theorem ln_full_beta_eta_steps_abs_close
    {x : Nat} {t u : LNTerm}
    (hsteps : Relation.ReflTransGen LNFullBetaEta t u) :
    Relation.ReflTransGen LNFullBetaEta ((t ^* x).abs) ((u ^* x).abs) := by
  induction hsteps with
  | refl => rfl
  | tail _ hstep ih =>
      exact Relation.ReflTransGen.tail ih (ln_full_beta_eta_step_abs_close hstep)

private theorem ln_full_eta_steps_to_beta_eta
    {t u : LNTerm} (hsteps : Relation.ReflTransGen LNFullEta t u) :
    Relation.ReflTransGen LNFullBetaEta t u := by
  induction hsteps with
  | refl => rfl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (Relation.join_inr hstep)

private theorem ln_full_beta_eta_steps_app_fun
    {f g a : LNTerm} (hsteps : Relation.ReflTransGen LNFullBetaEta f g)
    (ha : a.LC) :
    Relation.ReflTransGen LNFullBetaEta (f.app a) (g.app a) :=
  FullBetaEta.redex_app_l_cong hsteps ha

private theorem ln_full_beta_eta_steps_app_arg
    {f a b : LNTerm} (hsteps : Relation.ReflTransGen LNFullBetaEta a b)
    (hf : f.LC) :
    Relation.ReflTransGen LNFullBetaEta (f.app a) (f.app b) :=
  FullBetaEta.redex_app_r_cong hsteps hf

private theorem ln_eta_root_beta_postponed
    {M N : LNTerm} (hM : M.LC) (hβ : LNFullBeta M N) :
    ∃ T, LNFullBeta ((M.app (bvar 0)).abs) T ∧
      Relation.ReflTransGen LNFullBetaEta T N := by
  have hN : N.LC := FullBeta.step_lc_r hβ
  refine ⟨(N.app (bvar 0)).abs, ?_, ?_⟩
  · apply FullBeta.step_abs_cong (xs := ∅)
    intro x hx
    change FullBeta ((M.app (bvar 0)) ^ fvar x) ((N.app (bvar 0)) ^ fvar x)
    simp only [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open_lc 0 (fvar x) M hM,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open_lc 0 (fvar x) N hN]
    exact Xi.appR
      (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.LC.fvar x) hβ
  · exact Relation.ReflTransGen.single (Relation.join_inr (Xi.base (Eta.eta hN)))

private theorem ln_eta_function_before_root_beta
    {P M N : LNTerm} (hη : LNFullEta P M.abs) (hN : N.LC) :
    ∃ t, LNFullBeta (P.app N) t ∧
      Relation.ReflTransGen LNFullBetaEta t (M ^ N) := by
  have hP := FullEta.step_lc_l hη
  cases hη
  case base h =>
    cases h
    case eta hM =>
      refine ⟨(M.abs).app N, ?_, .single (Relation.join_inl (Xi.base (Beta.beta hM hN)))⟩
      have hopen : ((M.abs).app (bvar 0)) ^ N = (M.abs).app N := by
        simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
          Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_app,
          Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open_lc _ _ _ hM,
          Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec_bvar]
      rw [← hopen]
      exact Xi.base (Beta.beta hP hN)
  case abs Pbody xs h =>
    refine ⟨Pbody ^ N, Xi.base (Beta.beta hP hN), .single (Relation.join_inr ?_)⟩
    obtain ⟨w, hw⟩ := Cslib.fresh_exists (xs ∪ Pbody.fv ∪ M.fv)
    simp only [Finset.mem_union, not_or] at hw
    rw [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.subst_intro w N Pbody hw.1.2,
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.subst_intro w N M hw.2]
    exact FullEta.step_subst_cong_l _ _ _ (h w hw.1.1) hN

private theorem ln_eta_then_beta_postponed
    {t u z : LNTerm} (hη : LNFullEta t u) (hβ : LNFullBeta u z) :
    ∃ v, LNFullBeta t v ∧ Relation.ReflTransGen LNFullBetaEta v z := by
  induction hη generalizing z with
  | base hroot =>
      cases hroot with
      | eta hM => exact ln_eta_root_beta_postponed hM hβ
  | appL hfun hηarg ih =>
      rename_i f a b
      cases hβ with
      | base hroot =>
          cases hroot with
          | beta hfun' harg' =>
              rename_i body
              have harg : a.LC := FullEta.step_lc_l hηarg
              refine ⟨body ^ a, Xi.base (Beta.beta hfun harg), ?_⟩
              exact ln_full_eta_steps_to_beta_eta
                (FullEta.step_open_cong_r hfun hηarg)
      | appL hfun' hβarg =>
          obtain ⟨v, hsrc, hpath⟩ := ih hβarg
          refine ⟨f.app v, Xi.appL hfun hsrc, ?_⟩
          exact ln_full_beta_eta_steps_app_arg hpath hfun
      | appR harg' hβfun =>
          rename_i g
          have harg : a.LC := FullEta.step_lc_l hηarg
          refine ⟨g.app a, Xi.appR harg hβfun, ?_⟩
          exact Relation.ReflTransGen.single
            (Relation.join_inr (Xi.appL (FullBeta.step_lc_r hβfun) hηarg))
  | appR harg hηfun ih =>
      rename_i a f g
      cases hβ with
      | base hroot =>
          cases hroot with
          | beta hfun harg' =>
              exact ln_eta_function_before_root_beta hηfun harg'
      | appL hfun' hβarg =>
          rename_i c
          have hfun : f.LC := FullEta.step_lc_l hηfun
          refine ⟨f.app c, Xi.appL hfun hβarg, ?_⟩
          exact Relation.ReflTransGen.single
            (Relation.join_inr (Xi.appR (FullBeta.step_lc_r hβarg) hηfun))
      | appR harg' hβfun =>
          obtain ⟨v, hsrc, hpath⟩ := ih hβfun
          refine ⟨v.app a, Xi.appR harg hsrc, ?_⟩
          exact ln_full_beta_eta_steps_app_fun hpath harg
  | abs xs hbody ih =>
      rename_i F G
      cases hβ with
      | base hroot => cases hroot
      | abs ys hβbody =>
          rename_i Z
          obtain ⟨w, hw⟩ := Cslib.fresh_exists (xs ∪ ys ∪ F.fv ∪ Z.fv)
          simp only [Finset.mem_union, not_or] at hw
          rcases hw with ⟨⟨⟨hwxs, hwys⟩, hwt⟩, hwz⟩
          obtain ⟨v, hsrc, hpath⟩ := ih w hwxs (hβbody w hwys)
          refine ⟨(v ^* w).abs, ?_, ?_⟩
          · have hclose := FullBeta.step_abs_close (x := w) hsrc
            change LNFullBeta (((F ^ fvar w) ^* w).abs) ((v ^* w).abs) at hclose
            rw [← Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open_close_var
              w F hwt] at hclose
            exact hclose
          · have hclose := ln_full_beta_eta_steps_abs_close (x := w) hpath
            change Relation.ReflTransGen LNFullBetaEta
              ((v ^* w).abs) (((Z ^ fvar w) ^* w).abs) at hclose
            rw [← Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open_close_var
              w Z hwz] at hclose
            exact hclose

private def lnTermSize : LNTerm → Nat
  | .bvar _ => 1
  | .fvar _ => 1
  | .abs body => lnTermSize body + 1
  | .app f a => lnTermSize f + lnTermSize a + 1

private theorem ln_openRec_fvar_preserves_size
    (t : LNTerm) (k x : Nat) :
    lnTermSize (Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec k
      (fvar x) t) = lnTermSize t := by
  induction t generalizing k with
  | bvar n =>
      simp only [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec]
      split_ifs <;> simp [lnTermSize]
  | fvar y => simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec, lnTermSize]
  | app f a ihf iha =>
      simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec, lnTermSize, ihf, iha]
  | abs body ih =>
      simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec, lnTermSize, ih]

private theorem ln_open_fvar_preserves_size (t : LNTerm) (x : Nat) :
    lnTermSize (t ^ fvar x) = lnTermSize t := by
  simpa [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open'] using
    ln_openRec_fvar_preserves_size t 0 x

private theorem ln_full_eta_decreases_size
    {t u : LNTerm} (hη : LNFullEta t u) : lnTermSize u < lnTermSize t := by
  induction hη with
  | base hroot =>
      cases hroot with
      | eta hM => simp [lnTermSize]; omega
  | appL hfun hstep ih => simp [lnTermSize] at *; omega
  | appR harg hstep ih => simp [lnTermSize] at *; omega
  | abs xs hbody ih =>
      rename_i M N
      obtain ⟨x, hx⟩ := Cslib.fresh_exists xs
      have hlt := ih x hx
      rw [ln_open_fvar_preserves_size N x, ln_open_fvar_preserves_size M x] at hlt
      simpa [lnTermSize] using Nat.add_lt_add_right hlt 1

private theorem ln_full_eta_wellFounded :
    WellFounded (fun y x : LNTerm => LNFullEta x y) :=
  Subrelation.wf
    (by
      intro y x hη
      exact ln_full_eta_decreases_size hη)
    (InvImage.wf lnTermSize Nat.lt_wfRel.wf)

private theorem ln_acc_union_of_postpone
    (heta : WellFounded (fun y x : LNTerm => LNFullEta x y))
    (postpone : ∀ {x y z : LNTerm}, LNFullEta x y → LNFullBeta y z →
      ∃ t, LNFullBeta x t ∧ Relation.ReflTransGen
        (fun u v => LNFullBeta u v ∨ LNFullEta u v) t z)
    {a : LNTerm} (ha : Relation.SN LNFullBeta a) :
    Relation.SN LNFullBetaEta a := by
  let step (x y : LNTerm) := LNFullBeta x y ∨ LNFullEta x y
  have acc_path {x z : LNTerm} (h : Relation.ReflTransGen step x z)
      (hx : Acc (fun v u => step u v) x) : Acc (fun v u => step u v) z := by
    induction h with
    | refl => exact hx
    | tail _ h ih => exact ih.inv h
  have beta_head {x y : LNTerm} (hxy : Relation.ReflTransGen LNFullEta x y)
      {z : LNTerm} (hyz : LNFullBeta y z) :
      ∃ t, LNFullBeta x t ∧ Relation.ReflTransGen step t z := by
    induction hxy generalizing z with
    | refl => exact ⟨z, hyz, .refl⟩
    | tail _ huv ih =>
        obtain ⟨t, ht, htz⟩ := postpone huv hyz
        obtain ⟨s, hs, hst⟩ := ih ht
        exact ⟨s, hs, hst.trans htz⟩
  have close {x : LNTerm} (hx : Acc (fun v u => LNFullBeta u v) x) :
      ∀ y, Relation.ReflTransGen LNFullEta x y → Acc (fun v u => step u v) y := by
    induction hx with
    | intro x _ ih =>
        intro y
        induction y using heta.induction with
        | h y iy =>
            intro h
            constructor
            intro z hz
            rcases hz with hb | he
            · obtain ⟨s, hs, hsz⟩ := beta_head h hb
              exact acc_path hsz (ih s hs s .refl)
            · exact iy z he (.tail h he)
  exact close ha a .refl

/-- Every simply typed term is strongly normalizing for βη-reduction. -/
theorem strong_normalization_beta_eta {Γ : LNContext} {t : LNTerm} {A : LNType}
    (ht : LNTyping Γ t A) :
    Relation.SN Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBetaEta t := by
  exact ln_acc_union_of_postpone ln_full_eta_wellFounded
    (fun hη hβ => ln_eta_then_beta_postponed hη hβ)
    (strong_normalization_beta ht)

/-- Every simply typed term has no infinite β- or βη-reduction sequence. -/
@[book_ref "ch07-thm-strong-normalization"]
theorem strong_normalization {Γ : LNContext} {t : LNTerm} {A : LNType}
    (ht : LNTyping Γ t A) :
    Relation.SN LNFullBeta t ∧
      Relation.SN Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBetaEta t := by
  exact ⟨strong_normalization_beta ht, strong_normalization_beta_eta ht⟩

private theorem ln_typing_strengthen_aux
    {P Q : LNContext} {x : Nat} {σ : LNType} {t : LNTerm} {τ : LNType}
    (hder : LNTyping (P ++ (⟨x, σ⟩ :: Q)) t τ) (hx : x ∉ t.fv) :
    LNTyping (P ++ Q) t τ := by
  open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term in
  generalize hΓ : P ++ (⟨x, σ⟩ :: Q) = Γ at hder
  induction hder generalizing P Q with
  | var hΓok hmem =>
      rename_i y τ₁
      have hyNe : y ≠ x := by
        intro hEq; subst y; exact hx (by simp [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv])
      have hctxOk : Cslib.HasWellFormed.wf (P ++ (⟨x, σ⟩ :: Q)) := by
        simpa [hΓ] using hΓok
      have hsub : List.Sublist (P ++ Q) (P ++ (⟨x, σ⟩ :: Q)) :=
        List.Sublist.append (List.Sublist.refl P)
          (List.Sublist.cons _ (List.Sublist.refl Q))
      have htargetOk : Cslib.HasWellFormed.wf (P ++ Q) := by
        change List.NodupKeys (P ++ Q)
        apply List.NodupKeys.sublist hsub
        exact hctxOk
      have htargetMem : (⟨y, τ₁⟩ : Sigma (fun _ : Nat => LNType)) ∈ P ++ Q := by
        rw [← hΓ] at hmem
        simp only [List.mem_append, List.mem_cons] at hmem ⊢
        rcases hmem with hP | hEq | hQ
        · exact Or.inl hP
        · rcases Sigma.mk.inj_iff.mp hEq with ⟨hyx, _⟩
          exact False.elim (hyNe hyx)
        · exact Or.inr hQ
      exact Typing.var htargetOk htargetMem
  | app hfun harg ihfun iharg =>
      exact Typing.app (ihfun (by grind [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv]) hΓ)
        (iharg (by grind [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv]) hΓ)
  | abs L cofin ih =>
      rename_i α ctx body δ
      apply Typing.abs (L ∪ {x})
      intro y hy
      have hxy : y ≠ x := by grind
      have hxbody : x ∉ (body ^ fvar y).fv := by
        have hxterm : x ∉ body.fv := by simpa [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.fv] using hx
        have hopen := Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open_preserve_not_fvar 0 body (fvar y)
        grind
      exact ih y (by grind) hxbody (P := ⟨y, α⟩ :: P) (Q := Q)
        (by simp [List.cons_append, hΓ])
private theorem ln_full_eta_preserves_typing
    {Γ : LNContext} {t u : LNTerm} {A : LNType}
    (hstep : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullEta t u)
    (ht : LNTyping Γ t A) : LNTyping Γ u A := by
  open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term in
  induction hstep generalizing Γ A with
  | base heta =>
      cases heta with
      | eta hM =>
          cases ht with
          | abs L cofin =>
              rename_i body input output
              have ⟨x, hx⟩ := Cslib.fresh_exists (L ∪ Γ.dom ∪ body.fv)
              have hBody := cofin x (by grind)
              have hOpen : LNTyping (⟨x, input⟩ :: Γ) ((body ^ fvar x).app (fvar x)) output := by
                simpa [Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open',
                  Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.openRec] using hBody
              cases hOpen with
              | app hfun harg =>
                  cases harg with
                  | var hctx hmem =>
                      rename_i domain
                      have hdom : input = domain := by
                        rcases List.mem_cons.mp hmem with hHead | hTail
                        · exact (eq_of_heq (Sigma.mk.inj_iff.mp hHead).2).symm
                        · have hkey : x ∈ Γ.dom := by
                            simpa [Cslib.LambdaCalculus.LocallyNameless.Context.dom] using
                              List.mem_keys_of_mem hTail
                          have hxΓ : x ∉ Γ.dom := by grind
                          exact False.elim (hxΓ hkey)
                      have hOpenEq : body ^ fvar x = body :=
                        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.open_lc
                          0 (fvar x) body hM
                      have hN : LNTyping (⟨x, input⟩ :: Γ) body (input ⤳ output) := by
                        simpa [hOpenEq, ← hdom] using hfun
                      have hxfv : x ∉ body.fv := by grind
                      exact ln_typing_strengthen_aux (P := []) (Q := Γ)
                        (x := x) (σ := input) hN hxfv
  | appL lc step ih =>
      cases ht with
      | app hfun harg => exact Typing.app hfun (ih harg)
  | appR lc step ih =>
      cases ht with
      | app hfun harg => exact Typing.app (ih hfun) harg
  | abs xs cofinStep ih =>
      cases ht with
      | abs L cofinTyping =>
          apply Typing.abs (xs ∪ L)
          intro y hy
          exact ih y (by grind) (cofinTyping y (by grind))

private theorem ln_full_beta_eta_preserves_typing
    {Γ : LNContext} {t u : LNTerm} {A : LNType}
    (hstep : Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBetaEta t u)
    (ht : LNTyping Γ t A) : LNTyping Γ u A := by
  rcases hstep with hβ | hη
  · exact LogicAndComputation.LambdaCalculus.subject_reduction hβ ht
  · exact ln_full_eta_preserves_typing hη ht

private theorem ln_full_beta_eta_steps_preserve_typing
    {Γ : LNContext} {t u : LNTerm} {A : LNType}
    (hsteps : Relation.ReflTransGen
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBetaEta t u)
    (ht : LNTyping Γ t A) : LNTyping Γ u A := by
  induction hsteps with
  | refl => exact ht
  | tail _ hstep ih => exact ln_full_beta_eta_preserves_typing hstep ih

/-- βη-reduction is confluent on simply typed terms; the common reduct remains typed. -/
@[book_ref "ch07-thm-confluence-typed"]
theorem typed_beta_eta_confluence {Γ : LNContext} {t u v : LNTerm} {A : LNType}
    (ht : LNTyping Γ t A)
    (htu : Relation.ReflTransGen
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBetaEta t u)
    (htv : Relation.ReflTransGen
      Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBetaEta t v) :
    ∃ w,
      Relation.ReflTransGen
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBetaEta u w ∧
      Relation.ReflTransGen
        Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.FullBetaEta v w ∧
      LNTyping Γ w A := by
  obtain ⟨w, huw, hvw⟩ :=
    Cslib.LambdaCalculus.LocallyNameless.Untyped.Term.confluent_beta_eta htu htv
  exact ⟨w, huw, hvw,
    ln_full_beta_eta_steps_preserve_typing huw
      (ln_full_beta_eta_steps_preserve_typing htu ht)⟩
/- Honest gap:
* The generic dependent `Type : Type` fragment is formalized in `LambdaStar`: its
  syntax has dependent products, the standard one-sort PTS judgment enforces
  well-formed contexts and conversion targets, and `objectParadox_hasType`
  (equivalently `not_ObjectConsistent`) is a closed Hurkens contradiction.
  `every_rule_extension_inconsistent` transports the derivation to any judgment
  on this syntax containing the standard rules. This is a finite λ* witness, not
  an unbounded normalization algorithm or a derivation of the chapter's separate
  Burali-Forti proof sketch.
* The historical named clause remains open and must not be tagged as closed. The
  chapter attributes the result to Girard (1972) while describing `Type : Type`;
  Brown and Palsberg, “Self-Representation in Girard's System U” (POPL 2015,
  §2/Fig. 3, DOI 10.1145/2676726.2676988), explicitly use Barendregt's PTS
  formalization. Their notation `(s₁, s₂)` abbreviates `(s₁, s₂, s₂)`; the
  specification is `S = {∗, □, △}`, `A = {∗ : □, □ : △}`, and
  `R = {(∗,∗,∗), (□,∗,∗), (□,□,□), (△,∗,∗), (△,□,□)}`. System U permits
  polymorphic type-variable products such as `Π α : ∗, α`, but has neither
  `△ : △` nor the `(∗,□,□)` rule allowing a type to depend on an ordinary term.
  This differs from the one-sort λ* PTS encoded here: `Type : Type` with the
  `(Type, Type, Type)` rule for dependent Π. Brown–Palsberg's specification is
  a later Barendregt-style formalization, not verified here as a verbatim
  transcription of Girard's 1972 thesis, _Interprétation fonctionnelle et
  élimination des coupures de l'arithmétique d'ordre supérieur_, Thèse d'État,
  Université Paris VII. The chapter supplies no rule table or translation from
  that historical system into λ*, and no embedding is proved in this file; its
  named System U / Girard (1972) clause is therefore a concrete wording and
  specification gap. -/

end LogicAndComputation.TypeTheory

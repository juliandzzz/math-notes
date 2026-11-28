module

public import Mathlib
public meta import WebMeta


/-
Copyright: Part V notes.
-/


@[expose]
public section

/-!
# Universal algebra: free algebras, quotients, generated subalgebras

Checked companions to Chapter V.5.  The chapter works with a functional
signature in the abstract; mathlib's closest concrete instance is the signature
of `R`-algebras, whose free algebra is `FreeAlgebra R X`.  The declarations
below state the universal property, the first isomorphism theorem for monoid
congruences, and the universal property of the generated subalgebra.  They are
instances of the general definitions, not substitutes for Birkhoff's theorem.

Regions displayed in the chapter:

* `p5-ua-free` — the universal property of the free algebra;
* `p5-ua-quotient` — quotient by the kernel of a homomorphism;
* `p5-ua-subalgebra` — the adjunction `adjoin ⊣ inclusion`.
-/

namespace AlgebraAndRepresentation.UniversalAlgebra

/-! ## Free algebras -/

-- BEGIN: p5-ua-free

section Free

variable {R : Type*} {X : Type*} {A : Type*}
variable [CommSemiring R] [Semiring A] [Algebra R A]

/-- The universal property of the free algebra, in evaluation form: the
homomorphism extending `f : X → A` sends the generator `ι x` to `f x`. -/
theorem free_lift_ι (f : X → A) (x : X) :
    FreeAlgebra.lift R f (FreeAlgebra.ι R x) = f x :=
  FreeAlgebra.lift_ι_apply f x

/-- The same property as a uniqueness statement: a homomorphism out of the free
algebra is determined by its values on the generators. -/
theorem free_lift_unique (f : X → A) (g : FreeAlgebra R X →ₐ[R] A) :
    (∀ x : X, g (FreeAlgebra.ι R x) = f x) ↔ g = FreeAlgebra.lift R f := by
  rw [← FreeAlgebra.lift_unique f g]
  exact ⟨fun h => funext h, fun h x => congrFun h x⟩

end Free

-- END: p5-ua-free

/-! ## Quotients and the first isomorphism theorem -/

-- BEGIN: p5-ua-quotient

/-- The first isomorphism theorem for monoids, in congruence form: the quotient
of `M` by the kernel congruence of `f` is isomorphic to the range of `f`. -/
noncomputable def quotient_ker_range {M P : Type*} [MulOneClass M] [MulOneClass P]
    (f : M →* P) :
    (Con.ker f).Quotient ≃* MonoidHom.mrange f :=
  Con.quotientKerEquivRange f

-- END: p5-ua-quotient

/-! ## Generated subalgebras -/

-- BEGIN: p5-ua-subalgebra

section Adjoin

variable {R : Type*} {A : Type*}
variable [CommSemiring R] [Semiring A] [Algebra R A]

/-- The generated subalgebra is the least subalgebra containing the generators:
the adjunction `adjoin ⊣ inclusion`, stated as the universal property. -/
theorem adjoin_le_iff {s : Set A} {S : Subalgebra R A} :
    Algebra.adjoin R s ≤ S ↔ s ⊆ (S : Set A) :=
  Algebra.adjoin_le_iff

/-- Every generator belongs to the subalgebra it generates (the counit of the
same adjunction). -/
theorem subset_adjoin (s : Set A) :
    s ⊆ (Algebra.adjoin R s : Set A) :=
  Algebra.subset_adjoin

end Adjoin

-- END: p5-ua-subalgebra

end AlgebraAndRepresentation.UniversalAlgebra



@[expose] public section

namespace AlgebraAndRepresentation.UniversalAlgebra

universe u v w

/-- A functional signature records each operation symbol and its arity. -/
structure Signature where
  Symbol : Type u
  arity : Symbol → Nat

/-- A nonempty carrier with one fundamental operation for each symbol. -/
structure SigmaAlgebra (sig : Signature) where
  Carrier : Type v
  nonempty : Nonempty Carrier
  op : ∀ f : sig.Symbol, (Fin (sig.arity f) → Carrier) → Carrier

/-- An arity-preserving inclusion of signatures. -/
structure SignatureEmbedding (τ sig : Signature) where
  toFun : τ.Symbol → sig.Symbol
  preservesArity : ∀ f, τ.arity f = sig.arity (toFun f)
  injective : Function.Injective toFun

/-- The reduct along a subsignature has the same carrier and restricted operations. -/
@[book_ref "ext3G-def-reduct"]
def reduct {τ sig : Signature} (e : SignatureEmbedding τ sig) (A : SigmaAlgebra sig) : SigmaAlgebra τ where
  Carrier := A.Carrier
  nonempty := A.nonempty
  op f xs := A.op (e.toFun f) (fun i => xs (Fin.cast (e.preservesArity f).symm i))

@[book_ref "ext3G-def-reduct"]
def IsExpansion {τ sig : Signature} (e : SignatureEmbedding τ sig)
    (A : SigmaAlgebra τ) (B : SigmaAlgebra sig) : Prop := A = reduct e B

/-- Terms are variables or applications of a signature symbol to its arity-indexed arguments. -/
@[book_ref "ext3G-def-terms"]
inductive Term (sig : Signature.{u}) (X : Type v) : Type (max u v) where
  | var : X → Term sig X
  | app (f : sig.Symbol) (args : Fin (sig.arity f) → Term sig X) : Term sig X

namespace Term

/-- Evaluation of a term under an assignment of its variables. -/
@[book_ref "ext3G-def-evaluation"]
def eval (A : SigmaAlgebra sig) (ρ : X → A.Carrier) : Term sig X → A.Carrier
  | .var x => ρ x
  | .app f ts => A.op f (fun i => eval A ρ (ts i))

@[simp] theorem eval_var (A : SigmaAlgebra sig) (ρ : X → A.Carrier) (x : X) :
    eval A ρ (.var x) = ρ x := rfl

@[simp] theorem eval_app (A : SigmaAlgebra sig) (ρ : X → A.Carrier) (f : sig.Symbol)
    (ts : Fin (sig.arity f) → Term sig X) :
    eval A ρ (.app f ts) = A.op f (fun i => eval A ρ (ts i)) := rfl

/-- Extend a variable substitution recursively to all terms. -/
@[book_ref "ext3G-def-substitution"]
def substitute (σ : X → Term sig Y) : Term sig X → Term sig Y
  | .var x => σ x
  | .app f ts => .app f (fun i => substitute σ (ts i))

end Term

/-- A homomorphism preserves every fundamental operation. -/
@[book_ref "ext3G-def-hom"]
structure Hom (A B : SigmaAlgebra sig) where
  toFun : A.Carrier → B.Carrier
  map_op : ∀ f xs, toFun (A.op f xs) = B.op f (fun i => toFun (xs i))

namespace Hom

@[ext] theorem ext {A B : SigmaAlgebra sig} {h k : Hom A B}
    (hfun : ∀ a, h.toFun a = k.toFun a) : h = k := by
  cases h with
  | mk hf hp =>
    cases k with
    | mk kf kp =>
      have hfun' : hf = kf := funext hfun
      subst kf
      rfl

end Hom

/-- A homomorphism is an isomorphism when its underlying function is bijective. -/
def Isomorphism (A B : SigmaAlgebra sig) := ∃ h : Hom A B, Function.Bijective h.toFun

/-- Evaluation commutes with every homomorphism. -/
@[book_ref "ext3G-lem-natural"]
theorem Term.eval_natural {X : Type w} {A B : SigmaAlgebra sig} (h : Hom A B)
    (ρ : X → A.Carrier) (t : Term sig X) :
    h.toFun (Term.eval A ρ t) = Term.eval B (h.toFun ∘ ρ) t := by
  induction t with
  | var x => rfl
  | app f ts ih =>
    simp only [Term.eval_app]
    calc
      h.toFun (A.op f (fun i => Term.eval A ρ (ts i))) =
          B.op f (fun i => h.toFun (Term.eval A ρ (ts i))) := h.map_op f _
      _ = B.op f (fun i => Term.eval B (h.toFun ∘ ρ) (ts i)) :=
        congrArg (B.op f) (funext fun i => ih i)


theorem isomorphism_symm {A B : SigmaAlgebra sig} (h : Isomorphism A B) : Isomorphism B A := by
  classical
  rcases h with ⟨f, hbij⟩
  let g : B.Carrier → A.Carrier := fun b => Classical.choose (hbij.2 b)
  have hg : ∀ b, f.toFun (g b) = b := fun b => Classical.choose_spec (hbij.2 b)
  have hleft : ∀ a, g (f.toFun a) = a := by
    intro a
    apply hbij.1
    exact hg (f.toFun a)
  refine ⟨{ toFun := g, map_op := ?_ }, ?_⟩
  · intro op xs
    apply hbij.1
    calc
      f.toFun (g (B.op op xs)) = B.op op xs := hg _
      _ = B.op op (fun i => f.toFun (g (xs i))) :=
        congrArg (B.op op) (funext fun i => (hg (xs i)).symm)
      _ = f.toFun (A.op op (fun i => g (xs i))) := (f.map_op op _).symm
  · constructor
    · intro b₁ b₂ hgb
      calc
        b₁ = f.toFun (g b₁) := (hg b₁).symm
        _ = f.toFun (g b₂) := congrArg f.toFun hgb
        _ = b₂ := hg b₂
    · intro a
      exact ⟨f.toFun a, hleft a⟩
/-- A subset closed under every operation, not required to be nonempty. -/
structure Subuniverse (A : SigmaAlgebra sig) where
  carrier : Set A.Carrier
  op_mem : ∀ f xs, (∀ i, xs i ∈ carrier) → A.op f xs ∈ carrier

/-- The subuniverse generated by a set is the intersection of all subuniverses containing it. -/
@[book_ref "ext3G-def-generated"]
def generated (A : SigmaAlgebra sig) (s : Set A.Carrier) : Set A.Carrier :=
  {a | ∀ S : Subuniverse A, s ⊆ S.carrier → a ∈ S.carrier}

theorem subset_generated (A : SigmaAlgebra sig) (s : Set A.Carrier) : s ⊆ generated A s := by
  intro a ha S hs
  exact hs ha

theorem generated_le (A : SigmaAlgebra sig) (s : Set A.Carrier) (S : Subuniverse A)
    (hs : s ⊆ S.carrier) : generated A s ⊆ S.carrier := by
  intro a ha
  exact ha S hs

def generatedSubuniverse (A : SigmaAlgebra sig) (s : Set A.Carrier) : Subuniverse A where
  carrier := generated A s
  op_mem := by
    intro f xs hxs S hs
    apply S.op_mem
    intro i
    exact hxs i S hs

theorem generated_mono (A : SigmaAlgebra sig) {s t : Set A.Carrier} (hst : s ⊆ t) :
    generated A s ⊆ generated A t := by
  intro a ha S ht
  exact ha S (fun x hx => ht (hst hx))

theorem generated_idempotent (A : SigmaAlgebra sig) (s : Set A.Carrier) :
    generated A (generated A s) = generated A s := by
  apply Set.ext
  intro a
  constructor
  · intro ha
    exact ha (generatedSubuniverse A s) (fun x hx => hx)
  · intro ha S hs
    exact ha S (fun x hx => hs (subset_generated A s hx))

theorem generated_eq_iff_is_subuniverse (A : SigmaAlgebra sig) (s : Set A.Carrier) :
    generated A s = s ↔ ∃ S : Subuniverse A, S.carrier = s := by
  constructor
  · intro h
    exact ⟨generatedSubuniverse A s, h⟩
  · rintro ⟨S, rfl⟩
    apply Set.Subset.antisymm
    · exact generated_le A S.carrier S (fun x hx => hx)
    · exact subset_generated A S.carrier

/-- A congruence is an equivalence relation compatible with every operation. -/
def IsCongruence (A : SigmaAlgebra sig) (r : Setoid A.Carrier) : Prop :=
  ∀ f xs ys, (∀ i, r.r (xs i) (ys i)) → r.r (A.op f xs) (A.op f ys)

@[book_ref "ext3G-def-congruence"]
structure Congruence (A : SigmaAlgebra sig) where
  toSetoid : Setoid A.Carrier
  compatible : IsCongruence A toSetoid

def kernelSetoid {A B : SigmaAlgebra sig} (h : Hom A B) : Setoid A.Carrier where
  r a b := h.toFun a = h.toFun b
  iseqv := {
    refl := by intro a; rfl
    symm := by intro a b hab; exact hab.symm
    trans := by intro a b c hab hbc; exact hab.trans hbc
  }

@[book_ref "ext3G-thm-kernel"]
theorem kernel_is_congruence {A B : SigmaAlgebra sig} (h : Hom A B) :
    IsCongruence A (kernelSetoid h) ∧
      (Function.Injective h.toFun ↔ ∀ a b, (kernelSetoid h).r a b ↔ a = b) := by
  constructor
  · intro f xs ys hxy
    change h.toFun (A.op f xs) = h.toFun (A.op f ys)
    rw [h.map_op, h.map_op]
    congr 1
    funext i
    exact hxy i
  · constructor
    · intro hinj a b
      constructor
      · intro hab; exact hinj hab
      · intro hab; subst b; rfl
    · intro hker a b hab
      exact (hker a b).mp hab


/-- The product carrier and operations are formed coordinatewise. -/
@[book_ref "ext3G-def-product"]
noncomputable def directProduct (sig : Signature.{u}) (I : Type v)
    (A : I → SigmaAlgebra.{v, u} sig) : SigmaAlgebra.{v, u} sig where
  Carrier := ∀ i, (A i).Carrier
  nonempty := ⟨fun i => Classical.choice (A i).nonempty⟩
  op f xs i := (A i).op f (fun j => xs j i)

def productProjection (I : Type v) (A : I → SigmaAlgebra.{v, u} sig) (i : I) :
    Hom (directProduct sig I A) (A i) where
  toFun x := x i
  map_op := by intro f xs; rfl

def productLift {I : Type v} (A : I → SigmaAlgebra.{v, u} sig) {C : SigmaAlgebra.{v, u} sig}
    (h : ∀ i, Hom C (A i)) : Hom C (directProduct sig I A) where
  toFun x i := (h i).toFun x
  map_op := by
    intro f xs
    funext i
    exact (h i).map_op f xs

/-- The universal property of the product as an equivalence of hom sets. -/
@[book_ref "ext3G-thm-product-up"]
def productHomEquiv {I : Type v} (A : I → SigmaAlgebra.{v, u} sig) (C : SigmaAlgebra.{v, u} sig) :
    Hom C (directProduct sig I A) ≃ ∀ i, Hom C (A i) where
  toFun h i := {
    toFun := fun x => h.toFun x i
    map_op := by intro f xs; exact congrFun (h.map_op f xs) i
  }
  invFun := fun h => productLift A h
  left_inv h := by
    apply Hom.ext
    intro x
    funext i
    rfl
  right_inv h := by
    funext i
    apply Hom.ext
    intro x
    rfl

/-- A subalgebra is a nonempty subuniverse with its restricted operations. -/
structure Subalgebra (A : SigmaAlgebra sig) where
  toSubuniverse : Subuniverse A
  nonempty : Nonempty toSubuniverse.carrier

def Subalgebra.toAlgebra {A : SigmaAlgebra sig} (S : Subalgebra A) : SigmaAlgebra sig where
  Carrier := {x // x ∈ S.toSubuniverse.carrier}
  nonempty := by rcases S.nonempty with ⟨x, hx⟩; exact ⟨⟨x, hx⟩⟩
  op f xs := ⟨A.op f (fun i => (xs i).val), S.toSubuniverse.op_mem f _ (fun i => (xs i).property)⟩

/-- A subdirect product is a subalgebra of a product projecting onto every factor. -/
@[book_ref "ext3G-def-subdirect"]
def IsSubdirectProduct {I : Type v} (A : I → SigmaAlgebra.{v, u} sig) : Prop :=
  ∃ S : Subalgebra (directProduct sig I A),
    ∀ i, Function.Surjective (fun x : S.toSubuniverse.carrier => x.val i)

/-- A free algebra is generated by its specified insertion and has unique extensions. -/
@[book_ref "ext3G-def-free"]
def IsFree (K : Set (SigmaAlgebra sig)) (X : Type w) (F : SigmaAlgebra sig)
    (η : X → F.Carrier) : Prop :=
  F ∈ K ∧ generated F (Set.range η) = Set.univ ∧
    ∀ A, A ∈ K → ∀ f : X → A.Carrier, ∃! h : Hom F A, ∀ x, h.toFun (η x) = f x

def termAlgebra (sig : Signature.{u}) (X : Type v)
    (hTerms : Nonempty (Term sig X)) : SigmaAlgebra sig where
  Carrier := Term sig X
  nonempty := hTerms
  op f args := .app f args

def termEvaluationHom (sig : Signature.{u}) (X : Type v)
    (hTerms : Nonempty (Term sig X)) (A : SigmaAlgebra sig) (ρ : X → A.Carrier) :
    Hom (termAlgebra sig X hTerms) A where
  toFun := Term.eval A ρ
  map_op := by intro f args; rfl

theorem term_generators_generate (sig : Signature.{u}) (X : Type v)
    (hTerms : Nonempty (Term sig X)) :
    generated (termAlgebra sig X hTerms) (Set.range (fun x : X => Term.var x)) = Set.univ := by
  apply Set.Subset.antisymm
  · exact Set.subset_univ _
  · intro t ht
    clear ht
    induction t with
    | var x => exact subset_generated _ _ ⟨x, rfl⟩
    | app f args ih =>
      change Term.app f args ∈ generated (termAlgebra sig X hTerms)
        (Set.range (fun x : X => Term.var x))
      exact (generatedSubuniverse (termAlgebra sig X hTerms)
        (Set.range (fun x : X => Term.var x))).op_mem f args ih

/-- The term algebra has the universal property of the absolutely free algebra. -/
@[book_ref "ext3G-thm-term-free"]
theorem term_algebra_is_free (sig : Signature.{u}) (X : Type v)
    (hTerms : Nonempty (Term sig X)) :
    IsFree (Set.univ : Set (SigmaAlgebra sig)) X (termAlgebra sig X hTerms) Term.var := by
  refine ⟨Set.mem_univ _, term_generators_generate sig X hTerms, ?_⟩
  intro A _ ρ
  refine ⟨termEvaluationHom sig X hTerms A ρ, ?_, ?_⟩
  · intro x; rfl
  · intro g hg
    apply Hom.ext
    intro t
    induction t with
    | var x => exact hg x
    | app f args ih =>
      calc
        g.toFun (.app f args) = A.op f (fun i => g.toFun (args i)) := g.map_op f args
        _ = A.op f (fun i => Term.eval A ρ (args i)) :=
          congrArg (A.op f) (funext ih)
        _ = Term.eval A ρ (.app f args) := (Term.eval_app A ρ f args).symm


/-- Homomorphisms from an algebra generated by `s` agree when they agree on `s`. -/
@[book_ref "ext3G-cor-agreement"]
theorem hom_eq_of_agree_on_generators {A B : SigmaAlgebra sig} (s : Set A.Carrier)
    (h k : Hom A B) (hgen : generated A s = Set.univ)
    (hagree : ∀ x, x ∈ s → h.toFun x = k.toFun x) : h = k := by
  let T : Subuniverse A := {
    carrier := {a | h.toFun a = k.toFun a}
    op_mem := by
      intro f xs hxs
      change h.toFun (A.op f xs) = k.toFun (A.op f xs)
      calc
        h.toFun (A.op f xs) = B.op f (fun i => h.toFun (xs i)) := h.map_op f xs
        _ = B.op f (fun i => k.toFun (xs i)) := congrArg (B.op f) (funext fun i => hxs i)
        _ = k.toFun (A.op f xs) := (k.map_op f xs).symm
  }
  apply Hom.ext
  intro a
  have ha : a ∈ generated A s := by rw [hgen]; exact Set.mem_univ a
  have heq : a ∈ T.carrier := generated_le A s T (fun x hx => hagree x hx) ha
  exact heq

noncomputable def quotientRepresentative {A : SigmaAlgebra sig} (θ : Congruence A)
    (q : Quotient θ.toSetoid) : A.Carrier := Classical.choose (Quotient.exists_rep q)

theorem quotient_mk_representative {A : SigmaAlgebra sig} (θ : Congruence A)
    (q : Quotient θ.toSetoid) :
    Quotient.mk θ.toSetoid (quotientRepresentative θ q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

/-- The quotient algebra uses congruence compatibility to descend its operations. -/
noncomputable def quotientAlgebra {A : SigmaAlgebra sig} (θ : Congruence A) : SigmaAlgebra sig where
  Carrier := Quotient θ.toSetoid
  nonempty := by rcases A.nonempty with ⟨a⟩; exact ⟨Quotient.mk θ.toSetoid a⟩
  op f qs := Quotient.mk θ.toSetoid
    (A.op f (fun i => quotientRepresentative θ (qs i)))

def quotientMap {A : SigmaAlgebra sig} (θ : Congruence A) : Hom A (quotientAlgebra θ) where
  toFun a := Quotient.mk θ.toSetoid a
  map_op := by
    intro f xs
    apply Quotient.sound
    apply θ.compatible
    intro i
    have hrep := quotient_mk_representative θ (Quotient.mk θ.toSetoid (xs i))
    exact Quotient.exact hrep.symm

/-- The canonical quotient map is onto and has exactly the defining congruence as kernel. -/
@[book_ref "ext3G-def-quotient"]
theorem quotientMap_spec {A : SigmaAlgebra sig} (θ : Congruence A) :
    Function.Surjective (quotientMap θ).toFun ∧
      ∀ a b, (quotientMap θ).toFun a = (quotientMap θ).toFun b ↔ θ.toSetoid.r a b := by
  constructor
  · intro q
    obtain ⟨a, ha⟩ := Quotient.exists_rep q
    exact ⟨a, ha⟩
  · intro a b
    change Quotient.mk θ.toSetoid a = Quotient.mk θ.toSetoid b ↔ θ.toSetoid.r a b
    constructor
    · exact Quotient.exact
    · exact Quotient.sound

def kernelCongruence {A B : SigmaAlgebra sig} (h : Hom A B) : Congruence A where
  toSetoid := kernelSetoid h
  compatible := (kernel_is_congruence h).1

def imageSubalgebra {A B : SigmaAlgebra sig} (h : Hom A B) : Subalgebra B where
  toSubuniverse := {
    carrier := Set.range h.toFun
    op_mem := by
      classical
      intro f xs hxs
      choose ys hys using hxs
      refine ⟨A.op f ys, ?_⟩
      rw [h.map_op]
      congr 1
      funext i
      exact hys i
  }
  nonempty := by
    rcases A.nonempty with ⟨a⟩
    exact ⟨h.toFun a, ⟨a, rfl⟩⟩

theorem kernel_quotientRepresentative_eq {A B : SigmaAlgebra sig} (h : Hom A B)
    (a : A.Carrier) :
    h.toFun (quotientRepresentative (kernelCongruence h)
      (Quotient.mk (kernelCongruence h).toSetoid a)) = h.toFun a := by
  have hmk := quotient_mk_representative (kernelCongruence h)
    (Quotient.mk (kernelCongruence h).toSetoid a)
  have hrel := Quotient.exact hmk.symm
  exact hrel.symm

noncomputable def quotientImageMap {A B : SigmaAlgebra sig} (h : Hom A B) :
    Hom (quotientAlgebra (kernelCongruence h)) (imageSubalgebra h).toAlgebra where
  toFun q := ⟨h.toFun (quotientRepresentative (kernelCongruence h) q),
    ⟨quotientRepresentative (kernelCongruence h) q, rfl⟩⟩
  map_op := by
    intro f qs
    apply Subtype.ext
    change h.toFun (quotientRepresentative (kernelCongruence h)
      (Quotient.mk (kernelCongruence h).toSetoid
        (A.op f (fun i => quotientRepresentative (kernelCongruence h) (qs i))))) =
      B.op f (fun i => h.toFun (quotientRepresentative (kernelCongruence h) (qs i)))
    rw [kernel_quotientRepresentative_eq h]
    exact h.map_op f (fun i => quotientRepresentative (kernelCongruence h) (qs i))

theorem quotientImageMap_bijective {A B : SigmaAlgebra sig} (h : Hom A B) :
    Function.Bijective (quotientImageMap h).toFun := by
  constructor
  · intro q r hqr
    have hrep :
        Quotient.mk (kernelCongruence h).toSetoid
            (quotientRepresentative (kernelCongruence h) q) =
          Quotient.mk (kernelCongruence h).toSetoid
            (quotientRepresentative (kernelCongruence h) r) :=
      Quotient.sound (congrArg Subtype.val hqr)
    exact (quotient_mk_representative (kernelCongruence h) q).symm.trans
      (hrep.trans (quotient_mk_representative (kernelCongruence h) r))
  · intro z
    rcases z.property with ⟨a, ha⟩
    refine ⟨Quotient.mk (kernelCongruence h).toSetoid a, ?_⟩
    apply Subtype.ext
    exact (kernel_quotientRepresentative_eq h a).trans ha

@[book_ref "ext3G-thm-first-iso"]
theorem first_isomorphism {A B : SigmaAlgebra sig} (h : Hom A B) :
    Isomorphism (quotientAlgebra (kernelCongruence h)) (imageSubalgebra h).toAlgebra ∧
      ∀ a, (quotientImageMap h).toFun (Quotient.mk (kernelCongruence h).toSetoid a) =
        ⟨h.toFun a, ⟨a, rfl⟩⟩ := by
  constructor
  · exact ⟨quotientImageMap h, quotientImageMap_bijective h⟩
  · intro a
    apply Subtype.ext
    exact kernel_quotientRepresentative_eq h a

def Hom.comp {A B C : SigmaAlgebra sig} (g : Hom B C) (f : Hom A B) : Hom A C where
  toFun := g.toFun ∘ f.toFun
  map_op := by
    intro op xs
    change g.toFun (f.toFun (A.op op xs)) = C.op op (fun i => g.toFun (f.toFun (xs i)))
    rw [f.map_op, g.map_op]

def rangeInclusion {A B : SigmaAlgebra sig} (h : Hom A B) :
    Hom (imageSubalgebra h).toAlgebra B where
  toFun x := x.val
  map_op := by intro f xs; rfl

theorem quotient_image_factorization {A B : SigmaAlgebra sig} (h : Hom A B) :
    Hom.comp (rangeInclusion h)
      (Hom.comp (quotientImageMap h) (quotientMap (kernelCongruence h))) = h := by
  apply Hom.ext
  intro a
  exact kernel_quotientRepresentative_eq h a

theorem quotient_isomorphic_to_surjective_target {A B : SigmaAlgebra sig} (h : Hom A B)
    (hsurj : Function.Surjective h.toFun) :
    Isomorphism (quotientAlgebra (kernelCongruence h)) B := by
  let φ := Hom.comp (rangeInclusion h) (quotientImageMap h)
  refine ⟨φ, ?_⟩
  constructor
  · intro q r hqr
    apply (quotientImageMap_bijective h).1
    apply Subtype.ext
    exact hqr
  · intro b
    obtain ⟨a, ha⟩ := hsurj b
    refine ⟨Quotient.mk (kernelCongruence h).toSetoid a, ?_⟩
    change h.toFun (quotientRepresentative (kernelCongruence h)
      (Quotient.mk (kernelCongruence h).toSetoid a)) = b
    rw [kernel_quotientRepresentative_eq h]
    exact ha

/-- Every homomorphism factors through its kernel quotient and image; surjections yield quotients. -/
@[book_ref "ext3G-cor-homomorphism"]
theorem homomorphism_theorem {A B : SigmaAlgebra sig} (h : Hom A B) :
    Hom.comp (rangeInclusion h)
        (Hom.comp (quotientImageMap h) (quotientMap (kernelCongruence h))) = h ∧
      (Function.Surjective h.toFun →
        Isomorphism B (quotientAlgebra (kernelCongruence h))) := by
  exact ⟨quotient_image_factorization h, fun hs =>
    isomorphism_symm (quotient_isomorphic_to_surjective_target h hs)⟩

structure Identity (sig : Signature.{u}) (X : Type w) where
  lhs : Term sig X
  rhs : Term sig X

def Satisfies (A : SigmaAlgebra sig) (e : Identity sig X) : Prop :=
  ∀ ρ : X → A.Carrier, Term.eval A ρ e.lhs = Term.eval A ρ e.rhs

def IdentitiesOf (K : Set (SigmaAlgebra.{v, u} sig)) (X : Type w) : Set (Identity sig X) :=
  {e | ∀ A, A ∈ K → Satisfies A e}

def IsomorphicClass (K : Set (SigmaAlgebra.{v, u} sig)) : Set (SigmaAlgebra.{v, u} sig) :=
  {B | ∃ A, A ∈ K ∧ Isomorphism A B}

def subalgebraClass (K : Set (SigmaAlgebra.{v, u} sig)) : Set (SigmaAlgebra.{v, u} sig) :=
  {B | ∃ A, A ∈ K ∧ ∃ S : Subalgebra A, Isomorphism S.toAlgebra B}

def homomorphicImageClass (K : Set (SigmaAlgebra.{v, u} sig)) : Set (SigmaAlgebra.{v, u} sig) :=
  {B | ∃ A, A ∈ K ∧ ∃ h : Hom A B, Function.Surjective h.toFun}

def productClass (K : Set (SigmaAlgebra.{v, u} sig)) : Set (SigmaAlgebra.{v, u} sig) :=
  {B | ∃ I : Type v, Nonempty I ∧ ∃ A : I → SigmaAlgebra.{v, u} sig,
    (∀ i, A i ∈ K) ∧ B = directProduct sig I A}

/-- A variety is a nonempty class closed under homomorphic images, subalgebras, and products. -/
@[book_ref "ext3G-def-variety"]
def IsVariety (K : Set (SigmaAlgebra.{v, u} sig)) : Prop :=
  Set.Nonempty K ∧ homomorphicImageClass K ⊆ K ∧ subalgebraClass K ⊆ K ∧ productClass K ⊆ K

/-- The variety generated by a class is the intersection of all varieties containing it. -/
def generatedVariety (K : Set (SigmaAlgebra.{v, u} sig)) : Set (SigmaAlgebra.{v, u} sig) :=
  {A | ∀ V, IsVariety V → K ⊆ V → A ∈ V}

def subalgebraInclusion {A : SigmaAlgebra sig} (S : Subalgebra A) :
    Hom S.toAlgebra A where
  toFun x := x.val
  map_op := by intro f xs; rfl

def identityHom (A : SigmaAlgebra sig) : Hom A A where
  toFun x := x
  map_op := by intro f xs; rfl

theorem satisfies_of_surjective_hom {A B : SigmaAlgebra sig} (h : Hom A B)
    (hsurj : Function.Surjective h.toFun) (e : Identity sig X)
    (hA : Satisfies A e) : Satisfies B e := by
  intro ρ
  let ρA : X → A.Carrier := fun x => Classical.choose (hsurj (ρ x))
  have hρ : h.toFun ∘ ρA = ρ := funext fun x => Classical.choose_spec (hsurj (ρ x))
  calc
    Term.eval B ρ e.lhs = Term.eval B (h.toFun ∘ ρA) e.lhs := by rw [hρ]
    _ = h.toFun (Term.eval A ρA e.lhs) := (Term.eval_natural h ρA e.lhs).symm
    _ = h.toFun (Term.eval A ρA e.rhs) := congrArg h.toFun (hA ρA)
    _ = Term.eval B (h.toFun ∘ ρA) e.rhs := Term.eval_natural h ρA e.rhs
    _ = Term.eval B ρ e.rhs := by rw [hρ]

theorem satisfies_subalgebra {A : SigmaAlgebra sig} (S : Subalgebra A)
    (e : Identity sig X) (hA : Satisfies A e) : Satisfies S.toAlgebra e := by
  intro ρ
  apply Subtype.ext
  change (subalgebraInclusion S).toFun (Term.eval S.toAlgebra ρ e.lhs) =
    (subalgebraInclusion S).toFun (Term.eval S.toAlgebra ρ e.rhs)
  rw [Term.eval_natural (subalgebraInclusion S) ρ e.lhs,
    Term.eval_natural (subalgebraInclusion S) ρ e.rhs]
  exact hA (fun x => (ρ x).val)

theorem satisfies_product {I : Type v} (A : I → SigmaAlgebra.{v, u} sig)
    (e : Identity sig X) (hA : ∀ i, Satisfies (A i) e) :
    Satisfies (directProduct sig I A) e := by
  intro ρ
  funext i
  have hL := Term.eval_natural (productProjection I A i) ρ e.lhs
  have hR := Term.eval_natural (productProjection I A i) ρ e.rhs
  change (Term.eval (directProduct sig I A) ρ e.lhs) i =
    (Term.eval (directProduct sig I A) ρ e.rhs) i
  simpa [productProjection] using
    (hL.trans ((hA i (fun x => ρ x i)).trans hR.symm))

theorem identities_anti_mono {K L : Set (SigmaAlgebra.{v, u} sig)} (hKL : K ⊆ L)
    (X : Type w) : IdentitiesOf L X ⊆ IdentitiesOf K X := by
  intro e he A hA
  exact he A (hKL hA)

theorem mem_isomorphicClass (K : Set (SigmaAlgebra.{v, u} sig)) (A : SigmaAlgebra.{v, u} sig)
    (hA : A ∈ K) : A ∈ IsomorphicClass K := by
  refine ⟨A, hA, ?_⟩
  refine ⟨identityHom A, ?_⟩
  constructor
  · intro a b hab; exact hab
  · intro b; exact ⟨b, rfl⟩

def wholeSubalgebra (A : SigmaAlgebra sig) : Subalgebra A where
  toSubuniverse := { carrier := Set.univ, op_mem := by intro f xs hx; exact Set.mem_univ _ }
  nonempty := by rcases A.nonempty with ⟨a⟩; exact ⟨a, Set.mem_univ a⟩

theorem wholeSubalgebra_isomorphic (A : SigmaAlgebra sig) :
    Isomorphism (wholeSubalgebra A).toAlgebra A := by
  refine ⟨subalgebraInclusion (wholeSubalgebra A), ?_⟩
  constructor
  · intro x y hxy; exact Subtype.ext hxy
  · intro a; exact ⟨⟨a, Set.mem_univ a⟩, rfl⟩

theorem mem_subalgebraClass (K : Set (SigmaAlgebra.{v, u} sig)) (A : SigmaAlgebra.{v, u} sig)
    (hA : A ∈ K) : A ∈ subalgebraClass K :=
  ⟨A, hA, wholeSubalgebra A, wholeSubalgebra_isomorphic A⟩

theorem mem_homomorphicImageClass (K : Set (SigmaAlgebra.{v, u} sig)) (A : SigmaAlgebra.{v, u} sig)
    (hA : A ∈ K) : A ∈ homomorphicImageClass K :=
  ⟨A, hA, identityHom A, fun _ => ⟨_, rfl⟩⟩

def unitProductProjection (A : SigmaAlgebra.{v, u} sig) :
    Hom (directProduct sig PUnit.{v+1} (fun _ => A)) A := productProjection PUnit.{v+1} (fun _ => A) PUnit.unit

theorem unitProductProjection_surjective (A : SigmaAlgebra.{v, u} sig) :
    Function.Surjective (unitProductProjection A).toFun := by
  intro a
  exact ⟨fun _ => a, rfl⟩

theorem mem_productClass (K : Set (SigmaAlgebra.{v, u} sig)) (A : SigmaAlgebra.{v, u} sig)
    (hA : A ∈ K) : directProduct sig PUnit.{v+1} (fun _ => A) ∈ productClass K := by
  exact ⟨PUnit.{v+1}, ⟨PUnit.unit⟩, (fun _ => A), (fun _ => hA), rfl⟩

@[book_ref "ext3G-lem-identities-preserved"]
theorem identities_preserved_by_class_operators (K : Set (SigmaAlgebra.{v, u} sig)) (X : Type w) :
    IdentitiesOf K X = IdentitiesOf (IsomorphicClass K) X ∧
    IdentitiesOf K X = IdentitiesOf (subalgebraClass K) X ∧
    IdentitiesOf K X = IdentitiesOf (homomorphicImageClass K) X ∧
    IdentitiesOf K X = IdentitiesOf (productClass K) X := by
  have hIso : IdentitiesOf K X = IdentitiesOf (IsomorphicClass K) X := by
    apply Set.ext
    intro e
    constructor
    · intro hB B hBclass
      rcases hBclass with ⟨A, hA, ⟨f, hf⟩⟩
      exact satisfies_of_surjective_hom f hf.2 e (hB A hA)
    · intro hK A hA
      exact hK A (mem_isomorphicClass K A hA)
  have hSub : IdentitiesOf K X = IdentitiesOf (subalgebraClass K) X := by
    apply Set.ext
    intro e
    constructor
    · intro hB B hBclass
      rcases hBclass with ⟨A, hA, S, ⟨f, hf⟩⟩
      exact satisfies_of_surjective_hom f hf.2 e (satisfies_subalgebra S e (hB A hA))
    · intro hK A hA
      exact hK A (mem_subalgebraClass K A hA)
  have hHom : IdentitiesOf K X = IdentitiesOf (homomorphicImageClass K) X := by
    apply Set.ext
    intro e
    constructor
    · intro hB B hBclass
      rcases hBclass with ⟨A, hA, f, hf⟩
      exact satisfies_of_surjective_hom f hf e (hB A hA)
    · intro hK A hA
      exact hK A (mem_homomorphicImageClass K A hA)
  have hProd : IdentitiesOf K X = IdentitiesOf (productClass K) X := by
    apply Set.ext
    intro e
    constructor
    · intro hB B hBclass
      rcases hBclass with ⟨I, hI, A, hAK, rfl⟩
      exact satisfies_product A e (fun i => hB (A i) (hAK i))
    · intro hK A hA
      have hp := hK (directProduct sig PUnit.{v+1} (fun _ => A))
        (mem_productClass K A hA)
      exact satisfies_of_surjective_hom (unitProductProjection A)
        (unitProductProjection_surjective A) e hp
  exact ⟨hIso, hSub, hHom, hProd⟩

def HSPClass (K : Set (SigmaAlgebra.{v, u} sig)) : Set (SigmaAlgebra.{v, u} sig) :=
  homomorphicImageClass (subalgebraClass (productClass K))

def ModelsAt (E : Set (Identity sig X)) : Set (SigmaAlgebra.{v, u} sig) :=
  {A | ∀ e ∈ E, Satisfies A e}

theorem identities_HSP_eq (K : Set (SigmaAlgebra.{v, u} sig)) (X : Type w) :
    IdentitiesOf (HSPClass K) X = IdentitiesOf K X := by
  calc
    IdentitiesOf (HSPClass K) X =
        IdentitiesOf (subalgebraClass (productClass K)) X :=
      (identities_preserved_by_class_operators (subalgebraClass (productClass K)) X).2.2.1.symm
    _ = IdentitiesOf (productClass K) X :=
      (identities_preserved_by_class_operators (productClass K) X).2.1.symm
    _ = IdentitiesOf K X := (identities_preserved_by_class_operators K X).2.2.2.symm

/-- Every HSP-construction of members of a nonempty class satisfies its identities. -/
@[book_ref "ext3G-thm-hsp-sound"]
theorem hsp_sound (_hK : Set.Nonempty K) :
    ∀ X : Type w, HSPClass K ⊆ ModelsAt (IdentitiesOf K X) := by
  intro X A hA e he
  have he' : e ∈ IdentitiesOf (HSPClass K) X := by
    rw [identities_HSP_eq K X]
    exact he
  exact he' A hA

def ZeroRelation (a b : Int) : Prop := (a = 0 ↔ b = 0)

def BinaryCompatible (r : α → α → Prop) (op : α → α → α) : Prop :=
  ∀ a b c d, r a b → r c d → r (op a c) (op b d)

theorem zeroRelation_equivalence : Equivalence ZeroRelation := by
  constructor
  · intro a; rfl
  · intro a b hab; exact hab.symm
  · intro a b c hab hbc; exact hab.trans hbc

theorem zeroRelation_mul_compatible : BinaryCompatible ZeroRelation (· * ·) := by
  intro a b c d hab hcd
  change (a * c = 0 ↔ b * d = 0)
  constructor
  · intro hac
    rcases mul_eq_zero.mp hac with ha | hc
    · exact mul_eq_zero.mpr (Or.inl (hab.mp ha))
    · exact mul_eq_zero.mpr (Or.inr (hcd.mp hc))
  · intro hbd
    rcases mul_eq_zero.mp hbd with hb | hd
    · exact mul_eq_zero.mpr (Or.inl (hab.mpr hb))
    · exact mul_eq_zero.mpr (Or.inr (hcd.mpr hd))

theorem zeroRelation_not_add_compatible : ¬ BinaryCompatible ZeroRelation (· + ·) := by
  intro h
  have h1 : ZeroRelation (1 : Int) (-1) := by norm_num [ZeroRelation]
  have h2 : ZeroRelation (1 : Int) 1 := by norm_num [ZeroRelation]
  have hsum := h 1 (-1) 1 1 h1 h2
  have hfalse : ¬ ZeroRelation (1 + 1 : Int) (-1 + 1) := by norm_num [ZeroRelation]
  exact hfalse hsum

/-- The zero/nonzero partition is multiplicatively compatible but not additively compatible. -/
@[book_ref "ext3G-ex-not-congruence"]
theorem integer_compatibility_example :
    Equivalence ZeroRelation ∧ BinaryCompatible ZeroRelation (· * ·) ∧
      ¬ BinaryCompatible ZeroRelation (· + ·) :=
  ⟨zeroRelation_equivalence, zeroRelation_mul_compatible, zeroRelation_not_add_compatible⟩

namespace Term

def varsWithin (s : Set X) : Term sig X → Prop
  | .var x => x ∈ s
  | .app _ args => ∀ i, varsWithin s (args i)

theorem varsWithin_implies_generator_or_constant (s : Set X) (t : Term sig X)
    (ht : varsWithin s t) : s.Nonempty ∨ ∃ f, sig.arity f = 0 := by
  induction t with
  | var x => exact Or.inl ⟨x, ht⟩
  | app f args ih =>
    by_cases hzero : sig.arity f = 0
    · exact Or.inr ⟨f, hzero⟩
    · have hpos : 0 < sig.arity f := Nat.pos_of_ne_zero hzero
      let i : Fin (sig.arity f) := ⟨0, hpos⟩
      exact ih i (ht i)

end Term

def termValues (A : SigmaAlgebra sig) (s : Set A.Carrier) : Set A.Carrier :=
  {a | ∃ t : Term sig A.Carrier, Term.varsWithin s t ∧ Term.eval A id t = a}

theorem subset_termValues (A : SigmaAlgebra sig) (s : Set A.Carrier) :
    s ⊆ termValues A s := by
  intro a ha
  exact ⟨.var a, ha, rfl⟩

def termValuesSubuniverse (A : SigmaAlgebra sig) (s : Set A.Carrier) : Subuniverse A where
  carrier := termValues A s
  op_mem := by
    classical
    intro f xs hxs
    let ts : Fin (sig.arity f) → Term sig A.Carrier := fun i => Classical.choose (hxs i)
    have hts : ∀ i, Term.varsWithin s (ts i) ∧ Term.eval A id (ts i) = xs i := by
      intro i
      exact Classical.choose_spec (hxs i)
    refine ⟨.app f ts, ?_, ?_⟩
    · intro i; exact (hts i).1
    · simp only [Term.eval_app]
      exact congrArg (A.op f) (funext fun i => (hts i).2)

theorem eval_mem_generated_of_varsWithin (A : SigmaAlgebra sig) (s : Set A.Carrier)
    (t : Term sig A.Carrier) (ht : Term.varsWithin s t) :
    Term.eval A id t ∈ generated A s := by
  induction t with
  | var x => exact subset_generated A s ht
  | app f args ih =>
    rw [Term.eval_app]
    apply (generatedSubuniverse A s).op_mem
    intro i
    exact ih i (ht i)

theorem generated_eq_termValues (A : SigmaAlgebra sig) (s : Set A.Carrier) :
    generated A s = termValues A s := by
  apply Set.Subset.antisymm
  · exact generated_le A s (termValuesSubuniverse A s) (subset_termValues A s)
  · intro a ha
    rcases ha with ⟨t, ht, rfl⟩
    exact eval_mem_generated_of_varsWithin A s t ht

def intersectionSubuniverse {I : Type w} (A : SigmaAlgebra sig)
    (S : I → Subuniverse A) : Subuniverse A where
  carrier := ⋂ i, (S i).carrier
  op_mem := by
    intro f xs hxs
    simp only [Set.mem_iInter] at hxs ⊢
    intro i
    apply (S i).op_mem f xs
    intro j
    exact hxs j i

theorem generated_is_subalgebra_iff (A : SigmaAlgebra sig) (s : Set A.Carrier) :
    (∃ S : Subalgebra A, S.toSubuniverse.carrier = generated A s) ↔
      (generated A s).Nonempty := by
  constructor
  · rintro ⟨S, hS⟩
    rcases S.nonempty with ⟨a, ha⟩
    exact ⟨a, hS ▸ ha⟩
  · intro hne
    have hne' : Nonempty (generatedSubuniverse A s).carrier := by
      rcases hne with ⟨a, ha⟩
      exact ⟨⟨a, ha⟩⟩
    exact ⟨⟨generatedSubuniverse A s, hne'⟩, rfl⟩

theorem generated_nonempty_iff (A : SigmaAlgebra sig) (s : Set A.Carrier) :
    (generated A s).Nonempty ↔ s.Nonempty ∨ ∃ f, sig.arity f = 0 := by
  constructor
  · rintro ⟨a, ha⟩
    have hterm : a ∈ termValues A s := by
      simpa only [generated_eq_termValues A s] using ha
    rcases hterm with ⟨t, ht, _⟩
    exact Term.varsWithin_implies_generator_or_constant s t ht
  · rintro (⟨a, ha⟩ | ⟨f, hzero⟩)
    · exact ⟨a, subset_generated A s ha⟩
    · let xs : Fin (sig.arity f) → A.Carrier := fun i => Fin.elim0 (hzero ▸ i)
      exact ⟨A.op f xs, (generatedSubuniverse A s).op_mem f xs (by intro i; exact Fin.elim0 (hzero ▸ i))⟩

@[book_ref "ext3G-prop-generated"]
theorem generation_is_closure_operator (A : SigmaAlgebra sig) (s : Set A.Carrier) :
    (∀ {I : Type w} (S : I → Subuniverse A),
      ∃ T : Subuniverse A, T.carrier = ⋂ i, (S i).carrier) ∧
    generated A s = termValues A s ∧
    (s ⊆ generated A s ∧
      (∀ t, s ⊆ t → generated A s ⊆ generated A t) ∧
      generated A (generated A s) = generated A s ∧
      (∀ t, generated A t = t ↔ ∃ S : Subuniverse A, S.carrier = t)) ∧
    ((∃ S : Subalgebra A, S.toSubuniverse.carrier = generated A s) ↔
      (generated A s).Nonempty) ∧
    ((generated A s).Nonempty ↔ s.Nonempty ∨ ∃ f, sig.arity f = 0) ∧
    (∀ S : Subalgebra A, s ⊆ S.toSubuniverse.carrier →
      generated A s ⊆ S.toSubuniverse.carrier) := by
  refine ⟨?_, generated_eq_termValues A s, ?_, generated_is_subalgebra_iff A s,
    generated_nonempty_iff A s, ?_⟩
  · intro I S
    exact ⟨intersectionSubuniverse A S, rfl⟩
  · exact ⟨subset_generated A s, (fun t hst => generated_mono A hst),
      generated_idempotent A s, (fun t => generated_eq_iff_is_subuniverse A t)⟩
  · intro S hs
    exact generated_le A s S.toSubuniverse hs

inductive UnarySymbol where
  | p | q
deriving DecidableEq

def unarySignature : Signature := ⟨UnarySymbol, fun _ => 1⟩

def unaryAlgebraA : SigmaAlgebra unarySignature where
  Carrier := Bool
  nonempty := ⟨false⟩
  op f args := match f with
    | .p => args ⟨0, by decide⟩
    | .q => false

def unaryAlgebraB : SigmaAlgebra unarySignature where
  Carrier := Bool
  nonempty := ⟨false⟩
  op f args := match f with
    | .p => args ⟨0, by decide⟩
    | .q => true

def PreservesOperation (A B : SigmaAlgebra sig) (g : A.Carrier → B.Carrier)
    (f : sig.Symbol) : Prop :=
  ∀ xs, g (A.op f xs) = B.op f (fun i => g (xs i))

theorem unaryIdentity_preserves_p :
    PreservesOperation unaryAlgebraA unaryAlgebraB (fun x : Bool => x) UnarySymbol.p := by
  intro xs
  rfl

theorem unaryIdentity_not_preserves_q :
    ¬ PreservesOperation unaryAlgebraA unaryAlgebraB (fun x : Bool => x) UnarySymbol.q := by
  intro h
  have hfalse := h (fun _ => false)
  exact Bool.noConfusion hfalse

/-- Negation is additive and bijective, but fails to preserve integer multiplication. -/
theorem integer_negation_additive_not_multiplicative :
    Function.Bijective (fun n : Int => -n) ∧
    (∀ a b : Int, -(a + b) = (-a) + (-b)) ∧
    ¬ (∀ a b : Int, -(a * b) = (-a) * (-b)) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro a b hab
      have h := congrArg (fun x : Int => -x) hab
      simpa using h
    · intro b; exact ⟨-b, by simp⟩
  · intro a b; ring
  · intro hm
    have h := hm 1 1
    norm_num at h

/-- A bijection is an isomorphism only when it preserves every operation in its signature. -/
@[book_ref "ext3G-exer-signature"]
theorem exercise_bijection_not_isomorphism :
    (Function.Bijective (fun n : Int => -n) ∧
      (∀ a b : Int, -(a + b) = (-a) + (-b)) ∧
      ¬ (∀ a b : Int, -(a * b) = (-a) * (-b))) ∧
    PreservesOperation unaryAlgebraA unaryAlgebraB (fun x : Bool => x) UnarySymbol.p ∧
    ¬ PreservesOperation unaryAlgebraA unaryAlgebraB (fun x : Bool => x) UnarySymbol.q ∧
    ¬ ∃ h : Hom unaryAlgebraA unaryAlgebraB, h.toFun = id := by
  refine ⟨integer_negation_additive_not_multiplicative, unaryIdentity_preserves_p,
    unaryIdentity_not_preserves_q, ?_⟩
  rintro ⟨h, hfun⟩
  have hq := h.map_op UnarySymbol.q (fun _ => false)
  simp [unaryAlgebraA, unaryAlgebraB, hfun] at hq
end AlgebraAndRepresentation.UniversalAlgebra

module

public import Mathlib
public meta import WebMeta



@[expose]
public section

namespace Foundations.OperationsAndStructures

universe u v w

/-- An `n`-ary operation on `A` is a map from `n`-tuples in `A` back to `A`. -/
@[book_ref "co6-def-operation"]
abbrev NaryOperation (A : Type u) (n : ℕ) (_hn : 0 < n) := (Fin n → A) → A

/-- A binary operation on `A`; closure is part of its codomain. -/
abbrev BinaryOperation (A : Type u) := A → A → A

/-- A subset is closed under an operation when every tuple from it is sent back into it. -/
@[book_ref "co6-def-operation"]
def ClosedUnder {A : Type u} {n : ℕ} {hn : 0 < n} (op : NaryOperation A n hn) (S : Set A) : Prop :=
  ∀ xs : Fin n → A, (∀ i, xs i ∈ S) → op xs ∈ S

/-- Restrict an operation to a closed subset, with the codomain restricted as well. -/
@[book_ref "co6-def-operation"]
def restrictNaryOperation {A : Type u} {n : ℕ} {hn : 0 < n} (op : NaryOperation A n hn) (S : Set A)
    (hS : ClosedUnder op S) : NaryOperation S n hn :=
  fun xs => ⟨op (fun i => (xs i).val), hS _ (fun i => (xs i).property)⟩

/-- A finite operation table is the operation's value at every ordered pair. -/
@[book_ref "co6-def-operation-table"]
structure OperationTable (A : Type u) [Fintype A] where
  value : A → A → A

/-- Associativity of a binary operation. -/
@[book_ref "co6-def-associative"]
def OpAssociative {A : Type u} (op : BinaryOperation A) : Prop :=
  ∀ a b c, op (op a b) c = op a (op b c)

/-- Commutativity of a binary operation. -/
@[book_ref "co6-def-commutative"]
def OpCommutative {A : Type u} (op : BinaryOperation A) : Prop := ∀ a b, op a b = op b a

/-- Idempotence of a binary operation. -/
@[book_ref "co6-def-idempotent"]
def OpIdempotent {A : Type u} (op : BinaryOperation A) : Prop := ∀ a, op a a = a

/-- `e` is a two-sided identity for `op`. -/
@[book_ref "co6-def-identity"]
def OpIdentity {A : Type u} (op : BinaryOperation A) (e : A) : Prop :=
  ∀ a, op e a = a ∧ op a e = a

/-- Two elements are two-sided inverses relative to the specified identity. -/
@[book_ref "co6-def-inverse"]
def OpInverse {A : Type u} (op : BinaryOperation A) (e a b : A) : Prop :=
  op b a = e ∧ op a b = e

/-- An element is a unit when it has a two-sided inverse. -/
@[book_ref "co6-def-inverse"]
def IsOpUnit {A : Type u} (op : BinaryOperation A) (e a : A) : Prop :=
  ∃ b, OpInverse op e a b

/-- An associative operation with its carrier, bundled as a semigroup tuple. -/
@[book_ref "co6-def-semigroup"]
structure SemigroupStructure (A : Type u) where
  op : BinaryOperation A
  associative : OpAssociative op

/-- An associative operation and a two-sided identity, bundled as a monoid tuple. -/
@[book_ref "co6-def-monoid"]
structure MonoidStructure (A : Type u) where
  op : BinaryOperation A
  one : A
  associative : OpAssociative op
  identity : OpIdentity op one

/-- A monoid operation together with a two-sided inverse for every element. -/
@[book_ref "co6-def-group"]
structure GroupStructure (A : Type u) extends MonoidStructure A where
  inv : A → A
  inverse : ∀ a, OpInverse op one a (inv a)

/-- An abelian group is a group tuple whose operation is commutative. -/
@[book_ref "co6-def-abelian-group"]
structure AbelianGroupStructure (A : Type u) extends GroupStructure A where
  commutative : OpCommutative op

/-- Any two two-sided identities for one operation coincide; associativity is not needed. -/
@[book_ref "co6-thm-identity-unique"]
theorem identity_unique {A : Type u} (op : BinaryOperation A) (e e' : A)
    (he : OpIdentity op e) (he' : OpIdentity op e') : e = e' := by
  calc
    e = op e e' := (he' e).2.symm
    _ = e' := (he e').1

/-- In an associative operation with identity, two-sided inverses are unique. -/
@[book_ref "co6-thm-inverse-unique"]
theorem inverse_unique {A : Type u} (op : BinaryOperation A) (e a b c : A)
    (hassoc : OpAssociative op) (he : OpIdentity op e)
    (hb : OpInverse op e a b) (hc : OpInverse op e a c) : b = c := by
  calc
    b = op b e := (he b).2.symm
    _ = op b (op a c) := by rw [hc.2]
    _ = op (op b a) c := (hassoc b a c).symm
    _ = op e c := by rw [hb.1]
    _ = c := (he c).1

/-- Left and right cancellation, bundled for a binary operation. -/
def OpCancellative {A : Type u} (op : BinaryOperation A) : Prop :=
  (∀ a b c, op a b = op a c → b = c) ∧ (∀ a b c, op b a = op c a → b = c)

/-- Every group operation is cancellative on both sides. -/
@[book_ref "co6-prop-cancellation"]
theorem group_cancellative (G : Type u) [Group G] :
    OpCancellative (fun a b : G => a * b) := by
  constructor
  · intro a b c h
    exact mul_left_cancel h
  · intro a b c h
    exact mul_right_cancel h

/-- Every element of the monoid has a two-sided inverse. -/
def MonoidIsGroup (M : Type u) [Monoid M] : Prop :=
  ∀ a : M, ∃ b, b * a = 1 ∧ a * b = 1

/-- In a monoid, existence of a left inverse for each element gives two-sided inverses. -/
@[book_ref "co6-lem-left-inverses"]
theorem monoid_left_inverses (M : Type u) [Monoid M]
    (hleft : ∀ a : M, ∃ b, b * a = 1) : MonoidIsGroup M := by
  intro a
  obtain ⟨b, hb⟩ := hleft a
  obtain ⟨c, hc⟩ := hleft b
  have hca : c = a := by
    calc
      c = c * 1 := by simp
      _ = c * (b * a) := by rw [hb]
      _ = (c * b) * a := by rw [mul_assoc]
      _ = 1 * a := by rw [hc]
      _ = a := by simp
  refine ⟨b, hb, ?_⟩
  rw [hca.symm, hc]

/-- A finite cancellative monoid has a two-sided inverse for every element. -/
@[book_ref "co6-prop-finite-cancellative"]
theorem finite_cancellative_monoid (M : Type u) [Fintype M] [Monoid M]
    (hcancel : OpCancellative (fun a b : M => a * b)) : MonoidIsGroup M := by
  intro a
  have hrightInj : Function.Injective (fun x : M => x * a) := by
    intro x y hxy
    exact hcancel.2 a x y hxy
  have hleftInj : Function.Injective (fun x : M => a * x) := by
    intro x y hxy
    exact hcancel.1 a x y hxy
  have hrightSurj : Function.Surjective (fun x : M => x * a) :=
    (Finite.injective_iff_surjective).mp hrightInj
  have hleftSurj : Function.Surjective (fun x : M => a * x) :=
    (Finite.injective_iff_surjective).mp hleftInj
  obtain ⟨b, hb⟩ := hrightSurj 1
  obtain ⟨c, hc⟩ := hleftSurj 1
  change b * a = 1 at hb
  change a * c = 1 at hc
  have hbc : b = c := by
    calc
      b = b * 1 := by simp
      _ = b * (a * c) := by rw [hc]
      _ = (b * a) * c := by rw [mul_assoc]
      _ = 1 * c := by rw [hb]
      _ = c := by simp
  exact ⟨b, hb, by rw [hbc, hc]⟩
/-- The positive even naturals form an additive semigroup but contain no identity. -/
@[book_ref "co6-ex-no-identity"]
theorem positive_even_additive_semigroup_has_no_identity :
    ¬ ∃ e : ℕ, (0 < e ∧ Even e) ∧ ∀ a : ℕ, (0 < a ∧ Even a) → e + a = a := by
  rintro ⟨e, ⟨hepos, heev⟩, hid⟩
  have h := hid 2 ⟨by omega, even_two⟩
  omega

/-- Natural numbers under addition form a monoid but `1` has no additive inverse. -/
@[book_ref "co6-ex-no-inverse"]
theorem one_has_no_additive_inverse_in_nat : ¬ ∃ b : ℕ, 1 + b = 0 := by omega

/-- Two transpositions in the permutation group of three points do not commute. -/
@[book_ref "co6-ex-nonabelian"]
theorem permutation_group_on_three_is_noncommutative :
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by
  intro h
  have h0 := congrArg (fun p : Equiv.Perm (Fin 3) => p 0) h
  norm_num [Equiv.swap_apply_def] at h0

/-- An endomorphism is a unit for composition exactly when it is bijective. -/
def IsCompositionUnit {X : Type u} (f : X → X) : Prop :=
  ∃ g : X → X, (∀ x, f (g x) = x) ∧ (∀ x, g (f x) = x)

@[book_ref "co6-prop-endomorphism-units"]
theorem composition_units_iff_bijective {X : Type u} (f : X → X) :
    IsCompositionUnit f ↔ Function.Bijective f := by
  constructor
  · rintro ⟨g, hfg, hgf⟩
    constructor
    · intro x y hxy
      have h := congrArg g hxy
      simpa [hgf] using h
    · intro y
      exact ⟨g y, hfg y⟩
  · intro h
    let e : X ≃ X := Equiv.ofBijective f h
    refine ⟨e.symm, ?_, ?_⟩
    · intro x
      exact e.apply_symm_apply x
    · intro x
      exact e.symm_apply_apply x

/-- The canonical extension of a map on letters to finite words. -/
def WordEvaluation {S : Type u} {M : Type v} [Monoid M] (f : S → M) : List S → M :=
  List.foldr (fun s acc => f s * acc) 1

/-- The universal property of the free monoid on an alphabet. -/
@[book_ref "co6-thm-free-monoid"]
theorem free_monoid_property {S : Type u} {M : Type v} [Monoid M] (f : S → M) :
    ∃! F : List S → M, F [] = 1 ∧ (∀ s, F [s] = f s) ∧ ∀ u v, F (u ++ v) = F u * F v := by
  refine ⟨WordEvaluation f, ?_, ?_⟩
  · constructor
    · simp [WordEvaluation]
    · constructor
      · intro s
        simp [WordEvaluation]
      · intro u
        induction u with
        | nil => intro v; simp [WordEvaluation]
        | cons s u ih =>
          intro v
          change f s * WordEvaluation f (u ++ v) =
            (f s * WordEvaluation f u) * WordEvaluation f v
          rw [ih v]
          rw [mul_assoc]
  · intro F hF
    funext w
    induction w with
    | nil => simpa [WordEvaluation] using hF.1
    | cons s w ih =>
      have hsw : F (s :: w) = F [s] * F w := by
        simpa using hF.2.2 [s] w
      rw [hsw, hF.2.1 s, ih]
      simp [WordEvaluation]

/-- A structure is a subset containing all distinguished constants and closed under all operations. -/
@[book_ref "co6-def-substructure"]
def IsSubstructure {A : Type u} {I : Type v} {J : Type w}
    (constants : I → A) (arity : J → ℕ)
    (ops : ∀ j, (Fin (arity j) → A) → A) (S : Set A) : Prop :=
  (∀ i, constants i ∈ S) ∧ ∀ j xs, (∀ k, xs k ∈ S) → ops j xs ∈ S

/-- A subset of a group is a subgroup when it contains the identity and is closed under product and inverse. -/
@[book_ref "co6-def-subgroup"]
def IsSubgroup (G : Type u) [Group G] (H : Set G) : Prop :=
  1 ∈ H ∧ (∀ a b, a ∈ H → b ∈ H → a * b ∈ H) ∧ ∀ a, a ∈ H → a⁻¹ ∈ H

@[book_ref "co6-thm-subgroup-criterion"]
theorem subgroup_criterion (G : Type u) [Group G] (H : Set G) (hne : H.Nonempty) :
    IsSubgroup G H ↔ ∀ a b, a ∈ H → b ∈ H → a * b⁻¹ ∈ H := by
  constructor
  · rintro ⟨hone, hmul, hinv⟩ a b ha hb
    exact hmul a (b⁻¹) ha (hinv b hb)
  · intro h
    obtain ⟨a, ha⟩ := hne
    have hone : (1 : G) ∈ H := by
      have h1 := h a a ha ha
      simpa using h1
    refine ⟨hone, ?_, ?_⟩
    · intro a b ha hb
      have hinv : b⁻¹ ∈ H := by
        have h1 := h 1 b hone hb
        simpa using h1
      have h1 := h a b⁻¹ ha hinv
      simpa using h1
    · intro b hb
      have h1 := h 1 b hone hb
      simpa using h1

/-- A semigroup, monoid, or group homomorphism preserves the binary operation. -/
@[book_ref "co6-def-homomorphism"]
def IsOperationHom {G : Type u} {H : Type v} (opG : G → G → G) (opH : H → H → H)
    (f : G → H) : Prop := ∀ a b, f (opG a b) = opH (f a) (f b)

/-- A monoid homomorphism also preserves the specified identity elements. -/
@[book_ref "co6-def-homomorphism"]
def IsMonoidHom {G : Type u} {H : Type v} (opG : G → G → G) (eG : G)
    (opH : H → H → H) (eH : H) (f : G → H) : Prop :=
  IsOperationHom opG opH f ∧ f eG = eH

/-- A group homomorphism; the identity and inverse laws follow from this field. -/
structure GroupHomomorphism (G : Type u) (H : Type v) [Group G] [Group H] where
  toFun : G → H
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b

instance {G : Type u} {H : Type v} [Group G] [Group H] :
    CoeFun (GroupHomomorphism G H) (fun _ => G → H) :=
  ⟨GroupHomomorphism.toFun⟩

@[book_ref "co6-def-kernel"]
def homKernel {G : Type u} {H : Type v} [Group G] [Group H]
    (f : GroupHomomorphism G H) : Set G := {a | f a = 1}

@[book_ref "co6-def-image"]
def homImage {G : Type u} {H : Type v} [Group G] [Group H]
    (f : GroupHomomorphism G H) : Set H := Set.range f
theorem groupHom_map_one {G : Type u} {H : Type v} [Group G] [Group H]
    (f : GroupHomomorphism G H) : f 1 = 1 := by
  have h := f.map_mul 1 1
  have h' : f 1 * f 1 = f 1 * 1 := by simpa using h.symm
  exact mul_left_cancel h'

theorem groupHom_map_inv {G : Type u} {H : Type v} [Group G] [Group H]
    (f : GroupHomomorphism G H) (a : G) : f a⁻¹ = (f a)⁻¹ := by
  have hm := f.map_mul a a⁻¹
  rw [mul_inv_cancel, groupHom_map_one] at hm
  simpa [mul_assoc] using (congrArg (fun z : H => (f a)⁻¹ * z) hm).symm

@[book_ref "co6-thm-hom-preserves"]
theorem group_hom_preserves_and_subgroups {G H : Type u} [Group G] [Group H]
    (f : GroupHomomorphism G H) :
    f 1 = 1 ∧ (∀ a, f a⁻¹ = (f a)⁻¹) ∧ IsSubgroup G (homKernel f) ∧ IsSubgroup H (homImage f) := by
  refine ⟨groupHom_map_one f, ?_, ?_, ?_⟩
  · exact groupHom_map_inv f
  · constructor
    · simp [homKernel, groupHom_map_one]
    constructor
    · intro a b ha hb
      change f a = 1 at ha
      change f b = 1 at hb
      change f (a * b) = 1
      rw [f.map_mul, ha, hb, one_mul]
    · intro a ha
      change f a = 1 at ha
      change f a⁻¹ = 1
      rw [groupHom_map_inv, ha, inv_one]
  · constructor
    · exact ⟨1, groupHom_map_one f⟩
    constructor
    · intro x y hx hy
      rcases hx with ⟨a, rfl⟩
      rcases hy with ⟨b, rfl⟩
      exact ⟨a * b, f.map_mul a b⟩
    · intro x hx
      rcases hx with ⟨a, rfl⟩
      exact ⟨a⁻¹, groupHom_map_inv f a⟩
@[book_ref "co6-thm-subgroup-images-preimages"]
theorem hom_maps_subgroups {G H : Type u} [Group G] [Group H]
    (f : GroupHomomorphism G H) (K : Set G) (L : Set H)
    (hK : IsSubgroup G K) (hL : IsSubgroup H L) :
    IsSubgroup H (f '' K) ∧ IsSubgroup G {a | f a ∈ L} := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · exact ⟨1, hK.1, groupHom_map_one f⟩
    · intro x y hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      exact ⟨a * b, hK.2.1 a b ha hb, f.map_mul a b⟩
    · intro x hx
      rcases hx with ⟨a, ha, rfl⟩
      exact ⟨a⁻¹, hK.2.2 a ha, groupHom_map_inv f a⟩
  · refine ⟨?_, ?_, ?_⟩
    · change f 1 ∈ L
      rw [groupHom_map_one f]
      exact hL.1
    · intro a b ha hb
      change f a ∈ L at ha
      change f b ∈ L at hb
      change f (a * b) ∈ L
      rw [f.map_mul]
      exact hL.2.1 _ _ ha hb
    · intro a ha
      change f a ∈ L at ha
      change f a⁻¹ ∈ L
      rw [groupHom_map_inv]
      exact hL.2.2 _ ha

@[book_ref "co6-thm-kernel-injective"]
theorem hom_injective_iff_kernel_trivial {G H : Type u} [Group G] [Group H]
    (f : GroupHomomorphism G H) : Function.Injective f ↔ homKernel f = {1} := by
  constructor
  · intro hinj
    ext a
    constructor
    · intro ha
      change f a = 1 at ha
      have hEq : f a = f 1 := by rw [ha, groupHom_map_one]
      have h := hinj hEq
      simpa using h
    · intro ha
      have h : a = 1 := by simpa using ha
      subst a
      exact groupHom_map_one f
  · intro hker a b hab
    have hz : a * b⁻¹ ∈ homKernel f := by
      change f (a * b⁻¹) = 1
      rw [f.map_mul, groupHom_map_inv, hab, mul_inv_cancel]
    rw [hker] at hz
    have hmul : a * b⁻¹ = 1 := by simpa using hz
    have h := congrArg (fun x : G => x * b) hmul
    simpa [mul_assoc] using h

/-- A group isomorphism is an equivalence of carriers preserving multiplication. -/
@[book_ref "co6-def-isomorphism"]
structure GroupIsomorphism (G : Type u) (H : Type v) [Group G] [Group H] where
  equiv : G ≃ H
  map_mul : ∀ a b, equiv (a * b) = equiv a * equiv b

def Isomorphic (G : Type u) (H : Type v) [Group G] [Group H] : Prop :=
  Nonempty (GroupIsomorphism G H)

@[book_ref "co6-prop-hom-compose"]
theorem homomorphisms_compose {G H K : Type u} [Group G] [Group H] [Group K]
    (f : GroupHomomorphism G H) (g : GroupHomomorphism H K) :
    (∃ h : GroupHomomorphism G K, ∀ a, h a = g (f a)) ∧
      (∀ f : GroupIsomorphism G H, ∀ g : GroupIsomorphism H K,
        ∃ h : GroupIsomorphism G K, ∀ a, h.equiv a = g.equiv (f.equiv a)) := by
  constructor
  · refine ⟨⟨fun a => g (f a), ?_⟩, fun _ => rfl⟩
    intro a b
    simp only [f.map_mul, g.map_mul]
  · intro f g
    refine ⟨⟨f.equiv.trans g.equiv, ?_⟩, fun _ => rfl⟩
    intro a b
    simp only [Equiv.trans_apply, f.map_mul, g.map_mul]

theorem groupIso_refl (G : Type u) [Group G] : Isomorphic G G :=
  ⟨⟨Equiv.refl G, by intro a b; rfl⟩⟩

def groupIso_symm {G H : Type u} [Group G] [Group H]
    (f : GroupIsomorphism G H) : GroupIsomorphism H G := by
  refine ⟨f.equiv.symm, ?_⟩
  intro x y
  apply f.equiv.injective
  simp only [Equiv.apply_symm_apply, f.map_mul]

def groupIso_trans {G H K : Type u} [Group G] [Group H] [Group K]
    (f : GroupIsomorphism G H) (g : GroupIsomorphism H K) : GroupIsomorphism G K := by
  refine ⟨f.equiv.trans g.equiv, ?_⟩
  intro a b
  simp only [Equiv.trans_apply, f.map_mul, g.map_mul]

@[book_ref "co6-thm-isomorphism-equivalence"]
theorem group_isomorphism_equivalence {G H K : Type u} [Group G] [Group H] [Group K] :
    Isomorphic G G ∧ (Isomorphic G H → Isomorphic H G) ∧
      ((Isomorphic G H ∧ Isomorphic H K) → Isomorphic G K) := by
  refine ⟨groupIso_refl G, ?_, ?_⟩
  · rintro ⟨f⟩
    exact ⟨groupIso_symm f⟩
  · rintro ⟨⟨f⟩, ⟨g⟩⟩
    exact ⟨groupIso_trans f g⟩

/-- Group expressions are built from variables, the identity, products, and inverses. -/
@[book_ref "co6-def-group-expression"]
inductive GroupExpression (Var : Type u) where
  | var : Var → GroupExpression Var
  | identity : GroupExpression Var
  | multiply : GroupExpression Var → GroupExpression Var → GroupExpression Var
  | inverse : GroupExpression Var → GroupExpression Var
deriving DecidableEq

def GroupExpression.eval {Var : Type u} {G : Type v} [Group G]
    (ρ : Var → G) : GroupExpression Var → G
  | .var x => ρ x
  | .identity => 1
  | .multiply a b => eval ρ a * eval ρ b
  | .inverse a => (eval ρ a)⁻¹

theorem groupIso_preserves_eval {Var : Type u} {G : Type v} {H : Type w}
    [Group G] [Group H] (f : GroupIsomorphism G H) (ρ : Var → G)
    (t : GroupExpression Var) :
    f.equiv (GroupExpression.eval ρ t) = GroupExpression.eval (f.equiv ∘ ρ) t := by
  induction t with
  | var x => rfl
  | identity =>
    have h := groupHom_map_one (⟨f.equiv, f.map_mul⟩ : GroupHomomorphism G H)
    simpa [GroupExpression.eval] using h
  | multiply a b iha ihb =>
    simp only [GroupExpression.eval, f.map_mul, iha, ihb]
  | inverse a ih =>
    have hinv := groupHom_map_inv (⟨f.equiv, f.map_mul⟩ : GroupHomomorphism G H)
      (GroupExpression.eval ρ a)
    simpa [GroupExpression.eval, ih] using hinv

@[book_ref "co6-thm-isomorphism-invariance"]
theorem isomorphism_preserves_group_equations {Var : Type u} {G : Type v} {H : Type w}
    [Group G] [Group H] (f : GroupIsomorphism G H) (s t : GroupExpression Var) :
    (∀ ρ : Var → G, GroupExpression.eval ρ s = GroupExpression.eval ρ t) ↔
    (∀ σ : Var → H, GroupExpression.eval σ s = GroupExpression.eval σ t) := by
  constructor
  · intro h σ
    let ρ : Var → G := fun x => f.equiv.symm (σ x)
    have hst := h ρ
    have hs := groupIso_preserves_eval f ρ s
    have ht := groupIso_preserves_eval f ρ t
    have h' : f.equiv (GroupExpression.eval ρ s) = f.equiv (GroupExpression.eval ρ t) :=
      congrArg f.equiv hst
    rw [hs, ht] at h'
    have hρ : f.equiv ∘ ρ = σ := by
      funext x
      simp [ρ]
    rw [hρ] at h'
    exact h'
  · intro h ρ
    let σ : Var → H := f.equiv ∘ ρ
    have hst := h σ
    have hs := groupIso_preserves_eval f ρ s
    have ht := groupIso_preserves_eval f ρ t
    apply f.equiv.injective
    calc
      f.equiv (GroupExpression.eval ρ s) = GroupExpression.eval (f.equiv ∘ ρ) s := hs
      _ = GroupExpression.eval σ s := by rfl
      _ = GroupExpression.eval σ t := hst
      _ = GroupExpression.eval (f.equiv ∘ ρ) t := by rfl
      _ = f.equiv (GroupExpression.eval ρ t) := ht.symm
/-- Positive even naturals are closed under addition, which remains associative. -/
@[book_ref "co6-ex-no-identity"]
theorem positive_even_addition_is_associative_and_closed :
    (∀ a b : ℕ, 0 < a → Even a → 0 < b → Even b → 0 < a + b ∧ Even (a + b)) ∧
      ∀ a b c : ℕ, (a + b) + c = a + (b + c) := by
  constructor
  · intro a b ha hea hb heb
    exact ⟨by omega, hea.add heb⟩
  · intro a b c
    exact Nat.add_assoc a b c

/-- Twice an integer is additive; the zero map on the multiplicative integer monoid preserves products but not one. -/
theorem doubling_and_zero_map_examples :
    (∀ a b : ℤ, 2 * (a + b) = 2 * a + 2 * b) ∧
      (∀ a b : ℤ, (fun _ : ℤ => 0) (a * b) = (fun _ : ℤ => 0) a * (fun _ : ℤ => 0) b) ∧
      (fun _ : ℤ => 0) 1 ≠ 1 := by
  constructor
  · intro a b
    ring
  constructor
  · intro a b
    simp
  · norm_num

/-- The maximum operation on three elements is represented by its complete finite table. -/
def maxOperationTable3 : OperationTable (Fin 3) := ⟨fun a b => max a b⟩

/-- The table entries of maximum on `{0,1,2}`, row by row. -/
def maxOperationTable3Values : List (List ℕ) := [[0, 1, 2], [1, 1, 2], [2, 2, 2]]

@[book_ref "co6-exer-max-table"]
theorem max_table_rows_match_operation :
    maxOperationTable3Values = List.ofFn (fun i : Fin 3 =>
      List.ofFn (fun j : Fin 3 => (maxOperationTable3.value i j).val)) := by
  decide

@[book_ref "co6-exer-max-table"]
theorem max_operation_on_three_laws :
    OpAssociative (fun a b : Fin 3 => max a b) ∧
      OpCommutative (fun a b : Fin 3 => max a b) ∧
      OpIdempotent (fun a b : Fin 3 => max a b) ∧
      OpIdentity (fun a b : Fin 3 => max a b) 0 := by
  constructor
  · intro a b c
    exact max_assoc a b c
  constructor
  · intro a b
    exact max_comm a b
  constructor
  · intro a
    exact max_self a
  · intro a
    constructor <;> simp

@[book_ref "co6-ex-no-inverse", book_ref "co6-exer-integers-units"]
theorem integer_units_are_one_or_neg_one (z : ℤ) : IsUnit z ↔ z = 1 ∨ z = -1 := by
  exact Int.isUnit_iff

@[book_ref "co6-exer-two-sided-inverse"]
theorem left_and_right_inverse_equal {M : Type u} [Monoid M] {a b c : M}
    (hb : b * a = 1) (hc : a * c = 1) : b = c := by
  calc
    b = b * 1 := by simp
    _ = b * (a * c) := by rw [hc]
    _ = (b * a) * c := by rw [mul_assoc]
    _ = 1 * c := by rw [hb]
    _ = c := by simp

/-- The set of even integers, specified as all integer multiples of two. -/
def evenIntegerSet : Set ℤ := {z | ∃ k : ℤ, z = 2 * k}

def IsAddSubgroup (H : Set ℤ) : Prop :=
  0 ∈ H ∧ (∀ a b, a ∈ H → b ∈ H → a + b ∈ H) ∧ ∀ a, a ∈ H → -a ∈ H

@[book_ref "co6-exer-even-subgroup"]
theorem even_integers_form_additive_subgroup : IsAddSubgroup evenIntegerSet := by
  constructor
  · exact ⟨0, by ring⟩
  constructor
  · intro a b ha hb
    rcases ha with ⟨m, rfl⟩
    rcases hb with ⟨n, rfl⟩
    exact ⟨m + n, by ring⟩
  · intro a ha
    rcases ha with ⟨m, rfl⟩
    exact ⟨-m, by ring⟩

@[book_ref "co6-exer-endomorphism-units"]
theorem endomorphism_units_are_bijections {X : Type u} (f : X → X) :
    IsCompositionUnit f ↔ Function.Bijective f := composition_units_iff_bijective f

/-- Inverse defines the standard isomorphism from a group to its opposite. -/
def inverseToOpposite (G : Type u) [Group G] : G → Gᵐᵒᵖ := fun a => MulOpposite.op a⁻¹

theorem inverseToOpposite_bijective (G : Type u) [Group G] :
    Function.Bijective (inverseToOpposite G) := by
  constructor
  · intro a b h
    have hu := congrArg MulOpposite.unop h
    exact inv_injective hu
  · intro x
    refine ⟨(MulOpposite.unop x)⁻¹, ?_⟩
    simp [inverseToOpposite]

@[book_ref "co6-exer-opposite-isomorphism"]
theorem inverse_is_group_isomorphism_to_opposite (G : Type u) [Group G] :
    ∃ f : GroupIsomorphism G Gᵐᵒᵖ, ∀ a, f.equiv a = inverseToOpposite G a := by
  let e : G ≃ Gᵐᵒᵖ := Equiv.ofBijective (inverseToOpposite G) (inverseToOpposite_bijective G)
  refine ⟨⟨e, ?_⟩, fun _ => rfl⟩
  intro a b
  change MulOpposite.op ((a * b)⁻¹) = MulOpposite.op (b⁻¹ * a⁻¹)
  rw [mul_inv_rev]

/-- Reduction to the canonical quotient group `ZMod n`. -/
def reductionMap (n : ℕ) : ℤ → ZMod n := fun z => z

theorem reductionMap_surjective (n : ℕ) : Function.Surjective (reductionMap n) := by
  intro x
  exact ZMod.intCast_surjective x

theorem reductionMap_kernel_iff (n : ℕ) (z : ℤ) :
    reductionMap n z = 0 ↔ ∃ k : ℤ, z = (n : ℤ) * k := by
  change (z : ZMod n) = 0 ↔ ∃ k : ℤ, z = (n : ℤ) * k
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, hk⟩

@[book_ref "co6-exer-reduction-kernel"]
theorem reduction_modulo_n_facts (n : ℕ) (hn : 1 < n) :
    Function.Surjective (reductionMap n) ∧
      (∀ z : ℤ, reductionMap n z = 0 ↔ ∃ k : ℤ, z = (n : ℤ) * k) ∧
      (∀ a b : ℤ, reductionMap n (a + b) = reductionMap n a + reductionMap n b) ∧
      ¬ Function.Injective (reductionMap n) := by
  refine ⟨reductionMap_surjective n, reductionMap_kernel_iff n, ?_, ?_⟩
  · intro a b
    simp [reductionMap]
  · intro hinj
    have hqn : reductionMap n n = 0 := (reductionMap_kernel_iff n n).2 ⟨1, by ring⟩
    have hq : reductionMap n 0 = reductionMap n n := by
      calc
        reductionMap n 0 = 0 := by simp [reductionMap]
        _ = reductionMap n n := hqn.symm
    have h : (0 : ℤ) = n := hinj hq
    have hnInt : (n : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (by omega : 0 < n))
    exact hnInt.symm h

/-- The even integers as a subtype, with its inherited additive structure. -/
def EvenInteger := {z : ℤ // z ∈ evenIntegerSet}

def doubleToEven (z : ℤ) : EvenInteger := ⟨2 * z, ⟨z, rfl⟩⟩

theorem doubleToEven_bijective : Function.Bijective doubleToEven := by
  constructor
  · intro a b h
    have hv := congrArg Subtype.val h
    dsimp [doubleToEven] at hv
    omega
  · intro y
    have hy := y.property
    change ∃ k : ℤ, y.val = 2 * k at hy
    obtain ⟨k, hk⟩ := hy
    refine ⟨k, ?_⟩
    apply Subtype.ext
    change 2 * k = y.val
    exact hk.symm

theorem doubleToEven_add (a b : ℤ) :
    (doubleToEven (a + b)).val = (doubleToEven a).val + (doubleToEven b).val := by
  dsimp [doubleToEven]
  ring

theorem doubleMap_not_surjective : ¬ Function.Surjective (fun z : ℤ => 2 * z) := by
  intro h
  obtain ⟨z, hz⟩ := h 1
  change 2 * z = 1 at hz
  omega

@[book_ref "co6-ex-quotient-doubling"]
theorem quotient_and_doubling_examples (n : ℕ) (hn : 1 < n) :
    (Function.Surjective (reductionMap n) ∧
      (∀ z : ℤ, reductionMap n z = 0 ↔ ∃ k : ℤ, z = (n : ℤ) * k) ∧
      (∀ a b : ℤ, reductionMap n (a + b) = reductionMap n a + reductionMap n b) ∧
      ¬ Function.Injective (reductionMap n)) ∧ Function.Bijective doubleToEven ∧
      (∀ a b : ℤ, (doubleToEven (a + b)).val = (doubleToEven a).val + (doubleToEven b).val) ∧
      ¬ Function.Surjective (fun z : ℤ => 2 * z) := by
  exact ⟨reduction_modulo_n_facts n hn, doubleToEven_bijective, doubleToEven_add, doubleMap_not_surjective⟩

theorem every_integer_additive_subgroup_is_zmultiples (H : AddSubgroup ℤ) :
    ∃ d : ℤ, H = AddSubgroup.zmultiples d := by
  classical
  let S : Submodule ℤ ℤ := H.toIntSubmodule
  let d : ℤ := Submodule.IsPrincipal.generator S
  refine ⟨d, ?_⟩
  ext z
  change z ∈ S ↔ z ∈ AddSubgroup.zmultiples d
  rw [Submodule.IsPrincipal.mem_iff_eq_smul_generator, Int.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simpa [d, S, smul_eq_mul, mul_comm] using hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simpa [d, S, smul_eq_mul, mul_comm] using hk

@[book_ref "co6-thm-subgroups-of-integers"]
theorem subgroups_of_integers : ∀ H : AddSubgroup ℤ,
    H = ⊥ ∨ ∃ d : ℕ, 0 < d ∧ H = AddSubgroup.zmultiples (d : ℤ) ∧
      ∀ e : ℕ, 0 < e → H = AddSubgroup.zmultiples (e : ℤ) → e = d := by
  intro H
  obtain ⟨g, hg⟩ := every_integer_additive_subgroup_is_zmultiples H
  by_cases hbot : H = ⊥
  · exact Or.inl hbot
  · right
    have hg0 : g ≠ 0 := by
      intro hg0
      apply hbot
      rw [hg, hg0]
      simp
    refine ⟨g.natAbs, Int.natAbs_pos.mpr hg0, ?_, ?_⟩
    · calc
        H = AddSubgroup.zmultiples g := hg
        _ = AddSubgroup.zmultiples (g.natAbs : ℤ) := (Int.zmultiples_natAbs g).symm
    · intro e he hE
      have hle1 : AddSubgroup.zmultiples (g.natAbs : ℤ) ≤ AddSubgroup.zmultiples (e : ℤ) := by
        rw [← (show H = AddSubgroup.zmultiples (g.natAbs : ℤ) from by
          calc H = AddSubgroup.zmultiples g := hg
               _ = AddSubgroup.zmultiples (g.natAbs : ℤ) := (Int.zmultiples_natAbs g).symm), hE]
      have hle2 : AddSubgroup.zmultiples (e : ℤ) ≤ AddSubgroup.zmultiples (g.natAbs : ℤ) := by
        rw [← hE, hg, Int.zmultiples_natAbs]
      have hNatDE : g.natAbs ∣ e := by
        have hInt : (g.natAbs : ℤ) ∣ (e : ℤ) := (Int.zmultiples_le_zmultiples_iff.mp hle2)
        exact_mod_cast hInt
      have hNatED : e ∣ g.natAbs := by
        have hInt : (e : ℤ) ∣ (g.natAbs : ℤ) := (Int.zmultiples_le_zmultiples_iff.mp hle1)
        exact_mod_cast hInt
      exact Nat.dvd_antisymm hNatED hNatDE

/-- The real sign map, written as `x / |x|` on nonzero real units. -/
noncomputable def realUnitSign (u : ℝˣ) : ℝ := (u : ℝ) / |(u : ℝ)|

theorem realUnitSign_mul (u v : ℝˣ) : realUnitSign (u * v) = realUnitSign u * realUnitSign v := by
  simp only [realUnitSign, Units.val_mul, abs_mul]
  have hu : |(u : ℝ)| ≠ 0 := abs_ne_zero.mpr (Units.ne_zero u)
  have hv : |(v : ℝ)| ≠ 0 := abs_ne_zero.mpr (Units.ne_zero v)
  field_simp [hu, hv]

theorem realUnitSign_mem_two_signs (u : ℝˣ) : realUnitSign u = 1 ∨ realUnitSign u = -1 := by
  have hu : (u : ℝ) ≠ 0 := Units.ne_zero u
  rcases lt_or_gt_of_ne hu with hneg | hpos
  · right
    simp [realUnitSign, abs_of_neg hneg]
  · left
    simp [realUnitSign, abs_of_pos hpos]

@[book_ref "co6-ex-hom-examples"]
theorem concrete_homomorphism_examples :
    (∀ a b : ℤ, 2 * (a + b) = 2 * a + 2 * b) ∧
      (∀ u : ℝˣ, realUnitSign u = 1 ∨ realUnitSign u = -1) ∧
      (∀ u v : ℝˣ, realUnitSign (u * v) = realUnitSign u * realUnitSign v) ∧
      (∀ a b : ℤ, (fun _ : ℤ => 0) (a * b) = (fun _ : ℤ => 0) a * (fun _ : ℤ => 0) b) ∧
      (fun _ : ℤ => 0) 1 ≠ 1 := by
  constructor
  · intro a b
    ring
  constructor
  · exact realUnitSign_mem_two_signs
  constructor
  · exact realUnitSign_mul
  constructor
  · intro a b
    simp
  · norm_num

def upperShear : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.transvection 0 1 (by decide) 1

def lowerShear : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.transvection 1 0 (by decide) 1

theorem real_two_by_two_general_linear_group_is_noncommutative :
    upperShear * lowerShear ≠ lowerShear * upperShear := by
  intro h
  have hmat : ((upperShear * lowerShear : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      ((lowerShear * upperShear : Matrix.GeneralLinearGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) :=
    congrArg (fun x : Matrix.GeneralLinearGroup (Fin 2) ℝ => (x : Matrix (Fin 2) (Fin 2) ℝ)) h
  have h00 := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℝ => m 0 0) hmat
  norm_num [upperShear, lowerShear, Matrix.GeneralLinearGroup.transvection, Matrix.transvection,
    Matrix.mul_apply, Matrix.single] at h00

def SquareAdjacent (a b : Fin 4) : Prop :=
  b.val = (a.val + 1) % 4 ∨ a.val = (b.val + 1) % 4

def IsSquareSymmetry (p : Equiv.Perm (Fin 4)) : Prop :=
  ∀ a b, SquareAdjacent a b ↔ SquareAdjacent (p a) (p b)

def squareSymmetries : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {p | IsSquareSymmetry p}
  one_mem' := by
    intro a b
    simp
  mul_mem' := by
    intro p q hp hq a b
    change SquareAdjacent a b ↔ SquareAdjacent ((p * q) a) ((p * q) b)
    simpa [Equiv.Perm.mul_apply] using (hq a b).trans (hp (q a) (q b))
  inv_mem' := by
    intro p hp a b
    change SquareAdjacent a b ↔ SquareAdjacent (p⁻¹ a) (p⁻¹ b)
    have h := hp (p⁻¹ a) (p⁻¹ b)
    simpa using h.symm

@[book_ref "co6-ex-many-groups"]
theorem diverse_concrete_groups :
    (∀ X : Type u, Nonempty (Group (Equiv.Perm X))) ∧
      Nonempty (Group (Matrix.GeneralLinearGroup (Fin 2) ℝ)) ∧
      (∀ n : ℕ, Nonempty (AddCommGroup (ZMod n))) ∧ Nonempty (Group squareSymmetries) ∧
      upperShear * lowerShear ≠ lowerShear * upperShear := by
  constructor
  · intro X
    exact ⟨inferInstance⟩
  constructor
  · exact ⟨inferInstance⟩
  constructor
  · intro n
    exact ⟨inferInstance⟩
  constructor
  · exact ⟨inferInstance⟩
  · exact real_two_by_two_general_linear_group_is_noncommutative

@[book_ref "co6-ex-nonassoc"]
theorem subtraction_on_integers_is_not_associative_and_has_no_left_identity :
    ((1 - 2 : ℤ) - 3 ≠ 1 - (2 - 3 : ℤ)) ∧
      (∀ a : ℤ, a - 0 = a) ∧ ¬ ∃ e : ℤ, ∀ a : ℤ, e - a = a := by
  constructor
  · norm_num
  constructor
  · intro a
    ring
  · rintro ⟨e, he⟩
    have h0 : e = 0 := by simpa using he 0
    have h1 := he 1
    rw [h0] at h1
    norm_num at h1

end Foundations.OperationsAndStructures

module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.NatTrans
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib
public meta import WebMeta


/-
Copyright: Part II notes.
-/

@[expose]
public section

/-!
# Functors and natural transformations

The categorical definitions of functor, natural transformation and natural
isomorphism are not themselves provable statements. What a proof assistant can
check are the *laws* those definitions require, and the computations that the
notes carry out by hand. This module checks exactly those, and nothing more:

* the identity and associativity laws for composition of functors;
* an explicit endofunctor `X ↦ X × Bool` of `Type u`, with its functor laws;
* a natural transformation `𝟭 (Type u) ⟶ prodBool` whose naturality square is
  checked both as an equation of morphisms and at the level of elements;
* its companion `prodBool ⟶ 𝟭 (Type u)`;
* that vertical composition of natural transformations is componentwise.

No statement here asserts that any of these functors is an equivalence, an
adjunction, or has any property beyond the one displayed.
-/

namespace Categories.Functors

open _root_.CategoryTheory

universe u v

section FunctorLaws

variable {C : Type u} [Category.{v} C]
variable {D : Type u} [Category.{v} D]
variable {E : Type u} [Category.{v} E]
variable {F₀ : Type u} [Category.{v} F₀]

/-- The identity functor is a left identity for composition of functors. -/
theorem functor_id_comp (F : C ⥤ D) : 𝟭 C ⋙ F = F :=
  Functor.id_comp F

/-- The identity functor is a right identity for composition of functors. -/
theorem functor_comp_id (F : C ⥤ D) : F ⋙ 𝟭 D = F :=
  Functor.comp_id F

/-- Composition of functors is associative. -/
theorem functor_comp_assoc (F : C ⥤ D) (G : D ⥤ E) (H : E ⥤ F₀) :
    (F ⋙ G) ⋙ H = F ⋙ G ⋙ H :=
  Functor.assoc F G H

end FunctorLaws

section EndofunctorsOfType

-- BEGIN: co2-functors

/-- The endofunctor `X ↦ X × Bool` of `Type u`: it applies a map to the first
coordinate and leaves the second coordinate alone. -/
def prodBool : Type u ⥤ Type u where
  obj X := X × Bool
  map {X Y} f := TypeCat.ofHom fun p : X × Bool => (f p.1, p.2)
  map_id X := by
    ext p <;> simp
  map_comp f g := by
    ext p <;> simp

/-- The identity functor is neutral for composition, here checked on `prodBool`. -/
theorem prodBool_identity_laws :
    (𝟭 (Type u) ⋙ prodBool = prodBool) ∧ (prodBool ⋙ 𝟭 (Type u) = prodBool) :=
  ⟨Functor.id_comp prodBool, Functor.comp_id prodBool⟩

/-- `x ↦ (x, true)` is natural: a natural transformation from the identity
functor of `Type u` to `prodBool`. The naturality square is the equation
`prodBool.map f (η_X x) = η_Y (f x)` proved below. -/
def unitBool : 𝟭 (Type u) ⟶ prodBool where
  app X := TypeCat.ofHom fun x : X => (x, true)
  naturality X Y f := by
    ext x
    -- Both sides are the function `x ↦ (f x, true)`.
    change (fun y : Y => (y, true)) (f x) =
      (fun p : X × Bool => (f p.1, p.2)) (x, true)
    rfl

/-- The first projection `(x, b) ↦ x` is natural: a natural transformation from
`prodBool` back to the identity functor. -/
def counitBool : prodBool ⟶ 𝟭 (Type u) where
  app X := TypeCat.ofHom fun p : X × Bool => p.1
  naturality X Y f := by
    ext p
    change (fun q : Y × Bool => q.1) (f p.1, p.2) = f p.1
    rfl

/-- The naturality square of `unitBool`, written at a point. This is the
equation displayed in the notes: applying the functor after the component
equals applying the component after the morphism. -/
theorem unitBool_naturality {X Y : Type u} (f : X ⟶ Y) (x : X) :
    (prodBool.map f) ((unitBool.app X) x) = (unitBool.app Y) (f x) := by
  change (fun p : X × Bool => (f p.1, p.2)) (x, true) =
    (fun y : Y => (y, true)) (f x)
  rfl

/-- Vertical composition of natural transformations is componentwise: the
composite `unitBool ≫ counitBool` is the identity natural transformation on the
identity functor. -/
theorem unitBool_comp_counitBool : unitBool ≫ counitBool = 𝟙 (𝟭 (Type u)) := by
  ext X x
  change (fun q : X × Bool => q.1) ((fun y : X => (y, true)) x) = x
  rfl

-- END: co2-functors

end EndofunctorsOfType

end Categories.Functors



@[expose] public section

namespace Categories.Functors

open CategoryTheory

universe u₁ u₂ v₁ v₂ v₃

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

/-- The textbook's covariant functors are Mathlib's structure-preserving functors. -/
@[book_ref "co2-def-functor"]
abbrev CovariantFunctor := C ⥤ D

/-- A functor preserves identities and composition, as strict equations. -/
@[book_ref "co2-def-functor", book_ref "co2-exer-functor-laws"]
theorem functor_laws (F : C ⥤ D) :
    (∀ X, F.map (𝟙 X) = 𝟙 (F.obj X)) ∧
      (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
        F.map (f ≫ g) = F.map f ≫ F.map g) := by
  constructor
  · intro X
    exact F.map_id X
  · intro X Y Z f g
    exact F.map_comp f g

/-- Applying a functor to an isomorphism gives the isomorphism with the mapped inverse. -/
@[book_ref "co2-prop-functor-preserves-iso"]
def mapIsoWithInverse (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.obj X ≅ F.obj Y :=
  F.mapIso i

/-- A contravariant functor is a covariant functor out of the opposite category. -/
@[book_ref "co2-def-contravariant-functor"]
abbrev ContravariantFunctor := Cᵒᵖ ⥤ D

/-- Composition of functors acts by the Mathlib composite `F ⋙ G`. -/
@[book_ref "co2-def-functor-composition"]
abbrev composeFunctors {E : Type u₁} [Category.{v₃} E] (F : C ⥤ D) (G : D ⥤ E) : C ⥤ E :=
  F ⋙ G

/-- The three properties defining an equivalence in the textbook: full, faithful, and essentially surjective. -/
@[book_ref "co2-def-ffes"]
def IsFFES (F : C ⥤ D) : Prop := F.Faithful ∧ F.Full ∧ F.EssSurj

/-- A fully faithful functor reflects isomorphisms. -/
@[book_ref "co2-prop-ff-reflects-iso"]
theorem fullyFaithful_reflects_isIso (F : C ⥤ D) [F.Full] [F.Faithful]
    {X Y : C} (f : X ⟶ Y) [IsIso (F.map f)] : IsIso f :=
  CategoryTheory.isIso_of_fully_faithful F f

/-- The functor category has functors as objects and natural transformations as morphisms. -/
@[book_ref "co2-def-functor-category"]
abbrev FunctorCategory := C ⥤ D

/-- Natural transformations are morphisms in the functor category. -/
@[book_ref "co2-def-natural-transformation"]
abbrev NaturalTransformation (F G : C ⥤ D) := F ⟶ G

/-- Naturality is the commutativity equation for each morphism of the domain. -/
@[book_ref "co2-def-natural-transformation"]
theorem naturality_equation {F G : C ⥤ D} (η : F ⟶ G) {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ η.app Y = η.app X ≫ G.map f :=
  η.naturality f

/-- Natural isomorphisms are isomorphisms in the functor category. -/
@[book_ref "co2-def-natural-isomorphism"]
abbrev NaturalIsomorphism (F G : C ⥤ D) := F ≅ G

/-- A natural transformation is invertible exactly when each component is. -/
@[book_ref "co2-prop-natural-iso-components"]
theorem naturalTransformation_isIso_iff_components {F G : C ⥤ D} (η : F ⟶ G) :
    IsIso η ↔ ∀ X, IsIso (η.app X) :=
  NatTrans.isIso_iff_isIso_app η

/-- The pointwise inverses satisfy the naturality square. -/
@[book_ref "co2-prop-natural-iso-components"]
theorem inverse_components_natural {F G : C ⥤ D} (η : F ⟶ G) {X Y : C}
    (f : X ⟶ Y) [IsIso (η.app X)] [IsIso (η.app Y)] :
    G.map f ≫ inv (η.app Y) = inv (η.app X) ≫ F.map f :=
  (NatTrans.naturality_inv η f).symm

/-- The textbook equivalence notion asks only for quasi-inverse functors and unit/counit isomorphisms. -/
@[book_ref "co2-def-equivalence"]
def HasQuasiInverse (F : C ⥤ D) : Prop :=
  ∃ G : D ⥤ C, Nonempty (𝟭 C ≅ F ⋙ G) ∧ Nonempty (G ⋙ F ≅ 𝟭 D)

@[book_ref "co2-thm-equivalence-characterization"]
theorem quasiInverse_iff_ffes (F : C ⥤ D) : HasQuasiInverse F ↔ IsFFES F := by
  constructor
  · rintro ⟨G, ⟨η⟩, ⟨ε⟩⟩
    let e : C ≌ D := CategoryTheory.Equivalence.mk F G η ε
    have hEquiv : F.IsEquivalence := CategoryTheory.Equivalence.isEquivalence_functor e
    exact ⟨hEquiv.faithful, hEquiv.full, hEquiv.essSurj⟩
  · rintro ⟨hFaithful, hFull, hEssSurj⟩
    have hEquiv : F.IsEquivalence := ⟨hFaithful, hFull, hEssSurj⟩
    let e : C ≌ D := @Functor.asEquivalence C _ D _ F hEquiv
    exact ⟨e.inverse, ⟨e.unitIso⟩, ⟨e.counitIso⟩⟩

/-- An equivalence that is bijective on objects is an isomorphism of categories. -/
@[book_ref "co2-prop-equivalence-bijective", book_ref "co2-exer-strictness"]
theorem equivalence_bijective_obj_isIso (e : C ≌ D)
    (hObj : Function.Bijective e.functor.obj) : e.functor.IsIso := by
  have hEquiv : e.functor.IsEquivalence := CategoryTheory.Equivalence.isEquivalence_functor e
  exact ⟨hEquiv.faithful, hEquiv.full, hObj⟩

/-- A strict isomorphism of categories is an equivalence. -/
@[book_ref "co2-exer-strictness"]
theorem categoryIsomorphism_isEquivalence (F : C ⥤ D) [F.IsIso] : F.IsEquivalence := by
  infer_instance

/-- The covariant representable functor `Hom(A, -)`. -/
@[book_ref "co2-ex-hom-functors"]
def covariantHomFunctor (A : C) : C ⥤ Type v₁ :=
  CategoryTheory.coyoneda.obj (Opposite.op A)

/-- The contravariant representable functor `Hom(-, B)`. -/
@[book_ref "co2-ex-hom-functors"]
def contravariantHomFunctor (B : C) : Cᵒᵖ ⥤ Type v₁ :=
  CategoryTheory.yoneda.obj B

/-- Forgetful functor from groups to their underlying types. -/
@[book_ref "co2-ex-forgetful"]
abbrev groupForgetful : GrpCat.{u₁} ⥤ Type u₁ :=
  CategoryTheory.forget GrpCat

/-- Forgetful functor from monoids to their underlying types. -/
@[book_ref "co2-ex-forgetful", book_ref "co2-exer-functor-laws"]
abbrev monoidForgetful : MonCat.{u₁} ⥤ Type u₁ :=
  CategoryTheory.forget MonCat

/-- The direct-image powerset endofunctor of types. -/
@[book_ref "co2-ex-powerset-functors", book_ref "co2-exer-functor-laws"]
def powersetDirect : Type ⥤ Type where
  obj X := Set X
  map f := TypeCat.ofHom fun S => Set.image (fun x => f x) S
  map_id X := by ext S x; simp
  map_comp f g := by ext S z; simp

/-- The inverse-image powerset functor on the opposite category of types. -/
@[book_ref "co2-ex-powerset-functors", book_ref "co2-exer-functor-laws"]
def powersetInverse : Typeᵒᵖ ⥤ Type where
  obj X := Set X.unop
  map f := TypeCat.ofHom fun S => Set.preimage (fun x => f.unop x) S
  map_id X := by ext S x; simp
  map_comp f g := by ext S x; simp

/-- The covariant hom functor represented by the two-element set. -/
def homFromBool : Type ⥤ Type :=
  CategoryTheory.coyoneda.obj (Opposite.op Bool)

/-- The direct-image powerset functor is not represented by `Hom(Bool, -)`: at the empty set their values have different inhabitation. -/
@[book_ref "co2-ex-powerset-functors", book_ref "co2-exer-hom-powerset"]
theorem powersetDirect_not_iso_homFromBool :
    ¬ Nonempty (powersetDirect ≅ homFromBool) := by
  rintro ⟨e⟩
  let h : Bool ⟶ PEmpty := (e.hom.app PEmpty) (∅ : Set PEmpty)
  nomatch (ConcreteCategory.hom h) true

/-- Characteristic functions identify subsets with maps into the two-element set. -/
noncomputable def characteristicEquiv (X : Type) : (X ⟶ Bool) ≃ Set X := by
  classical
  refine ⟨fun f => {x | f x = true}, fun S => TypeCat.ofHom (fun x => if x ∈ S then true else false), ?_, ?_⟩
  · intro f
    ext x
    cases hfx : f x <;> simp [hfx]
  · intro S
    ext x
    by_cases hx : x ∈ S <;> simp [hx]

/-- The inverse-image powerset functor is naturally isomorphic to `Hom(-, Bool)`. -/
@[book_ref "co2-ex-powerset-functors", book_ref "co2-exer-hom-powerset"]
noncomputable def homToBoolIsoPowerset :
    CategoryTheory.yoneda.obj Bool ≅ powersetInverse :=
  NatIso.ofComponents
    (fun X => (characteristicEquiv X.unop).toIso)
    (by
      intro X Y f
      ext g
      apply Set.ext
      intro y
      simp [characteristicEquiv, powersetInverse, CategoryTheory.yoneda]
)

/-- The co-Yoneda lemma: natural transformations out of `Hom(A, -)` correspond to elements at `A`. -/
@[book_ref "co2-exer-hom-powerset"]
def coYonedaElements {F : C ⥤ Type v₁} (A : C) :
    (covariantHomFunctor A ⟶ F) ≃ F.obj A :=
  by simpa [covariantHomFunctor] using (CategoryTheory.coyonedaEquiv (X := A) (F := F))

/-- Vertical composition of natural transformations is componentwise. -/
@[book_ref "co2-def-functor-category"]
theorem verticalComposition_app {F G H : C ⥤ D} (η : F ⟶ G) (θ : G ⟶ H) (X : C) :
    (η ≫ θ).app X = η.app X ≫ θ.app X :=
  rfl

/-- The list endofunctor acts entrywise on functions. -/
def listFunctor : Type ⥤ Type where
  obj X := List X
  map {X Y} f := TypeCat.ofHom fun xs => List.map (f : X → Y) xs
  map_id X := by ext xs; simp
  map_comp f g := by ext xs; simp

/-- Reversal is a natural endomorphism of the list functor. -/
@[book_ref "co2-ex-list-reverse"]
def listReverse : listFunctor ⟶ listFunctor where
  app X := TypeCat.ofHom fun xs => List.reverse xs
  naturality {X Y} f := by
    ext xs
    change List X at xs
    change List.reverse (List.map (f : X → Y) xs) = List.map (f : X → Y) (List.reverse xs)
    rw [← List.map_reverse]

/-- A natural transformation from lists to the identity would map the empty list over `PEmpty` into `PEmpty`, which is impossible. -/
@[book_ref "co2-ex-list-reverse", book_ref "co2-exer-list-naturality"]
theorem noNaturalTransformationListToIdentity :
    ¬ Nonempty (listFunctor ⟶ 𝟭 Type) := by
  rintro ⟨η⟩
  nomatch η.app PEmpty []

/-- The constant functor at the natural numbers. -/
def constantNat : Type ⥤ Type where
  obj _ := ℕ
  map _ := TypeCat.ofHom id
  map_id _ := rfl
  map_comp _ _ := rfl

/-- List length is natural as a transformation to the constant natural-number functor. -/
@[book_ref "co2-exer-list-naturality"]
def listLength : listFunctor ⟶ constantNat where
  app _ := TypeCat.ofHom fun xs => List.length xs
  naturality {X Y} f := by
    ext xs
    change List X at xs
    change List.length (List.map (f : X → Y) xs) = List.length xs
    rw [List.length_map]

/-- The option endofunctor maps entries using `Option.map`. -/
def optionFunctor : Type ⥤ Type where
  obj X := Option X
  map f := TypeCat.ofHom (Option.map fun x => f x)
  map_id X := by
    ext x
    cases x <;> rfl
  map_comp f g := by
    ext x
    cases x <;> rfl

/-- `head?` is natural from lists to options. -/
@[book_ref "co2-exer-list-naturality"]
def listHead : listFunctor ⟶ optionFunctor where
  app _ := TypeCat.ofHom fun xs => List.head? xs
  naturality {X Y} f := by
    ext xs
    change List.head? (List.map (f : X → Y) xs) = Option.map (f : X → Y) (List.head? xs)
    cases xs <;> rfl

/-- A functor preserves a retraction equation. -/
@[book_ref "co2-exer-functor-laws"]
theorem functor_preserves_retractions (F : C ⥤ D) {X Y : C}
    (r : Y ⟶ X) (s : X ⟶ Y) (h : s ≫ r = 𝟙 X) :
    F.map s ≫ F.map r = 𝟙 (F.obj X) := by
  rw [← F.map_comp s r, h, F.map_id]

/-- A constant functor to a singleton type, which is not faithful. -/
def collapseToUnit : Type ⥤ Type where
  obj _ := PUnit
  map _ := 𝟙 PUnit
  map_id _ := by simp
  map_comp _ _ := by simp

/-- The constant functor to a singleton is not faithful because distinct endomorphisms of `Bool` have the same image. -/
@[book_ref "co2-exer-functor-laws"]
theorem collapseToUnit_not_faithful : ¬ collapseToUnit.Faithful := by
  intro hFaithful
  have hmap :
      collapseToUnit.map (TypeCat.ofHom id : Bool ⟶ Bool) =
        collapseToUnit.map (TypeCat.ofHom Bool.not) := by
    rfl
  have hEq := hFaithful.map_injective hmap
  have hne : (TypeCat.ofHom id : Bool ⟶ Bool) ≠ TypeCat.ofHom Bool.not := by
    intro h
    have htrue := congrArg (fun f : Bool ⟶ Bool => f true) h
    cases htrue
  exact hne hEq

/-- The functor from the one-object discrete category selecting `Bool`. -/
def discreteBool : Discrete PUnit ⥤ Type where
  obj _ := Bool
  map _ := 𝟙 Bool
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion of a discrete one-object category at `Bool` is not full. -/
@[book_ref "co2-exer-functor-laws"]
theorem discreteBool_not_full : ¬ discreteBool.Full := by
  intro hFull
  let obj : Discrete PUnit := Discrete.mk PUnit.unit
  rcases hFull.map_surjective (X := obj) (Y := obj) (TypeCat.ofHom Bool.not) with ⟨f, hf⟩
  have hNotId : (TypeCat.ofHom Bool.not : Bool ⟶ Bool) ≠ 𝟙 Bool := by
    intro h
    have htrue := congrArg (fun g : Bool ⟶ Bool => g true) h
    cases htrue
  have hmap : discreteBool.map f = 𝟙 Bool := rfl
  exact hNotId (hf.symm.trans hmap)

end Categories.Functors

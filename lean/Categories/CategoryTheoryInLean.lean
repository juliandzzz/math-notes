module

public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib
public meta import WebMeta
public import Categories.CategoryBasics
public import Categories.Functors
public import Categories.Yoneda
public import Categories.Limits


/-
Copyright: Part II notes.
-/

@[expose]
public section

/-!
# Category theory in Lean: worked examples

The checked content of the unit *Category Theory in Lean*. Every displayed region
of the textbook is a region of this file, so each claim the prose makes about what
Lean accepts is a claim `lake build` has verified.

The category used for the examples is `Type u`, the category of types and
functions. In this mathlib the morphisms of `Type u` are wrapped
(`TypeCat.Hom`), and the abbreviation `↾f` promotes a function to a morphism; the
examples below never need to unfold a morphism, because they are stated in the
language of the category: composition, identities, functors, natural
transformations, cones and the Yoneda equivalence.
-/

namespace Categories.CategoryTheoryInLean

open _root_.CategoryTheory Opposite

universe u

/-! ## The axioms of a category, read in `Type` -/

-- BEGIN: co2-lean-category
/-- The left unit law for the category `Type u`, the field `Category.id_comp`. -/
example {X Y : Type u} (f : X ⟶ Y) : CategoryStruct.id X ≫ f = f := Category.id_comp f

/-- The right unit law for the category `Type u`, the field `Category.comp_id`. -/
example {X Y : Type u} (f : X ⟶ Y) : f ≫ CategoryStruct.id Y = f := Category.comp_id f

/-- Associativity for the category `Type u`, the field `Category.assoc`. -/
example {W X Y Z : Type u} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (f ≫ g) ≫ h = f ≫ (g ≫ h) := Category.assoc f g h

/-- The two inverse laws of an isomorphism in `Type u`. -/
example {X Y : Type u} (e : X ≅ Y) : e.hom ≫ e.inv = CategoryStruct.id X := e.hom_inv_id

example {X Y : Type u} (e : X ≅ Y) : e.inv ≫ e.hom = CategoryStruct.id Y := e.inv_hom_id
-- END: co2-lean-category

/-! ## A functor -/

-- BEGIN: co2-lean-functor
/-- A functor `Functor (Type u) (Type u)` built from mathlib's `uliftFunctor`, applied
twice: on objects it sends `X` to `ULift (ULift X)`. -/
def liftTwice : Functor (Type u) (Type u) :=
  uliftFunctor.{u, u}.comp uliftFunctor.{u, u}

/-- The object map of `liftTwice` on a type `X`. -/
theorem liftTwice_obj (X : Type u) : liftTwice.obj X = ULift.{u} (ULift.{u} X) := rfl

/-- The identity law of `liftTwice`, the field `Functor.map_id`. -/
theorem liftTwice_map_id (X : Type u) :
    liftTwice.map (CategoryStruct.id X) = CategoryStruct.id (liftTwice.obj X) :=
  liftTwice.map_id X

/-- The composition law of `liftTwice`, the field `Functor.map_comp`. -/
theorem liftTwice_map_comp {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) :
    liftTwice.map (f ≫ g) = liftTwice.map f ≫ liftTwice.map g :=
  liftTwice.map_comp f g
-- END: co2-lean-functor

/-! ## Natural transformations and natural isomorphisms -/

-- BEGIN: co2-lean-nat
/-- A natural transformation `uliftFunctor ⟶ Functor.id (Type u)`, read off the natural
isomorphism `uliftFunctorTrivial`. -/
def uliftNatTrans : uliftFunctor.{u, u} ⟶ Functor.id (Type u) :=
  uliftFunctorTrivial.hom

/-- Naturality of `uliftNatTrans`: the naturality square commutes, which Lean
states as an equality of morphisms. -/
theorem uliftNatTrans_naturality {X Y : Type u} (f : X ⟶ Y) :
    uliftFunctor.map f ≫ uliftNatTrans.app Y = uliftNatTrans.app X ≫ (Functor.id (Type u)).map f :=
  uliftNatTrans.naturality f

/-- The same data as a natural isomorphism: an isomorphism in the functor
category, written `F ≅ G`. This is mathlib's `uliftFunctorTrivial`; there is no
type `NatIso` in Lean, only a namespace of constructors such as
`NatIso.ofComponents`. -/
example : uliftFunctor.{u, u} ≅ Functor.id (Type u) := uliftFunctorTrivial
-- END: co2-lean-nat

/-! ## A limit: the universal property of a pullback -/

-- BEGIN: co2-lean-limit
/-- The universal property of the pullback, stated for a concrete thing: for any
two morphisms `A ⟶ C` and `B ⟶ C` in `Type u`, the cone built from the
projections out of `Limits.pullback` is a limit cone. This is the statement of
`Limits.pullbackIsPullback` at that cone. -/
noncomputable example {A B C : Type u} (f : A ⟶ C) (g : B ⟶ C) :
    Limits.IsLimit
      (Limits.PullbackCone.mk (Limits.pullback.fst f g) (Limits.pullback.snd f g)
        Limits.pullback.condition) :=
  Limits.pullbackIsPullback f g

/-- The commutativity of the pullback square, the theorem
`Limits.pullback.condition`. -/
example {A B C : Type u} (f : A ⟶ C) (g : B ⟶ C) :
    Limits.pullback.fst f g ≫ f = Limits.pullback.snd f g ≫ g :=
  Limits.pullback.condition
-- END: co2-lean-limit

/-! ## Adjunctions -/

-- BEGIN: co2-lean-adjunction
/-- The identity adjunction on `Type u`: every category carries an adjunction
``Functor.id C` is left adjoint to itself`, here `Adjunction.id`. -/
example : Adjunction (Functor.id (Type u)) (Functor.id (Type u)) := Adjunction.id

/-- The left triangle identity at the identity adjunction on `Type u`, the
statement of `Adjunction.left_triangle_components`. -/
example (X : Type u) :
    (Functor.id (Type u)).map ((Adjunction.id (C := Type u)).unit.app X) ≫
        (Adjunction.id (C := Type u)).counit.app ((Functor.id (Type u)).obj X) =
      CategoryStruct.id ((Functor.id (Type u)).obj X) :=
  Adjunction.id.left_triangle_components X
-- END: co2-lean-adjunction

/-! ## Yoneda -/

-- BEGIN: co2-lean-yoneda
/-- The Yoneda equivalence, computed in `Type u`: it sends a natural
transformation out of `yoneda.obj X` to its component at `X` applied to the
identity. This is `yonedaEquiv_apply`. -/
example {X : Type u} (η : yoneda.obj X ⟶ yoneda.obj X) :
    yonedaEquiv η = η.app (op X) (CategoryStruct.id X) :=
  yonedaEquiv_apply η

/-- The two directions of the Yoneda equivalence are inverse to each other: this
is the identity `yonedaEquiv (yonedaEquiv.symm x) = x`, the right-inverse half of
the equivalence `yonedaEquiv`. -/
example {X : Type u} (x : (yoneda.obj X).obj (op X)) :
    yonedaEquiv ((yonedaEquiv (F := yoneda.obj X)).symm x) = x :=
  Equiv.apply_symm_apply _ x
-- END: co2-lean-yoneda

/-! ## Worked solutions to the exercises -/

-- BEGIN: co2-lean-ex-comp
/-- Exercise solution: the right unit law, proved from the axiom `Category.comp_id`
and then used to remove an identity in a composite. -/
example {X Y : Type u} (f : X ⟶ Y) : liftTwice.map f ≫ CategoryStruct.id (liftTwice.obj Y) = liftTwice.map f :=
  Category.comp_id _
-- END: co2-lean-ex-comp

-- BEGIN: co2-lean-ex-functor
/-- Exercise solution: the functor law in the form it is used, obtained by
rewriting with `Functor.map_comp` rather than citing it. -/
example {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) :
    liftTwice.map (f ≫ g) = liftTwice.map f ≫ liftTwice.map g := by
  rw [Functor.map_comp]
-- END: co2-lean-ex-functor

-- BEGIN: co2-lean-ex-square
/-- Exercise solution: a commuting square expressed as an equality of morphisms,
and closed by the naturality field of `uliftNatTrans`. -/
example {X Y : Type u} (f : X ⟶ Y) :
    uliftFunctor.map f ≫ uliftNatTrans.app Y = uliftNatTrans.app X ≫ f :=
  uliftNatTrans.naturality f
-- END: co2-lean-ex-square

end Categories.CategoryTheoryInLean



@[expose] public section

namespace Categories.CategoryTheoryInLean

open CategoryTheory
open CategoryTheory.Limits
open Opposite

/-! # The category interface and concrete categories -/

universe u₁ u₂ v₁ v₂

@[book_ref "co2-def-lean-category-axioms"]
theorem categoryAxiomsAsFields {C : Type u₁} [Category.{v₁} C] :
    (∀ {X Y : C} (f : X ⟶ Y), CategoryStruct.id X ≫ f = f) ∧
      (∀ {X Y : C} (f : X ⟶ Y), f ≫ CategoryStruct.id Y = f) ∧
      (∀ {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z),
        (f ≫ g) ≫ h = f ≫ (g ≫ h)) := by
  exact ⟨fun f => Category.id_comp f, fun f => Category.comp_id f, fun f g h => Category.assoc f g h⟩

/-- The wrapped function morphisms in `Type` preserve the prose composition order. -/
@[book_ref "co2-ex-lean-typecat"]
theorem typeCategoryComposition (n : Nat) :
    ((↾(fun k : Nat => k + 1)) ≫ (↾(fun k : Nat => 2 * k))) n = 2 * (n + 1) := rfl

@[book_ref "co2-ex-lean-typecat"]
theorem isomorphismInverseLaw {C : Type u₁} [Category.{v₁} C] {X Y : C} (e : X ≅ Y) :
    e.hom ≫ e.inv = CategoryStruct.id X := e.hom_inv_id

/-! ## Functor laws are fields -/

@[book_ref "co2-def-lean-functor-laws"]
theorem functorLawsAsFields {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) :
    (∀ X, F.map (CategoryStruct.id X) = CategoryStruct.id (F.obj X)) ∧
      (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), F.map (f ≫ g) = F.map f ≫ F.map g) :=
  ⟨F.map_id, fun f g => F.map_comp f g⟩

universe u


@[book_ref "co2-ex-lean-functor-projection"]
theorem liftTwiceMapCompProjected {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) :
    liftTwice.map (f ≫ g) = liftTwice.map f ≫ liftTwice.map g := liftTwice.map_comp f g

@[book_ref "co2-ex-lean-functor-projection"]
theorem liftTwiceMapCompField {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) :
    liftTwice.map (f ≫ g) = liftTwice.map f ≫ liftTwice.map g := Functor.map_comp liftTwice f g

/-! ## Naturality and natural isomorphisms -/

universe uC uD vC vD
variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]

@[book_ref "co2-def-lean-naturality"]
theorem naturalityAsField {F G : C ⥤ D} (α : F ⟶ G) :
    ∀ {X Y : C} (f : X ⟶ Y), F.map f ≫ α.app Y = α.app X ≫ G.map f := fun f => α.naturality f

/-- A natural isomorphism is an isomorphism in the functor category. -/
@[book_ref "co2-exer-lean-natiso"]
def naturalIsoFromComponents {F G : C ⥤ D} (app : ∀ X, F.obj X ≅ G.obj X)
    (naturality : ∀ {X Y : C} (f : X ⟶ Y), F.map f ≫ (app Y).hom = (app X).hom ≫ G.map f) : F ≅ G :=
  NatIso.ofComponents app (by intro X Y f; exact naturality f)

/-! ## Universal properties: cones, limits, and pullbacks -/

universe uJ vJ uObj vHom
variable {J : Type uJ} [SmallCategory J] {C : Type uObj} [Category.{vHom} C]

@[book_ref "co2-rem-lean-limit-data"]
theorem hasLimitIsProp {F : J ⥤ C} : Subsingleton (HasLimit F) := inferInstance

@[book_ref "co2-rem-lean-limit-data"]
theorem hasLimitSuppliesExistence {F : J ⥤ C} [HasLimit F] : Nonempty (LimitCone F) :=
  HasLimit.exists_limit

@[book_ref "co2-rem-lean-limit-data"]
theorem isLimitSuppliesUniversalData {F : J ⥤ C} {c : Cone F} (h : IsLimit c) (s : Cone F) :
    ∃ l : s.pt ⟶ c.pt, (∀ j, l ≫ c.π.app j = s.π.app j) ∧
      ∀ m : s.pt ⟶ c.pt, (∀ j, m ≫ c.π.app j = s.π.app j) → m = l :=
  ⟨h.lift s, h.fac s, fun m hm => h.uniq s m hm⟩

@[book_ref "co2-rem-lean-limit-data"]
theorem isLimitProofIsSubsingleton {F : J ⥤ C} {c : Cone F} : Subsingleton (IsLimit c) := inferInstance

universe uT

def fiberProduct {A B C : Type uT} (f : A ⟶ C) (g : B ⟶ C) : Type uT :=
  {p : A × B // f p.1 = g p.2}

def fiberProductFst {A B C : Type uT} (f : A ⟶ C) (g : B ⟶ C) : fiberProduct f g ⟶ A :=
  ↾fun p => p.val.1

def fiberProductSnd {A B C : Type uT} (f : A ⟶ C) (g : B ⟶ C) : fiberProduct f g ⟶ B :=
  ↾fun p => p.val.2

theorem fiberProductCondition {A B C : Type uT} (f : A ⟶ C) (g : B ⟶ C) :
    fiberProductFst f g ≫ f = fiberProductSnd f g ≫ g := by
  ext p
  exact p.property

def fiberProductCone {A B C : Type uT} (f : A ⟶ C) (g : B ⟶ C) : PullbackCone f g :=
  PullbackCone.mk (fiberProductFst f g) (fiberProductSnd f g) (fiberProductCondition f g)

@[book_ref "co2-ex-lean-pullback-choice"]
noncomputable def fiberProductIsLimit {A B C : Type uT} (f : A ⟶ C) (g : B ⟶ C) :
    IsLimit (fiberProductCone f g) :=
  PullbackCone.IsLimit.mk (fiberProductCondition f g)
    (fun s => ↾fun x => ⟨(s.fst x, s.snd x), congrArg (fun k : s.pt ⟶ C => k x) s.condition⟩)
    (by intro s; ext x; rfl)
    (by intro s; ext x; rfl)
    (by
      intro s m hfst hsnd
      ext x
      apply Subtype.ext
      apply Prod.ext
      · change (m x).val.1 = s.fst x
        simpa [fiberProductFst] using congrArg (fun k : s.pt ⟶ A => k x) hfst
      · change (m x).val.2 = s.snd x
        simpa [fiberProductSnd] using congrArg (fun k : s.pt ⟶ B => k x) hsnd)

@[book_ref "co2-ex-lean-pullback-choice"]
noncomputable def chosenPullbackIsLimit {C : Type uObj} [Category.{vHom} C] {A B Z : C}
    (f : A ⟶ Z) (g : B ⟶ Z) [HasPullback f g] :
    IsLimit (PullbackCone.mk (Limits.pullback.fst f g) (Limits.pullback.snd f g)
      Limits.pullback.condition) := Limits.pullbackIsPullback f g

@[book_ref "co2-ex-lean-pullback-choice"]
noncomputable def pullbackConeIsoChosen {C : Type uObj} [Category.{vHom} C] {A B Z : C}
    (f : A ⟶ Z) (g : B ⟶ Z) [HasPullback f g] (c : PullbackCone f g) (hc : IsLimit c) :
    c.pt ≅ Limits.pullback f g :=
  Limits.IsLimit.conePointUniqueUpToIso hc (Limits.limit.isLimit (cospan f g))

/-! ## Adjunctions and the hom-set equivalence -/

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]

@[book_ref "co2-exer-lean-check"]
theorem adjunctionLeftTriangleField {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    ∀ X, F.map (adj.unit.app X) ≫ adj.counit.app (F.obj X) = CategoryStruct.id (F.obj X) :=
  adj.left_triangle_components

@[book_ref "co2-exer-lean-check"]
def adjunctionHomEquivType {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (X : C) (Y : D) :
    (F.obj X ⟶ Y) ≃ (X ⟶ G.obj Y) := adj.homEquiv X Y

universe uA

def productWith (A : Type uA) : Type uA ⥤ Type uA where
  obj X := X × A
  map f := ↾fun p => (f p.1, p.2)
  map_id X := by
    ext p
    all_goals simp
  map_comp f g := by
    ext p
    all_goals simp

def exponentialWith (A : Type uA) : Type uA ⥤ Type uA where
  obj Y := A → Y
  map g := ↾fun h a => g (h a)
  map_id Y := by
    ext h
    simp
  map_comp f g := by
    ext h
    simp

def curryHomEquiv (A X Y : Type uA) : ((X × A) ⟶ Y) ≃ (X ⟶ (A → Y)) where
  toFun f := ↾fun x a => f (x, a)
  invFun g := ↾fun p => g p.1 p.2
  left_inv f := by ext p; rfl
  right_inv g := by ext x a; rfl

def curryCoreHomEquiv (A : Type uA) :
    Adjunction.CoreHomEquiv (productWith A) (exponentialWith A) where
  homEquiv := curryHomEquiv A
  homEquiv_naturality_left_symm := by
    intro X' X Y f g
    ext x
    change g (f x.1) x.2 = g (f x.1) x.2
    rfl
  homEquiv_naturality_right := by
    intro X Y Y' f g
    ext x
    funext a
    change g (f (x, a)) = g (f (x, a))
    rfl

def curryingAdjunction (A : Type uA) : productWith A ⊣ exponentialWith A :=
  Adjunction.mkOfHomEquiv (curryCoreHomEquiv A)

@[book_ref "co2-ex-lean-currying-adjunction"]
theorem curryingAdjunctionHomEquiv {A X Y : Type uA} :
    (curryingAdjunction A).homEquiv X Y = curryHomEquiv A X Y := by
  change (Adjunction.mkOfHomEquiv (curryCoreHomEquiv A)).homEquiv X Y =
    (curryCoreHomEquiv A).homEquiv X Y
  exact congrArg (fun e => e X Y) (Adjunction.mkOfHomEquiv_homEquiv (curryCoreHomEquiv A))

@[book_ref "co2-ex-lean-currying-adjunction"]
theorem curryHomEquivActsByCurrying {A X Y : Type uA} (f : (X × A) ⟶ Y) :
    curryHomEquiv A X Y f = ↾fun x a => f (x, a) := rfl

/-! ## Yoneda equivalence -/

variable {C : Type uC} [Category.{vC} C] {F : Cᵒᵖ ⥤ Type vC}

@[book_ref "co2-ex-lean-yoneda-trace"]
theorem yonedaTrace {X Y : C} (x : F.obj (op X)) (f : Y ⟶ X) :
    (((yonedaEquiv (F := F)).symm x).app (op Y) f = F.map f.op x) ∧
      yonedaEquiv ((yonedaEquiv (F := F)).symm x) = x := by
  exact ⟨yonedaEquiv_symm_app_apply x (op Y) f, Equiv.apply_symm_apply _ x⟩

/-! ## Exercise statements as Lean declarations -/

variable {C : Type uC} [Category.{vC} C]

@[book_ref "co2-exer-lean-axioms"]
theorem categoryUnitFields {X Y : C} (f : X ⟶ Y) :
    (f ≫ CategoryStruct.id Y = f) ∧ (CategoryStruct.id X ≫ f ≫ CategoryStruct.id Y = f) := by
  exact ⟨Category.comp_id f, by rw [Category.id_comp, Category.comp_id]⟩

@[book_ref "co2-exer-lean-functor-law"]
theorem liftTwiceMapCompExercise {X Y Z : Type u} (f : X ⟶ Y) (g : Y ⟶ Z) :
    liftTwice.map (f ≫ g) = liftTwice.map f ≫ liftTwice.map g := liftTwice.map_comp f g

@[book_ref "co2-exer-lean-square"]
theorem naturalitySquareEquation {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D} (α : F ⟶ G)
    {X Y : C} (f : X ⟶ Y) : F.map f ≫ α.app Y = α.app X ≫ G.map f := α.naturality f

@[book_ref "co2-exer-lean-square"]
theorem pullbackSquareEquation {A B Z : Type uT} (f : A ⟶ Z) (g : B ⟶ Z) [HasPullback f g] :
    Limits.pullback.fst f g ≫ f = Limits.pullback.snd f g ≫ g := Limits.pullback.condition

end Categories.CategoryTheoryInLean

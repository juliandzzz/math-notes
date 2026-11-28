module

public import Mathlib.CategoryTheory.Yoneda
public import Mathlib
public meta import WebMeta


/-
Copyright: Part II notes.
-/

@[expose]
public section

/-!
# The Yoneda lemma

For a presheaf `F : Cᵒᵖ ⥤ Type v₁` and an object `X : C` the Yoneda lemma gives a
bijection

`(yoneda.obj X ⟶ F) ≃ F.obj (op X)`,

sending a natural transformation `α` to its component at `X` evaluated at the
identity, `α.app (op X) (𝟙 X)`.  Mathlib's `yonedaEquiv` is that bijection.  This
file writes out the inverse direction explicitly, as `yonedaOfElement`: the
natural transformation attached to an element `x : F.obj (op X)` sends
`f : Y ⟶ op X` to `F.map f x`.  Its `naturality` field is proved, which is the
step that informal treatments of the lemma tend to skip.
-/

namespace Categories.Yoneda

open _root_.CategoryTheory
open _root_.Opposite

universe v₁ u₁

variable {C : Type u₁} [Category.{v₁} C]

-- BEGIN: co2-yoneda

/-- The Yoneda natural transformation attached to an element `x : F.obj (op X)`:
at `Y` it sends `f : unop Y ⟶ X` to `F.map f.op x`.  This is the inverse of
`yonedaEquiv`; the point of the definition is the `naturality` field, where the
square that the lemma asserts has to be checked.  It holds precisely because `F`
is a functor: `F.map (f ≫ g) = F.map g ∘ F.map f`. -/
def yonedaOfElement {X : C} {F : Cᵒᵖ ⥤ Type v₁} (x : F.obj (op X)) :
    yoneda.obj X ⟶ F where
  app Y := ↾fun (f : unop Y ⟶ X) => F.map f.op x
  naturality Y Z g := by
    ext f
    simp

/-- Evaluating the transformation built from `x` at the identity returns `x`,
because `F.map (𝟙 (op X)) = 𝟙 (F.obj (op X))`.  So `yonedaOfElement` is a right
inverse to `yonedaEquiv` (`yonedaEquiv ∘ yonedaOfElement = id`). -/
theorem yonedaEquiv_yonedaOfElement {X : C} {F : Cᵒᵖ ⥤ Type v₁}
    (x : F.obj (op X)) : yonedaEquiv (yonedaOfElement x) = x := by
  simp [yonedaOfElement, yonedaEquiv_apply]

/-- `yonedaEquiv` sends the identity of `yoneda.obj X` to the identity of `X`.
This element `𝟙 X : (yoneda.obj X).obj (op X)` is the universal element of the
represented functor `"Hom"(-, X)`. -/
theorem yonedaEquiv_id (X : C) : yonedaEquiv (𝟙 (yoneda.obj X)) = 𝟙 X := by
  rw [yonedaEquiv_apply]
  simp

/-- The Yoneda square in element form: `F.map f` sends the element
`yonedaEquiv α` to the value of `α` at `f`.  Equivalently, the bijection
`yonedaEquiv` is natural in `X`. -/
theorem map_yonedaEquiv_apply {X Y : C} {F : Cᵒᵖ ⥤ Type v₁}
    (α : yoneda.obj X ⟶ F) (f : Y ⟶ X) :
    F.map f.op (yonedaEquiv α) = α.app (op Y) f := by
  rw [yonedaEquiv_apply, ← NatTrans.naturality_apply α f.op (𝟙 X)]
  simp

-- END: co2-yoneda

/-- Conversely, the transformation built from `α.app (op X) (𝟙 X)` is `α`.  At
`f : Y ⟶ op X` both sides send the element to `α.app Y f`, which is exactly the
naturality of `α`. -/
theorem yonedaOfElement_yonedaEquiv {X : C} {F : Cᵒᵖ ⥤ Type v₁}
    (α : yoneda.obj X ⟶ F) : yonedaOfElement (yonedaEquiv α) = α := by
  ext Y f
  simpa [yonedaOfElement, yonedaEquiv_apply] using map_yonedaEquiv_apply α f

end Categories.Yoneda



@[expose] public section

namespace Categories.Yoneda

open _root_.CategoryTheory _root_.Opposite

universe v u

variable {C : Type u} [Category.{v, u} C]

/-! ## Hom functors and representation -/

/-- The covariant Hom functor represented by `A`. -/
@[book_ref "co2-def-hom-functor"]
abbrev covariantHom (A : C) : C ⥤ Type v := coyoneda.obj (op A)

/-- The contravariant Hom functor represented by `B`. -/
@[book_ref "co2-def-hom-functor"]
abbrev contravariantHom (B : C) : Cᵒᵖ ⥤ Type v := yoneda.obj B

@[book_ref "co2-def-hom-functor"]
theorem covariantHom_obj (A X : C) : (covariantHom A).obj X = (A ⟶ X) := rfl

@[book_ref "co2-def-hom-functor"]
theorem covariantHom_map (A : C) {X Y : C} (f : X ⟶ Y) (g : A ⟶ X) :
    (covariantHom A).map f g = g ≫ f := rfl

@[book_ref "co2-def-hom-functor"]
theorem contravariantHom_obj (B X : C) :
    (contravariantHom B).obj (op X) = (X ⟶ B) := rfl

@[book_ref "co2-def-hom-functor"]
theorem contravariantHom_map (B : C) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ B) :
    (contravariantHom B).map f.op g = f ≫ g := rfl

/-- A covariant representation of `F` by `A` is the specified natural isomorphism. -/
@[book_ref "co2-def-representable"]
abbrev CovariantRepresentation (A : C) (F : C ⥤ Type v) := covariantHom A ≅ F

/-- A contravariant representation of `F` by `A` is the specified natural isomorphism. -/
@[book_ref "co2-def-representable"]
abbrev ContravariantRepresentation (A : C) (F : Cᵒᵖ ⥤ Type v) :=
  contravariantHom A ≅ F

/-- `F` is representable if it has a covariant Hom representation. -/
@[book_ref "co2-def-representable"]
def IsCovariantlyRepresentable (F : C ⥤ Type v) : Prop :=
  ∃ A : C, Nonempty (CovariantRepresentation A F)

/-- `F` is contravariantly representable if it has a contravariant Hom representation. -/
@[book_ref "co2-def-representable"]
def IsContravariantlyRepresentable (F : Cᵒᵖ ⥤ Type v) : Prop :=
  ∃ A : C, Nonempty (ContravariantRepresentation A F)

/-! ## Universal elements -/

/-- An element is universal when every element of every value of `F` is obtained
along a unique morphism from its representing object. -/
@[book_ref "co2-def-universal-element"]
def IsUniversalElement (F : C ⥤ Type v) (A : C) (x : F.obj A) : Prop :=
  ∀ (B : C) (y : F.obj B), ∃! f : A ⟶ B, F.map f x = y

/-! ## Yoneda and its naturality -/

/-- The covariant Yoneda bijection, in the form for `Hom(A, -)`. -/
@[book_ref "co2-thm-yoneda-lemma"]
def covariantYonedaLemma (A : C) (F : C ⥤ Type v) :
    ((covariantHom A) ⟶ F) ≃ F.obj A := coyonedaEquiv

/-- The forward map of the covariant Yoneda bijection evaluates at the identity. -/
@[book_ref "co2-thm-yoneda-lemma"]
theorem covariantYonedaLemma_apply (A : C) (F : C ⥤ Type v)
    (α : covariantHom A ⟶ F) :
    covariantYonedaLemma A F α = α.app A (𝟙 A) := by
  exact coyonedaEquiv_apply α

/-- The inverse Yoneda map sends `x` to the transformation `f ↦ F.map f x`. -/
@[book_ref "co2-lem-yoneda-naturality" "co2-exer-yoneda-inverse"]
def transformationOfElement (A : C) (F : C ⥤ Type v) (x : F.obj A) :
    covariantHom A ⟶ F where
  app B := ↾fun (f : A ⟶ B) => F.map f x
  naturality B B2 h := by
    ext f
    simp

/-- Naturality of the transformation built from an element is functoriality of `F`. -/
@[book_ref "co2-lem-yoneda-naturality"]
theorem transformationOfElement_naturality (A : C) (F : C ⥤ Type v)
    (x : F.obj A) {B B2 : C} (h : B ⟶ B2) (f : A ⟶ B) :
    F.map h ((transformationOfElement A F x).app B f) =
      (transformationOfElement A F x).app B2 (f ≫ h) := by
  simp [transformationOfElement, Functor.map_comp]

/-- The element-to-map composite of the Yoneda bijection is the identity. -/
@[book_ref "co2-thm-yoneda-lemma" "co2-exer-yoneda-inverse"]
theorem covariantYoneda_leftInverse (A : C) (F : C ⥤ Type v) (x : F.obj A) :
    covariantYonedaLemma A F (transformationOfElement A F x) = x := by
  simp [covariantYonedaLemma, transformationOfElement, coyonedaEquiv_apply]

/-- The map-to-element-to-map composite is the identity, by naturality. -/
@[book_ref "co2-thm-yoneda-lemma" "co2-exer-yoneda-inverse"]
theorem covariantYoneda_rightInverse (A : C) (F : C ⥤ Type v)
    (α : covariantHom A ⟶ F) :
    transformationOfElement A F (covariantYonedaLemma A F α) = α := by
  ext X f
  simpa [transformationOfElement, covariantYonedaLemma, coyonedaEquiv_apply] using
    (NatTrans.naturality_apply α f (𝟙 A)).symm

/-- Naturality of the covariant Yoneda bijection in its represented object. -/
@[book_ref "co2-prop-yoneda-natural"]
theorem covariantYoneda_naturalInObject (F : C ⥤ Type v) {A2 A : C}
    (f : A2 ⟶ A) (α : covariantHom A2 ⟶ F) :
    covariantYonedaLemma A F (coyoneda.map f.op ≫ α) =
      F.map f (covariantYonedaLemma A2 F α) := by
  change coyonedaEquiv (coyoneda.map f.op ≫ α) = F.map f (coyonedaEquiv α)
  rw [coyonedaEquiv_apply, coyonedaEquiv_apply]
  simp only [NatTrans.comp_app]
  simpa using (NatTrans.naturality_apply α f (𝟙 A2))

/-- Naturality of the covariant Yoneda bijection in the target functor. -/
@[book_ref "co2-thm-yoneda-lemma" "co2-prop-yoneda-natural"]
theorem covariantYoneda_naturalInFunctor {F G : C ⥤ Type v}
    (τ : F ⟶ G) (A : C) (α : covariantHom A ⟶ F) :
    covariantYonedaLemma A G (α ≫ τ) = τ.app A (covariantYonedaLemma A F α) := by
  change coyonedaEquiv (α ≫ τ) = τ.app A (coyonedaEquiv α)
  rw [coyonedaEquiv_apply, coyonedaEquiv_apply]
  simp

/-- The contravariant Yoneda lemma for presheaves. -/
@[book_ref "co2-cor-yoneda-contravariant"]
def contravariantYonedaLemma (A : C) (F : Cᵒᵖ ⥤ Type v) :
    ((contravariantHom A) ⟶ F) ≃ F.obj (op A) := yonedaEquiv

/-- The contravariant Yoneda bijection evaluates at the identity morphism. -/
@[book_ref "co2-cor-yoneda-contravariant"]
theorem contravariantYonedaLemma_apply (A : C) (F : Cᵒᵖ ⥤ Type v)
    (α : contravariantHom A ⟶ F) :
    contravariantYonedaLemma A F α = α.app (op A) (𝟙 A) := by
  exact yonedaEquiv_apply α

/-- The Yoneda embedding is the functor sending an object to its represented presheaf. -/
@[book_ref "co2-def-yoneda-embedding"]
abbrev yonedaEmbedding : C ⥤ Cᵒᵖ ⥤ Type v := yoneda

/-- The Yoneda embedding is full and faithful. -/
@[book_ref "co2-thm-yoneda-embedding"]
def yonedaEmbedding_fullFaithful : yonedaEmbedding (C := C).FullyFaithful :=
  CategoryTheory.Yoneda.fullyFaithful

/-- The contravariant Yoneda embedding is the covariant representable functor. -/
@[book_ref "co2-def-yoneda-embedding"]
abbrev contravariantYonedaEmbedding : Cᵒᵖ ⥤ C ⥤ Type v := coyoneda


/-! ## Products as representing objects -/

/-- A categorical product is an object with projections through which every pair
of arrows factors uniquely. -/
@[book_ref "co2-def-categorical-product"]
structure CategoricalProduct (A B : C) where
  object : C
  first : object ⟶ A
  second : object ⟶ B
  isProduct : ∀ (X : C) (f : X ⟶ A) (g : X ⟶ B),
    ∃! h : X ⟶ object, h ≫ first = f ∧ h ≫ second = g

/-- The presheaf `X ↦ Hom(X,A) × Hom(X,B)`. -/
def productHomFunctor (A B : C) : Cᵒᵖ ⥤ Type v where
  obj X := (unop X ⟶ A) × (unop X ⟶ B)
  map := fun {X Y} f => ↾fun fg => (f.unop ≫ fg.1, f.unop ≫ fg.2)
  map_id := by
    intro X
    ext fg
    · change ((𝟙 X).unop ≫ fg.1) = fg.1
      rw [unop_id]
      simp
    · change ((𝟙 X).unop ≫ fg.2) = fg.2
      rw [unop_id]
      simp
  map_comp := by
    intro X Y Z f g
    ext fg
    · change ((f ≫ g).unop ≫ fg.1) = g.unop ≫ (f.unop ≫ fg.1)
      rw [unop_comp]
      simp [Category.assoc]
    · change ((f ≫ g).unop ≫ fg.2) = g.unop ≫ (f.unop ≫ fg.2)
      rw [unop_comp]
      simp [Category.assoc]

/-- A product cone induces the bijection between maps into its vertex and pairs
of maps into its factors. -/
noncomputable def productHomEquiv {A B X : C} (p : CategoricalProduct A B) :
    (X ⟶ p.object) ≃ ((X ⟶ A) × (X ⟶ B)) where
  toFun h := (h ≫ p.first, h ≫ p.second)
  invFun fg := Classical.choose (p.isProduct X fg.1 fg.2).exists
  left_inv h := by
    have hspec := Classical.choose_spec
      (p.isProduct X (h ≫ p.first) (h ≫ p.second)).exists
    exact (p.isProduct X (h ≫ p.first) (h ≫ p.second)).unique
      (y₁ := Classical.choose (p.isProduct X (h ≫ p.first) (h ≫ p.second)).exists)
      (y₂ := h) hspec ⟨rfl, rfl⟩
  right_inv fg := by
    have hspec := Classical.choose_spec (p.isProduct X fg.1 fg.2).exists
    exact Prod.ext hspec.1 hspec.2

@[book_ref "co2-prop-product-representable"]
theorem productHomEquiv_apply {A B X : C} (p : CategoricalProduct A B)
    (h : X ⟶ p.object) : productHomEquiv p h = (h ≫ p.first, h ≫ p.second) := rfl

/-- The product bijections commute with precomposition, so they are natural in
the source object. -/
@[book_ref "co2-prop-product-representable"]
theorem productHomEquiv_natural {A B X Y : C} (p : CategoricalProduct A B)
    (u : Y ⟶ X) (h : X ⟶ p.object) :
    productHomEquiv p (u ≫ h) = (u ≫ (productHomEquiv p h).1, u ≫ (productHomEquiv p h).2) := by
  ext <;> simp [productHomEquiv, Category.assoc]

/-- The natural isomorphism expressing a product as a representation of
`X ↦ Hom(X,A) × Hom(X,B)`. -/
@[book_ref "co2-prop-product-representable"]
noncomputable def productRepresentationIso {A B : C} (p : CategoricalProduct A B) :
    contravariantHom p.object ≅ productHomFunctor A B := by
  refine NatIso.ofComponents (fun X => ?_) ?_
  · change (unop X ⟶ p.object) ≅ ((unop X ⟶ A) × (unop X ⟶ B))
    exact Equiv.toIso (productHomEquiv (X := unop X) p)
  · intro X Y f
    ext h
    simp [productHomEquiv, productHomFunctor, Category.assoc]

/-- In `Type`, a map into a cartesian product is exactly a pair of maps to its
factors; the universal pair is the pair of projections. -/
@[book_ref "co2-ex-product-set-universal"]
def setProductEquiv (X A B : Type v) : (X → A × B) ≃ (X → A) × (X → B) where
  toFun f := (fun x => (f x).1, fun x => (f x).2)
  invFun fg x := (fg.1 x, fg.2 x)
  left_inv f := by
    funext x
    rfl
  right_inv fg := by
    rcases fg with ⟨f, g⟩
    rfl







/-! ## The contravariant power-set functor -/

/-- The contravariant power-set functor sends a function to inverse image. -/
@[book_ref "co2-ex-powerset-represented"]
def powerSetFunctor : Type vᵒᵖ ⥤ Type v where
  obj X := Set (unop X)
  map := fun {X Y} f => ↾fun T x => T (f.unop x)
  map_id := by
    intro X
    ext T x
    rfl
  map_comp := by
    intro X Y Z f g
    ext T x
    rw [unop_comp]
    rfl

/-- Classifying a subset by its characteristic function is a bijection with
functions to `Bool`. -/
noncomputable def boolClassifier (X : Type) : (X ⟶ Bool) ≃ Set X where
  toFun f x := (ConcreteCategory.hom f) x = true
  invFun S := by
    classical
    exact ↾fun x => if S x then true else false
  left_inv f := by
    classical
    ext x
    cases h : (ConcreteCategory.hom f x) <;> simp [h]
  right_inv S := by
    classical
    ext x
    by_cases h : S x <;> simp

/-- The contravariant power-set functor is represented by the two-element set. -/
@[book_ref "co2-ex-powerset-represented" "co2-exer-naturality-square"]
noncomputable def powerSetRepresentation :
    contravariantHom (C := Type) Bool ≅ powerSetFunctor.{0} := by
  refine NatIso.ofComponents (fun X => ?_) ?_
  · exact Equiv.toIso (boolClassifier (unop X))
  · intro X Y f
    ext g
    apply Set.ext
    intro x
    change ((ConcreteCategory.hom (f.unop ≫ g)) x = true) ↔
      ((ConcreteCategory.hom g) ((ConcreteCategory.hom f.unop) x) = true)
    rfl

/-! ## Initial and terminal objects as representations -/

/-- The covariant constant functor with singleton value. -/
abbrev singletonCovariantFunctor : C ⥤ Type v :=
  (Functor.const C).obj (PUnit : Type v)

/-- The contravariant constant functor with singleton value. -/
abbrev singletonContravariantFunctor : Cᵒᵖ ⥤ Type v :=
  (Functor.const Cᵒᵖ).obj (PUnit : Type v)

/-- An object is initial precisely when it has a unique arrow to every object. -/
def IsInitialObject (A : C) : Prop := ∀ X : C, Nonempty (Unique (A ⟶ X))

/-- An object is terminal precisely when it has a unique arrow from every object. -/
def IsTerminalObject (A : C) : Prop := ∀ X : C, Nonempty (Unique (X ⟶ A))

noncomputable def initialRepresentationIso (A : C) (h : IsInitialObject A) :
    covariantHom A ≅ singletonCovariantFunctor := by
  refine NatIso.ofComponents (fun X => ?_) ?_
  · letI : Unique (A ⟶ X) := Classical.choice (h X)
    exact Equiv.toIso (Equiv.ofUnique (A ⟶ X) PUnit)
  · intro X Y f
    ext g
    rfl

noncomputable def terminalRepresentationIso (A : C) (h : IsTerminalObject A) :
    contravariantHom A ≅ singletonContravariantFunctor := by
  refine NatIso.ofComponents (fun X => ?_) ?_
  · letI : Unique (unop X ⟶ A) := Classical.choice (h (unop X))
    exact Equiv.toIso (Equiv.ofUnique (unop X ⟶ A) PUnit)
  · intro X Y f
    ext g
    rfl

/-- Initial objects are exactly the objects representing the covariant singleton
functor. -/
@[book_ref "co2-ex-initial-terminal-repr" "co2-exer-initial-representable"]
theorem initialObject_iff_singletonRepresentation (A : C) :
    IsInitialObject A ↔ Nonempty (covariantHom A ≅ singletonCovariantFunctor) := by
  constructor
  · intro h
    exact ⟨initialRepresentationIso A h⟩
  · rintro ⟨e⟩ X
    refine ⟨{
      default := e.inv.app X PUnit.unit
      uniq := by
        intro f
        calc
          f = e.inv.app X (e.hom.app X f) := by simp
          _ = e.inv.app X PUnit.unit := by
            congr 1
    }⟩

/-- Terminal objects are exactly the objects representing the contravariant
singleton functor. -/
@[book_ref "co2-ex-initial-terminal-repr" "co2-exer-initial-representable"]
theorem terminalObject_iff_singletonRepresentation (A : C) :
    IsTerminalObject A ↔ Nonempty (contravariantHom A ≅ singletonContravariantFunctor) := by
  constructor
  · intro h
    exact ⟨terminalRepresentationIso A h⟩
  · rintro ⟨e⟩ X
    refine ⟨{
      default := e.inv.app (op X) PUnit.unit
      uniq := by
        intro f
        calc
          f = e.inv.app (op X) (e.hom.app (op X) f) := by simp
          _ = e.inv.app (op X) PUnit.unit := by
            congr 1
    }⟩

/-! ## Uniqueness of representing objects -/

/-- Any two presheaf representations of the same functor are uniquely related by
the Yoneda image of an isomorphism of their representing objects. -/
@[book_ref "co2-thm-representing-unique" "co2-exer-uniqueness-yoneda"]
theorem representingObjectsUnique {F : Cᵒᵖ ⥤ Type v} {A B : C}
    (ρ : contravariantHom A ≅ F) (ρ' : contravariantHom B ≅ F) :
    ∃! φ : A ≅ B, yoneda.mapIso φ ≪≫ ρ' = ρ := by
  let hF := CategoryTheory.Yoneda.fullyFaithful (C := C)
  let e : (A ≅ B) ≃ (yoneda.obj A ≅ yoneda.obj B) := hF.isoEquiv
  let σ := ρ ≪≫ ρ'.symm
  let φ : A ≅ B := e.symm σ
  have hmap : yoneda.mapIso φ = σ := by
    simpa [φ, e] using e.apply_symm_apply σ
  refine ⟨φ, ?_, ?_⟩
  · change yoneda.mapIso φ ≪≫ ρ' = ρ
    rw [hmap]
    simp [σ]
  · intro ψ hψ
    have hψmap : yoneda.mapIso ψ = σ := by
      calc
        yoneda.mapIso ψ = (yoneda.mapIso ψ ≪≫ ρ') ≪≫ ρ'.symm := by simp
        _ = ρ ≪≫ ρ'.symm := by rw [hψ]
        _ = σ := rfl
    apply e.injective
    simpa [φ, e] using hψmap.trans hmap.symm

/-- Any two categorical products of the same pair of objects are uniquely
isomorphic by the isomorphism induced by their representing natural isomorphisms. -/
@[book_ref "co2-ex-product-uniqueness"]
theorem productConstructionsUnique {A B : C} (p q : CategoricalProduct A B) :
    ∃! φ : p.object ≅ q.object,
      yoneda.mapIso φ ≪≫ productRepresentationIso q = productRepresentationIso p := by
  exact representingObjectsUnique (productRepresentationIso p) (productRepresentationIso q)

/-! ## Exercise: the forgetful functor from monoids -/

/-- Monoid homomorphisms from the free monoid on one generator (the additive
natural numbers) are determined by the image of that generator. -/
@[book_ref "co2-exer-monoid-representable"]
def natMonoidHomEquiv (M : Type u) [Monoid M] :
    (Multiplicative ℕ →* M) ≃ M where
  toFun f := f (Multiplicative.ofAdd 1)
  invFun m := {
    toFun := fun n => m ^ n.toAdd
    map_one' := by simp
    map_mul' a b := by
      change m ^ (a.toAdd + b.toAdd) = m ^ a.toAdd * m ^ b.toAdd
      simp [pow_add]
  }
  left_inv f := by
    apply MonoidHom.ext
    intro n
    change f (Multiplicative.ofAdd 1) ^ n.toAdd =
      f (Multiplicative.ofAdd n.toAdd)
    have hpow : ∀ k : ℕ,
        f (Multiplicative.ofAdd k) = f (Multiplicative.ofAdd 1) ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
          calc
            f (Multiplicative.ofAdd (k + 1)) =
                f (Multiplicative.ofAdd k * Multiplicative.ofAdd 1) := rfl
            _ = f (Multiplicative.ofAdd k) * f (Multiplicative.ofAdd 1) :=
                map_mul f _ _
            _ = f (Multiplicative.ofAdd 1) ^ k * f (Multiplicative.ofAdd 1) := by rw [ih]
            _ = f (Multiplicative.ofAdd 1) ^ (k + 1) := by simp [pow_succ]
    exact (hpow n.toAdd).symm
  right_inv m := by simp

/-- Evaluation at the free generator commutes with postcomposition by a monoid
homomorphism, which is naturality in the target monoid. -/
@[book_ref "co2-exer-monoid-representable"]
theorem natMonoidHomEquiv_natural {M N : Type u} [Monoid M] [Monoid N]
    (f : M →* N) (φ : Multiplicative ℕ →* M) :
    natMonoidHomEquiv N (f.comp φ) = f ((natMonoidHomEquiv M) φ) := rfl

/-! ## Examples -/

/-- In the order category of a meet-semilattice, the categorical product is the
order-theoretic meet. -/
@[book_ref "co2-ex-product-poset"]
def infIsCategoricalProduct (α : Type u) [SemilatticeInf α] (a b : α) :
    CategoricalProduct (C := α) a b := by
  refine ⟨a ⊓ b, ULift.up (PLift.up inf_le_left), ULift.up (PLift.up inf_le_right), ?_⟩
  intro X f g
  refine ⟨ULift.up (PLift.up (le_inf f.down.down g.down.down)), ?_, ?_⟩
  · constructor <;> exact Subsingleton.elim _ _
  · intro h hh
    exact Subsingleton.elim _ _

/-- The left regular action of a group is a permutation of its underlying set. -/
def leftRegularPermutation {G : Type u} [Group G] (g : G) : Equiv.Perm G where
  toFun h := g * h
  invFun h := g⁻¹ * h
  left_inv h := by simp
  right_inv h := by simp

/-- Cayley’s map sends each group element to left multiplication by that element. -/
@[book_ref "co2-ex-cayley-yoneda"]
def cayleyHom (G : Type u) [Group G] : G →* Equiv.Perm G where
  toFun := leftRegularPermutation
  map_one' := by
    ext h
    simp [leftRegularPermutation]
  map_mul' g h := by
    ext x
    simp [leftRegularPermutation, mul_assoc]

/-- Cayley’s map is injective, since evaluating a left translation at the identity
recovers the translating group element. -/
@[book_ref "co2-ex-cayley-yoneda"]
theorem cayleyHom_injective {G : Type u} [Group G] : Function.Injective (cayleyHom G) := by
  intro g h heq
  have heval := congrArg (fun σ : Equiv.Perm G => σ 1) heq
  simpa [cayleyHom, leftRegularPermutation] using heval





end Categories.Yoneda

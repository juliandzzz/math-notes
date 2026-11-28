module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.NatTrans
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib
public meta import WebMeta


/-
Copyright: Part II notes.
-/

@[expose]
public section

/-!
# The category of elements

An object of `Functor.Elements F` is a pair `⟨X, x⟩` with `x : F.obj X`, and a
morphism `⟨X, x⟩ ⟶ ⟨Y, y⟩` is a morphism `f : X ⟶ Y` of the base category with
`F.map f x = y`. The projection `Functor.Elements.π F : F.Elements ⥤ C` forgets the
element. The module records the elementary facts used in the extended notes.
-/

namespace Categories.CategoricalFoundations

open _root_.CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

-- BEGIN: extA-elements
variable (F : C ⥤ Type v)

/-- An object of the category of elements is an object `X` of `C` together with an
element `x : F.obj X`. -/
example (X : C) (x : F.obj X) : F.Elements := Functor.elementsMk F X x

/-- A morphism `f : X ⟶ Y` of `C` that carries `x` to `y` is a morphism of the
category of elements, from `⟨X, x⟩` to `⟨Y, y⟩`. -/
example {X Y : C} (f : X ⟶ Y) (x : F.obj X) :
    Functor.elementsMk F X x ⟶ Functor.elementsMk F Y (F.map f x) :=
  Functor.Elements.homMk f rfl

/-- The projection to `C` forgets the element. -/
theorem π_obj (e : F.Elements) : (Functor.Elements.π F).obj e = e.obj := rfl

/-- Two morphisms of the category of elements with the same underlying morphism of
`C` are equal: the projection is faithful, so forgetting the element loses no
information about a morphism. -/
theorem π_faithful : (Functor.Elements.π F).Faithful where
  map_injective := by
    intro X Y f g h
    exact Functor.Elements.hom_ext (by simpa using h)
-- END: extA-elements

end Categories.CategoricalFoundations



@[expose] public section

namespace Categories.CategoricalFoundations

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ComposableArrows

universe u v

section FiveLemma

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {A B : ComposableArrows C 4}
variable (φ : A ⟶ B)

/-- The five lemma for a commutative map of exact five-term sequences in an
abelian category.  The two standard one-sided variants are included in the
same statement. -/
@[book_ref "extA-lem-five"]
theorem fiveLemmaWithVariants
    (hA : A.Exact) (hB : B.Exact)
    [IsIso (app' φ 0)] [IsIso (app' φ 1)]
    [IsIso (app' φ 3)] [IsIso (app' φ 4)] :
    IsIso (app' φ 2) ∧
      (Epi (app' φ 0) → Mono (app' φ 1) → Mono (app' φ 3) → Mono (app' φ 2)) ∧
      (Mono (app' φ 4) → Epi (app' φ 1) → Epi (app' φ 3) → Epi (app' φ 2)) := by
  constructor
  · have h₀' : Epi (app' φ 0) := inferInstance
    have h₄' : Mono (app' φ 4) := inferInstance
    exact Abelian.isIso_of_epi_of_isIso_of_isIso_of_mono
      (hR₁ := hA) (hR₂ := hB) (φ := φ) h₀' inferInstance inferInstance h₄'
  constructor
  · intro h₀' h₁' h₃'
    exact Abelian.mono_of_epi_of_mono_of_mono (δlastFunctor.map φ)
      (A.exact_iff_δlast.1 hA).1 (B.exact_iff_δlast.1 hB).1 h₀' h₁' h₃'
  · intro h₄' h₁' h₃'
    exact Abelian.epi_of_epi_of_epi_of_mono (δ₀Functor.map φ)
      (A.exact_iff_δ₀.1 hA).2 (B.exact_iff_δ₀.1 hB).2 h₁' h₃' h₄'

/-- The injective half of the five lemma, under the isomorphism hypotheses
stated in the exercise. -/
@[book_ref "extA-exer-five-injective"]
theorem fiveLemmaInjectiveHalf
    (hA : A.Exact) (hB : B.Exact)
    [IsIso (app' φ 0)] [IsIso (app' φ 1)]
    [IsIso (app' φ 3)] : Mono (app' φ 2) := by
  have h₀' : Epi (app' φ 0) := inferInstance
  have h₁' : Mono (app' φ 1) := inferInstance
  have h₃' : Mono (app' φ 3) := inferInstance
  exact Abelian.mono_of_epi_of_mono_of_mono (δlastFunctor.map φ)
    (A.exact_iff_δlast.1 hA).1 (B.exact_iff_δlast.1 hB).1 h₀' h₁' h₃'

end FiveLemma

universe u₁ u₂ u₃ v₁ v₂ v₃

section TwoCategory

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]

/-- Horizontal composition, with its component written using the left
factorization through `G(α_X)`.  Naturality of `β` identifies this with
the usual `NatTrans.hcomp` component. -/
@[book_ref "extA-def-vh-comp"]
def horizontalComposite {F F' : C ⥤ D} {G G' : D ⥤ E}
    (α : F ⟶ F') (β : G ⟶ G') : F ⋙ G ⟶ F' ⋙ G' where
  app X := G.map (α.app X) ≫ β.app (F'.obj X)
  naturality X Y f := by cat_disch

theorem horizontalComposite_app {F F' : C ⥤ D} {G G' : D ⥤ E}
    (α : F ⟶ F') (β : G ⟶ G') (X : C) :
    (horizontalComposite α β).app X = G.map (α.app X) ≫ β.app (F'.obj X) := rfl

theorem verticalComposition_app {F G H : C ⥤ D}
    (α : F ⟶ G) (β : G ⟶ H) (X : C) :
    (α ≫ β).app X = α.app X ≫ β.app X := NatTrans.comp_app α β X

theorem horizontalComposite_eq_hcomp {F F' : C ⥤ D} {G G' : D ⥤ E}
    (α : F ⟶ F') (β : G ⟶ G') : horizontalComposite α β = α ◫ β := by
  ext X
  rw [horizontalComposite_app, NatTrans.hcomp_app]
  exact β.naturality (α.app X)

/-- Interchange between vertical and horizontal composition of natural
transformations. -/
@[book_ref "extA-thm-interchange"]
theorem interchangeLaw {F F' F'' : C ⥤ D} {G G' G'' : D ⥤ E}
    (α : F ⟶ F') (α' : F' ⟶ F'') (β : G ⟶ G') (β' : G' ⟶ G'') :
    (α ≫ α') ◫ (β ≫ β') = (α ◫ β) ≫ (α' ◫ β') :=
  NatTrans.exchange α α' β β'

/-- Left and right whiskering are the horizontal composites with identity
transformations. -/
@[book_ref "extA-exer-whiskering"]
theorem whiskeringIsHorizontalComposition
    {B : Type u₁} [Category.{v₁} B] {F F' : C ⥤ D}
    {H : B ⥤ C} {K : D ⥤ E} (α : F ⟶ F') :
    (𝟙 H ◫ α = Functor.whiskerLeft H α) ∧
      (α ◫ 𝟙 K = Functor.whiskerRight α K) := by
  constructor
  · exact Functor.id_hcomp H α
  · exact Functor.hcomp_id α K

end TwoCategory

universe u₄ v₄

section PresheafElements

variable {C : Type u₄} [Category.{v₄} C]

/-- For a presheaf `P`, its category of elements is the opposite of
Mathlib's covariant category of elements for `P : Cᵒᵖ ⥤ Type`.  This
opposite restores the textbook's arrows `c ⟶ c'` with `P(f)(x') = x`. -/
@[book_ref "extA-def-elements"]
abbrev CategoryOfElements (P : Cᵒᵖ ⥤ Type v₄) := P.Elementsᵒᵖ

/-- The projection from the category of elements of a presheaf to `C`. -/
@[book_ref "extA-def-elements"]
def elementsProjection (P : Cᵒᵖ ⥤ Type v₄) : CategoryOfElements P ⥤ C where
  obj e := e.unop.obj.unop
  map f := ((Functor.Elements.π P).map f.unop).unop
  map_id e := by simp
  map_comp f g := by simp

/-- The element `(c,x)` of a presheaf, viewed as an object of its
category of elements. -/
def presheafElement (P : Cᵒᵖ ⥤ Type v₄) (c : C)
    (x : P.obj (Opposite.op c)) : CategoryOfElements P :=
  Opposite.op (Functor.elementsMk P (Opposite.op c) x)

/-- A map `f : c ⟶ c'` with `P(f)(x') = x` is a morphism
`(c,x) ⟶ (c',x')` in the presheaf category of elements. -/
def presheafElementHom (P : Cᵒᵖ ⥤ Type v₄) {c c' : C}
    {x : P.obj (Opposite.op c)} {x' : P.obj (Opposite.op c')}
    (f : c ⟶ c') (h : P.map f.op x' = x) :
    presheafElement P c x ⟶ presheafElement P c' x' :=
  (Functor.Elements.homMk (F := P)
    (x := Functor.elementsMk P (Opposite.op c') x')
    (y := Functor.elementsMk P (Opposite.op c) x) f.op h).op

@[simp]
theorem elementsProjection_map_presheafElementHom (P : Cᵒᵖ ⥤ Type v₄)
    {c c' : C} {x : P.obj (Opposite.op c)} {x' : P.obj (Opposite.op c')}
    (f : c ⟶ c') (h : P.map f.op x' = x) :
    (elementsProjection P).map (presheafElementHom P f h) = f := rfl

/-- The projection from the category of elements of a presheaf is faithful. -/
theorem elementsProjection_faithful (P : Cᵒᵖ ⥤ Type v₄) :
    (elementsProjection P).Faithful where
  map_injective {X Y} f g h := by
    apply Quiver.Hom.unop_inj
    apply Functor.Elements.hom_ext
    exact congrArg (fun m => m.hom) ((Functor.Elements.π P).map_injective (by
      apply Quiver.Hom.unop_inj
      simpa [elementsProjection] using h))

/-- The colimit cocone over the opposite category of elements has one
representable presheaf for every `(c,x)`, with its leg classified by `x`.
Mathlib uses `ULift` to place hom-types in the chosen universe; its values
are canonically equivalent to the ordinary Yoneda presheaves. -/
@[book_ref "extA-thm-presheaf-colimit"]
def presheafColimitOfRepresentables (P : Cᵒᵖ ⥤ Type v₄) :
    IsColimit (Presheaf.coconeOfRepresentable.{v₄} P) :=
  Presheaf.colimitOfRepresentable.{v₄} P

/-- A representable presheaf's category of elements is equivalent to the
slice category over its representing object. -/
@[book_ref "extA-exer-representable-elements"]
def representableElementsEquivalence (c : C) :
    CategoryOfElements (yoneda.obj c) ≌ Over c where
  functor.obj e := Over.mk e.unop.val
  functor.map f := Over.homMk f.unop.hom.unop (by
    simpa using f.unop.map_val)
  inverse.obj U :=
    Opposite.op (Functor.elementsMk (yoneda.obj c) (Opposite.op U.left) U.hom)
  inverse.map {U V} f :=
    (Functor.Elements.homMk (F := yoneda.obj c)
      (x := Functor.elementsMk (yoneda.obj c) (Opposite.op V.left) V.hom)
      (y := Functor.elementsMk (yoneda.obj c) (Opposite.op U.left) U.hom)
      f.left.op (by simp [yoneda])).op
  unitIso := NatIso.ofComponents (fun e =>
    Iso.op (Functor.Elements.isoMk (Iso.refl _))) (fun _ => Quiver.Hom.unop_inj (by cat_disch))
  counitIso := NatIso.ofComponents (fun U => Over.isoMk (Iso.refl _))

/-- Under this equivalence the projection from elements agrees with the
slice-domain functor. -/
theorem representableElements_projection (c : C) :
    (representableElementsEquivalence c).functor ⋙ Over.forget c = elementsProjection (yoneda.obj c) := by
  rfl

end PresheafElements

end Categories.CategoricalFoundations

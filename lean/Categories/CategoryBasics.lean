module

public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.NatTrans
public import Mathlib.CategoryTheory.Iso
public import Mathlib
public meta import WebMeta


/-
Copyright: Part II notes.
-/

@[expose]
public section

/-!
# Categories, functors, natural transformations

Elementary consequences of the definitions, stated over arbitrary categories so
that they apply to `TypeCat`, `Grp`, `MonCat`, `Pos` and every other instance.
-/

namespace Categories.CategoryBasics

open _root_.CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

-- BEGIN: co2-categories
/-- The identity is the identity for composition on the left; `CategoryStruct.id X`
is the Lean spelling of the identity morphism on `X`. -/
theorem id_comp' {X Y : C} (f : X ⟶ Y) : CategoryStruct.id X ≫ f = f :=
  Category.id_comp f

/-- The identity is the identity for composition on the right. -/
theorem comp_id' {X Y : C} (f : X ⟶ Y) : f ≫ CategoryStruct.id Y = f :=
  Category.comp_id f

/-- Composition is associative. -/
theorem comp_assoc' {W X Y Z : C} (f : W ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (f ≫ g) ≫ h = f ≫ (g ≫ h) :=
  Category.assoc f g h

/-- The identity morphism is an isomorphism: `Iso` packages a morphism together
with its inverse, and here both fields are the identity. -/
def iso_refl' (X : C) : X ≅ X :=
  Iso.refl X

/-- A morphism inverse to `f` on both sides is the inverse of `f`, so inverses
are unique. The proof is the element-free calculation of the text: the inverse is
squeezed between two identities. -/
theorem inv_unique {X Y : C} {f : X ⟶ Y} {g h : Y ⟶ X}
    (hg : f ≫ g = CategoryStruct.id X) (hh : h ≫ f = CategoryStruct.id Y) :
    g = h :=
  calc g = CategoryStruct.id Y ≫ g := (Category.id_comp g).symm
    _ = (h ≫ f) ≫ g := by rw [hh]
    _ = h ≫ (f ≫ g) := Category.assoc h f g
    _ = h ≫ CategoryStruct.id X := by rw [hg]
    _ = h := Category.comp_id h
-- END: co2-categories

end Categories.CategoryBasics



@[expose] public section

/-!
# Chapter 1: Categories and Morphisms

The categorical structures and elementary results in this module use Mathlib's
category theory API. Commutative diagrams are represented directly by finite
directed graphs, their paths, and the induced morphisms in the target category.
-/

namespace Categories.CategoryBasics

open CategoryTheory
open CategoryTheory.Limits
open Opposite

universe u v w z

/-! ## Categories and standard examples -/

/-- The data and laws of a category on the object type `C`, packaged by Mathlib's
`Category` typeclass. -/
@[book_ref "co2-def-category"]
abbrev CategoryData (C : Type u) := Category.{v} C

/-- The category of small types, with functions as its morphisms. -/
@[book_ref "co2-ex-set", instance_reducible]
def setCategory : Category (Type u) := CategoryTheory.types

/-- The category associated with a preorder has at most one arrow between any
fixed pair of objects. -/
@[book_ref "co2-ex-poset"]
theorem preorderHomsAreSubsingleton (P : Type u) [Preorder P] (x y : P) :
    Subsingleton (x ⟶ y) := by
  infer_instance

/-- In the preorder category, a hom exists exactly when the corresponding order
relation holds. -/
@[book_ref "co2-ex-poset"]
theorem preorderHomNonemptyIffLe (P : Type u) [Preorder P] (x y : P) :
    Nonempty (x ⟶ y) ↔ x ≤ y := by
  constructor
  · rintro ⟨f⟩
    exact f.down.down
  · intro h
    exact ⟨⟨⟨h⟩⟩⟩

/-- Initial objects in a preorder category are exactly its least elements. -/
@[book_ref "co2-ex-initial-terminal" "co2-exer-initial-terminal"]
theorem preorderInitialIffLeast (P : Type u) [Preorder P] (x : P) :
    Nonempty (IsInitial x) ↔ ∀ y, x ≤ y := by
  constructor
  · rintro ⟨hx⟩ y
    exact (hx.to y).down.down
  · intro h
    let hUnique : ∀ y : P, Unique (x ⟶ y) := fun y =>
      { default := ⟨⟨h y⟩⟩
        uniq := by intro f; exact Subsingleton.elim _ _ }
    exact ⟨IsInitial.ofUnique x (h := hUnique)⟩

/-- Terminal objects in a preorder category are exactly its greatest elements. -/
@[book_ref "co2-ex-initial-terminal" "co2-exer-initial-terminal"]
theorem preorderTerminalIffGreatest (P : Type u) [Preorder P] (x : P) :
    Nonempty (IsTerminal x) ↔ ∀ y, y ≤ x := by
  constructor
  · rintro ⟨hx⟩ y
    exact (hx.from y).down.down
  · intro h
    let hUnique : ∀ y : P, Unique (y ⟶ x) := fun y =>
      { default := ⟨⟨h y⟩⟩
        uniq := by intro f; exact Subsingleton.elim _ _ }
    exact ⟨IsTerminal.ofUnique x (h := hUnique)⟩

/-- A finite directed graph, with finite vertex and edge types. -/
structure FiniteGraph where
  Vertex : Type u
  [vertexFintype : Fintype Vertex]
  Edge : Vertex → Vertex → Type v
  [edgeFintype : ∀ x y, Fintype (Edge x y)]

attribute [instance] FiniteGraph.vertexFintype FiniteGraph.edgeFintype

/-- A path in a directed graph, including the empty path at each vertex. -/
inductive GraphPath (G : FiniteGraph.{u, v}) : G.Vertex → G.Vertex → Type (max u v) where
  | nil (x : G.Vertex) : GraphPath G x x
  | cons {x y z : G.Vertex} (e : G.Edge x y) (p : GraphPath G y z) : GraphPath G x z

namespace GraphPath

/-- Concatenation of paths in their order of traversal. -/
def comp {G : FiniteGraph.{u, v}} {x y z : G.Vertex} :
    GraphPath G x y → GraphPath G y z → GraphPath G x z
  | .nil _, q => q
  | .cons e p, q => .cons e (comp p q)

end GraphPath

/-- A diagram assigns an object to each vertex and a morphism to each edge. -/
@[book_ref "co2-def-commutative-diagram"]
structure Diagram (G : FiniteGraph.{u, v}) (C : Type w) [Category.{z} C] where
  obj : G.Vertex → C
  edge : ∀ {x y : G.Vertex}, G.Edge x y → Quiver.Hom (obj x) (obj y)

namespace Diagram

/-- The morphism obtained by composing the edge maps along a path; the empty path
maps to the identity. -/
def mapPath {G : FiniteGraph.{u, v}} {C : Type w} [Category.{z} C]
    (D : Diagram G C) : {x y : G.Vertex} → GraphPath G x y → Quiver.Hom (D.obj x) (D.obj y)
  | _, _, .nil _ => CategoryStruct.id _
  | _, _, .cons e p => D.edge e ≫ D.mapPath p

/-- A diagram commutes when every pair of parallel paths has equal composites. -/
@[book_ref "co2-def-commutative-diagram"]
def Commutes {G : FiniteGraph.{u, v}} {C : Type w} [Category.{z} C] (D : Diagram G C) : Prop :=
  ∀ {x y : G.Vertex} (p q : GraphPath G x y), D.mapPath p = D.mapPath q

theorem mapPath_comp {G : FiniteGraph.{u, v}} {C : Type w} [Category.{z} C]
    (D : Diagram G C) {x y z : G.Vertex} (p : GraphPath G x y) (q : GraphPath G y z) :
    D.mapPath (GraphPath.comp p q) = D.mapPath p ≫ D.mapPath q := by
  induction p with
  | nil x => simp [GraphPath.comp, mapPath]
  | cons e p ih => simp [GraphPath.comp, mapPath, ih, Category.assoc]

end Diagram

/-! ## One-object categories -/

/-- The sole object in a category constructed from a monoid. -/
inductive OneObject (M : Type u) : Type u where
  | star : OneObject M

/-- Composition in the one-object category is monoid multiplication in the
categorical order: `f ≫ g` corresponds to `g * f`. -/
@[book_ref "co2-ex-monoid"]
instance oneObjectCategory {M : Type u} [Monoid M] : Category (OneObject M) where
  Hom _ _ := M
  id _ := 1
  comp f g := g * f
  id_comp := by intro X Y f; simp
  comp_id := by intro X Y f; simp
  assoc := by intro W X Y Z f g h; simp [mul_assoc]

/-- A group, represented by its carrier and group structure, is an object in the
category of groups constructed below. -/
@[book_ref "co2-ex-grp"]
structure GroupObject where
  carrier : Type u
  group : Group carrier

attribute [instance] GroupObject.group

/-- Group homomorphisms are the arrows in the category of groups. -/
@[book_ref "co2-ex-grp", instance_reducible]
instance groupObjectCategory : Category.{u} GroupObject where
  Hom G H := G.carrier →* H.carrier
  id G := MonoidHom.id G.carrier
  comp f g := g.comp f
  id_comp := by intro X Y f; ext x; rfl
  comp_id := by intro X Y f; ext x; rfl
  assoc := by intro W X Y Z f g h; ext x; rfl

instance groupObjectConcreteCategory : ConcreteCategory GroupObject
    (fun G H => G.carrier →* H.carrier) where
  hom := fun f => f
  ofHom := fun f => f
  hom_ofHom := by intros; rfl
  ofHom_hom := by intros; rfl
  id_apply := by intro G x; rfl
  comp_apply := by intro G H K f g x; rfl

def groupHom {G H : GroupObject} (f : G ⟶ H) : G.carrier →* H.carrier :=
  ConcreteCategory.hom (C := GroupObject) f

def groupHomArrow {G H : GroupObject} (f : G.carrier →* H.carrier) : G ⟶ H :=
  ConcreteCategory.ofHom (C := GroupObject) f

/-- The trivial one-element group, regarded as an object of the group category. -/
abbrev trivialGroupObject : GroupObject := ⟨PUnit.{u + 1}, inferInstance⟩

instance uniqueHomFromTrivialGroup (G : GroupObject) : Unique (trivialGroupObject ⟶ G) where
  default := groupHomArrow
    { toFun := fun _ => 1, map_one' := by simp, map_mul' := by intro x y; simp }
  uniq f := by
    apply ConcreteCategory.hom_ext (C := GroupObject)
    intro x
    have hx : x = (PUnit.unit : PUnit.{u + 1}) := Subsingleton.elim _ _
    rw [hx]
    change groupHom f (PUnit.unit : PUnit.{u + 1}) = 1
    exact map_one (groupHom f)

instance uniqueHomToTrivialGroup (G : GroupObject) : Unique (G ⟶ trivialGroupObject) where
  default := groupHomArrow
    { toFun := fun _ => PUnit.unit, map_one' := by simp, map_mul' := by intro x y; simp }
  uniq f := by
    apply ConcreteCategory.hom_ext (C := GroupObject)
    intro x
    exact Subsingleton.elim _ _

/-- In the category of groups, isomorphisms are precisely bijective group
homomorphisms. -/
@[book_ref "co2-ex-iso"]
theorem groupIsoIffBijective {G H : GroupObject} (f : G ⟶ H) :
    IsIso f ↔ Function.Bijective (groupHom f) := by
  constructor
  · intro hf
    rcases hf.out with ⟨g, hfg, hgf⟩
    constructor
    · intro x y hxy
      have hx : groupHom g (groupHom f x) = x := by
        have h := congrArg (fun k : G ⟶ G => groupHom k x) hfg
        simpa [groupHom, CategoryTheory.ConcreteCategory.comp_apply,
          CategoryTheory.ConcreteCategory.id_apply] using h
      have hy : groupHom g (groupHom f y) = y := by
        have h := congrArg (fun k : G ⟶ G => groupHom k y) hfg
        simpa [groupHom, CategoryTheory.ConcreteCategory.comp_apply,
          CategoryTheory.ConcreteCategory.id_apply] using h
      calc
        x = groupHom g (groupHom f x) := hx.symm
        _ = groupHom g (groupHom f y) := congrArg (groupHom g) hxy
        _ = y := hy
    · intro y
      refine ⟨groupHom g y, ?_⟩
      have h := congrArg (fun k : H ⟶ H => groupHom k y) hgf
      simpa [groupHom, CategoryTheory.ConcreteCategory.comp_apply,
        CategoryTheory.ConcreteCategory.id_apply] using h
  · intro hf
    let e : G.carrier ≃* H.carrier := MulEquiv.ofBijective (groupHom f) hf
    let inv : H ⟶ G := groupHomArrow e.symm.toMonoidHom
    refine IsIso.mk ⟨inv, ?_, ?_⟩
    · apply ConcreteCategory.hom_ext (C := GroupObject)
      intro x
      change groupHom inv (groupHom f x) = x
      exact e.symm_apply_apply x
    · apply ConcreteCategory.hom_ext (C := GroupObject)
      intro y
      change groupHom f (groupHom inv y) = y
      exact e.apply_symm_apply y

/-- The endomorphisms of any object form a monoid under composition. -/
@[book_ref "co2-exer-monoid", instance_reducible]
def endomorphismsFormMonoid {C : Type u} [Category.{v} C] (X : C) :
    Monoid (End X) := inferInstance

/-! ## Commutative squares in `Set` -/

def squareF (n : ℤ) : ℤ := n + 1
def squareG (n : ℤ) : ℤ := 2 * n
def squareH (n : ℤ) : ℤ := 2 * n
def squareK (n : ℤ) : ℤ := n + 2
def squareKBad (n : ℤ) : ℤ := n + 1

/-- The square with `f(n)=n+1`, `g(n)=h(n)=2n`, and `k(n)=n+2` commutes in
`Set`. -/
@[book_ref "co2-ex-commuting-square"]
theorem integerSquareCommutes : squareH ∘ squareF = squareK ∘ squareG := by
  funext n
  simp [squareF, squareG, squareH, squareK]
  ring

/-- Replacing the bottom map by `n ↦ n+1` gives a well-typed but non-commuting
square. -/
@[book_ref "co2-ex-commuting-square"]
theorem modifiedIntegerSquareDoesNotCommute : squareH ∘ squareF ≠ squareKBad ∘ squareG := by
  intro h
  have h0 := congrFun h 0
  norm_num [squareF, squareG, squareH, squareKBad] at h0

/-! ## Isomorphisms -/

/-- A morphism is an isomorphism precisely when it has a two-sided inverse. -/
@[book_ref "co2-def-iso"]
def IsIsomorphism {C : Type u} [Category.{v} C] {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y

/-- A category is a groupoid when every morphism is an isomorphism. -/
@[book_ref "co2-def-iso"]
def IsGroupoid (C : Type u) [Category.{v} C] : Prop :=
  ∀ {X Y : C} (f : X ⟶ Y), IsIsomorphism f

/-- Two two-sided inverses of the same morphism agree. -/
@[book_ref "co2-prop-inverse-unique"]
theorem inverseUnique {C : Type u} [Category.{v} C] {X Y : C} {f : X ⟶ Y}
    {g h : Y ⟶ X} (f_g : f ≫ g = 𝟙 X) (_g_f : g ≫ f = 𝟙 Y)
    (_f_h : f ≫ h = 𝟙 X) (h_f : h ≫ f = 𝟙 Y) : g = h := by
  calc
    g = 𝟙 Y ≫ g := by simp
    _ = (h ≫ f) ≫ g := by rw [h_f]
    _ = h ≫ (f ≫ g) := by rw [Category.assoc]
    _ = h ≫ 𝟙 X := by rw [f_g]
    _ = h := by simp

/-- Isomorphism of objects is an equivalence relation. -/
@[book_ref "co2-exer-iso-equiv"]
def isomorphicSetoid (C : Type u) [Category.{v} C] : Setoid C where
  r X Y := Nonempty (X ≅ Y)
  iseqv := {
    refl := fun X => ⟨Iso.refl X⟩,
    symm := by rintro X Y ⟨e⟩; exact ⟨e.symm⟩,
    trans := by rintro X Y Z ⟨e⟩ ⟨f⟩; exact ⟨e.trans f⟩
  }

/-- In `Set`, a morphism is an isomorphism exactly when its underlying function is
bijective. -/
@[book_ref "co2-ex-iso"]
theorem setIsoIffBijective {X Y : Type u} (f : X ⟶ Y) :
    IsIso f ↔ Function.Bijective (ConcreteCategory.hom f) :=
  CategoryTheory.isIso_iff_bijective f

/-! ## Opposite categories -/

/-- The opposite category retains the objects and reverses the direction of
morphisms. -/
@[book_ref "co2-def-opposite"]
abbrev OppositeCategory (C : Type u) := Cᵒᵖ

/-- Morphisms from `op X` to `op Y` are precisely morphisms from `Y` to `X`. -/
@[book_ref "co2-def-opposite"]
def oppositeHomEquiv {C : Type u} [Category.{v} C] (X Y : C) :
    (Opposite.op X ⟶ Opposite.op Y) ≃ (Y ⟶ X) :=
  CategoryTheory.opEquiv (Opposite.op X) (Opposite.op Y)

/-- In the opposite of a preorder, an arrow from `op x` to `op y` is exactly an
arrow from `y` to `x` in the original preorder. -/
@[book_ref "co2-ex-opposite"]
theorem oppositePreorderArrowsReverse (P : Type u) [Preorder P] (x y : P) :
    Nonempty (Opposite.op x ⟶ Opposite.op y) ↔ Nonempty (y ⟶ x) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨oppositeHomEquiv x y f⟩
  · rintro ⟨f⟩
    exact ⟨(oppositeHomEquiv x y).symm f⟩

/-! ## Initial and terminal objects -/

/-- An initial object has exactly one morphism to every object. -/
@[book_ref "co2-def-initial-terminal"]
abbrev InitialObject {C : Type u} [Category.{v} C] (X : C) := Limits.IsInitial X

/-- A terminal object has exactly one morphism from every object. -/
@[book_ref "co2-def-initial-terminal"]
abbrev TerminalObject {C : Type u} [Category.{v} C] (X : C) := Limits.IsTerminal X

/-- An object is a zero object when it is both initial and terminal. -/
@[book_ref "co2-def-initial-terminal"]
def IsZeroObject {C : Type u} [Category.{v} C] (X : C) : Prop :=
  Nonempty (Limits.IsInitial X) ∧ Nonempty (Limits.IsTerminal X)

/-- The trivial group is both initial and terminal in the category of groups. -/
@[book_ref "co2-ex-initial-terminal"]
theorem trivialGroupIsZeroObject : IsZeroObject trivialGroupObject := by
  exact ⟨⟨IsInitial.ofUnique trivialGroupObject⟩, ⟨IsTerminal.ofUnique trivialGroupObject⟩⟩

/-- Any two initial objects are connected by exactly one isomorphism. -/
@[book_ref "co2-prop-initial-terminal-unique" "co2-exer-initial-terminal"]
theorem initialObjectsUniqueUpToUniqueIso {C : Type u} [Category.{v} C] {I I' : C}
    (hI : Limits.IsInitial I) (hI' : Limits.IsInitial I') : ∃! _e : I ≅ I', True := by
  refine ⟨hI.uniqueUpToIso hI', trivial, ?_⟩
  intro e _
  apply Iso.ext
  exact hI.hom_ext e.hom (hI.uniqueUpToIso hI').hom

/-- Any two terminal objects are connected by exactly one isomorphism. -/
@[book_ref "co2-prop-initial-terminal-unique" "co2-exer-initial-terminal"]
theorem terminalObjectsUniqueUpToUniqueIso {C : Type u} [Category.{v} C] {T T' : C}
    (hT : Limits.IsTerminal T) (hT' : Limits.IsTerminal T') : ∃! _e : T ≅ T', True := by
  refine ⟨hT.uniqueUpToIso hT', trivial, ?_⟩
  intro e _
  apply Iso.ext
  exact (hT'.hom_ext (hT.uniqueUpToIso hT').hom e.hom).symm

/-! ## Mono and epi -/

/-- A morphism is mono when it cancels on the left under composition. -/
@[book_ref "co2-def-mono-epi"]
def IsMonomorphism {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B) : Prop :=
  ∀ ⦃X : C⦄ (g h : X ⟶ A), g ≫ f = h ≫ f → g = h

/-- A morphism is epi when it cancels on the right under composition. -/
@[book_ref "co2-def-mono-epi"]
def IsEpimorphism {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B) : Prop :=
  ∀ ⦃X : C⦄ (g h : B ⟶ X), f ≫ g = f ≫ h → g = h

/-- In `Set`, monomorphisms are injective functions. -/
@[book_ref "co2-ex-mono-epi-thin"]
theorem setMonoIffInjective {X Y : Type u} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective (ConcreteCategory.hom f) :=
  CategoryTheory.mono_iff_injective f

/-- In `Set`, epimorphisms are surjective functions. -/
@[book_ref "co2-ex-mono-epi-thin"]
theorem setEpiIffSurjective {X Y : Type u} (f : X ⟶ Y) :
    Epi f ↔ Function.Surjective (ConcreteCategory.hom f) :=
  CategoryTheory.epi_iff_surjective f

/-- In a thin category, every morphism is both mono and epi. -/
@[book_ref "co2-ex-mono-epi-thin"]
theorem arrowsInThinCategoriesAreMonoAndEpi {C : Type u} [Category.{v} C]
    [∀ X Y : C, Subsingleton (X ⟶ Y)] {A B : C} (f : A ⟶ B) :
    IsMonomorphism f ∧ IsEpimorphism f := by
  constructor <;> intro X g h _ <;> exact Subsingleton.elim _ _

/-- Monicity in a category is equivalent to epicity of the reversed arrow in the
opposite category. -/
@[book_ref "co2-exer-dual-mono"]
theorem monoIffOppositeEpi {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B) :
    IsMonomorphism f ↔ IsEpimorphism f.op := by
  constructor
  · intro hf Z g h hcomp
    let e := CategoryTheory.opEquiv (Opposite.op A) Z
    have hfg : g.unop ≫ f = h.unop ≫ f := by
      simpa [CategoryTheory.opEquiv] using
        congrArg (CategoryTheory.opEquiv (Opposite.op B) Z) hcomp
    apply e.injective
    simpa [e, CategoryTheory.opEquiv] using hf (g.unop) (h.unop) hfg
  · intro hf Z g h hcomp
    let e := CategoryTheory.opEquiv (Opposite.op A) (Opposite.op Z)
    have hg : (e.symm g).unop = g := by
      change e (e.symm g) = g
      exact e.apply_symm_apply g
    have hh' : (e.symm h).unop = h := by
      change e (e.symm h) = h
      exact e.apply_symm_apply h
    have hfg : f.op ≫ e.symm g = f.op ≫ e.symm h := by
      apply (CategoryTheory.opEquiv (Opposite.op B) (Opposite.op Z)).injective
      change (e.symm g).unop ≫ f = (e.symm h).unop ≫ f
      rw [hg, hh']
      exact hcomp
    have hh : e.symm g = e.symm h := hf (X := Opposite.op Z) (e.symm g) (e.symm h) hfg
    have hgh := congrArg e hh
    simpa [e, CategoryTheory.opEquiv] using hgh

/-! ## Set examples of initial and terminal objects -/

/-- The empty type is initial in the category of small types. -/
@[book_ref "co2-ex-initial-terminal"]
def emptyTypeIsInitial : IsInitial (PEmpty : Type u) := by
  letI : ∀ Y : Type u, Unique ((PEmpty : Type u) ⟶ Y) := fun Y =>
    { default := TypeCat.ofHom (fun x => nomatch x)
      uniq := by intro f; ext x; exact PEmpty.elim x }
  exact IsInitial.ofUnique _

/-- Every singleton type is terminal in the category of small types. -/
@[book_ref "co2-ex-initial-terminal"]
def singletonTypeIsTerminal (X : Type u) [Unique X] : IsTerminal X := by
  letI : ∀ Y : Type u, Unique (Y ⟶ X) := fun Y =>
    { default := TypeCat.ofHom (fun _ => default)
      uniq := by intro f; ext y; exact Subsingleton.elim _ _ }
  exact IsTerminal.ofUnique _

/-- The empty type and a singleton type are not isomorphic. -/
@[book_ref "co2-ex-initial-terminal"]
theorem emptyNotIsoSingleton : ¬ Nonempty ((PEmpty : Type u) ≅ (PUnit : Type u)) := by
  rintro ⟨e⟩
  cases e.inv PUnit.unit

/-- The category of small types has no object that is both initial and terminal. -/
@[book_ref "co2-ex-initial-terminal"]
theorem setHasNoZeroObject (X : Type u) : ¬ IsZeroObject X := by
  rintro ⟨⟨hI⟩, ⟨hT⟩⟩
  exact PEmpty.elim
    ((ConcreteCategory.hom (hI.to PEmpty))
      ((ConcreteCategory.hom (hT.from PUnit)) PUnit.unit))

/-! ## Formalized exercise -/

/-- The isomorphism relation on the objects of a category is reflexive, symmetric,
and transitive, without choosing a canonical inverse for each morphism. -/
@[book_ref "co2-exer-iso-equiv"]
theorem isomorphismRelationIsEquivalence (C : Type u) [Category.{v} C] :
    Equivalence (fun X Y : C => Nonempty (X ≅ Y)) := by
  constructor
  · intro X; exact ⟨Iso.refl X⟩
  · rintro X Y ⟨e⟩; exact ⟨e.symm⟩
  · rintro X Y Z ⟨e⟩ ⟨f⟩; exact ⟨e.trans f⟩

/-- A group homomorphism is mono in the category of groups exactly when it is
injective on the underlying carriers. -/
@[book_ref "co2-exer-mono-grp"]
theorem groupMonoIffInjective {G H : GroupObject} (f : G ⟶ H) :
    Mono f ↔ Function.Injective (groupHom f) := by
  constructor
  · intro hf a b hab
    let K := (groupHom f).ker
    let Kobj : GroupObject := ⟨K, inferInstance⟩
    let incl : Kobj ⟶ G := groupHomArrow K.subtype
    let trivialHom : K →* G.carrier :=
      { toFun := fun _ => 1
        map_one' := by simp
        map_mul' := by intro x y; simp }
    let trivial : Kobj ⟶ G := groupHomArrow trivialHom
    have hcomp : incl ≫ f = trivial ≫ f := by
      apply ConcreteCategory.hom_ext (C := GroupObject)
      intro x
      have hx : groupHom f (K.subtype x) = 1 := (MonoidHom.mem_ker).1 x.property
      change groupHom f (K.subtype x) = groupHom f 1
      rw [hx]
      simp
    have hEq : incl = trivial := hf.right_cancellation incl trivial hcomp
    have hker : a * b⁻¹ ∈ K := by
      rw [MonoidHom.mem_ker]
      simp [map_mul, map_inv, hab]
    let x : K := ⟨a * b⁻¹, hker⟩
    have hOne : (a * b⁻¹) = 1 := by
      have h := congrArg (fun k : Kobj ⟶ G => groupHom k x) hEq
      change x.val = 1 at h
      exact h
    calc
      a = (a * b⁻¹) * b := by group
      _ = 1 * b := by rw [hOne]
      _ = b := by simp
  · intro hinj
    refine ⟨?_⟩
    intro X g h hgh
    apply ConcreteCategory.hom_ext (C := GroupObject)
    intro x
    apply hinj
    have heq := congrArg (fun k : X ⟶ H => groupHom k x) hgh
    simpa [groupHom, CategoryTheory.ConcreteCategory.comp_apply] using heq

end Categories.CategoryBasics

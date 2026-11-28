module

public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.Monad.Algebra
public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib
public meta import WebMeta


/-
Copyright: Part II notes.
-/

@[expose]
public section

/-!
# Monads and their algebras

Formal companion to the *Monads and Their Algebras* extended note. Mathlib
defines a monad as a monoid in the endomorphism category of `C`: a functor `T`
with natural transformations `η : 𝟙 ⟶ T` and `μ : T ⋙ T ⟶ T` satisfying the
unit and associativity axioms. Its Eilenberg–Moore algebras are the objects on
which `T` acts, and the free–forgetful adjunction `T.free ⊣ T.forget` is the
resolution of `T` that the note describes.

The displayed region records the algebra structure, its morphisms, the free and
forgetful functors, and proves the small compatibility lemma used in the prose:
for a morphism of algebras, the unit of the monad followed by the structure map
recovers the underlying morphism.
-/

namespace Categories.Monads

open _root_.CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C]

-- BEGIN: extD-monads
-- An Eilenberg–Moore algebra for a monad `T` is an object `A` with a structure
-- map `a : T.obj A ⟶ A` satisfying the unit axiom `η_A ≫ a = 𝟙 A` and the
-- associativity axiom `μ_A ≫ a = T.map a ≫ a`.
#check @Monad.Algebra

-- A morphism of algebras is a morphism `f : A.A ⟶ B.A` compatible with the
-- structure maps: `T.map f ≫ B.a = A.a ≫ f`.
#check @Monad.Algebra.Hom

-- The free–forgetful adjunction of the Eilenberg–Moore category.
#check @Monad.forget
#check @Monad.free
#check @Monad.adj

/-- For a morphism of algebras `f : X ⟶ Y`, the unit of the monad applied to the
carrier of `X`, followed by the structure map of `Y`, recovers the underlying
morphism of `f`. This is the unit axiom read through the naturality of `η`. -/
theorem hom_unit_comp {T : Monad C} {X Y : T.Algebra} (f : X ⟶ Y) :
    T.η.app X.A ≫ (T : C ⥤ C).map f.f ≫ Y.a = f.f := by
  rw [← Category.assoc, ← T.η.naturality f.f]
  simp [Category.assoc, Y.unit]
-- END: extD-monads

end Categories.Monads



@[expose] public section

set_option autoImplicit false
set_option linter.style.haveILetI false

universe v₁ u₁ u₂

namespace Categories.Monads

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₁} D]

/-- The split-fork condition used in Beck's criterion, written with its four equations. -/
@[book_ref "extD-thm-monadicity"]
def USplitPair {A B : D} (U : D ⥤ C) (f g : A ⟶ B) : Prop :=
  ∃ (Z : C) (e : U.obj B ⟶ Z) (s : U.obj B ⟶ U.obj A) (t : Z ⟶ U.obj B),
    U.map f ≫ e = U.map g ≫ e ∧ t ≫ e = 𝟙 Z ∧
      s ≫ U.map f = 𝟙 (U.obj B) ∧ s ≫ U.map g = e ≫ t

/-- The textbook's choice of splitting arrow corresponds to Mathlib's split-pair predicate after
reversing the parallel-pair order. -/
theorem uSplitPair_iff_mathlib {A B : D} (U : D ⥤ C) (f g : A ⟶ B) :
    USplitPair U f g ↔ U.IsSplitPair g f := by
  constructor
  · rintro ⟨Z, e, s, t, hcomm, hsection, hbottom, htop⟩
    change HasSplitCoequalizer (U.map g) (U.map f)
    exact ⟨⟨Z, e, ⟨⟨t, s, hcomm.symm, hsection, hbottom, htop⟩⟩⟩⟩
  · intro h
    change HasSplitCoequalizer (U.map g) (U.map f) at h
    rcases h.splittable with ⟨Z, e, ⟨q⟩⟩
    exact ⟨Z, e, q.leftSection, q.rightSection, q.condition.symm, q.rightSection_π,
      q.leftSection_bottom, q.leftSection_top⟩

/-- A monad on `C`, bundled as a monoid in its endofunctor category. -/
@[book_ref "extD-def-monad"]
abbrev BookMonad : Type _ := CategoryTheory.Monad C

/-- The endofunctor, unit, and multiplication induced by an adjunction `F ⊣ G`.
The endofunctor is `F ⋙ G` (the textbook's `G F`), and Mathlib's `toMonad` uses
the adjunction unit and the whiskered counit. -/
@[book_ref "extD-prop-induced-monad"]
def Adjunction.inducedMonad {F : C ⥤ D} {G : D ⥤ C} (h : F ⊣ G) : Monad C := h.toMonad

/-- The Eilenberg–Moore category has as objects the monad algebras and as morphisms
the maps commuting with their structure morphisms. -/
@[book_ref "extD-def-em-algebra"]
abbrev EilenbergMooreCategory (T : Monad C) := T.Algebra

/-- The two equations imposed on an Eilenberg–Moore algebra structure map. -/
@[book_ref "extD-def-em-algebra"]
theorem algebra_object_axioms (T : Monad C) (A : T.Algebra) :
    T.η.app A.A ≫ A.a = 𝟙 A.A ∧
      T.μ.app A.A ≫ A.a = (T : C ⥤ C).map A.a ≫ A.a :=
  ⟨A.unit, A.assoc⟩

/-- The defining compatibility equation for a morphism of Eilenberg–Moore algebras. -/
@[book_ref "extD-def-em-algebra"]
theorem algebra_hom_compatibility {T : Monad C} {A B : T.Algebra} (f : A ⟶ B) :
    (T : C ⥤ C).map f.f ≫ B.a = A.a ≫ f.f := f.h

/-- The free-algebra functor sends `X` to `(T X, μ_X)`. -/
@[book_ref "extD-thm-free-forgetful"]
abbrev FreeAlgebraFunctor (T : Monad C) : C ⥤ T.Algebra := T.free

/-- The free algebra on `X` has carrier `T X` and action `μ_X`. -/
@[book_ref "extD-thm-free-forgetful"]
theorem free_algebra_data (T : Monad C) (X : C) :
    (T.free.obj X).A = T.obj X ∧ (T.free.obj X).a = T.μ.app X := by
  constructor <;> rfl

/-- The Eilenberg–Moore free and forgetful functors form an adjunction. -/
@[book_ref "extD-thm-free-forgetful"]
def free_forgetful_adjunction (T : Monad C) : T.free ⊣ T.forget := T.adj

/-- The monad induced by the free–forgetful adjunction is the original monad. -/
@[book_ref "extD-thm-free-forgetful"]
def free_forgetful_induced_monad_iso (T : Monad C) : T.adj.toMonad ≅ T :=
  Adjunction.adjToMonadIso T

/-- The Kleisli category has the same objects as `C`, with morphisms `X ⟶ T Y`. -/
@[book_ref "extD-def-kleisli"]
abbrev KleisliCategory (T : Monad C) := CategoryTheory.Kleisli T

/-- A Kleisli morphism is precisely an underlying morphism into the target's `T`-image. -/
@[book_ref "extD-def-kleisli"]
def kleisli_hom_underlying (T : Monad C) {X Y : CategoryTheory.Kleisli T}
    (f : X ⟶ Y) : X.of ⟶ T.obj Y.of := f.of

/-- The identity in the Kleisli category is the monad unit. -/
@[book_ref "extD-def-kleisli"]
theorem kleisli_id_underlying (T : Monad C) (X : CategoryTheory.Kleisli T) :
    (𝟙 X : X ⟶ X).of = T.η.app X.of := rfl

/-- Kleisli composition is multiplication after mapping the second morphism. -/
@[book_ref "extD-def-kleisli"]
theorem kleisli_comp_underlying (T : Monad C)
    {X Y Z : CategoryTheory.Kleisli T} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).of = f.of ≫ T.map g.of ≫ T.μ.app Z.of := rfl

/-- The left functor in the Kleisli resolution. -/
def kleisliResolutionLeft (T : Monad C) : C ⥤ CategoryTheory.Kleisli T :=
  CategoryTheory.Kleisli.Adjunction.toKleisli T

/-- The right functor in the Kleisli resolution. -/
def kleisliResolutionRight (T : Monad C) : CategoryTheory.Kleisli T ⥤ C :=
  CategoryTheory.Kleisli.Adjunction.fromKleisli T

/-- The Kleisli resolution is adjunctional and induces the original monad. -/
def kleisliResolutionAdjunction (T : Monad C) :
    kleisliResolutionLeft T ⊣ kleisliResolutionRight T :=
  CategoryTheory.Kleisli.Adjunction.adj T

/-- The composite of the Kleisli resolution functors is naturally isomorphic to `T`. -/
def kleisliResolutionCompositeIso (T : Monad C) :
    kleisliResolutionLeft T ⋙ kleisliResolutionRight T ≅ T :=
  CategoryTheory.Kleisli.Adjunction.toKleisliCompFromKleisliIsoSelf T

/-- The comparison functor from any adjunction to its Eilenberg–Moore resolution. -/
def EilenbergMooreComparison {F : C ⥤ D} {G : D ⥤ C} (h : F ⊣ G) :
    D ⥤ h.toMonad.Algebra := Monad.comparison h

/-- The comparison functor followed by the Eilenberg–Moore forgetful functor recovers `G`. -/
def comparisonForgetIso {F : C ⥤ D} {G : D ⥤ C} (h : F ⊣ G) :
    Monad.comparison h ⋙ h.toMonad.forget ≅ G := Monad.comparisonForget h

/-- The comparison functor takes the given left adjoint to the free-algebra functor. -/
theorem comparisonFreeFactorization {F : C ⥤ D} {G : D ⥤ C} (h : F ⊣ G) :
    F ⋙ Monad.comparison h = h.toMonad.free := Monad.left_comparison h

/-- A functor is monadic when it has a left adjoint and its comparison functor is an equivalence.
The class records the chosen adjunction and that comparison equivalence. -/
@[book_ref "extD-def-monadic"]
abbrev MonadicFunctor (U : D ⥤ C) := CategoryTheory.MonadicRightAdjoint U

/-- Beck's monadicity criterion: for a fixed left adjunction, its comparison functor is an
 equivalence exactly when the right adjoint creates coequalizers of all split pairs after applying it. -/
@[book_ref "extD-thm-monadicity"]
theorem monadicity_iff_creates_split_coequalizers {F : C ⥤ D} {G : D ⥤ C}
    (h : F ⊣ G) :
    (Monad.comparison h).IsEquivalence ↔
      Nonempty (Monad.CreatesColimitOfIsSplitPair G) := by
  constructor
  · intro hComparison
    haveI : CategoryTheory.MonadicRightAdjoint G :=
      { L := F, adj := h, eqv := hComparison }
    refine ⟨{ out := ?_ }⟩
    intro A B f g
    exact Monad.createsGSplitCoequalizersOfMonadic G f g
  · rintro ⟨hCreates⟩
    haveI : Monad.CreatesColimitOfIsSplitPair G := hCreates
    exact (Monad.monadicOfCreatesGSplitCoequalizers h).eqv

/-- The Eilenberg–Moore forgetful functor creates all limits that exist in the base category. -/
@[book_ref "extD-thm-algebra-limits", instance_reducible]
noncomputable def eilenberg_moore_forget_creates_limits (T : Monad C) :
    CreatesLimitsOfSize (T.forget) := by infer_instance

/-- For an adjunction, the left monad unit law is the right triangle identity at `F X`. -/
theorem induced_monad_left_unit_from_triangle {F : C ⥤ D} {G : D ⥤ C}
    (h : F ⊣ G) (X : C) :
    (h.toMonad.η.app ((F ⋙ G).obj X) ≫ h.toMonad.μ.app X) =
      𝟙 ((F ⋙ G).obj X) := h.right_triangle_components (F.obj X)

/-- For an adjunction, the right monad unit law is the image under `G` of the left triangle
identity at `X`. -/
theorem induced_monad_right_unit_from_triangle {F : C ⥤ D} {G : D ⥤ C}
    (h : F ⊣ G) (X : C) :
    ((F ⋙ G).map (h.toMonad.η.app X) ≫ h.toMonad.μ.app X) =
      𝟙 ((F ⋙ G).obj X) := h.toMonad.right_unit X

/-- The two unit laws of the adjunction-induced monad at `X`, with the corresponding
triangle identities named in the component proofs above. -/
@[book_ref "extD-exer-induced"]
theorem induced_monad_unit_axioms {F : C ⥤ D} {G : D ⥤ C}
    (h : F ⊣ G) (X : C) :
    (h.toMonad.η.app ((F ⋙ G).obj X) ≫ h.toMonad.μ.app X = 𝟙 ((F ⋙ G).obj X)) ∧
      ((F ⋙ G).map (h.toMonad.η.app X) ≫ h.toMonad.μ.app X =
        𝟙 ((F ⋙ G).obj X)) :=
  ⟨induced_monad_left_unit_from_triangle h X, induced_monad_right_unit_from_triangle h X⟩

/-- Kleisli identities and composition satisfy the category laws, corresponding to the
two-sided unit and associativity requirements in the exercise. -/
@[book_ref "extD-exer-kleisli"]
theorem kleisli_composition_laws (T : Monad C)
    {X Y Z W : CategoryTheory.Kleisli T} (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z ⟶ W) :
    (𝟙 X ≫ f = f) ∧ (f ≫ 𝟙 Y = f) ∧ ((f ≫ g) ≫ k = f ≫ (g ≫ k)) := by
  exact ⟨Category.id_comp f, Category.comp_id f, Category.assoc f g k⟩

/-- The finite-word/list monad on `Type`, used in the textbook's monoid example. -/
noncomputable def listMonad : Monad (Type u₁) := CategoryTheory.ofTypeMonad List

/-- The list monad unit inserts a one-letter word. -/
theorem listMonad_unit (α : Type u₁) :
    (listMonad.η.app α : α → List α) = fun x => [x] := rfl

/-- The list monad multiplication concatenates a list of lists. -/
theorem listMonad_multiplication (α : Type u₁) :
    (listMonad.μ.app α : List (List α) → List α) = List.flatMap id := rfl


end Categories.Monads

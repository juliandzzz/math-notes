module

public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Comma.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib
public meta import WebMeta
public import Categories.Yoneda
public import Categories.Limits
public import Categories.CategoricalFoundations


/-
Copyright: Part II notes.
-/

@[expose]
public section

/-!
# Kan extensions: the indexing data of the pointwise formula

The mathlib version pinned for this project has **no** general construction of left or right
Kan extensions: there is no `KanExtension` structure, no global formula, and no API for the
universal property. Rather than invent one, this module formalises the part of Riehl §6.2
that mathlib does provide: the *indexing data* of the pointwise formula.

For a functor `K : C ⥤ D` and an object `d : D`, the formula

  `Lan_K F d = colim over (K ↓ d) of F ∘ proj`,   `Ran_K F d = lim over (d ↓ K) of F ∘ proj`

is indexed by the two comma categories `(K ↓ d)` and `(d ↓ K)`. Both are mathlib comma
categories:

* `CostructuredArrow K d` is by definition `Comma K (Functor.fromPUnit d)`, so its objects
  are the morphisms `K.obj c ⟶ d`;
* `StructuredArrow d K` is by definition `Comma (Functor.fromPUnit d) K`, so its objects are
  the morphisms `d ⟶ K.obj c`.

This file records the two index categories, the diagrams obtained by composing their
projections with `F : C ⥤ E`, and the (co)cone that the universal property of the Kan
extension is stated against. It does not state or prove that a Kan extension exists, and no
result below asserts more than its own statement.
-/

namespace Categories.KanExtensions

open _root_.CategoryTheory

universe v₁ v₂ v₃ u₁ u₂ u₃

section KanIndex

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

-- BEGIN: extE-kan
/-- The indexing data of the pointwise formula: a functor `K : C ⥤ D` and a `d : D`. -/
structure KanIndex (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] where
  /-- The functor along which the extension is taken. -/
  K : C ⥤ D
  /-- The object at which the extension is evaluated. -/
  d : D

namespace KanIndex

variable (I : KanIndex C D)

/-- The comma category `(K ↓ d)`, definitionally `Comma K (Functor.fromPUnit d)`. -/
abbrev leftIndex := CostructuredArrow I.K I.d

/-- The comma category `(d ↓ K)`, definitionally `Comma (Functor.fromPUnit d) K`. -/
abbrev rightIndex := StructuredArrow I.d I.K

variable {E : Type u₃} [Category.{v₃} E]

/-- The diagram over `(K ↓ d)` whose colimit computes the left Kan extension. -/
def leftDiagram (F : C ⥤ E) : CostructuredArrow I.K I.d ⥤ E :=
  CostructuredArrow.proj I.K I.d ⋙ F

/-- The diagram over `(d ↓ K)` whose limit computes the right Kan extension. -/
def rightDiagram (F : C ⥤ E) : StructuredArrow I.d I.K ⥤ E :=
  StructuredArrow.proj I.d I.K ⋙ F

/-- Each object `X` of `(K ↓ d)` gives `X.hom : K.obj X.left ⟶ d`; these are natural. -/
def leftCocone : CostructuredArrow.proj I.K I.d ⋙ I.K ⟶
    (Functor.const (CostructuredArrow I.K I.d)).obj I.d where
  app X := X.hom
  naturality X Y f := by
    simpa using CostructuredArrow.w f

-- END: extE-kan

/-- Each object `X` of `(d ↓ K)` gives `X.hom : d ⟶ K.obj X.right`; these are natural. -/
def rightCone : (Functor.const (StructuredArrow I.d I.K)).obj I.d ⟶
    StructuredArrow.proj I.d I.K ⋙ I.K where
  app X := X.hom
  naturality X Y f := by
    simpa using StructuredArrow.w f

@[simp]
theorem leftDiagram_obj (F : C ⥤ E) (X : CostructuredArrow I.K I.d) :
    (I.leftDiagram F).obj X = F.obj X.left := rfl

@[simp]
theorem rightDiagram_obj (F : C ⥤ E) (X : StructuredArrow I.d I.K) :
    (I.rightDiagram F).obj X = F.obj X.right := rfl

/-- The left pointwise formula, as the proposition that the relevant colimit exists. -/
abbrev LeftFormula (F : C ⥤ E) : Prop := Limits.HasColimit (I.leftDiagram F)

/-- The right pointwise formula, as the proposition that the relevant limit exists. -/
abbrev RightFormula (F : C ⥤ E) : Prop := Limits.HasLimit (I.rightDiagram F)

end KanIndex

end KanIndex

end Categories.KanExtensions



@[expose] public section

namespace Categories.KanExtensions

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section UniversalProperties

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]

/-- The natural-transformation universal property in the definition of a left Kan extension. -/
def LeftKanExtensionUP (K : C ⥤ D) (F : C ⥤ E) (G : D ⥤ E)
    (η : F ⟶ K ⋙ G) : Prop :=
  ∀ (H : D ⥤ E) (α : F ⟶ K ⋙ H),
    ∃! β : G ⟶ H, η ≫ Functor.whiskerLeft K β = α

/-- A left Kan extension is a functor with its unit, satisfying the stated universal property. -/
@[book_ref "extE-def-left-kan"]
structure LeftKanExtension (K : C ⥤ D) (F : C ⥤ E) where
  extension : D ⥤ E
  unit : F ⟶ K ⋙ extension
  isUniversal : LeftKanExtensionUP K F extension unit

/-- The natural-transformation universal property in the definition of a right Kan extension. -/
def RightKanExtensionUP (K : C ⥤ D) (F : C ⥤ E) (G : D ⥤ E)
    (ε : K ⋙ G ⟶ F) : Prop :=
  ∀ (H : D ⥤ E) (α : K ⋙ H ⟶ F),
    ∃! β : H ⟶ G, Functor.whiskerLeft K β ≫ ε = α

/-- A right Kan extension is a functor with its counit, satisfying the dual universal property. -/
@[book_ref "extE-def-right-kan"]
structure RightKanExtension (K : C ⥤ D) (F : C ⥤ E) where
  extension : D ⥤ E
  counit : K ⋙ extension ⟶ F
  isUniversal : RightKanExtensionUP K F extension counit

/-- Mathlib's category of pairs `(H, α : F ⟶ K ⋙ H)`, with commuting natural transformations. -/
@[book_ref "extE-def-kan-comma"]
abbrev LeftKanData (K : C ⥤ D) (F : C ⥤ E) := Functor.LeftExtension K F

/-- Mathlib's category of pairs `(H, α : K ⋙ H ⟶ F)`, with commuting natural transformations. -/
@[book_ref "extE-def-right-kan"]
abbrev RightKanData (K : C ⥤ D) (F : C ⥤ E) := Functor.RightExtension K F

/-- The textbook initiality criterion is Mathlib's `IsLeftKanExtension` predicate. -/
@[book_ref "extE-def-kan-comma"]
theorem leftKanData_isInitial_iff (K : C ⥤ D) (F : C ⥤ E)
    (G : D ⥤ E) (η : F ⟶ K ⋙ G) :
    Nonempty (Functor.LeftExtension.mk G η).IsUniversal ↔
      G.IsLeftKanExtension η := by
  constructor
  · intro h
    exact ⟨h⟩
  · intro h
    exact h.nonempty_isUniversal

/-- The dual terminality criterion is Mathlib's `IsRightKanExtension` predicate. -/
@[book_ref "extE-def-right-kan"]
theorem rightKanData_isTerminal_iff (K : C ⥤ D) (F : C ⥤ E)
    (G : D ⥤ E) (ε : K ⋙ G ⟶ F) :
    Nonempty (Functor.RightExtension.mk G ε).IsUniversal ↔
      G.IsRightKanExtension ε := by
  constructor
  · intro h
    exact ⟨h⟩
  · intro h
    exact h.nonempty_isUniversal

/- The pointwise and absolute clauses use the native comma-category comparison diagrams. -/
@[book_ref "extE-def-pointwise"]
def IsPointwiseLeftKanExtensionUP (K : C ⥤ D) (F : C ⥤ E)
    (G : D ⥤ E) (η : F ⟶ K ⋙ G) : Prop :=
  ∀ d : D, Nonempty ((Functor.LeftExtension.mk G η).IsPointwiseLeftKanExtensionAt d)

@[book_ref "extE-def-pointwise"]
def IsPointwiseRightKanExtensionUP (K : C ⥤ D) (F : C ⥤ E)
    (G : D ⥤ E) (ε : K ⋙ G ⟶ F) : Prop :=
  ∀ d : D, Nonempty ((Functor.RightExtension.mk G ε).IsPointwiseRightKanExtensionAt d)

@[book_ref "extE-def-pointwise"]
def IsAbsoluteLeftKanExtensionUP (K : C ⥤ D) (F : C ⥤ E)
    (G : D ⥤ E) (η : F ⟶ K ⋙ G) : Prop :=
  ∀ {E' : Type u₄} [Category.{v₄} E'] (H : E ⥤ E'),
    Nonempty (Functor.LeftExtension.postcompose₂ K F H |>.obj
      (Functor.LeftExtension.mk G η)).IsUniversal

@[book_ref "extE-def-pointwise"]
def IsAbsoluteRightKanExtensionUP (K : C ⥤ D) (F : C ⥤ E)
    (G : D ⥤ E) (ε : K ⋙ G ⟶ F) : Prop :=
  ∀ {E' : Type u₄} [Category.{v₄} E'] (H : E ⥤ E'),
    Nonempty (Functor.RightExtension.postcompose₂ K F H |>.obj
      (Functor.RightExtension.mk G ε)).IsUniversal

end UniversalProperties

section CommaFormula

variable {C : Type u₁} [Category.{u₁, u₁} C]
variable {D : Type u₂} [Category.{u₁, u₂} D]
variable {E : Type u₃} [Category.{u₁, u₃} E]
variable (K : C ⥤ D) (F : C ⥤ E)

theorem pointwiseLeftColimits [HasColimitsOfSize.{u₁, u₁} E] :
    K.HasPointwiseLeftKanExtension F := by
  intro d
  infer_instance

theorem pointwiseRightLimits [HasLimitsOfSize.{u₁, u₁} E] :
    K.HasPointwiseRightKanExtension F := by
  intro d
  infer_instance

/-- The left comma-colimit formula, functorial in the evaluation object. -/
@[book_ref "extE-thm-formula"]
noncomputable def leftKanExtensionFormula [HasColimitsOfSize.{u₁, u₁} E] : D ⥤ E := by
  letI : K.HasPointwiseLeftKanExtension F := pointwiseLeftColimits K F
  exact Functor.pointwiseLeftKanExtension K F

@[book_ref "extE-thm-formula"]
noncomputable def leftKanExtensionFormulaUnit [HasColimitsOfSize.{u₁, u₁} E] :
    F ⟶ K ⋙ leftKanExtensionFormula K F := by
  letI : K.HasPointwiseLeftKanExtension F := pointwiseLeftColimits K F
  exact Functor.pointwiseLeftKanExtensionUnit K F

@[book_ref "extE-thm-formula"]
theorem leftKanExtensionFormula_obj [HasColimitsOfSize.{u₁, u₁} E] (d : D) :
    (leftKanExtensionFormula K F).obj d = colimit (CostructuredArrow.proj K d ⋙ F) := rfl

@[book_ref "extE-thm-formula"]
noncomputable def leftKanExtensionFormulaIsUniversal [HasColimitsOfSize.{u₁, u₁} E] :
    (Functor.LeftExtension.mk (leftKanExtensionFormula K F)
      (leftKanExtensionFormulaUnit K F)).IsUniversal := by
  letI : K.HasPointwiseLeftKanExtension F := pointwiseLeftColimits K F
  exact Functor.pointwiseLeftKanExtensionIsUniversal K F

@[book_ref "extE-thm-formula"]
theorem leftKanExtensionFormula_isKanExtension [HasColimitsOfSize.{u₁, u₁} E] :
    (leftKanExtensionFormula K F).IsLeftKanExtension (leftKanExtensionFormulaUnit K F) :=
  ⟨⟨leftKanExtensionFormulaIsUniversal K F⟩⟩

/-- The dual right comma-limit formula, functorial in the evaluation object. -/
@[book_ref "extE-thm-formula"]
noncomputable def rightKanExtensionFormula [HasLimitsOfSize.{u₁, u₁} E] : D ⥤ E := by
  letI : K.HasPointwiseRightKanExtension F := pointwiseRightLimits K F
  exact Functor.pointwiseRightKanExtension K F

@[book_ref "extE-thm-formula"]
noncomputable def rightKanExtensionFormulaCounit [HasLimitsOfSize.{u₁, u₁} E] :
    K ⋙ rightKanExtensionFormula K F ⟶ F := by
  letI : K.HasPointwiseRightKanExtension F := pointwiseRightLimits K F
  exact Functor.pointwiseRightKanExtensionCounit K F

@[book_ref "extE-thm-formula"]
theorem rightKanExtensionFormula_obj [HasLimitsOfSize.{u₁, u₁} E] (d : D) :
    (rightKanExtensionFormula K F).obj d = limit (StructuredArrow.proj d K ⋙ F) := rfl

@[book_ref "extE-thm-formula"]
noncomputable def rightKanExtensionFormulaIsUniversal [HasLimitsOfSize.{u₁, u₁} E] :
    (Functor.RightExtension.mk (rightKanExtensionFormula K F)
      (rightKanExtensionFormulaCounit K F)).IsUniversal := by
  letI : K.HasPointwiseRightKanExtension F := pointwiseRightLimits K F
  exact Functor.pointwiseRightKanExtensionIsUniversal K F

@[book_ref "extE-thm-formula"]
theorem rightKanExtensionFormula_isKanExtension [HasLimitsOfSize.{u₁, u₁} E] :
    (rightKanExtensionFormula K F).IsRightKanExtension (rightKanExtensionFormulaCounit K F) :=
  ⟨⟨rightKanExtensionFormulaIsUniversal K F⟩⟩

end CommaFormula

section IdentityAndDensity

variable {C : Type u₁} [Category.{v₁} C]
variable {E : Type u₃} [Category.{v₃} E]

/-- The identity functor is a left Kan extension of `F` along itself. -/
@[book_ref "extE-exer-identity"]
theorem identityIsLeftKanExtension (F : C ⥤ E) :
    F.IsLeftKanExtension F.leftUnitor.inv := by
  infer_instance

/-- The identity functor is also a right Kan extension of `F` along itself. -/
@[book_ref "extE-exer-identity"]
theorem identityIsRightKanExtension (F : C ⥤ E) :
    F.IsRightKanExtension F.leftUnitor.hom := by
  infer_instance

/-- The chosen identity-left Kan extension is isomorphic to `F`. -/
@[book_ref "extE-exer-identity"]
noncomputable def leftKanExtensionIdentityIso (F : C ⥤ E)
    [Functor.HasLeftKanExtension (𝟭 C) F] :
    (𝟭 C).leftKanExtension F ≅ F :=
  Functor.leftKanExtensionUnique (F' := (𝟭 C).leftKanExtension F)
    (α := (𝟭 C).leftKanExtensionUnit F) F F.leftUnitor.inv

/-- The chosen identity-right Kan extension is isomorphic to `F`. -/
@[book_ref "extE-exer-identity"]
noncomputable def rightKanExtensionIdentityIso (F : C ⥤ E)
    [Functor.HasRightKanExtension (𝟭 C) F] :
    (𝟭 C).rightKanExtension F ≅ F :=
  Functor.rightKanExtensionUnique (F' := (𝟭 C).rightKanExtension F)
    (α := (𝟭 C).rightKanExtensionCounit F) F F.leftUnitor.hom

/-- The universal property in Exercise 558(b), specialized to the identity functor. -/
@[book_ref "extE-exer-identity"]
theorem identityLeftKanExtensionUP_iff (F G : C ⥤ E) (η : F ⟶ 𝟭 C ⋙ G) :
    LeftKanExtensionUP (𝟭 C) F G η ↔
      ∀ (H : C ⥤ E) (α : F ⟶ 𝟭 C ⋙ H),
        ∃! β : G ⟶ H, η ≫ Functor.whiskerLeft (𝟭 C) β = α := Iff.rfl

/-- Yoneda is dense, so the identity of the presheaf category is its left Kan extension. -/
@[book_ref "extE-prop-yoneda-kan"]
theorem yonedaIdentityIsLeftKanExtension :
    (𝟭 (Cᵒᵖ ⥤ Type v₁)).IsLeftKanExtension
      (Functor.rightUnitor (yoneda : C ⥤ Cᵒᵖ ⥤ Type v₁)).inv := by
  infer_instance

/-- Every presheaf is the comma-category colimit of the Yoneda diagram. -/
@[book_ref "extE-prop-yoneda-kan"]
theorem yonedaPresheafIsCommaColimit (P : Cᵒᵖ ⥤ Type v₁) :
    Nonempty ((Functor.LeftExtension.mk (𝟭 (Cᵒᵖ ⥤ Type v₁))
      (Functor.rightUnitor (yoneda : C ⥤ Cᵒᵖ ⥤ Type v₁)).inv).IsPointwiseLeftKanExtensionAt P) :=
  (Functor.IsDense.isDenseAt (yoneda : C ⥤ Cᵒᵖ ⥤ Type v₁) P)

end IdentityAndDensity

section AdjunctionKan

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {F : C ⥤ D} {G : D ⥤ C}

theorem adjunctionLeftKanUP (adj : F ⊣ G) :
    LeftKanExtensionUP F (𝟭 C) G adj.unit := by
  intro H α
  let β : G ⟶ H := {
    app := fun d => α.app (G.obj d) ≫ H.map (adj.counit.app d)
    naturality := by
      intro d d' f
      have hα : G.map f ≫ α.app (G.obj d') =
          α.app (G.obj d) ≫ H.map (F.map (G.map f)) := by
        simpa only [Functor.id_map, Functor.comp_map] using α.naturality (G.map f)
      have hε : F.map (G.map f) ≫ adj.counit.app d' = adj.counit.app d ≫ f := by
        simpa only [Functor.comp_map, Functor.id_map] using adj.counit.naturality f
      calc
        G.map f ≫ (α.app (G.obj d') ≫ H.map (adj.counit.app d')) =
            (G.map f ≫ α.app (G.obj d')) ≫ H.map (adj.counit.app d') := by simp [Category.assoc]
        _ = (α.app (G.obj d) ≫ H.map (F.map (G.map f))) ≫ H.map (adj.counit.app d') := by rw [hα]
        _ = α.app (G.obj d) ≫ (H.map (F.map (G.map f)) ≫ H.map (adj.counit.app d')) := by
            simp [Category.assoc]
        _ = α.app (G.obj d) ≫ H.map (F.map (G.map f) ≫ adj.counit.app d') := by
            rw [← H.map_comp]
        _ = α.app (G.obj d) ≫ H.map (adj.counit.app d ≫ f) := by rw [hε]
        _ = (α.app (G.obj d) ≫ H.map (adj.counit.app d)) ≫ H.map f := by simp [Category.assoc]
  }
  refine ⟨β, ?_, ?_⟩
  · ext c
    dsimp [β]
    have hα : adj.unit.app c ≫ α.app (G.obj (F.obj c)) =
        α.app c ≫ H.map (F.map (adj.unit.app c)) := by
      simpa only [Functor.id_map, Functor.id_obj, Functor.comp_map, Functor.comp_obj] using
        α.naturality (adj.unit.app c)
    calc
      adj.unit.app c ≫ (α.app (G.obj (F.obj c)) ≫ H.map (adj.counit.app (F.obj c))) =
          (adj.unit.app c ≫ α.app (G.obj (F.obj c))) ≫ H.map (adj.counit.app (F.obj c)) := by simp [Category.assoc]
      _ = (α.app c ≫ H.map (F.map (adj.unit.app c))) ≫ H.map (adj.counit.app (F.obj c)) := by rw [hα]
      _ = α.app c ≫ (H.map (F.map (adj.unit.app c)) ≫ H.map (adj.counit.app (F.obj c))) := by
        simp [Category.assoc]
      _ = α.app c ≫ H.map (F.map (adj.unit.app c) ≫ adj.counit.app (F.obj c)) := by
        rw [← H.map_comp]
      _ = α.app c := by rw [adj.left_triangle_components c]; simp
  · intro γ hγ
    ext d
    have hfac : adj.unit.app (G.obj d) ≫ γ.app (F.obj (G.obj d)) = α.app (G.obj d) := by
      simpa only [NatTrans.comp_app, Functor.whiskerLeft_app] using congr_app hγ (G.obj d)
    have hnat : G.map (adj.counit.app d) ≫ γ.app d =
        γ.app (F.obj (G.obj d)) ≫ H.map (adj.counit.app d) := by
      simpa only [Functor.comp_obj, Functor.id_obj] using γ.naturality (adj.counit.app d)
    calc
      γ.app d = (adj.unit.app (G.obj d) ≫ G.map (adj.counit.app d)) ≫ γ.app d := by
        rw [adj.right_triangle_components d]
        simp
      _ = adj.unit.app (G.obj d) ≫ (G.map (adj.counit.app d) ≫ γ.app d) := by
        exact Category.assoc (adj.unit.app (G.obj d)) (G.map (adj.counit.app d)) (γ.app d)
      _ = adj.unit.app (G.obj d) ≫ (γ.app (F.obj (G.obj d)) ≫ H.map (adj.counit.app d)) := by rw [hnat]
      _ = (adj.unit.app (G.obj d) ≫ γ.app (F.obj (G.obj d))) ≫ H.map (adj.counit.app d) := by simp [Category.assoc]
      _ = α.app (G.obj d) ≫ H.map (adj.counit.app d) := by rw [hfac]

theorem adjunctionRightKanUP (adj : F ⊣ G) :
    RightKanExtensionUP G (𝟭 D) F adj.counit := by
  intro H α
  let β : H ⟶ F := {
    app := fun c => H.map (adj.unit.app c) ≫ α.app (F.obj c)
    naturality := by
      intro c c' f
      have hη : f ≫ adj.unit.app c' = adj.unit.app c ≫ G.map (F.map f) := by
        simpa only [Functor.id_map, Functor.comp_map] using adj.unit.naturality f
      have hα : (G ⋙ H).map (F.map f) ≫ α.app (F.obj c') = α.app (F.obj c) ≫ F.map f := by
        simpa only [Functor.comp_map, Functor.id_map] using α.naturality (F.map f)
      calc
        H.map f ≫ (H.map (adj.unit.app c') ≫ α.app (F.obj c')) =
            H.map (f ≫ adj.unit.app c') ≫ α.app (F.obj c') := by simp [Category.assoc]
        _ = H.map (adj.unit.app c ≫ G.map (F.map f)) ≫ α.app (F.obj c') := by rw [hη]
        _ = (H.map (adj.unit.app c) ≫ H.map (G.map (F.map f))) ≫ α.app (F.obj c') := by rw [H.map_comp]
        _ = H.map (adj.unit.app c) ≫ (H.map (G.map (F.map f)) ≫ α.app (F.obj c')) := by simp [Category.assoc]
        _ = H.map (adj.unit.app c) ≫ ((G ⋙ H).map (F.map f) ≫ α.app (F.obj c')) := by simp [Functor.comp_map]
        _ = H.map (adj.unit.app c) ≫ (α.app (F.obj c) ≫ F.map f) := by rw [hα]
        _ = (H.map (adj.unit.app c) ≫ α.app (F.obj c)) ≫ F.map f := by simp [Category.assoc]
  }
  refine ⟨β, ?_, ?_⟩
  · ext d
    dsimp [β]
    have hα : α.app (F.obj (G.obj d)) ≫ adj.counit.app d =
        (G ⋙ H).map (adj.counit.app d) ≫ α.app d := by
      simpa only [Functor.id_map, Functor.id_obj, Functor.comp_map, Functor.comp_obj] using
        (α.naturality (adj.counit.app d)).symm
    calc
      (H.map (adj.unit.app (G.obj d)) ≫ α.app (F.obj (G.obj d))) ≫ adj.counit.app d =
          H.map (adj.unit.app (G.obj d)) ≫ (α.app (F.obj (G.obj d)) ≫ adj.counit.app d) := by simp [Category.assoc]
      _ = H.map (adj.unit.app (G.obj d)) ≫ ((G ⋙ H).map (adj.counit.app d) ≫ α.app d) := by rw [hα]
      _ = (H.map (adj.unit.app (G.obj d)) ≫ H.map (G.map (adj.counit.app d))) ≫
          α.app d := by simp [Functor.comp_map, Category.assoc]
      _ = H.map (adj.unit.app (G.obj d) ≫ G.map (adj.counit.app d)) ≫ α.app d := by rw [← H.map_comp]
      _ = α.app d := by rw [adj.right_triangle_components d]; simp
  · intro γ hγ
    ext c
    have hfac : γ.app (G.obj (F.obj c)) ≫ adj.counit.app (F.obj c) = α.app (F.obj c) := by
      simpa only [Functor.whiskerLeft_app, NatTrans.comp_app] using congr_app hγ (F.obj c)
    have hnat : H.map (adj.unit.app c) ≫ γ.app (G.obj (F.obj c)) = γ.app c ≫ F.map (adj.unit.app c) := by
      simpa only [Functor.comp_obj, Functor.id_obj] using γ.naturality (adj.unit.app c)
    calc
      γ.app c = γ.app c ≫ (F.map (adj.unit.app c) ≫ adj.counit.app (F.obj c)) := by
        rw [adj.left_triangle_components c]
        simp
      _ = (γ.app c ≫ F.map (adj.unit.app c)) ≫ adj.counit.app (F.obj c) := by simp [Category.assoc]
      _ = (H.map (adj.unit.app c) ≫ γ.app (G.obj (F.obj c))) ≫ adj.counit.app (F.obj c) := by rw [← hnat]
      _ = H.map (adj.unit.app c) ≫ (γ.app (G.obj (F.obj c)) ≫ adj.counit.app (F.obj c)) := by simp [Category.assoc]
      _ = H.map (adj.unit.app c) ≫ α.app (F.obj c) := by rw [hfac]

@[book_ref "extE-prop-adjunction-kan"]
theorem adjunctionKanExtensions (adj : F ⊣ G) :
    LeftKanExtensionUP F (𝟭 C) G adj.unit ∧
      RightKanExtensionUP G (𝟭 D) F adj.counit :=
  ⟨adjunctionLeftKanUP adj, adjunctionRightKanUP adj⟩

@[book_ref "extE-exer-adjunction"]
theorem adjunctionExerciseLeft (adj : F ⊣ G) :
    LeftKanExtensionUP F (𝟭 C) G adj.unit := adjunctionLeftKanUP adj

end AdjunctionKan

abbrev EmptyCat := _root_.CategoryTheory.Discrete PEmpty

def emptyFunctorTo (E : Type*) [Category E] : EmptyCat ⥤ E := Functor.empty E

def emptyK : EmptyCat ⥤ EmptyCat := emptyFunctorTo EmptyCat

def emptyF : EmptyCat ⥤ Discrete Bool := emptyFunctorTo (Discrete Bool)

abbrev OneCat := _root_.CategoryTheory.Discrete PUnit

def emptyToOne : EmptyCat ⥤ OneCat := Functor.empty OneCat

def emptyKanLeftAlpha (E : Type*) [Category E] (H : OneCat ⥤ E) :
    emptyFunctorTo E ⟶ emptyToOne ⋙ H :=
  (Functor.emptyExt _ _).hom

def emptyKanRightAlpha (E : Type*) [Category E] (H : OneCat ⥤ E) :
    emptyToOne ⋙ H ⟶ emptyFunctorTo E :=
  (Functor.emptyExt _ _).hom

theorem emptyNatTrans_ext {E : Type*} [Category E] {F G : EmptyCat ⥤ E}
    (α β : F ⟶ G) : α = β := by
  ext x
  cases x.as

def emptyKanLeftDataEquiv (E : Type*) [Category E] :
    Functor.LeftExtension emptyToOne (emptyFunctorTo E) ≌ (OneCat ⥤ E) where
  functor := {
    obj := fun X => X.right
    map := fun f => f.right
    map_id := by intros; rfl
    map_comp := by intros; rfl
  }
  inverse := {
    obj := fun H => Functor.LeftExtension.mk H (emptyKanLeftAlpha E H)
    map := fun f => StructuredArrow.homMk f (emptyNatTrans_ext _ _)
    map_id := by intros; ext; simp
    map_comp := by intros; ext; simp
  }
  unitIso := NatIso.ofComponents (fun X =>
    StructuredArrow.isoMk (Iso.refl X.right) (emptyNatTrans_ext _ _)) (by cat_disch)
  counitIso := NatIso.ofComponents (fun H => Iso.refl H) (by cat_disch)
  functor_unitIso_comp := by
    intro X
    ext x
    simp

def emptyKanRightDataEquiv (E : Type*) [Category E] :
    Functor.RightExtension emptyToOne (emptyFunctorTo E) ≌ (OneCat ⥤ E) where
  functor := {
    obj := fun X => X.left
    map := fun f => f.left
    map_id := by intros; rfl
    map_comp := by intros; rfl
  }
  inverse := {
    obj := fun H => Functor.RightExtension.mk H (emptyKanRightAlpha E H)
    map := fun f => CostructuredArrow.homMk f (emptyNatTrans_ext _ _)
    map_id := by intros; ext; simp
    map_comp := by intros; ext; simp
  }
  unitIso := NatIso.ofComponents (fun X =>
    CostructuredArrow.isoMk (Iso.refl X.left) (emptyNatTrans_ext _ _)) (by cat_disch)
  counitIso := NatIso.ofComponents (fun H => Iso.refl H) (by cat_disch)
  functor_unitIso_comp := by
    intro X
    ext x
    simp

@[book_ref "extE-ex-existence-failure"]
theorem emptyToOneHasLeftKanExtension_iff (E : Type*) [Category E] :
    Functor.HasLeftKanExtension emptyToOne (emptyFunctorTo E) ↔ Limits.HasInitial E := by
  change Limits.HasInitial (Functor.LeftExtension emptyToOne (emptyFunctorTo E)) ↔ Limits.HasInitial E
  exact (Equivalence.hasInitial_iff (emptyKanLeftDataEquiv E)).trans
    (Equivalence.hasInitial_iff Functor.equiv)

@[book_ref "extE-ex-existence-failure"]
theorem emptyToOneHasRightKanExtension_iff (E : Type*) [Category E] :
    Functor.HasRightKanExtension emptyToOne (emptyFunctorTo E) ↔ Limits.HasTerminal E := by
  change Limits.HasTerminal (Functor.RightExtension emptyToOne (emptyFunctorTo E)) ↔ Limits.HasTerminal E
  exact (Equivalence.hasTerminal_iff (emptyKanRightDataEquiv E)).trans
    (Equivalence.hasTerminal_iff Functor.equiv)

@[book_ref "extE-exer-identity"]
theorem identitySliceHasTerminal {C : Type u₁} [Category.{v₁} C] (c : C) :
    Nonempty (Limits.IsTerminal (CostructuredArrow.mk (𝟙 c) : CostructuredArrow (𝟭 C) c)) := by
  exact ⟨CostructuredArrow.mkIdTerminal⟩

@[book_ref "extE-exer-identity"]
theorem identityCosliceHasInitial {C : Type u₁} [Category.{v₁} C] (c : C) :
    Nonempty (Limits.IsInitial (StructuredArrow.mk (𝟙 c) : StructuredArrow c (𝟭 C))) := by
  exact ⟨StructuredArrow.mkIdInitial⟩

local instance : emptyK.HasPointwiseLeftKanExtension emptyF := fun X => by
  cases X.as

theorem emptyDiagramStillHasLeftKan : Functor.HasLeftKanExtension emptyK emptyF := by
  infer_instance

theorem discreteBoolHasNoInitial : ¬ ∃ X : _root_.CategoryTheory.Discrete Bool,
    Nonempty (Limits.IsInitial X) := by
  rintro ⟨X, hX⟩
  obtain ⟨hX⟩ := hX
  let b := X.as
  have h : X ⟶ _root_.CategoryTheory.Discrete.mk (!b) := hX.to _
  have hb : b = !b := _root_.CategoryTheory.Discrete.eq_of_hom h
  cases b <;> simp at hb

end Categories.KanExtensions

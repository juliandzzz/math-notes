module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib
public import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
public import Mathlib.CategoryTheory.Adjunction.Unique
public meta import WebMeta
public import Categories.Yoneda
public import Categories.Limits


/-
Copyright: Part II notes.
-/

@[expose]
public section

/-!
# The calculus of adjunctions and the adjoint functor theorems

Three facts that the note on advanced adjunctions states and that mathlib proves:

* adjunctions compose, with the unit and counit formulas of Riehl, Proposition 4.3.3;
* a left adjoint preserves colimits (Riehl, Theorem 4.5.2);
* the General and Special Adjoint Functor Theorems of Riehl §4.7, restated with their
  hypotheses explicit.

The last two declarations are thin wrappers around mathlib's theorems: they do not
reprove the adjoint functor theorems, they exhibit the form in which mathlib states
them.  In particular, the solution set condition in `extC-aft` is a hypothesis there,
not a conclusion.
-/

namespace Categories.AdjointFunctorTheorems

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits

universe w v₁ v₂ v₃ u₁ u₂ u₃

section Composition

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {E : Type u₃} [Category.{v₃} E]
variable {F : C ⥤ D} {G : D ⥤ C} {H : D ⥤ E} {I : E ⥤ D}

-- BEGIN: extC-existence

/-- Adjunctions compose (Riehl, Proposition 4.3.3): from `F ⊣ G` and `H ⊣ I` we get
`F ⋙ H ⊣ I ⋙ G`. -/
def comp_adjunction (adj₁ : F ⊣ G) (adj₂ : H ⊣ I) : F ⋙ H ⊣ I ⋙ G :=
  adj₁.comp adj₂

/-- A left adjoint preserves colimits (Riehl, Theorem 4.5.2). -/
theorem leftAdjoint_preservesColimits' (adj : F ⊣ G) : PreservesColimitsOfSize.{v₁, u₁} F :=
  adj.leftAdjoint_preservesColimits

-- END: extC-existence

/-- The unit of the composite adjunction, in the form stated in Riehl,
Proposition 4.3.3: `η_{F'F} = G η' F ≫ η`. -/
theorem comp_adjunction_unit (adj₁ : F ⊣ G) (adj₂ : H ⊣ I) (X : C) :
    (adj₁.comp adj₂).unit.app X = adj₁.unit.app X ≫ G.map (adj₂.unit.app (F.obj X)) :=
  Adjunction.comp_unit_app adj₁ adj₂ X

/-- The counit of the composite adjunction, in the form stated in Riehl,
Proposition 4.3.3: `ε_{F'F} = ε' ≫ F' ε G'`. -/
theorem comp_adjunction_counit (adj₁ : F ⊣ G) (adj₂ : H ⊣ I) (X : E) :
    (adj₁.comp adj₂).counit.app X = H.map (adj₁.counit.app (I.obj X)) ≫ adj₂.counit.app X :=
  Adjunction.comp_counit_app adj₁ adj₂ X

end Composition

section Existence

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]

-- BEGIN: extC-aft

/-- The General Adjoint Functor Theorem (Riehl, Theorem 4.7.3): a continuous functor
`G : D ⥤ C` whose domain is complete and locally small, and which satisfies the
solution set condition, is a right adjoint. -/
theorem generalAdjointFunctorTheorem [LocallySmall.{w} D] [HasLimitsOfSize.{w, w} D]
    (G : D ⥤ C) [PreservesLimitsOfSize.{w, w} G] (hG : SolutionSetCondition.{w} G) :
    G.IsRightAdjoint :=
  isRightAdjoint_of_preservesLimits_of_solutionSetCondition G hG

/-- The Special Adjoint Functor Theorem (Riehl, Theorem 4.7.10): a continuous functor
between locally small categories whose domain is complete, well-powered and has a small
coseparating set is a right adjoint. -/
theorem specialAdjointFunctorTheorem [LocallySmall.{w} C] [LocallySmall.{w} D]
    [HasLimitsOfSize.{w, w} D] [WellPowered.{w} D] {P : ObjectProperty D}
    [ObjectProperty.Small.{w} P] (hP : P.IsCoseparating) (G : D ⥤ C)
    [PreservesLimitsOfSize.{w, w} G] : G.IsRightAdjoint :=
  isRightAdjoint_of_preservesLimits_of_isCoseparating hP G

-- END: extC-aft

end Existence

end Categories.AdjointFunctorTheorems



@[expose] public section

namespace Categories.AdjointFunctorTheorems

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits

universe w v u v₁ v₂ u₁ u₂

/-- Adjunctions compose, with the induced unit and counit (Riehl, Proposition 4.3.3). -/
@[book_ref "extC-thm-composition"]
theorem adjunctions_compose {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {E : Type u} [Category.{v} E]
    {F : C ⥤ D} {G : D ⥤ C} {H : D ⥤ E} {I : E ⥤ D}
    (adj₁ : F ⊣ G) (adj₂ : H ⊣ I) :
    ∃ adj : F ⋙ H ⊣ I ⋙ G,
      (∀ X, adj.unit.app X = adj₁.unit.app X ≫ G.map (adj₂.unit.app (F.obj X))) ∧
      ∀ Y, adj.counit.app Y = H.map (adj₁.counit.app (I.obj Y)) ≫ adj₂.counit.app Y := by
  refine ⟨adj₁.comp adj₂, ?_⟩
  constructor
  · intro X
    exact Adjunction.comp_unit_app adj₁ adj₂ X
  · intro Y
    exact Adjunction.comp_counit_app adj₁ adj₂ Y

/-- The left adjoint to a fixed right adjoint is uniquely isomorphic by an isomorphism
compatible with both units and counits (Riehl, Proposition 4.3.1). -/
@[book_ref "extC-thm-adjoint-unique"]
theorem leftAdjoints_uniquely_isomorphic {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F F' : C ⥤ D} {G : D ⥤ C}
    (adj₁ : F ⊣ G) (adj₂ : F' ⊣ G) :
    ∃! α : F ≅ F',
      adj₁.unit ≫ Functor.whiskerRight α.hom G = adj₂.unit ∧
      Functor.whiskerLeft G α.hom ≫ adj₂.counit = adj₁.counit := by
  refine ⟨Adjunction.leftAdjointUniq adj₁ adj₂, ?_, ?_⟩
  · exact ⟨Adjunction.unit_leftAdjointUniq_hom adj₁ adj₂,
      Adjunction.leftAdjointUniq_hom_counit adj₁ adj₂⟩
  · intro α hα
    apply Iso.ext
    ext X
    apply (adj₁.homEquiv X (F'.obj X)).injective
    have hα' : adj₁.homEquiv X (F'.obj X) (α.hom.app X) = adj₂.unit.app X := by
      rw [Adjunction.homEquiv_unit]
      simpa using congrArg (fun t => t.app X) hα.1
    exact hα'.trans (Adjunction.homEquiv_leftAdjointUniq_hom_app adj₁ adj₂ X).symm

/-- A right adjoint preserves limits and a left adjoint preserves colimits. -/
@[book_ref "extC-thm-preservation-ref"]
theorem adjunction_preserves_limits_and_colimits {C : Type u₁} [Category.{v₁} C]
    {D : Type u₂} [Category.{v₂} D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    PreservesLimitsOfSize.{v, u} G ∧ PreservesColimitsOfSize.{v, u} F :=
  ⟨adj.rightAdjoint_preservesLimits, adj.leftAdjoint_preservesColimits⟩

/-- The representability criterion for a functor to have a right adjoint. -/
@[book_ref "extC-prop-representability-criterion"]
theorem representability_criterion {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] (F : A ⥤ B) :
    F.IsRightAdjoint ↔ ∀ b : B, Functor.IsCorepresentable (F ⋙ coyoneda.obj (Opposite.op b)) := by
  rw [Functor.isRightAdjoint_iff_leftAdjointObjIsDefined_eq_top]
  constructor
  · intro h b
    have hb := congrFun h b
    simpa [Functor.leftAdjointObjIsDefined] using hb
  · intro h
    funext b
    apply propext
    exact ⟨fun _ => True.intro, fun _ => h b⟩

/-- A cartesian closed category is cartesian monoidal and monoidal closed, that is,
each functor given by product with a fixed object has a right adjoint. -/
@[book_ref "extC-def-cartesian-closed"]
def IsCartesianClosed (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] : Prop :=
  Nonempty (MonoidalClosed C)

/-- A category is locally cartesian closed when every slice category is cartesian closed. -/
@[book_ref "extC-def-lccc"]
def IsLocallyCartesianClosed (C : Type u) [Category.{v} C] : Prop :=
  ∀ X : C, ∃ cart : CartesianMonoidalCategory (Over X),
    letI : CartesianMonoidalCategory (Over X) := cart
    Nonempty (MonoidalClosed (Over X))

/-- A fully faithful functor with a left adjoint presents a reflective full subcategory. -/
@[book_ref "extC-def-reflective"]
def IsReflectiveSubcategory {A : Type u₁} [Category.{v₁} A] {C : Type u₂} [Category.{v₂} C]
    (i : A ⥤ C) : Prop :=
  i.Full ∧ i.Faithful ∧ ∃ L : C ⥤ A, Nonempty (L ⊣ i)

/-- Limits and colimits are adjoints to the constant-diagram functor. -/
@[book_ref "extC-thm-limits-adjunction"]
theorem limits_and_colimits_iff_constant_diagram_adjoints {J : Type u} [Category.{v} J]
    {C : Type u₂} [Category.{v₂} C] :
    (HasLimitsOfShape J C ↔ Functor.IsLeftAdjoint (Functor.const J : C ⥤ J ⥤ C)) ∧
    (HasColimitsOfShape J C ↔ Functor.IsRightAdjoint (Functor.const J : C ⥤ J ⥤ C)) :=
  ⟨Limits.hasLimitsOfShape_iff_isLeftAdjoint_const,
    Limits.hasColimitsOfShape_iff_isRightAdjoint_const⟩

/-- The forgetful functor from a structured-arrow category creates limits preserved by the
underlying functor; in particular, the structured-arrow category is complete when its domain
is complete and the functor is continuous. -/
@[book_ref "extC-lem-comma-complete"]
theorem structuredArrow_complete_and_projection_creates_limits {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] {s : B} (G : A ⥤ B)
    [HasLimitsOfSize.{w, w} A] [PreservesLimitsOfSize.{w, w} G] :
    HasLimitsOfSize.{w, w} (StructuredArrow s G) ∧
      Nonempty (CreatesLimitsOfSize.{w, w} (StructuredArrow.proj s G)) :=
  ⟨inferInstance, ⟨inferInstance⟩⟩

/-- A left adjoint exists exactly when every structured-arrow comma category has an initial
object (Riehl, Lemma 4.7.1). -/
@[book_ref "extC-lem-comma-initial"]
theorem leftAdjoint_iff_comma_categories_initial {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] (G : A ⥤ B) :
    G.IsRightAdjoint ↔ ∀ s : B, HasInitial (StructuredArrow s G) :=
  CategoryTheory.isRightAdjoint_iff_hasInitial_structuredArrow

/-- A set of jointly weakly initial objects in a complete locally small category yields an
initial object (Riehl, Lemma 4.7.5). -/
@[book_ref "extC-lem-weakly-initial"]
theorem weakly_initial_set_has_initial {C : Type u} [Category.{v} C] [LocallySmall.{w} C]
    [HasLimitsOfSize.{w, w} C] {ι : Type w} (P : ι → C)
    (hP : ∀ X : C, ∃ i, Nonempty (P i ⟶ X)) : HasInitial C := by
  obtain ⟨T, hT⟩ := has_weakly_initial_of_weakly_initial_set_and_hasProducts hP
  exact hasInitial_of_weakly_initial_and_hasWideEqualizers hT

/-- The solution set condition for `G : A ⥤ B`: every arrow into `G X` factors through a
member of a set-sized family of arrows from the source object. -/
@[book_ref "extC-def-solution-set"]
abbrev HasSolutionSetCondition {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
    (G : A ⥤ B) := CategoryTheory.SolutionSetCondition.{w} G

/-- General Adjoint Functor Theorem (Riehl, Theorem 4.7.3). -/
@[book_ref "extC-thm-gatc"]
theorem general_adjoint_functor_theorem {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] [LocallySmall.{w} A] [HasLimitsOfSize.{w, w} A]
    (G : A ⥤ B) [PreservesLimitsOfSize.{w, w} G] (hG : HasSolutionSetCondition.{w} G) :
    G.IsRightAdjoint :=
  Categories.AdjointFunctorTheorems.generalAdjointFunctorTheorem G hG

end Categories.AdjointFunctorTheorems

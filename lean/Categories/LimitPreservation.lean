module

public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib
public meta import WebMeta
public import Categories.Limits


/-
The Lean counterpart of Extended Note B, "Advanced Limits and Colimits".

Only names verified against this mathlib version are used. The region exhibits how
`Limits.HasLimits`, `Limits.PreservesLimitsOfShape` and
`Adjunction.leftAdjoint_preservesColimits` are stated, and reads the typeclass
definitions off as the cone-level statements of Riehl §3.4.
-/

@[expose]
public section

namespace Categories.LimitPreservation

open _root_.CategoryTheory

universe u v u' v' w w'

-- BEGIN: extB-preservation
variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D]
variable {J : Type w} [Category.{w'} J]

/-- Completeness at a shape no larger than the hom-sets. -/
theorem hasLimit_of_hasLimits [CategoryTheory.Limits.HasLimits C] {Js : Type v} [Category.{v} Js]
    (K : Js ⥤ C) : CategoryTheory.Limits.HasLimit K :=
  inferInstance

/-- `PreservesLimitsOfShape`, read off at the level of cones. -/
noncomputable def isLimit_mapCone_of_preservesLimitsOfShape {F : C ⥤ D}
    [CategoryTheory.Limits.PreservesLimitsOfShape J F] {K : J ⥤ C} {c : CategoryTheory.Limits.Cone K}
    (hc : CategoryTheory.Limits.IsLimit c) : CategoryTheory.Limits.IsLimit (F.mapCone c) :=
  CategoryTheory.Limits.isLimitOfPreserves F hc

/-- Preservation as an isomorphism of limits. -/
noncomputable def preservesLimitIso (F : C ⥤ D) (K : J ⥤ C)
    [CategoryTheory.Limits.PreservesLimit K F] [CategoryTheory.Limits.HasLimit K] :
    F.obj (CategoryTheory.Limits.limit K) ≅ CategoryTheory.Limits.limit (K ⋙ F) :=
  _root_.CategoryTheory.preservesLimitIso F K

/-- A left adjoint preserves all small colimits (Riehl §4.5). -/
theorem leftAdjoint_preserves_all_colimits {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) :
    CategoryTheory.Limits.PreservesColimits F :=
  adj.leftAdjoint_preservesColimits

-- END: extB-preservation

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Functor

variable {J : Type w} [Category.{w'} J]
variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D]

/-- Preservation of limits of a fixed shape: every limiting cone is sent to a limiting cone. -/
@[book_ref "extB-def-preserves"]
abbrev preservesLimitsOfShape (F : C ⥤ D) : Prop :=
  CategoryTheory.Limits.PreservesLimitsOfShape J F

/-- Reflection of limits of a fixed shape: a cone is limiting if its image is. -/
@[book_ref "extB-def-reflects"]
abbrev reflectsLimitsOfShape (F : C ⥤ D) : Prop :=
  CategoryTheory.Limits.ReflectsLimitsOfShape J F

/-- Creation of limits of a fixed shape, with a lift and reflection of all lifted limits. -/
@[book_ref "extB-def-creates"]
abbrev createsLimitsOfShape (F : C ⥤ D) :=
  _root_.CategoryTheory.CreatesLimitsOfShape J F

/-- A functor creating limits preserves and reflects them when the target has the shape-limits. -/
@[book_ref "extB-prop-creation"]
theorem createsLimits_preserves_and_reflects (F : C ⥤ D)
    [_root_.CategoryTheory.CreatesLimitsOfShape J F]
    [CategoryTheory.Limits.HasLimitsOfShape J C] [CategoryTheory.Limits.HasLimitsOfShape J D] :
    CategoryTheory.Limits.PreservesLimitsOfShape J F ∧ CategoryTheory.Limits.ReflectsLimitsOfShape J F := by
  exact ⟨inferInstance, inferInstance⟩

section LimitFunctor

variable [CategoryTheory.Limits.HasLimitsOfShape J C]

/-- The unique map between chosen limits induced by a natural transformation. -/
theorem limitMap_unique {F G : J ⥤ C} (α : F ⟶ G) :
    ∃! h : CategoryTheory.Limits.limit F ⟶ CategoryTheory.Limits.limit G,
      ∀ j, h ≫ CategoryTheory.Limits.limit.π G j = CategoryTheory.Limits.limit.π F j ≫ α.app j := by
  refine ⟨CategoryTheory.Limits.lim.map α, ?_, ?_⟩
  · intro j
    simp
  · intro h hh
    apply (CategoryTheory.Limits.limit.isLimit G).hom_ext
    intro j
    calc
      h ≫ CategoryTheory.Limits.limit.π G j = CategoryTheory.Limits.limit.π F j ≫ α.app j := hh j
      _ = CategoryTheory.Limits.lim.map α ≫ CategoryTheory.Limits.limit.π G j := (CategoryTheory.Limits.limMap_π α j).symm

/-- The chosen limit objects and the maps induced by natural transformations form a functor. -/
@[book_ref "extB-thm-lim-functor"]
theorem limitFunctor_laws :
    (∀ {F G : J ⥤ C} (α : F ⟶ G),
      ∃! h : CategoryTheory.Limits.limit F ⟶ CategoryTheory.Limits.limit G,
        ∀ j, h ≫ CategoryTheory.Limits.limit.π G j = CategoryTheory.Limits.limit.π F j ≫ α.app j) ∧
    (∀ {F G : J ⥤ C} (α : F ⟶ G) j,
      CategoryTheory.Limits.lim.map α ≫ CategoryTheory.Limits.limit.π G j = CategoryTheory.Limits.limit.π F j ≫ α.app j) ∧
    (∀ F : J ⥤ C, CategoryTheory.Limits.lim.map (𝟙 F) = 𝟙 (CategoryTheory.Limits.limit F)) ∧
    (∀ {F G H : J ⥤ C} (α : F ⟶ G) (β : G ⟶ H),
      CategoryTheory.Limits.lim.map (α ≫ β) = CategoryTheory.Limits.lim.map α ≫ CategoryTheory.Limits.lim.map β) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F G α
    exact limitMap_unique α
  · intro F G α j
    simp
  · intro F
    exact CategoryTheory.Limits.lim.map_id F
  · intro F G H α β
    exact CategoryTheory.Limits.lim.map_comp α β

end LimitFunctor

section Representability

/-- A limit represents the functor of cones, naturally in the diagram and the apex. -/
@[book_ref "extB-thm-representable-limit"]
noncomputable def limitRepresentsCones [CategoryTheory.Limits.HasLimitsOfShape J C] :=
  CategoryTheory.Limits.limYoneda (J := J) (C := C)

end Representability

section Completeness

/-- Completeness means having all limits of the size allowed by the category's universes. -/
@[book_ref "extB-def-complete"]
abbrev Complete (C : Type u) [Category.{v} C] : Prop := CategoryTheory.Limits.HasLimits C

/-- Cocompleteness means having all colimits of the size allowed by the category's universes. -/
@[book_ref "extB-def-complete"]
abbrev Cocomplete (C : Type u) [Category.{v} C] : Prop := CategoryTheory.Limits.HasColimits C

/-- Finite completeness means having limits of every finite shape. -/
@[book_ref "extB-def-complete"]
abbrev FinitelyComplete (C : Type u) [Category.{v} C] : Prop := CategoryTheory.Limits.HasFiniteLimits C

/-- Finite cocompleteness means having colimits of every finite shape. -/
@[book_ref "extB-def-complete"]
abbrev FinitelyCocomplete (C : Type u) [Category.{v} C] : Prop := CategoryTheory.Limits.HasFiniteColimits C

/-- Small products and equalizers suffice to construct all small limits. -/
@[book_ref "extB-thm-complete"]
theorem hasLimits_of_hasProducts_and_hasEqualizers (C : Type u) [Category.{v} C]
    [CategoryTheory.Limits.HasProducts.{v} C] [CategoryTheory.Limits.HasEqualizers C] : CategoryTheory.Limits.HasLimits C := by
  exact Categories.Limits.all_small_limits_of_products_and_equalizers C

end Completeness

section Fubini

variable {K : Type w'} [Category.{v'} K]
variable {G : J × K ⥤ C}

/-- The product-shaped limit is isomorphic to either iterated limit. -/
@[book_ref "extB-thm-limits-commute"]
noncomputable def limitsCommute [CategoryTheory.Limits.HasLimitsOfShape K C]
    [CategoryTheory.Limits.HasLimitsOfShape J C] [CategoryTheory.Limits.HasLimit G]
    [CategoryTheory.Limits.HasLimit (curry.obj G ⋙ CategoryTheory.Limits.lim)]
    [CategoryTheory.Limits.HasLimit ((curry.obj G).flip ⋙ CategoryTheory.Limits.lim)] :
    (CategoryTheory.Limits.limit G ≅ CategoryTheory.Limits.limit (curry.obj G ⋙ CategoryTheory.Limits.lim)) ×
      (CategoryTheory.Limits.limit ((curry.obj G).flip ⋙ CategoryTheory.Limits.lim) ≅
        CategoryTheory.Limits.limit (curry.obj G ⋙ CategoryTheory.Limits.lim)) :=
  ⟨CategoryTheory.Limits.limitIsoLimitCurryCompLim G,
    CategoryTheory.Limits.limitFlipCompLimIsoLimitCompLim (curry.obj G)⟩

/-- The product-to-iterated comparison is natural in the diagram. -/
theorem limitCurryFubini_natural {G H : J × K ⥤ C}
    [CategoryTheory.Limits.HasLimitsOfShape K C] [CategoryTheory.Limits.HasLimit G] [CategoryTheory.Limits.HasLimit H]
    [CategoryTheory.Limits.HasLimit (curry.obj G ⋙ CategoryTheory.Limits.lim)]
    [CategoryTheory.Limits.HasLimit (curry.obj H ⋙ CategoryTheory.Limits.lim)] (α : G ⟶ H) :
    CategoryTheory.Limits.limMap α ≫ (CategoryTheory.Limits.limitIsoLimitCurryCompLim H).hom =
      (CategoryTheory.Limits.limitIsoLimitCurryCompLim G).hom ≫
        CategoryTheory.Limits.limMap (whiskerRight (curry.map α) CategoryTheory.Limits.lim) := by
  apply (CategoryTheory.Limits.limit.isLimit (curry.obj H ⋙ CategoryTheory.Limits.lim)).hom_ext
  intro j
  apply (CategoryTheory.Limits.limit.isLimit ((curry.obj H).obj j)).hom_ext
  intro k
  simp [Category.assoc]
  rw [← CategoryTheory.Limits.limitIsoLimitCurryCompLim_hom_π_π_assoc]

/-- The interchange between the two iterated limits is natural in the diagram. -/
theorem limitFlipFubini_natural {F F' : J ⥤ K ⥤ C}
    [CategoryTheory.Limits.HasLimitsOfShape J C] [CategoryTheory.Limits.HasLimitsOfShape K C]
    [CategoryTheory.Limits.HasLimit (F ⋙ CategoryTheory.Limits.lim)] [CategoryTheory.Limits.HasLimit (F' ⋙ CategoryTheory.Limits.lim)]
    [CategoryTheory.Limits.HasLimit (F.flip ⋙ CategoryTheory.Limits.lim)] [CategoryTheory.Limits.HasLimit (F'.flip ⋙ CategoryTheory.Limits.lim)]
    (α : F ⟶ F') :
    CategoryTheory.Limits.limMap (whiskerRight ((flipFunctor J K C).map α) CategoryTheory.Limits.lim) ≫
      (CategoryTheory.Limits.limitFlipCompLimIsoLimitCompLim F').hom =
    (CategoryTheory.Limits.limitFlipCompLimIsoLimitCompLim F).hom ≫
      CategoryTheory.Limits.limMap (whiskerRight α CategoryTheory.Limits.lim) := by
  apply (CategoryTheory.Limits.limit.isLimit (F' ⋙ CategoryTheory.Limits.lim)).hom_ext
  intro j
  apply (CategoryTheory.Limits.limit.isLimit ((F'.obj j))).hom_ext
  intro k
  simp [Category.assoc]
  rw [CategoryTheory.Limits.limitFlipCompLimIsoLimitCompLim_hom_π_π_assoc]


end Fubini

section LocalTerminal

/-- In a category with exactly one arrow between each pair of objects, every cone is limiting. -/
private def isLimit_of_unique_homs {I : Type w} [Category.{w'} I] {E : Type u'}
    [Category.{v'} E] [∀ X Y : E, Unique (X ⟶ Y)] {F : I ⥤ E} (c : CategoryTheory.Limits.Cone F) :
    CategoryTheory.Limits.IsLimit c where
  lift s := (inferInstance : Unique (s.pt ⟶ c.pt)).default
  fac _s _i := Subsingleton.elim _ _
  uniq _s m _hm := (inferInstance : Unique (_s.pt ⟶ c.pt)).uniq m

/-- There is a unique morphism between each pair in the terminal category. -/
private instance uniqueHomDiscretePUnit (X Y : Discrete PUnit) : Unique (X ⟶ Y) where
  default := eqToHom (Subsingleton.elim X Y)
  uniq _ := Subsingleton.elim _ _

/-- Every functor to the terminal category preserves limits of every shape. -/
theorem preservesLimits_into_terminal (E : Type u') [Category.{v'} E]
    (F : E ⥤ Discrete PUnit) (I : Type w) [Category.{w'} I] :
    CategoryTheory.Limits.PreservesLimitsOfShape I F := by
  constructor
  intro K
  constructor
  intro c hc
  exact ⟨isLimit_of_unique_homs (F.mapCone c)⟩

/-- For a functor into the terminal category, reflection is equivalent to every source cone
already being limiting. -/
theorem reflects_iff_every_cone_is_limit (E : Type u') [Category.{v'} E]
    (F : E ⥤ Discrete PUnit) (I : Type w) [Category.{w'} I] :
    CategoryTheory.Limits.ReflectsLimitsOfShape I F ↔
      ∀ (K : I ⥤ E) (c : CategoryTheory.Limits.Cone K), Nonempty (CategoryTheory.Limits.IsLimit c) := by
  constructor
  · intro h K c
    exact h.reflectsLimit.reflects (isLimit_of_unique_homs (F.mapCone c))
  · intro hall
    constructor
    intro K
    constructor
    intro c hc
    exact hall K c

/-- The empty set is not a terminal object in `Type`. -/
private theorem pempty_not_terminal : ¬ Nonempty (CategoryTheory.Limits.IsTerminal (PEmpty : Type)) := by
  rintro ⟨h⟩
  have f : PUnit → PEmpty := h.from PUnit
  exact PEmpty.elim (f PUnit.unit)

/-- The terminal category, represented by `Discrete PUnit`. -/
def terminalCategory : Discrete PUnit := ⟨PUnit.unit⟩

/-- The unique functor from the terminal category selecting the empty set. -/
def fromTerminalToEmpty : Discrete PUnit ⥤ Type :=
  (Functor.const (Discrete PUnit)).obj PEmpty

/-- The functor selecting the empty set reflects the empty limit but does not preserve it. -/
@[book_ref "extB-ex-reflects-not-preserve"]
theorem emptySetFunctor_reflects_not_preserves :
    CategoryTheory.Limits.ReflectsLimit (Functor.empty.{0} (Discrete PUnit)) fromTerminalToEmpty ∧
    ¬ CategoryTheory.Limits.PreservesLimit (Functor.empty.{0} (Discrete PUnit)) fromTerminalToEmpty := by
  constructor
  · constructor
    intro c hc
    exact ⟨isLimit_of_unique_homs c⟩
  · intro hpres
    have hsource : CategoryTheory.Limits.IsLimit (CategoryTheory.Limits.asEmptyCone terminalCategory) :=
      isLimit_of_unique_homs _
    rcases hpres.preserves hsource with ⟨him⟩
    have hterm : Nonempty (CategoryTheory.Limits.IsTerminal (PEmpty : Type)) :=
      ⟨(CategoryTheory.Limits.isLimitMapConeEmptyConeEquiv fromTerminalToEmpty terminalCategory) him⟩
    exact pempty_not_terminal hterm

/-- The diagram with one object and value `Bool`. -/
def boolDiagram : Discrete PUnit ⥤ Type :=
  (Functor.const (Discrete PUnit)).obj Bool

/-- The cone with singleton apex and constant false projection. -/
private def singletonBoolCone : CategoryTheory.Limits.Cone boolDiagram where
  pt := PUnit
  π := Discrete.natTrans (fun _ => ↾fun _ : PUnit => false)

/-- The cone with apex `Bool` and identity projection. -/
private def boolIdentityCone : CategoryTheory.Limits.Cone boolDiagram where
  pt := Bool
  π := Discrete.natTrans (fun _ => 𝟙 Bool)

private def boolIdentityCone_isLimit : CategoryTheory.Limits.IsLimit boolIdentityCone where
  lift s := s.π.app terminalCategory
  fac s j := by
    have hj : j = terminalCategory := Subsingleton.elim _ _
    subst j
    change s.π.app terminalCategory ≫ 𝟙 Bool = s.π.app terminalCategory
    exact Category.comp_id _
  uniq s m hm := by
    have h := hm terminalCategory
    change m ≫ 𝟙 Bool = s.π.app terminalCategory at h
    exact (Category.comp_id m).symm.trans h

/-- The singleton cone over `Bool` is not a limit cone in `Type`. -/
private theorem singletonBoolCone_not_limit : ¬ Nonempty (CategoryTheory.Limits.IsLimit singletonBoolCone) := by
  rintro ⟨h⟩
  let e := h.conePointUniqueUpToIso boolIdentityCone_isLimit
  have hcard : Fintype.card PUnit = Fintype.card Bool := Fintype.card_congr e.toEquiv
  norm_num at hcard

/-- The unique functor from `Type` to the terminal category preserves every limit,
but does not reflect the displayed singleton cone over `Bool`. -/
@[book_ref "extB-ex-preserves-not-reflect"]
theorem typeToTerminal_preserves_not_reflects :
    (∀ (I : Type w) [Category.{w'} I], CategoryTheory.Limits.PreservesLimitsOfShape I
      ((Functor.const Type).obj terminalCategory)) ∧
    ¬ CategoryTheory.Limits.ReflectsLimit boolDiagram ((Functor.const Type).obj terminalCategory) := by
  constructor
  · intro I _
    exact preservesLimits_into_terminal Type _ I
  · intro hreflects
    rcases hreflects.reflects (isLimit_of_unique_homs
      (((Functor.const Type).obj terminalCategory).mapCone singletonBoolCone)) with
      ⟨h⟩
    exact singletonBoolCone_not_limit ⟨h⟩

end LocalTerminal

end Categories.LimitPreservation

module

public import Mathlib
public import Mathlib.CategoryTheory.Galois.Basic
public import Mathlib.CategoryTheory.Galois.GaloisObjects
public import Mathlib.CategoryTheory.Galois.Decomposition
public import Mathlib.CategoryTheory.Galois.Prorepresentability
public import Mathlib.CategoryTheory.Galois.Topology
public import Mathlib.CategoryTheory.Galois.Action
public import Mathlib.CategoryTheory.Galois.ContAction
public import Mathlib.CategoryTheory.Galois.Equivalence
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Galois.Examples
public import Mathlib.CategoryTheory.Galois.EssSurj
public import Mathlib.CategoryTheory.Galois.Full
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public meta import WebMeta

@[expose] public section
namespace AlgebraicGeometryAndNumberTheory.GrothendieckGalois

open CategoryTheory
open scoped FintypeCatDiscrete

universe u v w

/-- The categorical axioms and a chosen finite-set-valued fiber functor. -/
@[book_ref "p10-gal-def-galois-cat"]
abbrev PreGaloisCategory := CategoryTheory.PreGaloisCategory

@[book_ref "p10-gal-def-galois-cat"]
abbrev FiberFunctor {C : Type u} [Category.{v, u} C] [CategoryTheory.PreGaloisCategory C]
    (F : C ⥤ FintypeCat.{w}) := CategoryTheory.PreGaloisCategory.FiberFunctor F

@[book_ref "p10-gal-def-galois-cat"]
abbrev GaloisCategory := CategoryTheory.GaloisCategory

/-- Connected and Galois objects, with freeness and transitivity detected on fibers. -/
@[book_ref "p10-gal-def-connected-galois"]
abbrev IsConnected {C : Type u} [Category.{v, u} C] (X : C) :=
  CategoryTheory.PreGaloisCategory.IsConnected X

@[book_ref "p10-gal-def-connected-galois"]
abbrev IsGalois {C : Type u} [Category.{v, u} C]
    [CategoryTheory.GaloisCategory C] (X : C) :=
  CategoryTheory.PreGaloisCategory.IsGalois X

@[book_ref "p10-gal-def-connected-galois"]
abbrev isGaloisIffPretransitive {C : Type u} [Category.{v, u} C]
    [CategoryTheory.GaloisCategory C] (F : C ⥤ FintypeCat.{w})
    [CategoryTheory.PreGaloisCategory.FiberFunctor F] (X : C)
    [CategoryTheory.PreGaloisCategory.IsConnected X] :=
  CategoryTheory.PreGaloisCategory.isGalois_iff_pretransitive (F := F) X

@[book_ref "p10-gal-def-connected-galois"]
abbrev connectedObjectEvaluationInjective {C : Type u} [Category.{v, u} C]
    [CategoryTheory.PreGaloisCategory C] (F : C ⥤ FintypeCat.{w})
    [CategoryTheory.PreGaloisCategory.FiberFunctor F] (X : C)
    [CategoryTheory.PreGaloisCategory.IsConnected X] (x : F.obj X) :=
  CategoryTheory.PreGaloisCategory.evaluation_aut_injective_of_isConnected F X x

@[book_ref "p10-gal-def-connected-galois"]
noncomputable abbrev galoisObjectEvaluationEquiv {C : Type u} [Category.{v, u} C]
    [CategoryTheory.GaloisCategory C] (F : C ⥤ FintypeCat.{w})
    [CategoryTheory.PreGaloisCategory.FiberFunctor F] (X : C)
    [CategoryTheory.PreGaloisCategory.IsGalois X] (x : F.obj X) :=
  CategoryTheory.PreGaloisCategory.evaluationEquivOfIsGalois F X x

@[book_ref "p10-gal-def-connected-galois"]
theorem connectedFiberIsPretransitive {C : Type u} [Category.{v, u} C]
    [CategoryTheory.GaloisCategory C] (F : C ⥤ FintypeCat.{w})
    [CategoryTheory.PreGaloisCategory.FiberFunctor F] (X : C)
    [CategoryTheory.PreGaloisCategory.IsConnected X] :
    MulAction.IsPretransitive (Aut F) (F.obj X) := inferInstance

/-- Connected-component decomposition, Galois covers, and the pointed pro-representing system. -/
@[book_ref "p10-gal-prop-decomp"]
abbrev connectedComponentDecomposition {C : Type u} [Category.{v, u} C]
    [CategoryTheory.GaloisCategory C] (X : C) :=
  CategoryTheory.PreGaloisCategory.has_decomp_connected_components X

@[book_ref "p10-gal-prop-decomp"]
abbrev existsGaloisObjectOverConnected {C : Type u} [Category.{v, u} C]
    [CategoryTheory.GaloisCategory C] (F : C ⥤ FintypeCat.{w})
    [CategoryTheory.PreGaloisCategory.FiberFunctor F] (X : C)
    [CategoryTheory.PreGaloisCategory.IsConnected X] :=
  CategoryTheory.PreGaloisCategory.exists_hom_from_galois_of_connected F X

@[book_ref "p10-gal-prop-decomp"]
abbrev PointedGaloisObject {C : Type u} [Category.{v, u} C]
    [CategoryTheory.GaloisCategory C] (F : C ⥤ FintypeCat.{w}) :=
  CategoryTheory.PreGaloisCategory.PointedGaloisObject F

@[book_ref "p10-gal-prop-decomp"]
abbrev prorepresentingCocone {C : Type u} [Category.{v, u} C]
    [CategoryTheory.GaloisCategory C] (F : C ⥤ FintypeCat.{v})
    [CategoryTheory.PreGaloisCategory.FiberFunctor F] :
    CategoryTheory.Limits.Cocone
      ((CategoryTheory.PreGaloisCategory.PointedGaloisObject.incl (C := C) F).op ⋙ CategoryTheory.coyoneda) :=
  CategoryTheory.PreGaloisCategory.PointedGaloisObject.cocone (C := C) F

@[book_ref "p10-gal-prop-decomp"]
noncomputable abbrev prorepresentingCoconeIsColimit {C : Type u} [Category.{v, u} C]
    [CategoryTheory.GaloisCategory C] (F : C ⥤ FintypeCat.{v})
    [CategoryTheory.PreGaloisCategory.FiberFunctor F] :
    CategoryTheory.Limits.IsColimit
      (CategoryTheory.PreGaloisCategory.PointedGaloisObject.cocone (C := C) F) :=
  CategoryTheory.PreGaloisCategory.PointedGaloisObject.isColimit (C := C) F

/-- The fundamental group is `Aut F`, with its canonical profinite topology. -/
@[book_ref "p10-gal-def-pi1"]
abbrev fundamentalGroup {C : Type u} [Category.{v, u} C]
    (F : C ⥤ FintypeCat.{w}) := Aut F

@[book_ref "p10-gal-def-pi1"]
theorem autIsFundamentalGroup {C : Type u} [Category.{v, u} C]
    [CategoryTheory.GaloisCategory C] (F : C ⥤ FintypeCat.{w})
    [CategoryTheory.PreGaloisCategory.FiberFunctor F] :
    CategoryTheory.PreGaloisCategory.IsFundamentalGroup F (Aut F) := inferInstance

@[book_ref "p10-gal-def-pi1"]
theorem fundamentalGroupIsCompact {C : Type u} [Category.{v, u} C]
    [CategoryTheory.PreGaloisCategory C] (F : C ⥤ FintypeCat.{w})
    [CategoryTheory.PreGaloisCategory.FiberFunctor F] : CompactSpace (Aut F) := inferInstance

@[book_ref "p10-gal-def-pi1"]
theorem fundamentalGroupIsTotallyDisconnected {C : Type u} [Category.{v, u} C]
    [CategoryTheory.PreGaloisCategory C] (F : C ⥤ FintypeCat.{w})
    [CategoryTheory.PreGaloisCategory.FiberFunctor F] : TotallyDisconnectedSpace (Aut F) := inferInstance

@[book_ref "p10-gal-def-pi1"]
theorem fundamentalGroupIsTopologicalGroup {C : Type u} [Category.{v, u} C]
    [CategoryTheory.PreGaloisCategory C] (F : C ⥤ FintypeCat.{w})
    [CategoryTheory.PreGaloisCategory.FiberFunctor F] : IsTopologicalGroup (Aut F) := inferInstance

/-- Finite sets with continuous action of a topological monoid. -/
@[book_ref "p10-gal-thm-main-equiv"]
abbrev FiniteContinuousAction (G : Type u) [Monoid G] [TopologicalSpace G] :=
  ContAction FintypeCat.{v} G

/-- The fiber functor lifted to finite continuous actions of its automorphism group. -/
@[book_ref "p10-gal-thm-main-equiv"]
abbrev mainEquivalenceFunctor {C : Type u} [Category.{v, u} C]
    [CategoryTheory.GaloisCategory C] (F : C ⥤ FintypeCat.{w})
    [CategoryTheory.PreGaloisCategory.FiberFunctor F] :=
  CategoryTheory.PreGaloisCategory.functorToContAction F

@[book_ref "p10-gal-thm-main-equiv"]
theorem mainEquivalenceFunctorIsEquivalence {C : Type u} [Category.{v, u} C]
    [CategoryTheory.GaloisCategory C] (F : C ⥤ FintypeCat.{w})
    [CategoryTheory.PreGaloisCategory.FiberFunctor F] :
    (mainEquivalenceFunctor F).IsEquivalence := inferInstance

/-- Connected fibers are homogeneous spaces by open stabilizers; Galois stabilizers are normal. -/
@[book_ref "p10-gal-cor-subgroup-corr"]
noncomputable abbrev connectedObjectAsStabilizerQuotient {C : Type u}
    [Category.{v, u} C] [CategoryTheory.GaloisCategory C]
    {F : C ⥤ FintypeCat.{u}} [CategoryTheory.PreGaloisCategory.FiberFunctor F] :=
  CategoryTheory.PreGaloisCategory.fiberIsoQuotientStabilizer (C := C) (F := F)


@[book_ref "p10-gal-cor-subgroup-corr"]
abbrev galoisStabilizerIsNormal {C : Type u} [Category.{v, u} C]
    [CategoryTheory.GaloisCategory C] (F : C ⥤ FintypeCat.{w})
    [CategoryTheory.PreGaloisCategory.FiberFunctor F] (X : C)
    [CategoryTheory.PreGaloisCategory.IsGalois X] (x : F.obj X) :=
  CategoryTheory.PreGaloisCategory.stabilizer_normal_of_isGalois F X x

@[book_ref "p10-gal-cor-subgroup-corr"]
abbrev finiteActionConnectedIffTransitive :=
  CategoryTheory.FintypeCat.Action.isConnected_iff_transitive

@[book_ref "p10-gal-cor-subgroup-corr"]
noncomputable def connectedFiniteActionAsStabilizerQuotient {G : Type u} [Group G] [Finite G]
    (X : Action FintypeCat.{u} G) [CategoryTheory.PreGaloisCategory.IsConnected X]
    (x : X.V.obj) [Fintype (G ⧸ MulAction.stabilizer G x)] :
    X ≅ Action.FintypeCat.ofMulAction G ↧(G ⧸ MulAction.stabilizer G x) :=
  CategoryTheory.FintypeCat.isoQuotientStabilizerOfIsConnected X x

/-- The finite-group action example and its forgetful finite-set fiber functor. -/
@[book_ref "p10-gal-ex-fields"]
theorem finiteGroupActionCategoryIsGalois (G : Type u) [Group G] [Finite G] :
    CategoryTheory.GaloisCategory (Action FintypeCat.{w} G) := inferInstance

@[book_ref "p10-gal-ex-fields"]
theorem finiteGroupActionForgetfulIsFiberFunctor (G : Type u) [Group G] [Finite G] :
    CategoryTheory.PreGaloisCategory.FiberFunctor
      (Action.forget FintypeCat.{w} G) := inferInstance

/-- Mathlib's absolute Galois group carries the Krull topology. -/
@[book_ref "p10-gal-ex-fields"]
abbrev absoluteGaloisGroup (K : Type u) [Field K] := Field.absoluteGaloisGroup K

@[book_ref "p10-gal-ex-fields"]
theorem absoluteGaloisGroupIsTopologicalGroup (K : Type u) [Field K] :
    IsTopologicalGroup (Field.absoluteGaloisGroup K) := inferInstance

/-- The absolute Galois group used in the real-field exercise. -/
@[book_ref "p10-gal-exer-real"]
abbrev realAbsoluteGaloisGroup := Field.absoluteGaloisGroup ℝ

/-- Finite continuous `Aut F`-sets are the abstract monodromy category for finite coverings. -/
@[book_ref "p10-gal-ex-coverings"]
abbrev finiteCoveringMonodromyCategory {C : Type u} [Category.{v, u} C]
    [CategoryTheory.GaloisCategory C] (F : C ⥤ FintypeCat.{w})
    [CategoryTheory.PreGaloisCategory.FiberFunctor F] :=
  ContAction FintypeCat.{w} (Aut F)

end AlgebraicGeometryAndNumberTheory.GrothendieckGalois

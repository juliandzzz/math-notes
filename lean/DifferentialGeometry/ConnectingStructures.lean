module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace DifferentialGeometry.ConnectingStructures

open CategoryTheory

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 500000

universe u₁ u₂ v₁ v₂ w

/-- A functorial invariant is a functor between the chosen source and target categories. -/
@[book_ref "co4-u6-def-invariant"]
abbrev FunctorialInvariant (C : Type u₁) (D : Type u₂) [Category.{v₁} C] [Category.{v₂} D] :=
  C ⥤ D

/-- Homotopy invariance means homotopic morphisms induce the same target morphism. -/
@[book_ref "co4-u6-def-invariant"]
def IsHomotopyInvariant {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (F : C ⥤ D) (homotopic : ∀ {X Y : C}, (X ⟶ Y) → (X ⟶ Y) → Prop) : Prop :=
  ∀ {X Y : C} (f g : X ⟶ Y), homotopic f g → F.map f = F.map g

/-- A functor is conservative when it reflects isomorphisms of morphisms. -/
@[book_ref "co4-u6-def-invariant"]
def IsConservative {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (F : C ⥤ D) : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso (F.map f) → IsIso f

/-- Functors preserve isomorphisms, with the image of the inverse as inverse. -/
@[book_ref "co4-u6-exer-functor-iso"]
def mapIsoWithInverse {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (F : C ⥤ D) {X Y : C} (i : X ≅ Y) : F.obj X ≅ F.obj Y :=
  F.mapIso i

/-- The inverse of the mapped isomorphism is the image of the original inverse. -/
@[book_ref "co4-u6-exer-functor-iso"]
theorem mapIsoWithInverse_inv {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (F : C ⥤ D) {X Y : C} (i : X ≅ Y) :
    (mapIsoWithInverse F i).inv = F.map i.inv := by
  rfl

/-- A path between basepoints identifies their fundamental groups by conjugation. -/
@[book_ref "co4-u6-exer-basepoint"]
noncomputable abbrev fundamentalGroupChangeOfBasepoint {X : Type*} [TopologicalSpace X]
    {x₀ x₁ : X} (p : Path x₀ x₁) : FundamentalGroup X x₀ ≃* FundamentalGroup X x₁ :=
  FundamentalGroup.fundamentalGroupMulEquivOfPath p

/-- A continuous map induces a homomorphism on fundamental groups at the corresponding basepoints. -/
@[book_ref "co4-u6-thm-pi1-functor"]
noncomputable abbrev fundamentalGroupMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) : FundamentalGroup X x →* FundamentalGroup Y (f x) :=
  FundamentalGroup.map f x

/-- The degree-`n` singular homology functor with integer coefficients. -/
@[book_ref "co4-u6-thm-homology-functor"]
noncomputable abbrev singularHomologyFunctor (n : ℕ) : TopCat ⥤ AddCommGrpCat :=
  (AlgebraicTopology.singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)

/-- Singular homology sends every pair of composable continuous maps to their composite map. -/
@[book_ref "co4-u6-thm-homology-functor"]
theorem singularHomology_map_comp (n : ℕ) {X Y Z : TopCat} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (singularHomologyFunctor n).map (f ≫ g) =
      (singularHomologyFunctor n).map f ≫ (singularHomologyFunctor n).map g :=
  (singularHomologyFunctor n).map_comp f g

/-- Homotopic maps induce the same map on singular homology with integer coefficients. -/
@[book_ref "co4-u6-thm-homology-functor"]
theorem singularHomology_homotopy_invariant {X Y : TopCat} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (n : ℕ) :
    HomologicalComplex.homologyMap
        (((AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat).obj
          (AddCommGrpCat.of ℤ)).map f) n =
      HomologicalComplex.homologyMap
        (((AlgebraicTopology.singularChainComplexFunctor AddCommGrpCat).obj
          (AddCommGrpCat.of ℤ)).map g) n := by
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (C := AddCommGrpCat) H (AddCommGrpCat.of ℤ) n

/-- Restriction of representations along a group homomorphism. -/
@[book_ref "co4-u6-prop-restriction"]
abbrev restrictionOfRepresentations {k G H : Type*} [Field k] [Group G] [Group H]
    (φ : G →* H) : Rep k H ⥤ Rep k G :=
  Rep.resFunctor (k := k) (G := H) (H := G) φ

/-- Restriction precomposes the representation with the group homomorphism. -/
@[book_ref "co4-u6-prop-restriction"]
theorem restrictionOfRepresentations_obj_ρ {k G H : Type*} [Field k] [Group G] [Group H]
    (φ : G →* H) (V : Rep k H) :
    ((restrictionOfRepresentations φ).obj V).ρ = V.ρ.comp φ :=
  rfl

/-- Restriction leaves each intertwining linear map unchanged. -/
@[book_ref "co4-u6-prop-restriction"]
theorem restrictionOfRepresentations_map {k G H : Type*} [Field k] [Group G] [Group H]
    (φ : G →* H) {V W : Rep k H} (T : V ⟶ W) :
    ((restrictionOfRepresentations φ).map T).hom.toLinearMap = T.hom.toLinearMap :=
  rfl

/-- Restriction is contravariant with respect to composition of group homomorphisms. -/
@[book_ref "co4-u6-prop-restriction"]
theorem restrictionOfRepresentations_comp {k G H K : Type*} [Field k]
    [Group G] [Group H] [Group K] (φ : G →* H) (ψ : H →* K) :
    restrictionOfRepresentations (k := k) (G := G) (H := K) (ψ.comp φ) =
      restrictionOfRepresentations (k := k) (G := H) (H := K) ψ ⋙
        restrictionOfRepresentations (k := k) (G := G) (H := H) φ := by
  rfl

/-- Restriction along the identity group homomorphism is the identity functor. -/
@[book_ref "co4-u6-prop-restriction"]
theorem restrictionOfRepresentations_id {k G : Type*} [Field k] [Group G] :
    restrictionOfRepresentations (MonoidHom.id G) = 𝟭 (Rep k G) := by
  rfl

end DifferentialGeometry.ConnectingStructures

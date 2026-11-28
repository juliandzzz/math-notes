module

public import Mathlib
public meta import WebMeta
public import TopologyAndHomology.HomotopyAndFundamentalGroup
public import TopologyAndHomology.HomologicalAlgebra



@[expose] public section

namespace TopologyAndHomology.CategoricalInterpretations

open CategoryTheory

universe u v
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 500000

/-- The fundamental groupoid: objects are points and arrows are endpoint-fixed path classes. -/
@[book_ref "co4-xf-def-groupoid"]
abbrev fundamentalGroupoid (X : Type u) [TopologicalSpace X] :=
  FundamentalGroupoid X

/-- The fundamental groupoid construction on topological spaces and continuous maps. -/
@[book_ref "co4-xf-prop-groupoid-functor"]
noncomputable abbrev fundamentalGroupoidFunctor :=
  FundamentalGroupoid.fundamentalGroupoidFunctor

/-- The based fundamental group is the automorphism group of the chosen point. -/
@[book_ref "co4-xf-prop-groupoid-functor"]
theorem fundamentalGroup_eq_end (X : Type u) [TopologicalSpace X] (x : X) :
    FundamentalGroup X x = End (FundamentalGroupoid.mk x) := rfl

/-- A path between basepoints induces the canonical conjugation isomorphism of fundamental groups. -/
@[book_ref "co4-xf-rem-basepoint"]
noncomputable abbrev basepointChange {X : Type u} [TopologicalSpace X] {x₀ x₁ : X}
    (h : _root_.Path x₀ x₁) : FundamentalGroup X x₁ ≃* FundamentalGroup X x₀ :=
  TopologyAndHomology.HomotopyAndFundamentalGroup.basepointChange h

/-- Singular homology with integer coefficients, in a fixed nonnegative degree. -/
@[book_ref "co4-xf-prop-homology-functor"]
noncomputable abbrev singularHomologyFunctor (n : ℕ) : TopCat ⥤ AddCommGrpCat :=
  (AlgebraicTopology.singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)

/-- The homotopy category of integer-indexed chain complexes in an abelian category. -/
@[book_ref "co4-xf-def-homotopy-category"]
abbrev homotopyCategory (A : Type u) [Category.{v} A] [Abelian A] :=
  HomotopyCategory A (ComplexShape.down ℤ)

/-- Chain homotopy is an equivalence relation compatible with composition. -/
@[book_ref "co4-xf-lem-congruence"]
theorem chainHomotopy_is_congruence (A : Type u) [Category.{v} A] [Abelian A] :
    Congruence (homotopic A (ComplexShape.down ℤ)) := by
  infer_instance

/-- The degree-`n` homology functor induced on the homotopy category. -/
@[book_ref "co4-xf-prop-hn-factors"]
noncomputable abbrev homologyOnHomotopyCategory (A : Type u) [Category.{v} A] [Abelian A]
    (n : ℤ) : HomotopyCategory A (ComplexShape.down ℤ) ⥤ A :=
  HomotopyCategory.homologyFunctor A (ComplexShape.down ℤ) n

/-- Its composite with the quotient functor is the homology functor on chain complexes. -/
@[book_ref "co4-xf-prop-hn-factors"]
noncomputable abbrev homologyFactorization (A : Type u) [Category.{v} A] [Abelian A] (n : ℤ) :
    HomotopyCategory.quotient A (ComplexShape.down ℤ) ⋙
      homologyOnHomotopyCategory A n ≅
  HomologicalComplex.homologyFunctor A (ComplexShape.down ℤ) n :=
  HomotopyCategory.homologyFunctorFactors A (ComplexShape.down ℤ) n

/-- The quasi-isomorphisms in the homotopy category: maps inducing homology isomorphisms in every degree. -/
@[book_ref "co4-xf-def-derived"]
abbrev quasiIsomorphisms (A : Type u) [Category.{v} A] [Abelian A] :=
  HomotopyCategory.quasiIso A (ComplexShape.down ℤ)

/-- The localization of integer-indexed chain complexes at quasi-isomorphisms. -/
@[book_ref "co4-xf-def-derived"]
abbrev derivedCategory (A : Type u) [Category.{v} A] [Abelian A]
    [(HomologicalComplex.quasiIso A (ComplexShape.down ℤ)).HasLocalization] :=
  HomologicalComplexUpToQuasiIso A (ComplexShape.down ℤ)

/-- The quotient from the homotopy category to this localization is the derived localization. -/
@[book_ref "co4-xf-def-derived"]
theorem derivedCategory_is_localization (A : Type u) [Category.{v} A] [Abelian A]
    [(HomologicalComplex.quasiIso A (ComplexShape.down ℤ)).HasLocalization] :
    (HomologicalComplexUpToQuasiIso.Qh (C := A) (c := ComplexShape.down ℤ)).IsLocalization
      (quasiIsomorphisms A) := by
  infer_instance

/-- The one-object category whose endomorphism set is the group `G`. -/
@[book_ref "co4-xf-def-bg"]
abbrev BG (G : Type u) [Group G] := CategoryTheory.SingleObj G

end TopologyAndHomology.CategoricalInterpretations

module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib
public meta import WebMeta


/-
Copyright: Part IV notes.
-/


@[expose]
public section

/-!
# Homology as an algebraic construction

Checked companions for Part IV, Unit 2. The singular chain complex of a space `X` with
coefficients in an object `R` of an abelian category `C` is `(singularChainComplexFunctor C).obj R`,
a functor `TopCat ⥤ ChainComplex C ℕ`. This file evaluates it at `C = ModuleCat ℤ`, `R = ℤ`, and
records what mathlib proves about it: functoriality, homotopy invariance of the induced maps on
homology, and the computation of `H₀`.
-/

namespace TopologyAndHomology.SingularHomology

open _root_.CategoryTheory _root_.AlgebraicTopology

/-! ## The singular chain complex -/

-- BEGIN: co4-chain
/-- The singular chain complex functor with `ℤ`-module coefficients, evaluated at the
coefficient module `ℤ`: a functor from spaces to chain complexes of `ℤ`-modules. -/
@[book_ref "co4-u2-def-singular"]
noncomputable def singularChains : TopCat ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)

/-- **The space-to-chain-complex bridge**: a continuous map of spaces induces a chain map of
singular chain complexes, namely the action of the functor `singularChains` on morphisms. -/
noncomputable def singularChainMap {X Y : TopCat} (f : X ⟶ Y) :
    singularChains.obj X ⟶ singularChains.obj Y :=
  singularChains.map f

/-- Functoriality, identity law: the identity map of a space induces the identity chain map. -/
theorem singularChains_map_id (X : TopCat) :
    singularChains.map (𝟙 X) = 𝟙 (singularChains.obj X) :=
  singularChains.map_id X

/-- Functoriality, composition law: a composite of continuous maps induces the composite of
the induced chain maps. -/
theorem singularChains_map_comp {X Y Z : TopCat} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singularChains.map (f ≫ g) = singularChains.map f ≫ singularChains.map g :=
  singularChains.map_comp f g
-- END: co4-chain

/-! ## Singular homology: homotopy invariance and degree zero -/

-- BEGIN: co4-homology
/-- **Homotopy invariance.** Homotopic continuous maps induce the same morphism on singular
homology in every degree. Mathlib proves the stronger statement that the induced chain maps are
chain homotopic and derives this by applying the homology functor. -/
@[book_ref "co4-u2-thm-homotopy-invariance"]
theorem singularHomology_homotopy_invariant {X Y : TopCat} {f g : X ⟶ Y}
    (H : TopCat.Homotopy f g) (n : ℕ) :
    HomologicalComplex.homologyMap (singularChains.map f) n =
      HomologicalComplex.homologyMap (singularChains.map g) n :=
  H.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ ℤ) n

/-- **Degree zero.** `H₀` with coefficients in `ℤ` is the coproduct of one copy of `ℤ` for each
path component of the space (mathlib `TopCat.singularHomology₀Iso`, applied at `R = ℤ`). -/
@[book_ref "co4-u2-thm-h0"]
noncomputable def singularHomologyZeroIso (X : TopCat) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj X
      ≅ ∐ (fun (_ : ZerothHomotopy X) ↦ ModuleCat.of ℤ ℤ) :=
  TopCat.singularHomology₀Iso X (ModuleCat.of ℤ ℤ)
-- END: co4-homology

end TopologyAndHomology.SingularHomology



@[expose] public section

namespace TopologyAndHomology.SingularHomology

open CategoryTheory AlgebraicTopology

/-! ## Singular chains and homology -/

/-- Two successive singular boundary maps compose to zero. -/
@[book_ref "co4-u2-lem-singular-d-squared"]
theorem singularBoundarySquared (X : TopCat) (n : ℕ) :
    (singularChains.obj X).d (n + 2) (n + 1) ≫
      (singularChains.obj X).d (n + 1) n = 0 := by
  exact HomologicalComplex.d_comp_d (singularChains.obj X) (n + 2) (n + 1) n

/-- The degree-`n` homology object of a chain complex of abelian groups. -/
@[book_ref "co4-u2-def-homology"]
noncomputable abbrev homologyGroup (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) :=
  C.homology n

/-- A chain map is a morphism of chain complexes. -/
@[book_ref "co4-u2-def-chain-map"]
abbrev ChainMap (C D : ChainComplex (ModuleCat.{0} ℤ) ℕ) := C ⟶ D

/-- The morphism induced by a chain map on degree-`n` homology. -/
@[book_ref "co4-u2-lem-chain-map"]
noncomputable abbrev inducedHomologyMap {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : C ⟶ D) (n : ℕ) : homologyGroup C n ⟶ homologyGroup D n :=
  HomologicalComplex.homologyMap f n

/-- Induced maps on homology respect composition. -/
@[book_ref "co4-u2-lem-chain-map"]
theorem inducedHomologyMap_comp {C D E : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f : C ⟶ D) (g : D ⟶ E) (n : ℕ) :
    inducedHomologyMap (f ≫ g) n = inducedHomologyMap f n ≫ inducedHomologyMap g n := by
  exact HomologicalComplex.homologyMap_comp f g n

/-- The identity chain map induces the identity on homology. -/
@[book_ref "co4-u2-lem-chain-map"]
theorem inducedHomologyMap_id (C : ChainComplex (ModuleCat.{0} ℤ) ℕ) (n : ℕ) :
    inducedHomologyMap (𝟙 C) n = 𝟙 (homologyGroup C n) := by
  exact HomologicalComplex.homologyMap_id C n

/-! ## Functoriality, homotopy, and degree zero -/

/-- Singular homology with integer coefficients as a functor on spaces. -/
@[book_ref "co4-u2-thm-functoriality"]
noncomputable abbrev singularHomology (n : ℕ) : TopCat ⥤ ModuleCat.{0} ℤ :=
  (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)

/-- Singular homology preserves identity maps. -/
@[book_ref "co4-u2-thm-functoriality"]
theorem singularHomology_map_id (n : ℕ) (X : TopCat) :
    (singularHomology n).map (𝟙 X) = 𝟙 ((singularHomology n).obj X) := by
  simp

/-- Singular homology preserves composition of continuous maps. -/
@[book_ref "co4-u2-thm-functoriality"]
theorem singularHomology_map_comp (n : ℕ) {X Y Z : TopCat}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    (singularHomology n).map (f ≫ g) =
      (singularHomology n).map f ≫ (singularHomology n).map g := by
  simp

/-- A chain homotopy from `f` to `g`, with the convention `g - f = dP + Pd`. -/
@[book_ref "co4-u2-def-chain-homotopy"]
abbrev ChainHomotopy {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    (f g : C ⟶ D) := _root_.Homotopy g f

/-- Chain-homotopic maps induce the same homomorphism on homology. -/
@[book_ref "co4-u2-lem-chain-homotopy"]
theorem chainHomotopy_homology_eq {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ}
    {f g : C ⟶ D} (H : ChainHomotopy f g) (n : ℕ) :
    inducedHomologyMap f n = inducedHomologyMap g n := by
  change HomologicalComplex.homologyMap f n = HomologicalComplex.homologyMap g n
  exact H.homologyMap_eq n |>.symm

/-! ## Singular cochains -/

/-- Singular `n`-cochains with values in an abelian group are homomorphisms from singular `n`-chains. -/
@[book_ref "co4-u2-def-cochains"]
noncomputable abbrev singularCochains (X : TopCat) (G : Type) [AddCommGroup G] (n : ℕ) :=
  (singularChains.obj X).X n ⟶ ModuleCat.of ℤ G

/-- The coboundary is precomposition with the singular boundary. -/
@[book_ref "co4-u2-def-cochains"]
noncomputable def singularCoboundary (X : TopCat) (G : Type) [AddCommGroup G] (n : ℕ) :
    singularCochains X G n →+ singularCochains X G (n + 1) where
  toFun φ := (singularChains.obj X).d (n + 1) n ≫ φ
  map_zero' := by simp
  map_add' φ ψ := by simp

/-- The singular cochain coboundary squares to zero. -/
@[book_ref "co4-u2-def-cochains"]
theorem singularCoboundary_sq (X : TopCat) (G : Type) [AddCommGroup G] (n : ℕ)
    (φ : singularCochains X G n) :
    singularCoboundary X G (n + 1) (singularCoboundary X G n φ) = 0 := by
  simp [singularCoboundary]

end TopologyAndHomology.SingularHomology

module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace AlgebraicGeometryAndNumberTheory.SheavesAndSchemes

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

/-- A presheaf of commutative unital rings on a topological space. -/
@[book_ref "ag-c7-def-sheaf"]
abbrev RingPresheaf (X : TopCat) := TopCat.Presheaf CommRingCat X

/-- The sheaf condition for a presheaf of commutative unital rings. -/
@[book_ref "ag-c7-def-sheaf"]
abbrev IsSheafOfRings {X : TopCat} (F : RingPresheaf X) : Prop := F.IsSheaf

/-- A nonempty partially ordered set in which every two indices have a common upper bound. -/
@[book_ref "ag-c7-def-directed-system"]
structure DirectedPoset (I : Type u) [PartialOrder I] : Prop where
  nonempty : Nonempty I
  upper_bound : ∀ i j : I, ∃ k : I, i ≤ k ∧ j ≤ k

/-- A directed system of commutative unital rings and transition homomorphisms. -/
@[book_ref "ag-c7-def-directed-system"]
structure DirectedRingSystem (I : Type u) [PartialOrder I] (hI : DirectedPoset I) where
  rings : I → CommRingCat.{v}
  transitionMap : ∀ i j : I, i ≤ j → (rings i ⟶ rings j)
  transitionMap_refl : ∀ i : I, transitionMap i i le_rfl = 𝟙 (rings i)
  transitionMap_trans : ∀ (i j k : I) (hij : i ≤ j) (hjk : j ≤ k),
    transitionMap i j hij ≫ transitionMap j k hjk = transitionMap i k (le_trans hij hjk)

/-- The categorical colimit defining the stalk of a presheaf at a point. -/
@[book_ref "ag-c7-def-stalk"]
noncomputable def stalkCoconeIsColimit {X : TopCat} (F : TopCat.Presheaf CommRingCat X) (x : X) :
    IsColimit (colimit.cocone ((OpenNhds.inclusion x).op ⋙ F)) :=
  colimit.isColimit _

/-- Every principal open in a prime spectrum is quasi-compact. -/
@[book_ref "ag-c7-lem-principal-cover"]
theorem principalOpen_isCompact (R : Type u) [CommRing R] (f : R) :
    IsCompact (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) :=
  PrimeSpectrum.isCompact_basicOpen f

/-- Sections of the affine structure sheaf on a principal open localize at its defining element. -/
@[book_ref "ag-c7-def-structure-sheaf"]
theorem affineStructureSheaf_sections_basicOpen (R : Type u) [CommRing R] (f : R) :
    IsLocalization.Away f
      ((AlgebraicGeometry.Spec.structureSheaf R).obj.obj (op (PrimeSpectrum.basicOpen f))) :=
  inferInstance

/-- The stalk of the affine structure sheaf at a prime is a localization at that prime. -/
@[book_ref "ag-c7-thm-stalk"]
theorem affineStructureSheaf_stalk_isLocalization (R : Type u) [CommRing R] (p : PrimeSpectrum R) :
    IsLocalization.AtPrime
      ((AlgebraicGeometry.Spec.structureSheaf R).presheaf.stalk p) p.asIdeal :=
  inferInstance

/-- Every stalk of a locally ringed space is a local ring. -/
@[book_ref "ag-c7-def-lrs"]
theorem locallyRingedSpace_stalks_are_local
    (X : AlgebraicGeometry.LocallyRingedSpace) (x : X) :
    IsLocalRing (X.presheaf.stalk x) :=
  X.isLocalRing x

/-- Morphisms of locally ringed spaces induce local homomorphisms on stalks. -/
@[book_ref "ag-c7-def-lrs"]
theorem locallyRingedSpace_morphism_stalkMap_isLocal
    {X Y : AlgebraicGeometry.LocallyRingedSpace} (f : X ⟶ Y) (x : X) :
    IsLocalHom (f.stalkMap x).hom :=
  AlgebraicGeometry.LocallyRingedSpace.isLocalHomStalkMap f x

/-- Every point of a scheme has an affine open neighborhood. -/
@[book_ref "ag-c7-def-scheme"]
theorem scheme_has_affine_neighborhood (X : AlgebraicGeometry.Scheme) (x : X) :
    ∃ (U : OpenNhds x) (R : CommRingCat),
      Nonempty
        (X.toLocallyRingedSpace.restrict U.isOpenEmbedding ≅
          AlgebraicGeometry.Spec.toLocallyRingedSpace.obj (op R)) :=
  X.local_affine x

/-- The category of affine schemes is contravariantly equivalent to commutative rings. -/
@[book_ref "ag-c7-thm-affine-correspondence"]
noncomputable def affineSchemesEquivCommRingCatOpp :
    AlgebraicGeometry.AffineScheme ≌ CommRingCatᵒᵖ :=
  AlgebraicGeometry.AffineScheme.equivCommRingCat

/-- Principal opens intersect by multiplying their defining elements, and `D(1)` and `D(0)` are the full and empty spectra. -/
@[book_ref "ag-c7-ex-basic-opens"]
theorem basicOpen_identities (R : Type u) [CommRing R] (f g : R) :
    PrimeSpectrum.basicOpen (1 : R) = ⊤ ∧
      PrimeSpectrum.basicOpen (0 : R) = ⊥ ∧
      PrimeSpectrum.basicOpen (f * g) = PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen g := by
  exact ⟨PrimeSpectrum.basicOpen_one, PrimeSpectrum.basicOpen_zero, PrimeSpectrum.basicOpen_mul f g⟩

/-- The prime spectrum of a field consists of one point. -/
@[book_ref "ag-c7-ex-field-spectrum"]
theorem field_primeSpectrum_is_singleton (K : Type u) [Field K] :
    Nonempty (PrimeSpectrum K) ∧ Subsingleton (PrimeSpectrum K) := by
  let h : Unique (PrimeSpectrum K) := inferInstance
  exact ⟨⟨h.default⟩, ⟨fun x y => (h.uniq x).trans (h.uniq y).symm⟩⟩

/-- The ideal defining the dual numbers `K[ε]/(ε²)`. -/
@[book_ref "ag-c7-ex-nilpotent"]
def dualNumberIdeal (K : Type u) [CommRing K] : Ideal (Polynomial K) :=
  Ideal.span ({Polynomial.X ^ 2} : Set (Polynomial K))

/-- The dual-number ring `K[ε]/(ε²)`. -/
@[book_ref "ag-c7-ex-nilpotent"]
abbrev DualNumberRing (K : Type u) [CommRing K] := Polynomial K ⧸ dualNumberIdeal K

/-- The nilpotent class `ε` belongs to every prime of the dual-number spectrum. -/
@[book_ref "ag-c7-ex-nilpotent"]
theorem dualNumber_generator_mem_prime (K : Type u) [Field K]
    (p : PrimeSpectrum (DualNumberRing K)) :
    Ideal.Quotient.mk (dualNumberIdeal K) Polynomial.X ∈ p.asIdeal := by
  have hsq : (Ideal.Quotient.mk (dualNumberIdeal K) Polynomial.X) ^ 2 = 0 := by
    rw [← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (by simp)
  apply p.2.mem_of_pow_mem 2
  rw [hsq]
  exact p.asIdeal.zero_mem

/-- The ideal defining `K[ε]/(ε³)`. -/
@[book_ref "ag-c7-ex-nilpotents"]
def epsilonCubeIdeal (K : Type u) [CommRing K] : Ideal (Polynomial K) :=
  Ideal.span ({Polynomial.X ^ 3} : Set (Polynomial K))

/-- The truncated polynomial ring `K[ε]/(ε³)`. -/
@[book_ref "ag-c7-ex-nilpotents"]
abbrev EpsilonCubeRing (K : Type u) [CommRing K] := Polynomial K ⧸ epsilonCubeIdeal K

/-- The nilpotent class `ε` belongs to every prime of `K[ε]/(ε³)`. -/
@[book_ref "ag-c7-ex-nilpotents"]
theorem epsilon_mem_prime_of_cube_zero (K : Type u) [Field K]
    (p : PrimeSpectrum (EpsilonCubeRing K)) :
    Ideal.Quotient.mk (epsilonCubeIdeal K) Polynomial.X ∈ p.asIdeal := by
  have hcube : (Ideal.Quotient.mk (epsilonCubeIdeal K) Polynomial.X) ^ 3 = 0 := by
    rw [← map_pow]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (by simp)
  apply p.2.mem_of_pow_mem 3
  rw [hcube]
  exact p.asIdeal.zero_mem

end
end AlgebraicGeometryAndNumberTheory.SheavesAndSchemes

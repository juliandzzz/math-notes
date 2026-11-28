module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace AlgebraicGeometryAndNumberTheory.Localization

universe u v

/-- A multiplicatively closed subset containing one and excluding zero. -/
@[book_ref "ag-c2-def-localization"]
structure MultiplicativeSet (R : Type u) [CommRing R] where
  carrier : Submonoid R
  zero_not_mem : (0 : R) ∉ carrier

/-- The ring obtained by inverting the elements of a multiplicative set. -/
@[book_ref "ag-c2-def-localization"]
abbrev LocalizationRing {R : Type u} [CommRing R] (S : MultiplicativeSet R) :=
  Localization S.carrier

/-- The canonical map from a ring to its localization. -/
@[book_ref "ag-c2-def-localization"]
abbrev localizationMap {R : Type u} [CommRing R] (S : MultiplicativeSet R) :
    R →+* LocalizationRing S := algebraMap R (LocalizationRing S)

/-- The witness relation on numerator-denominator pairs used to define fractions. -/
@[book_ref "ag-c2-lem-fraction-relation"]
def FractionRel {R : Type u} [CommRing R] (M : Submonoid R) (x y : R × M) : Prop :=
  ∃ w : M, (w : R) * (x.1 * y.2 - y.1 * x.2) = 0

/-- The witness relation is exactly equality of the corresponding localization fractions. -/
@[book_ref "ag-c2-lem-fraction-relation"]
theorem fractionRel_iff_mk_eq {R : Type u} [CommRing R] (M : Submonoid R)
    (x y : R × M) :
    FractionRel M x y ↔ IsLocalization.mk' (Localization M) x.1 x.2 =
      IsLocalization.mk' (Localization M) y.1 y.2 := by
  rw [FractionRel, IsLocalization.eq]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    linear_combination hw
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    linear_combination hw

/-- The textbook fraction relation is an equivalence relation. -/
@[book_ref "ag-c2-lem-fraction-relation"]
def fractionSetoid {R : Type u} [CommRing R] (M : Submonoid R) : Setoid (R × M) where
  r := FractionRel M
  iseqv := {
    refl := by
      intro x
      exact (fractionRel_iff_mk_eq M x x).2 rfl
    symm := by
      intro x y hxy
      exact (fractionRel_iff_mk_eq M y x).2 ((fractionRel_iff_mk_eq M x y).1 hxy).symm
    trans := by
      intro x y z hxy hyz
      exact (fractionRel_iff_mk_eq M x z).2
        (((fractionRel_iff_mk_eq M x y).1 hxy).trans ((fractionRel_iff_mk_eq M y z).1 hyz))
  }

/-- Addition and multiplication of fractions use the textbook common-denominator formulas. -/
@[book_ref "ag-c2-lem-fraction-relation"]
theorem fraction_add_mul_formulas {R : Type u} [CommRing R] (M : Submonoid R)
    (a b : R) (s t : M) :
    IsLocalization.mk' (Localization M) (a * t + b * s) (s * t) =
        IsLocalization.mk' (Localization M) a s + IsLocalization.mk' (Localization M) b t ∧
      IsLocalization.mk' (Localization M) (a * b) (s * t) =
        IsLocalization.mk' (Localization M) a s * IsLocalization.mk' (Localization M) b t := by
  constructor
  · exact IsLocalization.mk'_add a b s t
  · exact IsLocalization.mk'_mul (Localization M) a b s t

/-- The universal property characterizes a localization by inverting exactly its chosen set. -/
@[book_ref "ag-c2-thm-localization-universal"]
theorem localization_universal_property {R : Type u} [CommRing R] (M : Submonoid R)
    (L : Type v) [CommRing L] [Algebra R L] [IsLocalization M L]
    (A : Type*) [CommRing A] (f : R →+* A)
    (hf : ∀ s : M, IsUnit (f s)) :
    ∃! F : L →+* A, F.comp (algebraMap R L) = f := by
  refine ⟨IsLocalization.lift hf, IsLocalization.lift_comp hf, ?_⟩
  intro F hF
  symm
  apply IsLocalization.lift_unique hf
  intro x
  exact RingHom.congr_fun hF x

/-- Inverting all nonzero elements of a domain gives its field of fractions. -/
@[book_ref "ag-c2-ex-fraction-field"]
noncomputable abbrev fractionRingField (R : Type u) [CommRing R] [IsDomain R] : Field (FractionRing R) :=
  IsFractionRing.toField R

/-- The canonical map into a field of fractions is injective. -/
@[book_ref "ag-c2-ex-fraction-field"]
theorem fractionRingMap_injective (R : Type u) [CommRing R] [IsDomain R] :
    Function.Injective (algebraMap R (FractionRing R)) := IsFractionRing.injective R (FractionRing R)

/-- An injective map from a domain to a field extends uniquely to its field of fractions. -/
@[book_ref "ag-c2-exer-frac-universal"]
theorem injective_field_hom_extends {R : Type u} [CommRing R] [IsDomain R]
    {K : Type v} [Field K] (f : R →+* K) (hf : Function.Injective f) :
    ∃! F : FractionRing R →+* K, F.comp (algebraMap R (FractionRing R)) = f := by
  apply localization_universal_property (nonZeroDivisors R) (FractionRing R) K f
  intro s
  apply isUnit_iff_ne_zero.mpr
  intro hs
  apply (mem_nonZeroDivisors_iff_ne_zero.mp s.2)
  exact hf (by simpa using hs)

/-- Any two fields of fractions are canonically isomorphic over their base domain. -/
@[book_ref "ag-c2-exer-frac-universal"]
noncomputable def fractionFieldEquiv {R : Type u} [CommRing R] [IsDomain R]
    {K L : Type v} [Field K] [Field L] [Algebra R K] [Algebra R L]
    [IsFractionRing R K] [IsFractionRing R L] : K ≃ₐ[R] L :=
  IsLocalization.algEquiv (nonZeroDivisors R) K L

/-- The isomorphism between two fraction fields fixing the base is unique. -/
@[book_ref "ag-c2-exer-frac-universal"]
theorem fractionFieldEquiv_unique {R : Type u} [CommRing R] [IsDomain R]
    {K L : Type v} [Field K] [Field L] [Algebra R K] [Algebra R L]
    [IsFractionRing R K] [IsFractionRing R L] (e e' : K ≃ₐ[R] L) : e = e' := by
  have he : (e : K →+* L) = e' := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    ext x
    simp
  ext x
  exact RingHom.congr_fun he x

/-- Prime ideals of a localization correspond exactly to primes disjoint from the denominator set. -/
@[book_ref "ag-c2-thm-prime-correspondence"]
noncomputable def primeIdealCorrespondence {R : Type u} [CommRing R] (S : MultiplicativeSet R) :
    { q : Ideal (LocalizationRing S) // q.IsPrime } ≃o
      { p : Ideal R // p.IsPrime ∧ Disjoint (S.carrier : Set R) (p : Set R) } :=
  IsLocalization.orderIsoOfPrime S.carrier (LocalizationRing S)

/-- The local-ring predicate is equivalent to having a unique maximal ideal. -/
@[book_ref "ag-c2-def-local-ring"]
theorem isLocalRing_iff_unique_maximal (R : Type u) [CommRing R] :
    IsLocalRing R ↔ ∃! m : Ideal R, m.IsMaximal :=
  ⟨fun h => @IsLocalRing.maximal_ideal_unique R _ h,
    IsLocalRing.of_unique_max_ideal⟩

/-- The residue field of a local ring is its quotient by the unique maximal ideal. -/
@[book_ref "ag-c2-def-local-ring"]
abbrev ResidueField (R : Type u) [CommRing R] [IsLocalRing R] := IsLocalRing.ResidueField R

/-- Localization at a prime is local, with residue field the fraction field of the quotient. -/
@[book_ref "ag-c2-thm-prime-local"]
theorem localization_at_prime_is_local {R : Type u} [CommRing R] (p : Ideal R)
    [hp : p.IsPrime] :
    IsLocalRing (Localization.AtPrime p) ∧
      Ideal.map (algebraMap R (Localization.AtPrime p)) p =
        IsLocalRing.maximalIdeal (Localization.AtPrime p) ∧
      Nonempty (p.ResidueField ≃ₐ[R ⧸ p] FractionRing (R ⧸ p)) := by
  refine ⟨inferInstance, Localization.AtPrime.map_eq_maximalIdeal, ?_⟩
  exact ⟨IsLocalization.algEquiv (nonZeroDivisors (R ⧸ p)) p.ResidueField (FractionRing (R ⧸ p))⟩

end AlgebraicGeometryAndNumberTheory.Localization

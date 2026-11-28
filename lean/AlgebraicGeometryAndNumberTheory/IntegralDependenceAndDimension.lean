module

public import Mathlib
public meta import WebMeta
public import AlgebraicGeometryAndNumberTheory.IdealsAndSpectra
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.NoetherNormalization



@[expose] public section

namespace AlgebraicGeometryAndNumberTheory.IntegralDependenceAndDimension

open Polynomial MvPolynomial

/-- An element is integral exactly when it is a root of a monic polynomial over the base ring. -/
@[book_ref "ag-c5-def-integral"]
theorem integralElement_iff_monic {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (x : A) :
    IsIntegral R x ↔ ∃ p : R[X], p.Monic ∧ aeval x p = 0 := Iff.rfl

/-- An algebra extension is integral when each of its elements is integral. -/
@[book_ref "ag-c5-def-integral"]
theorem integralExtension_iff_elements {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] :
    Algebra.IsIntegral R A ↔ ∀ x : A, IsIntegral R x := Algebra.isIntegral_def

/-- A finite set of integral algebra generators spans a finite module after adjoining them. -/
@[book_ref "ag-c5-prop-finite-generators"]
theorem finite_adjoin_of_finite_integral_generators {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (s : Finset A) (hs : ∀ x ∈ s, IsIntegral R x) :
    Module.Finite R (Algebra.adjoin R (s : Set A)) :=
  Algebra.finite_adjoin_of_finite_of_isIntegral s.finite_toSet hs

/-- A finite algebra module makes all its elements integral over the base ring. -/
@[book_ref "ag-c5-thm-det-trick"]
theorem finite_module_forces_integrality {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Finite R A] (x : A) : IsIntegral R x :=
  IsIntegral.of_finite R x

/-- Noether normalization embeds a polynomial algebra finitely into every nonzero finite-type algebra over a field. -/
@[book_ref "ag-c5-thm-noether-normalization"]
theorem noetherNormalization {k A : Type*} [Field k] [CommRing A] [Nontrivial A] [Algebra k A]
    [Algebra.FiniteType k A] :
    ∃ n : ℕ, ∃ f : MvPolynomial (Fin n) k →ₐ[k] A, Function.Injective f ∧ f.Finite :=
  exists_finite_inj_algHom_of_fg k A

/-- Krull dimension is the order-theoretic dimension of the prime spectrum, whose chains are strict prime chains. -/
@[book_ref "ag-c5-def-dimension"]
theorem krullDimension_eq_spectrumDimension (R : Type*) [CommRing R] :
    ringKrullDim R = Order.krullDim (PrimeSpectrum R) := rfl

/-- The dimension of a polynomial ring over a field is its number of variables. -/
@[book_ref "ag-c5-thm-dimension-polynomial"]
theorem polynomialRing_dimension (k : Type*) [Field k] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) k) = n := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
  simp

/-- In an affine plane over a field, the coordinate polynomial ring has dimension two. -/
@[book_ref "ag-c5-ex-dim-plane"]
theorem affinePlane_dimension (k : Type*) [Field k] :
    ringKrullDim (MvPolynomial (Fin 2) k) = 2 :=
  polynomialRing_dimension k 2

/-- The integers have Krull dimension one. -/
@[book_ref "ag-c5-ex-dim-integers"]
theorem integers_dimension : ringKrullDim ℤ = 1 := by
  apply IsPrincipalIdealRing.ringKrullDim_eq_one
  exact Int.not_isField

/-- Every prime quotient has dimension no greater than the original ring. -/
@[book_ref "ag-c5-prop-dimension-quotient"]
theorem dimension_quotient_le {R : Type*} [CommRing R] (p : Ideal R) :
    ringKrullDim (R ⧸ p) ≤ ringKrullDim R :=
  ringKrullDim_quotient_le p

/-- A minimal prime over a principal ideal in a Noetherian ring has height at most one. -/
@[book_ref "ag-c5-thm-principal-ideal"]
theorem principalIdeal_minimalPrime_height_le_one {R : Type*} [CommRing R] [IsNoetherianRing R]
    (a : R) (P : Ideal R) (hP : P ∈ (Ideal.span ({a} : Set R)).minimalPrimes) : P.height ≤ 1 :=
  Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span ({a} : Set R)) P hP

/-- Lying-over holds for an injective integral algebra extension. -/
@[book_ref "ag-c5-thm-going-up"]
theorem integralExtension_lyingOver {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (hinj : Function.Injective (algebraMap R S)) (p : Ideal R) [p.IsPrime] :
    ∃ q : Ideal S, q.IsPrime ∧ q.under R = p := by
  have hker : RingHom.ker (algebraMap R S) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).1 hinj
  have hzero : (⊥ : Ideal S).under R ≤ p := by
    change Ideal.comap (algebraMap R S) (⊥ : Ideal S) ≤ p
    rw [show Ideal.comap (algebraMap R S) (⊥ : Ideal S) = RingHom.ker (algebraMap R S) by rfl, hker]
    exact bot_le
  obtain ⟨q, -, hq, hqp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p (⊥ : Ideal S) hzero
  exact ⟨q, hq, hqp⟩

/-- Going-up lifts a prime above `p` to a prime above every larger prime `p'`. -/
@[book_ref "ag-c5-thm-going-up"]
theorem integralExtension_goingUp {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (_hinj : Function.Injective (algebraMap R S))
    (p p' : Ideal R) [p.IsPrime] [p'.IsPrime] (hpp' : p ≤ p')
    (q : Ideal S) [q.IsPrime] (hqp : q.under R = p) :
    ∃ q' : Ideal S, q ≤ q' ∧ q'.IsPrime ∧ q'.under R = p' := by
  obtain ⟨q', hqq', hq', hq'p'⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral p' q (by rw [hqp]; exact hpp')
  exact ⟨q', hqq', hq', hq'p'⟩

/-- In an injective integral extension, comparable primes with the same contraction are equal. -/
@[book_ref "ag-c5-lem-incomparability"]
theorem integralExtension_incomparability {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (_hinj : Function.Injective (algebraMap R S))
    (q q' : Ideal S) [q.IsPrime] [q'.IsPrime] (hqq' : q ≤ q')
    (hcontract : q.under R = q'.under R) : q = q' := by
  by_contra hne
  have hlt : q < q' := lt_of_le_of_ne hqq' hne
  have hlt' : q.under R < q'.under R := Ideal.IsIntegral.under_lt_under hlt
  rw [hcontract] at hlt'
  exact (lt_irrefl _ hlt').elim

/-- The radical of a primary ideal is prime. -/
@[book_ref "ag-c5-prop-radical-prime"]
theorem radical_of_primary_isPrime {R : Type*} [CommRing R] (I : Ideal R) (hI : I.IsPrimary) :
    I.radical.IsPrime :=
  Ideal.isPrime_radical hI

/-- In a Noetherian ring, every irreducible ideal is primary. -/
@[book_ref "ag-c5-lem-irreducible-primary"]
theorem irreducible_ideal_isPrimary {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (hI : InfIrred I) : I.IsPrimary :=
  hI.isPrimary

/-- Every proper ideal of a Noetherian ring is a finite intersection of primary ideals. -/
@[book_ref "ag-c5-thm-primary-existence"]
theorem finite_primary_decomposition {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (_hI : I ≠ ⊤) :
    ∃ s : Finset (Ideal R), s.inf id = I ∧ ∀ ⦃J⦄, J ∈ s → J.IsPrimary := by
  exact Submodule.isLasker R R I

/-- A proper primary ideal is exactly a proper ideal with the power condition in the chapter. -/
@[book_ref "ag-c5-def-primary"]
theorem primary_iff_positive_power {R : Type*} [CommRing R] (I : Ideal R) :
    I.IsPrimary ↔ I ≠ ⊤ ∧ ∀ {a b : R}, a * b ∈ I → a ∉ I →
      ∃ n : ℕ, 0 < n ∧ b ^ n ∈ I := by
  rw [Ideal.isPrimary_iff]
  constructor
  · rintro ⟨hproper, hprimary⟩
    refine ⟨hproper, ?_⟩
    intro a b hab ha
    rcases hprimary hab with haI | hbRad
    · exact (ha haI).elim
    · exact (AlgebraicGeometryAndNumberTheory.IdealsAndSpectra.mem_radical_iff_pos I b).mp hbRad
  · rintro ⟨hproper, hprimary⟩
    refine ⟨hproper, ?_⟩
    intro a b hab
    by_cases ha : a ∈ I
    · exact Or.inl ha
    · exact Or.inr ((AlgebraicGeometryAndNumberTheory.IdealsAndSpectra.mem_radical_iff_pos I b).mpr
        (hprimary hab ha))

/-- The minimal primes over an ideal form a finite set in a Noetherian ring. -/
@[book_ref "ag-c5-prop-minimal-primes"]
theorem minimalPrimes_finite {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (_hI : I ≠ ⊤) : I.minimalPrimes.Finite :=
  Ideal.finite_minimalPrimes_of_isNoetherianRing R I

/-- The annihilator of a module element, written as the colon of its cyclic submodule. -/
@[book_ref "ag-c5-def-associated-primes"]
def elementAnnihilator {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (m : M) : Ideal R :=
  (⊥ : Submodule R M).colon {m}

/-- Membership in the element annihilator means that scalar multiplication kills the element. -/
@[book_ref "ag-c5-def-associated-primes"]
theorem mem_elementAnnihilator_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (m : M) (a : R) : a ∈ elementAnnihilator m ↔ a • m = 0 := by
  simp [elementAnnihilator]

/-- The associated primes are the prime annihilators of nonzero module elements. -/
@[book_ref "ag-c5-def-associated-primes"]
def associatedPrimeSet (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Set (Ideal R) :=
  {p | p.IsPrime ∧ ∃ m : M, m ≠ 0 ∧ p = elementAnnihilator m}

/-- The zero divisors on a module are the scalars killing some nonzero element. -/
@[book_ref "ag-c5-def-associated-primes"]
def moduleZeroDivisors (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Set R :=
  {a | ∃ m : M, m ≠ 0 ∧ a • m = 0}

/-- Associated primes of a finite module are finite and their union is its zero-divisor set. -/
@[book_ref "ag-c5-thm-associated-primes"]
theorem associatedPrimes_finite_and_zeroDivisors {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [IsNoetherianRing R] [Module.Finite R M] :
    (associatedPrimes R M).Finite ∧
      (⋃ p ∈ associatedPrimes R M, (p : Set R)) = moduleZeroDivisors R M := by
  exact ⟨associatedPrimes.finite R M, biUnion_associatedPrimes_eq_zero_divisors R M⟩

/-- In a minimal irredundant primary decomposition, the component radicals are exactly the associated primes. -/
@[book_ref "ag-c5-thm-associated-primes"]
theorem associatedPrimes_eq_radicals_of_minimal_decomposition {R : Type*} [CommRing R]
    {I : Ideal R} {s : Finset (Ideal R)}
    (hI : Submodule.IsMinimalPrimaryDecomposition I s) :
    (fun J : Ideal R => (J.colon Set.univ).radical) '' s = I.associatedPrimes :=
  hI.image_radical_eq_associated_primes

end AlgebraicGeometryAndNumberTheory.IntegralDependenceAndDimension

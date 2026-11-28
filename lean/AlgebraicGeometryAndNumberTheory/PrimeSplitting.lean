module

public import Mathlib
public meta import WebMeta
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind



@[expose] public section

namespace AlgebraicGeometryAndNumberTheory.PrimeSplitting

open NumberField Polynomial
open scoped NumberField Pointwise

attribute [local instance] FractionRing.liftAlgebra

noncomputable section

local instance nonzeroPrime_isMaximal {K : Type*} [Field K] [NumberField K]
    {p : Ideal (𝓞 K)} [p.IsPrime] [Fact (p ≠ ⊥)] : p.IsMaximal :=
  Ideal.IsPrime.isMaximal (R := 𝓞 K) (p := p) inferInstance Fact.out

local instance primeAbove_isMaximal {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] {p : Ideal (𝓞 K)} [p.IsPrime]
    [Fact (p ≠ ⊥)] (P : p.primesOver (𝓞 L)) : P.1.IsMaximal :=
  Ideal.IsPrime.isMaximal (R := 𝓞 L) (p := P.1) inferInstance
    (Ideal.ne_bot_of_mem_primesOver Fact.out P.2)

/-- The decomposition group is the stabilizer of a prime above `p`. -/
@[book_ref "ant4-def-decomposition-inertia"]
abbrev DecompositionGroup (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (p : Ideal (𝓞 K)) [p.IsPrime] [Fact (p ≠ ⊥)] (P : p.primesOver (𝓞 L)) :
    Subgroup (Gal(L/K)) :=
  MulAction.stabilizer (Gal(L/K)) P.1

/-- The inertia group is the kernel of the decomposition group's residue action. -/
@[book_ref "ant4-def-decomposition-inertia"]
abbrev InertiaGroup (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (p : Ideal (𝓞 K)) [p.IsPrime] [Fact (p ≠ ⊥)] (P : p.primesOver (𝓞 L)) :
    Subgroup (DecompositionGroup K L p P) :=
  P.1.inertia (DecompositionGroup K L p P)

/-- Membership in inertia is triviality of the action modulo `P`. -/
@[book_ref "ant4-def-decomposition-inertia"]
theorem mem_inertiaGroup_iff (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (p : Ideal (𝓞 K)) [p.IsPrime] [Fact (p ≠ ⊥)] (P : p.primesOver (𝓞 L))
    (σ : DecompositionGroup K L p P) :
    σ ∈ P.1.inertia (DecompositionGroup K L p P) ↔
      ∀ x : 𝓞 L, σ.1 • x - x ∈ P.1 :=
  Ideal.mem_inertia

/-- The decomposition group modulo inertia is the Galois group of the residue-field extension. -/
@[book_ref "ant4-def-decomposition-inertia"]
noncomputable def decompositionQuotientInertiaEquivResidueGalois (K L : Type*)
    [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (p : Ideal (𝓞 K)) [p.IsPrime] [Fact (p ≠ ⊥)] (P : p.primesOver (𝓞 L)) :
    DecompositionGroup K L p P ⧸ InertiaGroup K L p P ≃*
      Gal((𝓞 L ⧸ P.1)/(𝓞 K ⧸ p)) :=
  Ideal.Quotient.stabilizerQuotientInertiaEquiv (Gal(L/K)) p P.1

/-- Prime factorization data for the extended ideal, indexed by the primes above `p`. -/
@[book_ref "ant4-def-factorization-data"]
noncomputable def PrimeIdealFactorizationData (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (p : Ideal (𝓞 K)) [p.IsPrime]
    [Fact (p ≠ ⊥)] : Prop :=
  p.map (algebraMap (𝓞 K) (𝓞 L)) =
    ∏ P : p.primesOver (𝓞 L), P.1 ^ P.1.ramificationIdx (𝓞 K)

/-- In this indexing, the exponents and residue degrees are the standard ideal-theoretic
ramification indices and residue degrees. -/
@[book_ref "ant4-def-factorization-data"]
def PrimeIdealFactorizationInvariants (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (p : Ideal (𝓞 K)) [p.IsPrime]
    [Fact (p ≠ ⊥)] (P : p.primesOver (𝓞 L)) : ℕ × ℕ :=
  (P.1.ramificationIdx (𝓞 K), P.1.inertiaDeg (𝓞 K))

/-- The textbook residue degree is the dimension of the residue-field extension. -/
@[book_ref "ant4-def-factorization-data"]
theorem residue_degree_eq_quotient_finrank (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (p : Ideal (𝓞 K)) [p.IsPrime]
    [Fact (p ≠ ⊥)] (P : p.primesOver (𝓞 L)) :
    P.1.inertiaDeg (𝓞 K) = Module.finrank (𝓞 K ⧸ p) (𝓞 L ⧸ P.1) :=
  Ideal.inertiaDeg_eq_of_isMaximal p P.1

/-- The textbook ramification exponent is the prime's multiplicity in the extended ideal. -/
@[book_ref "ant4-def-factorization-data"]
theorem ramification_index_eq_factor_multiplicity (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (p : Ideal (𝓞 K)) [p.IsPrime]
    [Fact (p ≠ ⊥)] (P : p.primesOver (𝓞 L)) :
    P.1.ramificationIdx (𝓞 K) =
      multiplicity P.1 (p.map (algebraMap (𝓞 K) (𝓞 L))) := by
  apply Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
  exact Ideal.map_ne_bot_of_ne_bot Fact.out

/-- The norm of a prime above `p` is the norm of `p` to its residue degree. -/
@[book_ref "ant4-def-factorization-data"]
theorem prime_ideal_norm_eq_norm_pow_residue_degree (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (p : Ideal (𝓞 K)) [p.IsPrime]
    [Fact (p ≠ ⊥)] (P : p.primesOver (𝓞 L)) :
    p.absNorm ^ P.1.inertiaDeg (𝓞 K) = P.1.absNorm := by
  exact Ideal.absNorm_pow_inertiaDeg p P.1

/-- A split prime in a quadratic extension factors into two distinct prime ideals. -/
@[book_ref "ant4-def-split-inert-ramified"]
def IsSplitQuadraticPrime (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (_hdegree : Module.finrank K L = 2) (p : Ideal (𝓞 K)) [p.IsPrime]
    [Fact (p ≠ ⊥)] : Prop :=
  ∃ P Q : Ideal (𝓞 L), P.IsPrime ∧ Q.IsPrime ∧ P ≠ Q ∧ P.LiesOver p ∧ Q.LiesOver p ∧
    p.map (algebraMap (𝓞 K) (𝓞 L)) = P * Q

/-- An inert prime remains prime after extension to the larger ring of integers. -/
@[book_ref "ant4-def-split-inert-ramified"]
def IsInertPrime (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (p : Ideal (𝓞 K)) [p.IsPrime] [Fact (p ≠ ⊥)] : Prop :=
  (p.map (algebraMap (𝓞 K) (𝓞 L))).IsPrime

/-- A ramified prime in a quadratic extension has one prime factor with exponent two. -/
@[book_ref "ant4-def-split-inert-ramified"]
def IsRamifiedQuadraticPrime (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (_hdegree : Module.finrank K L = 2) (p : Ideal (𝓞 K)) [p.IsPrime]
    [Fact (p ≠ ⊥)] : Prop :=
  ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.LiesOver p ∧
    p.map (algebraMap (𝓞 K) (𝓞 L)) = P ^ 2

/-- Ramification in a finite number-field extension is detected by an index at least two. -/
@[book_ref "ant4-def-split-inert-ramified"]
def IsRamifiedPrime (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (p : Ideal (𝓞 K)) [p.IsPrime] [Fact (p ≠ ⊥)] : Prop :=
  ∃ P : p.primesOver (𝓞 L), 2 ≤ P.1.ramificationIdx (𝓞 K)

/-- Unramifiedness means that every prime above `p` has ramification index one. -/
@[book_ref "ant4-def-split-inert-ramified"]
def IsUnramifiedPrime (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (p : Ideal (𝓞 K)) [p.IsPrime] [Fact (p ≠ ⊥)] : Prop :=
  ∀ P : p.primesOver (𝓞 L), P.1.ramificationIdx (𝓞 K) = 1

/-- In a Galois extension, the common ramification and residue degrees satisfy `g e f = [L:K]`. -/
@[book_ref "ant4-thm-galois-prime-decomposition"]
theorem galois_prime_degree_identity (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (p : Ideal (𝓞 K)) [p.IsPrime] [Fact (p ≠ ⊥)] :
    (p.primesOver (𝓞 L)).ncard *
      (p.ramificationIdxIn (𝓞 L) * p.inertiaDegIn (𝓞 L)) = Module.finrank K L := by
  rw [Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 L) (Gal(L/K))]
  exact IsGalois.card_aut_eq_finrank K L

/-- Galois conjugation makes the ramification index constant among primes above `p`. -/
@[book_ref "ant4-thm-galois-prime-decomposition"]
theorem galois_ramification_indices_equal (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (p : Ideal (𝓞 K)) [p.IsPrime] [Fact (p ≠ ⊥)] (P Q : Ideal (𝓞 L))
    [P.IsPrime] [P.LiesOver p] [Q.IsPrime] [Q.LiesOver p] :
    P.ramificationIdx (𝓞 K) = Q.ramificationIdx (𝓞 K) := by
  exact Ideal.ramificationIdx_eq_of_isGaloisGroup p P Q (Gal(L/K))

/-- Galois conjugation makes the residue degree constant among primes above `p`. -/
@[book_ref "ant4-thm-galois-prime-decomposition"]
theorem galois_residue_degrees_equal (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (p : Ideal (𝓞 K)) [p.IsPrime] [Fact (p ≠ ⊥)] (P Q : Ideal (𝓞 L))
    [P.IsPrime] [P.LiesOver p] [Q.IsPrime] [Q.LiesOver p] :
    P.inertiaDeg (𝓞 K) = Q.inertiaDeg (𝓞 K) := by
  exact Ideal.inertiaDeg_eq_of_isGaloisGroup p P Q (Gal(L/K))

/-- The decomposition group has order `e f` in a finite Galois extension. -/
@[book_ref "ant4-thm-galois-prime-decomposition"]
theorem galois_decomposition_group_card (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (p : Ideal (𝓞 K)) [p.IsPrime] [Fact (p ≠ ⊥)] (P : Ideal (𝓞 L))
    [P.IsPrime] [P.LiesOver p] :
    Nat.card (MulAction.stabilizer (Gal(L/K)) P) =
      P.ramificationIdx (𝓞 K) * P.inertiaDeg (𝓞 K) := by
  rw [Ideal.card_stabilizer_eq p P,
    Ideal.ramificationIdxIn_eq_ramificationIdx p P (Gal(L/K)),
    Ideal.inertiaDegIn_eq_inertiaDeg p P (Gal(L/K))]

/-- The inertia group has order `e` in a finite Galois extension. -/
@[book_ref "ant4-thm-galois-prime-decomposition"]
theorem galois_inertia_group_card (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (p : Ideal (𝓞 K)) [p.IsPrime] [Fact (p ≠ ⊥)] (P : Ideal (𝓞 L))
    [P.IsPrime] [P.LiesOver p] :
    Nat.card (P.inertia (Gal(L/K))) = P.ramificationIdx (𝓞 K) := by
  rw [Ideal.card_inertia_eq_ramificationIdxIn p P,
    Ideal.ramificationIdxIn_eq_ramificationIdx p P (Gal(L/K))]

/-- The Galois group acts transitively on the primes above a nonzero prime. -/
@[book_ref "ant4-thm-galois-prime-decomposition"]
theorem galois_group_transitive_on_primes (K L : Type*) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (p : Ideal (𝓞 K)) [p.IsPrime] [Fact (p ≠ ⊥)] (P Q : Ideal (𝓞 L))
    [P.IsPrime] [P.LiesOver p] [Q.IsPrime] [Q.LiesOver p] :
    ∃ σ : Gal(L/K), σ • P = Q :=
  Ideal.exists_smul_eq_of_isGaloisGroup p P Q (Gal(L/K))

/-- Under the index-coprime hypothesis, irreducible polynomial factors give exactly
the primes above a rational prime, with the stated generators, degrees, and exponents. -/
@[book_ref "ant4-thm-dedekind-criterion"]
theorem dedekind_criterion_factor_data (K : Type*) [Field K] [NumberField K]
    (θ : 𝓞 K) (p : ℕ) [Fact p.Prime]
    (hp : ¬ p ∣ RingOfIntegers.exponent θ) {Q : ℤ[X]}
    (hQ : Q.map (Int.castRingHom (ZMod p)) ∈ RingOfIntegers.monicFactorsMod θ p) :
    let P : Ideal (𝓞 K) :=
      (NumberField.Ideal.primesOverSpanEquivMonicFactorsMod hp).symm
        ⟨Q.map (Int.castRingHom (ZMod p)), hQ⟩
    P = Ideal.span {(p : 𝓞 K), aeval θ Q} ∧
      P.inertiaDeg ℤ = natDegree (Q.map (Int.castRingHom (ZMod p))) ∧
      P.ramificationIdx ℤ =
        multiplicity (Q.map (Int.castRingHom (ZMod p)))
          ((minpoly ℤ θ).map (Int.castRingHom (ZMod p))) := by
  dsimp only
  exact ⟨
    NumberField.Ideal.primesOverSpanEquivMonicFactorsMod_symm_apply_eq_span hp hQ,
    NumberField.Ideal.inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply hp hQ,
    NumberField.Ideal.ramificationIdx_primesOverSpanEquivMonicFactorsMod_symm_apply hp hQ⟩

/-- The residue Frobenius condition that characterizes a lift in the decomposition group. -/
@[book_ref "ant4-def-frobenius"]
def IsFrobeniusElement (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (p : Ideal (𝓞 K)) [p.IsPrime] [Fact (p ≠ ⊥)]
    (P : p.primesOver (𝓞 L)) (_hUnramified : IsUnramifiedPrime K L p)
    (σ : DecompositionGroup K L p P) : Prop :=
  ∀ x : 𝓞 L, σ.1 • x - x ^ Nat.card (𝓞 K ⧸ p) ∈ P.1

/-- The repeated root of `X^2 + 5` modulo `2`. -/
@[book_ref "ant4-ex-prime-2"]
theorem prime_two_residue_root : (1 : ZMod 2) ^ 2 + 5 = 0 := by
  decide

/-- The two roots of `X^2 + 5` modulo `3`. -/
@[book_ref "ant4-ex-prime-3"]
theorem prime_three_residue_root_one : (1 : ZMod 3) ^ 2 + 5 = 0 := by
  decide

@[book_ref "ant4-ex-prime-3"]
theorem prime_three_residue_root_neg_one : (-1 : ZMod 3) ^ 2 + 5 = 0 := by
  decide

/-- The linear factor in the reduction of `X^3 - 2` modulo `5` has root `3`. -/
@[book_ref "ant4-ex-quad-cubic-split"]
theorem cubic_polynomial_residue_root_three : (3 : ZMod 5) ^ 3 - 2 = 0 := by
  decide

/-- The two roots of `X^2 + X + 1` modulo `7`. -/
@[book_ref "ant4-ex-zeta3"]
theorem zeta_three_residue_root_two : (2 : ZMod 7) ^ 2 + 2 + 1 = 0 := by
  decide

@[book_ref "ant4-ex-zeta3"]
theorem zeta_three_residue_root_four : (4 : ZMod 7) ^ 2 + 4 + 1 = 0 := by
  decide

/-- Modulo `3`, the reduction of `X^2 + X + 1` has a repeated root at `1`. -/
@[book_ref "ant4-ex-zeta3"]
theorem zeta_three_residue_root_one : (1 : ZMod 3) ^ 2 + 1 + 1 = 0 := by
  decide

/-- The irreducibility check for `X^2 + 5` modulo `11`: it has no root. -/
@[book_ref "ant4-ex-prime-11"]
theorem sqrt_minus_five_no_residue_root :
    ∀ x : ZMod 11, x ^ 2 + 5 ≠ 0 := by
  intro x
  fin_cases x <;> decide

/-- The degree identity, with each prime above `p` weighted by its ramification index and residue degree. -/
@[book_ref "ant4-thm-degree-identity"]
theorem degree_identity (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (p : Ideal (𝓞 K)) [p.IsPrime] [Fact (p ≠ ⊥)] :
    ∑ P : p.primesOver (𝓞 L), P.1.ramificationIdx (𝓞 K) * P.1.inertiaDeg (𝓞 K) =
      Module.finrank K L := by
  rw [Ideal.sum_ramification_inertia_eq_finrank p (𝓞 L)]
  exact (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L).symm

end

end AlgebraicGeometryAndNumberTheory.PrimeSplitting

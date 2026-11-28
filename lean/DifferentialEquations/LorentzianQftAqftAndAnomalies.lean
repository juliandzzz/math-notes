module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace DifferentialEquations.LorentzianQftAqftAndAnomalies

/-!
# Algebraic models for Lorentzian QFT and anomalies

The algebraic Haag–Kastler model constructs isotone local subalgebras from generating sets.
The finite chiral model proves cancellation of positive powers in the graded trace of a
polynomial regulator and identifies the surviving term with the difference of kernel dimensions.
Neither model constructs a relativistic QFT: spacetime geometry, von Neumann closures, the
other net axioms and their analytic consequences, and perturbative QFT are not formalized here.
The polynomial identity does not assert heat-kernel convergence, the ABJ anomaly density, or
an infinite-dimensional index theorem.
-/

section AlgebraicNets

variable {R A Region : Type*} [CommSemiring R] [Semiring A] [Algebra R A]

/-- Adjoining observables as an algebra preserves isotony of the generating sets. -/
@[book_ref "p8-lqa-def-haag-kastler"]
theorem generatedNet_isotone [Preorder Region] (generators : Region → Set A)
    (h : Monotone generators) :
    Monotone (fun U => Algebra.adjoin R (generators U)) :=
  fun _ _ hUV => Algebra.adjoin_mono (h hUV)

/-- Two generated algebras commute elementwise exactly when their generating sets do.
Both extensions from generators to the generated algebra use the universal property of
`Algebra.adjoin`, since centralizers are subalgebras. -/
@[book_ref "p8-lqa-def-haag-kastler"]
theorem adjoin_le_centralizer_adjoin_iff (S T : Set A) :
    Algebra.adjoin R S ≤ Subalgebra.centralizer R (Algebra.adjoin R T : Set A) ↔
      ∀ s ∈ S, ∀ t ∈ T, Commute s t := by
  constructor
  · intro h s hs t ht
    exact ((Subalgebra.mem_centralizer_iff R).mp (h (Algebra.subset_adjoin hs)) t
      (Algebra.subset_adjoin ht)).symm
  · intro h
    apply Algebra.adjoin_le
    intro s hs
    apply (Subalgebra.mem_centralizer_iff R).mpr
    intro t ht
    have hT : Algebra.adjoin R T ≤ Subalgebra.centralizer R ({s} : Set A) := by
      apply Algebra.adjoin_le
      intro u hu
      apply (Subalgebra.mem_centralizer_iff R).mpr
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact h s hs u hu
    exact ((Subalgebra.mem_centralizer_iff R).mp (hT ht) s (Set.mem_singleton s)).symm

/-- Interpreting `spacelike` as separation of regions, pairwise commutation of generators
for separated regions implies Einstein locality for the algebraic net. -/
@[book_ref "p8-lqa-def-haag-kastler"]
theorem generatedNet_local (generators : Region → Set A) (spacelike : Region → Region → Prop)
    (h : ∀ U V, spacelike U V → ∀ s ∈ generators U, ∀ t ∈ generators V, Commute s t)
    {U V : Region} (hUV : spacelike U V) :
    Algebra.adjoin R (generators U) ≤
      Subalgebra.centralizer R (Algebra.adjoin R (generators V) : Set A) :=
  (adjoin_le_centralizer_adjoin_iff (generators U) (generators V)).mpr (h U V hUV)

end AlgebraicNets

section GradedTrace

open scoped BigOperators ComplexOrder Matrix

variable {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p] [DecidableEq q]
variable {K : Type*} [CommRing K]

private theorem intertwine_powers (D : Matrix q p K) (E : Matrix p q K) (k : ℕ) :
    D * (E * D) ^ k = (D * E) ^ k * D := by
  induction k with
  | zero => simp only [pow_zero, Matrix.mul_one, Matrix.one_mul]
  | succ k ih =>
    calc
      D * (E * D) ^ (k + 1) = (D * (E * D) ^ k) * (E * D) := by
        rw [pow_succ, Matrix.mul_assoc]
      _ = ((D * E) ^ k * D) * (E * D) := by rw [ih]
      _ = (D * E) ^ (k + 1) * D := by simp only [pow_succ, Matrix.mul_assoc]

/-- Every positive power of the two diagonal blocks of the squared odd operator has
equal trace. The blocks can have different dimensions. -/
@[book_ref "p8-lqa-thm-abj-fujikawa"]
theorem trace_succ_pow_blocks (D : Matrix q p K) (E : Matrix p q K) (k : ℕ) :
    Matrix.trace ((E * D) ^ (k + 1)) = Matrix.trace ((D * E) ^ (k + 1)) := by
  calc
    Matrix.trace ((E * D) ^ (k + 1)) = Matrix.trace (E * (D * (E * D) ^ k)) := by
      rw [pow_succ', Matrix.mul_assoc]
    _ = Matrix.trace ((D * (E * D) ^ k) * E) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((D * E) ^ (k + 1)) := by
      rw [intertwine_powers, Matrix.mul_assoc, ← pow_succ]

/-- A finite polynomial regulator with constant coefficient one. -/
def polynomialRegulator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K) (c : ℕ → K) (n : ℕ) : Matrix ι ι K :=
  1 + ∑ k ∈ Finset.range n, c k • M ^ (k + 1)

/-- Only the constant term contributes to the graded trace of the polynomial regulator. -/
@[book_ref "p8-lqa-thm-abj-fujikawa"]
theorem polynomialRegulator_supertrace (D : Matrix q p K) (E : Matrix p q K)
    (c : ℕ → K) (n : ℕ) :
    Matrix.trace (polynomialRegulator (E * D) c n) -
      Matrix.trace (polynomialRegulator (D * E) c n) =
        (Fintype.card p : K) - (Fintype.card q : K) := by
  simp only [polynomialRegulator, Matrix.trace_add, Matrix.trace_one, Matrix.trace_sum,
    Matrix.trace_smul, trace_succ_pow_blocks D E, add_sub_add_right_eq_sub]

/-- Finite-dimensional analogue of the regulated index identity along the ABJ proof:
for `D : ℂ^p → ℂ^q` and `Dᴴ` its adjoint, the polynomial-regulated supertrace of
`diag(Dᴴ * D, D * Dᴴ)` is `dim ker D - dim ker Dᴴ`. -/
@[book_ref "p8-lqa-thm-abj-fujikawa"]
theorem polynomialRegulator_supertrace_eq_index (D : Matrix q p ℂ) (c : ℕ → ℂ) (n : ℕ) :
    Matrix.trace (polynomialRegulator (Dᴴ * D) c n) -
      Matrix.trace (polynomialRegulator (D * Dᴴ) c n) =
        (Module.finrank ℂ (LinearMap.ker D.mulVecLin) : ℂ) -
          (Module.finrank ℂ (LinearMap.ker (Dᴴ).mulVecLin) : ℂ) := by
  rw [polynomialRegulator_supertrace, sub_eq_sub_iff_add_eq_add]
  have hp := D.mulVecLin.finrank_range_add_finrank_ker
  have hq := (Dᴴ).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_pi] at hp hq
  rw [Matrix.rank_conjTranspose] at hq
  have hcard : Fintype.card p + Module.finrank ℂ (LinearMap.ker (Dᴴ).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker D.mulVecLin) + Fintype.card q := by omega
  exact_mod_cast hcard

end GradedTrace

end DifferentialEquations.LorentzianQftAqftAndAnomalies

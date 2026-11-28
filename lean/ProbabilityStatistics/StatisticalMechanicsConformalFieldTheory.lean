module

public import Mathlib
public meta import WebMeta

/-!
# Finite Gibbs kernels

This module treats only finite site sets `Fin n`, finite nonempty spin spaces,
and an arbitrary real-valued energy on the full configuration space. A local
configuration is assigned Boltzmann weight `exp (-β H)` after the spins outside
the selected region are frozen. The results prove positivity, normalization,
and the finite-model analogue of properness for observables determined by the
exterior. They do not prove infinite-volume DLR existence or uniqueness, phase
transition results, or any conformal-field-theory claim.
-/


@[expose] public section

namespace ProbabilityStatistics.StatisticalMechanicsConformalFieldTheory

open scoped BigOperators

/-- Configurations on a finite set of `n` sites with values in a spin space. -/
abbrev FiniteConfiguration (n : ℕ) (Spin : Type*) := Fin n → Spin

/-- Replace the spins in `region` by `inside`, leaving the exterior fixed. -/
def patch {n : ℕ} {Spin : Type*} (region : Finset (Fin n))
    (inside : (↑region) → Spin) (exterior : FiniteConfiguration n Spin) :
    FiniteConfiguration n Spin :=
  fun x => if hx : x ∈ region then inside ⟨x, hx⟩ else exterior x

/-- Patching a finite region leaves every exterior spin unchanged. -/
theorem patch_eq_exterior {n : ℕ} {Spin : Type*} (region : Finset (Fin n))
    (inside : (↑region) → Spin) (exterior : FiniteConfiguration n Spin)
    {x : Fin n} (hx : x ∉ region) : patch region inside exterior x = exterior x := by
  simp [patch, hx]

/-- The unnormalized Boltzmann weight of a finite configuration. -/
@[book_ref "p11-smc-def-specification"]
noncomputable def boltzmannWeight {n : ℕ} {Spin : Type*}
    (β : ℝ) (energy : FiniteConfiguration n Spin → ℝ)
    (ω : FiniteConfiguration n Spin) : ℝ :=
  Real.exp (-β * energy ω)

/--
The finite-volume partition sum for a region with frozen exterior. This is the
finite-site, finite-spin sum analogue of the partition function in the Gibbs
kernel definition; it makes no infinite-volume or interaction-summability claim.
-/
@[book_ref "p11-smc-def-specification"]
noncomputable def finiteGibbsPartition {n : ℕ} {Spin : Type*} [Fintype Spin]
    (β : ℝ) (energy : FiniteConfiguration n Spin → ℝ)
    (region : Finset (Fin n)) (exterior : FiniteConfiguration n Spin) : ℝ :=
  ∑ inside : (↑region → Spin), boltzmannWeight β energy (patch region inside exterior)

/-- The partition sum of a finite model is strictly positive. -/
@[book_ref "p11-smc-def-specification"]
theorem finiteGibbsPartition_pos {n : ℕ} {Spin : Type*} [Fintype Spin] [Nonempty Spin]
    (β : ℝ) (energy : FiniteConfiguration n Spin → ℝ)
    (region : Finset (Fin n)) (exterior : FiniteConfiguration n Spin) :
    0 < finiteGibbsPartition β energy region exterior := by
  classical
  have hnonempty : (Finset.univ : Finset (↑region → Spin)).Nonempty := by
    apply Finset.univ_nonempty_iff.mpr
    exact ⟨fun _ => Classical.choice (inferInstance : Nonempty Spin)⟩
  unfold finiteGibbsPartition
  apply Finset.sum_pos
  · intro inside _
    exact Real.exp_pos _
  · exact hnonempty

/--
The finite Gibbs kernel assigns each inside configuration its Boltzmann weight
divided by the partition sum for the same frozen exterior.
-/
@[book_ref "p11-smc-def-specification"]
noncomputable def finiteGibbsKernel {n : ℕ} {Spin : Type*} [Fintype Spin] [Nonempty Spin]
    (β : ℝ) (energy : FiniteConfiguration n Spin → ℝ)
    (region : Finset (Fin n)) (exterior : FiniteConfiguration n Spin)
    (inside : (↑region → Spin)) : ℝ :=
  boltzmannWeight β energy (patch region inside exterior) /
    finiteGibbsPartition β energy region exterior

/-- Every local configuration has strictly positive finite Gibbs mass. -/
@[book_ref "p11-smc-def-specification"]
theorem finiteGibbsKernel_pos {n : ℕ} {Spin : Type*} [Fintype Spin] [Nonempty Spin]
    (β : ℝ) (energy : FiniteConfiguration n Spin → ℝ)
    (region : Finset (Fin n)) (exterior : FiniteConfiguration n Spin)
    (inside : (↑region → Spin)) :
    0 < finiteGibbsKernel β energy region exterior inside := by
  unfold finiteGibbsKernel boltzmannWeight
  exact div_pos (Real.exp_pos _) (finiteGibbsPartition_pos β energy region exterior)

/-- The finite Gibbs kernel sums to one over all inside configurations. -/
@[book_ref "p11-smc-def-specification"]
theorem finiteGibbsKernel_sum_eq_one {n : ℕ} {Spin : Type*} [Fintype Spin] [Nonempty Spin]
    (β : ℝ) (energy : FiniteConfiguration n Spin → ℝ)
    (region : Finset (Fin n)) (exterior : FiniteConfiguration n Spin) :
    (∑ inside : (↑region → Spin), finiteGibbsKernel β energy region exterior inside) = 1 := by
  classical
  unfold finiteGibbsKernel
  rw [← Finset.sum_div, finiteGibbsPartition]
  exact div_self (ne_of_gt (finiteGibbsPartition_pos β energy region exterior))

/--
Finite-model properness: averaging an exterior-determined observable under the
local Gibbs kernel returns its value at the frozen exterior configuration.
This is only the elementary finite analogue of the properness clause for an
infinite-volume Gibbs specification.
-/
@[book_ref "p11-smc-def-specification"]
theorem finiteGibbsKernel_expectation_eq_of_exterior_invariant
    {n : ℕ} {Spin : Type*} [Fintype Spin] [Nonempty Spin]
    (β : ℝ) (energy : FiniteConfiguration n Spin → ℝ)
    (region : Finset (Fin n)) (exterior : FiniteConfiguration n Spin)
    (observable : FiniteConfiguration n Spin → ℝ)
    (hobs : ∀ ω₁ ω₂, (∀ x, x ∉ region → ω₁ x = ω₂ x) → observable ω₁ = observable ω₂) :
    (∑ inside : (↑region → Spin),
      finiteGibbsKernel β energy region exterior inside *
        observable (patch region inside exterior)) = observable exterior := by
  calc
    _ = ∑ inside : (↑region → Spin),
        finiteGibbsKernel β energy region exterior inside * observable exterior := by
      apply Finset.sum_congr rfl
      intro inside _
      rw [hobs (patch region inside exterior) exterior (by
        intro x hx
        exact patch_eq_exterior region inside exterior hx)]
    _ = (∑ inside : (↑region → Spin),
        finiteGibbsKernel β energy region exterior inside) * observable exterior := by
      rw [Finset.sum_mul]
    _ = observable exterior := by
      rw [finiteGibbsKernel_sum_eq_one]
      ring

end ProbabilityStatistics.StatisticalMechanicsConformalFieldTheory

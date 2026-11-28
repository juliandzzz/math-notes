module

public import Mathlib
public meta import WebMeta


@[expose] public section

namespace DifferentialEquations.MathematicalFluidDynamics

/-!
# Mathematical fluid dynamics

This module isolates two algebraic pieces of the fluid-dynamics chapter. The Galerkin
results concern a finite-dimensional coefficient model: skew-adjoint transport and
nonnegative diffusion are explicit hypotheses, not a derivation from the continuum PDE.
They establish an energy cancellation for that model, not Leray--Hopf existence.
The scaling results formalize the dimensional exponents only; they do not prove PDE
rescaling or a change-of-variables theorem for mixed Lebesgue norms.
-/

/-! ## Finite-dimensional Galerkin energy cancellation -/

/-- Coefficients of a finite Galerkin truncation with `N` modes. -/
abbrev GalerkinState (N : ℕ) := Fin N → ℝ

/-- The Euclidean pairing of two finite coefficient vectors. -/
def coefficientPairing {N : ℕ} (u v : GalerkinState N) : ℝ :=
  ∑ k, u k * v k

noncomputable def galerkinKineticEnergy {N : ℕ} (u : GalerkinState N) : ℝ :=
  coefficientPairing u u / 2

/-- The directional derivative of the quadratic kinetic energy at `u` in direction `v`.
It is the coefficient of `h` in the exact quadratic expansion of the energy at `u + h v`. -/
def galerkinKineticEnergyRate {N : ℕ} (u v : GalerkinState N) : ℝ :=
  coefficientPairing v u

/-- The finite-dimensional kinetic energy has an exact quadratic increment formula. -/
@[book_ref "p8-mfd-thm-leray-hopf"]
theorem galerkinKineticEnergy_increment {N : ℕ} (u v : GalerkinState N) (h : ℝ) :
    galerkinKineticEnergy (fun k => u k + h * v k) =
      galerkinKineticEnergy u + h * galerkinKineticEnergyRate u v +
        h ^ 2 * galerkinKineticEnergy v := by
  unfold galerkinKineticEnergy galerkinKineticEnergyRate coefficientPairing
  have hsum :
      (∑ k, (u k + h * v k) * (u k + h * v k)) =
        ∑ k, (u k * u k + 2 * h * (v k * u k) + h ^ 2 * (v k * v k)) := by
    apply Finset.sum_congr rfl
    intro k hk
    ring
  simp only [hsum, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  norm_num
  ring

/-- A finite Galerkin advection operator is skew in its transported and test slots.
For Fourier truncations this property encodes divergence-free transport, integration by
parts, and orthogonality of the Galerkin projection; this abstract module assumes that
finite-model invariant rather than proving the continuum integration-by-parts argument. -/
structure SkewGalerkinAdvection (N : ℕ) where
  /-- The projected advective bilinear operator on coefficient vectors. -/
  advect : GalerkinState N → GalerkinState N → GalerkinState N
  /-- Skew-adjointness of advection in the velocity and test slots. -/
  skew_pairing : ∀ a v w,
    coefficientPairing (advect a v) w + coefficientPairing (advect a w) v = 0

namespace SkewGalerkinAdvection

/-- Self-advection contributes zero to the finite Galerkin kinetic-energy pairing. -/
@[book_ref "p8-mfd-thm-leray-hopf"]
theorem selfEnergy_cancel {N : ℕ} (B : SkewGalerkinAdvection N) (u : GalerkinState N) :
    coefficientPairing (B.advect u u) u = 0 := by
  have h := B.skew_pairing u u u
  nlinarith

end SkewGalerkinAdvection

/-- The finite-dimensional viscous Galerkin vector field.
Here `diffusion` is the positive operator (for example, `-Δ`), so the viscosity term
enters with a minus sign. This is a model ODE vector field, not a continuum PDE solution. -/
def viscousGalerkinVectorField {N : ℕ} (B : SkewGalerkinAdvection N)
    (diffusion : GalerkinState N → GalerkinState N) (viscosity : ℝ)
    (u : GalerkinState N) : GalerkinState N :=
  fun k => -B.advect u u k - viscosity * diffusion u k

/-- The algebraic energy rate of the finite Galerkin vector field equals minus viscous
dissipation. This is the finite-model cancellation used in the Galerkin energy estimate. -/
@[book_ref "p8-mfd-thm-leray-hopf"]
theorem viscousGalerkinEnergyRate {N : ℕ} (B : SkewGalerkinAdvection N)
    (diffusion : GalerkinState N → GalerkinState N) (viscosity : ℝ)
    (u : GalerkinState N) :
    galerkinKineticEnergyRate u (viscousGalerkinVectorField B diffusion viscosity u) =
      -viscosity * coefficientPairing (diffusion u) u := by
  change coefficientPairing
    (fun k => -B.advect u u k - viscosity * diffusion u k) u = _
  calc
    coefficientPairing
        (fun k => -B.advect u u k - viscosity * diffusion u k) u =
        -coefficientPairing (B.advect u u) u - viscosity * coefficientPairing (diffusion u) u := by
          simp only [coefficientPairing, sub_mul, neg_mul, Finset.sum_sub_distrib,
            Finset.sum_neg_distrib, mul_assoc, Finset.mul_sum]
    _ = -viscosity * coefficientPairing (diffusion u) u := by
      rw [B.selfEnergy_cancel u]
      ring

/-- Nonnegative viscosity and a nonnegative diffusion pairing make the model's energy
rate nonpositive. No continuum regularity or existence claim is included. -/
@[book_ref "p8-mfd-thm-leray-hopf"]
theorem viscousGalerkinEnergyRate_nonpositive {N : ℕ} (B : SkewGalerkinAdvection N)
    (diffusion : GalerkinState N → GalerkinState N) (viscosity : ℝ)
    (u : GalerkinState N) (hν : 0 ≤ viscosity)
    (hD : 0 ≤ coefficientPairing (diffusion u) u) :
    galerkinKineticEnergyRate u (viscousGalerkinVectorField B diffusion viscosity u) ≤ 0 := by
  rw [viscousGalerkinEnergyRate]
  simpa only [neg_mul] using (neg_nonpos.mpr (mul_nonneg hν hD))

/-! ## Navier--Stokes scaling exponents -/

noncomputable def mixedNormScalingExponent (dimension timeExponent spaceExponent : ℝ) : ℝ :=
  1 - 2 / timeExponent - dimension / spaceExponent

/-- The exponent of kinetic energy under the same spatial rescaling. -/
def kineticEnergyScalingExponent (dimension : ℝ) : ℝ :=
  2 - dimension

/-- For finite positive exponents, scale-criticality is exactly the Prodi--Serrin
relation `2/p + d/q = 1`; this theorem is exponent arithmetic only. -/
@[book_ref "p8-mfd-prop-ns-scaling"]
theorem mixedNormScalingExponent_eq_zero_iff {dimension timeExponent spaceExponent : ℝ}
    (_hp : 0 < timeExponent) (_hq : 0 < spaceExponent) :
    mixedNormScalingExponent dimension timeExponent spaceExponent = 0 ↔
      2 / timeExponent + dimension / spaceExponent = 1 := by
  unfold mixedNormScalingExponent
  constructor <;> intro h <;> linarith

/-- The kinetic-energy scaling exponent vanishes in two dimensions. -/
@[book_ref "p8-mfd-prop-ns-scaling"]
theorem kineticEnergyScalingExponent_two : kineticEnergyScalingExponent 2 = 0 := by
  norm_num [kineticEnergyScalingExponent]

/-- In three dimensions the kinetic-energy exponent is `-1`, hence negative under
the scaling convention in the chapter. -/
@[book_ref "p8-mfd-prop-ns-scaling"]
theorem kineticEnergyScalingExponent_three :
    kineticEnergyScalingExponent 3 = -1 ∧ kineticEnergyScalingExponent 3 < 0 := by
  norm_num [kineticEnergyScalingExponent]

end DifferentialEquations.MathematicalFluidDynamics

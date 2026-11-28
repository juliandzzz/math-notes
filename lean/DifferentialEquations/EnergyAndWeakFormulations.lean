module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace DifferentialEquations.EnergyAndWeakFormulations

open Matrix

/-- The quadratic boundary flux associated with a matrix and a trace vector. -/
def boundaryQuadraticFlux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * A i j * u j

/-- With the one-dimensional energy balance in hand, the traces make the energy
nonincreasing exactly when the outgoing quadratic flux is at least the incoming
quadratic flux.  This formalizes the sign criterion, not the PDE integration-by-parts
derivation of the balance identity. -/
@[book_ref "de-extC-ex-boundary-flux"]
theorem boundaryFluxSignCriterion {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (_hA : ∀ i j, A i j = A j i)
    (uLeft uRight : ι → ℝ) (energyDerivative : ℝ)
    (hBalance : energyDerivative = boundaryQuadraticFlux A uLeft / 2 -
      boundaryQuadraticFlux A uRight / 2) :
    energyDerivative ≤ 0 ↔
      boundaryQuadraticFlux A uRight - boundaryQuadraticFlux A uLeft ≥ 0 := by
  constructor <;> intro h
  · rw [hBalance] at h
    linarith
  · rw [hBalance]
    linarith

/-- In the source-free damped-wave energy law, nonnegative damping contributes a
nonpositive energy derivative.  The energy identity itself is a PDE calculation and
is intentionally an explicit hypothesis here. -/
@[book_ref "de-extC-ex-damped-wave"]
theorem sourceFreeDampedEnergyNonincreasing (beta velocityNorm energyDerivative : ℝ)
    (hBeta : 0 ≤ beta)
    (hEnergyLaw : energyDerivative = -beta * velocityNorm ^ 2) :
    energyDerivative ≤ 0 := by
  rw [hEnergyLaw]
  nlinarith [sq_nonneg velocityNorm]

/-- The basic wave energy used in the lower-order estimate. -/
noncomputable def waveEnergy (c velocityNorm gradientNorm : ℝ) : ℝ :=
  (velocityNorm ^ 2 + c ^ 2 * gradientNorm ^ 2) / 2

/-- The spatially constant Neumann mode with initial mean `A` and mean velocity `B`. -/
def neumannConstantMode {E : Type*} (A B t : ℝ) : E → ℝ := fun _ => A + B * t

/-- An affine spatially constant displacement has zero gradient energy for every
measure on the spatial vector space. -/
@[book_ref "de-extC-ex-neumann-wave"]
theorem neumannConstantMode_gradientEnergy_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : MeasureTheory.Measure E) (A B t : ℝ) :
    ∫ x, ‖fderiv ℝ (neumannConstantMode (E := E) A B t) x‖ ^ 2 ∂μ = 0 := by
  change ∫ x, ‖fderiv ℝ (fun _ : E => A + B * t) x‖ ^ 2 ∂μ = 0
  have hderiv (x : E) : fderiv ℝ (fun _ : E => A + B * t) x = 0 :=
    fderiv_const_apply _
  simp [hderiv]

/-- The source-free constant spatial mode has zero temporal acceleration, so it
solves the reduced equation `u₀'' = 0`. -/
@[book_ref "de-extC-ex-neumann-wave"]
theorem neumannConstantMode_zero_time_acceleration (A B t : ℝ) :
    deriv (deriv (fun s : ℝ => neumannConstantMode (E := ℝ) A B s 0)) t = 0 := by
  simp [neumannConstantMode]

/-- Young's inequality bounds the magnitude of the lower-order product by the wave
energy, with the Poincare constant and coefficient bound appearing explicitly. -/
@[book_ref "de-extC-ex-lower-order"]
theorem lowerOrderProductBound (c bBound poincareConstant gradientNorm velocityNorm : ℝ)
    (hc : 0 < c) (hb : 0 ≤ bBound) (hP : 0 ≤ poincareConstant)
    (hG : 0 ≤ gradientNorm) (hV : 0 ≤ velocityNorm) :
    |bBound * poincareConstant * gradientNorm * velocityNorm| ≤
      (bBound * poincareConstant / c) * waveEnergy c velocityNorm gradientNorm := by
  have hbase : gradientNorm * velocityNorm ≤
      waveEnergy c velocityNorm gradientNorm / c := by
    rw [le_div_iff₀ hc]
    unfold waveEnergy
    nlinarith [sq_nonneg (velocityNorm - c * gradientNorm)]
  calc
    |bBound * poincareConstant * gradientNorm * velocityNorm| =
        bBound * poincareConstant * gradientNorm * velocityNorm := by
          rw [abs_of_nonneg (by positivity)]
    _ = (bBound * poincareConstant) * (gradientNorm * velocityNorm) := by ring
    _ ≤ (bBound * poincareConstant) *
        (waveEnergy c velocityNorm gradientNorm / c) :=
          mul_le_mul_of_nonneg_left hbase (mul_nonneg hb hP)
    _ = (bBound * poincareConstant / c) *
        waveEnergy c velocityNorm gradientNorm := by ring

/-- The standard source and lower-order estimates yield the stated differential
inequality for the basic wave energy.  The balance estimate is an explicit premise,
so this theorem does not claim to derive the PDE identity or a Gronwall bound. -/
@[book_ref "de-extC-ex-lower-order"]
theorem lowerOrderEnergyDerivativeBound
    (c bBound poincareConstant gradientNorm velocityNorm sourceNorm : ℝ)
    (energyDerivative lowerOrderMagnitude : ℝ)
    (hc : 0 < c) (hb : 0 ≤ bBound) (hP : 0 ≤ poincareConstant)
    (hG : 0 ≤ gradientNorm) (hV : 0 ≤ velocityNorm)
    (hBalance : energyDerivative ≤ sourceNorm * velocityNorm + lowerOrderMagnitude)
    (hLower : lowerOrderMagnitude ≤
      |bBound * poincareConstant * gradientNorm * velocityNorm|) :
    energyDerivative ≤
      (1 + bBound * poincareConstant / c) *
        waveEnergy c velocityNorm gradientNorm + sourceNorm ^ 2 / 2 := by
  have hProduct := lowerOrderProductBound c bBound poincareConstant
    gradientNorm velocityNorm hc hb hP hG hV
  have hSource : sourceNorm * velocityNorm ≤
      waveEnergy c velocityNorm gradientNorm + sourceNorm ^ 2 / 2 := by
    unfold waveEnergy
    nlinarith [sq_nonneg (sourceNorm - velocityNorm)]
  calc
    energyDerivative ≤ sourceNorm * velocityNorm + lowerOrderMagnitude := hBalance
    _ ≤ sourceNorm * velocityNorm +
        (bBound * poincareConstant / c) *
          waveEnergy c velocityNorm gradientNorm :=
            by linarith [le_trans hLower hProduct]
    _ ≤ waveEnergy c velocityNorm gradientNorm + sourceNorm ^ 2 / 2 +
        (bBound * poincareConstant / c) *
          waveEnergy c velocityNorm gradientNorm :=
            by nlinarith [hSource]
    _ = (1 + bBound * poincareConstant / c) *
        waveEnergy c velocityNorm gradientNorm + sourceNorm ^ 2 / 2 := by ring

end DifferentialEquations.EnergyAndWeakFormulations

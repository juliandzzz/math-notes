module

public import Mathlib
public meta import WebMeta
public import Mathlib.Analysis.Fourier.AddCircleMulti



@[expose] public section

namespace ComplexHarmonicAnalysis.SpectralTheoryAndPdes

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- The one-dimensional unit torus, identified with the circle `ℝ/ℤ`. -/
abbrev Circle := UnitAddTorus Unit

/-- The `L²` space of the circle with normalized Haar measure. -/
abbrev CircleL2 := Lp ℂ 2 (volume : Measure Circle)

/-- The squared frequency length of a lattice frequency. -/
def latticeNormSq {ι : Type*} [Fintype ι] (k : ι → ℤ) : ℝ :=
  ∑ i, (k i : ℝ) ^ 2

lemma latticeNormSq_nonneg {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    0 ≤ latticeNormSq k := by
  unfold latticeNormSq
  exact Finset.sum_nonneg fun i _ => sq_nonneg (k i : ℝ)

lemma latticeNormSq_pos_of_ne_zero {ι : Type*} [Fintype ι] (k : ι → ℤ) (hk : k ≠ 0) :
    0 < latticeNormSq k := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have hcast : (k i : ℝ) ≠ 0 := by exact_mod_cast hi
  have hsq : 0 < (k i : ℝ) ^ 2 := sq_pos_of_ne_zero hcast
  unfold latticeNormSq
  exact lt_of_lt_of_le hsq
    (Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ i))

/-- The heat multiplier on the Fourier mode of frequency `k` at time `t`. -/
def heatMultiplier (t : ℝ) (k : Unit → ℤ) : ℝ :=
  Real.exp (-(4 * Real.pi ^ 2 * t * latticeNormSq k))

lemma heatMultiplier_bounds {t : ℝ} (ht : 0 ≤ t) (k : Unit → ℤ) :
    0 < heatMultiplier t k ∧ heatMultiplier t k ≤ 1 := by
  constructor
  · exact Real.exp_pos _
  · rw [heatMultiplier, Real.exp_le_one_iff]
    have hbase : 0 ≤ 4 * Real.pi ^ 2 := by positivity
    have harg : 0 ≤ 4 * Real.pi ^ 2 * t * latticeNormSq k :=
      mul_nonneg (mul_nonneg hbase ht) (latticeNormSq_nonneg k)
    nlinarith [harg]

lemma heatMultiplier_antitone {s t : ℝ} (hst : s ≤ t) (k : Unit → ℤ) :
    heatMultiplier t k ≤ heatMultiplier s k := by
  rw [heatMultiplier, heatMultiplier, Real.exp_le_exp]
  have hbase : 0 ≤ 4 * Real.pi ^ 2 := by positivity
  have hq : 0 ≤ 4 * Real.pi ^ 2 * latticeNormSq k :=
    mul_nonneg hbase (latticeNormSq_nonneg k)
  have hmul := mul_le_mul_of_nonneg_left hst hq
  nlinarith [hmul]

private lemma norm_heatMultiplier_mul {t : ℝ} (ht : 0 ≤ t) (k : Unit → ℤ) (z : ℂ) :
    ‖(heatMultiplier t k : ℂ) * z‖ = heatMultiplier t k * ‖z‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (heatMultiplier_bounds ht k).1.le]

def circleBasis : HilbertBasis (Unit → ℤ) ℂ CircleL2 :=
  UnitAddTorus.mFourierBasis (d := Unit)

/-- Fourier coefficients after applying the circle heat multiplier, as an element of `ℓ²`. -/
def heatCoefficients (t : ℝ) (ht : 0 ≤ t) (f : CircleL2) : lp (fun _ : Unit → ℤ => ℂ) 2 :=
  ⟨fun k => (heatMultiplier t k : ℂ) * circleBasis.repr f k,
    Memℓp.mono' (lp.memℓp (circleBasis.repr f)) (by
      intro k
      rw [norm_heatMultiplier_mul ht k]
      exact mul_le_of_le_one_left (norm_nonneg _) (heatMultiplier_bounds ht k).2)⟩

/-- The heat evolution on `L²(ℝ/ℤ)`, defined by its Fourier multiplier. -/
def heatFlow (t : ℝ) (ht : 0 ≤ t) (f : CircleL2) : CircleL2 :=
  circleBasis.repr.symm (heatCoefficients t ht f)

@[book_ref "cha-ex-heat-torus"]
theorem heatFlow_fourierCoeff (t : ℝ) (ht : 0 ≤ t) (f : CircleL2) (k : Unit → ℤ) :
    UnitAddTorus.mFourierCoeff (heatFlow t ht f) k =
      (heatMultiplier t k : ℂ) * UnitAddTorus.mFourierCoeff f k := by
  rw [← UnitAddTorus.mFourierBasis_repr (d := Unit) (f := heatFlow t ht f) k]
  change circleBasis.repr (circleBasis.repr.symm (heatCoefficients t ht f)) k = _
  rw [circleBasis.repr.apply_symm_apply, ← UnitAddTorus.mFourierBasis_repr (d := Unit) (f := f) k]
  rfl

@[book_ref "cha-ex-heat-torus"]
theorem heatFlow_norm_antitone {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (f : CircleL2) :
    ‖heatFlow t (le_trans hs hst) f‖ ≤ ‖heatFlow s hs f‖ := by
  calc
    ‖heatFlow t (le_trans hs hst) f‖ = ‖heatCoefficients t (le_trans hs hst) f‖ := by
      simp [heatFlow, circleBasis.repr.symm.norm_map]
    _ ≤ ‖heatCoefficients s hs f‖ :=
      lp.norm_mono (p := (2 : ℝ≥0∞)) (by norm_num) (by
        intro k
        change ‖(heatMultiplier t k : ℂ) * circleBasis.repr f k‖ ≤
          ‖(heatMultiplier s k : ℂ) * circleBasis.repr f k‖
        rw [norm_heatMultiplier_mul (le_trans hs hst) k, norm_heatMultiplier_mul hs k]
        exact mul_le_mul_of_nonneg_right (heatMultiplier_antitone hst k) (norm_nonneg _))
    _ = ‖heatFlow s hs f‖ := by
      simp [heatFlow, circleBasis.repr.symm.norm_map]

/-- A trigonometric polynomial on `Tⁿ`, represented by its finitely supported Fourier data. -/
abbrev TorusPolynomialCoefficients (n : ℕ) := Finsupp (Fin n → ℤ) ℂ

/-- The eigenvalue of `-Δ` on a torus frequency, in the `2π` Fourier convention. -/
def poissonSymbol {n : ℕ} (k : Fin n → ℤ) : ℝ :=
  4 * Real.pi ^ 2 * latticeNormSq k

lemma poissonSymbol_pos {n : ℕ} {k : Fin n → ℤ} (hk : k ≠ 0) : 0 < poissonSymbol k := by
  unfold poissonSymbol
  have hq := latticeNormSq_pos_of_ne_zero k hk
  positivity

/-- Fourier coefficients of the mean-zero solution to the periodic Poisson equation. -/
def poissonSolutionCoefficients {n : ℕ} (f : TorusPolynomialCoefficients n) :
    TorusPolynomialCoefficients n :=
  Finsupp.onFinset f.support
    (fun k => if k = 0 then 0 else f k / (poissonSymbol k : ℂ))
    (by
      intro k hk
      by_cases hz : k = 0
      · simp [hz] at hk
      · have hfk : f k ≠ 0 := by
          intro h
          simp [hz, h] at hk
        exact Finsupp.mem_support_iff.mpr hfk)

@[book_ref "cha-ex-poisson-torus"]
theorem poissonSolution_fourierCoefficients {n : ℕ} (f : TorusPolynomialCoefficients n)
    (hmean : f 0 = 0) :
    poissonSolutionCoefficients f 0 = 0 ∧
      (∀ k, k ≠ 0 → poissonSolutionCoefficients f k = f k / (poissonSymbol k : ℂ)) ∧
      (∀ k, (poissonSymbol k : ℂ) * poissonSolutionCoefficients f k = f k) := by
  constructor
  · simp [poissonSolutionCoefficients]
  constructor
  · intro k hk
    classical
    simp [poissonSolutionCoefficients, hk]
  · intro k
    by_cases hk : k = 0
    · subst k
      simp [poissonSolutionCoefficients, hmean]
    · simp [poissonSolutionCoefficients, hk]
      have hden : (poissonSymbol k : ℂ) ≠ 0 := by
        exact_mod_cast (ne_of_gt (poissonSymbol_pos hk))
      field_simp [hden]

end

end ComplexHarmonicAnalysis.SpectralTheoryAndPdes

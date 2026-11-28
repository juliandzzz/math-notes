module

public import ProbabilityStatistics.BrownianSimpleIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose]
public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace ProbabilityStatistics.StochasticProcesses

/-- A finite-dimensional Brownian motion relative to a common filtration. Each coordinate is a
scalar Brownian motion; coordinate increments are mutually independent on each interval, and the
entire increment vector is independent of the past σ-algebra. -/
structure StandardBrownianVector {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration NNReal mΩ) (m : ℕ) where
  component : Fin m → NNReal → Ω → ℝ
  coordinate_brownian : ∀ i, BrownianMotion P F (component i)
  coordinate_increments_independent : ∀ s t, s < t →
    ProbabilityTheory.iIndepFun
      (fun i : Fin m => fun ω => component i t ω - component i s ω) P
  joint_increment_independent_from_past : ∀ s t, s < t →
    ProbabilityTheory.Indep (F s)
      (MeasurableSpace.comap (fun ω : Ω => fun i : Fin m =>
        component i t ω - component i s ω) inferInstance) P

namespace StandardBrownianVector

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration NNReal mΩ} {m : ℕ}

/-- Independent Gaussian coordinates of an increment have zero mixed second moment. -/
theorem increment_cross_integral_eq_zero (B : StandardBrownianVector P F m)
    {s t : NNReal} (hst : s < t) {i j : Fin m} (hij : i ≠ j) :
    ∫ ω, (B.component i t ω - B.component i s ω) *
        (B.component j t ω - B.component j s ω) ∂P = 0 := by
  let Xi : Ω → ℝ := fun ω => B.component i t ω - B.component i s ω
  let Xj : Ω → ℝ := fun ω => B.component j t ω - B.component j s ω
  have hXi : MemLp Xi 2 P := by
    simpa [Xi] using (B.coordinate_brownian i).increment_memLp_two hst
  have hXj : MemLp Xj 2 P := by
    simpa [Xj] using (B.coordinate_brownian j).increment_memLp_two hst
  have hInd : ProbabilityTheory.IndepFun Xi Xj P :=
    (B.coordinate_increments_independent s t hst).indepFun hij
  have hfactor := hInd.integral_fun_mul_eq_mul_integral
    hXi.aestronglyMeasurable hXj.aestronglyMeasurable
  have hmean_i : ∫ ω, Xi ω ∂P = 0 := by
    simpa [Xi] using (B.coordinate_brownian i).increment_integral hst
  have hmean_j : ∫ ω, Xj ω ∂P = 0 := by
    simpa [Xj] using (B.coordinate_brownian j).increment_integral hst
  rw [hmean_i, hmean_j] at hfactor
  simpa [Xi, Xj] using hfactor

/-- A past-measurable factor is independent of every product of coordinates of the
joint increment vector. -/
theorem indepFun_of_past_and_increment_product (B : StandardBrownianVector P F m)
    {s t : NNReal} (hst : s < t) {U : Ω → ℝ}
    (hU : Measurable[F s] U) (i j : Fin m) :
    ProbabilityTheory.IndepFun U
      (fun ω => (B.component i t ω - B.component i s ω) *
        (B.component j t ω - B.component j s ω)) P := by
  let X : Ω → Fin m → ℝ := fun ω i => B.component i t ω - B.component i s ω
  let g : (Fin m → ℝ) → ℝ := fun x => x i * x j
  have hX : Measurable[MeasurableSpace.comap X inferInstance] X :=
    Measurable.of_comap_le le_rfl
  have hg : Measurable g := (measurable_pi_apply i).mul (measurable_pi_apply j)
  have hV : Measurable[MeasurableSpace.comap X inferInstance]
      (fun ω => (B.component i t ω - B.component i s ω) *
        (B.component j t ω - B.component j s ω)) := by
    change Measurable[MeasurableSpace.comap X inferInstance] (g ∘ X)
    exact hg.comp hX
  have hind := B.joint_increment_independent_from_past s t hst
  rw [ProbabilityTheory.IndepFun_iff]
  rw [ProbabilityTheory.Indep_iff] at hind
  intro A C hA hC
  rcases MeasurableSpace.measurableSet_comap.mp hA with ⟨A', hA', rfl⟩
  rcases MeasurableSpace.measurableSet_comap.mp hC with ⟨C', hC', rfl⟩
  exact hind _ _ (hU hA') (hV hC')

/-- A past-measurable factor is independent of one future coordinate increment. -/
theorem indepFun_of_past_and_coordinate_increment (B : StandardBrownianVector P F m)
    {s t : NNReal} (hst : s < t) {U : Ω → ℝ}
    (hU : Measurable[F s] U) (i : Fin m) :
    ProbabilityTheory.IndepFun U
      (fun ω => B.component i t ω - B.component i s ω) P := by
  have hind := (B.coordinate_brownian i).independent_increment s t hst
  rw [ProbabilityTheory.IndepFun_iff]
  rw [ProbabilityTheory.Indep_iff] at hind
  intro A C hA hC
  rcases MeasurableSpace.measurableSet_comap.mp hA with ⟨A', hA', rfl⟩
  exact hind _ _ (hU hA') hC

/-- The conditional second-moment kernel of a vector increment: diagonal variance is elapsed
time, and mixed coordinate moments vanish. -/
theorem increment_product_integral (B : StandardBrownianVector P F m)
    {s t : NNReal} (hst : s < t) (i j : Fin m) :
    ∫ ω, (B.component i t ω - B.component i s ω) *
        (B.component j t ω - B.component j s ω) ∂P =
      if i = j then ((t - s : NNReal) : ℝ) else 0 := by
  by_cases hij : i = j
  · subst j
    simpa [pow_two] using (B.coordinate_brownian i).increment_integral_sq hst
  · simpa [hij] using B.increment_cross_integral_eq_zero hst hij

/-- Past factors can be pulled out of a joint-increment product moment; this is the Lean form
of the conditional cross-moment identity used below. -/
theorem integral_past_mul_increment_product (B : StandardBrownianVector P F m)
    {s t : NNReal} (hst : s < t) {U : Ω → ℝ}
    (hU : Measurable[F s] U) (hUInt : Integrable U P) (i j : Fin m) :
    ∫ ω, U ω * ((B.component i t ω - B.component i s ω) *
        (B.component j t ω - B.component j s ω)) ∂P =
      (∫ ω, U ω ∂P) * (if i = j then ((t - s : NNReal) : ℝ) else 0) := by
  let V : Ω → ℝ := fun ω =>
    (B.component i t ω - B.component i s ω) *
      (B.component j t ω - B.component j s ω)
  have hΔi : MemLp (fun ω => B.component i t ω - B.component i s ω) 2 P :=
    (B.coordinate_brownian i).increment_memLp_two hst
  have hΔj : MemLp (fun ω => B.component j t ω - B.component j s ω) 2 P :=
    (B.coordinate_brownian j).increment_memLp_two hst
  have hV : Integrable V P := by
    change Integrable (fun ω =>
      (B.component i t ω - B.component i s ω) *
        (B.component j t ω - B.component j s ω)) P
    exact hΔi.integrable_mul hΔj
  have hVsm : AEStronglyMeasurable V P := by
    change AEStronglyMeasurable (fun ω =>
      (B.component i t ω - B.component i s ω) *
        (B.component j t ω - B.component j s ω)) P
    exact hΔi.aestronglyMeasurable.mul hΔj.aestronglyMeasurable
  have hInd := B.indepFun_of_past_and_increment_product hst hU i j
  have hfactor := hInd.integral_fun_mul_eq_mul_integral
    hUInt.aestronglyMeasurable hVsm
  have hVmean : ∫ ω, V ω ∂P =
      if i = j then ((t - s : NNReal) : ℝ) else 0 := by
    simpa [V] using B.increment_product_integral hst i j
  change ∫ ω, U ω * V ω ∂P = _ at hfactor
  rw [hVmean] at hfactor
  exact hfactor

end StandardBrownianVector

/-- A matrix-valued simple predictable integrand on a shared deterministic grid. The
coefficient at each left endpoint is square-integrable and entrywise adapted. -/
structure BrownianSimpleMatrixIntegrand {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration NNReal mΩ)
    (T : NNReal) (d m : ℕ) where
  n : ℕ
  time : Fin (n + 1) → NNReal
  time_zero : time 0 = 0
  time_end : time (Fin.last n) = T
  time_strictMono : StrictMono time
  coefficient : Fin n → Ω → Fin d → Fin m → ℝ
  coefficient_measurable : ∀ k a i,
    Measurable[F (time k.castSucc)] (fun ω => coefficient k ω a i)
  coefficient_memLp : ∀ k a i,
    MemLp (fun ω => coefficient k ω a i) 2 P

namespace BrownianSimpleMatrixIntegrand

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration NNReal mΩ} {T : NNReal} {d m : ℕ}

/-- One row and one noise column form an ordinary scalar simple integrand. -/
def scalarIntegrand (H : BrownianSimpleMatrixIntegrand P F T d m)
    (a : Fin d) (i : Fin m) : BrownianSimpleIntegrand P F T :=
  { n := H.n
    time := H.time
    time_zero := H.time_zero
    time_end := H.time_end
    time_strictMono := H.time_strictMono
    coefficient := fun k ω => H.coefficient k ω a i
    coefficient_measurable := fun k => H.coefficient_measurable k a i
    coefficient_memLp := fun k => H.coefficient_memLp k a i }

/-- The scalar integral driven by noise coordinate `i` in output row `a`. -/
noncomputable def coordinateIntegral (B : StandardBrownianVector P F m)
    (H : BrownianSimpleMatrixIntegrand P F T d m) (a : Fin d) (i : Fin m)
    (t : NNReal) (ω : Ω) : ℝ :=
  (H.scalarIntegrand a i).integral (B.coordinate_brownian i) t ω

/-- The vector-valued integral, with each output coordinate the sum over noise coordinates. -/
noncomputable def integral (B : StandardBrownianVector P F m)
    (H : BrownianSimpleMatrixIntegrand P F T d m) (t : NNReal) (ω : Ω) : Fin d → ℝ :=
  fun a => ∑ i : Fin m, H.coordinateIntegral B a i t ω

/-- A summand in one row's scalar integral against one Brownian coordinate. -/
noncomputable def coordinateTerm (B : StandardBrownianVector P F m)
    (H : BrownianSimpleMatrixIntegrand P F T d m) (a : Fin d) (i : Fin m)
    (k : Fin H.n) (t : NNReal) : Ω → ℝ :=
  (H.scalarIntegrand a i).term (B.coordinate_brownian i) k t

/-- A term from an earlier step is orthogonal to a distinct-coordinate term at the same or
a later step of the common grid. -/
theorem coordinateTerm_cross_integral_eq_zero_of_le (B : StandardBrownianVector P F m)
    (H : BrownianSimpleMatrixIntegrand P F T d m) (a : Fin d)
    {i j : Fin m} (hij : i ≠ j) {k l : Fin H.n} (hkl : k ≤ l) (t : NNReal) :
    ∫ ω, H.coordinateTerm B a i k t ω * H.coordinateTerm B a j l t ω ∂P = 0 := by
  classical
  by_cases hEq : k = l
  · subst l
    let s := H.time k.castSucc
    let b := H.time k.succ
    have hsb : s < b := by
      dsimp [s, b]
      exact H.time_strictMono Fin.castSucc_lt_succ
    by_cases hst : s ≤ t
    · have hleft : min t s = s := min_eq_right hst
      have hsu : s ≤ min t b := le_min hst hsb.le
      by_cases heq : s = min t b
      · simp [coordinateTerm, scalarIntegrand, BrownianSimpleIntegrand.term,
          s, b, heq]
      · have hlt : s < min t b := lt_of_le_of_ne hsu heq
        let U : Ω → ℝ := fun ω => H.coefficient k ω a i * H.coefficient k ω a j
        have hcoeffI : Measurable[F s] (fun ω => H.coefficient k ω a i) := by
          simpa [s] using H.coefficient_measurable k a i
        have hcoeffJ : Measurable[F s] (fun ω => H.coefficient k ω a j) := by
          simpa [s] using H.coefficient_measurable k a j
        have hUmeas : Measurable[F s] U := by
          change Measurable[F s]
            ((fun ω => H.coefficient k ω a i) * (fun ω => H.coefficient k ω a j))
          exact hcoeffI.mul hcoeffJ
        have hUInt : Integrable U P := by
          change Integrable (fun ω => H.coefficient k ω a i * H.coefficient k ω a j) P
          exact (H.coefficient_memLp k a i).integrable_mul (H.coefficient_memLp k a j)
        have hfactor := B.integral_past_mul_increment_product hlt hUmeas hUInt i j
        calc
          ∫ ω, H.coordinateTerm B a i k t ω * H.coordinateTerm B a j k t ω ∂P =
              ∫ ω, U ω * ((B.component i (min t b) ω - B.component i s ω) *
                (B.component j (min t b) ω - B.component j s ω)) ∂P := by
            congr 1
            funext ω
            simp [coordinateTerm, scalarIntegrand, BrownianSimpleIntegrand.term, U, s, b, hleft]
            ring
          _ = (∫ ω, U ω ∂P) *
                (if i = j then ((min t b - s : NNReal) : ℝ) else 0) := hfactor
          _ = 0 := by simp [hij]
    · have hts : t < s := lt_of_not_ge hst
      have htb : t < b := hts.trans hsb
      simp [coordinateTerm, scalarIntegrand, BrownianSimpleIntegrand.term, s, b,
        min_eq_left (le_of_lt hts), min_eq_left (le_of_lt htb)]
  · have hkl' : k < l := lt_of_le_of_ne hkl hEq
    let s := H.time l.castSucc
    let b := H.time l.succ
    have hsb : s < b := by
      dsimp [s, b]
      exact H.time_strictMono Fin.castSucc_lt_succ
    by_cases hst : s ≤ t
    · have hleft : min t s = s := min_eq_right hst
      have hsu : s ≤ min t b := le_min hst hsb.le
      by_cases heq : s = min t b
      · simp [coordinateTerm, scalarIntegrand, BrownianSimpleIntegrand.term,
          s, b, heq]
      · have hlt : s < min t b := lt_of_le_of_ne hsu heq
        let U : Ω → ℝ := fun ω =>
          H.coordinateTerm B a i k t ω * H.coefficient l ω a j
        have htermMeas' := (H.scalarIntegrand a i).term_measurable_of_lt
          (B.coordinate_brownian i) hkl' t
        have htermMeas : Measurable[F s] (H.coordinateTerm B a i k t) := by
          change Measurable[F (H.time l.castSucc)] (H.coordinateTerm B a i k t) at htermMeas'
          exact htermMeas'
        have hcoeffMeas : Measurable[F s] (fun ω => H.coefficient l ω a j) := by
          simpa [s] using H.coefficient_measurable l a j
        have hUmeas : Measurable[F s] U := htermMeas.mul hcoeffMeas
        have htermLp : MemLp (H.coordinateTerm B a i k t) 2 P := by
          simpa [coordinateTerm, scalarIntegrand] using
            (H.scalarIntegrand a i).term_memLp (B.coordinate_brownian i) k t
        have hcoeffLp : MemLp (fun ω => H.coefficient l ω a j) 2 P :=
          H.coefficient_memLp l a j
        have hUInt : Integrable U P := by
          change Integrable (fun ω =>
            H.coordinateTerm B a i k t ω * H.coefficient l ω a j) P
          exact htermLp.integrable_mul hcoeffLp
        have hV : MemLp (fun ω => B.component j (min t b) ω - B.component j s ω) 2 P := by
          simpa using (B.coordinate_brownian j).increment_memLp_two hlt
        have hind := B.indepFun_of_past_and_coordinate_increment hlt hUmeas j
        have hfactor := hind.integral_fun_mul_eq_mul_integral
          hUInt.aestronglyMeasurable hV.aestronglyMeasurable
        have hmean : ∫ ω, B.component j (min t b) ω - B.component j s ω ∂P = 0 := by
          simpa using (B.coordinate_brownian j).increment_integral hlt
        calc
          ∫ ω, H.coordinateTerm B a i k t ω * H.coordinateTerm B a j l t ω ∂P =
              ∫ ω, U ω * (B.component j (min t b) ω - B.component j s ω) ∂P := by
            congr 1
            funext ω
            simp [coordinateTerm, scalarIntegrand, BrownianSimpleIntegrand.term, U, s, b, hleft]
            ring
          _ = (∫ ω, U ω ∂P) *
                (∫ ω, B.component j (min t b) ω - B.component j s ω ∂P) := hfactor
          _ = 0 := by rw [hmean]; simp
    · have hts : t < s := lt_of_not_ge hst
      have htb : t < b := hts.trans hsb
      simp [coordinateTerm, scalarIntegrand, BrownianSimpleIntegrand.term, s, b,
        min_eq_left (le_of_lt hts), min_eq_left (le_of_lt htb)]


/-- Distinct Brownian coordinates give orthogonal simple-integral summands on all pairs of
intervals of the shared deterministic grid. -/
theorem coordinateTerm_cross_integral_eq_zero (B : StandardBrownianVector P F m)
    (H : BrownianSimpleMatrixIntegrand P F T d m) (a : Fin d)
    {i j : Fin m} (hij : i ≠ j) (k l : Fin H.n) (t : NNReal) :
    ∫ ω, H.coordinateTerm B a i k t ω * H.coordinateTerm B a j l t ω ∂P = 0 := by
  by_cases hkl : k ≤ l
  · exact H.coordinateTerm_cross_integral_eq_zero_of_le B a hij hkl t
  · have hlk : l < k := lt_of_not_ge hkl
    have hswap := H.coordinateTerm_cross_integral_eq_zero_of_le
      B a hij.symm hlk.le t
    calc
      ∫ ω, H.coordinateTerm B a i k t ω * H.coordinateTerm B a j l t ω ∂P =
          ∫ ω, H.coordinateTerm B a j l t ω * H.coordinateTerm B a i k t ω ∂P := by
        congr 1
        funext ω
        ring
      _ = 0 := hswap

/-- Integrals of the same row against distinct Brownian coordinates are orthogonal in L². -/
theorem coordinateIntegral_cross_integral_eq_zero (B : StandardBrownianVector P F m)
    (H : BrownianSimpleMatrixIntegrand P F T d m) (a : Fin d)
    {i j : Fin m} (hij : i ≠ j) (t : NNReal) :
    ∫ ω, H.coordinateIntegral B a i t ω * H.coordinateIntegral B a j t ω ∂P = 0 := by
  classical
  let X : Fin H.n → Ω → ℝ := fun k => H.coordinateTerm B a i k t
  let Y : Fin H.n → Ω → ℝ := fun k => H.coordinateTerm B a j k t
  have hXmem : ∀ k, MemLp (X k) 2 P := by
    intro k
    simpa [X, coordinateTerm, scalarIntegrand] using
      (H.scalarIntegrand a i).term_memLp (B.coordinate_brownian i) k t
  have hYmem : ∀ k, MemLp (Y k) 2 P := by
    intro k
    simpa [Y, coordinateTerm, scalarIntegrand] using
      (H.scalarIntegrand a j).term_memLp (B.coordinate_brownian j) k t
  have hprod : ∀ k l, Integrable (X k * Y l) P := by
    intro k l
    exact (hXmem k).integrable_mul (hYmem l)
  have hinner : ∀ k, Integrable (fun ω => ∑ l : Fin H.n, X k ω * Y l ω) P := by
    intro k
    exact integrable_finsetSum Finset.univ (by intro l hl; exact hprod k l)
  have hXsum : H.coordinateIntegral B a i t = fun ω => ∑ k : Fin H.n, X k ω := by
    funext ω
    rfl
  have hYsum : H.coordinateIntegral B a j t = fun ω => ∑ k : Fin H.n, Y k ω := by
    funext ω
    rfl
  have hzero : ∀ k l, ∫ ω, X k ω * Y l ω ∂P = 0 := by
    intro k l
    simpa [X, Y] using H.coordinateTerm_cross_integral_eq_zero B a hij k l t
  calc
    ∫ ω, H.coordinateIntegral B a i t ω * H.coordinateIntegral B a j t ω ∂P =
        ∫ ω, ∑ k : Fin H.n, ∑ l : Fin H.n, X k ω * Y l ω ∂P := by
      congr 1
      funext ω
      rw [hXsum, hYsum]
      rw [Finset.sum_mul_sum]
    _ = ∑ k : Fin H.n, ∑ l : Fin H.n, ∫ ω, X k ω * Y l ω ∂P := by
      rw [integral_finsetSum Finset.univ (by intro k hk; exact hinner k)]
      congr 1
      ext k
      rw [integral_finsetSum Finset.univ (by intro l hl; exact hprod k l)]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      apply Finset.sum_eq_zero
      intro l hl
      exact hzero k l

/-- Each scalar coordinate integral is square-integrable. -/
theorem coordinateIntegral_memLp (H : BrownianSimpleMatrixIntegrand P F T d m)
    (B : StandardBrownianVector P F m) (a : Fin d) (i : Fin m) (t : NNReal) :
    MemLp (H.coordinateIntegral B a i t) 2 P := by
  change MemLp ((H.scalarIntegrand a i).integral (B.coordinate_brownian i) t) 2 P
  exact (H.scalarIntegrand a i).integral_memLp (B.coordinate_brownian i) t

/-- Each output coordinate of the vector integral is square-integrable. -/
theorem integral_coordinate_memLp (B : StandardBrownianVector P F m)
    (H : BrownianSimpleMatrixIntegrand P F T d m) (a : Fin d) (t : NNReal) :
    MemLp (fun ω => H.integral B t ω a) 2 P := by
  change MemLp (fun ω => ∑ i : Fin m, H.coordinateIntegral B a i t ω) 2 P
  convert memLp_finsetSum' Finset.univ
    (by intro i hi; exact H.coordinateIntegral_memLp B a i t) using 1
  ext ω
  simp

/-- The isometry for one output coordinate: its energy is the sum of scalar energies over
the independent Brownian noise coordinates. -/
theorem integral_coordinate_isometry (B : StandardBrownianVector P F m)
    (H : BrownianSimpleMatrixIntegrand P F T d m) (a : Fin d) (t : NNReal) :
    ∫ ω, (H.integral B t ω a) ^ 2 ∂P =
      ∑ i : Fin m, ∑ k : Fin H.n,
        (∫ ω, (H.coefficient k ω a i) ^ 2 ∂P) *
          ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) := by
  classical
  let X : Fin m → Ω → ℝ := fun i => H.coordinateIntegral B a i t
  have hXmem : ∀ i, MemLp (X i) 2 P := by
    intro i
    simpa [X] using H.coordinateIntegral_memLp B a i t
  have hprod : ∀ i j, Integrable (X i * X j) P := by
    intro i j
    exact (hXmem i).integrable_mul (hXmem j)
  have hinner : ∀ i, Integrable (fun ω => ∑ j : Fin m, X i ω * X j ω) P := by
    intro i
    exact integrable_finsetSum Finset.univ (by intro j hj; exact hprod i j)
  have hcross : ∀ i j, i ≠ j → ∫ ω, X i ω * X j ω ∂P = 0 := by
    intro i j hij
    simpa [X] using H.coordinateIntegral_cross_integral_eq_zero B a hij t
  have hdiag (i : Fin m) : ∫ ω, (X i ω) ^ 2 ∂P =
      ∑ k : Fin H.n, (∫ ω, (H.coefficient k ω a i) ^ 2 ∂P) *
        ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) := by
    change ∫ ω, ((H.scalarIntegrand a i).integral
      (B.coordinate_brownian i) t ω) ^ 2 ∂P = _
    exact (H.scalarIntegrand a i).integral_isometry (B.coordinate_brownian i) t
  calc
    ∫ ω, (H.integral B t ω a) ^ 2 ∂P =
        ∫ ω, ∑ i : Fin m, ∑ j : Fin m, X i ω * X j ω ∂P := by
      congr 1
      funext ω
      change (∑ i : Fin m, X i ω) ^ 2 = _
      rw [pow_two, Finset.sum_mul_sum]
    _ = ∑ i : Fin m, ∑ j : Fin m, ∫ ω, X i ω * X j ω ∂P := by
      rw [integral_finsetSum Finset.univ (by intro i hi; exact hinner i)]
      congr 1
      ext i
      rw [integral_finsetSum Finset.univ (by intro j hj; exact hprod i j)]
    _ = ∑ i : Fin m, ∫ ω, (X i ω) ^ 2 ∂P := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp [pow_two]
      · intro j hj hji
        exact hcross i j hji.symm
    _ = ∑ i : Fin m, ∑ k : Fin H.n,
        (∫ ω, (H.coefficient k ω a i) ^ 2 ∂P) *
          ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hdiag i

/-- The conventional squared Frobenius norm of a finite matrix. -/
def frobeniusSq (A : Fin d → Fin m → ℝ) : ℝ :=
  ∑ a : Fin d, ∑ i : Fin m, (A a i) ^ 2

/-- View an output coordinate vector with its Euclidean (`L²`) norm. -/
def toEuclidean (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 x

/-- View a coefficient matrix as a Euclidean vector indexed by output/noise pairs; its norm
is the Frobenius norm. -/
def toFrobenius (A : Fin d → Fin m → ℝ) : EuclideanSpace ℝ (Fin d × Fin m) :=
  WithLp.toLp 2 (fun p : Fin d × Fin m => A p.1 p.2)

/-- The coordinate formula for the squared Frobenius norm agrees with the Euclidean norm on
the flattened matrix. -/
theorem frobeniusSq_eq_norm_sq (A : Fin d → Fin m → ℝ) :
    frobeniusSq A = ‖toFrobenius A‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [frobeniusSq, toFrobenius, Fintype.sum_prod_type]

/-- Euclidean-output/Frobenius-input isometry for the finite vector-valued simple integral. -/
theorem integral_euclidean_frobeniusSq_isometry (B : StandardBrownianVector P F m)
    (H : BrownianSimpleMatrixIntegrand P F T d m) (t : NNReal) :
    ∫ ω, ‖toEuclidean (H.integral B t ω)‖ ^ 2 ∂P =
      ∑ k : Fin H.n, (∫ ω, frobeniusSq (H.coefficient k ω) ∂P) *
        ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) := by
  classical
  have hrowSq : ∀ a : Fin d,
      Integrable (fun ω => (H.integral B t ω a) ^ 2) P := by
    intro a
    exact (H.integral_coordinate_memLp B a t).integrable_sq
  have hcoeffSq : ∀ k : Fin H.n, ∀ a : Fin d, ∀ i : Fin m,
      Integrable (fun ω => (H.coefficient k ω a i) ^ 2) P := by
    intro k a i
    exact (H.coefficient_memLp k a i).integrable_sq
  have hcoeffRowSum : ∀ k : Fin H.n, ∀ a : Fin d,
      Integrable (fun ω => ∑ i : Fin m, (H.coefficient k ω a i) ^ 2) P := by
    intro k a
    exact integrable_finsetSum Finset.univ (by intro i hi; exact hcoeffSq k a i)
  have hcoeffSum (k : Fin H.n) :
      ∫ ω, frobeniusSq (H.coefficient k ω) ∂P =
        ∑ a : Fin d, ∑ i : Fin m, ∫ ω, (H.coefficient k ω a i) ^ 2 ∂P := by
    simp only [frobeniusSq]
    rw [integral_finsetSum Finset.univ (by intro a ha; exact hcoeffRowSum k a)]
    congr 1
    ext a
    rw [integral_finsetSum Finset.univ (by intro i hi; exact hcoeffSq k a i)]
  have hfactor (k : Fin H.n) :
      ∑ a : Fin d, ∑ i : Fin m,
          (∫ ω, (H.coefficient k ω a i) ^ 2 ∂P) *
            ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) =
        (∑ a : Fin d, ∑ i : Fin m, ∫ ω, (H.coefficient k ω a i) ^ 2 ∂P) *
          ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) := by
    calc
      ∑ a : Fin d, ∑ i : Fin m,
          (∫ ω, (H.coefficient k ω a i) ^ 2 ∂P) *
            ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) =
          ∑ a : Fin d, (∑ i : Fin m, ∫ ω, (H.coefficient k ω a i) ^ 2 ∂P) *
            ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact (Finset.sum_mul Finset.univ
          (fun i : Fin m => ∫ ω, (H.coefficient k ω a i) ^ 2 ∂P)
          ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ)).symm
      _ = (∑ a : Fin d, ∑ i : Fin m, ∫ ω, (H.coefficient k ω a i) ^ 2 ∂P) *
          ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) := by
        exact (Finset.sum_mul Finset.univ
          (fun a : Fin d => ∑ i : Fin m, ∫ ω, (H.coefficient k ω a i) ^ 2 ∂P)
          ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ)).symm
  calc
    ∫ ω, ‖toEuclidean (H.integral B t ω)‖ ^ 2 ∂P =
        ∫ ω, ∑ a : Fin d, (H.integral B t ω a) ^ 2 ∂P := by
      congr 1
      funext ω
      change ‖WithLp.toLp 2 (H.integral B t ω)‖ ^ 2 = _
      rw [EuclideanSpace.real_norm_sq_eq]
    _ = ∑ a : Fin d, ∫ ω, (H.integral B t ω a) ^ 2 ∂P := by
      rw [integral_finsetSum Finset.univ (by intro a ha; exact hrowSq a)]
    _ = ∑ a : Fin d, ∑ i : Fin m, ∑ k : Fin H.n,
        (∫ ω, (H.coefficient k ω a i) ^ 2 ∂P) *
          ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) := by
      apply Finset.sum_congr rfl
      intro a ha
      exact H.integral_coordinate_isometry B a t
    _ = ∑ k : Fin H.n, ∑ a : Fin d, ∑ i : Fin m,
        (∫ ω, (H.coefficient k ω a i) ^ 2 ∂P) *
          ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) := by
      calc
        ∑ a : Fin d, ∑ i : Fin m, ∑ k : Fin H.n,
            (∫ ω, (H.coefficient k ω a i) ^ 2 ∂P) *
              ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) =
            ∑ a : Fin d, ∑ k : Fin H.n, ∑ i : Fin m,
              (∫ ω, (H.coefficient k ω a i) ^ 2 ∂P) *
                ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) := by
          apply Finset.sum_congr rfl
          intro a ha
          exact Finset.sum_comm
        _ = ∑ k : Fin H.n, ∑ a : Fin d, ∑ i : Fin m,
              (∫ ω, (H.coefficient k ω a i) ^ 2 ∂P) *
                ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) := by
          exact Finset.sum_comm
    _ = ∑ k : Fin H.n,
        (∑ a : Fin d, ∑ i : Fin m, ∫ ω, (H.coefficient k ω a i) ^ 2 ∂P) *
          ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hfactor k
    _ = ∑ k : Fin H.n, (∫ ω, frobeniusSq (H.coefficient k ω) ∂P) *
          ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← hcoeffSum k]

/-- The finite vector isometry in conventional Euclidean and Frobenius norms. -/
theorem integral_euclidean_frobenius_isometry (B : StandardBrownianVector P F m)
    (H : BrownianSimpleMatrixIntegrand P F T d m) (t : NNReal) :
    ∫ ω, ‖toEuclidean (H.integral B t ω)‖ ^ 2 ∂P =
      ∑ k : Fin H.n, (∫ ω, ‖toFrobenius (H.coefficient k ω)‖ ^ 2 ∂P) *
        ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) := by
  simpa only [← frobeniusSq_eq_norm_sq] using
    H.integral_euclidean_frobeniusSq_isometry B t

/-- Each output coordinate of the vector simple integral has continuous sample paths. -/
theorem integral_coordinate_continuous (B : StandardBrownianVector P F m)
    (H : BrownianSimpleMatrixIntegrand P F T d m) (a : Fin d) :
    ∀ ω, Continuous (fun t => H.integral B t ω a) := by
  intro ω
  change Continuous (fun t => ∑ i : Fin m, H.coordinateIntegral B a i t ω)
  apply continuous_finsetSum Finset.univ
  intro i hi
  change Continuous (fun t => (H.scalarIntegrand a i).integral (B.coordinate_brownian i) t ω)
  exact (H.scalarIntegrand a i).integral_continuous (B.coordinate_brownian i) ω

/-- The finite-dimensional vector simple integral has continuous sample paths. -/
theorem integral_continuous (B : StandardBrownianVector P F m)
    (H : BrownianSimpleMatrixIntegrand P F T d m) :
    ∀ ω, Continuous (fun t => H.integral B t ω) := by
  intro ω
  exact continuous_pi (fun a => H.integral_coordinate_continuous B a ω)

/-- Every output coordinate is measurable with respect to the current filtration. -/
theorem integral_coordinate_measurable (B : StandardBrownianVector P F m)
    (H : BrownianSimpleMatrixIntegrand P F T d m) (a : Fin d) (t : NNReal) :
    Measurable[F t] (fun ω => H.integral B t ω a) := by
  change Measurable[F t] (fun ω => ∑ i : Fin m, H.coordinateIntegral B a i t ω)
  classical
  apply Finset.measurable_sum
  intro i hi
  change Measurable[F t] (fun ω => (H.scalarIntegrand a i).integral (B.coordinate_brownian i) t ω)
  exact (H.scalarIntegrand a i).integral_measurable (B.coordinate_brownian i) t

/-- The vector simple integral is adapted to the common filtration. -/
theorem integral_measurable (B : StandardBrownianVector P F m)
    (H : BrownianSimpleMatrixIntegrand P F T d m) (t : NNReal) :
    Measurable[F t] (fun ω => H.integral B t ω) := by
  exact (@measurable_pi_iff Ω (Fin d) (fun _ : Fin d => ℝ) (F t)
    (fun _ : Fin d => (inferInstance : MeasurableSpace ℝ))
    (fun ω => H.integral B t ω)).2 (fun a => H.integral_coordinate_measurable B a t)

/-- The vector simple integral is strongly adapted to the common filtration. -/
theorem integral_stronglyAdapted (B : StandardBrownianVector P F m)
    (H : BrownianSimpleMatrixIntegrand P F T d m) :
    StronglyAdapted F (fun t ω => H.integral B t ω) := by
  intro t
  exact (H.integral_measurable B t).stronglyMeasurable

/-- The vector-valued simple integral is square-integrable, by its finitely many coordinates. -/
theorem integral_memLp (B : StandardBrownianVector P F m)
    (H : BrownianSimpleMatrixIntegrand P F T d m) (t : NNReal) :
    MemLp (fun ω => H.integral B t ω) 2 P := by
  rw [memLp_pi_iff]
  intro a
  exact H.integral_coordinate_memLp B a t

/-- For each output coordinate, summing the scalar coordinate martingales gives a martingale. -/
theorem integral_coordinate_martingale (B : StandardBrownianVector P F m)
    (H : BrownianSimpleMatrixIntegrand P F T d m) (a : Fin d) :
    Martingale (fun t ω => H.integral B t ω a) F P := by
  have hcomponent (i : Fin m) :
      Martingale (fun t ω => H.coordinateIntegral B a i t ω) F P := by
    change Martingale (fun t ω => (H.scalarIntegrand a i).integral
      (B.coordinate_brownian i) t ω) F P
    exact (H.scalarIntegrand a i).integral_martingale (B.coordinate_brownian i)
  have hsum : ∀ s : Finset (Fin m),
      (∀ i ∈ s, Martingale (fun t ω => H.coordinateIntegral B a i t ω) F P) →
      Martingale (fun t ω => ∑ i ∈ s, H.coordinateIntegral B a i t ω) F P := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro hs
        have hzero : (fun t ω => ∑ i ∈ (∅ : Finset (Fin m)),
            H.coordinateIntegral B a i t ω) = (0 : NNReal → Ω → ℝ) := by
          funext t ω
          simp
        rw [hzero]
        exact MeasureTheory.martingale_zero (E := ℝ) F P
    | @insert i s hi ih =>
        intro hs
        have hiM := hs i (Finset.mem_insert_self i s)
        have hsM : ∀ j ∈ s, Martingale (fun t ω => H.coordinateIntegral B a j t ω) F P :=
          fun j hj => hs j (Finset.mem_insert_of_mem hj)
        have hsumFun :
            (fun t ω => ∑ j ∈ insert i s, H.coordinateIntegral B a j t ω) =
              (fun t ω => H.coordinateIntegral B a i t ω +
                ∑ j ∈ s, H.coordinateIntegral B a j t ω) := by
          funext t ω
          simp [Finset.sum_insert, hi]
        rw [hsumFun]
        exact hiM.add (ih hsM)
  change Martingale (fun t ω => ∑ i : Fin m, H.coordinateIntegral B a i t ω) F P
  exact hsum Finset.univ (fun i hi => hcomponent i)

/-- The finite-dimensional vector simple integral is a martingale. The conditional-expectation
identity is checked after every continuous coordinate projection. -/
theorem integral_martingale (B : StandardBrownianVector P F m)
    (H : BrownianSimpleMatrixIntegrand P F T d m) :
    Martingale (fun t ω => H.integral B t ω) F P := by
  refine ⟨H.integral_stronglyAdapted B, ?_⟩
  intro s t hst
  have hint : Integrable (fun ω => H.integral B t ω) P :=
    (H.integral_memLp B t).integrable (by norm_num)
  have hcoordinate : ∀ a : Fin d,
      (fun ω => (P[fun ω => H.integral B t ω | F s] ω) a) =ᵐ[P]
        (fun ω => H.integral B s ω a) := by
    intro a
    let projection : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) a
    have hcomm := projection.comp_condExp_comm (m := F s) hint
    have hrow := H.integral_coordinate_martingale B a
    calc
      (fun ω => (P[fun ω => H.integral B t ω | F s] ω) a) =ᵐ[P]
          (fun ω => P[fun ω => H.integral B t ω a | F s] ω) := by
        simpa [projection, Function.comp_def] using hcomm
      _ =ᵐ[P] (fun ω => H.integral B s ω a) := hrow.2 s t hst
  have hevent : ∀ᵐ ω ∂P, ∀ a ∈ Finset.univ,
      (P[fun ω => H.integral B t ω | F s] ω) a = H.integral B s ω a :=
    (Finset.univ.eventually_all).2 (fun a ha => hcoordinate a)
  filter_upwards [hevent] with ω hω
  funext a
  exact hω a (Finset.mem_univ a)

end BrownianSimpleMatrixIntegrand

end ProbabilityStatistics.StochasticProcesses

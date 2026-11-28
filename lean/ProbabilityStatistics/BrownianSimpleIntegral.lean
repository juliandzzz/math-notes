module

public import ProbabilityStatistics.StochasticProcesses

@[expose]
public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory Topology

namespace ProbabilityStatistics.StochasticProcesses

/-- A scalar simple predictable integrand on a finite deterministic partition.
Each coefficient is square-integrable and measurable at the left endpoint of its interval. -/
structure BrownianSimpleIntegrand {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration NNReal mΩ) (T : NNReal) where
  n : ℕ
  time : Fin (n + 1) → NNReal
  time_zero : time 0 = 0
  time_end : time (Fin.last n) = T
  time_strictMono : StrictMono time
  coefficient : Fin n → Ω → ℝ
  coefficient_measurable : ∀ k, Measurable[F (time k.castSucc)] (coefficient k)
  coefficient_memLp : ∀ k, MemLp (coefficient k) 2 P

namespace BrownianSimpleIntegrand

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration NNReal mΩ} {T : NNReal}

/-- The step process associated to a finite partition and left-endpoint coefficients. -/
noncomputable def process (H : BrownianSimpleIntegrand P F T) : NNReal → Ω → ℝ := fun s ω =>
  ∑ k : Fin H.n,
    if H.time k.castSucc < s ∧ s ≤ H.time k.succ then H.coefficient k ω else 0

/-- Each coefficient step is measurable for the predictable σ-algebra. -/
theorem process_step_measurable (H : BrownianSimpleIntegrand P F T) (k : Fin H.n) :
    Measurable[F.predictable] (fun p : NNReal × Ω =>
      if H.time k.castSucc < p.1 ∧ p.1 ≤ H.time k.succ then H.coefficient k p.2 else 0) := by
  classical
  let a := H.time k.castSucc
  let b := H.time k.succ
  let c : Ω → ℝ := H.coefficient k
  have hc : Measurable[F a] c := by
    simpa [a, c] using H.coefficient_measurable k
  have hpre (r : ℝ) :
      (fun p : NNReal × Ω => if a < p.1 ∧ p.1 ≤ b then c p.2 else 0) ⁻¹' Set.Ioi r =
        (Set.Ioc a b ×ˢ (c ⁻¹' Set.Ioi r)) ∪
          (if (0 : ℝ) ∈ Set.Ioi r then (Set.Ioc a b ×ˢ Set.univ)ᶜ else ∅) := by
    ext ⟨t, ω⟩
    by_cases h : a < t ∧ t ≤ b
    · simp [h, Set.mem_Ioc]
    · simp [h, Set.mem_Ioc]
  rw [show (fun p : NNReal × Ω =>
      if H.time k.castSucc < p.1 ∧ p.1 ≤ H.time k.succ then H.coefficient k p.2 else 0) =
      (fun p => if a < p.1 ∧ p.1 ≤ b then c p.2 else 0) by rfl]
  rw [measurable_iff_comap_le, BorelSpace.measurable_eq (α := ℝ),
    borel_eq_generateFrom_Ioi, MeasurableSpace.comap_generateFrom]
  apply MeasurableSpace.generateFrom_le
  rintro s ⟨u, hu, rfl⟩
  rcases Set.mem_range.mp hu with ⟨r, rfl⟩
  rw [hpre]
  have hinterval : MeasurableSet[F.predictable] (Set.Ioc a b ×ˢ Set.univ) :=
    measurableSet_predictable_Ioc_prod a b MeasurableSet.univ
  have hcoeff : MeasurableSet[F.predictable] (Set.Ioc a b ×ˢ (c ⁻¹' Set.Ioi r)) :=
    measurableSet_predictable_Ioc_prod a b (hc measurableSet_Ioi)
  by_cases hz : (0 : ℝ) ∈ Set.Ioi r
  · simpa [hz] using hcoeff.union hinterval.compl
  · simpa [hz] using hcoeff.union (@MeasurableSet.empty (NNReal × Ω) F.predictable)

/-- The finite step process is measurable for the predictable σ-algebra. -/
theorem process_measurable (H : BrownianSimpleIntegrand P F T) :
    Measurable[F.predictable] (Function.uncurry H.process) := by
  classical
  unfold process
  apply Finset.measurable_sum
  intro k hk
  exact H.process_step_measurable k

/-- The finite step process is strongly predictable. -/
theorem process_isStronglyPredictable (H : BrownianSimpleIntegrand P F T) :
    IsStronglyPredictable F H.process :=
  H.process_measurable.stronglyMeasurable

/-- The truncated Brownian integral associated to a simple predictable integrand. -/
noncomputable def integral {W : NNReal → Ω → ℝ} (B : BrownianMotion P F W)
    (H : BrownianSimpleIntegrand P F T) (t : NNReal) (ω : Ω) : ℝ :=
  ∑ k : Fin H.n, ((H.coefficient k) ω) *
    ((W (min t (H.time k.succ)) ω) - (W (min t (H.time k.castSucc)) ω))

lemma left_lt_right (H : BrownianSimpleIntegrand P F T) (k : Fin H.n) :
    H.time k.castSucc < H.time k.succ :=
  H.time_strictMono Fin.castSucc_lt_succ

variable {W : NNReal → Ω → ℝ} (B : BrownianMotion P F W)

/-- One summand in a truncated simple Brownian integral. -/
noncomputable def term {W : NNReal → Ω → ℝ} (B : BrownianMotion P F W)
    (H : BrownianSimpleIntegrand P F T) (k : Fin H.n) (t : NNReal) : Ω → ℝ := fun ω =>
  H.coefficient k ω * (W (min t (H.time k.succ)) ω - W (min t (H.time k.castSucc)) ω)

/-- Each coefficient-times-increment summand is square-integrable. -/
theorem term_memLp (H : BrownianSimpleIntegrand P F T) (k : Fin H.n) (t : NNReal) :
    MemLp (H.term B k t) 2 P := by
  classical
  let a := H.time k.castSucc
  let b := H.time k.succ
  by_cases hat : a ≤ t
  · have hab : a < b := by dsimp [a, b]; exact H.left_lt_right k
    have hau : a ≤ min t b := le_min hat hab.le
    have hleft : min t a = a := min_eq_right hat
    by_cases heq : a = min t b
    · change MemLp (fun ω => H.coefficient k ω *
        (W (min t b) ω - W (min t a) ω)) 2 P
      simp [hleft, heq.symm]
    · have hlt : a < min t b := lt_of_le_of_ne hau heq
      let Δ : Ω → ℝ := fun ω => W (min t b) ω - W a ω
      have hΔ : MemLp Δ 2 P := by
        simpa [Δ] using (B.increment_law a (min t b) hlt).memLp
          (ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num))
      have hcoeff : Measurable[mΩ] (H.coefficient k) :=
        (H.coefficient_measurable k).mono (F.le a) (by rfl)
      have hind : H.coefficient k ⟂ᵢ[P] Δ := by
        rw [ProbabilityTheory.IndepFun_iff]
        have hbase := B.independent_increment a (min t b) hlt
        rw [ProbabilityTheory.Indep_iff] at hbase
        intro s₁ s₂ hs₁ hs₂
        rcases MeasurableSpace.measurableSet_comap.mp hs₁ with ⟨s, hs, rfl⟩
        exact hbase _ _ ((H.coefficient_measurable k) hs) hs₂
      have hcoeffSq : Integrable (fun ω => (H.coefficient k ω) ^ 2) P :=
        (H.coefficient_memLp k).integrable_sq
      have hΔSq : Integrable (fun ω => (Δ ω) ^ 2) P := hΔ.integrable_sq
      have hindSq : (fun ω => (H.coefficient k ω) ^ 2) ⟂ᵢ[P] (fun ω => (Δ ω) ^ 2) :=
        by
          have hpow : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
          simpa [Function.comp_def] using hind.comp hpow hpow
      have hprod : Integrable (fun ω => (H.coefficient k ω) ^ 2 * (Δ ω) ^ 2) P :=
        hindSq.integrable_mul hcoeffSq hΔSq
      have hsm : AEStronglyMeasurable (fun ω => H.coefficient k ω * Δ ω) P :=
        hcoeff.aestronglyMeasurable.mul hΔ.aestronglyMeasurable
      have hmem : MemLp (fun ω => H.coefficient k ω * Δ ω) 2 P :=
        (memLp_two_iff_integrable_sq hsm).2 (by
          convert hprod using 1 <;> ext ω <;> ring)
      change MemLp (fun ω => H.coefficient k ω *
        (W (min t (H.time k.succ)) ω - W (min t (H.time k.castSucc)) ω)) 2 P
      simpa [a, b, hleft] using hmem
  · have ht : t < a := lt_of_not_ge hat
    have htb : t < b := ht.trans (by dsimp [a, b]; exact H.left_lt_right k)
    change MemLp (fun ω => H.coefficient k ω *
      (W (min t b) ω - W (min t a) ω)) 2 P
    rw [min_eq_left (le_of_lt htb), min_eq_left (le_of_lt ht)]
    simp

/-- The simple integral is square-integrable at every time. -/
theorem integral_memLp (H : BrownianSimpleIntegrand P F T) (t : NNReal) :
    MemLp (fun ω => H.integral B t ω) 2 P := by
  change MemLp (fun ω => ∑ k : Fin H.n, H.term B k t ω) 2 P
  convert memLp_finsetSum' Finset.univ (by intro k hk; exact H.term_memLp B k t) using 1
  ext ω
  simp
/-- Every sample path of the simple integral is continuous. -/
theorem integral_continuous (H : BrownianSimpleIntegrand P F T) :
    ∀ ω, Continuous (fun t => H.integral B t ω) := by
  intro ω
  unfold integral
  have hW := B.continuous_paths ω
  fun_prop

/-- At every time, the simple integral is measurable with respect to the current σ-algebra. -/
theorem integral_measurable (H : BrownianSimpleIntegrand P F T) (t : NNReal) :
    Measurable[F t] (fun ω => H.integral B t ω) := by
  classical
  unfold integral
  apply Finset.measurable_sum
  intro k hk
  by_cases h : H.time k.castSucc ≤ t
  · have hcoeff : Measurable[F t] (H.coefficient k) :=
      (H.coefficient_measurable k).mono (F.mono h) (by rfl)
    have hleft : min t (H.time k.castSucc) = H.time k.castSucc := min_eq_right h
    have hWright : Measurable[F t] (W (min t (H.time k.succ))) :=
      (B.adapted (min t (H.time k.succ))).mono (F.mono (min_le_left _ _)) (by rfl)
    have hWleft : Measurable[F t] (W (H.time k.castSucc)) :=
      (B.adapted (H.time k.castSucc)).mono (F.mono h) (by rfl)
    rw [hleft]
    exact hcoeff.mul (hWright.sub hWleft)
  · have htleft : t < H.time k.castSucc := lt_of_not_ge h
    have htright : t < H.time k.succ := lt_trans htleft (H.left_lt_right k)
    rw [min_eq_left (le_of_lt htright), min_eq_left (le_of_lt htleft)]
    simp

/-- A truncated summand is measurable with respect to the current filtration. -/
theorem term_measurable (H : BrownianSimpleIntegrand P F T) (k : Fin H.n) (t : NNReal) :
    Measurable[F t] (H.term B k t) := by
  classical
  by_cases h : H.time k.castSucc ≤ t
  · have hcoeff : Measurable[F t] (H.coefficient k) :=
      (H.coefficient_measurable k).mono (F.mono h) (by rfl)
    have hleft : min t (H.time k.castSucc) = H.time k.castSucc := min_eq_right h
    have hWright : Measurable[F t] (W (min t (H.time k.succ))) :=
      (B.adapted (min t (H.time k.succ))).mono (F.mono (min_le_left _ _)) (by rfl)
    have hWleft : Measurable[F t] (W (H.time k.castSucc)) :=
      (B.adapted (H.time k.castSucc)).mono (F.mono h) (by rfl)
    unfold term
    rw [hleft]
    exact hcoeff.mul (hWright.sub hWleft)
  · have htleft : t < H.time k.castSucc := lt_of_not_ge h
    have htright : t < H.time k.succ := lt_trans htleft (H.left_lt_right k)
    unfold term
    rw [min_eq_left (le_of_lt htright), min_eq_left (le_of_lt htleft)]
    simp

/-- The simple integral is strongly adapted to the filtration. -/
theorem integral_stronglyAdapted (H : BrownianSimpleIntegrand P F T) :
    StronglyAdapted F (fun t ω => H.integral B t ω) := by
  intro t
  exact (H.integral_measurable B t).stronglyMeasurable
end BrownianSimpleIntegrand

namespace BrownianMotion

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : NNReal → MeasurableSpace Ω} {W : NNReal → Ω → ℝ}

/-- Brownian increments have finite second moment. -/
theorem increment_memLp_two (B : BrownianMotion P F W) {s t : NNReal} (hst : s < t) :
    MemLp (fun ω => W t ω - W s ω) 2 P := by
  exact (B.increment_law s t hst).memLp
    (ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num))

/-- The second moment of a Brownian increment is its elapsed time. -/
theorem increment_integral_sq (B : BrownianMotion P F W) {s t : NNReal} (hst : s < t) :
    ∫ ω, (W t ω - W s ω) ^ 2 ∂P = ((t - s : NNReal) : ℝ) := by
  let μ := ProbabilityTheory.gaussianReal 0 (t - s)
  have hvar : Var[id; μ] = ((t - s : NNReal) : ℝ) := by
    dsimp [μ]
    exact ProbabilityTheory.variance_id_gaussianReal
  have hsq : Var[id; μ] = ∫ x, x ^ 2 ∂μ := by
    have h := variance_eq_integral (X := id) (μ := μ) measurable_id'.aemeasurable
    dsimp [μ] at h ⊢
    rw [ProbabilityTheory.integral_id_gaussianReal] at h
    simpa using h
  calc
    ∫ ω, (W t ω - W s ω) ^ 2 ∂P = ∫ x, x ^ 2 ∂μ := by
      dsimp [μ]
      simpa only [Function.comp_apply] using
        (B.increment_law s t hst).integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
    _ = ((t - s : NNReal) : ℝ) := hsq.symm.trans hvar

/-- A Brownian increment has zero mean. -/
theorem increment_integral (B : BrownianMotion P F W) {s t : NNReal} (hst : s < t) :
    ∫ ω, W t ω - W s ω ∂P = 0 := by
  simpa [ProbabilityTheory.integral_id_gaussianReal] using
    (B.increment_law s t hst).integral_eq

set_option maxHeartbeats 300000
/-- The conditional expectation of a future Brownian increment at its left endpoint is zero. -/
theorem condExp_increment_eq_zero (B : BrownianMotion P F W) {s t : NNReal} (hst : s < t) :
    P[fun ω => W t ω - W s ω | F s] =ᵐ[P] (fun _ => 0) := by
  let X : Ω → ℝ := fun ω => W t ω - W s ω
  have hX : Measurable[MeasurableSpace.comap X inferInstance] X :=
    Measurable.of_comap_le le_rfl
  have hXt : Measurable[mΩ] (W t) :=
    (B.adapted t).mono (B.filtration_le t) (by rfl)
  have hXs : Measurable[mΩ] (W s) :=
    (B.adapted s).mono (B.filtration_le s) (by rfl)
  have hXAmbient : Measurable[mΩ] X := by
    dsimp [X]
    exact hXt.sub hXs
  have hcond : P[X | F s] =ᵐ[P] fun _ => P[X] := by
    exact MeasureTheory.condExp_indep_eq
      (m₁ := MeasurableSpace.comap X inferInstance) (m₂ := F s) (m := mΩ)
      (μ := P) (f := X) hXAmbient.comap_le (B.filtration_le s) hX.stronglyMeasurable
      (B.independent_increment s t hst).symm
  have hmean : ∫ ω, X ω ∂P = 0 := by
    simpa [X] using B.increment_integral hst
  simpa [X, hmean] using hcond

end BrownianMotion

namespace BrownianSimpleIntegrand

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration NNReal mΩ} {T : NNReal} {W : NNReal → Ω → ℝ}
  (B : BrownianMotion P F W)

/-- The second moment of one simple-integral summand is the coefficient second moment times
the length of its truncated partition interval. -/
theorem term_integral_sq (H : BrownianSimpleIntegrand P F T) (k : Fin H.n) (t : NNReal) :
    ∫ ω, (H.term B k t ω) ^ 2 ∂P =
      (∫ ω, (H.coefficient k ω) ^ 2 ∂P) *
        ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) := by
  classical
  let a := H.time k.castSucc
  let b := H.time k.succ
  by_cases hat : a ≤ t
  · have hab : a < b := by dsimp [a, b]; exact H.left_lt_right k
    have hau : a ≤ min t b := le_min hat hab.le
    have hleft : min t a = a := min_eq_right hat
    by_cases heq : a = min t b
    · change ∫ ω, (H.coefficient k ω * (W (min t b) ω - W (min t a) ω)) ^ 2 ∂P =
        (∫ ω, (H.coefficient k ω) ^ 2 ∂P) * ((min t b - min t a : NNReal) : ℝ)
      simp [hleft, heq.symm]
    · have hlt : a < min t b := lt_of_le_of_ne hau heq
      let Δ : Ω → ℝ := fun ω => W (min t b) ω - W a ω
      have hΔ : MemLp Δ 2 P := by
        simpa [Δ] using (B.increment_law a (min t b) hlt).memLp
          (ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num))
      have hcoeff : Measurable[mΩ] (H.coefficient k) :=
        (H.coefficient_measurable k).mono (F.le a) (by rfl)
      have hind : H.coefficient k ⟂ᵢ[P] Δ := by
        rw [ProbabilityTheory.IndepFun_iff]
        have hbase := B.independent_increment a (min t b) hlt
        rw [ProbabilityTheory.Indep_iff] at hbase
        intro s₁ s₂ hs₁ hs₂
        rcases MeasurableSpace.measurableSet_comap.mp hs₁ with ⟨s, hs, rfl⟩
        exact hbase _ _ ((H.coefficient_measurable k) hs) hs₂
      have hcoeffSq : Integrable (fun ω => (H.coefficient k ω) ^ 2) P :=
        (H.coefficient_memLp k).integrable_sq
      have hΔSq : Integrable (fun ω => (Δ ω) ^ 2) P := hΔ.integrable_sq
      have hindSq : (fun ω => (H.coefficient k ω) ^ 2) ⟂ᵢ[P] (fun ω => (Δ ω) ^ 2) := by
        have hpow : Measurable (fun x : ℝ => x ^ 2) := by fun_prop
        simpa [Function.comp_def] using hind.comp hpow hpow
      have hfactor := hindSq.integral_fun_mul_eq_mul_integral
        hcoeffSq.aestronglyMeasurable hΔSq.aestronglyMeasurable
      have hmoment : ∫ ω, (Δ ω) ^ 2 ∂P = ((min t b - a : NNReal) : ℝ) := by
        simpa [Δ] using B.increment_integral_sq hlt
      calc
        ∫ ω, (H.term B k t ω) ^ 2 ∂P =
            ∫ ω, (H.coefficient k ω) ^ 2 * (Δ ω) ^ 2 ∂P := by
          congr 1
          funext ω
          simp [term, Δ, a, b, hleft]
          ring
        _ = (∫ ω, (H.coefficient k ω) ^ 2 ∂P) * (∫ ω, (Δ ω) ^ 2 ∂P) := hfactor
        _ = (∫ ω, (H.coefficient k ω) ^ 2 ∂P) * ((min t b - a : NNReal) : ℝ) := by
          rw [hmoment]
        _ = (∫ ω, (H.coefficient k ω) ^ 2 ∂P) *
            ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) := by
          simp [a, b, hleft]
  · have ht : t < a := lt_of_not_ge hat
    have htb : t < b := ht.trans (by dsimp [a, b]; exact H.left_lt_right k)
    change ∫ ω, (H.coefficient k ω * (W (min t b) ω - W (min t a) ω)) ^ 2 ∂P =
      (∫ ω, (H.coefficient k ω) ^ 2 ∂P) * ((min t b - min t a : NNReal) : ℝ)
    rw [min_eq_left (le_of_lt htb), min_eq_left (le_of_lt ht)]
    simp

/-- A square-integrable left-endpoint coefficient times a future Brownian increment has zero
conditional expectation at any later time. -/
theorem coefficient_increment_condExp_eq_zero (H : BrownianSimpleIntegrand P F T)
    (B : BrownianMotion P F W) (k : Fin H.n) {c d : NNReal}
    (hac : H.time k.castSucc ≤ c) (hcd : c < d) :
    P[fun ω => H.coefficient k ω * (W d ω - W c ω) | F c] =ᵐ[P] 0 := by
  let Δ : Ω → ℝ := fun ω => W d ω - W c ω
  have hΔ : MemLp Δ 2 P := by
    simpa [Δ] using BrownianMotion.increment_memLp_two B hcd
  have hΔint : Integrable Δ P := hΔ.integrable (by norm_num)
  have hprod : Integrable (fun ω => H.coefficient k ω * Δ ω) P :=
    (H.coefficient_memLp k).integrable_mul hΔ
  have hcoeff : StronglyMeasurable[F c] (H.coefficient k) :=
    ((H.coefficient_measurable k).mono (F.mono hac) (by rfl)).stronglyMeasurable
  have hpull := MeasureTheory.condExp_mul_of_stronglyMeasurable_left hcoeff hprod hΔint
  have hpull' : P[fun ω => H.coefficient k ω * (W d ω - W c ω) | F c] =ᵐ[P]
      fun ω => H.coefficient k ω * P[fun ω => W d ω - W c ω | F c] ω := by
    convert hpull using 1 <;> ext ω <;> rfl
  have hδ := BrownianMotion.condExp_increment_eq_zero B hcd
  filter_upwards [hpull', hδ] with ω hmul hδω
  rw [hmul, hδω]
  simp


/-- Each truncated summand is a martingale. -/
theorem term_condExp_eq (H : BrownianSimpleIntegrand P F T) (k : Fin H.n)
    {s t : NNReal} (hst : s ≤ t) :
    P[H.term B k t | F s] =ᵐ[P] H.term B k s := by
  classical
  let a := H.time k.castSucc
  let b := H.time k.succ
  have hab : a < b := by dsimp [a, b]; exact H.left_lt_right k
  by_cases heq : s = t
  · subst t
    exact (MeasureTheory.condExp_of_stronglyMeasurable (F.le s)
      (H.term_measurable B k s).stronglyMeasurable
      ((H.term_memLp B k s).integrable (by norm_num))).eventuallyEq
  · have hst' : s < t := lt_of_le_of_ne hst heq
    have htermSsm : StronglyMeasurable[F s] (H.term B k s) :=
      (H.term_measurable B k s).stronglyMeasurable
    have htermSint : Integrable (H.term B k s) P :=
      (H.term_memLp B k s).integrable (by norm_num)
    have htermSce : P[H.term B k s | F s] =ᵐ[P] H.term B k s :=
      (MeasureTheory.condExp_of_stronglyMeasurable (F.le s) htermSsm htermSint).eventuallyEq
    by_cases hta : t ≤ a
    · have hsa : s ≤ a := hst'.le.trans hta
      have htb : t ≤ b := hta.trans hab.le
      have hsb : s ≤ b := hsa.trans hab.le
      have htermT : H.term B k t = 0 := by
        ext ω
        unfold term
        rw [min_eq_left (by simpa [b] using htb), min_eq_left (by simpa [a] using hta)]
        simp
      have htermS : H.term B k s = 0 := by
        ext ω
        unfold term
        rw [min_eq_left (by simpa [b] using hsb), min_eq_left (by simpa [a] using hsa)]
        simp
      rw [htermT, htermS]
      simp
    · have hat : a < t := lt_of_not_ge hta
      by_cases hbs : b ≤ s
      · have hbt : b ≤ t := hbs.trans hst'.le
        have has : a ≤ s := hab.le.trans hbs
        have hatle : a ≤ t := hab.le.trans hbt
        have htermEq : H.term B k t = H.term B k s := by
          ext ω
          unfold term
          rw [min_eq_right (by simpa [b] using hbt), min_eq_right (by simpa [a] using hatle),
            min_eq_right (by simpa [b] using hbs), min_eq_right (by simpa [a] using has)]
        rw [htermEq]
        exact htermSce
      · have hsb : s < b := lt_of_not_ge hbs
        by_cases has : a ≤ s
        · let d := min t b
          have hsd : s < d := lt_min hst' hsb
          have hleftS : min s a = a := min_eq_right has
          have hleftT : min t a = a := min_eq_right hat.le
          have hrightS : min s b = s := min_eq_left hsb.le
          let R : Ω → ℝ := fun ω => H.coefficient k ω * (W d ω - W s ω)
          have hdecomp : H.term B k t = H.term B k s + R := by
            ext ω
            simp [term, R, d, a, b, hleftS, hleftT, hrightS]
            ring
          have hΔ : MemLp (fun ω => W d ω - W s ω) 2 P := by
            exact B.increment_memLp_two hsd
          have hRint : Integrable R P := by
            change Integrable (H.coefficient k * (fun ω => W d ω - W s ω)) P
            exact (H.coefficient_memLp k).integrable_mul hΔ
          have hac : H.time k.castSucc ≤ s := by simpa [a] using has
          have hRce := H.coefficient_increment_condExp_eq_zero B k hac hsd
          calc
            P[H.term B k t | F s] =ᵐ[P] P[H.term B k s + R | F s] := by rw [hdecomp]
            _ =ᵐ[P] P[H.term B k s | F s] + P[R | F s] :=
              MeasureTheory.condExp_add htermSint hRint (F s)
            _ =ᵐ[P] H.term B k s := by
              filter_upwards [htermSce, hRce] with ω hS hR
              change P[H.term B k s | F s] ω + P[R | F s] ω = H.term B k s ω
              rw [hS, hR]
              simp
        · have hsa : s < a := lt_of_not_ge has
          let d := min t b
          have had : a < d := lt_min hat hab
          let R : Ω → ℝ := fun ω => H.coefficient k ω * (W d ω - W a ω)
          have htermT : H.term B k t = R := by
            ext ω
            simp [term, R, d, a, b, min_eq_right hat.le]
          have htermS : H.term B k s = 0 := by
            ext ω
            unfold term
            rw [min_eq_left (by simpa [b] using le_of_lt (hsa.trans hab)),
              min_eq_left (by simpa [a] using le_of_lt hsa)]
            simp
          have hΔ : MemLp (fun ω => W d ω - W a ω) 2 P :=
            B.increment_memLp_two had
          have hRint : Integrable R P := by
            change Integrable (H.coefficient k * (fun ω => W d ω - W a ω)) P
            exact (H.coefficient_memLp k).integrable_mul hΔ
          have hac : H.time k.castSucc ≤ a := by simp [a]
          have hRceA := H.coefficient_increment_condExp_eq_zero B k hac had
          have htower := MeasureTheory.condExp_condExp_of_le (f := R)
            (μ := P) (m₁ := F s) (m₂ := F a) (m₀ := mΩ) (F.mono hsa.le) (F.le a)
          have hRceS : P[R | F s] =ᵐ[P] 0 := by
            calc
              P[R | F s] =ᵐ[P] P[P[R | F a] | F s] := htower.symm
              _ =ᵐ[P] P[(0 : Ω → ℝ) | F s] := MeasureTheory.condExp_congr_ae hRceA
              _ =ᵐ[P] 0 := by simp
          rw [htermT, htermS]
          exact hRceS

/-- The finite simple Brownian integral is a square-integrable martingale. -/
theorem integral_martingale (H : BrownianSimpleIntegrand P F T) :
    Martingale (fun t ω => H.integral B t ω) F P := by
  refine ⟨H.integral_stronglyAdapted B, ?_⟩
  intro s t hst
  have hIntegralEq : H.integral B t = ∑ k : Fin H.n, H.term B k t := by
    ext ω
    simp [integral, term]
  have hsumCE : P[∑ k : Fin H.n, H.term B k t | F s] =ᵐ[P]
      ∑ k : Fin H.n, P[H.term B k t | F s] :=
    MeasureTheory.condExp_finsetSum
      (s := Finset.univ) (f := fun k : Fin H.n => H.term B k t)
      (fun k hk => (H.term_memLp B k t).integrable (by norm_num)) (F s)
  have hce : P[H.integral B t | F s] =ᵐ[P]
      fun ω => ∑ k : Fin H.n, P[H.term B k t | F s] ω := by
    calc
      P[H.integral B t | F s] =ᵐ[P] P[∑ k : Fin H.n, H.term B k t | F s] :=
        MeasureTheory.condExp_congr_ae hIntegralEq.eventuallyEq
      _ =ᵐ[P] fun ω => ∑ k : Fin H.n, P[H.term B k t | F s] ω := by
        convert hsumCE using 1
        ext ω
        simp
  have hevent : ∀ᵐ ω ∂P, ∀ k ∈ Finset.univ,
      P[H.term B k t | F s] ω = H.term B k s ω :=
    (Finset.univ.eventually_all).2 (fun k hk => H.term_condExp_eq B k hst)
  have hsum : (fun ω => ∑ k : Fin H.n, P[H.term B k t | F s] ω) =ᵐ[P]
      fun ω => ∑ k : Fin H.n, H.term B k s ω := by
    filter_upwards [hevent] with ω hω
    exact Finset.sum_congr rfl (fun k hk => hω k hk)
  calc
    P[H.integral B t | F s] =ᵐ[P]
        fun ω => ∑ k : Fin H.n, P[H.term B k t | F s] ω := hce
    _ =ᵐ[P] fun ω => ∑ k : Fin H.n, H.term B k s ω := hsum
    _ =ᵐ[P] H.integral B s := by
      have hEq : (fun ω => ∑ k : Fin H.n, H.term B k s ω) = H.integral B s := by
        funext ω
        rfl
      exact hEq.eventuallyEq


/-- A summand from an earlier partition interval is measurable at any later left endpoint. -/
theorem term_measurable_of_lt (H : BrownianSimpleIntegrand P F T)
    {i j : Fin H.n} (hij : i < j) (t : NNReal) :
    Measurable[F (H.time j.castSucc)] (H.term B i t) := by
  have hi_succ : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hij
  have hi_cast : i.castSucc ≤ j.castSucc :=
    (le_of_lt Fin.castSucc_lt_succ).trans hi_succ
  have htime_succ : H.time i.succ ≤ H.time j.castSucc :=
    H.time_strictMono.monotone hi_succ
  have htime_cast : H.time i.castSucc ≤ H.time j.castSucc :=
    H.time_strictMono.monotone hi_cast
  have hcoeff : Measurable[F (H.time j.castSucc)] (H.coefficient i) :=
    (H.coefficient_measurable i).mono (F.mono htime_cast) (by rfl)
  have hWright : Measurable[F (H.time j.castSucc)] (W (min t (H.time i.succ))) :=
    (B.adapted (min t (H.time i.succ))).mono
      (F.mono ((min_le_right t (H.time i.succ)).trans htime_succ)) (by rfl)
  have hWleft : Measurable[F (H.time j.castSucc)] (W (min t (H.time i.castSucc))) :=
    (B.adapted (min t (H.time i.castSucc))).mono
      (F.mono ((min_le_right t (H.time i.castSucc)).trans htime_cast)) (by rfl)
  unfold term
  exact hcoeff.mul (hWright.sub hWleft)

/-- Distinct summands are orthogonal in `L²`. -/
theorem term_mul_integral_eq_zero (H : BrownianSimpleIntegrand P F T)
    {i j : Fin H.n} (hij : i < j) (t : NNReal) :
    ∫ ω, H.term B i t ω * H.term B j t ω ∂P = 0 := by
  classical
  let a := H.time j.castSucc
  let b := H.time j.succ
  by_cases hat : a ≤ t
  · have hab : a < b := by dsimp [a, b]; exact H.left_lt_right j
    have hau : a ≤ min t b := le_min hat hab.le
    have hleft : min t a = a := min_eq_right hat
    by_cases heq : a = min t b
    · change ∫ ω, H.term B i t ω *
        (H.coefficient j ω * (W (min t b) ω - W (min t a) ω)) ∂P = 0
      simp [hleft, heq.symm]
    · have hlt : a < min t b := lt_of_le_of_ne hau heq
      let Δ : Ω → ℝ := fun ω => W (min t b) ω - W a ω
      let U : Ω → ℝ := fun ω => H.term B i t ω * H.coefficient j ω
      have hUmeas : Measurable[F a] U := by
        exact (H.term_measurable_of_lt B hij t).mul
          ((H.coefficient_measurable j).mono (by simpa [a] using le_rfl) (by rfl))
      have hU : MemLp U 1 P := by
        rw [memLp_one_iff_integrable]
        change Integrable (H.term B i t * H.coefficient j) P
        exact (H.term_memLp B i t).integrable_mul (H.coefficient_memLp j)
      have hΔ : MemLp Δ 2 P := by
        simpa [Δ] using (B.increment_law a (min t b) hlt).memLp
          (ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num))
      have hind : U ⟂ᵢ[P] Δ := by
        rw [ProbabilityTheory.IndepFun_iff]
        have hbase := B.independent_increment a (min t b) hlt
        rw [ProbabilityTheory.Indep_iff] at hbase
        intro s₁ s₂ hs₁ hs₂
        rcases MeasurableSpace.measurableSet_comap.mp hs₁ with ⟨s, hs, rfl⟩
        exact hbase _ _ (hUmeas hs) hs₂
      have hmean : ∫ ω, Δ ω ∂P = 0 := by
        simpa [Δ] using B.increment_integral hlt
      have hfactor := hind.integral_fun_mul_eq_mul_integral
        hU.aestronglyMeasurable hΔ.aestronglyMeasurable
      calc
        ∫ ω, H.term B i t ω * H.term B j t ω ∂P = ∫ ω, U ω * Δ ω ∂P := by
          congr 1
          funext ω
          simp [term, U, Δ, a, b, hleft]
          ring
        _ = (∫ ω, U ω ∂P) * (∫ ω, Δ ω ∂P) := hfactor
        _ = 0 := by rw [hmean]; simp
  · have ht : t < a := lt_of_not_ge hat
    have htb : t < b := ht.trans (by dsimp [a, b]; exact H.left_lt_right j)
    change ∫ ω, H.term B i t ω *
      (H.coefficient j ω * (W (min t b) ω - W (min t a) ω)) ∂P = 0
    rw [min_eq_left (le_of_lt htb), min_eq_left (le_of_lt ht)]
    simp

/-- The scalar Itô isometry for a finite simple predictable integrand, at every time. -/
theorem integral_isometry (H : BrownianSimpleIntegrand P F T) (t : NNReal) :
    ∫ ω, (H.integral B t ω) ^ 2 ∂P =
      ∑ k : Fin H.n, (∫ ω, (H.coefficient k ω) ^ 2 ∂P) *
        ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) := by
  classical
  let X : Fin H.n → Ω → ℝ := fun k => H.term B k t
  have hprod : ∀ i j, Integrable (X i * X j) P := by
    intro i j
    exact (H.term_memLp B i t).integrable_mul (H.term_memLp B j t)
  have hinner : ∀ i, Integrable (fun ω => ∑ j : Fin H.n, X i ω * X j ω) P := by
    intro i
    exact integrable_finsetSum Finset.univ (by intro j hj; exact hprod i j)
  have hcross : ∀ i j, i ≠ j → ∫ ω, X i ω * X j ω ∂P = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij' | hji'
    · exact H.term_mul_integral_eq_zero B hij' t
    · simpa [mul_comm] using H.term_mul_integral_eq_zero B hji' t
  calc
    ∫ ω, (H.integral B t ω) ^ 2 ∂P =
        ∫ ω, ∑ i : Fin H.n, ∑ j : Fin H.n, X i ω * X j ω ∂P := by
      congr 1
      funext ω
      change (∑ i : Fin H.n, X i ω) ^ 2 = _
      rw [pow_two, Finset.sum_mul_sum]
    _ = ∑ i : Fin H.n, ∑ j : Fin H.n, ∫ ω, X i ω * X j ω ∂P := by
      rw [integral_finsetSum Finset.univ (by intro i hi; exact hinner i)]
      congr 1
      ext i
      rw [integral_finsetSum Finset.univ (by intro j hj; exact hprod i j)]
    _ = ∑ i : Fin H.n, ∫ ω, (X i ω) ^ 2 ∂P := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp [pow_two]
      · intro j hj hji
        exact hcross i j hji.symm
    _ = ∑ k : Fin H.n, (∫ ω, (H.coefficient k ω) ^ 2 ∂P) *
        ((min t (H.time k.succ) - min t (H.time k.castSucc) : NNReal) : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact H.term_integral_sq B k t

end BrownianSimpleIntegrand

end ProbabilityStatistics.StochasticProcesses

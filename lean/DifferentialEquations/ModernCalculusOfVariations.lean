module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace DifferentialEquations.ModernCalculusOfVariations

open Filter Topology

universe u

/-!
# Modern calculus of variations

The definitions below use sequential formulations. Weak convergence in a real normed space is
tested by every continuous linear functional; lower semicontinuity is expressed by eventual
strict lower bounds, the sequential form of the liminf inequality. The direct-method theorem
isolates the compactness-of-bounded-sequences step, and the Gamma-convergence results isolate
the variational consequences from the analytic hypotheses that produce compactness.
-/

/-- Weak convergence of a sequence in a real normed space, tested against its continuous dual. -/
def WeaklyConverges {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : ℕ → X) (x : X) : Prop :=
  ∀ φ : X →L[ℝ] ℝ, Tendsto (fun n => φ (u n)) atTop (𝓝 (φ x))

/-- Sequential weak lower semicontinuity: every strict lower bound at the limit is eventually
a strict lower bound along every weakly convergent sequence. -/
@[book_ref "p8-cv-def-wlsc"]
def SequentiallyWeaklyLowerSemicontinuous {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (F : X → ℝ) : Prop :=
  ∀ (u : ℕ → X) (x : X), WeaklyConverges u x → ∀ a : ℝ, a < F x → ∀ᶠ n in atTop, a < F (u n)

/-- Sequential strong lower semicontinuity, using norm-topology convergence. -/
@[book_ref "p8-cv-def-wlsc"]
def SequentiallyStronglyLowerSemicontinuous {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (F : X → ℝ) : Prop :=
  ∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) → ∀ a : ℝ, a < F x → ∀ᶠ n in atTop, a < F (u n)

/-- A real-valued functional is coercive when each of its sublevel sets is norm-bounded. -/
@[book_ref "p8-cv-def-wlsc"]
def Coercive {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (F : X → ℝ) : Prop :=
  ∀ c : ℝ, ∃ R : ℝ, ∀ x, F x ≤ c → ‖x‖ ≤ R

/-- The extended-real version of sequential weak lower semicontinuity, stated by its liminf inequality. -/
@[book_ref "p8-cv-def-wlsc"]
noncomputable def ExtendedSequentiallyWeaklyLowerSemicontinuous {X : Type u}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (F : X → EReal) : Prop :=
  ∀ (u : ℕ → X) (x : X), WeaklyConverges u x →
    F x ≤ Filter.liminf (fun n => F (u n)) atTop

/-- Extended-real coercivity: every finite sublevel set is norm-bounded. -/
@[book_ref "p8-cv-def-wlsc"]
def ExtendedCoercive {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X → EReal) : Prop :=
  ∀ c : ℝ, ∃ R : ℝ, ∀ x, F x ≤ (c : EReal) → ‖x‖ ≤ R

/-- Morrey's quasiconvexity inequality for a supplied gradient operator, measure, and
admissible perturbations; on Euclidean balls this is the standard averaged-gradient condition. -/
@[book_ref "p8-cv-rem-quasiconvex"]
def MorreyQuasiconvex {Y : Type u} [MeasurableSpace Y] {A : Type*}
    [NormedAddCommGroup A] (μ : MeasureTheory.Measure Y) (B : Set Y)
    (gradient : (Y → A) → Y → A) (L : A → ℝ)
    (admissiblePerturbations : Set (Y → A)) : Prop :=
  ∀ M φ, φ ∈ admissiblePerturbations → 0 < (μ B).toReal →
    L M ≤ ((μ B).toReal)⁻¹ * ∫ y in B, L (M + gradient φ y) ∂ μ

/-- Norm convergence implies weak convergence, since every continuous linear functional is
continuous for the norm topology. -/
theorem normConverges_implies_weaklyConverges {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {u : ℕ → X} {x : X} (h : Tendsto u atTop (𝓝 x)) :
    WeaklyConverges u x := by
  intro φ
  exact φ.continuous.continuousAt.tendsto.comp h

/-- Weak sequential lower semicontinuity implies strong sequential lower semicontinuity. -/
@[book_ref "p8-cv-prop-mazur-wlsc"]
theorem weaklyLowerSemicontinuous_implies_stronglyLowerSemicontinuous
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (F : X → ℝ)
    (hF : SequentiallyWeaklyLowerSemicontinuous F) :
    SequentiallyStronglyLowerSemicontinuous F := by
  change ∀ (u : ℕ → X) (x : X), Tendsto u atTop (𝓝 x) → ∀ a : ℝ, a < F x → ∀ᶠ n in atTop, a < F (u n)
  intro u x hux a ha
  exact hF u x (normConverges_implies_weaklyConverges hux) a ha

/-- A set is sequentially weakly compact when every bounded sequence in it has a weakly
convergent subsequence whose limit remains in the set. -/
def WeaklySequentiallyCompact {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X) : Prop :=
  ∀ (u : ℕ → X), (∀ n, u n ∈ K) → (∃ R : ℝ, ∀ n, ‖u n‖ ≤ R) →
    ∃ (φ : ℕ → ℕ) (x : X), StrictMono φ ∧ WeaklyConverges (fun k => u (φ k)) x ∧ x ∈ K

/-- A minimizing sequence at the finite level `m`, with its energies bounded above. -/
def IsMinimizingSequence {X : Type u} (K : Set X) (F : X → ℝ) (m : ℝ)
    (u : ℕ → X) : Prop :=
  (∀ n, u n ∈ K) ∧ Tendsto (fun n => F (u n)) atTop (𝓝 m) ∧
    ∃ c : ℝ, ∀ n, F (u n) ≤ c

/-- `x` is a global minimizer of `F` on `K`. -/
def IsGlobalMinimizer {X : Type u} (K : Set X) (F : X → ℝ) (x : X) : Prop :=
  x ∈ K ∧ ∀ y, y ∈ K → F x ≤ F y

/-- The abstract direct method: coercivity bounds a minimizing sequence, weak sequential
compactness supplies a cluster point, and weak lower semicontinuity makes it minimizing.
The existence of a minimizing sequence at `m` is stated explicitly, separating the order-theoretic
approximation of the infimum from the compactness argument. -/
@[book_ref "p8-cv-thm-direct-method"]
theorem abstractDirectMethod {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X) (F : X → ℝ) (m : ℝ)
    (hcoercive : Coercive F) (hcompact : WeaklySequentiallyCompact K)
    (hlsc : SequentiallyWeaklyLowerSemicontinuous F)
    (hLower : ∀ y, y ∈ K → m ≤ F y)
    (hseq : ∃ u, IsMinimizingSequence K F m u) :
    ∃ x, IsGlobalMinimizer K F x := by
  rcases hseq with ⟨u, huSeq⟩
  dsimp [IsMinimizingSequence] at huSeq
  rcases huSeq with ⟨huK, ⟨huValues, hboundedValues⟩⟩
  obtain ⟨c, hc⟩ := hboundedValues
  obtain ⟨R, hR⟩ := hcoercive c
  have hbounded : ∃ R : ℝ, ∀ n, ‖u n‖ ≤ R :=
    ⟨R, fun n => hR (u n) (hc n)⟩
  dsimp [WeaklySequentiallyCompact] at hcompact
  obtain ⟨φ, x, hφ, hweak, hxK⟩ := hcompact u huK hbounded
  have hφtendsto : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hvalues : Tendsto (fun k => F (u (φ k))) atTop (𝓝 m) :=
    huValues.comp hφtendsto
  have hFx : F x ≤ m := by
    by_contra hnot
    have hmx : m < F x := lt_of_not_ge hnot
    let a : ℝ := (m + F x) / 2
    have hma : m < a := by dsimp [a]; linarith
    have hax : a < F x := by dsimp [a]; linarith
    have hevent : ∀ᶠ k in atTop, a < F (u (φ k)) := hlsc _ x hweak a hax
    have hevent' : ∀ᶠ k in atTop, F (u (φ k)) < a :=
      hvalues.eventually (Iio_mem_nhds hma)
    obtain ⟨k, hk₁, hk₂⟩ := (hevent.and hevent').exists
    linarith
  refine ⟨x, hxK, ?_⟩
  intro y hy
  rw [le_antisymm hFx (hLower x hxK)]
  exact hLower y hy

/-- Data expressing the analytic conclusions needed to apply the direct method to a Tonelli
integral functional on an admissible Sobolev class. The separate derivation of coercivity, weak
lower semicontinuity, and weak sequential compactness from Carathéodory and gradient-convexity
hypotheses is analytic input to this abstract corollary. -/
@[book_ref "p8-cv-cor-tonelli"]
structure TonelliDirectMethodData {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] where
  admissible : Set X
  integralFunctional : X → ℝ
  level : ℝ
  coercive : Coercive integralFunctional
  weaklySequentiallyCompact : WeaklySequentiallyCompact admissible
  weaklyLowerSemicontinuous : SequentiallyWeaklyLowerSemicontinuous integralFunctional
  lowerBound : ∀ y, y ∈ admissible → level ≤ integralFunctional y
  minimizingSequence : ∃ u, IsMinimizingSequence admissible integralFunctional level u

/-- A Tonelli direct-method data set has a global minimizer. -/
@[book_ref "p8-cv-cor-tonelli"]
theorem tonelliExistence {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : TonelliDirectMethodData (X := X)) :
    ∃ x, IsGlobalMinimizer D.admissible D.integralFunctional x :=
  abstractDirectMethod D.admissible D.integralFunctional D.level D.coercive
    D.weaklySequentiallyCompact D.weaklyLowerSemicontinuous D.lowerBound D.minimizingSequence

/-- Strict convexity on a convex set, in the usual all-weights formulation. -/
def StrictlyConvexOn {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : Set X) (F : X → ℝ) : Prop :=
  ∀ x, x ∈ K → ∀ y, y ∈ K → x ≠ y → ∀ t : ℝ, 0 < t → t < 1 →
    F (t • x + (1 - t) • y) < t * F x + (1 - t) * F y

/-- Strict convexity makes a global minimizer unique on a convex admissible set. -/
@[book_ref "p8-cv-thm-direct-method"]
theorem unique_global_minimizer_of_strictConvex {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (K : Set X) (F : X → ℝ)
    (hK : Convex ℝ K) (hF : StrictlyConvexOn K F) {x y : X}
    (hx : IsGlobalMinimizer K F x) (hy : IsGlobalMinimizer K F y) : x = y := by
  by_contra hxy
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ K :=
    hK hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
  have hstrict := hF x hx.1 y hy.1 hxy (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hmin := hx.2 _ hmid
  have hval : F x = F y := le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  rw [hval] at hstrict
  have hstrict' : F ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) < F x := by
    nlinarith
  exact (not_lt_of_ge hmin) hstrict'

/-- Palais--Smale compactness at level `c`: every sequence with energy tending to `c` and
derivative norm tending to zero has a strongly convergent subsequence. -/
@[book_ref "p8-cv-def-ps"]
def PalaisSmaleAt {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : X → ℝ) (derivative : X → X →L[ℝ] ℝ) (c : ℝ) : Prop :=
  ∀ u : ℕ → X, Tendsto (fun n => F (u n)) atTop (𝓝 c) →
    Tendsto (fun n => ‖derivative (u n)‖) atTop (𝓝 0) →
    ∃ (φ : ℕ → ℕ) (x : X), StrictMono φ ∧ Tendsto (fun k => u (φ k)) atTop (𝓝 x)

/-- Continuous paths from `0` to `e` on the unit interval. -/
def MountainPassPath {X : Type u} [TopologicalSpace X] [Zero X] (e : X) :=
  {γ : ℝ → X // ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = 0 ∧ γ 1 = e}

/-- The mountain-pass minimax level, using extended reals so a path supremum always exists. -/
noncomputable def MountainPassLevel {X : Type u} [TopologicalSpace X] [Zero X]
    (F : X → ℝ) (e : X) : EReal :=
  ⨅ γ : MountainPassPath e, ⨆ t : {t : ℝ // t ∈ Set.Icc 0 1},
    (F (γ.1 t.1) : EReal)

/-- Every path from the origin to a point outside the radius-`r` ball crosses the sphere;
therefore the mountain-pass minimax level is at least the energy barrier `alpha`. -/
@[book_ref "p8-cv-thm-mountain-pass"]
theorem mountainPassLevel_ge_barrier {X : Type u} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (F : X → ℝ) (e : X) (r alpha : ℝ)
    (hr : 0 < r) (he : r < ‖e‖)
    (hsphere : ∀ x, ‖x‖ = r → alpha ≤ F x) :
    (alpha : EReal) ≤ MountainPassLevel F e := by
  unfold MountainPassLevel
  apply le_iInf
  intro γ
  rcases γ.2 with ⟨hcont, hstart, hend⟩
  let g : ℝ → ℝ := fun t => ‖γ.1 t‖
  have hgcont : ContinuousOn g (Set.Icc 0 1) := by
    dsimp [g]
    exact continuous_norm.comp_continuousOn hcont
  have hgzero : g 0 ≤ r := by
    dsimp [g]
    rw [hstart]
    simpa using hr.le
  have hgone : r ≤ g 1 := by
    dsimp [g]
    rw [hend]
    exact he.le
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
    hgcont (show r ∈ Set.Icc (g 0) (g 1) from ⟨hgzero, hgone⟩)
  have hbarrier : alpha ≤ F (γ.1 t) := hsphere (γ.1 t) (by simpa [g] using hgt)
  apply le_iSup_of_le ⟨t, ht⟩
  exact_mod_cast hbarrier

/-- Gamma-convergence on a metric space. The two conditions are the sequential liminf and
recovery-sequence limsup inequalities, written with eventual real thresholds. -/
@[book_ref "p8-cv-def-gamma"]
def GammaConverges {X : Type u} [MetricSpace X] (Fn : ℕ → X → ℝ) (F : X → ℝ) : Prop :=
  ∀ x, (∀ u, Tendsto u atTop (𝓝 x) → ∀ a : ℝ, a < F x →
      ∀ᶠ n in atTop, a < Fn n (u n)) ∧
    ∃ u, Tendsto u atTop (𝓝 x) ∧ ∀ a : ℝ, F x < a →
      ∀ᶠ n in atTop, Fn n (u n) < a

/-- Cauchy--Schwarz gives the discrete one-dimensional harmonic-mean bound: among gradients
with prescribed mean one, the weighted quadratic energy is bounded below by the reciprocal
of the mean reciprocal conductivity. -/
@[book_ref "p8-cv-ex-homog-gamma"]
theorem harmonic_mean_energy_lower_bound {ι : Type u} [Fintype ι] [Nonempty ι]
    (a v : ι → ℝ) (ha : ∀ i, 0 < a i) (hv : ∑ i, v i = 1) :
    (∑ i, (a i)⁻¹)⁻¹ ≤ ∑ i, a i * (v i) ^ 2 := by
  classical
  let f : ι → ℝ := fun i => Real.sqrt (a i) * v i
  let g : ι → ℝ := fun i => (Real.sqrt (a i))⁻¹
  have hs : 0 < ∑ i, (a i)⁻¹ := by
    apply Finset.sum_pos
    · intro i hi
      exact inv_pos.mpr (ha i)
    · exact Finset.univ_nonempty
  have hfg : (∑ i, f i * g i) = 1 := by
    calc
      (∑ i, f i * g i) = ∑ i, v i := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [f, g]
        have hroot : Real.sqrt (a i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (ha i))
        field_simp [hroot]
      _ = 1 := hv
  have hff : (∑ i, f i ^ 2) = ∑ i, a i * v i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [f]
    rw [mul_pow, Real.sq_sqrt (le_of_lt (ha i))]
  have hgg : (∑ i, g i ^ 2) = ∑ i, (a i)⁻¹ := by
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [g]
    rw [inv_pow, Real.sq_sqrt (le_of_lt (ha i))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  have hcs' : (∑ i, f i * g i) ^ 2 ≤ (∑ i, f i ^ 2) * (∑ i, g i ^ 2) := by
    simpa using hcs
  have hbound : 1 ≤ (∑ i, a i * v i ^ 2) * (∑ i, (a i)⁻¹) := by
    calc
      1 = (∑ i, f i * g i) ^ 2 := by rw [hfg]; norm_num
      _ ≤ (∑ i, f i ^ 2) * (∑ i, g i ^ 2) := hcs'
      _ = (∑ i, a i * v i ^ 2) * (∑ i, (a i)⁻¹) := by rw [hff, hgg]
  calc
    (∑ i, (a i)⁻¹)⁻¹ = (∑ i, (a i)⁻¹)⁻¹ * 1 := by ring
    _ ≤ (∑ i, (a i)⁻¹)⁻¹ * ((∑ i, a i * v i ^ 2) * (∑ i, (a i)⁻¹)) :=
      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hs.le)
    _ = ∑ i, a i * v i ^ 2 := by field_simp [ne_of_gt hs]

/-- The discrete harmonic-mean lower bound is sharp: the optimal gradient is proportional
to the reciprocal conductivity. -/
@[book_ref "p8-cv-ex-homog-gamma"]
theorem harmonic_mean_energy_attained {ι : Type u} [Fintype ι] [Nonempty ι]
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ v : ι → ℝ, (∑ i, v i = 1) ∧
      ∑ i, a i * v i ^ 2 = (∑ i, (a i)⁻¹)⁻¹ := by
  classical
  let s : ℝ := ∑ i, (a i)⁻¹
  let v : ι → ℝ := fun i => (a i)⁻¹ / s
  have hs : 0 < s := by
    dsimp [s]
    apply Finset.sum_pos
    · intro i hi
      exact inv_pos.mpr (ha i)
    · exact Finset.univ_nonempty
  refine ⟨v, ?_, ?_⟩
  · dsimp [v]
    calc
      (∑ i, (a i)⁻¹ / s) = (∑ i, (a i)⁻¹) * s⁻¹ := by
        simp_rw [div_eq_mul_inv]
        rw [Finset.sum_mul]
      _ = 1 := by
        dsimp [s]
        field_simp [ne_of_gt (by simpa [s] using hs)]
  · have henergy : (∑ i, a i * ((a i)⁻¹ / s) ^ 2) = s⁻¹ := by
      calc
        (∑ i, a i * ((a i)⁻¹ / s) ^ 2) = ∑ i, (a i)⁻¹ * (s⁻¹) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          field_simp [ne_of_gt (ha i), ne_of_gt hs]
        _ = (∑ i, (a i)⁻¹) * (s⁻¹) ^ 2 := by rw [Finset.sum_mul]
        _ = s⁻¹ := by
          dsimp [s]
          field_simp [ne_of_gt (by simpa [s] using hs)]
    simpa [v, s] using henergy
/-- Extended-real Gamma-convergence, with the liminf and recovery-sequence limsup inequalities.
This is the full extended-value definition used for variational limits. -/
@[book_ref "p8-cv-def-gamma"]
noncomputable def ExtendedGammaConverges {X : Type u} [MetricSpace X]
    (Fn : ℕ → X → EReal) (F : X → EReal) : Prop :=
  ∀ x, (∀ u : ℕ → X, Tendsto u atTop (𝓝 x) →
      F x ≤ Filter.liminf (fun n => Fn n (u n)) atTop) ∧
    ∃ u : ℕ → X, Tendsto u atTop (𝓝 x) ∧
      Filter.limsup (fun n => Fn n (u n)) atTop ≤ F x

/-- Continuous perturbations preserve Gamma-convergence for real-valued functionals. -/
@[book_ref "p8-cv-prop-gamma-props"]
theorem gammaConverges_add_continuous {X : Type u} [MetricSpace X]
    (Fn : ℕ → X → ℝ) (F : X → ℝ) (hGamma : GammaConverges Fn F)
    (G : X → ℝ) (hG : Continuous G) :
    GammaConverges (fun n x => Fn n x + G x) (fun x => F x + G x) := by
  intro x
  rcases hGamma x with ⟨hliminf, hrecover⟩
  constructor
  · intro u hux a ha
    let δ : ℝ := (F x + G x - a) / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hF : F x - δ < F x := by linarith
    have hFn := hliminf u hux (F x - δ) hF
    have hGseq : Tendsto (fun n => G (u n)) atTop (𝓝 (G x)) :=
      hG.continuousAt.tendsto.comp hux
    have hGe := hGseq.eventually (Ioi_mem_nhds (by linarith : G x - δ < G x))
    filter_upwards [hFn, hGe] with n hnF hnG
    dsimp [δ] at *
    linarith
  · rcases hrecover with ⟨u, hux, hupper⟩
    refine ⟨u, hux, ?_⟩
    intro a ha
    let δ : ℝ := (a - (F x + G x)) / 3
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hF : F x < F x + δ := by linarith
    have hFn := hupper (F x + δ) hF
    have hGseq : Tendsto (fun n => G (u n)) atTop (𝓝 (G x)) :=
      hG.continuousAt.tendsto.comp hux
    have hGe := hGseq.eventually (Iio_mem_nhds (by linarith : G x < G x + δ))
    filter_upwards [hFn, hGe] with n hnF hnG
    dsimp [δ] at *
    linarith

/-- The cluster-point part of the fundamental theorem: every cluster point of an almost
minimizing sequence is a minimizer of the Gamma-limit. The near-minimality condition is
expressed against every competitor, while `eps` tends to zero. -/
@[book_ref "p8-cv-thm-gamma-fundamental"]
theorem gammaAlmostMinimizers_clusterPoint_minimizes {X : Type u} [MetricSpace X]
    (Fn : ℕ → X → ℝ) (F : X → ℝ) (hGamma : GammaConverges Fn F)
    (u : ℕ → X) (x : X) (hu : Tendsto u atTop (𝓝 x))
    (eps : ℕ → ℝ) (heps : Tendsto eps atTop (𝓝 0))
    (hnear : ∀ n y, Fn n (u n) ≤ Fn n y + eps n) :
    ∀ v, F x ≤ F v := by
  intro v
  by_contra hnot
  have hvx : F v < F x := lt_of_not_ge hnot
  let a : ℝ := (F v + F x) / 2
  let b : ℝ := (F v + a) / 2
  have hva : F v < a := by dsimp [a]; linarith
  have hax : a < F x := by dsimp [a]; linarith
  have hvb : F v < b := by dsimp [a, b]; linarith
  have hba : b < a := by dsimp [a, b]; linarith
  have hlow := (hGamma x).1 u hu a hax
  rcases (hGamma v).2 with ⟨w, _hwv, hupper⟩
  have hrec := hupper b hvb
  have heps' := heps.eventually (Iio_mem_nhds (by linarith : 0 < a - b))
  obtain ⟨n, ⟨h₁, h₂⟩, h₃⟩ := ((hlow.and hrec).and heps').exists
  have hnear' := hnear n (w n)
  linarith

end DifferentialEquations.ModernCalculusOfVariations

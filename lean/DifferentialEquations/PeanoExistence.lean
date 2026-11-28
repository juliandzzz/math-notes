module

public import DifferentialEquations.OrdinaryDifferentialEquations
public import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public meta import WebMeta

@[expose]
public section

open Set Filter Metric
open scoped Topology

namespace DifferentialEquations.OrdinaryDifferentialEquations

noncomputable section

/-- An open neighborhood contains a compact symmetric time-state cylinder. -/
private theorem exists_compact_cylinder_subset {n : ℕ} {D : Set (ℝ × State n)} {t₀ : ℝ} {x₀ : State n}
    (hDopen : IsOpen D) (hpoint : (t₀, x₀) ∈ D) :
    ∃ (a h : ℝ), 0 < a ∧ 0 < h ∧
      Set.Icc (t₀ - h) (t₀ + h) ×ˢ Metric.closedBall x₀ a ⊆ D := by
  have hD : D ∈ 𝓝 (t₀, x₀) := hDopen.mem_nhds hpoint
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hD
  obtain ⟨εt, hεt, hUt⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨εx, hεx, hVx⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨εx / 2, εt / 2, ?_, ?_, ?_⟩
  · positivity
  · positivity
  · intro p hp
    rcases p with ⟨t, x⟩
    rcases mem_prod.mp hp with ⟨ht, hx⟩
    apply hUV
    apply mem_prod.mpr
    constructor
    · apply hUt
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> have := ht.1 <;> have := ht.2 <;> linarith
    · apply hVx
      change dist x x₀ ≤ εx / 2 at hx
      rw [Metric.mem_ball]
      exact lt_of_le_of_lt hx (by linarith)

private def peanoHat {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (p x : E) : ℝ :=
  max 0 (δ - dist x p)

private theorem peanoHat_lipschitz {E : Type*} [PseudoMetricSpace E] (δ : ℝ) (p : E) :
    LipschitzWith 1 (peanoHat δ p) := by
  unfold peanoHat
  simpa [sub_eq_add_neg] using
    ((LipschitzWith.const δ).add ((LipschitzWith.dist_left p).neg)).const_max 0

private theorem peano_inv_lipschitzOnWith_of_lower {E : Type*} [PseudoMetricSpace E] {s : Set E}
    {f : E → ℝ} {K : NNReal} {c : ℝ} (hc : 0 < c)
    (hf : LipschitzOnWith K f s) (hlo : ∀ x ∈ s, c ≤ f x) :
    LipschitzOnWith (Real.toNNReal ((K : ℝ) / c ^ 2)) (fun x => (f x)⁻¹) s := by
  apply LipschitzOnWith.of_dist_le'
  intro x hx y hy
  have hxpos : 0 < f x := lt_of_lt_of_le hc (hlo x hx)
  have hypos : 0 < f y := lt_of_lt_of_le hc (hlo y hy)
  have hprod : c ^ 2 ≤ f x * f y := by nlinarith [hlo x hx, hlo y hy]
  calc
    dist ((f x)⁻¹) ((f y)⁻¹) = |f x - f y| / (f x * f y) := by
      rw [Real.dist_eq, inv_sub_inv (ne_of_gt hxpos) (ne_of_gt hypos), abs_div, abs_sub_comm, abs_mul,
        abs_of_pos hxpos, abs_of_pos hypos]
    _ ≤ dist (f x) (f y) / c ^ 2 := by
      rw [Real.dist_eq]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod
    _ ≤ ((K : ℝ) * dist x y) / c ^ 2 := by
      exact div_le_div_of_nonneg_right (hf.dist_le_mul x hx y hy) (sq_nonneg c)
    _ = ((K : ℝ) / c ^ 2) * dist x y := by ring

private theorem peano_mul_lipschitzOnWith_of_bounds {E : Type*} [PseudoMetricSpace E] {s : Set E}
    {f g : E → ℝ} {Kf Kg : NNReal} {A B : ℝ} (hA : 0 ≤ A)
    (hf : LipschitzOnWith Kf f s) (hg : LipschitzOnWith Kg g s)
    (hfb : ∀ x ∈ s, |f x| ≤ A) (hgb : ∀ x ∈ s, |g x| ≤ B) :
    LipschitzOnWith (Real.toNNReal (A * (Kg : ℝ) + B * (Kf : ℝ))) (fun x => f x * g x) s := by
  apply LipschitzOnWith.of_dist_le'
  intro x hx y hy
  have hdecomp : f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y := by ring
  calc
    dist (f x * g x) (f y * g y) = |f x * (g x - g y) + (f x - f y) * g y| := by
      rw [Real.dist_eq, hdecomp]
    _ ≤ |f x * (g x - g y)| + |(f x - f y) * g y| := abs_add_le _ _
    _ = |f x| * |g x - g y| + |f x - f y| * |g y| := by rw [abs_mul, abs_mul]
    _ ≤ A * ((Kg : ℝ) * dist x y) + ((Kf : ℝ) * dist x y) * B := by
      gcongr
      · exact hfb x hx
      · rw [← Real.dist_eq]
        exact hg.dist_le_mul x hx y hy
      · rw [← Real.dist_eq]
        exact hf.dist_le_mul x hx y hy
      · exact hgb y hy
    _ = (A * (Kg : ℝ) + B * (Kf : ℝ)) * dist x y := by ring

private theorem peano_finset_sum_lipschitzOnWith {E F : Type*} [PseudoMetricSpace E] [SeminormedAddCommGroup F]
    {s : Set E} {ι : Type*} (t : Finset ι) (f : ι → E → F) (C : ι → NNReal)
    (hf : ∀ i ∈ t, LipschitzOnWith (C i) (f i) s) :
    LipschitzOnWith (∑ i ∈ t, C i) (fun x => ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using (LipschitzWith.const (0 : F)).lipschitzOnWith
  | @insert i t hi ih =>
    have h₁ : LipschitzOnWith (C i) (f i) s := hf i (by simp)
    have h₂ : LipschitzOnWith (∑ j ∈ t, C j) (fun x => ∑ j ∈ t, f j x) s := by
      apply ih
      intro j hj
      exact hf j (by simp [hj])
    simpa [Finset.sum_insert, hi] using h₁.add h₂

private theorem peano_smul_const_lipschitzOnWith {E F : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set E} {a : E → ℝ} {K : NNReal}
    (ha : LipschitzOnWith K a s) (v : F) :
    LipschitzOnWith (Real.toNNReal ((K : ℝ) * ‖v‖)) (fun x => a x • v) s := by
  apply LipschitzOnWith.of_dist_le'
  intro x hx y hy
  calc
    dist (a x • v) (a y • v) ≤ dist (a x) (a y) * ‖v‖ := by
      simpa using (dist_pair_smul (a x) (a y) v)
    _ ≤ ((K : ℝ) * dist x y) * ‖v‖ := by
      gcongr
      exact ha.dist_le_mul x hx y hy
    _ = ((K : ℝ) * ‖v‖) * dist x y := by ring

private theorem compact_finite_centers {E : Type*} [MetricSpace E] {K : Set E}
    (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ t : Finset K, ∀ x ∈ K, ∃ p ∈ t, dist x (p : E) < r := by
  classical
  let U : K → Set E := fun p => Metric.ball (p : E) r
  have hcover : K ⊆ ⋃ p : K, U p := by
    intro x hx
    simp only [Set.mem_iUnion]
    exact ⟨⟨x, hx⟩, by simp [U, hr]⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U (fun p => Metric.isOpen_ball) hcover
  refine ⟨t, ?_⟩
  intro x hx
  have hx' : x ∈ ⋃ p ∈ t, U p := ht hx
  rcases Set.mem_iUnion₂.mp hx' with ⟨p, hp, hxball⟩
  exact ⟨p, hp, by simpa [U, Metric.mem_ball] using hxball⟩

private theorem compact_uniform_modulus {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {K : Set E} (hK : IsCompact K) {f : E → F} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < r → dist (f x) (f y) < ε := by
  exact (Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hf)) ε hε

private theorem compact_continuous_norm_bound {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    {K : Set E} (hK : IsCompact K) (f : E → F) (hf : ContinuousOn f K) :
    ∃ M : ℝ, ∀ x ∈ K, ‖f x‖ ≤ M := by
  have himg : IsCompact (f '' K) := hK.image_of_continuousOn hf
  obtain ⟨M, hball⟩ := (Metric.isBounded_iff_subset_closedBall (0 : F)).mp himg.isBounded
  refine ⟨M, ?_⟩
  intro x hx
  have hfx : f x ∈ f '' K := ⟨x, hx, rfl⟩
  have hdist := Metric.mem_closedBall.mp (hball hfx)
  simpa [dist_eq_norm] using hdist

private def peanoHatWeight {E : Type*} [MetricSpace E] {K : Set E} (δ : ℝ)
    (p x : K) : ℝ := peanoHat δ (p : E) (x : E)

private def peanoHatDenom {E : Type*} [MetricSpace E] {K : Set E} (t : Finset K)
    (δ : ℝ) (x : K) : ℝ :=
  ∑ p ∈ t, peanoHatWeight δ p x

private def peanoHatCoefficient {E : Type*} [MetricSpace E] {K : Set E} (t : Finset K)
    (δ : ℝ) (p x : K) : ℝ :=
  peanoHatWeight δ p x / peanoHatDenom t δ x

private def peanoHatAverage {E F : Type*} [MetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (t : Finset K) (δ : ℝ) (f : E → F) (x : K) : F :=
  ∑ p ∈ t, peanoHatCoefficient t δ p x • f p

private def peanoHatCoefficientLipschitz {K : Type*} (t : Finset K) (δ : ℝ) : NNReal :=
  Real.toNNReal (δ *
    (Real.toNNReal ((t.card : ℝ) / (δ / 2) ^ 2) : ℝ) + (δ / 2)⁻¹)

private def peanoHatAverageLipschitz {E F : Type*} [MetricSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : Set E} (t : Finset K) (δ : ℝ) (f : E → F) : NNReal :=
  ∑ p ∈ t, Real.toNNReal ((peanoHatCoefficientLipschitz t δ : ℝ) * ‖f p‖)

private theorem peanoHatAverage_properties {E F : Type*} [MetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (t : Finset K)
    (f : E → F) {δ ε M : ℝ} (hδ : 0 < δ)
    (hcover : ∀ x : K, ∃ p ∈ t, dist (x : E) (p : E) < δ / 2)
    (hclose : ∀ (x p : K), dist (x : E) (p : E) < δ → ‖f p - f x‖ ≤ ε)
    (hnorm : ∀ p ∈ t, ‖f p‖ ≤ M) :
    (∀ x : K, δ / 2 ≤ peanoHatDenom t δ x) ∧
    LipschitzWith (peanoHatAverageLipschitz t δ f) (peanoHatAverage t δ f) ∧
    (∀ x : K, ‖peanoHatAverage t δ f x‖ ≤ M) ∧
    (∀ x : K, ‖peanoHatAverage t δ f x - f x‖ ≤ ε) := by
  classical
  let w : K → K → ℝ := fun p x => peanoHatWeight δ p x
  let S : K → ℝ := fun x => peanoHatDenom t δ x
  let a : K → K → ℝ := fun p x => w p x / S x
  let g : K → F := fun x => ∑ p ∈ t, a p x • f p
  have hδ2 : 0 < δ / 2 := by linarith
  have hw0 (p x : K) : 0 ≤ w p x := by
    simp [w, peanoHatWeight, peanoHat]
  have hwLip (p : K) : LipschitzWith 1 (w p) := by
    simpa [w, peanoHatWeight, Function.comp_def] using
      (peanoHat_lipschitz δ (p : E)).comp (LipschitzWith.subtype_val K)
  have hsumLipOn : LipschitzOnWith (t.card : NNReal) (fun x : K => ∑ p ∈ t, w p x) Set.univ := by
    have h := peano_finset_sum_lipschitzOnWith (s := Set.univ) t (fun p x => w p x) (fun _ => 1)
      (by intro p hp; exact (hwLip p).lipschitzOnWith)
    simpa using h
  have hSLip : LipschitzWith (t.card : NNReal) S := by
    rw [← lipschitzOnWith_univ]
    simpa [S, peanoHatDenom] using hsumLipOn
  have hSlow (x : K) : δ / 2 ≤ S x := by
    rcases hcover x with ⟨p, hp, hdist⟩
    have hweight : δ / 2 < w p x := by
      dsimp [w, peanoHatWeight, peanoHat]
      have hnonneg : 0 ≤ δ - dist (x : E) (p : E) := by linarith [hdist]
      rw [max_eq_right hnonneg]
      linarith [hdist]
    calc
      δ / 2 ≤ w p x := le_of_lt hweight
      _ ≤ ∑ q ∈ t, w q x := Finset.single_le_sum (fun q hq => hw0 q x) hp
      _ = S x := by rfl
  have hSpos (x : K) : 0 < S x := lt_of_lt_of_le hδ2 (hSlow x)
  have hSOn : LipschitzOnWith (t.card : NNReal) S Set.univ := by
    rw [lipschitzOnWith_univ]
    exact hSLip
  let cInv : NNReal := Real.toNNReal ((t.card : ℝ) / (δ / 2) ^ 2)
  have hInvLip : LipschitzOnWith cInv (fun x : K => (S x)⁻¹) Set.univ := by
    convert peano_inv_lipschitzOnWith_of_lower hδ2 hSOn (fun x hx => hSlow x) using 1
    simp [cInv]
  have hInvBound (x : K) : |(S x)⁻¹| ≤ (δ / 2)⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (hSpos x))]
    exact (inv_le_inv₀ (hSpos x) hδ2).2 (hSlow x)
  have hwBound (p x : K) : |w p x| ≤ δ := by
    rw [abs_of_nonneg (hw0 p x)]
    dsimp [w, peanoHatWeight, peanoHat]
    apply max_le hδ.le
    have hd : 0 ≤ dist (x : E) (p : E) := dist_nonneg
    linarith
  have haLipOn (p : K) : LipschitzOnWith (peanoHatCoefficientLipschitz t δ) (a p) Set.univ := by
    have hwp : LipschitzOnWith 1 (w p) Set.univ := (hwLip p).lipschitzOnWith
    have hprod := peano_mul_lipschitzOnWith_of_bounds hδ.le
      hwp hInvLip (fun x hx => hwBound p x) (fun x hx => hInvBound x)
    simpa [a, S, peanoHatDenom, peanoHatCoefficientLipschitz, cInv, div_eq_mul_inv] using hprod
  have hsumCoeff (x : K) : (∑ p ∈ t, a p x) = 1 := by
    calc
      (∑ p ∈ t, a p x) = ∑ p ∈ t, w p x / S x := by simp [a]
      _ = (∑ p ∈ t, w p x) / S x := (Finset.sum_div t (fun p => w p x) (S x)).symm
      _ = 1 := by
        have hsumEq : S x = ∑ p ∈ t, w p x := by rfl
        rw [← hsumEq]
        exact div_self (ne_of_gt (by simpa [hsumEq] using hSpos x))
  have ha0 (p x : K) : 0 ≤ a p x := div_nonneg (hw0 p x) (le_of_lt (hSpos x))
  have hgLipOn : LipschitzOnWith (peanoHatAverageLipschitz t δ f) g Set.univ := by
    have hterms : ∀ p ∈ t, LipschitzOnWith
        (Real.toNNReal ((peanoHatCoefficientLipschitz t δ : ℝ) * ‖f p‖))
        (fun x : K => a p x • f p) Set.univ := by
      intro p hp
      exact peano_smul_const_lipschitzOnWith (haLipOn p) (f p)
    have hsum := peano_finset_sum_lipschitzOnWith (s := Set.univ) t (fun p x => a p x • f p)
      (fun p => Real.toNNReal ((peanoHatCoefficientLipschitz t δ : ℝ) * ‖f p‖)) hterms
    simpa [g, peanoHatAverageLipschitz] using hsum
  have hgLip : LipschitzWith (peanoHatAverageLipschitz t δ f) g :=
    (lipschitzOnWith_univ).mp hgLipOn
  have hnormg (x : K) : ‖g x‖ ≤ M := by
    calc
      ‖g x‖ ≤ ∑ p ∈ t, ‖a p x • f p‖ := norm_sum_le t (fun p => a p x • f p)
      _ ≤ ∑ p ∈ t, a p x * M := Finset.sum_le_sum fun p hp => by
        have h1 := norm_smul_le (a p x) (f p)
        have h2 : ‖a p x‖ = a p x := by rw [Real.norm_eq_abs, abs_of_nonneg (ha0 p x)]
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (hnorm p hp) (ha0 p x))
      _ = (∑ p ∈ t, a p x) * M := (Finset.sum_mul t (fun p => a p x) M).symm
      _ = M := by rw [hsumCoeff x, one_mul]
  have herrid (x : K) : g x - f x = ∑ p ∈ t, a p x • (f p - f x) := by
    calc
      g x - f x = (∑ p ∈ t, a p x • f p) - (∑ p ∈ t, a p x • f x) := by
        rw [← Finset.sum_smul, hsumCoeff x]
        simp [g]
      _ = ∑ p ∈ t, (a p x • f p - a p x • f x) :=
        (Finset.sum_sub_distrib (fun p => a p x • f p) (fun p => a p x • f x)).symm
      _ = ∑ p ∈ t, a p x • (f p - f x) := by
        congr 1
        funext p
        rw [smul_sub]
  have herr (x : K) : ‖g x - f x‖ ≤ ε := by
    calc
      ‖g x - f x‖ = ‖∑ p ∈ t, a p x • (f p - f x)‖ := by rw [herrid x]
      _ ≤ ∑ p ∈ t, ‖a p x • (f p - f x)‖ := norm_sum_le t (fun p => a p x • (f p - f x))
      _ ≤ ∑ p ∈ t, a p x * ε := Finset.sum_le_sum fun p hp => by
        by_cases hwzero : w p x = 0
        · simp [a, hwzero]
        · have hwpos : 0 < w p x := lt_of_le_of_ne (hw0 p x) (Ne.symm hwzero)
          have hdist : dist (x : E) (p : E) < δ := by
            have hmax : 0 < max 0 (δ - dist (x : E) (p : E)) := by
              simpa [w, peanoHatWeight, peanoHat] using hwpos
            rcases (lt_max_iff).mp hmax with hbad | hgood
            · exact (lt_irrefl 0 hbad).elim
            · linarith
          have hloc := hclose x p hdist
          have hnormdiff : ‖f p - f x‖ ≤ ε := hloc
          have hsmul : ‖a p x • (f p - f x)‖ ≤ ‖a p x‖ * ‖f p - f x‖ := norm_smul_le _ _
          have hapos : 0 < a p x := by
            apply div_pos hwpos (hSpos x)
          have habs : ‖a p x‖ = a p x := by rw [Real.norm_eq_abs, abs_of_nonneg (ha0 p x)]
          rw [habs] at hsmul
          exact hsmul.trans (mul_le_mul_of_nonneg_left hnormdiff (ha0 p x))
      _ = (∑ p ∈ t, a p x) * ε := (Finset.sum_mul t (fun p => a p x) ε).symm
      _ = ε := by rw [hsumCoeff x, one_mul]
  have hgEq : g = peanoHatAverage t δ f := by
    funext x
    simp [g, a, S, w, peanoHatAverage, peanoHatCoefficient, peanoHatDenom, peanoHatWeight]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    simpa [S] using hSlow x
  · simpa [hgEq] using hgLip
  · intro x
    simpa [hgEq] using hnormg x
  · intro x
    simpa [hgEq] using herr x
end


noncomputable section

private def peanoHatAmbientDenom {E : Type*} [MetricSpace E] {K : Set E} (t : Finset K)
    (δ : ℝ) (x : E) : ℝ :=
  ∑ p ∈ t, peanoHat δ (p : E) x

private def peanoHatAmbientAverage {E F : Type*} [MetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set E} (t : Finset K) (δ : ℝ) (f : E → F) (x : E) : F :=
  ∑ p ∈ t,
    (peanoHat δ (p : E) x / max (δ / 2) (peanoHatAmbientDenom t δ x)) • f p

private theorem peanoHatAmbientAverage_lipschitz {E F : Type*} [MetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (t : Finset K)
    (f : E → F) {δ : ℝ} (hδ : 0 < δ) :
    LipschitzWith (peanoHatAverageLipschitz t δ f) (peanoHatAmbientAverage t δ f) := by
  classical
  let w : K → E → ℝ := fun p x => peanoHat δ (p : E) x
  let S : E → ℝ := fun x => peanoHatAmbientDenom t δ x
  let D : E → ℝ := fun x => max (δ / 2) (S x)
  let a : K → E → ℝ := fun p x => w p x / D x
  let g : E → F := fun x => ∑ p ∈ t, a p x • f p
  have hδ2 : 0 < δ / 2 := by linarith
  have hw0 (p : K) (x : E) : 0 ≤ w p x := by simp [w, peanoHat]
  have hwLip (p : K) : LipschitzWith 1 (w p) := by
    simpa [w, Function.comp_def] using peanoHat_lipschitz δ (p : E)
  have hsumLipOn : LipschitzOnWith (t.card : NNReal) (fun x : E => ∑ p ∈ t, w p x) Set.univ := by
    have h := peano_finset_sum_lipschitzOnWith (s := Set.univ) t (fun p x => w p x) (fun _ => 1)
      (by intro p hp; exact (hwLip p).lipschitzOnWith)
    simpa using h
  have hSLip : LipschitzWith (t.card : NNReal) S := by
    rw [← lipschitzOnWith_univ]
    simpa [S, peanoHatAmbientDenom] using hsumLipOn
  have hDLip : LipschitzWith (t.card : NNReal) D := by
    simpa [D] using hSLip.const_max (δ / 2)
  have hDlow (x : E) : δ / 2 ≤ D x := le_max_left _ _
  have hDpos (x : E) : 0 < D x := lt_of_lt_of_le hδ2 (hDlow x)
  have hDOn : LipschitzOnWith (t.card : NNReal) D Set.univ := by
    rw [lipschitzOnWith_univ]
    exact hDLip
  let cInv : NNReal := Real.toNNReal ((t.card : ℝ) / (δ / 2) ^ 2)
  have hInvLip : LipschitzOnWith cInv (fun x : E => (D x)⁻¹) Set.univ := by
    convert peano_inv_lipschitzOnWith_of_lower hδ2 hDOn (fun x hx => hDlow x) using 1
    simp [cInv]
  have hInvBound (x : E) : |(D x)⁻¹| ≤ (δ / 2)⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr (hDpos x))]
    exact (inv_le_inv₀ (hDpos x) hδ2).2 (hDlow x)
  have hwBound (p : K) (x : E) : |w p x| ≤ δ := by
    rw [abs_of_nonneg (hw0 p x)]
    dsimp [w, peanoHat]
    apply max_le hδ.le
    have hd : 0 ≤ dist x (p : E) := dist_nonneg
    linarith
  have haLipOn (p : K) : LipschitzOnWith (peanoHatCoefficientLipschitz t δ) (a p) Set.univ := by
    have hwp : LipschitzOnWith 1 (w p) Set.univ := (hwLip p).lipschitzOnWith
    have hprod := peano_mul_lipschitzOnWith_of_bounds hδ.le hwp hInvLip
      (fun x hx => hwBound p x) (fun x hx => hInvBound x)
    simpa [a, D, peanoHatCoefficientLipschitz, cInv, div_eq_mul_inv] using hprod
  have hterms : ∀ p ∈ t, LipschitzOnWith
      (Real.toNNReal ((peanoHatCoefficientLipschitz t δ : ℝ) * ‖f p‖))
      (fun x : E => a p x • f p) Set.univ := by
    intro p hp
    exact peano_smul_const_lipschitzOnWith (haLipOn p) (f p)
  have hsum := peano_finset_sum_lipschitzOnWith (s := Set.univ) t (fun p x => a p x • f p)
    (fun p => Real.toNNReal ((peanoHatCoefficientLipschitz t δ : ℝ) * ‖f p‖)) hterms
  have hgLipOn : LipschitzOnWith (peanoHatAverageLipschitz t δ f) g Set.univ := by
    simpa [g, peanoHatAverageLipschitz] using hsum
  have hgLip : LipschitzWith (peanoHatAverageLipschitz t δ f) g :=
    (lipschitzOnWith_univ).mp hgLipOn
  have hgEq : g = peanoHatAmbientAverage t δ f := by
    funext x
    simp [g, a, w, D, S, peanoHatAmbientAverage, peanoHatAmbientDenom]
  simpa [hgEq] using hgLip

private theorem peanoHatAmbientAverage_norm_bound {E F : Type*} [MetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (t : Finset K)
    (f : E → F) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (hnorm : ∀ p ∈ t, ‖f p‖ ≤ M) :
    ∀ x : E, ‖peanoHatAmbientAverage t δ f x‖ ≤ M := by
  classical
  let w : K → E → ℝ := fun p x => peanoHat δ (p : E) x
  let S : E → ℝ := fun x => peanoHatAmbientDenom t δ x
  let D : E → ℝ := fun x => max (δ / 2) (S x)
  let a : K → E → ℝ := fun p x => w p x / D x
  let g : E → F := fun x => ∑ p ∈ t, a p x • f p
  have hδ2 : 0 < δ / 2 := by linarith
  have hw0 (p : K) (x : E) : 0 ≤ w p x := by simp [w, peanoHat]
  have hDpos (x : E) : 0 < D x := lt_of_lt_of_le hδ2 (le_max_left _ _)
  have ha0 (p : K) (x : E) : 0 ≤ a p x := div_nonneg (hw0 p x) (le_of_lt (hDpos x))
  have hsumCoeff (x : E) : (∑ p ∈ t, a p x) ≤ 1 := by
    calc
      (∑ p ∈ t, a p x) = (∑ p ∈ t, w p x) / D x :=
        (Finset.sum_div t (fun p => w p x) (D x)).symm
      _ = S x / D x := by simp [S, w, peanoHatAmbientDenom]
      _ ≤ 1 := div_le_one_of_le₀ (le_max_right _ _) (le_of_lt (hDpos x))
  have hnormg (x : E) : ‖g x‖ ≤ M := by
    calc
      ‖g x‖ ≤ ∑ p ∈ t, ‖a p x • f p‖ := norm_sum_le t (fun p => a p x • f p)
      _ ≤ ∑ p ∈ t, a p x * M := Finset.sum_le_sum fun p hp => by
        have h1 := norm_smul_le (a p x) (f p)
        have h2 : ‖a p x‖ = a p x := by rw [Real.norm_eq_abs, abs_of_nonneg (ha0 p x)]
        rw [h2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (hnorm p hp) (ha0 p x))
      _ = (∑ p ∈ t, a p x) * M := (Finset.sum_mul t (fun p => a p x) M).symm
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right (hsumCoeff x) hM
      _ = M := one_mul M
  have hgEq : g = peanoHatAmbientAverage t δ f := by
    funext x
    simp [g, a, w, D, S, peanoHatAmbientAverage, peanoHatAmbientDenom]
  intro x
  simpa [hgEq] using hnormg x

private theorem peanoHatDenom_lower_of_cover {E : Type*} [MetricSpace E] {K : Set E}
    (t : Finset K) {δ : ℝ} (hδ : 0 < δ)
    (hcover : ∀ x : K, ∃ p ∈ t, dist (x : E) (p : E) < δ / 2) :
    ∀ x : K, δ / 2 ≤ peanoHatDenom t δ x := by
  classical
  intro x
  rcases hcover x with ⟨p, hp, hdist⟩
  have hweight : δ / 2 < peanoHatWeight δ p x := by
    change δ / 2 < max 0 (δ - dist (x : E) (p : E))
    have hnonneg : 0 ≤ δ - dist (x : E) (p : E) := by linarith [hdist]
    rw [max_eq_right hnonneg]
    linarith
  calc
    δ / 2 ≤ peanoHatWeight δ p x := le_of_lt hweight
    _ ≤ ∑ q ∈ t, peanoHatWeight δ q x := by
      simpa [peanoHatWeight, peanoHat] using
        (Finset.single_le_sum (s := t) (f := fun q : K => peanoHatWeight δ q x)
          (fun q hq => le_max_left (0 : ℝ) (δ - dist (x : E) (q : E))) (a := p) hp)
    _ = peanoHatDenom t δ x := rfl

private theorem peanoHatAmbientAverage_restrict_eq {E F : Type*} [MetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (t : Finset K)
    (f : E → F) {δ : ℝ} (hδ : 0 < δ)
    (hcover : ∀ x : K, ∃ p ∈ t, dist (x : E) (p : E) < δ / 2) :
    ∀ x : K, peanoHatAmbientAverage t δ f (x : E) = peanoHatAverage t δ f x := by
  intro x
  have hden : δ / 2 ≤ peanoHatAmbientDenom t δ (x : E) := by
    have h := peanoHatDenom_lower_of_cover t hδ hcover x
    simpa [peanoHatDenom, peanoHatAmbientDenom, peanoHatWeight] using h
  have hden' : δ / 2 ≤ ∑ p ∈ t, peanoHat δ (p : E) (x : E) := by
    simpa [peanoHatAmbientDenom] using hden
  simp [peanoHatAmbientAverage, peanoHatAverage, peanoHatCoefficient,
    peanoHatDenom, peanoHatAmbientDenom, peanoHatWeight, max_eq_right hden']

private theorem peanoHatAmbientApprox_properties {E F : Type*} [MetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (t : Finset K)
    (f : E → F) {δ ε M : ℝ} (hδ : 0 < δ)
    (hcover : ∀ x : K, ∃ p ∈ t, dist (x : E) (p : E) < δ / 2)
    (hclose : ∀ (x p : K), dist (x : E) (p : E) < δ → ‖f p - f x‖ ≤ ε)
    (hnorm : ∀ p ∈ t, ‖f p‖ ≤ M) :
    LipschitzWith (peanoHatAverageLipschitz t δ f) (peanoHatAmbientAverage t δ f) ∧
    (∀ x : K, ‖peanoHatAmbientAverage t δ f (x : E) - f x‖ ≤ ε) ∧
    (∀ x : K, ‖peanoHatAmbientAverage t δ f (x : E)‖ ≤ M) := by
  have hlocal := peanoHatAverage_properties t f hδ hcover hclose hnorm
  refine ⟨peanoHatAmbientAverage_lipschitz t f hδ, ?_, ?_⟩
  · intro x
    rw [peanoHatAmbientAverage_restrict_eq t f hδ hcover x]
    exact hlocal.2.2.2 x
  · intro x
    rw [peanoHatAmbientAverage_restrict_eq t f hδ hcover x]
    exact hlocal.2.2.1 x

private theorem lipschitz_state_slice_of_product {T E F : Type*} [PseudoMetricSpace T]
    [PseudoMetricSpace E] [PseudoMetricSpace F] {g : T × E → F} {C : NNReal}
    (hg : LipschitzWith C g) (t : T) : LipschitzWith C (fun x => g (t, x)) := by
  simpa [Function.comp_def] using hg.comp (LipschitzWith.prodMk_left t)

private theorem peano_compact_finite_centers {E : Type*} [MetricSpace E] {K : Set E}
    (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ t : Finset K, ∀ x ∈ K, ∃ p ∈ t, dist x (p : E) < r := by
  classical
  let U : K → Set E := fun p => Metric.ball (p : E) r
  have hcover : K ⊆ ⋃ p : K, U p := by
    intro x hx
    simp only [Set.mem_iUnion]
    exact ⟨⟨x, hx⟩, by simp [U, hr]⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U (fun p => Metric.isOpen_ball) hcover
  refine ⟨t, ?_⟩
  intro x hx
  have hx' : x ∈ ⋃ p ∈ t, U p := ht hx
  rcases Set.mem_iUnion₂.mp hx' with ⟨p, hp, hxball⟩
  exact ⟨p, hp, by simpa [U, Metric.mem_ball] using hxball⟩

private theorem peano_compact_uniform_modulus {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {K : Set E} (hK : IsCompact K) {f : E → F} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < r → dist (f x) (f y) < ε := by
  exact (Metric.uniformContinuousOn_iff.mp (hK.uniformContinuousOn_of_continuous hf)) ε hε

private theorem peano_compact_continuous_norm_bound {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] {K : Set E} (hK : IsCompact K)
    (f : E → F) (hf : ContinuousOn f K) :
    ∃ B : ℝ, ∀ x ∈ K, ‖f x‖ ≤ B := by
  have himage : IsCompact (f '' K) := hK.image_of_continuousOn hf
  obtain ⟨B, hball⟩ := (Metric.isBounded_iff_subset_closedBall (0 : F)).mp himage.isBounded
  refine ⟨B, ?_⟩
  intro x hx
  have hfx : f x ∈ f '' K := ⟨x, hx, rfl⟩
  have hdist := Metric.mem_closedBall.mp (hball hfx)
  simpa [dist_eq_norm] using hdist

private theorem exists_global_lipschitz_hat_approx_on_compact {E F : Type*} [MetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (hK : IsCompact K)
    (f : E → F) (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M δ : ℝ) (t : Finset K), 0 ≤ M ∧ 0 < δ ∧
      (∀ x : K, ∃ p ∈ t, dist (x : E) (p : E) < δ / 2) ∧
      LipschitzWith (peanoHatAverageLipschitz t δ f) (peanoHatAmbientAverage t δ f) ∧
      (∀ x : K, ‖peanoHatAmbientAverage t δ f (x : E) - f x‖ ≤ ε) ∧
      (∀ x : K, ‖peanoHatAmbientAverage t δ f (x : E)‖ ≤ M) := by
  obtain ⟨B, hB⟩ := peano_compact_continuous_norm_bound hK f hf
  let M : ℝ := max 0 B
  have hM : 0 ≤ M := le_max_left _ _
  obtain ⟨δ, hδ, hmod⟩ := peano_compact_uniform_modulus hK hf hε
  obtain ⟨t, hcover⟩ := peano_compact_finite_centers (r := δ / 2) hK (by linarith)
  have hcover' : ∀ x : K, ∃ p ∈ t, dist (x : E) (p : E) < δ / 2 := by
    intro x
    exact hcover (x : E) x.2
  have hclose : ∀ (x p : K), dist (x : E) (p : E) < δ → ‖f p - f x‖ ≤ ε := by
    intro x p hdist
    have hdist' : dist (p : E) (x : E) < δ := by simpa [dist_comm] using hdist
    have hfclose := hmod (p : E) p.2 (x : E) x.2 hdist'
    have hnormclose : ‖f p - f x‖ < ε := by simpa [dist_eq_norm] using hfclose
    exact le_of_lt hnormclose
  have hnorm' : ∀ p ∈ t, ‖f p‖ ≤ M := by
    intro p hp
    exact (hB p p.2).trans (le_max_right _ _)
  have hprops := peanoHatAmbientApprox_properties t f hδ hcover' hclose hnorm'
  exact ⟨M, δ, t, hM, hδ, hcover', hprops.1, hprops.2.1, hprops.2.2⟩


private theorem peano_isPicardLindelof_of_global_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ × E → E} {K : NNReal} (hg : LipschitzWith K g)
    {M R t₀ τ : ℝ} {x₀ : E} (hM : 0 ≤ M) (hR : 0 < R)
    (hτ : 0 < τ) (hMR : M * τ ≤ R) (hbound : ∀ z, ‖g z‖ ≤ M) :
    IsPicardLindelof (fun t y => g (t, y))
      (⟨t₀, by constructor <;> simp <;> linarith⟩ : Set.Icc (t₀ - τ) (t₀ + τ))
      x₀ ⟨R, hR.le⟩ 0 ⟨M, hM⟩ K := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have hslice : LipschitzWith K (fun y : E => g (t, y)) :=
      lipschitz_state_slice_of_product hg t
    exact hslice.lipschitzOnWith.mono (Set.subset_univ _)
  · intro y hy
    exact (hg.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  · intro t ht y hy
    change ‖g (t, y)‖ ≤ M
    exact hbound (t, y)
  · change M * max ((t₀ + τ) - t₀) (t₀ - (t₀ - τ)) ≤ R - 0
    rw [show (t₀ + τ) - t₀ = τ by ring, show t₀ - (t₀ - τ) = τ by ring, max_self, sub_zero]
    exact hMR

private theorem peano_fixed_point_integral_equation_of_isPicardLindelof
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Set.Icc tmin tmax} {x₀ : E}
    {a L K : NNReal}
    (hPL : IsPicardLindelof f t₀ x₀ a 0 L K) :
    ∃ β : ODE.FunSpace t₀ x₀ 0 L,
      Function.IsFixedPt
        (ODE.FunSpace.next hPL (by simp : x₀ ∈ Metric.closedBall x₀ (0 : NNReal))) β ∧
      β t₀ = x₀ ∧
      ∀ t : Set.Icc tmin tmax,
        β t = x₀ + ∫ s in (t₀ : ℝ)..(t : ℝ), f s (β.compProj s) := by
  have hx : x₀ ∈ Metric.closedBall x₀ (0 : NNReal) := by simp
  obtain ⟨β, hβ⟩ := ODE.FunSpace.exists_isFixedPt_next hPL hx
  have hfixed := (ODE.FunSpace.isFixedPt_next_iff hPL hx).mp hβ
  refine ⟨β, hβ, ?_, ?_⟩
  · simpa only [ODE.picard_apply₀] using hfixed t₀
  · intro t
    simpa only [ODE.picard_apply] using hfixed t

private theorem peano_arzela_subsequence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [T2Space E]
    {tmin tmax : ℝ} {t₀ : Set.Icc tmin tmax} {x₀ : E} {L : NNReal}
    {R : ℝ} (hcompact : IsCompact (Metric.closedBall x₀ R))
    (α : ℕ → ODE.FunSpace t₀ x₀ 0 L)
    (hTube : ∀ n (t : Set.Icc tmin tmax), α n t ∈ Metric.closedBall x₀ R) :
    ∃ z : BoundedContinuousFunction (Set.Icc tmin tmax) E, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun k => BoundedContinuousFunction.mkOfCompact
        (α (φ k)).toContinuousMap) atTop (𝓝 z) ∧
      ∀ t : Set.Icc tmin tmax, z t ∈ Metric.closedBall x₀ R := by
  letI : CompactSpace (Set.Icc tmin tmax) := isCompact_iff_compactSpace.mp isCompact_Icc
  let u : ℕ → BoundedContinuousFunction (Set.Icc tmin tmax) E :=
    fun k => BoundedContinuousFunction.mkOfCompact (α k).toContinuousMap
  let A : Set (BoundedContinuousFunction (Set.Icc tmin tmax) E) := Set.range u
  have huLip (k : ℕ) : LipschitzWith L (u k) := by
    change LipschitzWith L (fun t => α k t)
    exact (α k).lipschitzWith
  have hInS : ∀ (g : BoundedContinuousFunction (Set.Icc tmin tmax) E)
      (t : Set.Icc tmin tmax), g ∈ A → g t ∈ Metric.closedBall x₀ R := by
    intro g t hg
    rcases hg with ⟨k, rfl⟩
    exact hTube k t
  have hmod : Tendsto (fun d : ℝ => (L : ℝ) * d) (𝓝 0) (𝓝 0) := by
    convert ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (L : ℝ)) (𝓝 0) (𝓝 (L : ℝ))).mul tendsto_id) using 1 <;> simp
  have hEqui : Equicontinuous ((↑) : A → Set.Icc tmin tmax → E) := by
    apply Metric.equicontinuous_of_continuity_modulus (fun d : ℝ => (L : ℝ) * d) hmod
    intro x y g
    obtain ⟨k, hg⟩ := g.property
    change dist (g.1 x) (g.1 y) ≤ (L : ℝ) * dist x y
    rw [← hg]
    exact (huLip k).dist_le_mul x y
  have hAcompact : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall x₀ R) hcompact A hInS hEqui
  have huseq (k : ℕ) : u k ∈ closure A := subset_closure ⟨k, rfl⟩
  obtain ⟨z, hz, φ, hφ, hconv⟩ := hAcompact.tendsto_subseq huseq
  have hZball (t : Set.Icc tmin tmax) : z t ∈ Metric.closedBall x₀ R := by
    have hEval : Tendsto (fun k => u (φ k) t) atTop (𝓝 (z t)) := by
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv ε hε
      exact ⟨N, fun k hk =>
        (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt (hN k hk)⟩
    apply isClosed_closedBall.mem_of_tendsto hEval
    exact Filter.Eventually.of_forall fun k => hTube (φ k) t
  exact ⟨z, φ, hφ, hconv, hZball⟩

private theorem exists_global_lipschitz_hat_approx_on_compact_with_bound {E F : Type*}
    [MetricSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E}
    (hK : IsCompact K) (f : E → F) (hf : ContinuousOn f K) {M : ℝ}
    (hM : 0 ≤ M) (hbound : ∀ x ∈ K, ‖f x‖ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ t : Finset K,
      (∀ x : K, ∃ p ∈ t, dist (x : E) (p : E) < δ / 2) ∧
      LipschitzWith (peanoHatAverageLipschitz t δ f) (peanoHatAmbientAverage t δ f) ∧
      (∀ x : K, ‖peanoHatAmbientAverage t δ f (x : E) - f x‖ ≤ ε) ∧
      (∀ x : E, ‖peanoHatAmbientAverage t δ f x‖ ≤ M) := by
  obtain ⟨δ, hδ, hmod⟩ := peano_compact_uniform_modulus hK hf hε
  obtain ⟨t, hcover⟩ := peano_compact_finite_centers (r := δ / 2) hK (by linarith)
  have hcover' : ∀ x : K, ∃ p ∈ t, dist (x : E) (p : E) < δ / 2 := by
    intro x
    exact hcover (x : E) x.2
  have hclose : ∀ (x p : K), dist (x : E) (p : E) < δ → ‖f p - f x‖ ≤ ε := by
    intro x p hdist
    have hdist' : dist (p : E) (x : E) < δ := by simpa [dist_comm] using hdist
    have hfclose := hmod (p : E) p.2 (x : E) x.2 hdist'
    have hnormclose : ‖f p - f x‖ < ε := by simpa [dist_eq_norm] using hfclose
    exact le_of_lt hnormclose
  have hnorm' : ∀ p ∈ t, ‖f p‖ ≤ M := by
    intro p hp
    exact hbound (p : E) p.2
  have hprops := peanoHatAmbientApprox_properties t f hδ hcover' hclose hnorm'
  have hglobal := peanoHatAmbientAverage_norm_bound t f hδ hM hnorm'
  exact ⟨δ, hδ, t, hcover', hprops.1, hprops.2.1, hglobal⟩

private theorem peano_intervalIntegral_tendsto_uniform {n : ℕ} {a b : ℝ}
    {G : ℕ → ℝ → State n} {g : ℝ → State n}
    (hG : ∀ k, IntervalIntegrable (G k) MeasureTheory.volume a b)
    (hg : IntervalIntegrable g MeasureTheory.volume a b)
    (huni : TendstoUniformlyOn G g atTop (Set.uIcc a b)) :
    Tendsto (fun k => ∫ t in a..b, G k t ∂MeasureTheory.volume) atTop
      (𝓝 (∫ t in a..b, g t ∂MeasureTheory.volume)) := by
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  let T : ℝ := |b - a|
  let δ : ℝ := ε / (2 * (T + 1))
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hden : 0 < 2 * (T + 1) := by linarith
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hratio : T / (2 * (T + 1)) ≤ (1 : ℝ) / 2 := by
    apply (div_le_iff₀ hden).2
    nlinarith
  have hscaled : δ * T ≤ ε / 2 := by
    calc
      δ * T = ε * (T / (2 * (T + 1))) := by dsimp [δ]; ring
      _ ≤ ε * ((1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hratio hε.le
      _ = ε / 2 := by ring
  have hscale_lt : δ * T < ε := lt_of_le_of_lt hscaled (half_lt_self hε)
  have huniε := (Metric.tendstoUniformlyOn_iff.mp huni) δ hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 huniε
  refine ⟨N, ?_⟩
  intro k hkN
  have hk := hN k hkN
  have hbound : ∀ t ∈ Set.uIoc a b, ‖G k t - g t‖ ≤ δ := by
    intro t ht
    have htIcc : t ∈ Set.uIcc a b := uIoc_subset_uIcc ht
    have hdist : dist (G k t) (g t) < δ := by
      calc
        dist (G k t) (g t) = dist (g t) (G k t) := dist_comm _ _
        _ < δ := hk t htIcc
    exact le_of_lt (by simpa [dist_eq_norm] using hdist)
  have heq : (∫ t in a..b, G k t ∂MeasureTheory.volume) -
      (∫ t in a..b, g t ∂MeasureTheory.volume) =
      ∫ t in a..b, (G k t - g t) ∂MeasureTheory.volume :=
    (intervalIntegral.integral_sub (hG k) hg).symm
  have hdistInt : dist (∫ t in a..b, G k t ∂MeasureTheory.volume)
      (∫ t in a..b, g t ∂MeasureTheory.volume) ≤ δ * T := by
    calc
      dist (∫ t in a..b, G k t ∂MeasureTheory.volume)
          (∫ t in a..b, g t ∂MeasureTheory.volume) =
          ‖(∫ t in a..b, G k t ∂MeasureTheory.volume) -
            (∫ t in a..b, g t ∂MeasureTheory.volume)‖ := by rw [dist_eq_norm]
      _ = ‖∫ t in a..b, (G k t - g t) ∂MeasureTheory.volume‖ := congrArg norm heq
      _ ≤ δ * T := by
        simpa [T] using intervalIntegral.norm_integral_le_of_norm_le_const hbound
  exact lt_of_le_of_lt hdistInt hscale_lt

private theorem peano_integrand_tendstoUniformlyOn_cylinder {n : ℕ} {t₀ h R : ℝ} {x₀ : State n}
    {F : ℕ → ℝ × State n → State n} {f : ℝ × State n → State n}
    (p : ℕ → ℝ → State n) (pLim : ℝ → State n)
    (hQcompact : IsCompact (Icc (t₀ - h) (t₀ + h) ×ˢ Metric.closedBall x₀ R))
    (hf : ContinuousOn f (Icc (t₀ - h) (t₀ + h) ×ˢ Metric.closedBall x₀ R))
    (hF : TendstoUniformlyOn F f atTop (Icc (t₀ - h) (t₀ + h) ×ˢ Metric.closedBall x₀ R))
    (hPath : TendstoUniformlyOn (fun k (t : Icc (t₀ - h) (t₀ + h)) => p k t)
      (fun t => pLim t) atTop univ)
    (hRange : ∀ k (t : Icc (t₀ - h) (t₀ + h)), p k t ∈ Metric.closedBall x₀ R)
    (hLimRange : ∀ (t : Icc (t₀ - h) (t₀ + h)), pLim t ∈ Metric.closedBall x₀ R) :
    TendstoUniformlyOn (fun k t => F k (t, p k t)) (fun t => f (t, pLim t)) atTop
      (Icc (t₀ - h) (t₀ + h)) := by
  let Q : Set (ℝ × State n) := Icc (t₀ - h) (t₀ + h) ×ˢ Metric.closedBall x₀ R
  have hFuc : UniformContinuousOn f Q := hQcompact.uniformContinuousOn_of_continuous hf
  have hmod := Metric.uniformContinuousOn_iff.mp hFuc
  have hFε := Metric.tendstoUniformlyOn_iff.mp hF
  have hPathε := Metric.tendstoUniformlyOn_iff.mp hPath
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨δ, hδ, hmodδ⟩ := hmod (ε / 2) hε2
  filter_upwards [hFε (ε / 2) hε2, hPathε δ hδ] with k hFk hPk
  intro t ht
  have htI : t ∈ Icc (t₀ - h) (t₀ + h) := ht
  let s : Icc (t₀ - h) (t₀ + h) := ⟨t, htI⟩
  have hxk : (t, p k t) ∈ Q := ⟨htI, hRange k s⟩
  have hxLim : (t, pLim t) ∈ Q := ⟨htI, hLimRange s⟩
  have hPair : dist (t, pLim t) (t, p k t) < δ := by
    simpa only [dist_prod_same_left] using hPk s (Set.mem_univ s)
  have hMod := hmodδ (t, pLim t) hxLim (t, p k t) hxk hPair
  have hApprox := hFk (t, p k t) hxk
  calc
    dist (f (t, pLim t)) (F k (t, p k t)) ≤
        dist (f (t, pLim t)) (f (t, p k t)) + dist (f (t, p k t)) (F k (t, p k t)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hMod hApprox
    _ = ε := by ring
end


set_option maxHeartbeats 1000000 in
private theorem exists_classical_solution_of_isOpen
    {n : ℕ} {U : Set (ℝ × State n)} {f : ℝ × State n → State n} {t₀ : ℝ} {x₀ : State n}
    (hUopen : IsOpen U) (hpoint : (t₀, x₀) ∈ U) (hf : ContinuousOn f U) :
    ∃ h : ℝ, 0 < h ∧ ∃ x : ℝ → State n,
      ClassicalSolution U f (Icc (t₀ - h) (t₀ + h)) t₀ x₀ x := by
  classical
  obtain ⟨a, h₀, ha, hh₀, hCylinder⟩ := exists_compact_cylinder_subset hUopen hpoint
  let Q₀ : Set (ℝ × State n) := Icc (t₀ - h₀) (t₀ + h₀) ×ˢ Metric.closedBall x₀ a
  have hQ₀compact : IsCompact Q₀ := by
    dsimp [Q₀]
    exact isCompact_Icc.prod (isCompact_closedBall x₀ a)
  have hQ₀subset : Q₀ ⊆ U := hCylinder
  have hfQ₀ : ContinuousOn f Q₀ := hf.mono hQ₀subset
  obtain ⟨B, hB⟩ := peano_compact_continuous_norm_bound hQ₀compact f hfQ₀
  let M : ℝ := max B 0
  have hM : 0 ≤ M := le_max_right B 0
  have hbound₀ : ∀ z ∈ Q₀, ‖f z‖ ≤ M := by
    intro z hz
    exact (hB z hz).trans (le_max_left B 0)
  have hM1 : 0 < M + 1 := by linarith
  let h : ℝ := min h₀ (a / (M + 1))
  have hh : 0 < h := by
    dsimp [h]
    exact lt_min hh₀ (div_pos ha hM1)
  have hIle : t₀ - h ≤ t₀ + h := by linarith
  have hMh : M * h ≤ a := by
    calc
      M * h ≤ M * (a / (M + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM
      _ = a * (M / (M + 1)) := by ring
      _ ≤ a * 1 := mul_le_mul_of_nonneg_left (by
        apply (div_le_iff₀ hM1).2
        linarith) ha.le
      _ = a := by ring
  have hhsmall : h ≤ h₀ := by
    dsimp [h]
    exact min_le_left _ _
  let Q : Set (ℝ × State n) := Icc (t₀ - h) (t₀ + h) ×ˢ Metric.closedBall x₀ a
  have hQcompact : IsCompact Q := by
    dsimp [Q]
    exact isCompact_Icc.prod (isCompact_closedBall x₀ a)
  have hIccsmall : Icc (t₀ - h) (t₀ + h) ⊆ Icc (t₀ - h₀) (t₀ + h₀) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2, hhsmall]
  have hQsmallsubset : Q ⊆ Q₀ := by
    rintro ⟨t, x⟩ hz
    rcases mem_prod.mp hz with ⟨ht, hx⟩
    exact mem_prod.mpr ⟨hIccsmall ht, hx⟩
  have hQsubset : Q ⊆ U := hQsmallsubset.trans hQ₀subset
  have hfQ : ContinuousOn f Q := hf.mono hQsubset
  have hbound : ∀ z ∈ Q, ‖f z‖ ≤ M := by
    intro z hz
    exact hbound₀ z (hQsmallsubset hz)
  have ht0 : (t₀ : ℝ) ∈ Icc (t₀ - h) (t₀ + h) := by
    constructor <;> linarith
  let t₀I : Set.Icc (t₀ - h) (t₀ + h) := ⟨t₀, ht0⟩
  let speed : NNReal := ⟨M, hM⟩
  let eps : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have heps (k : ℕ) : 0 < eps k := by
    dsimp [eps]
    positivity
  have hApproxExists (k : ℕ) :
      ∃ δ > 0, ∃ centers : Finset Q,
        (∀ x : Q, ∃ p ∈ centers, dist (x : ℝ × State n) (p : ℝ × State n) < δ / 2) ∧
        LipschitzWith (peanoHatAverageLipschitz centers δ f) (peanoHatAmbientAverage centers δ f) ∧
        (∀ x : Q, ‖peanoHatAmbientAverage centers δ f (x : ℝ × State n) - f x‖ ≤ eps k) ∧
        (∀ x : ℝ × State n, ‖peanoHatAmbientAverage centers δ f x‖ ≤ M) := by
    exact exists_global_lipschitz_hat_approx_on_compact_with_bound
      hQcompact f hfQ hM hbound (heps k)
  choose δ hδ centers hcover hLip hApprox hNorm using hApproxExists
  let F : ℕ → ℝ × State n → State n := fun k z =>
    peanoHatAmbientAverage (centers k) (δ k) f z
  have hFLip (k : ℕ) :
      LipschitzWith (peanoHatAverageLipschitz (centers k) (δ k) f) (F k) := by
    simpa [F] using hLip k
  have hFbound (k : ℕ) : ∀ z : ℝ × State n, ‖F k z‖ ≤ M := by
    simpa [F] using hNorm k
  have hFapprox (k : ℕ) : ∀ z ∈ Q, ‖F k z - f z‖ ≤ eps k := by
    simpa [F] using hApprox k
  have hF : TendstoUniformlyOn F f atTop Q := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hevent : ∀ᶠ k : ℕ in atTop, eps k < ε := by
      have hlim : Tendsto eps atTop (𝓝 0) := by
        simpa [eps] using
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0))
      have hball := hlim.eventually (Metric.ball_mem_nhds 0 hε)
      filter_upwards [hball] with k hk
      simpa [Metric.mem_ball, dist_eq_norm, Real.norm_eq_abs, abs_of_pos (heps k)] using hk
    filter_upwards [hevent] with k hk
    intro z hz
    calc
      dist (f z) (F k z) = dist (F k z) (f z) := dist_comm _ _
      _ = ‖F k z - f z‖ := by rw [dist_eq_norm]
      _ ≤ eps k := hFapprox k z hz
      _ < ε := hk
  let PLK (k : ℕ) : NNReal := peanoHatAverageLipschitz (centers k) (δ k) f
  have hPL (k : ℕ) : IsPicardLindelof (fun t y => F k (t, y)) t₀I x₀ ⟨a, ha.le⟩ 0 speed (PLK k) := by
    simpa [t₀I, speed, PLK] using
      (peano_isPicardLindelof_of_global_lipschitz (hFLip k) hM ha hh hMh (hFbound k))
  have hβ (k : ℕ) : ∃ β : ODE.FunSpace t₀I x₀ 0 speed,
      ∀ t : Set.Icc (t₀ - h) (t₀ + h),
        β t = x₀ + ∫ s in (t₀ : ℝ)..(t : ℝ), F k (s, β.compProj s) := by
    obtain ⟨β, _, _, hβ⟩ := peano_fixed_point_integral_equation_of_isPicardLindelof (hPL k)
    exact ⟨β, hβ⟩
  choose α hαeq using hβ
  have hTube : ∀ k (t : Set.Icc (t₀ - h) (t₀ + h)), α k t ∈ Metric.closedBall x₀ a := by
    intro k t
    exact (α k).mem_closedBall (hPL k).mul_max_le
  have hballcompact : IsCompact (Metric.closedBall x₀ a) := isCompact_closedBall x₀ a
  obtain ⟨z, φ, hφ, hconv, hZball⟩ := peano_arzela_subsequence hballcompact α hTube
  letI : CompactSpace (Set.Icc (t₀ - h) (t₀ + h)) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let u : ℕ → BoundedContinuousFunction (Set.Icc (t₀ - h) (t₀ + h)) (State n) :=
    fun k => BoundedContinuousFunction.mkOfCompact (α k).toContinuousMap
  have hPath : TendstoUniformlyOn
      (fun k (t : Set.Icc (t₀ - h) (t₀ + h)) => (α (φ k)).compProj t)
      (fun t => z (Set.projIcc (t₀ - h) (t₀ + h) hIle (t : ℝ))) atTop Set.univ := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv ε hε
    have hN' (k : ℕ) (hkN : N ≤ k) (t : Set.Icc (t₀ - h) (t₀ + h)) (ht : t ∈ Set.univ) :
        dist (z (Set.projIcc (t₀ - h) (t₀ + h) hIle (t : ℝ))) ((α (φ k)).compProj t) < ε := by
      have hp := (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt (hN k hkN)
      simpa [u, dist_comm, ODE.FunSpace.compProj_val, Set.projIcc_val] using hp
    exact Filter.eventually_atTop.2 ⟨N, hN'⟩
  let p : ℕ → ℝ → State n := fun k t => (α (φ k)).compProj t
  let pLim : ℝ → State n := fun t => z (Set.projIcc (t₀ - h) (t₀ + h) hIle t)
  have hRange : ∀ k (t : Set.Icc (t₀ - h) (t₀ + h)), p k t ∈ Metric.closedBall x₀ a := by
    intro k t
    simpa [p, ODE.FunSpace.compProj_val] using hTube (φ k) t
  have hLimRange : ∀ t : Set.Icc (t₀ - h) (t₀ + h), pLim t ∈ Metric.closedBall x₀ a := by
    intro t
    change z (Set.projIcc (t₀ - h) (t₀ + h) hIle (t : ℝ)) ∈ Metric.closedBall x₀ a
    exact hZball (Set.projIcc (t₀ - h) (t₀ + h) hIle (t : ℝ))
  have hFsub : TendstoUniformlyOn (fun k => F (φ k)) f atTop Q := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.mp hF) ε hε)
    have hgrow (k : ℕ) : k ≤ φ k := by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hφ (Nat.lt_succ_self k)))
    filter_upwards [Filter.eventually_atTop.2 ⟨N, fun k hk => hN (φ k) (le_trans hk (hgrow k))⟩] with k hk
    exact hk
  have hComp := peano_integrand_tendstoUniformlyOn_cylinder p pLim hQcompact hfQ hFsub hPath hRange hLimRange
  let g : ℝ → State n := fun t => f ((Set.projIcc (t₀ - h) (t₀ + h) hIle t : Set.Icc (t₀ - h) (t₀ + h)), pLim t)
  have hprojCont : Continuous (fun t : ℝ => Set.projIcc (t₀ - h) (t₀ + h) hIle t) := continuous_projIcc
  have hpLimCont : Continuous pLim := z.continuous.comp hprojCont
  have hpair : Continuous (fun t : ℝ =>
      (((Set.projIcc (t₀ - h) (t₀ + h) hIle t : Set.Icc (t₀ - h) (t₀ + h)) : ℝ), pLim t)) :=
    continuous_prodMk.mpr ⟨continuous_subtype_val.comp hprojCont, hpLimCont⟩
  have hmap : MapsTo (fun t : ℝ =>
      (((Set.projIcc (t₀ - h) (t₀ + h) hIle t : Set.Icc (t₀ - h) (t₀ + h)) : ℝ), pLim t)) univ Q := by
    intro t ht
    change (((Set.projIcc (t₀ - h) (t₀ + h) hIle t : Set.Icc (t₀ - h) (t₀ + h)) : ℝ) ∈
      Icc (t₀ - h) (t₀ + h)) ∧ pLim t ∈ Metric.closedBall x₀ a
    exact ⟨(Set.projIcc (t₀ - h) (t₀ + h) hIle t).property,
      hZball (Set.projIcc (t₀ - h) (t₀ + h) hIle t)⟩
  have hgComp : ContinuousOn (fun t : ℝ =>
      f (((Set.projIcc (t₀ - h) (t₀ + h) hIle t : Set.Icc (t₀ - h) (t₀ + h)) : ℝ), pLim t)) univ :=
    hfQ.comp hpair.continuousOn hmap
  have hgCont : Continuous g := by
    apply continuousOn_univ.mp
    simpa [g] using hgComp
  let G : ℕ → ℝ → State n := fun k s => F (φ k) (s, (α (φ k)).compProj s)
  have hGint (k : ℕ) (t : Set.Icc (t₀ - h) (t₀ + h)) :
      IntervalIntegrable (G k) MeasureTheory.volume t₀ t := by
    simpa [G] using ODE.FunSpace.intervalIntegrable_comp_compProj (hPL (φ k)) (α (φ k)) t
  have hIrange (t : Set.Icc (t₀ - h) (t₀ + h)) : Set.uIcc t₀ t ⊆ Icc (t₀ - h) (t₀ + h) := by
    exact uIcc_subset_Icc ht0 t.property
  have hGuniform (t : Set.Icc (t₀ - h) (t₀ + h)) :
      TendstoUniformlyOn G g atTop (Set.uIcc t₀ t) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hCompε := (Metric.tendstoUniformlyOn_iff.mp hComp) ε hε
    filter_upwards [hCompε] with k hk s hs
    have hsI := hIrange t hs
    have hp := hk s hsI
    have hgEq : g s = f (s, pLim s) := by
      simp [g, pLim, Set.projIcc_of_mem (by linarith) hsI]
    simpa [G, p, hgEq] using hp
  have hLimitEq : ∀ t : Set.Icc (t₀ - h) (t₀ + h),
      z t = x₀ + ∫ s in (t₀ : ℝ)..(t : ℝ), g s := by
    intro t
    have hPathEval : Tendsto (fun k => α (φ k) t) atTop (𝓝 (z t)) := by
      apply Metric.tendsto_atTop.mpr
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hconv ε hε
      refine ⟨N, ?_⟩
      intro k hk
      have hp := (BoundedContinuousFunction.dist_coe_le_dist t).trans_lt (hN k hk)
      simpa [u] using hp
    have hInt := peano_intervalIntegral_tendsto_uniform (fun k => hGint k t)
      (hgCont.intervalIntegrable t₀ t) (hGuniform t)
    have hRhs : Tendsto (fun k => x₀ + ∫ s in (t₀ : ℝ)..(t : ℝ), G k s) atTop
        (𝓝 (x₀ + ∫ s in (t₀ : ℝ)..(t : ℝ), g s)) := tendsto_const_nhds.add hInt
    have hEqSeq : (fun k => α (φ k) t) =
        (fun k => x₀ + ∫ s in (t₀ : ℝ)..(t : ℝ), G k s) := by
      funext k
      exact hαeq (φ k) t
    rw [hEqSeq] at hPathEval
    exact tendsto_nhds_unique hPathEval hRhs
  let x : ℝ → State n := fun t => x₀ + ∫ s in (t₀ : ℝ)..t, g s
  have hxEq (t : Set.Icc (t₀ - h) (t₀ + h)) : x t = z t := by
    dsimp [x]
    exact (hLimitEq t).symm
  have hxDeriv (t : ℝ) : HasDerivAt x (g t) t := by
    have hIntDeriv := intervalIntegral.integral_hasDerivAt_right
      (hgCont.intervalIntegrable t₀ t)
      hgCont.aestronglyMeasurable.stronglyMeasurableAtFilter hgCont.continuousAt
    simpa [x] using hIntDeriv.const_add x₀
  have hxDerivEq : deriv x = g := by
    funext t
    exact (hxDeriv t).deriv
  have hxContDiff : ContDiff ℝ 1 x := by
    apply contDiff_one_iff_deriv.mpr
    constructor
    · intro t
      exact (hxDeriv t).differentiableAt
    · simpa [hxDerivEq] using hgCont
  refine ⟨h, hh, x, ?_⟩
  change OrdConnected (Icc (t₀ - h) (t₀ + h)) ∧
    (∃ s ∈ Icc (t₀ - h) (t₀ + h), ∃ t ∈ Icc (t₀ - h) (t₀ + h), s < t) ∧
    t₀ ∈ Icc (t₀ - h) (t₀ + h) ∧ x t₀ = x₀ ∧
    (∀ t ∈ Icc (t₀ - h) (t₀ + h), (t, x t) ∈ U) ∧
    ContDiffOn ℝ 1 x (Icc (t₀ - h) (t₀ + h)) ∧
    ∀ t ∈ Icc (t₀ - h) (t₀ + h), HasDerivWithinAt x (f (t, x t)) (Icc (t₀ - h) (t₀ + h)) t
  refine ⟨ordConnected_Icc, ?_, ?_, ?_, ?_, hxContDiff.contDiffOn, ?_⟩
  · refine ⟨t₀ - h, ?_, t₀ + h, ?_, by linarith⟩ <;> constructor <;> linarith
  · exact ht0
  · simp [x]
  · intro t ht
    have hstate : x t ∈ Metric.closedBall x₀ a := by
      rw [hxEq ⟨t, ht⟩]
      exact hZball ⟨t, ht⟩
    exact hQsubset ⟨ht, hstate⟩
  · intro t ht
    let tI : Set.Icc (t₀ - h) (t₀ + h) := ⟨t, ht⟩
    have hfield : g t = f (t, x t) := by
      have hproj : Set.projIcc (t₀ - h) (t₀ + h) hIle t = tI :=
        Set.projIcc_of_mem (by linarith) ht
      simp only [g, pLim, hproj]
      rw [← hxEq tI]
    simpa [hfield] using (hxDeriv t).hasDerivWithinAt

@[book_ref "de-ode-peano"]
theorem peano_local_existence
    {n : ℕ} {D : Set (ℝ × State n)} {f : ℝ × State n → State n} {t₀ : ℝ} {x₀ : State n}
    (hneighborhood : ∃ U : Set (ℝ × State n), IsOpen U ∧ (t₀, x₀) ∈ U ∧
      U ⊆ D ∧ ContinuousOn f U) :
    ∃ h : ℝ, 0 < h ∧ ∃ x : ℝ → State n,
      ClassicalSolution D f (Icc (t₀ - h) (t₀ + h)) t₀ x₀ x := by
  rcases hneighborhood with ⟨U, hUopen, hpoint, hUD, hf⟩
  obtain ⟨h, hh, x, hsolution⟩ := exists_classical_solution_of_isOpen hUopen hpoint hf
  refine ⟨h, hh, x, ?_⟩
  rcases hsolution with ⟨hOrd, hnontrivial, hinitmem, hinit, hmem, hC1, hderiv⟩
  exact ⟨hOrd, hnontrivial, hinitmem, hinit, fun t ht => hUD (hmem t ht), hC1, hderiv⟩

end DifferentialEquations.OrdinaryDifferentialEquations

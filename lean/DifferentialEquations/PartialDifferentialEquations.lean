module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace DifferentialEquations.PartialDifferentialEquations

open scoped Distributions

/-- A linear transport characteristic starts at the prescribed point and follows the velocity field. -/
@[book_ref "de-pde-def-characteristics"]
def IsLinearTransportCharacteristic {d : ℕ}
    (I : Set ℝ) (b : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (X : ℝ → EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ∈ I ∧ X 0 = ξ ∧ ∀ s ∈ I, HasDerivAt X (b (X s) s) s

/-- Hadamard well-posedness for a data-to-solution relation and its solution map. -/
@[book_ref "de-pde-wellposed-definition"]
def IsWellPosed (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    (solves : X → Y → Prop) (solution : X → Y) : Prop :=
  (∀ x, ∃! y, solves x y) ∧ (∀ x, solves x (solution x)) ∧ Continuous solution

/-- The mechanical energy of a one-dimensional wave, with kinetic and elastic terms. -/
@[book_ref "de-pde-def-wave-energy"]
noncomputable def waveEnergy (L c : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..L,
    (deriv (fun s : ℝ => u s t) x) ^ 2 + c ^ 2 * (deriv (fun s : ℝ => u x s) t) ^ 2

/-- Harmonicity on an open subset of a finite-dimensional Euclidean space. -/
@[book_ref "de-pde-def-harmonic"]
def IsHarmonicOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Set E) (u : E → ℝ) : Prop :=
  IsOpen Ω ∧ InnerProductSpace.HarmonicOnNhd u Ω

/-- A distribution is a continuous linear functional on the smooth compactly supported test functions. -/
@[book_ref "de-pde-distribution-definition"]
def DistributionOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : TopologicalSpace.Opens E) : Type _ := _root_.Distribution Ω ℝ ⊤


/-- The constant-speed transport of the Gaussian initial profile. -/
@[book_ref "de-pde-transport-example"]
noncomputable def transportGaussian (c x t : ℝ) : ℝ := Real.exp (-(x - c * t) ^ 2)

/-- The Gaussian profile is smooth at every time. -/
@[book_ref "de-pde-transport-example"]
theorem transportGaussian_smooth (c : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => transportGaussian c p.1 p.2) := by
  dsimp [transportGaussian]
  fun_prop

/-- The constant-speed characteristic carries the initial Gaussian value unchanged. -/
@[book_ref "de-pde-transport-example"]
theorem transportGaussian_along_characteristic (c ξ t : ℝ) :
    transportGaussian c (ξ + c * t) t = Real.exp (-ξ ^ 2) := by
  simp only [transportGaussian]
  congr 1
  congr 1
  ring

/-- The Gaussian transport has the prescribed initial profile. -/
@[book_ref "de-pde-transport-example"]
theorem transportGaussian_initial (c x : ℝ) :
    transportGaussian c x 0 = Real.exp (-x ^ 2) := by
  simp [transportGaussian]

/-- The explicit solution of `u_t + 2 u_x = x` with initial datum `g`. -/
@[book_ref "de-pde-ex01"]
def transportWithSourceSolution (g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  g (x - 2 * t) + x * t - t ^ 2

/-- Along the source-transport characteristic, the solution equals its initial value plus the source integral. -/
@[book_ref "de-pde-ex01"]
theorem transportWithSource_characteristic (g : ℝ → ℝ) (_hg : ContDiff ℝ 1 g) (ξ t : ℝ) :
    transportWithSourceSolution g (ξ + 2 * t) t = g ξ + ξ * t + t ^ 2 := by
  have h : ξ + 2 * t - 2 * t = ξ := by ring
  simp only [transportWithSourceSolution, h]
  ring

/-- The source-transport solution attains the prescribed initial data. -/
@[book_ref "de-pde-ex01"]
theorem transportWithSource_initial (g : ℝ → ℝ) (_hg : ContDiff ℝ 1 g) (x : ℝ) :
    transportWithSourceSolution g x 0 = g x := by
  simp [transportWithSourceSolution]

/-- A `C¹` initial profile gives a `C¹` source-transport solution. -/
@[book_ref "de-pde-ex01"]
theorem transportWithSource_contDiff (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => transportWithSourceSolution g p.1 p.2) := by
  dsimp [transportWithSourceSolution]
  fun_prop

/-- Continuous initial data remain continuous under the source-transport formula. -/
@[book_ref "de-pde-ex01"]
theorem transportWithSource_continuous (g : ℝ → ℝ) (hg : Continuous g) :
    Continuous (fun p : ℝ × ℝ => transportWithSourceSolution g p.1 p.2) := by
  dsimp [transportWithSourceSolution]
  fun_prop

/-- Direct differentiation verifies that the source-transport formula solves its PDE. -/
@[book_ref "de-pde-ex01"]
theorem transportWithSource_solves (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (x t : ℝ) :
    deriv (fun s : ℝ => transportWithSourceSolution g x s) t +
      2 * deriv (fun s : ℝ => transportWithSourceSolution g s t) x = x := by
  have hargX : HasDerivAt (fun s : ℝ => s - 2 * t) 1 x := by
    convert (hasDerivAt_id x).sub (hasDerivAt_const x (2 * t)) using 1
    all_goals first | (funext s; rfl) | ring
  have hargT : HasDerivAt (fun s : ℝ => x - 2 * s) (-2) t := by
    have hmul : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using HasDerivAt.const_mul (2 : ℝ) (hasDerivAt_id t)
    convert (hasDerivAt_const t x).sub hmul using 1
    all_goals ring
  have hgx : DifferentiableAt ℝ g (x - 2 * t) := hg.differentiable_one (x - 2 * t)
  have hgt : DifferentiableAt ℝ g (x - 2 * t) := hg.differentiable_one (x - 2 * t)
  have hcompX := hgx.hasDerivAt.comp x hargX
  have hcompT := hgt.hasDerivAt.comp t hargT
  have hlinearX : HasDerivAt (fun s : ℝ => s * t) t x := by
    simpa using (hasDerivAt_id x).mul_const t
  have hconstX : HasDerivAt (fun _ : ℝ => t ^ 2) 0 x := hasDerivAt_const x (t ^ 2)
  have hsolutionX : HasDerivAt (fun s : ℝ => transportWithSourceSolution g s t)
      (deriv g (x - 2 * t) + t) x := by
    convert hcompX.add (hlinearX.sub hconstX) using 1
    · funext s
      simp [transportWithSourceSolution, Function.comp_def, mul_comm]
      ring
    · ring
  have hlinearT : HasDerivAt (fun s : ℝ => x * s) x t := by
    simpa using HasDerivAt.const_mul x (hasDerivAt_id t)
  have hsquareT : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    convert (hasDerivAt_id t).pow 2 using 1
    · funext s
      rfl
    · norm_num [id]
  have hsolutionT : HasDerivAt (fun s : ℝ => transportWithSourceSolution g x s)
      (-2 * deriv g (x - 2 * t) + (x - 2 * t)) t := by
    convert hcompT.add (hlinearT.sub hsquareT) using 1
    · funext s
      simp [transportWithSourceSolution, Function.comp_def]
      ring
    · ring
  rw [hsolutionX.deriv, hsolutionT.deriv]
  ring

/-- The second Dirichlet eigenmode of the heat equation on an interval. -/
@[book_ref "de-pde-heat-example"]
noncomputable def singleHeatMode (L κ x t : ℝ) : ℝ :=
  Real.exp (-κ * (2 * Real.pi / L) ^ 2 * t) * Real.sin ((2 * Real.pi / L) * x)

/-- The explicit single heat mode is smooth in space and time. -/
theorem singleHeatMode_smooth (L κ : ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => singleHeatMode L κ p.1 p.2) := by
  dsimp [singleHeatMode]
  fun_prop

/-- Time differentiation multiplies the heat mode by its negative eigenvalue. -/
theorem singleHeatMode_time_deriv (L κ x t : ℝ) :
    deriv (fun s : ℝ => singleHeatMode L κ x s) t =
      (-κ * (2 * Real.pi / L) ^ 2) * singleHeatMode L κ x t := by
  dsimp [singleHeatMode]
  have harg : HasDerivAt (fun s : ℝ => (-κ * (2 * Real.pi / L) ^ 2) * s)
      (-κ * (2 * Real.pi / L) ^ 2) t :=
    by
      convert HasDerivAt.const_mul (-κ * (2 * Real.pi / L) ^ 2) (hasDerivAt_id t) using 1
      all_goals first | (funext s; rfl) | ring
  have h := harg.exp |>.mul_const (Real.sin ((2 * Real.pi / L) * x))
  calc
    deriv (fun s : ℝ => Real.exp ((-κ * (2 * Real.pi / L) ^ 2) * s) *
        Real.sin ((2 * Real.pi / L) * x)) t =
        (Real.exp ((-κ * (2 * Real.pi / L) ^ 2) * t) *
          (-κ * (2 * Real.pi / L) ^ 2)) * Real.sin ((2 * Real.pi / L) * x) := h.deriv
    _ = (-κ * (2 * Real.pi / L) ^ 2) *
        (Real.exp ((-κ * (2 * Real.pi / L) ^ 2) * t) * Real.sin ((2 * Real.pi / L) * x)) := by ring

/-- Space differentiation of a heat mode gives its sine-mode eigenfunction derivative. -/
theorem singleHeatMode_space_deriv (L κ x t : ℝ) :
    deriv (fun s : ℝ => singleHeatMode L κ s t) x =
      (2 * Real.pi / L) * Real.exp (-κ * (2 * Real.pi / L) ^ 2 * t) *
        Real.cos ((2 * Real.pi / L) * x) := by
  dsimp [singleHeatMode]
  have harg : HasDerivAt (fun s : ℝ => (2 * Real.pi / L) * s) (2 * Real.pi / L) x :=
    by simpa using HasDerivAt.const_mul (2 * Real.pi / L) (hasDerivAt_id x)
  have h := HasDerivAt.const_mul (Real.exp (-κ * (2 * Real.pi / L) ^ 2 * t)) harg.sin
  calc
    deriv (fun s : ℝ => Real.exp (-κ * (2 * Real.pi / L) ^ 2 * t) *
        Real.sin ((2 * Real.pi / L) * s)) x =
        Real.exp (-κ * (2 * Real.pi / L) ^ 2 * t) *
          (Real.cos ((2 * Real.pi / L) * x) * (2 * Real.pi / L)) := h.deriv
    _ = (2 * Real.pi / L) * Real.exp (-κ * (2 * Real.pi / L) ^ 2 * t) *
        Real.cos ((2 * Real.pi / L) * x) := by ring

/-- The second space derivative has the Dirichlet eigenvalue `-(2π/L)^2`. -/
theorem singleHeatMode_second_space_deriv (L κ x t : ℝ) :
    deriv (fun s : ℝ => deriv (fun y : ℝ => singleHeatMode L κ y t) s) x =
      -(2 * Real.pi / L) ^ 2 * singleHeatMode L κ x t := by
  let lam : ℝ := 2 * Real.pi / L
  have hfirst : (fun s : ℝ => deriv (fun y : ℝ => singleHeatMode L κ y t) s) =
      fun s => lam * Real.exp (-κ * lam ^ 2 * t) * Real.cos (lam * s) := by
    funext s
    simpa [lam] using singleHeatMode_space_deriv L κ s t
  rw [hfirst]
  have harg : HasDerivAt (fun s : ℝ => lam * s) lam x :=
    by simpa using HasDerivAt.const_mul lam (hasDerivAt_id x)
  have h := HasDerivAt.const_mul (lam * Real.exp (-κ * lam ^ 2 * t)) harg.cos
  calc
    deriv (fun s : ℝ => lam * Real.exp (-κ * lam ^ 2 * t) * Real.cos (lam * s)) x =
        (lam * Real.exp (-κ * lam ^ 2 * t)) * (-Real.sin (lam * x) * lam) := h.deriv
    _ = -(2 * Real.pi / L) ^ 2 * singleHeatMode L κ x t := by
      simp [singleHeatMode, lam]
      ring

/-- Direct differentiation verifies the heat equation for the single mode. -/
@[book_ref "de-pde-heat-example"]
theorem singleHeatMode_solves (L κ : ℝ) (_hL : 0 < L) (_hκ : 0 < κ) (x t : ℝ) :
    deriv (fun s : ℝ => singleHeatMode L κ x s) t =
      κ * deriv (fun s : ℝ => deriv (fun y : ℝ => singleHeatMode L κ y t) s) x := by
  rw [singleHeatMode_time_deriv, singleHeatMode_second_space_deriv]
  ring

/-- The single heat mode vanishes at both Dirichlet endpoints. -/
@[book_ref "de-pde-heat-example"]
theorem singleHeatMode_boundary (L κ t : ℝ) (hL : 0 < L) (_hκ : 0 < κ) :
    singleHeatMode L κ 0 t = 0 ∧ singleHeatMode L κ L t = 0 := by
  constructor
  · simp [singleHeatMode]
  · have h : (2 * Real.pi / L) * L = 2 * Real.pi := by field_simp [ne_of_gt hL]
    simp [singleHeatMode, h]

/-- For positive length and diffusivity, the second mode is a smooth classical heat solution. -/
@[book_ref "de-pde-heat-example"]
theorem singleHeatMode_classical (L κ : ℝ) (hL : 0 < L) (hκ : 0 < κ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ => singleHeatMode L κ p.1 p.2) ∧
    (∀ x t, deriv (fun s : ℝ => singleHeatMode L κ x s) t =
      κ * deriv (fun s : ℝ => deriv (fun y : ℝ => singleHeatMode L κ y t) s) x) ∧
    (∀ t, singleHeatMode L κ 0 t = 0 ∧ singleHeatMode L κ L t = 0) := by
  refine ⟨singleHeatMode_smooth L κ, ?_, ?_⟩
  · intro x t
    exact singleHeatMode_solves L κ hL hκ x t
  · intro t
    exact singleHeatMode_boundary L κ t hL hκ

/-- Lax–Milgram for a real Hilbert space, including its norm estimate. -/
@[book_ref "de-pde-thm-lax-milgram"]
theorem laxMilgramReal {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] (B : V →L[ℝ] V →L[ℝ] ℝ) (F : V →L[ℝ] ℝ)
    (M α : ℝ) (_hbound : ∀ u v, |B u v| ≤ M * ‖u‖ * ‖v‖) (hα : 0 < α)
    (hcoercive : ∀ v, α * ‖v‖ * ‖v‖ ≤ B v v) :
    ∃! u : V, (∀ v, B u v = F v) ∧ ‖u‖ ≤ ‖F‖ / α := by
  let hB : IsCoercive B := ⟨α, hα, hcoercive⟩
  let y : V := (InnerProductSpace.toDual ℝ V).symm F
  let A : V ≃L[ℝ] V := hB.continuousLinearEquivOfBilin
  let u : V := A.symm y
  have huEq : ∀ v, B u v = F v := by
    intro v
    calc
      B u v = inner ℝ (A u) v := (hB.continuousLinearEquivOfBilin_apply u v).symm
      _ = inner ℝ y v := by simp [A, u]
      _ = F v := by simp [y]
  have huBound : ‖u‖ ≤ ‖F‖ / α := by
    have hFu : F u ≤ ‖F‖ * ‖u‖ := by
      exact (le_trans (le_abs_self (F u)) (by simpa [Real.norm_eq_abs] using F.le_opNorm u))
    by_cases hu : ‖u‖ = 0
    · simpa [hu] using div_nonneg (norm_nonneg F) hα.le
    · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu)
      have hprod : α * ‖u‖ * ‖u‖ ≤ ‖F‖ * ‖u‖ := by
        calc
          α * ‖u‖ * ‖u‖ ≤ B u u := hcoercive u
          _ = F u := huEq u
          _ ≤ ‖F‖ * ‖u‖ := hFu
      have hdiv : (α * ‖u‖ * ‖u‖) / ‖u‖ ≤ ‖F‖ := (div_le_iff₀ hupos).2 hprod
      have hcancel : α * ‖u‖ ≤ ‖F‖ := by
        calc
          α * ‖u‖ = (α * ‖u‖ * ‖u‖) / ‖u‖ := by field_simp [hu]
          _ ≤ ‖F‖ := hdiv
      have hcancel' : ‖u‖ * α ≤ ‖F‖ := by nlinarith [hcancel]
      exact (le_div_iff₀ hα).2 hcancel'
  refine ExistsUnique.intro u ⟨huEq, huBound⟩ ?_
  intro v hv
  apply A.injective
  have hvA : A v = y := by
    apply ext_inner_right ℝ
    intro w
    calc
      inner ℝ (A v) w = B v w := hB.continuousLinearEquivOfBilin_apply v w
      _ = F w := hv.1 w
      _ = inner ℝ y w := by simp [y]
  calc
    A v = y := hvA
    _ = A u := by simp [A, u]

end DifferentialEquations.PartialDifferentialEquations

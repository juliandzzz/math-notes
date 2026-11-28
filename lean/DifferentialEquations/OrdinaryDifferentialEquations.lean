module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic
public import Mathlib
public meta import WebMeta



@[expose]
public section

/-!
# Checked elementary companions for Differential Equations and Dynamical Systems

These declarations formalize exact derivatives and algebraic identities used in
the ODE and PDE Parts (`notes/parts/08-differential-equations/`, `notes/parts/08-differential-equations/`). They
illustrate how a
proof assistant checks selected finite calculations; they do not formalize the
analytic existence, uniqueness, PDE regularity, or optimal-control theorems in
the course.
-/

namespace DifferentialEquations.OrdinaryDifferentialEquations

-- BEGIN: de-lean-ode
/-- The exponential is a classical solution of `u' = u`. -/
theorem exponential_solves_unit_growth (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp s) (Real.exp t) t := by
  simpa using Real.hasDerivAt_exp t

/-- The same solution has the initial value `u(0) = 1`. -/
theorem exponential_initial_value : Real.exp 0 = 1 := by
  simp
-- END: de-lean-ode

-- BEGIN: de-lean-transport
/-- The characteristic coordinate `x - c t` is constant along `x = x₀ + c t`.
This is the algebraic part of the transport-characteristic construction. -/
theorem transport_characteristic_coordinate (x₀ c t : ℝ) :
    (x₀ + c * t) - c * t = x₀ := by
  ring
-- END: de-lean-transport

-- BEGIN: de-lean-hamiltonian
/-- For `q' = p`, `p' = -q`, the chain-rule expression for the derivative of
`(q² + p²)/2` vanishes. The hypotheses encode the vector field; the lemma
checks the resulting algebraic cancellation. -/
theorem oscillator_energy_balance (q p qdot pdot : ℝ)
    (hq : qdot = p) (hp : pdot = -q) :
    q * qdot + p * pdot = 0 := by
  rw [hq, hp]
  ring
-- END: de-lean-hamiltonian

-- BEGIN: de-lean-variation
/-- The finite-dimensional quadratic cost `(x - a)²` is nonnegative. -/
theorem quadratic_cost_nonnegative (x a : ℝ) : 0 ≤ (x - a) ^ 2 := by
  positivity

/-- Its unique zero, hence its unique minimum, occurs at the target `a`. -/
theorem quadratic_cost_zero_iff (x a : ℝ) : (x - a) ^ 2 = 0 ↔ x = a := by
  constructor
  · intro h
    have hmul : (x - a) * (x - a) = 0 := by simpa [pow_two] using h
    rcases mul_eq_zero.mp hmul with hsub | hsub
    · exact sub_eq_zero.mp hsub
    · exact sub_eq_zero.mp hsub
  · rintro rfl
    simp
-- END: de-lean-variation

end DifferentialEquations.OrdinaryDifferentialEquations



@[expose] public section

namespace DifferentialEquations.OrdinaryDifferentialEquations

open Set Filter
open scoped Topology

/-- The state space of an `n`-dimensional real ODE, with its Euclidean norm. -/
abbrev State (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A classical solution on an interval, including one-sided endpoint derivatives.
The derivative is taken within the interval, so the condition also applies at its endpoints. -/
@[book_ref "de-ode-def-classical"]
def ClassicalSolution {n : ℕ} (D : Set (ℝ × State n))
    (f : ℝ × State n → State n) (I : Set ℝ) (t₀ : ℝ) (x₀ : State n)
    (x : ℝ → State n) : Prop :=
  OrdConnected I ∧ (∃ s ∈ I, ∃ t ∈ I, s < t) ∧ t₀ ∈ I ∧ x t₀ = x₀ ∧
    (∀ t ∈ I, (t, x t) ∈ D) ∧ ContDiffOn ℝ 1 x I ∧
    ∀ t ∈ I, HasDerivWithinAt x (f (t, x t)) I t

/-- Local well-posedness on one common compact interval, including uniqueness among all
classical solutions and continuity of the solution map in the supremum norm. -/
@[book_ref "de-ode-wellposed"]
def LocallyWellPosed {n : ℕ} (D : Set (ℝ × State n))
    (f : ℝ × State n → State n) (t₀ : ℝ) (x₀ : State n) : Prop :=
  ∃ h δ₀ : ℝ, 0 < h ∧ 0 < δ₀ ∧
    let I := Set.Icc (t₀ - h) (t₀ + h)
    ∃ solution : State n → ℝ → State n,
      (∀ y₀, ‖y₀ - x₀‖ < δ₀ → ClassicalSolution D f I t₀ y₀ (solution y₀)) ∧
      (∀ y₀, ‖y₀ - x₀‖ < δ₀ → ∀ y, ClassicalSolution D f I t₀ y₀ y →
        ∀ t ∈ I, y t = solution y₀ t) ∧
      (∀ ε > 0, ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧ ∀ y₀, ‖y₀ - x₀‖ < δ →
        ∀ t ∈ I, ‖solution y₀ t - solution x₀ t‖ < ε)

/-- Uniform state-Lipschitz continuity on a compact cylinder around every point of the domain. -/
@[book_ref "de-ode-def-lipschitz"]
def LocallyLipschitzInState {n : ℕ} (D : Set (ℝ × State n))
    (f : ℝ × State n → State n) : Prop :=
  ∀ t₀ x₀, (t₀, x₀) ∈ D → ∃ h ρ L : ℝ, 0 < h ∧ 0 < ρ ∧ 0 ≤ L ∧
    let Q := Set.Icc (t₀ - h) (t₀ + h) ×ˢ Metric.closedBall x₀ ρ;
    Q ⊆ D ∧ ∀ t x y, (t, x) ∈ Q → (t, y) ∈ Q →
      ‖f (t, x) - f (t, y)‖ ≤ L * ‖x - y‖

/-- A single state-Lipschitz constant valid at all times and states. -/
@[book_ref "de-ode-def-lipschitz"]
def GloballyLipschitzInState {n : ℕ} (f : ℝ × State n → State n) : Prop :=
  ∃ L : ℝ, 0 ≤ L ∧ ∀ t x y, ‖f (t, x) - f (t, y)‖ ≤ L * ‖x - y‖

/-- Banach's fixed-point theorem, including uniqueness of the fixed point. -/
@[book_ref "de-ode-lem-banach"]
theorem banach_fixed_point_unique {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    {T : α → α} (hT : ∃ q : NNReal, ContractingWith q T) :
    ∃! x : α, T x = x := by
  classical
  obtain ⟨q, hT⟩ := hT
  obtain ⟨x₀⟩ := ‹Nonempty α›
  obtain ⟨x, hx, _, _⟩ := hT.exists_fixedPoint x₀ (by simp)
  refine ⟨x, hx.eq, ?_⟩
  intro y hy
  exact hT.fixedPoint_unique' hy hx

/-- The union of all open intervals containing the initial time on which a classical solution exists. -/
@[book_ref "de-ode-def-maximal"]
def MaximalIntervalOfExistence {n : ℕ} (D : Set (ℝ × State n))
    (f : ℝ × State n → State n) (t₀ : ℝ) (x₀ : State n) : Set ℝ :=
  ⋃₀ {I : Set ℝ | IsOpen I ∧ OrdConnected I ∧ t₀ ∈ I ∧
    ∃ x : ℝ → State n, ClassicalSolution D f I t₀ x₀ x}

/-- The union of two order-connected time sets with a common point is order-connected. -/
private theorem ordConnected_union_of_common_point {s t : Set ℝ}
    (hs : OrdConnected s) (ht : OrdConnected t) {c : ℝ} (hcs : c ∈ s) (hct : c ∈ t) :
    OrdConnected (s ∪ t) := by
  rw [Set.ordConnected_iff]
  intro a ha b hb hab z hz
  rcases hz with ⟨haz, hzb⟩
  rcases ha with ha | ha
  · rcases hb with hb | hb
    · exact Or.inl (hs.out ha hb ⟨haz, hzb⟩)
    · rcases le_total z c with hzc | hcz
      · exact Or.inl (hs.out ha hcs ⟨haz, hzc⟩)
      · exact Or.inr (ht.out hct hb ⟨hcz, hzb⟩)
  · rcases hb with hb | hb
    · rcases le_total z c with hzc | hcz
      · exact Or.inr (ht.out ha hct ⟨haz, hzc⟩)
      · exact Or.inl (hs.out hcs hb ⟨hcz, hzb⟩)
    · exact Or.inr (ht.out ha hb ⟨haz, hzb⟩)

/-- The maximal interval of existence is open, including when the defining family is empty. -/
theorem maximalIntervalOfExistence_isOpen {n : ℕ} (D : Set (ℝ × State n))
    (f : ℝ × State n → State n) (t₀ : ℝ) (x₀ : State n) :
    IsOpen (MaximalIntervalOfExistence D f t₀ x₀) := by
  unfold MaximalIntervalOfExistence
  exact isOpen_sUnion (fun I hI => hI.1)

/-- The maximal interval of existence is order-connected because every defining interval contains `t₀`. -/
theorem maximalIntervalOfExistence_ordConnected {n : ℕ} (D : Set (ℝ × State n))
    (f : ℝ × State n → State n) (t₀ : ℝ) (x₀ : State n) :
    OrdConnected (MaximalIntervalOfExistence D f t₀ x₀) := by
  unfold MaximalIntervalOfExistence
  rw [Set.ordConnected_iff]
  intro a ha b hb hab z hz
  rcases Set.mem_sUnion.mp ha with ⟨I, hI, haI⟩
  rcases Set.mem_sUnion.mp hb with ⟨J, hJ, hbJ⟩
  have hIJ : OrdConnected (I ∪ J) :=
    ordConnected_union_of_common_point hI.2.1 hJ.2.1 hI.2.2.1 hJ.2.2.1
  have hzIJ := hIJ.out (Or.inl haI) (Or.inr hbJ) hz
  rcases hzIJ with hzI | hzJ
  · exact Set.mem_sUnion.mpr ⟨I, hI, hzI⟩
  · exact Set.mem_sUnion.mpr ⟨J, hJ, hzJ⟩

/-- Any open-interval classical solution contributes its whole interval to the maximal interval. -/
theorem classicalSolution_interval_subset_maximalInterval {n : ℕ}
    {D : Set (ℝ × State n)} {f : ℝ × State n → State n}
    {I : Set ℝ} {t₀ : ℝ} {x₀ : State n} {x : ℝ → State n}
    (hIopen : IsOpen I) (hsol : ClassicalSolution D f I t₀ x₀ x) :
    I ⊆ MaximalIntervalOfExistence D f t₀ x₀ := by
  intro t ht
  rw [MaximalIntervalOfExistence]
  exact Set.mem_sUnion.mpr ⟨I, ⟨hIopen, hsol.1, hsol.2.2.1, ⟨x, hsol⟩⟩, ht⟩

/-- Two classical solutions on an open interval agree throughout it when the vector field is
locally Lipschitz in the state. The proof propagates Mathlib's local uniqueness result across the
connected interval. -/
theorem classicalSolution_unique_on_Ioo {n : ℕ}
    {D : Set (ℝ × State n)} {F : ℝ × State n → State n}
    {a b t₀ : ℝ} {x₀ : State n} {x y : ℝ → State n}
    (ht₀ : t₀ ∈ Set.Ioo a b) (hLip : LocallyLipschitzInState D F)
    (hx : ClassicalSolution D F (Set.Ioo a b) t₀ x₀ x)
    (hy : ClassicalSolution D F (Set.Ioo a b) t₀ x₀ y) :
    ∀ t ∈ Set.Ioo a b, x t = y t := by
  classical
  let I := Set.Ioo a b
  rcases hx with ⟨hxOrd, hxNontriv, hxT₀, hxInit, hxD, hxC, hxDeriv⟩
  rcases hy with ⟨hyOrd, hyNontriv, hyT₀, hyInit, hyD, hyC, hyDeriv⟩
  let S : Set ℝ := {t | t ∈ I ∧ x t = y t}
  have hIopen : IsOpen I := isOpen_Ioo
  have hSopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    have htI : t ∈ I := ht.1
    have hEq : x t = y t := ht.2
    have hxAt : HasDerivAt x (F (t, x t)) t :=
      (hxDeriv t htI).hasDerivAt (hIopen.mem_nhds htI)
    have hyAt : HasDerivAt y (F (t, y t)) t :=
      (hyDeriv t htI).hasDerivAt (hIopen.mem_nhds htI)
    obtain ⟨h, ρ, L, hh, hρ, hL, hQD, hLipQ⟩ := hLip t (x t) (hxD t htI)
    let K : NNReal := ⟨L, hL⟩
    let balls : ℝ → Set (State n) := fun _ => Metric.closedBall (x t) ρ
    have hmem : Set.Icc (t - h) (t + h) ∈ 𝓝 t :=
      Icc_mem_nhds (by linarith) (by linarith)
    have htime : ∀ᶠ s in 𝓝 t, s ∈ Set.Icc (t - h) (t + h) := by
      filter_upwards [hmem] with s hs
      exact hs
    have hLipEv : ∀ᶠ s in 𝓝 t, LipschitzOnWith K (fun z => F (s, z)) (balls s) := by
      filter_upwards [htime] with s hs
      dsimp [balls]
      apply LipschitzOnWith.of_dist_le_mul
      intro u hu v hv
      have huQ : (s, u) ∈ Set.Icc (t - h) (t + h) ×ˢ Metric.closedBall (x t) ρ := ⟨hs, hu⟩
      have hvQ : (s, v) ∈ Set.Icc (t - h) (t + h) ×ˢ Metric.closedBall (x t) ρ := ⟨hs, hv⟩
      calc
        dist (F (s, u)) (F (s, v)) = ‖F (s, u) - F (s, v)‖ := dist_eq_norm _ _
        _ ≤ L * ‖u - v‖ := hLipQ s u v huQ hvQ
        _ = (K : ℝ) * dist u v := by rw [dist_eq_norm]; rfl
    have hxNear : ∀ᶠ s in 𝓝 t, x s ∈ balls s := by
      have hcont := hxAt.continuousAt
      have hball : Metric.ball (x t) ρ ∈ 𝓝 (x t) := Metric.ball_mem_nhds _ hρ
      filter_upwards [hcont.eventually hball] with s hs
      exact Metric.ball_subset_closedBall hs
    have hyNear : ∀ᶠ s in 𝓝 t, y s ∈ balls s := by
      have hcont := hyAt.continuousAt
      have hball : Metric.ball (x t) ρ ∈ 𝓝 (y t) := by
        rw [hEq]
        exact Metric.ball_mem_nhds _ hρ
      filter_upwards [hcont.eventually hball] with s hs
      exact Metric.ball_subset_closedBall hs
    have hxODE : ∀ᶠ s in 𝓝 t, HasDerivAt x (F (s, x s)) s ∧ x s ∈ balls s := by
      filter_upwards [hIopen.mem_nhds htI, hxNear] with s hsI hsB
      exact ⟨(hxDeriv s hsI).hasDerivAt (hIopen.mem_nhds hsI), hsB⟩
    have hyODE : ∀ᶠ s in 𝓝 t, HasDerivAt y (F (s, y s)) s ∧ y s ∈ balls s := by
      filter_upwards [hIopen.mem_nhds htI, hyNear] with s hsI hsB
      exact ⟨(hyDeriv s hsI).hasDerivAt (hIopen.mem_nhds hsI), hsB⟩
    have heqNear := ODE_solution_unique_of_eventually (v := fun s z => F (s, z))
      (K := K) (s := balls) hLipEv hxODE hyODE hEq
    filter_upwards [hIopen.mem_nhds htI, heqNear] with s hsI hsEq
    exact ⟨hsI, hsEq⟩
  letI : PreconnectedSpace (Set.Ioo a b) := Subtype.preconnectedSpace isPreconnected_Ioo
  let Ssub : Set (Set.Ioo a b) := Subtype.val ⁻¹' S
  have hSopenSub : IsOpen Ssub := by
    change IsOpen (Subtype.val ⁻¹' S)
    exact hSopen.preimage continuous_subtype_val
  have hxCont : Continuous (fun t : Set.Ioo a b => x t) := by
    exact continuousOn_iff_continuous_domRestrict.mp hxC.continuousOn
  have hyCont : Continuous (fun t : Set.Ioo a b => y t) := by
    exact continuousOn_iff_continuous_domRestrict.mp hyC.continuousOn
  have hSsub_eq : Ssub = {t : Set.Ioo a b | x t = y t} := by
    ext t
    simp [S, Ssub]
  have hSclosedSub : IsClosed Ssub := by
    rw [hSsub_eq]
    exact isClosed_eq hxCont hyCont
  have hSclopen : IsClopen Ssub := ⟨hSclosedSub, hSopenSub⟩
  rcases isClopen_iff.mp hSclopen with hEmpty | hUniv
  · have hmem : (⟨t₀, ht₀⟩ : Set.Ioo a b) ∈ Ssub := by
      change t₀ ∈ I ∧ x t₀ = y t₀
      exact ⟨ht₀, by rw [hxInit, hyInit]⟩
    rw [hEmpty] at hmem
    simp at hmem
  · intro t ht
    have hmem : (⟨t, ht⟩ : Set.Ioo a b) ∈ Ssub := by rw [hUniv]; simp
    change t ∈ I ∧ x t = y t at hmem
    exact hmem.2

/-- Uniqueness propagates across any open order-connected time interval. -/
theorem classicalSolution_unique_on_open_ordConnected {n : ℕ}
    {D : Set (ℝ × State n)} {F : ℝ × State n → State n} {J : Set ℝ}
    (hJ : OrdConnected J) (hJopen : IsOpen J) {t₀ : ℝ} {x₀ : State n}
    {x y : ℝ → State n} (ht₀ : t₀ ∈ J) (hLip : LocallyLipschitzInState D F)
    (hx : ClassicalSolution D F J t₀ x₀ x) (hy : ClassicalSolution D F J t₀ x₀ y) :
    ∀ t ∈ J, x t = y t := by
  classical
  rcases hx with ⟨hxOrd, hxNontriv, hxT₀, hxInit, hxD, hxC, hxDeriv⟩
  rcases hy with ⟨hyOrd, hyNontriv, hyT₀, hyInit, hyD, hyC, hyDeriv⟩
  have hballL (c ε : ℝ) (hε : 0 < ε) : c - ε / 2 ∈ Metric.ball c ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    rw [show c - ε / 2 - c = -ε / 2 by ring]
    rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hballR (c ε : ℝ) (hε : 0 < ε) : c + ε / 2 ∈ Metric.ball c ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    rw [show c + ε / 2 - c = ε / 2 by ring]
    rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  intro t ht
  have restrictSolution {a b : ℝ} (z : ℝ → State n)
      (hz : ClassicalSolution D F J t₀ x₀ z)
      (hsub : Set.Ioo a b ⊆ J) (ht₀I : t₀ ∈ Set.Ioo a b) (htI : t ∈ Set.Ioo a b)
      (horder : t₀ < t ∨ t < t₀) :
      ClassicalSolution D F (Set.Ioo a b) t₀ x₀ z := by
    rcases hz with ⟨_, _, _, hzInit, hzGraph, hzC1, hzDeriv⟩
    refine ⟨ordConnected_Ioo, ?_, ht₀I, hzInit, ?_, hzC1.mono hsub, ?_⟩
    · rcases horder with h | h
      · exact ⟨t₀, ht₀I, t, htI, h⟩
      · exact ⟨t, htI, t₀, ht₀I, h⟩
    · intro s hs
      exact hzGraph s (hsub hs)
    · intro s hs
      exact (hzDeriv s (hsub hs)).mono hsub
  by_cases ht₀eq : t = t₀
  · rw [ht₀eq, hxInit, hyInit]
  · have htNe : t ≠ t₀ := ht₀eq
    obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.mem_nhds_iff.mp (hJopen.mem_nhds ht₀)
    obtain ⟨εt, hεt, hballt⟩ := Metric.mem_nhds_iff.mp (hJopen.mem_nhds ht)
    by_cases hlt : t₀ < t
    · let a := t₀ - ε₀ / 2
      let b := t + εt / 2
      have ha : a ∈ J := hball₀ (hballL t₀ ε₀ hε₀)
      have hb : b ∈ J := hballt (hballR t εt hεt)
      have hsub : Set.Ioo a b ⊆ J := by
        intro s hs
        exact hJ.out ha hb ⟨hs.1.le, hs.2.le⟩
      have ht₀I : t₀ ∈ Set.Ioo a b := by constructor <;> dsimp [a, b] <;> linarith
      have htI : t ∈ Set.Ioo a b := by constructor <;> dsimp [a, b] <;> linarith
      have hxI := restrictSolution x ⟨hxOrd, hxNontriv, hxT₀, hxInit, hxD, hxC, hxDeriv⟩ hsub ht₀I htI (Or.inl hlt)
      have hyI := restrictSolution y ⟨hyOrd, hyNontriv, hyT₀, hyInit, hyD, hyC, hyDeriv⟩ hsub ht₀I htI (Or.inl hlt)
      exact (classicalSolution_unique_on_Ioo ht₀I hLip hxI hyI) t htI
    · have hgt : t < t₀ := lt_of_le_of_ne (le_of_not_gt hlt) htNe
      let a := t - εt / 2
      let b := t₀ + ε₀ / 2
      have ha : a ∈ J := hballt (hballL t εt hεt)
      have hb : b ∈ J := hball₀ (hballR t₀ ε₀ hε₀)
      have hsub : Set.Ioo a b ⊆ J := by
        intro s hs
        exact hJ.out ha hb ⟨hs.1.le, hs.2.le⟩
      have htI : t ∈ Set.Ioo a b := by constructor <;> dsimp [a, b] <;> linarith
      have ht₀I : t₀ ∈ Set.Ioo a b := by constructor <;> dsimp [a, b] <;> linarith
      have hxI := restrictSolution x ⟨hxOrd, hxNontriv, hxT₀, hxInit, hxD, hxC, hxDeriv⟩ hsub ht₀I htI (Or.inr hgt)
      have hyI := restrictSolution y ⟨hyOrd, hyNontriv, hyT₀, hyInit, hyD, hyC, hyDeriv⟩ hsub ht₀I htI (Or.inr hgt)
      exact (classicalSolution_unique_on_Ioo ht₀I hLip hxI hyI) t htI
/-- Classical solutions on two open intervals agree on their overlap under local uniqueness. -/
theorem classicalSolutions_agree_on_open_intersection {n : ℕ}
    {D : Set (ℝ × State n)} {F : ℝ × State n → State n} {I J : Set ℝ}
    {t₀ : ℝ} {x₀ : State n} {x y : ℝ → State n}
    (hLip : LocallyLipschitzInState D F) (hIopen : IsOpen I) (hJopen : IsOpen J)
    (hx : ClassicalSolution D F I t₀ x₀ x) (hy : ClassicalSolution D F J t₀ x₀ y) :
    ∀ t ∈ I ∩ J, x t = y t := by
  classical
  rcases hx with ⟨hIord, _, hT₀I, hxInit, hxD, hxC1, hxDeriv⟩
  rcases hy with ⟨hJord, _, hT₀J, hyInit, hyD, hyC1, hyDeriv⟩
  have hKord : OrdConnected (I ∩ J) := by
    rw [Set.ordConnected_def]
    intro a ha b hb t ht
    exact ⟨hIord.out ha.1 hb.1 ht, hJord.out ha.2 hb.2 ht⟩
  have hKopen : IsOpen (I ∩ J) := hIopen.inter hJopen
  have hT₀K : t₀ ∈ I ∩ J := ⟨hT₀I, hT₀J⟩
  have hKI : I ∩ J ⊆ I := Set.inter_subset_left
  have hKJ : I ∩ J ⊆ J := Set.inter_subset_right
  intro t ht
  by_cases htEq : t = t₀
  · rw [htEq, hxInit, hyInit]
  · have hKnontriv : ∃ s ∈ I ∩ J, ∃ u ∈ I ∩ J, s < u := by
      by_cases hlt : t₀ < t
      · exact ⟨t₀, hT₀K, t, ht, hlt⟩
      · have hgt : t < t₀ := lt_of_le_of_ne (le_of_not_gt hlt) htEq
        exact ⟨t, ht, t₀, hT₀K, hgt⟩
    have hxK : ClassicalSolution D F (I ∩ J) t₀ x₀ x := by
      refine ⟨hKord, hKnontriv, hT₀K, hxInit, ?_, hxC1.mono hKI, ?_⟩
      · intro s hs
        exact hxD s hs.1
      · intro s hs
        exact (hxDeriv s hs.1).mono hKI
    have hyK : ClassicalSolution D F (I ∩ J) t₀ x₀ y := by
      refine ⟨hKord, hKnontriv, hT₀K, hyInit, ?_, hyC1.mono hKJ, ?_⟩
      · intro s hs
        exact hyD s hs.2
      · intro s hs
        exact (hyDeriv s hs.2).mono hKJ
    exact classicalSolution_unique_on_open_ordConnected hKord hKopen hT₀K hLip hxK hyK t ht
/-- On the whole time axis, local state-Lipschitz continuity gives uniqueness among classical
solutions with the same initial value. -/
theorem classicalSolution_unique_on_univ {n : ℕ}
    {D : Set (ℝ × State n)} {F : ℝ × State n → State n}
    {t₀ : ℝ} {x₀ : State n} {x y : ℝ → State n}
    (hLip : LocallyLipschitzInState D F)
    (hx : ClassicalSolution D F Set.univ t₀ x₀ x)
    (hy : ClassicalSolution D F Set.univ t₀ x₀ y) : ∀ t, x t = y t := by
  classical
  rcases hx with ⟨hxOrd, hxNontriv, hxT₀, hxInit, hxD, hxC, hxDeriv⟩
  rcases hy with ⟨hyOrd, hyNontriv, hyT₀, hyInit, hyD, hyC, hyDeriv⟩
  let S : Set ℝ := {t | x t = y t}
  have hSopen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro t hEq
    have hxAt : HasDerivAt x (F (t, x t)) t :=
      (hxDeriv t trivial).hasDerivAt (by simp)
    have hyAt : HasDerivAt y (F (t, y t)) t :=
      (hyDeriv t trivial).hasDerivAt (by simp)
    obtain ⟨h, ρ, L, hh, hρ, hL, hQD, hLipQ⟩ := hLip t (x t) (hxD t trivial)
    let K : NNReal := ⟨L, hL⟩
    let balls : ℝ → Set (State n) := fun _ => Metric.closedBall (x t) ρ
    have hmem : Set.Icc (t - h) (t + h) ∈ 𝓝 t :=
      Icc_mem_nhds (by linarith) (by linarith)
    have htime : ∀ᶠ s in 𝓝 t, s ∈ Set.Icc (t - h) (t + h) := by
      filter_upwards [hmem] with s hs
      exact hs
    have hLipEv : ∀ᶠ s in 𝓝 t, LipschitzOnWith K (fun z => F (s, z)) (balls s) := by
      filter_upwards [htime] with s hs
      dsimp [balls]
      apply LipschitzOnWith.of_dist_le_mul
      intro u hu v hv
      have huQ : (s, u) ∈ Set.Icc (t - h) (t + h) ×ˢ Metric.closedBall (x t) ρ := ⟨hs, hu⟩
      have hvQ : (s, v) ∈ Set.Icc (t - h) (t + h) ×ˢ Metric.closedBall (x t) ρ := ⟨hs, hv⟩
      calc
        dist (F (s, u)) (F (s, v)) = ‖F (s, u) - F (s, v)‖ := dist_eq_norm _ _
        _ ≤ L * ‖u - v‖ := hLipQ s u v huQ hvQ
        _ = (K : ℝ) * dist u v := by rw [dist_eq_norm]; rfl
    have hxNear : ∀ᶠ s in 𝓝 t, x s ∈ balls s := by
      have hball : Metric.ball (x t) ρ ∈ 𝓝 (x t) := Metric.ball_mem_nhds _ hρ
      filter_upwards [hxAt.continuousAt.eventually hball] with s hs
      exact Metric.ball_subset_closedBall hs
    have hyNear : ∀ᶠ s in 𝓝 t, y s ∈ balls s := by
      have hball : Metric.ball (x t) ρ ∈ 𝓝 (y t) := by rw [hEq]; exact Metric.ball_mem_nhds _ hρ
      filter_upwards [hyAt.continuousAt.eventually hball] with s hs
      exact Metric.ball_subset_closedBall hs
    have hxODE : ∀ᶠ s in 𝓝 t, HasDerivAt x (F (s, x s)) s ∧ x s ∈ balls s := by
      filter_upwards [hxNear] with s hs
      exact ⟨(hxDeriv s trivial).hasDerivAt (by simp), hs⟩
    have hyODE : ∀ᶠ s in 𝓝 t, HasDerivAt y (F (s, y s)) s ∧ y s ∈ balls s := by
      filter_upwards [hyNear] with s hs
      exact ⟨(hyDeriv s trivial).hasDerivAt (by simp), hs⟩
    have heqNear := ODE_solution_unique_of_eventually (v := fun s z => F (s, z))
      (K := K) (s := balls) hLipEv hxODE hyODE hEq
    filter_upwards [heqNear] with s hs
    simpa [S] using hs
  have hxCont : Continuous x := continuous_iff_continuousAt.mpr fun t =>
    (hxDeriv t trivial).hasDerivAt (by simp) |>.continuousAt
  have hyCont : Continuous y := continuous_iff_continuousAt.mpr fun t =>
    (hyDeriv t trivial).hasDerivAt (by simp) |>.continuousAt
  have hSclosed : IsClosed S := isClosed_eq hxCont hyCont
  have hSclopen : IsClopen S := ⟨hSclosed, hSopen⟩
  rcases isClopen_iff.mp hSclopen with hEmpty | hUniv
  · have hmem : t₀ ∈ S := by change x t₀ = y t₀; rw [hxInit, hyInit]
    rw [hEmpty] at hmem
    simp at hmem
  · intro t
    have hmem : t ∈ S := by rw [hUniv]; simp
    exact hmem

/-- Restricting an autonomous classical solution to a time translate preserves its equation and
moves its initial value to the point reached at the translation time. -/
theorem classicalSolution_shift {n : ℕ} {U : Set (State n)} {F : State n → State n}
    {x₀ : State n} {x : ℝ → State n}
    (hx : ClassicalSolution (Set.univ ×ˢ U) (fun p : ℝ × State n => F p.2) Set.univ 0 x₀ x)
    (t : ℝ) :
    ClassicalSolution (Set.univ ×ˢ U) (fun p : ℝ × State n => F p.2) Set.univ 0 (x t)
      (fun s => x (s + t)) := by
  rcases hx with ⟨hxOrd, hxNontriv, hxZero, hxInit, hxGraph, hxC, hxDeriv⟩
  refine ⟨ordConnected_univ, ⟨-1, trivial, 1, trivial, by norm_num⟩, trivial, by simp, ?_, ?_, ?_⟩
  · intro s hs
    exact ⟨trivial, (hxGraph (s + t) trivial).2⟩
  · have hinner : ContDiffOn ℝ 1 (fun s : ℝ => s + t) Set.univ := by fun_prop
    exact hxC.comp hinner (by intro s hs; trivial)
  · intro s hs
    have hout : HasDerivAt x (F (x (s + t))) (s + t) :=
      (hxDeriv (s + t) trivial).hasDerivAt (by simp)
    have hin : HasDerivAt (fun u : ℝ => u + t) 1 s := by
      simpa using (hasDerivAt_id s).add_const t
    have hshift : HasDerivAt (fun u : ℝ => x (u + t)) (F (x (s + t))) s := by
      simpa [Function.comp_def] using hout.scomp s hin
    exact hshift.hasDerivWithinAt

/-- A family of global autonomous trajectories satisfies the time-shift law when the field is
locally Lipschitz in the state. -/
theorem globalTrajectory_timeShift {n : ℕ} {U : Set (State n)} {F : State n → State n}
    {trajectory : State n → ℝ → State n}
    (hLip : LocallyLipschitzInState (Set.univ ×ˢ U) (fun p : ℝ × State n => F p.2))
    (hsol : ∀ x₀ ∈ U, ClassicalSolution (Set.univ ×ˢ U)
      (fun p : ℝ × State n => F p.2) Set.univ 0 x₀ (trajectory x₀))
    (x₀ : State n) (hx₀ : x₀ ∈ U) (t s : ℝ) :
    trajectory (trajectory x₀ t) s = trajectory x₀ (s + t) := by
  have hsolx := hsol x₀ hx₀
  have hshift := classicalSolution_shift hsolx t
  rcases hsolx with ⟨hOrd, hNontriv, hZero, hInit, hGraph, hC, hDeriv⟩
  have hxtU : trajectory x₀ t ∈ U := (hGraph t trivial).2
  have heq := classicalSolution_unique_on_univ hLip hshift (hsol (trajectory x₀ t) hxtU) s
  exact heq.symm

/-- The image of a global autonomous trajectory, retaining its flow parameter for orientation via
`globalAutonomousFlowsForward`. -/
def globalAutonomousOrbit {n : ℕ} (trajectory : State n → ℝ → State n) (x₀ : State n) : Set (State n) :=
  Set.range (trajectory x₀)

/-- The family of supports of the global autonomous orbits from initial states in `U`. -/
def globalAutonomousPhasePortrait {n : ℕ} (U : Set (State n))
    (trajectory : State n → ℝ → State n) : Set (Set (State n)) :=
  {O | ∃ x₀ ∈ U, O = globalAutonomousOrbit trajectory x₀}

/-- Positive time defines the orientation of a global autonomous flow. -/
def globalAutonomousFlowsForward {n : ℕ} (trajectory : State n → ℝ → State n)
    (x y : State n) : Prop := ∃ t > 0, trajectory x t = y

/-- If two global autonomous trajectories meet, local uniqueness and time shifts make their orbit
supports equal. -/
theorem globalAutonomousOrbit_eq_of_intersect {n : ℕ} {U : Set (State n)} {F : State n → State n}
    {trajectory : State n → ℝ → State n}
    (hLip : LocallyLipschitzInState (Set.univ ×ˢ U) (fun p : ℝ × State n => F p.2))
    (hsol : ∀ x₀ ∈ U, ClassicalSolution (Set.univ ×ˢ U)
      (fun p : ℝ × State n => F p.2) Set.univ 0 x₀ (trajectory x₀))
    {x y : State n} (hx : x ∈ U) (hy : y ∈ U)
    (hinter : (globalAutonomousOrbit trajectory x ∩ globalAutonomousOrbit trajectory y).Nonempty) :
    globalAutonomousOrbit trajectory x = globalAutonomousOrbit trajectory y := by
  obtain ⟨z, hz⟩ := hinter
  rcases hz.1 with ⟨s, rfl⟩
  rcases hz.2 with ⟨t, hcross⟩
  have hshiftX := globalTrajectory_timeShift hLip hsol x hx s
  have hshiftY := globalTrajectory_timeShift hLip hsol y hy t
  apply Set.ext
  intro w
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨r - s + t, ?_⟩
    calc
      trajectory y (r - s + t) = trajectory (trajectory y t) (r - s) := by rw [← hshiftY (r - s)]
      _ = trajectory (trajectory x s) (r - s) := by rw [hcross]
      _ = trajectory x r := by rw [hshiftX (r - s)]; congr 1; ring
  · rintro ⟨r, rfl⟩
    refine ⟨r - t + s, ?_⟩
    calc
      trajectory x (r - t + s) = trajectory (trajectory x s) (r - t) := by rw [← hshiftX (r - t)]
      _ = trajectory (trajectory y t) (r - t) := by rw [← hcross]
      _ = trajectory y r := by rw [hshiftY (r - t)]; congr 1; ring

/-- For a global classical solution family, the orbit supports cover `U` and any two that intersect
are equal. Thus the supports form a partition of `U`; the increasing-time orientation remains in
the trajectory parameter and `globalAutonomousFlowsForward`. -/
theorem globalAutonomousPhasePortrait_partition {n : ℕ} {U : Set (State n)} {F : State n → State n}
    {trajectory : State n → ℝ → State n}
    (hLip : LocallyLipschitzInState (Set.univ ×ˢ U) (fun p : ℝ × State n => F p.2))
    (hsol : ∀ x₀ ∈ U, ClassicalSolution (Set.univ ×ˢ U)
      (fun p : ℝ × State n => F p.2) Set.univ 0 x₀ (trajectory x₀)) :
    (∀ x₀ ∈ U, ∃ O ∈ globalAutonomousPhasePortrait U trajectory, x₀ ∈ O) ∧
    (∀ O₁ ∈ globalAutonomousPhasePortrait U trajectory, ∀ O₂ ∈ globalAutonomousPhasePortrait U trajectory,
      (O₁ ∩ O₂).Nonempty → O₁ = O₂) := by
  constructor
  · intro x₀ hx₀
    refine ⟨globalAutonomousOrbit trajectory x₀, ⟨x₀, hx₀, rfl⟩, ?_⟩
    change x₀ ∈ Set.range (trajectory x₀)
    rcases hsol x₀ hx₀ with ⟨_, _, _, hinit, _, _, _⟩
    exact ⟨0, hinit⟩
  · intro O₁ hO₁ O₂ hO₂ hinter
    rcases hO₁ with ⟨x, hx, rfl⟩
    rcases hO₂ with ⟨y, hy, rfl⟩
    exact globalAutonomousOrbit_eq_of_intersect hLip hsol hx hy hinter

/-- A continuous linear state field is locally Lipschitz everywhere, with the operator norm as a
uniform constant; this covers the hypothesis needed for `x′ = A x` uniqueness. -/
theorem continuousLinearField_locallyLipschitzInState {n : ℕ} (A : State n →L[ℝ] State n) :
    LocallyLipschitzInState (Set.univ ×ˢ Set.univ) (fun p : ℝ × State n => A p.2) := by
  intro t₀ x₀ hx
  refine ⟨1, 1, ‖A‖, by norm_num, by norm_num, norm_nonneg _, ?_, ?_⟩
  · intro p hp
    trivial
  · intro t x y hx hy
    calc
      ‖A x - A y‖ = ‖A (x - y)‖ := by rw [map_sub]
      _ ≤ ‖A‖ * ‖x - y‖ := A.le_opNorm (x - y)



/-- A bounded derivative and a convergent sequence of trajectory values at a finite endpoint force the full trajectory to converge there. -/

theorem endpoint_limit_of_bounded_derivative_sequence {n : ℕ}
    {a t₀ b : ℝ} {x x' : ℝ → State n} {xStar : State n} {C : NNReal}
    (ha : a < t₀) (ht₀ : t₀ < b)
    (hderiv : ∀ t ∈ Set.Ico t₀ b, HasDerivWithinAt x (x' t) (Set.Ioo a b) t)
    (hbound : ∀ t ∈ Set.Ico t₀ b, ‖x' t‖₊ ≤ C)
    (u : ℕ → ℝ) (hu : ∀ᶠ k : ℕ in atTop, u k ∈ Set.Ico t₀ b)
    (hu_tendsto : Tendsto u atTop (𝓝 b))
    (hx_tendsto : Tendsto (fun k => x (u k)) atTop (𝓝 xStar)) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, b - δ < t → t < b → dist (x t) xStar < ε := by
  let S : Set ℝ := Set.Ico t₀ b
  have hSsub : S ⊆ Set.Ioo a b := by
    intro t ht
    exact ⟨lt_of_lt_of_le ha ht.1, ht.2⟩
  have hderivS : ∀ t ∈ S, HasDerivWithinAt x (x' t) S t := by
    intro t ht
    exact (hderiv t ht).mono hSsub
  have hSconvex : Convex ℝ S := by
    simpa [S] using (convex_Ico t₀ b)
  have hlip : LipschitzOnWith C x S :=
    Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le hSconvex hderivS hbound
  intro ε hε
  let δ := min (ε / (2 * ((C : ℝ) + 1))) ((b - t₀) / 2)
  have hδpos : 0 < δ := lt_min (by positivity) (by linarith)
  refine ⟨δ, hδpos, ?_⟩
  intro t ht₁ ht₂
  have hδsmall : δ ≤ ε / (2 * ((C : ℝ) + 1)) := min_le_left _ _
  have hδinterval : δ ≤ (b - t₀) / 2 := min_le_right _ _
  have ht₀t : t₀ < t := by linarith
  have htS : t ∈ S := ⟨le_of_lt ht₀t, ht₂⟩
  have hclose : ∀ᶠ k : ℕ in atTop, x (u k) ∈ Metric.ball xStar (ε / 2) :=
    hx_tendsto.eventually (Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hclose
  have hnear : ∀ᶠ k : ℕ in atTop, u k ∈ Set.Ioo t (b + 1) :=
    hu_tendsto.eventually (Ioo_mem_nhds ht₂ (by linarith))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hnear
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1 hu
  let k := max (max N M) L
  have hNle : N ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hMle : M ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hLle : L ≤ k := le_max_right _ _
  have hkclose : x (u k) ∈ Metric.ball xStar (ε / 2) := hN k hNle
  have hkt : t < u k := (hM k hMle).1
  have hku := hL k hLle
  have hdist_time : dist t (u k) ≤ b - t := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hku.2])]
    linarith [hku.2]
  have hdist_curve := hlip.dist_le_mul t htS (u k) hku
  have hdist_bound : dist (x t) (x (u k)) ≤ (C : ℝ) * (b - t) :=
    hdist_curve.trans (mul_le_mul_of_nonneg_left hdist_time (NNReal.coe_nonneg _))
  have hCδ : (C : ℝ) * δ ≤ ε / 2 := by
    calc
      (C : ℝ) * δ ≤ (C : ℝ) * (ε / (2 * ((C : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hδsmall (NNReal.coe_nonneg _)
      _ = (ε / 2) * ((C : ℝ) / ((C : ℝ) + 1)) := by field_simp
      _ ≤ ε / 2 := by
        apply mul_le_of_le_one_right (by positivity)
        apply (div_le_one (by linarith [NNReal.coe_nonneg C])).2
        linarith [NNReal.coe_nonneg C]
  calc
    dist (x t) xStar ≤ dist (x t) (x (u k)) + dist (x (u k)) xStar := dist_triangle _ _ _
    _ ≤ (C : ℝ) * δ + dist (x (u k)) xStar := by
      calc
        dist (x t) (x (u k)) + dist (x (u k)) xStar ≤
            (C : ℝ) * (b - t) + dist (x (u k)) xStar :=
          add_le_add hdist_bound le_rfl
        _ ≤ (C : ℝ) * δ + dist (x (u k)) xStar := by
          have htimeδ : b - t ≤ δ := by linarith [ht₁]
          have hmult : (C : ℝ) * (b - t) ≤ (C : ℝ) * δ :=
            mul_le_mul_of_nonneg_left htimeδ (NNReal.coe_nonneg C)
          exact add_le_add hmult le_rfl
    _ < (C : ℝ) * δ + ε / 2 := by
      nlinarith [Metric.mem_ball.mp hkclose]
    _ ≤ ε := by linarith [hCδ]

/-- Continuity of a vector field on an open domain bounds it on a product neighborhood of each point. -/

theorem continuous_field_locally_bounded_at {n : ℕ}
    {D : Set (ℝ × State n)} {F : ℝ × State n → State n}
    {t : ℝ} {x : State n}
    (hopen : IsOpen D) (hcont : ContinuousOn F D) (hD : (t, x) ∈ D) :
    ∃ ηt > 0, ∃ ηx > 0, ∀ s ∈ Metric.ball t ηt, ∀ y ∈ Metric.ball x ηx,
      ‖F (s, y)‖ ≤ ‖F (t, x)‖ + 1 := by
  have hAt : ContinuousAt F (t, x) := hcont.continuousAt (hopen.mem_nhds hD)
  have hnear : ∀ᶠ p in 𝓝 (t, x), F p ∈ Metric.ball (F (t, x)) 1 :=
    hAt.eventually (Metric.ball_mem_nhds _ (by norm_num))
  let U : Set (ℝ × State n) := {p | F p ∈ Metric.ball (F (t, x)) 1}
  have hU : U ∈ 𝓝 (t, x) := by
    change ∀ᶠ p in 𝓝 (t, x), p ∈ U
    simpa [U, Metric.mem_ball] using hnear
  obtain ⟨T, hT, S, hS, hTS⟩ := mem_nhds_prod_iff.mp hU
  obtain ⟨ηt, hηt, hTball⟩ := Metric.mem_nhds_iff.mp hT
  obtain ⟨ηx, hηx, hSball⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨ηt, hηt, ηx, hηx, ?_⟩
  intro s hs y hy
  have hFball : F (s, y) ∈ Metric.ball (F (t, x)) 1 := hTS ⟨hTball hs, hSball hy⟩
  have hdist : ‖F (s, y) - F (t, x)‖ < 1 := by
    simpa [dist_eq_norm] using Metric.mem_ball.mp hFball
  calc
    ‖F (s, y)‖ = ‖(F (s, y) - F (t, x)) + F (t, x)‖ := by congr 1; abel
    _ ≤ ‖F (s, y) - F (t, x)‖ + ‖F (t, x)‖ := norm_add_le _ _
    _ ≤ 1 + ‖F (t, x)‖ := add_le_add (le_of_lt hdist) le_rfl
    _ = ‖F (t, x)‖ + 1 := by ring

/-- A trajectory cannot leave a small state ball before a finite endpoint when its speed is bounded inside that ball. -/

theorem stays_in_ball_of_local_speed_bound {n : ℕ}
    {a t₀ tStart b : ℝ} {x x' : ℝ → State n} {xStar : State n}
    {C : NNReal} {r : ℝ}
    (ha : a < t₀) (htStart : t₀ < tStart)
    (hxCont : ContinuousOn x (Set.Ioo a b))
    (hderiv : ∀ s ∈ Set.Ico t₀ b, HasDerivWithinAt x (x' s) (Set.Ioo a b) s)
    (hspeed : ∀ s ∈ Set.Ico tStart b, dist (x s) xStar ≤ r → ‖x' s‖₊ ≤ C)
    (hr : 0 < r) (hstart : dist (x tStart) xStar < r / 2)
    (hsmall : (C : ℝ) * (b - tStart) < r / 2) :
    ∀ t ∈ Set.Ico tStart b, dist (x t) xStar ≤ r := by
  intro t ht
  by_contra hnot
  have hlarge : r < dist (x t) xStar := lt_of_not_ge hnot
  have haStart : a < tStart := ha.trans htStart
  have hIccSub : Set.Icc tStart t ⊆ Set.Ioo a b := by
    intro s hs
    exact ⟨haStart.trans_le hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  have hxContSeg := hxCont.mono hIccSub
  let g : ℝ → ℝ := fun s => dist (x s) xStar
  have hgCont : ContinuousOn g (Set.Icc tStart t) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    dsimp [g]
    exact continuous_dist.comp₂
      (continuousOn_iff_continuous_domRestrict.mp hxContSeg) continuous_const
  let hit : Set ℝ := Set.Icc tStart t ∩ g ⁻¹' {r}
  have hhitClosed : IsClosed hit := by
    change IsClosed (Set.Icc tStart t ∩ g ⁻¹' ({r} : Set ℝ))
    exact hgCont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hhitCompact : IsCompact hit :=
    IsCompact.of_isClosed_subset isCompact_Icc hhitClosed (by intro s hs; exact hs.1)
  have hstartLt : g tStart < r := by
    dsimp [g]
    linarith [hstart, hr]
  have hhitNonempty : hit.Nonempty := by
    have hv : r ∈ Set.Icc (g tStart) (g t) := ⟨hstartLt.le, hlarge.le⟩
    rcases intermediate_value_Icc ht.1 hgCont hv with ⟨s, hs, hgs⟩
    refine ⟨s, ?_⟩
    refine ⟨hs, ?_⟩
    simpa [g] using hgs
  obtain ⟨s, hsHit, hsMin⟩ := hhitCompact.exists_isMinOn hhitNonempty continuousOn_id
  have hsg : g s = r := hsHit.2
  have hsIcc : s ∈ Set.Icc tStart t := hsHit.1
  have hwithin : ∀ q ∈ Set.Icc tStart s, dist (x q) xStar ≤ r := by
    intro q hq
    by_contra hqnot
    have hqLarge : r < g q := by simpa [g] using lt_of_not_ge hqnot
    have hqLess : q < s := by
      rcases lt_or_eq_of_le hq.2 with h | heq
      · exact h
      · subst q
        rw [hsg] at hqLarge
        exact (lt_irrefl r hqLarge).elim
    have hqLeT : q ≤ t := hq.2.trans hsIcc.2
    have hcontQ : ContinuousOn g (Set.Icc tStart q) :=
      hgCont.mono (Icc_subset_Icc_right hqLeT)
    have hval : r ∈ Set.Icc (g tStart) (g q) := ⟨hstartLt.le, hqLarge.le⟩
    rcases intermediate_value_Icc hq.1 hcontQ hval with ⟨v, hv, hgv⟩
    have hvhit : v ∈ hit := by
      refine ⟨⟨hv.1, le_trans hv.2 hqLeT⟩, ?_⟩
      simpa [g] using hgv
    have hsle : s ≤ v := by simpa using hsMin hvhit
    exact (not_lt_of_ge (hsle.trans hv.2)) hqLess
  let J : Set ℝ := Set.Icc tStart s
  have hJsub : J ⊆ Set.Ioo a b := by
    intro q hq
    exact ⟨haStart.trans_le hq.1, lt_of_le_of_lt (hq.2.trans hsIcc.2) ht.2⟩
  have hderivJ : ∀ q ∈ J, HasDerivWithinAt x (x' q) J q := by
    intro q hq
    have hqDomain : q ∈ Set.Ico t₀ b :=
      ⟨le_trans (le_of_lt htStart) hq.1, lt_of_le_of_lt (hq.2.trans hsIcc.2) ht.2⟩
    exact (hderiv q hqDomain).mono hJsub
  have hspeedJ : ∀ q ∈ J, ‖x' q‖₊ ≤ C := by
    intro q hq
    have hqDomain : q ∈ Set.Ico tStart b :=
      ⟨hq.1, lt_of_le_of_lt (hq.2.trans hsIcc.2) ht.2⟩
    exact hspeed q hqDomain (hwithin q hq)
  have hJconvex : Convex ℝ J := by
    simpa [J] using (convex_Icc tStart s)
  have hlip : LipschitzOnWith C x J :=
    Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le hJconvex hderivJ hspeedJ
  have hstartJ : tStart ∈ J := ⟨le_rfl, hsIcc.1⟩
  have hsJ : s ∈ J := ⟨hsIcc.1, le_rfl⟩
  have hdistCurve := hlip.dist_le_mul tStart hstartJ s hsJ
  have hdistTime : dist tStart s ≤ b - tStart := by
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hsIcc.1])]
    linarith [hsIcc.2, ht.2]
  have htravel : dist (x tStart) (x s) < r / 2 :=
    (hdistCurve.trans (mul_le_mul_of_nonneg_left hdistTime (NNReal.coe_nonneg C))).trans_lt hsmall
  have htri : dist (x s) xStar ≤ dist (x s) (x tStart) + dist (x tStart) xStar :=
    dist_triangle _ _ _
  have hlt : dist (x s) xStar < r := by
    calc
      dist (x s) xStar ≤ dist (x s) (x tStart) + dist (x tStart) xStar := htri
      _ = dist (x tStart) (x s) + dist (x tStart) xStar := by rw [dist_comm (x s) (x tStart)]
      _ < r / 2 + r / 2 := add_lt_add htravel hstart
      _ = r := by ring
  have hsg' : dist (x s) xStar = r := by simpa [g] using hsg
  rw [hsg'] at hlt
  exact (lt_irrefl r hlt).elim

/-- A compact return sequence for a solution forces convergence at the finite endpoint, without a global speed bound. -/

theorem compact_returns_force_finite_endpoint_limit {n : ℕ}
    {D : Set (ℝ × State n)} {F : ℝ × State n → State n}
    {a t₀ b : ℝ} {x₀ : State n} {x : ℝ → State n}
    (ha : a < t₀) (ht₀ : t₀ < b)
    (hDopen : IsOpen D) (hFcont : ContinuousOn F D)
    (hsol : ClassicalSolution D F (Set.Ioo a b) t₀ x₀ x)
    {K : Set (ℝ × State n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (u : ℕ → ℝ) (hu : ∀ k, u k ∈ Set.Ico t₀ b)
    (hu_tendsto : Tendsto u atTop (𝓝 b))
    (hreturn : ∀ k, (u k, x (u k)) ∈ K) :
    ∃ xStar, (b, xStar) ∈ K ∧
      ∀ ε > 0, ∃ δ > 0, ∀ t, b - δ < t → t < b → dist (x t) xStar < ε := by
  classical
  rcases hsol with ⟨_, _, _, _, _, hxC1, hxderiv⟩
  have hxCont : ContinuousOn x (Set.Ioo a b) := hxC1.continuousOn
  have hderivIco : ∀ s ∈ Set.Ico t₀ b,
      HasDerivWithinAt x (F (s, x s)) (Set.Ioo a b) s := by
    intro s hs
    exact hxderiv s ⟨ha.trans_le hs.1, hs.2⟩
  let p : ℕ → ℝ × State n := fun k => (u k, x (u k))
  obtain ⟨q, hqK, φ, hφ, hpq⟩ := hK.tendsto_subseq (by intro k; exact hreturn k)
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have htime : Tendsto (fun k => u (φ k)) atTop (𝓝 b) := hu_tendsto.comp hφtop
  have hqfst : Tendsto (fun k => u (φ k)) atTop (𝓝 q.1) := by
    simpa [p, Function.comp_def] using (continuous_fst.tendsto q).comp hpq
  have hq1 : q.1 = b := tendsto_nhds_unique hqfst htime
  have hstate : Tendsto (fun k => x (u (φ k))) atTop (𝓝 q.2) := by
    simpa [p, Function.comp_def] using (continuous_snd.tendsto q).comp hpq
  let xStar : State n := q.2
  have hqK' : (b, xStar) ∈ K := by
    change (b, q.2) ∈ K
    rw [← hq1]
    exact hqK
  have hqD : (b, xStar) ∈ D := hKD hqK'
  obtain ⟨ηt, hηt, ηx, hηx, hFnear⟩ :=
    continuous_field_locally_bounded_at hDopen hFcont hqD
  let r : ℝ := ηx / 2
  let τ : ℝ := min (ηt / 2) ((b - t₀) / 2)
  have hr : 0 < r := by dsimp [r]; positivity
  have hτpos : 0 < τ := by dsimp [τ]; positivity
  have hτηt : τ ≤ ηt / 2 := min_le_left _ _
  have hτt₀ : τ ≤ (b - t₀) / 2 := min_le_right _ _
  have hFbound : ∀ s ∈ Set.Ico (b - τ) b, ∀ y, dist y xStar ≤ r →
      ‖F (s, y)‖ ≤ ‖F (b, xStar)‖ + 1 := by
    intro s hs y hy
    have hdist : dist s b < ηt := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
      calc
        -(s - b) = b - s := by ring
        _ ≤ τ := by linarith [hs.1]
        _ ≤ ηt / 2 := hτηt
        _ < ηt := by linarith [hηt]
    have hsball : s ∈ Metric.ball b ηt := Metric.mem_ball.mpr hdist
    have hylt : dist y xStar < ηx := by
      calc
        dist y xStar ≤ r := hy
        _ < ηx := by dsimp [r]; linarith [hηx]
    exact hFnear s hsball y (Metric.mem_ball.mpr hylt)
  let C : NNReal := ⟨‖F (b, xStar)‖ + 1, by positivity⟩
  have hCpos : 0 < (C : ℝ) := by
    change 0 < ‖F (b, xStar)‖ + 1
    positivity
  let δ : ℝ := min τ (r / (4 * ((C : ℝ) + 1)))
  have hδpos : 0 < δ := by dsimp [δ]; exact lt_min hτpos (by positivity)
  have hδτ : δ ≤ τ := min_le_left _ _
  have hδr : δ ≤ r / (4 * ((C : ℝ) + 1)) := min_le_right _ _
  have hδt₀ : δ ≤ (b - t₀) / 2 := hδτ.trans hτt₀
  have hnearTime : ∀ᶠ k : ℕ in atTop, u (φ k) ∈ Set.Ioo (b - δ) (b + 1) :=
    htime.eventually (Ioo_mem_nhds (by linarith [hδpos]) (by linarith))
  have hnearState : ∀ᶠ k : ℕ in atTop,
      x (u (φ k)) ∈ Metric.ball xStar (r / 2) :=
    hstate.eventually (Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hnearTime
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hnearState
  let j := max N M
  let tStart := u (φ j)
  have htStartNear : b - δ < tStart := by simpa [tStart] using (hN j (le_max_left _ _)).1
  have htStartLt : tStart < b := (hu (φ j)).2
  have htStart₀ : t₀ < tStart := by linarith [htStartNear, hδt₀]
  have hstart : dist (x tStart) xStar < r / 2 := by
    have hm := Metric.mem_ball.mp (hM j (le_max_right _ _))
    simpa [tStart] using hm
  have hgap : b - tStart < r / (4 * ((C : ℝ) + 1)) := by
    linarith [htStartNear, hδr]
  have hratio : (C : ℝ) / ((C : ℝ) + 1) < 1 :=
    (div_lt_one (by positivity)).2 (by linarith)
  have hfrac : (C : ℝ) * (r / (4 * ((C : ℝ) + 1))) < r / 4 := by
    calc
      (C : ℝ) * (r / (4 * ((C : ℝ) + 1))) =
          (r / 4) * ((C : ℝ) / ((C : ℝ) + 1)) := by field_simp
      _ < r / 4 := mul_lt_of_lt_one_right (by positivity) hratio
  have hsmall : (C : ℝ) * (b - tStart) < r / 2 := by
    calc
      (C : ℝ) * (b - tStart) <
          (C : ℝ) * (r / (4 * ((C : ℝ) + 1))) := mul_lt_mul_of_pos_left hgap hCpos
      _ < r / 4 := hfrac
      _ < r / 2 := by linarith [hr]
  have hspeed : ∀ s ∈ Set.Ico tStart b, dist (x s) xStar ≤ r →
      ‖F (s, x s)‖₊ ≤ C := by
    intro s hs hball
    have hlow : b - τ ≤ tStart := by linarith [htStartNear, hδτ]
    have hsTube : s ∈ Set.Ico (b - τ) b := ⟨hlow.trans hs.1, hs.2⟩
    have hnorm := hFbound s hsTube (x s) hball
    exact_mod_cast hnorm
  have hstay : ∀ s ∈ Set.Ico tStart b, dist (x s) xStar ≤ r :=
    stays_in_ball_of_local_speed_bound ha htStart₀ hxCont
      hderivIco hspeed hr hstart hsmall
  have htailBound : ∀ s ∈ Set.Ico tStart b, ‖F (s, x s)‖₊ ≤ C := by
    intro s hs
    exact hspeed s hs (hstay s hs)
  have huTail : ∀ᶠ k : ℕ in atTop, u (φ k) ∈ Set.Ico tStart b := by
    have hnear : ∀ᶠ k : ℕ in atTop, u (φ k) ∈ Set.Ioo tStart (b + 1) :=
      htime.eventually (Ioo_mem_nhds htStartLt (by linarith))
    filter_upwards [hnear] with k hk
    exact ⟨hk.1.le, (hu (φ k)).2⟩
  refine ⟨xStar, hqK', ?_⟩
  exact endpoint_limit_of_bounded_derivative_sequence (ha.trans htStart₀) htStartLt
    (by
      intro s hs
      exact hderivIco s ⟨le_trans (le_of_lt htStart₀) hs.1, hs.2⟩)
    htailBound (fun k => u (φ k)) huTail htime hstate

/-- If no endpoint limit lies in `D`, a solution eventually leaves every compact subset of `D`. -/
theorem compact_escape_of_no_endpoint_limit {n : ℕ}
    {D : Set (ℝ × State n)} {F : ℝ × State n → State n}
    {a t₀ b : ℝ} {x₀ : State n} {x : ℝ → State n}
    (ha : a < t₀) (ht₀ : t₀ < b)
    (hDopen : IsOpen D) (hFcont : ContinuousOn F D)
    (hsol : ClassicalSolution D F (Set.Ioo a b) t₀ x₀ x)
    {K : Set (ℝ × State n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hnoLimit : ∀ xStar, (b, xStar) ∈ D →
      ¬ (∀ ε > 0, ∃ δ > 0, ∀ t, b - δ < t → t < b → dist (x t) xStar < ε)) :
    ∃ tK, tK ∈ Set.Ico t₀ b ∧ ∀ t ∈ Set.Ico tK b, (t, x t) ∉ K := by
  classical
  by_contra hEscape
  have hrec : ∀ s ∈ Set.Ico t₀ b, ∃ t ∈ Set.Ico s b, (t, x t) ∈ K := by
    intro s hs
    by_contra hnoReturn
    apply hEscape
    refine ⟨s, hs, ?_⟩
    intro t ht htk
    exact hnoReturn ⟨t, ht, htk⟩
  have hseq : ∀ n : ℕ, ∃ t, t ∈ Set.Ico t₀ b ∧
      b - 1 / ((n : ℝ) + 1) < t ∧ (t, x t) ∈ K := by
    intro n
    have hrecip : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hmax : max t₀ (b - 1 / (2 * ((n : ℝ) + 1))) ∈ Set.Ico t₀ b := by
      constructor
      · exact le_max_left _ _
      · apply max_lt_iff.mpr
        constructor
        · exact ht₀
        · have hhalfPos : 0 < 1 / (2 * ((n : ℝ) + 1)) := by positivity
          linarith
    obtain ⟨t, ht, htk⟩ := hrec (max t₀ (b - 1 / (2 * ((n : ℝ) + 1)))) hmax
    refine ⟨t, ?_, ?_, htk⟩
    · exact ⟨le_trans (le_max_left _ _) ht.1, ht.2⟩
    · have hhalf : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
        apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
        nlinarith [show 0 < (n : ℝ) + 1 by positivity]
      have hle := (le_max_right t₀ (b - 1 / (2 * ((n : ℝ) + 1)))).trans ht.1
      linarith
  choose u hu hnear hreturn using hseq
  have hrecip : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_tendsto : Tendsto u atTop (𝓝 b) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hrecip.eventually (Iio_mem_nhds hε)] with n hn
    have hdist : dist (u n) b ≤ 1 / ((n : ℝ) + 1) := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [(hu n).2])]
      nlinarith [hnear n]
    exact hdist.trans_lt hn
  obtain ⟨xStar, hxK, hxlim⟩ :=
    compact_returns_force_finite_endpoint_limit ha ht₀ hDopen hFcont hsol hK hKD
      u hu hu_tendsto hreturn
  exact (hnoLimit xStar (hKD hxK)) hxlim

/-- If no left endpoint limit lies in `D`, a solution eventually leaves every compact subset of `D` as time approaches its left endpoint. -/
theorem compact_escape_left_of_no_endpoint_limit {n : ℕ}
    {D : Set (ℝ × State n)} {F : ℝ × State n → State n}
    {a t₀ b : ℝ} {x₀ : State n} {x : ℝ → State n}
    (ha : a < t₀) (ht₀ : t₀ < b)
    (hDopen : IsOpen D) (hFcont : ContinuousOn F D)
    (hsol : ClassicalSolution D F (Set.Ioo a b) t₀ x₀ x)
    {K : Set (ℝ × State n)} (hK : IsCompact K) (hKD : K ⊆ D)
    (hnoLimit : ∀ xStar, (a, xStar) ∈ D →
      ¬ (∀ ε > 0, ∃ δ > 0, ∀ t, a < t → t < a + δ → dist (x t) xStar < ε)) :
    ∃ tK, tK ∈ Set.Ioc a t₀ ∧ ∀ t ∈ Set.Ioc a tK, (t, x t) ∉ K := by
  classical
  let ρ : ℝ × State n → ℝ × State n := fun p => (-p.1, p.2)
  let Drev : Set (ℝ × State n) := ρ ⁻¹' D
  let Frev : ℝ × State n → State n := fun p => -F (ρ p)
  let xrev : ℝ → State n := x ∘ Neg.neg
  let Krev : Set (ℝ × State n) := ρ '' K
  have hρcont : Continuous ρ := by fun_prop
  have hDrevOpen : IsOpen Drev := by
    exact hDopen.preimage hρcont
  have hFrevcont : ContinuousOn Frev Drev := by
    change ContinuousOn (fun p => -F (ρ p)) Drev
    have hFcomp : ContinuousOn (fun p => F (ρ p)) Drev := by
      exact hFcont.comp' (f := ρ) (s := Drev) (t := D)
        (show ContinuousOn ρ Drev from hρcont.continuousOn) (by
          intro p hp
          change ρ p ∈ D at hp
          exact hp)
    have hneg : ContinuousOn (fun y : State n => -y) (Set.univ : Set (State n)) :=
      continuous_neg.continuousOn
    exact hneg.comp' (f := fun p => F (ρ p)) (s := Drev) (t := Set.univ)
      hFcomp (by intro p hp; exact Set.mem_univ _)
  have hKrevCompact : IsCompact Krev := by
    exact hK.image hρcont
  have hKrevD : Krev ⊆ Drev := by
    rintro p ⟨q, hqK, rfl⟩
    change ρ (ρ q) ∈ D
    simpa [ρ] using hKD hqK
  have hnegMaps : Set.MapsTo (fun s : ℝ => -s) (Set.Ioo (-b) (-a)) (Set.Ioo a b) := by
    intro s hs
    constructor <;> linarith [hs.1, hs.2]
  rcases hsol with ⟨_, _, _, hx₀, hxD, hxC1, hxderiv⟩
  have hxrevC1 : ContDiffOn ℝ 1 xrev (Set.Ioo (-b) (-a)) := by
    have hnegC1 : ContDiffOn ℝ 1 Neg.neg (Set.Ioo (-b) (-a)) := by fun_prop
    simpa [xrev, Function.comp_def] using hxC1.comp hnegC1 hnegMaps
  have hxrevDeriv : ∀ s ∈ Set.Ioo (-b) (-a),
      HasDerivWithinAt xrev (Frev (s, xrev s)) (Set.Ioo (-b) (-a)) s := by
    intro s hs
    simpa [xrev, Frev, ρ] using
      (hxderiv (-s) (hnegMaps hs)).scomp s
        (hasDerivAt_neg s).hasDerivWithinAt hnegMaps
  let m : ℝ := ((-b) + (-a)) / 2
  let m' : ℝ := (m + (-a)) / 2
  have hm : m ∈ Set.Ioo (-b) (-a) := by
    dsimp [m]
    constructor <;> linarith
  have hm' : m' ∈ Set.Ioo (-b) (-a) := by
    dsimp [m']
    constructor <;> linarith [hm.1, hm.2]
  have hmm : m < m' := by dsimp [m, m']; linarith [hm.2]
  have ht₀rev : -t₀ ∈ Set.Ioo (-b) (-a) := by
    constructor <;> linarith [ha, ht₀]
  have hxrevD : ∀ s ∈ Set.Ioo (-b) (-a), (s, xrev s) ∈ Drev := by
    intro s hs
    change ρ (s, x (-s)) ∈ D
    exact hxD (-s) (hnegMaps hs)
  have hsolRev : ClassicalSolution Drev Frev (Set.Ioo (-b) (-a)) (-t₀) x₀ xrev := by
    refine ⟨ordConnected_Ioo, ⟨m, hm, m', hm', hmm⟩, ht₀rev, ?_, hxrevD, hxrevC1, hxrevDeriv⟩
    simpa [xrev] using hx₀
  have hnoLimitRev : ∀ y, ((-a), y) ∈ Drev →
      ¬ (∀ ε > 0, ∃ δ > 0, ∀ s, (-a) - δ < s → s < -a → dist (xrev s) y < ε) := by
    intro y hy hlim
    have hyD : (a, y) ∈ D := by simpa [Drev, ρ] using hy
    apply hnoLimit y hyD
    intro ε hε
    obtain ⟨δ, hδ, hδlim⟩ := hlim ε hε
    refine ⟨δ, hδ, ?_⟩
    intro t hta htb
    have hleft : (-a) - δ < -t := by linarith
    have hright : -t < -a := by linarith
    simpa [xrev] using hδlim (-t) hleft hright
  have hEscapeRev := compact_escape_of_no_endpoint_limit
    (a := -b) (t₀ := -t₀) (b := -a) (x₀ := x₀) (x := xrev)
    (neg_lt_neg ht₀) (neg_lt_neg ha) hDrevOpen hFrevcont hsolRev
    hKrevCompact hKrevD hnoLimitRev
  obtain ⟨sK, hsK, htail⟩ := hEscapeRev
  refine ⟨-sK, ?_, ?_⟩
  · exact ⟨by linarith [hsK.2], by linarith [hsK.1]⟩
  · intro t ht htk
    have htneg : -t ∈ Set.Ico sK (-a) :=
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hnot : (-t, xrev (-t)) ∉ Krev := htail (-t) htneg
    apply hnot
    exact ⟨(t, x t), htk, by simp [ρ, xrev]⟩

/-- A fixed point of an autonomous vector field. -/
@[book_ref "de-ode-def-stability"]
def IsEquilibrium {n : ℕ} (U : Set (State n)) (F : State n → State n)
    (xStar : State n) : Prop :=
  xStar ∈ U ∧ F xStar = 0


/-- Lyapunov stability for the maximal trajectories of an autonomous vector field. -/
@[book_ref "de-ode-def-stability"]
def LyapunovStable {n : ℕ} (U : Set (State n)) (xStar : State n)
    (I : State n → Set ℝ) (trajectory : State n → ℝ → State n) : Prop :=
  ∀ ε > 0, Metric.closedBall xStar ε ⊆ U → ∃ δ > 0, ∀ x₀ ∈ U,
    ‖x₀ - xStar‖ < δ → (∀ t, 0 ≤ t → t ∈ I x₀) ∧
      ∀ t, 0 ≤ t → ‖trajectory x₀ t - xStar‖ < ε

/-- Local asymptotic stability: Lyapunov stability and attraction of all nearby states. -/
@[book_ref "de-ode-def-stability"]
def LocallyAsymptoticallyStable {n : ℕ} (U : Set (State n)) (xStar : State n)
    (I : State n → Set ℝ) (trajectory : State n → ℝ → State n) : Prop :=
  LyapunovStable U xStar I trajectory ∧ ∃ δ₀ > 0, ∀ x₀ ∈ U,
    ‖x₀ - xStar‖ < δ₀ → (∀ t, 0 ≤ t → t ∈ I x₀) ∧
      Tendsto (trajectory x₀) atTop (𝓝 xStar)

/-- Exponential stability with a uniform rate and forward existence for nearby initial states. -/
@[book_ref "de-ode-def-stability"]
def ExponentiallyStable {n : ℕ} (U : Set (State n)) (xStar : State n)
    (I : State n → Set ℝ) (trajectory : State n → ℝ → State n) : Prop :=
  ∃ δ₀ C α : ℝ, 0 < δ₀ ∧ 0 < C ∧ 0 < α ∧ ∀ x₀ ∈ U,
    ‖x₀ - xStar‖ < δ₀ → ∀ t ≥ 0, t ∈ I x₀ ∧
      ‖trajectory x₀ t - xStar‖ ≤ C * Real.exp (-α * t) * ‖x₀ - xStar‖

/-- Global asymptotic stability on the full state space. -/
@[book_ref "de-ode-def-stability"]
def GloballyAsymptoticallyStable {n : ℕ} (xStar : State n)
    (I : State n → Set ℝ) (trajectory : State n → ℝ → State n) : Prop :=
  LyapunovStable Set.univ xStar I trajectory ∧
    ∀ x₀, Tendsto (trajectory x₀) atTop (𝓝 xStar)

/-- Positive invariance along a prescribed family of maximal forward trajectories. -/
@[book_ref "de-ode-def-pos-inv"]
def PositivelyInvariant {n : ℕ} (S : Set (State n))
    (I : State n → Set ℝ) (trajectory : State n → ℝ → State n) : Prop :=
  ∀ x₀ ∈ S, ∀ t, 0 ≤ t → t ∈ I x₀ → trajectory x₀ t ∈ S

/-- The continuous vector field in the delay-solution example. -/
noncomputable def squareRootAbsVectorField (x : ℝ) : ℝ := Real.sqrt |x|

/-- In every neighborhood of zero, the square-root field violates every finite
state-Lipschitz estimate at the pair `(h, 0)`. -/
@[book_ref "de-ode-ex2"]
theorem squareRootAbs_not_locallyLipschitz (r : ℝ) (hr : 0 < r) (L : ℝ) (hL : 0 ≤ L) :
    ∃ h, 0 < h ∧ h < r ∧
      L * |h - 0| < |squareRootAbsVectorField h - squareRootAbsVectorField 0| := by
  let h := min (r / 2) ((L + 1)⁻¹ ^ 2)
  have hh : 0 < h := lt_min (by linarith) (by positivity)
  have hhr : h < r := by
    dsimp [h]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hbound : h ≤ ((L + 1)⁻¹) ^ 2 := by
    dsimp [h]
    exact min_le_right _ _
  have hsqrt : Real.sqrt h ≤ (L + 1)⁻¹ := by
    have hsq : (Real.sqrt h) ^ 2 = h := by
      rw [Real.sq_sqrt (le_of_lt hh)]
    have hsqrt_nonneg : 0 ≤ Real.sqrt h := Real.sqrt_nonneg _
    have hinv_nonneg : 0 ≤ (L + 1)⁻¹ := by positivity
    nlinarith
  have hratio : L * Real.sqrt h < 1 := by
    have hmul : L * Real.sqrt h ≤ L * (L + 1)⁻¹ := mul_le_mul_of_nonneg_left hsqrt hL
    have hfrac : L * (L + 1)⁻¹ < 1 := by
      have hden : 0 < L + 1 := by linarith
      calc
        L * (L + 1)⁻¹ = L / (L + 1) := by rw [div_eq_mul_inv]
        _ < 1 := (div_lt_one hden).2 (by linarith)
    exact hmul.trans_lt hfrac
  have hsquare : (Real.sqrt h) ^ 2 = h := by
    rw [Real.sq_sqrt (le_of_lt hh)]
  have hineq : L * h < Real.sqrt h := by
    calc
      L * h = L * (Real.sqrt h) ^ 2 := by rw [hsquare]
      _ = (L * Real.sqrt h) * Real.sqrt h := by ring
      _ < 1 * Real.sqrt h := mul_lt_mul_of_pos_right hratio (Real.sqrt_pos.2 hh)
      _ = Real.sqrt h := one_mul _
  refine ⟨h, hh, hhr, ?_⟩
  simpa [squareRootAbsVectorField, abs_of_pos hh, Real.sqrt_zero,
    abs_of_pos (Real.sqrt_pos.2 hh)] using hineq

/-- The matrix exponential `e^(t A)`, represented by Mathlib's convergent power series. -/
@[book_ref "de-ode-def-mat-exp"]
noncomputable def MatrixExponential {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (t • A)

/-- The matrix exponential starts at the identity. -/
@[book_ref "de-ode-prop-mat-exp"]
theorem matrixExponential_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    MatrixExponential A 0 = 1 := by
  simp [MatrixExponential]

/-- The matrix exponential satisfies its semigroup law. -/
@[book_ref "de-ode-prop-mat-exp"]
theorem matrixExponential_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t s : ℝ) :
    MatrixExponential A (t + s) = MatrixExponential A t * MatrixExponential A s := by
  rw [MatrixExponential, MatrixExponential, MatrixExponential, add_smul]
  exact Matrix.exp_add_of_commute (t • A) (s • A)
    ((Commute.refl A).smul_left t |>.smul_right s)

/-- The inverse of `e^(t A)` is `e^(-t A)`. -/
@[book_ref "de-ode-prop-mat-exp"]
theorem matrixExponential_mul_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    MatrixExponential A t * MatrixExponential A (-t) = 1 := by
  rw [← matrixExponential_add A t (-t)]
  simp [MatrixExponential]

open scoped Matrix
set_option synthInstance.maxHeartbeats 100000 in
/-- The matrix exponential agrees with the exponential of its Euclidean operator. -/
theorem matrixExponential_toEuclideanCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (MatrixExponential A t) =
      NormedSpace.exp (t • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A) := by
  let ψ := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm
  letI : NormedAddCommGroup (Matrix (Fin n) (Fin n) ℝ) := Matrix.frobeniusNormedAddCommGroup
  letI : NormedSpace ℝ (Matrix (Fin n) (Fin n) ℝ) := Matrix.frobeniusNormedSpace
  have hcont : Continuous ψ := ψ.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hsum : HasSum (fun k : ℕ => (Nat.factorial k : ℝ)⁻¹ •
      (t • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A) ^ k)
      (NormedSpace.exp (t • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A)) :=
    NormedSpace.exp_series_hasSum_exp' (t • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A)
  have hmap := hsum.map ψ hcont
  have hmap' : HasSum (fun k : ℕ => (Nat.factorial k : ℝ)⁻¹ • (t • A) ^ k)
      (ψ (NormedSpace.exp (t • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A))) := by
    convert hmap using 1
    funext k
    simp [ψ, map_smul, map_pow]
  rw [MatrixExponential, NormedSpace.exp_eq_tsum ℝ]
  calc
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) _ =
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))
          (ψ (NormedSpace.exp (t • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A))) := congrArg _ hmap'.tsum_eq
    _ = NormedSpace.exp (t • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A) := by simp [ψ]

set_option synthInstance.maxHeartbeats 100000 in
/-- The Euclidean-operator exponential acting on a fixed state solves the homogeneous
linear system with generator A. -/
theorem matrixExponential_operator_apply_hasDerivAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : State n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A) x)
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A)
        (NormedSpace.exp (t • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A) x)) t := by
  let C : State n →L[ℝ] State n := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A
  have h := (hasDerivAt_exp_smul_const' C t).clm_apply (hasDerivAt_const t x)
  simpa [C] using h

set_option synthInstance.maxHeartbeats 100000 in
/-- The matrix exponential acting on a fixed state has derivative A times its value. -/
theorem matrixExponential_apply_hasDerivAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : State n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (MatrixExponential A s) x)
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (MatrixExponential A t) x)) t := by
  let C : State n →L[ℝ] State n := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A
  have h := matrixExponential_operator_apply_hasDerivAt A x t
  have hfun : (fun s : ℝ => Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (MatrixExponential A s) x) =
      (fun s : ℝ => NormedSpace.exp (s • C) x) := by
    funext s
    simpa [C] using congrArg (fun L : State n →L[ℝ] State n => L x)
      (matrixExponential_toEuclideanCLM A s)
  have htarget : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (MatrixExponential A t)) x) =
      C (NormedSpace.exp (t • C) x) := by
    rw [matrixExponential_toEuclideanCLM]
  rw [hfun, htarget]
  exact h
/-- The explicit solution of `x' = -2x + e^t`, `x(0) = 0`. -/
@[book_ref "de-ode-ex3"]
noncomputable def linearForcedResponse (t : ℝ) : ℝ :=
  (Real.exp t - Real.exp (-2 * t)) / 3

/-- The forced response satisfies the stated scalar linear differential equation. -/
@[book_ref "de-ode-ex3"]
theorem linearForcedResponse_hasDerivAt (t : ℝ) :
    HasDerivAt linearForcedResponse (-2 * linearForcedResponse t + Real.exp t) t := by
  have h₁ : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
  have h₂ : HasDerivAt (fun s : ℝ => Real.exp (-2 * s))
      (-2 * Real.exp (-2 * t)) t := by
    convert (Real.hasDerivAt_exp (-2 * t)).comp t
      ((hasDerivAt_id t).const_mul (-2)) using 1
    simp [Function.comp_def]
    ring
  have h := (h₁.sub h₂).div_const 3
  change HasDerivAt (fun s => (Real.exp s - Real.exp (-2 * s)) / 3)
    (-2 * ((Real.exp t - Real.exp (-2 * t)) / 3) + Real.exp t) t
  convert h using 1
  ring

/-- The forced solution has the required initial value. -/
@[book_ref "de-ode-ex3"]
theorem linearForcedResponse_initial : linearForcedResponse 0 = 0 := by
  simp [linearForcedResponse]

/-- The quadratic first integral for `x' = y`, `y' = -4x` has zero orbital derivative. -/
@[book_ref "de-ode-ex4"]
theorem invariantEllipse_energy_balance (x y xdot ydot : ℝ)
    (hx : xdot = y) (hy : ydot = -4 * x) :
    4 * x * xdot + y * ydot = 0 := by
  rw [hx, hy]
  ring

/-- The quadratic energy is positive except at the origin. -/
@[book_ref "de-ode-ex4"]
theorem invariantEllipse_positive_definite (x y : ℝ) :
    0 < 2 * x ^ 2 + y ^ 2 / 2 ↔ x ≠ 0 ∨ y ≠ 0 := by
  constructor
  · intro h
    by_contra hn
    simp only [not_or, not_not] at hn
    rw [hn.1, hn.2] at h
    norm_num at h
  · rintro (hx | hy)
    · have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
      nlinarith [sq_nonneg y]
    · have hy2 : 0 < y ^ 2 := sq_pos_of_ne_zero hy
      nlinarith [sq_nonneg x]

/-- For `V(x) = x²/2`, its orbital derivative along `x' = -x³` is `-x⁴`. -/
@[book_ref "de-ode-ex5"]
theorem cubicLyapunov_derivative (x xdot : ℝ) (hx : xdot = -x ^ 3) :
    x * xdot = -x ^ 4 := by
  rw [hx]
  ring

/-- The Lyapunov function `V(x) = x²/2` is positive definite. -/
@[book_ref "de-ode-ex5"]
theorem cubicLyapunov_positive_definite (x : ℝ) :
    0 < x ^ 2 / 2 ↔ x ≠ 0 := by
  constructor
  · intro h hx
    subst x
    norm_num at h
  · intro hx
    have hsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    positivity

/-- Integral-form Grönwall inequality on a compact forward time interval. -/
@[book_ref "de-ode-gronwall"]
theorem gronwall_inequality_integral {t₀ T A B : ℝ} {u : ℝ → ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : ContinuousOn u (Set.Icc t₀ (t₀ + T)))
    (hu_nonneg : ∀ t ∈ Set.Icc t₀ (t₀ + T), 0 ≤ u t)
    (hineq : ∀ t ∈ Set.Icc t₀ (t₀ + T),
      u t ≤ A + B * ∫ s in t₀..t, u s) :
    ∀ t ∈ Set.Icc t₀ (t₀ + T), u t ≤ A * Real.exp (B * (t - t₀)) := by
  let b := t₀ + T
  let w : ℝ → ℝ := fun t => A + B * ∫ s in t₀..t, u s
  have htb : t₀ ≤ b := by dsimp [b]; linarith
  have hu_cont : ContinuousOn u (Set.Icc t₀ b) := by simpa [b] using hu
  have hu_nonneg_b : ∀ t ∈ Set.Icc t₀ b, 0 ≤ u t := by simpa [b] using hu_nonneg
  have hineq_b : ∀ t ∈ Set.Icc t₀ b,
      u t ≤ A + B * ∫ s in t₀..t, u s := by simpa [b] using hineq
  have hsub : Set.uIcc t₀ b ⊆ Set.Icc t₀ b :=
    uIcc_subset_Icc (by exact ⟨le_rfl, htb⟩) (by exact ⟨htb, le_rfl⟩)
  have hint : IntervalIntegrable u MeasureTheory.volume t₀ b := by
    apply ContinuousOn.intervalIntegrable
    exact hu_cont.mono hsub
  have hprim_cont : ContinuousOn (fun t => ∫ s in t₀..t, u s) (Set.Icc t₀ b) :=
    (intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc).mono Icc_subset_uIcc
  have hw_cont : ContinuousOn w (Set.Icc t₀ b) := by
    have hcoeff : ContinuousOn (fun t : ℝ => B * ∫ s in t₀..t, u s) (Set.Icc t₀ b) :=
      continuousOn_const.mul hprim_cont
    have hsum : ContinuousOn (fun t : ℝ => A + B * ∫ s in t₀..t, u s)
        (Set.Icc t₀ b) := continuousOn_const.add hcoeff
    simpa [w] using hsum
  have hprim_deriv (x : ℝ) (hx : x ∈ Set.Ico t₀ b) :
      HasDerivWithinAt (fun y => ∫ s in t₀..y, u s) (u x) (Set.Icc t₀ b) x := by
    letI : Fact (x ∈ Set.Icc t₀ b) := ⟨⟨hx.1, hx.2.le⟩⟩
    have hsegment : Set.uIcc t₀ x ⊆ Set.Icc t₀ b :=
      uIcc_subset_Icc (by exact ⟨le_rfl, htb⟩) (by exact ⟨hx.1, hx.2.le⟩)
    have hint' : IntervalIntegrable u MeasureTheory.volume t₀ x := by
      apply ContinuousOn.intervalIntegrable
      exact hu_cont.mono hsegment
    exact intervalIntegral.integral_hasDerivWithinAt_right hint'
      (hu_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      (hu_cont x ⟨hx.1, hx.2.le⟩)
  have hlocal (x : ℝ) (hx : x ∈ Set.Ico t₀ b) :
      Set.Icc t₀ b ∈ 𝓝[Set.Ici x] x := by
    exact Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) (by
      intro y hy
      exact ⟨le_trans hx.1 hy.1, hy.2⟩)
  have hw_deriv : ∀ x ∈ Set.Ico t₀ b,
      HasDerivWithinAt w (B * u x) (Set.Ici x) x := by
    intro x hx
    have h := (hprim_deriv x hx).mono_of_mem_nhdsWithin (hlocal x hx)
    simpa [w] using (h.const_mul B).const_add A
  have hw_nonneg : ∀ x ∈ Set.Icc t₀ b, 0 ≤ w x := by
    intro x hx
    have hIntegral : 0 ≤ ∫ s in t₀..x, u s := by
      apply intervalIntegral.integral_nonneg hx.1
      intro s hs
      exact hu_nonneg_b s ⟨hs.1, le_trans hs.2 hx.2⟩
    dsimp [w]
    exact add_nonneg hA (mul_nonneg hB hIntegral)
  have hw_deriv_bound : ∀ x ∈ Set.Ico t₀ b,
      ‖B * u x‖ ≤ B * ‖w x‖ := by
    intro x hx
    have hxIcc : x ∈ Set.Icc t₀ b := ⟨hx.1, hx.2.le⟩
    calc
      ‖B * u x‖ = B * u x := by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hB (hu_nonneg_b x hxIcc))]
      _ ≤ B * w x := mul_le_mul_of_nonneg_left (hineq_b x hxIcc) hB
      _ = B * ‖w x‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw_nonneg x hxIcc)]
  have hw_initial : ‖w t₀‖ ≤ A := by
    rw [Real.norm_eq_abs, show w t₀ = A by simp [w], abs_of_nonneg hA]
  have hw_bound := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := w) (f' := fun x => B * u x) (δ := A) (K := B) (ε := 0)
    hw_cont hw_deriv hw_initial (by
      intro x hx
      simpa using hw_deriv_bound x hx)
  intro t ht
  have ht' : t ∈ Set.Icc t₀ b := by simpa [b] using ht
  calc
    u t ≤ w t := hineq_b t ht'
    _ = ‖w t‖ := by rw [Real.norm_eq_abs, abs_of_nonneg (hw_nonneg t ht')]
    _ ≤ gronwallBound A B 0 (t - t₀) := hw_bound t ht'
    _ = A * Real.exp (B * (t - t₀)) := by rw [gronwallBound_ε0]

private theorem ftcFilter_of_ordConnected {I : Set ℝ} (hI : OrdConnected I)
    (t : ℝ) (ht : t ∈ I) :
    intervalIntegral.FTCFilter t (𝓝[I] t) (𝓝[I] t) := by
  have hprincipal : TendstoIxxClass Set.Ioc (𝓟 I) (𝓟 I) :=
    (tendstoIxxClass_principal).2 (by
      intro a ha b hb
      exact Ioc_subset_Icc_self.trans (hI.out ha hb))
  letI : TendstoIxxClass Set.Ioc (𝓝 t) (𝓝 t) := inferInstance
  letI : TendstoIxxClass Set.Ioc (𝓟 I) (𝓟 I) := hprincipal
  have hIxx : TendstoIxxClass Set.Ioc (𝓝[I] t) (𝓝[I] t) := by
    change TendstoIxxClass Set.Ioc (𝓝 t ⊓ 𝓟 I) (𝓝 t ⊓ 𝓟 I)
    exact tendstoIxxClass_inf
  haveI : (𝓝[I] t).IsMeasurablyGenerated :=
    hI.measurableSet.nhdsWithin_isMeasurablyGenerated t
  letI : TendstoIxxClass Set.Ioc (𝓝[I] t) (𝓝[I] t) := hIxx
  exact ⟨pure_le_nhdsWithin ht, inf_le_left⟩

/-- On an interval, a classical ODE solution is equivalent to its integral equation. -/
@[book_ref "de-ode-lem-integral"]
theorem classicalSolution_iff_integral_equation {n : ℕ}
    {D : Set (ℝ × State n)} {f : ℝ × State n → State n}
    {I : Set ℝ} {t₀ : ℝ} {x₀ : State n} {x : ℝ → State n}
    (hI : OrdConnected I) (hI_nontrivial : ∃ s ∈ I, ∃ t ∈ I, s < t)
    (ht₀ : t₀ ∈ I) (hf : ContinuousOn f D)
    (hxD : ∀ t ∈ I, (t, x t) ∈ D) :
    ClassicalSolution D f I t₀ x₀ x ↔
      ContinuousOn x I ∧ ∀ t ∈ I, x t = x₀ + ∫ s in t₀..t, f (s, x s) := by
  have hI_unique : UniqueDiffOn ℝ I := by
    obtain ⟨a, ha, b, hb, hab⟩ := hI_nontrivial
    have habs : Set.Ioo a b ⊆ I := (Ioo_subset_Icc_self).trans (hI.out ha hb)
    have hmid : (a + b) / 2 ∈ Set.Ioo a b := by constructor <;> linarith
    have hInterior : (interior I).Nonempty :=
      ⟨(a + b) / 2, (interior_mono habs) (by simpa using hmid)⟩
    exact uniqueDiffOn_convex (OrdConnected.convex hI) hInterior
  constructor
  · intro hsol
    rcases hsol with ⟨_, _, _, hinit, hgraph, hC1, hderiv⟩
    have hxcont : ContinuousOn x I := hC1.continuousOn
    have hgcont : ContinuousOn (fun s => f (s, x s)) I := by
      exact hf.comp (continuousOn_id.prodMk hxcont) hgraph
    refine ⟨hxcont, ?_⟩
    intro t ht
    have hseg : Set.uIcc t₀ t ⊆ I := hI.uIcc_subset ht₀ ht
    have hderivSeg : ∀ s ∈ Set.Ioo (min t₀ t) (max t₀ t),
        HasDerivWithinAt x (f (s, x s)) (Set.Ioi s) s := by
      intro s hs
      by_cases hle : t₀ ≤ t
      · have hs' : s ∈ Set.Ioo t₀ t := by simpa [min_eq_left hle, max_eq_right hle] using hs
        have hIcc : Set.Icc t₀ t ⊆ I := hI.out ht₀ ht
        have hsI : s ∈ I := hIcc ⟨hs'.1.le, hs'.2.le⟩
        have hnhds : I ∈ 𝓝 s := Filter.mem_of_superset
          (Ioo_mem_nhds hs'.1 hs'.2) (fun y hy => hIcc ⟨hy.1.le, hy.2.le⟩)
        exact (hderiv s hsI).hasDerivAt hnhds |>.hasDerivWithinAt
      · have hlt : t < t₀ := lt_of_not_ge hle
        have hs' : s ∈ Set.Ioo t t₀ := by simpa [min_eq_right hlt.le, max_eq_left hlt.le] using hs
        have hIcc : Set.Icc t t₀ ⊆ I := hI.out ht ht₀
        have hsI : s ∈ I := hIcc ⟨hs'.1.le, hs'.2.le⟩
        have hnhds : I ∈ 𝓝 s := Filter.mem_of_superset
          (Ioo_mem_nhds hs'.1 hs'.2) (fun y hy => hIcc ⟨hy.1.le, hy.2.le⟩)
        exact (hderiv s hsI).hasDerivAt hnhds |>.hasDerivWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (hxcont.mono hseg) hderivSeg (hgcont.mono hseg).intervalIntegrable
    rw [hftc, hinit]
    abel
  · rintro ⟨hxcont, hxint⟩
    let g : ℝ → State n := fun s => f (s, x s)
    have hgcont : ContinuousOn g I := by
      exact hf.comp (continuousOn_id.prodMk hxcont) hxD
    have hderiv : ∀ t ∈ I, HasDerivWithinAt x (g t) I t := by
      intro t ht
      letI := ftcFilter_of_ordConnected hI t ht
      have hseg : Set.uIcc t₀ t ⊆ I := hI.uIcc_subset ht₀ ht
      have hint : IntervalIntegrable g MeasureTheory.volume t₀ t := by
        apply ContinuousOn.intervalIntegrable
        exact hgcont.mono hseg
      have hprimitive := intervalIntegral.integral_hasDerivWithinAt_right (s := I) (t := I) hint
        (hgcont.stronglyMeasurableAtFilter_nhdsWithin hI.measurableSet t) (hgcont t ht)
      have heq : ∀ s ∈ I, x s = x₀ + ∫ u in t₀..s, g u := by
        intro s hs
        simpa [g] using hxint s hs
      exact (hprimitive.const_add x₀).congr_of_mem heq ht
    have hxinit : x t₀ = x₀ := by simpa using hxint t₀ ht₀
    have hC1 : ContDiffOn ℝ 1 x I := by
      rw [contDiffOn_one_iff_derivWithin hI_unique]
      refine ⟨fun t ht => (hderiv t ht).differentiableWithinAt, ?_⟩
      have hderiv_eq : ∀ t ∈ I, derivWithin x I t = g t := by
        intro t ht
        exact (hderiv t ht).derivWithin (hI_unique.uniqueDiffWithinAt ht)
      exact hgcont.congr (fun t ht => hderiv_eq t ht)
    refine ⟨hI, hI_nontrivial, ht₀, hxinit, hxD, hC1, ?_⟩
    intro t ht
    simpa [g] using hderiv t ht


/-- The union defining the maximal interval carries a unique classical solution whenever one local
solution exists and the vector field is locally Lipschitz in the state. -/
theorem exists_classicalSolution_on_maximalInterval {n : ℕ}
    {D : Set (ℝ × State n)} {F : ℝ × State n → State n} {t₀ : ℝ} {x₀ : State n}
    (hLip : LocallyLipschitzInState D F) (hFcont : ContinuousOn F D)
    {I₀ : Set ℝ} {x₀fun : ℝ → State n}
    (hI₀open : IsOpen I₀) (hsol₀ : ClassicalSolution D F I₀ t₀ x₀ x₀fun) :
    ∃ x : ℝ → State n,
      ClassicalSolution D F (MaximalIntervalOfExistence D F t₀ x₀) t₀ x₀ x := by
  classical
  let M := MaximalIntervalOfExistence D F t₀ x₀
  have hMord : OrdConnected M := by
    simpa [M] using maximalIntervalOfExistence_ordConnected D F t₀ x₀
  have hI₀sub : I₀ ⊆ M := by
    simpa [M] using classicalSolution_interval_subset_maximalInterval hI₀open hsol₀
  have hMnontriv : ∃ s ∈ M, ∃ t ∈ M, s < t := by
    rcases hsol₀.2.1 with ⟨s, hs, t, ht, hst⟩
    exact ⟨s, hI₀sub hs, t, hI₀sub ht, hst⟩
  have ht₀M : t₀ ∈ M := hI₀sub hsol₀.2.2.1
  have hBranchExists (t : ℝ) (ht : t ∈ M) :
      ∃ p : Set ℝ × (ℝ → State n),
        IsOpen p.1 ∧ OrdConnected p.1 ∧ t₀ ∈ p.1 ∧ t ∈ p.1 ∧
          ClassicalSolution D F p.1 t₀ x₀ p.2 := by
    change t ∈ ⋃₀ {I : Set ℝ | IsOpen I ∧ OrdConnected I ∧ t₀ ∈ I ∧
      ∃ z : ℝ → State n, ClassicalSolution D F I t₀ x₀ z} at ht
    rcases Set.mem_sUnion.mp ht with ⟨I, hI, htI⟩
    rcases hI.2.2.2 with ⟨z, hz⟩
    exact ⟨(I, z), hI.1, hI.2.1, hI.2.2.1, htI, hz⟩
  let branch := fun (t : ℝ) (ht : t ∈ M) => Classical.choose (hBranchExists t ht)
  have branchSpec (t : ℝ) (ht : t ∈ M) :
      IsOpen (branch t ht).1 ∧ OrdConnected (branch t ht).1 ∧ t₀ ∈ (branch t ht).1 ∧
        t ∈ (branch t ht).1 ∧ ClassicalSolution D F (branch t ht).1 t₀ x₀ (branch t ht).2 :=
    Classical.choose_spec (hBranchExists t ht)
  let x : ℝ → State n := fun t => if ht : t ∈ M then (branch t ht).2 t else 0
  have hBranchEq (t : ℝ) (htM : t ∈ M) :
      ∀ s ∈ (branch t htM).1, x s = (branch t htM).2 s := by
    rcases branchSpec t htM with ⟨hIopen, _, ht₀I, htI, hsolI⟩
    intro s hsI
    have hsM : s ∈ M := by
      change s ∈ MaximalIntervalOfExistence D F t₀ x₀
      exact (classicalSolution_interval_subset_maximalInterval hIopen hsolI) hsI
    rcases branchSpec s hsM with ⟨hJopen, _, ht₀J, hsJ, hsolJ⟩
    have huniq := classicalSolutions_agree_on_open_intersection hLip hIopen hJopen hsolI hsolJ
    have hxbranch : x s = (branch s hsM).2 s := by simp [x, hsM]
    calc
      x s = (branch s hsM).2 s := hxbranch
      _ = (branch t htM).2 s := (huniq s ⟨hsI, hsJ⟩).symm
  have hxGraph : ∀ t ∈ M, (t, x t) ∈ D := by
    intro t htM
    rcases branchSpec t htM with ⟨_, _, _, htI, hsolI⟩
    rcases hsolI with ⟨_, _, _, _, hgraph, _, _⟩
    rw [hBranchEq t htM t htI]
    exact hgraph t htI
  have hxCont : ContinuousOn x M := by
    apply continuousOn_of_forall_continuousAt
    intro t htM
    rcases branchSpec t htM with ⟨hIopen, _, _, htI, hsolI⟩
    rcases hsolI with ⟨_, _, _, _, _, hC1, _⟩
    have hcont : ContinuousOn x (branch t htM).1 := hC1.continuousOn.congr (hBranchEq t htM)
    exact hcont.continuousAt (hIopen.mem_nhds htI)
  have hxIntegral : ∀ t ∈ M, x t = x₀ + ∫ s in t₀..t, F (s, x s) := by
    intro t htM
    rcases branchSpec t htM with ⟨_, hIord, ht₀I, htI, hsolI⟩
    rcases hsolI with ⟨_, hnontriv, _, hinit, hgraph, hC1, hderiv⟩
    have hsolI' : ClassicalSolution D F (branch t htM).1 t₀ x₀ (branch t htM).2 :=
      ⟨hIord, hnontriv, ht₀I, hinit, hgraph, hC1, hderiv⟩
    have hIff := classicalSolution_iff_integral_equation
      (D := D) (f := F) (I := (branch t htM).1) (t₀ := t₀) (x₀ := x₀)
      (x := (branch t htM).2) hIord hnontriv ht₀I hFcont hgraph
    have hsolIntegral := (hIff.mp hsolI').2
    have hseg : Set.uIcc t₀ t ⊆ (branch t htM).1 := hIord.uIcc_subset ht₀I htI
    calc
      x t = (branch t htM).2 t := hBranchEq t htM t htI
      _ = x₀ + ∫ s in t₀..t, F (s, (branch t htM).2 s) := hsolIntegral t htI
      _ = x₀ + ∫ s in t₀..t, F (s, x s) := by
        congr 1
        apply intervalIntegral.integral_congr
        intro s hs
        change F (s, (branch t htM).2 s) = F (s, x s)
        exact congrArg (fun z : State n => F (s, z)) (hBranchEq t htM s (hseg hs)).symm
  have hxSol : ClassicalSolution D F M t₀ x₀ x := by
    apply (classicalSolution_iff_integral_equation
      (D := D) (f := F) (I := M) (t₀ := t₀) (x₀ := x₀) (x := x)
      hMord hMnontriv ht₀M hFcont hxGraph).2
    exact ⟨hxCont, hxIntegral⟩
  exact ⟨x, by simpa [M] using hxSol⟩

/-- On its maximal interval, local state-Lipschitz continuity makes a classical solution unique. -/
theorem classicalSolution_unique_on_maximalInterval {n : ℕ}
    {D : Set (ℝ × State n)} {F : ℝ × State n → State n} {t₀ : ℝ} {x₀ : State n}
    (hLip : LocallyLipschitzInState D F)
    {x y : ℝ → State n}
    (hx : ClassicalSolution D F (MaximalIntervalOfExistence D F t₀ x₀) t₀ x₀ x)
    (hy : ClassicalSolution D F (MaximalIntervalOfExistence D F t₀ x₀) t₀ x₀ y) :
    ∀ t ∈ MaximalIntervalOfExistence D F t₀ x₀, x t = y t := by
  exact classicalSolution_unique_on_open_ordConnected
    (maximalIntervalOfExistence_ordConnected D F t₀ x₀)
    (maximalIntervalOfExistence_isOpen D F t₀ x₀) hx.2.2.1 hLip hx hy

set_option maxHeartbeats 1000000
/-- A solution cannot exit a local state ball if its speed bound times the remaining time is
smaller than the distance from its initial value to the boundary. -/
theorem odeTrajectory_stays_in_closedBall_forward {n : ℕ}
    {D : Set (ℝ × State n)} {F : ℝ × State n → State n}
    {a b t₁ : ℝ} {xStar : State n} {ρ M : ℝ} {x : ℝ → State n}
    (hxCont : ContinuousOn x (Set.Icc a b))
    (hxDeriv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt x (F (t, x t)) (Set.Icc a b) t)
    (hFcont : ContinuousOn F D)
    (hQsub : Set.Icc a b ×ˢ Metric.closedBall xStar ρ ⊆ D)
    (hbound : ∀ t ∈ Set.Icc a b, ∀ y ∈ Metric.closedBall xStar ρ, ‖F (t, y)‖ ≤ M)
    (ht₁ : t₁ ∈ Set.Icc a b) (hρ : 0 < ρ) (hinit : dist (x t₁) xStar < ρ / 2)
    (hstep : ∀ t ∈ Set.Icc t₁ b, M * |t - t₁| ≤ ρ / 2) :
    ∀ t ∈ Set.Icc t₁ b, dist (x t) xStar < ρ := by
  intro t ht
  by_contra hnot
  have hnotBall : x t ∉ Metric.ball xStar ρ := by
    intro hmem
    have hdist : dist (x t) xStar < ρ := by
      simpa [Metric.mem_ball, dist_comm] using hmem
    exact hnot hdist
  let S : Set ℝ := Set.Icc t₁ t ∩ x ⁻¹' (Metric.ball xStar ρ)ᶜ
  have hseg : Set.Icc t₁ t ⊆ Set.Icc a b := by
    intro s hs
    exact ⟨le_trans ht₁.1 hs.1, le_trans hs.2 ht.2⟩
  have hxContSeg : ContinuousOn x (Set.Icc t₁ t) := hxCont.mono hseg
  have hSclosed : IsClosed S := by
    simpa [S] using hxContSeg.preimage_isClosed_of_isClosed isClosed_Icc
      (Metric.isOpen_ball.isClosed_compl)
  have hScompact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hSclosed (by intro s hs; exact hs.1)
  have hSnonempty : S.Nonempty := ⟨t, ⟨⟨ht.1, le_rfl⟩, hnotBall⟩⟩
  obtain ⟨s, hsS, hsmin⟩ := hScompact.exists_isMinOn hSnonempty continuousOn_id
  have ht₁s : t₁ < s := by
    by_contra hle
    have hst : s ≤ t₁ := le_of_not_gt hle
    have hEq : s = t₁ := le_antisymm hst hsS.1.1
    subst s
    have hinit' : x t₁ ∈ Metric.ball xStar ρ := by
      apply Metric.mem_ball.mpr
      have hdist : dist (x t₁) xStar < ρ := hinit.trans (by linarith [hρ])
      simpa [dist_comm] using hdist
    exact hsS.2 hinit'
  let u : ℕ → ℝ := fun k => s - (s - t₁) / ((k : ℝ) + 1)
  have huT : Tendsto u atTop (𝓝 s) := by
    have hrecip : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hmul : Tendsto (fun k : ℕ => (s - t₁) * (1 / ((k : ℝ) + 1))) atTop
        (𝓝 ((s - t₁) * 0)) := by
      simpa using (tendsto_const_nhds.mul hrecip)
    have hsub : Tendsto (fun k : ℕ => s - (s - t₁) * (1 / ((k : ℝ) + 1))) atTop
        (𝓝 (s - ((s - t₁) * 0))) := by
      simpa using (tendsto_const_nhds.sub hmul)
    simpa [u, div_eq_mul_inv] using hsub
  have huSeg (k : ℕ) : u k ∈ Set.Icc t₁ t := by
    have hd_nonneg : 0 ≤ s - t₁ := by linarith [hsS.1.1]
    have hk_nonneg : 0 ≤ (k : ℝ) := by positivity
    have hdiv_le : (s - t₁) / ((k : ℝ) + 1) ≤ s - t₁ := by
      apply (div_le_iff₀ (by positivity)).2
      nlinarith [mul_nonneg hd_nonneg hk_nonneg]
    have hdiv_pos : 0 < (s - t₁) / ((k : ℝ) + 1) := div_pos (by linarith [ht₁s]) (by positivity)
    constructor
    · dsimp [u]
      linarith
    · dsimp [u]
      have : u k < s := by dsimp [u]; linarith [hdiv_pos]
      linarith [this, hsS.1.2]
  have huNotS (k : ℕ) : u k ∉ S := by
    intro huS
    have hle : s ≤ u k := by
      have h := hsmin huS
      simpa using h
    have huklt : u k < s := by
      dsimp [u]
      exact sub_lt_self _ (div_pos (by linarith [ht₁s]) (by positivity))
    exact (not_le_of_gt huklt) hle
  have hβSeq : Tendsto (fun k : ℕ => x (u k)) atTop (𝓝 (x s)) := by
    have huWithin : Tendsto u atTop (𝓝[Set.Icc t₁ t] s) :=
      tendsto_nhdsWithin_iff.mpr ⟨huT, Filter.Eventually.of_forall huSeg⟩
    exact (hxContSeg s hsS.1).tendsto.comp huWithin
  have hseqBall : ∀ᶠ k : ℕ in atTop, x (u k) ∈ Metric.closedBall xStar ρ := by
    filter_upwards [Filter.Eventually.of_forall huSeg] with k hk
    have hball : x (u k) ∈ Metric.ball xStar ρ := by
      by_contra hnotball
      exact huNotS k ⟨hk, hnotball⟩
    exact Metric.ball_subset_closedBall hball
  have hballS : x s ∈ Metric.closedBall xStar ρ :=
    Metric.isClosed_closedBall.mem_of_tendsto hβSeq hseqBall
  have hsafe : ∀ v ∈ Set.Icc t₁ s, x v ∈ Metric.closedBall xStar ρ := by
    intro v hv
    by_cases hvs : v = s
    · subst v
      exact hballS
    · have hvslt : v < s := lt_of_le_of_ne hv.2 hvs
      have hvnotS : v ∉ S := by
        intro hvS
        have hmin' : s ≤ v := by simpa using hsmin hvS
        exact (not_le_of_gt hvslt) hmin'
      have hvball : x v ∈ Metric.ball xStar ρ := by
        by_contra hvnotball
        exact hvnotS ⟨⟨hv.1, le_trans hv.2 hsS.1.2⟩, hvnotball⟩
      exact Metric.ball_subset_closedBall hvball
  have hsegS : Set.Icc t₁ s ⊆ Set.Icc a b := by
    intro v hv
    exact ⟨le_trans ht₁.1 hv.1, le_trans hv.2 (le_trans hsS.1.2 ht.2)⟩
  have hgraphSeg : ∀ v ∈ Set.Icc t₁ s, (v, x v) ∈ D := by
    intro v hv
    exact hQsub ⟨hsegS hv, hsafe v hv⟩
  have hcurveCont : ContinuousOn (fun v => F (v, x v)) (Set.Icc t₁ s) :=
    hFcont.comp (continuousOn_id.prodMk (hxCont.mono hsegS)) hgraphSeg
  have hderivSeg : ∀ v ∈ Set.Ioo t₁ s, HasDerivWithinAt x (F (v, x v)) (Set.Ioi v) v := by
    intro v hv
    have hvPL : v ∈ Set.Icc a b := hseg ⟨le_of_lt hv.1, le_of_lt (lt_of_lt_of_le hv.2 hsS.1.2)⟩
    have hvleft : a < v := lt_of_le_of_lt ht₁.1 hv.1
    have hvright : v < b := lt_of_lt_of_le hv.2 (le_trans hsS.1.2 ht.2)
    exact (hxDeriv v hvPL).hasDerivAt (Icc_mem_nhds hvleft hvright) |>.hasDerivWithinAt
  have hxContU : ContinuousOn x (Set.uIcc t₁ s) := by
    rw [uIcc_of_le ht₁s.le]
    exact hxCont.mono hsegS
  have hcurveContU : ContinuousOn (fun v => F (v, x v)) (Set.uIcc t₁ s) := by
    rw [uIcc_of_le ht₁s.le]
    exact hcurveCont
  have hderivSeg' : ∀ v ∈ Set.Ioo (min t₁ s) (max t₁ s),
      HasDerivWithinAt x (F (v, x v)) (Set.Ioi v) v := by
    intro v hv
    have hv' : v ∈ Set.Ioo t₁ s := by
      simpa [min_eq_left ht₁s.le, max_eq_right ht₁s.le] using hv
    exact hderivSeg v hv'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    hxContU hderivSeg' hcurveContU.intervalIntegrable
  have hmove : dist (x s) (x t₁) ≤ M * |s - t₁| := by
    rw [dist_eq_norm, ← hftc]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro v hv
    have hvIcc : v ∈ Set.Icc t₁ s := by
      simpa [uIcc_of_le ht₁s.le] using (uIoc_subset_uIcc hv)
    have hvPL : v ∈ Set.Icc a b := hsegS hvIcc
    exact hbound v hvPL (x v) (hsafe v hvIcc)
  have hsIcc : s ∈ Set.Icc t₁ b := ⟨hsS.1.1, le_trans hsS.1.2 ht.2⟩
  have hstrict : dist (x s) xStar < ρ := by
    calc
      dist (x s) xStar ≤ dist (x s) (x t₁) + dist (x t₁) xStar := dist_triangle _ _ _
      _ ≤ M * |s - t₁| + dist (x t₁) xStar := add_le_add hmove le_rfl
      _ ≤ ρ / 2 + dist (x t₁) xStar := add_le_add (hstep s hsIcc) le_rfl
      _ < ρ := by linarith [hinit]
  have hsball : x s ∈ Metric.ball xStar ρ := by
    apply Metric.mem_ball.mpr
    simpa [dist_comm] using hstrict
  exact hsS.2 hsball

/-- A finite right-endpoint limit inside the domain lets a classical solution continue.
The construction starts a Picard--Lindelöf branch at a nearby point of the old solution and
glues it to the old branch by uniqueness. -/
theorem exists_classicalSolution_extension_right {n : ℕ}
    {D : Set (ℝ × State n)} {F : ℝ × State n → State n}
    {a t₀ b : ℝ} {x₀ xStar : State n} {x : ℝ → State n}
    (ha : a < t₀) (ht₀ : t₀ < b)
    (hLip : LocallyLipschitzInState D F) (hFcont : ContinuousOn F D)
    (hsol : ClassicalSolution D F (Set.Ioo a b) t₀ x₀ x)
    (hStarD : (b, xStar) ∈ D)
    (hlim : ∀ ε > 0, ∃ η > 0, ∀ t, b - η < t → t < b → dist (x t) xStar < ε) :
    ∃ c, b < c ∧ ∃ z, ClassicalSolution D F (Set.Ioo a c) t₀ x₀ z := by
  classical
  obtain ⟨h, ρ, L, hh, hρ, hL, hQsub, hLipQ⟩ := hLip b xStar hStarD
  let Q : Set (ℝ × State n) := Set.Icc (b - h) (b + h) ×ˢ Metric.closedBall xStar ρ
  have hQcompact : IsCompact Q := by
    exact isCompact_Icc.prod (isCompact_closedBall xStar ρ)
  have hQcont : ContinuousOn (fun p : ℝ × State n => ‖F p‖) Q :=
    continuous_norm.comp_continuousOn (hFcont.mono hQsub)
  have hQbounded : BddAbove ((fun p : ℝ × State n => ‖F p‖) '' Q) :=
    hQcompact.bddAbove_image hQcont
  obtain ⟨B, hB⟩ := hQbounded
  let M : ℝ := max B 0
  have hMnonneg : 0 ≤ M := le_max_right B 0
  have hMbound : ∀ p ∈ Q, ‖F p‖ ≤ M := by
    intro p hp
    exact (hB ⟨p, hp, rfl⟩).trans (le_max_left B 0)
  let δ : ℝ := min (h / 2) (min ((b - t₀) / 2) (ρ / (4 * (M + 1))))
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδh : δ ≤ h := by dsimp [δ]; exact (min_le_left _ _).trans (by linarith)
  have hδgap : δ ≤ (b - t₀) / 2 := by
    dsimp [δ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hδbound : δ ≤ ρ / (4 * (M + 1)) := by
    dsimp [δ]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hMδ : M * δ ≤ ρ / 4 := by
    calc
      M * δ ≤ M * (ρ / (4 * (M + 1))) := mul_le_mul_of_nonneg_left hδbound hMnonneg
      _ = (M * ρ) / (4 * (M + 1)) := by ring
      _ ≤ ρ / 4 := by
        apply (div_le_iff₀ (by positivity)).2
        nlinarith [hρ]
  obtain ⟨η, hη, hnear⟩ := hlim (ρ / 2) (by positivity)
  let θ : ℝ := min (δ / 2) (η / 2)
  have hθpos : 0 < θ := by dsimp [θ]; positivity
  have hθδ : θ ≤ δ / 2 := by dsimp [θ]; exact min_le_left _ _
  have hθη : θ < η := by
    calc
      θ ≤ η / 2 := by dsimp [θ]; exact min_le_right _ _
      _ < η := by linarith [hη]
  have hθltδ : θ < δ := lt_of_le_of_lt hθδ (by linarith [hδpos])
  let t₁ : ℝ := b - θ
  have ht₁gt : t₀ < t₁ := by
    dsimp [t₁]
    have hθgap : θ ≤ (b - t₀) / 4 := by
      calc θ ≤ δ / 2 := hθδ
        _ ≤ (b - t₀) / 4 := by linarith [hδgap]
    linarith [hθgap]
  have ht₁lt : t₁ < b := by dsimp [t₁]; linarith [hθpos]
  have ht₁old : t₁ ∈ Set.Ioo a b := ⟨lt_trans ha ht₁gt, ht₁lt⟩
  have ht₁Icc : t₁ ∈ Set.Icc (b - δ) (b + δ) := by
    constructor
    · dsimp [t₁]
      linarith [hθltδ]
    · dsimp [t₁]
      linarith [hδpos, hθpos]
  have hnear₁ : dist (x t₁) xStar < ρ / 2 := by
    apply hnear t₁
    · dsimp [t₁]
      linarith [hθη]
    · exact ht₁lt
  have hx₁ball : x t₁ ∈ Metric.closedBall xStar (ρ / 2) :=
    Metric.mem_closedBall.mpr hnear₁.le
  let tmin : ℝ := b - δ
  let tmax : ℝ := b + δ
  let f : ℝ → State n → State n := fun t y => F (t, y)
  let aNN : NNReal := ⟨ρ, le_of_lt hρ⟩
  let rNN : NNReal := ⟨ρ / 2, by positivity⟩
  let MNN : NNReal := ⟨M, hMnonneg⟩
  let KNN : NNReal := ⟨L, hL⟩
  have hTimeSub : Set.Icc tmin tmax ⊆ Set.Icc (b - h) (b + h) := by
    intro t ht
    constructor <;> dsimp [tmin, tmax] at * <;> linarith [ht.1, ht.2, hδh, hh]
  have hdisp : max (tmax - t₁) (t₁ - tmin) ≤ 2 * δ := by
    apply max_le <;> dsimp [tmax, tmin, t₁] <;> linarith [hθδ]
  have hPL : IsPicardLindelof f (⟨t₁, ht₁Icc⟩ : Set.Icc tmin tmax) xStar aNN rNN MNN KNN := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro u hu v hv
      have htQ : t ∈ Set.Icc (b - h) (b + h) := hTimeSub ht
      calc
        dist (F (t, u)) (F (t, v)) = ‖F (t, u) - F (t, v)‖ := dist_eq_norm _ _
        _ ≤ L * ‖u - v‖ := hLipQ t u v ⟨htQ, hu⟩ ⟨htQ, hv⟩
        _ = (KNN : ℝ) * dist u v := by rw [dist_eq_norm]; rfl
    · intro y hy
      have hmapD : MapsTo (fun t : ℝ => (t, y)) (Set.Icc tmin tmax) D := by
        intro t ht
        exact hQsub ⟨hTimeSub ht, hy⟩
      exact hFcont.comp (continuousOn_id.prodMk continuousOn_const) hmapD
    · intro t ht y hy
      change ‖F (t, y)‖ ≤ M
      exact hMbound (t, y) ⟨hTimeSub ht, hy⟩
    · change M * max (tmax - t₁) (t₁ - tmin) ≤ ρ - ρ / 2
      rw [show ρ - ρ / 2 = ρ / 2 by ring]
      calc
        M * max (tmax - t₁) (t₁ - tmin) ≤ M * (2 * δ) :=
          mul_le_mul_of_nonneg_left hdisp hMnonneg
        _ = 2 * (M * δ) := by ring
        _ ≤ ρ / 2 := by linarith [hMδ]
  obtain ⟨β, hβinit, hβderiv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt hx₁ball
  have hβcontIcc : ContinuousOn β (Set.Icc tmin tmax) := by
    intro t ht
    exact (hβderiv t ht).continuousWithinAt
  have hstep : ∀ t ∈ Set.Icc t₁ tmax, M * |t - t₁| ≤ ρ / 2 := by
    intro t ht
    have htime : |t - t₁| ≤ 2 * δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      calc
        t - t₁ ≤ tmax - t₁ := sub_le_sub_right ht.2 t₁
        _ = δ + θ := by dsimp [tmax, t₁]; ring
        _ ≤ 2 * δ := by linarith [hθδ]
    calc
      M * |t - t₁| ≤ M * (2 * δ) := mul_le_mul_of_nonneg_left htime hMnonneg
      _ = 2 * (M * δ) := by ring
      _ ≤ ρ / 2 := by linarith [hMδ]
  have hβinitBall : dist (β t₁) xStar < ρ / 2 := by simpa [hβinit] using hnear₁
  have hQPL : Set.Icc tmin tmax ×ˢ Metric.closedBall xStar ρ ⊆ D := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact hQsub ⟨hTimeSub ht, hy⟩
  have hMboundPL : ∀ t ∈ Set.Icc tmin tmax, ∀ y ∈ Metric.closedBall xStar ρ,
      ‖F (t, y)‖ ≤ M := by
    intro t ht y hy
    exact hMbound (t, y) ⟨hTimeSub ht, hy⟩
  have hβrangeForward : ∀ t ∈ Set.Icc t₁ tmax, dist (β t) xStar < ρ :=
    odeTrajectory_stays_in_closedBall_forward hβcontIcc hβderiv hFcont hQPL hMboundPL
      ht₁Icc hρ hβinitBall hstep
  have ht₁interior : tmin < t₁ ∧ t₁ < tmax := by
    constructor <;> dsimp [tmin, tmax, t₁] <;> linarith [hθltδ, hδpos, hθpos]
  have hβAt : ContinuousAt β t₁ :=
    hβcontIcc.continuousAt (Icc_mem_nhds ht₁interior.1 ht₁interior.2)
  have hβinitBallOuter : β t₁ ∈ Metric.ball xStar ρ := by
    apply Metric.mem_ball.mpr
    simpa [dist_comm] using hβinitBall.trans (by linarith [hρ])
  have hβnear : ∀ᶠ s in 𝓝 t₁, β s ∈ Metric.ball xStar ρ :=
    hβAt.eventually (Metric.isOpen_ball.mem_nhds hβinitBallOuter)
  obtain ⟨η₀, hη₀, hballSub⟩ := Metric.mem_nhds_iff.mp hβnear
  let εleft : ℝ := min (η₀ / 2) (min ((t₁ - a) / 2) ((t₁ - (b - δ)) / 2))
  have hεpos : 0 < εleft := by
    dsimp [εleft]
    apply lt_min
    · positivity
    · apply lt_min <;> linarith [hη₀, ht₁gt, ha, ht₀, hθltδ]
  have hεη : εleft ≤ η₀ / 2 := by dsimp [εleft]; exact min_le_left _ _
  have hεa : εleft ≤ (t₁ - a) / 2 := by
    dsimp [εleft]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hεQ : εleft ≤ (t₁ - (b - δ)) / 2 := by
    dsimp [εleft]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hlefta : a < t₁ - εleft := by linarith [hεa, ht₁gt]
  have hleftQ : b - δ < t₁ - εleft := by linarith [hεQ, hθltδ]
  have hβrangeLeft : ∀ s, t₁ - εleft < s → s < t₁ → β s ∈ Metric.ball xStar ρ := by
    intro s hslo hshi
    have hsBall : s ∈ Metric.ball t₁ η₀ := by
      apply Metric.mem_ball.mpr
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [hslo, hεη]
    exact hballSub hsBall
  let Iβ : Set ℝ := Set.Ioo (t₁ - εleft) (b + δ / 2)
  have hIβopen : IsOpen Iβ := by simpa [Iβ] using isOpen_Ioo
  have hIβord : OrdConnected Iβ := by simpa [Iβ] using ordConnected_Ioo
  have ht₁Iβ : t₁ ∈ Iβ := by
    dsimp [Iβ]
    constructor <;> linarith [hεpos, ht₁lt, hδpos]
  have hIβnontriv : ∃ s ∈ Iβ, ∃ t ∈ Iβ, s < t := by
    refine ⟨t₁, ht₁Iβ, b + δ / 4, ?_, ?_⟩
    · dsimp [Iβ]
      constructor <;> linarith [hεpos, ht₁lt, hδpos]
    · linarith [ht₁lt, hδpos]
  have hIβsubPL : Iβ ⊆ Set.Icc tmin tmax := by
    intro t ht
    constructor
    · exact le_of_lt (lt_trans hleftQ ht.1)
    · dsimp [Iβ, tmax] at ht ⊢
      linarith [ht.2, hδpos]
  have hβcont : ContinuousOn β Iβ := hβcontIcc.mono hIβsubPL
  have hβgraph : ∀ t ∈ Iβ, (t, β t) ∈ D := by
    intro t ht
    have htIcc : t ∈ Set.Icc tmin tmax := hIβsubPL ht
    have htQ : t ∈ Set.Icc (b - h) (b + h) := hTimeSub htIcc
    have hβball : β t ∈ Metric.closedBall xStar ρ := by
      by_cases ht₁ : t₁ ≤ t
      · apply Metric.mem_closedBall.mpr
        have htmax' : t ≤ tmax := by exact htIcc.2
        exact (hβrangeForward t ⟨ht₁, htmax'⟩).le
      · exact Metric.ball_subset_closedBall (hβrangeLeft t ht.1 (lt_of_not_ge ht₁))
    exact hQsub ⟨htQ, hβball⟩
  have hβderivAt : ∀ t ∈ Iβ, HasDerivAt β (F (t, β t)) t := by
    intro t ht
    have htPL : t ∈ Set.Ioo tmin tmax := by
      constructor
      · exact lt_trans hleftQ ht.1
      · dsimp [Iβ, tmax] at ht ⊢
        linarith [ht.2, hδpos]
    exact (hβderiv t (Ioo_subset_Icc_self htPL)).hasDerivAt
      (Icc_mem_nhds htPL.1 htPL.2)
  have hgβcont : ContinuousOn (fun s => F (s, β s)) Iβ :=
    hFcont.comp (continuousOn_id.prodMk hβcont) hβgraph
  have hBetaIntegral : ∀ t ∈ Iβ, β t = x t₁ + (∫ s in t₁..t, F (s, β s)) := by
    intro t ht
    have hseg : Set.uIcc t₁ t ⊆ Iβ := hIβord.uIcc_subset ht₁Iβ ht
    have hderivSeg : ∀ s ∈ Set.Ioo (min t₁ t) (max t₁ t),
      HasDerivWithinAt β (F (s, β s)) (Set.Ioi s) s := by
      intro s hs
      have hsU : s ∈ Set.uIcc t₁ t := by
        by_cases hle : t₁ ≤ t
        · have hs' : s ∈ Set.Ioo t₁ t := by
            simpa [min_eq_left hle, max_eq_right hle] using hs
          exact Icc_subset_uIcc ⟨hs'.1.le, hs'.2.le⟩
        · have hlt : t < t₁ := lt_of_not_ge hle
          have hs' : s ∈ Set.Ioo t t₁ := by
            simpa [min_eq_right hlt.le, max_eq_left hlt.le] using hs
          exact Icc_subset_uIcc' ⟨hs'.1.le, hs'.2.le⟩
      exact (hβderivAt s (hseg hsU)).hasDerivWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (hβcont.mono hseg) hderivSeg (hgβcont.mono hseg).intervalIntegrable
    rw [hftc, hβinit]
    abel
  have hBetaIff := classicalSolution_iff_integral_equation
    (D := D) (f := F) (I := Iβ) (t₀ := t₁) (x₀ := x t₁) (x := β)
    hIβord hIβnontriv ht₁Iβ hFcont hβgraph
  have hβsol : ClassicalSolution D F Iβ t₁ (x t₁) β :=
    hBetaIff.mpr ⟨hβcont, hBetaIntegral⟩
  obtain ⟨hIoldord, hIoldnontriv, ht₀old, hx₀, hxgraph, hxC1, hxderiv⟩ := hsol
  have hsolOld : ClassicalSolution D F (Set.Ioo a b) t₀ x₀ x :=
    ⟨hIoldord, hIoldnontriv, ht₀old, hx₀, hxgraph, hxC1, hxderiv⟩
  have hxIntegral := (classicalSolution_iff_integral_equation
    (D := D) (f := F) (I := Set.Ioo a b) (t₀ := t₀) (x₀ := x₀) (x := x)
    hIoldord hIoldnontriv ht₀old hFcont hxgraph).mp hsolOld |>.2
  let Iov : Set ℝ := Set.Ioo (t₁ - εleft) b
  have hIovopen : IsOpen Iov := by simpa [Iov] using isOpen_Ioo
  have hIovord : OrdConnected Iov := by simpa [Iov] using ordConnected_Ioo
  have hIovsubOld : Iov ⊆ Set.Ioo a b := by
    intro t ht
    exact ⟨lt_trans hlefta ht.1, ht.2⟩
  have hIovsubβ : Iov ⊆ Iβ := by
    intro t ht
    exact ⟨ht.1, lt_trans ht.2 (by linarith [hδpos])⟩
  have ht₁Iov : t₁ ∈ Iov := by
    dsimp [Iov, t₁]
    exact ⟨by linarith [hεpos], ht₁lt⟩
  have hIovnontriv : ∃ s ∈ Iov, ∃ t ∈ Iov, s < t := by
    refine ⟨t₁, ht₁Iov, (t₁ + b) / 2, ?_, ?_⟩
    · dsimp [Iov]
      constructor <;> linarith [ht₁Iov.1, ht₁lt]
    · linarith [ht₁lt]
  have hOldOv : ClassicalSolution D F Iov t₁ (x t₁) x := by
    refine ⟨hIovord, hIovnontriv, ht₁Iov, rfl, ?_, hxC1.mono hIovsubOld, ?_⟩
    · intro t ht
      exact hxgraph t (hIovsubOld ht)
    · intro t ht
      exact (hxderiv t (hIovsubOld ht)).mono hIovsubOld
  obtain ⟨_, _, _, hβinitEq, hβgraph', hβC1, hβderiv'⟩ := hβsol
  have hBetaOv : ClassicalSolution D F Iov t₁ (x t₁) β := by
    refine ⟨hIovord, hIovnontriv, ht₁Iov, hβinitEq, ?_, hβC1.mono hIovsubβ, ?_⟩
    · intro t ht
      exact hβgraph' t (hIovsubβ ht)
    · intro t ht
      exact (hβderiv' t (hIovsubβ ht)).mono hIovsubβ
  have huniq := classicalSolution_unique_on_open_ordConnected
    hIovord hIovopen ht₁Iov hLip hOldOv hBetaOv
  have hAgree : ∀ t, t ∈ Set.Ioo a b → t ∈ Iβ → x t = β t := by
    intro t htOld htβ
    exact huniq t ⟨htβ.1, htOld.2⟩
  let y : ℝ → State n := fun t => if t ∈ Set.Ioo a b then x t else β t
  have hGlueOld : ∀ t ∈ Set.Ioo a b, y t = x t := by
    intro t ht
    change (if t ∈ Set.Ioo a b then x t else β t) = x t
    rw [if_pos ht]
  have hGlueβ : ∀ t ∈ Iβ, y t = β t := by
    intro t ht
    by_cases htOld : t ∈ Set.Ioo a b
    · change (if t ∈ Set.Ioo a b then x t else β t) = β t
      rw [if_pos htOld]
      exact hAgree t htOld ht
    · change (if t ∈ Set.Ioo a b then x t else β t) = β t
      rw [if_neg htOld]
  let Iext : Set ℝ := Set.Ioo a (b + δ / 2)
  have hIextopen : IsOpen Iext := by simpa [Iext] using isOpen_Ioo
  have hIextord : OrdConnected Iext := by simpa [Iext] using ordConnected_Ioo
  have ht₀ext : t₀ ∈ Iext := by
    dsimp [Iext]
    exact ⟨ha, by linarith [ht₀, hδpos]⟩
  have hIextnontriv : ∃ s ∈ Iext, ∃ t ∈ Iext, s < t := by
    refine ⟨t₀, ht₀ext, b + δ / 4, ?_, ?_⟩
    · dsimp [Iext]
      constructor <;> linarith [ha, ht₀, hδpos]
    · linarith [ht₀, hδpos]
  have hExtNotOldToβ : ∀ t ∈ Iext, t ∉ Set.Ioo a b → t ∈ Iβ := by
    intro t ht htOld
    have hbt : b ≤ t := by
      by_contra hnot
      exact htOld ⟨ht.1, lt_of_not_ge hnot⟩
    dsimp [Iβ, tmin, tmax]
    constructor <;> dsimp [Iext] at ht <;> linarith [hbt, ht.2, hδpos]
  have hYgraph : ∀ t ∈ Iext, (t, y t) ∈ D := by
    intro t ht
    by_cases htOld : t ∈ Set.Ioo a b
    · simpa [hGlueOld t htOld] using hxgraph t htOld
    · have htβ : t ∈ Iβ := hExtNotOldToβ t ht htOld
      simpa [hGlueβ t htβ] using hβgraph' t htβ
  have hYcont : ContinuousOn y Iext := by
    apply continuousOn_of_forall_continuousAt
    intro t ht
    by_cases htOld : t ∈ Set.Ioo a b
    · have hyOld : ContinuousOn y (Set.Ioo a b) := hxC1.continuousOn.congr hGlueOld
      exact hyOld.continuousAt (isOpen_Ioo.mem_nhds htOld)
    · have htβ : t ∈ Iβ := hExtNotOldToβ t ht htOld
      have hyβ : ContinuousOn y Iβ := hβC1.continuousOn.congr (fun s hs => hGlueβ s hs)
      exact hyβ.continuousAt (hIβopen.mem_nhds htβ)
  have hgYcont : ContinuousOn (fun s => F (s, y s)) Iext :=
    hFcont.comp (continuousOn_id.prodMk hYcont) hYgraph
  have hYIntegral : ∀ t ∈ Iext, y t = x₀ + ∫ s in t₀..t, F (s, y s) := by
    intro t ht
    by_cases htOld : t ∈ Set.Ioo a b
    · have hseg : Set.uIcc t₀ t ⊆ Set.Ioo a b := hIoldord.uIcc_subset ht₀old htOld
      have hOldPart : (∫ s in t₀..t, F (s, y s)) = ∫ s in t₀..t, F (s, x s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        change F (s, y s) = F (s, x s)
        exact congrArg (fun z : State n => F (s, z)) (hGlueOld s (hseg hs))
      calc
        y t = x t := hGlueOld t htOld
        _ = x₀ + ∫ s in t₀..t, F (s, x s) := hxIntegral t htOld
        _ = x₀ + ∫ s in t₀..t, F (s, y s) := by rw [← hOldPart]
    · have htβ : t ∈ Iβ := hExtNotOldToβ t ht htOld
      have hsegOld : Set.uIcc t₀ t₁ ⊆ Set.Ioo a b := hIoldord.uIcc_subset ht₀old ht₁old
      have hsegβ : Set.uIcc t₁ t ⊆ Iβ := hIβord.uIcc_subset ht₁Iβ htβ
      have hOldPart : (∫ s in t₀..t₁, F (s, y s)) = ∫ s in t₀..t₁, F (s, x s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        change F (s, y s) = F (s, x s)
        exact congrArg (fun z : State n => F (s, z)) (hGlueOld s (hsegOld hs))
      have hβPart : (∫ s in t₁..t, F (s, y s)) = ∫ s in t₁..t, F (s, β s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        change F (s, y s) = F (s, β s)
        exact congrArg (fun z : State n => F (s, z)) (hGlueβ s (hsegβ hs))
      have hOldEquation := hxIntegral t₁ ht₁old
      have hOldEquation' : x t₁ = x₀ + ∫ s in t₀..t₁, F (s, y s) := by
        rw [hOldPart]
        exact hOldEquation
      have hβEquation := hBetaIntegral t htβ
      have hseg₁ : Set.uIcc t₀ t₁ ⊆ Iext := hIextord.uIcc_subset ht₀ext (by
        dsimp [Iext, t₁]
        exact ⟨lt_trans ha ht₁gt, by linarith [ht₁lt, hδpos]⟩)
      have hseg₂ : Set.uIcc t₁ t ⊆ Iext := hIextord.uIcc_subset (by
        dsimp [Iext, t₁]
        exact ⟨lt_trans ha ht₁gt, by linarith [ht₁lt, hδpos]⟩) ht
      have hint₁ : IntervalIntegrable (fun s => F (s, y s)) MeasureTheory.volume t₀ t₁ :=
        (hgYcont.mono hseg₁).intervalIntegrable
      have hint₂ : IntervalIntegrable (fun s => F (s, y s)) MeasureTheory.volume t₁ t :=
        (hgYcont.mono hseg₂).intervalIntegrable
      calc
        y t = β t := hGlueβ t htβ
        _ = x t₁ + ∫ s in t₁..t, F (s, β s) := hβEquation
        _ = x t₁ + ∫ s in t₁..t, F (s, y s) := by rw [← hβPart]
        _ = (x₀ + ∫ s in t₀..t₁, F (s, y s)) + ∫ s in t₁..t, F (s, y s) := by
          rw [hOldEquation']
        _ = x₀ + ((∫ s in t₀..t₁, F (s, y s)) + ∫ s in t₁..t, F (s, y s)) := by abel
        _ = x₀ + ∫ s in t₀..t, F (s, y s) := by
          rw [intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
  have hYsol : ClassicalSolution D F Iext t₀ x₀ y := by
    apply (classicalSolution_iff_integral_equation
      (D := D) (f := F) (I := Iext) (t₀ := t₀) (x₀ := x₀) (x := y)
      hIextord hIextnontriv ht₀ext hFcont hYgraph).2
    exact ⟨hYcont, hYIntegral⟩
  exact ⟨b + δ / 2, by linarith [hδpos], y, by simpa [Iext] using hYsol⟩
set_option maxHeartbeats 1000000 in
/-- The time-reversal of a classical solution extends it through a finite left-endpoint limit. -/
theorem exists_classicalSolution_extension_left {n : ℕ}
    {D : Set (ℝ × State n)} {F : ℝ × State n → State n}
    {a t₀ b : ℝ} {x₀ xStar : State n} {x : ℝ → State n}
    (ha : a < t₀) (ht₀ : t₀ < b)
    (hLip : LocallyLipschitzInState D F) (hFcont : ContinuousOn F D)
    (hsol : ClassicalSolution D F (Set.Ioo a b) t₀ x₀ x)
    (hStarD : (a, xStar) ∈ D)
    (hlim : ∀ ε > 0, ∃ η > 0, ∀ t, a < t → t < a + η → dist (x t) xStar < ε) :
    ∃ c, c < a ∧ ∃ z, ClassicalSolution D F (Set.Ioo c b) t₀ x₀ z := by
  classical
  let ρ : ℝ × State n → ℝ × State n := fun p => (-p.1, p.2)
  let Drev : Set (ℝ × State n) := ρ ⁻¹' D
  let Frev : ℝ × State n → State n := fun p => -F (ρ p)
  let Irev : Set ℝ := Set.Ioo (-b) (-a)
  let xrev : ℝ → State n := fun t => x (-t)
  have hρcont : Continuous ρ := by fun_prop
  have hLiprev : LocallyLipschitzInState Drev Frev := by
    intro t y hty
    have hty' : (-t, y) ∈ D := by simpa [Drev, ρ] using hty
    obtain ⟨h, r, L, hh, hr, hL, hQ, hLipQ⟩ := hLip (-t) y hty'
    refine ⟨h, r, L, hh, hr, hL, ?_, ?_⟩
    · intro p hp
      have htime : -p.1 ∈ Set.Icc ((-t) - h) ((-t) + h) := by
        rcases hp.1 with ⟨hlo, hhi⟩
        constructor <;> linarith
      have hpD : (-p.1, p.2) ∈ D := hQ ⟨htime, hp.2⟩
      simpa [Drev, ρ] using hpD
    · intro s u v hsu hsv
      have htime : -s ∈ Set.Icc ((-t) - h) ((-t) + h) := by
        rcases hsu.1 with ⟨hlo, hhi⟩
        constructor <;> linarith
      calc
        ‖Frev (s, u) - Frev (s, v)‖ = ‖F (-s, u) - F (-s, v)‖ := by
          have hneg : -F (-s, u) - -F (-s, v) = -(F (-s, u) - F (-s, v)) := by abel
          rw [show Frev (s, u) - Frev (s, v) = -(F (-s, u) - F (-s, v)) by
            simpa [Frev, ρ] using hneg]
          rw [norm_neg]
        _ ≤ L * ‖u - v‖ := hLipQ (-s) u v ⟨htime, hsu.2⟩ ⟨htime, hsv.2⟩
  have hFcomp : ContinuousOn (fun p : ℝ × State n => F (ρ p)) Drev :=
    hFcont.comp hρcont.continuousOn (by intro p hp; exact hp)
  have hFrevcont : ContinuousOn Frev Drev := by
    change ContinuousOn (fun p : ℝ × State n => -F (ρ p)) Drev
    exact continuous_neg.comp_continuousOn hFcomp
  rcases hsol with ⟨hIord, hInontriv, ht₀sol, hinit, hgraph, hC1, hderiv⟩
  have hIrevOrd : OrdConnected Irev := by
    simpa [Irev] using (ordConnected_Ioo : OrdConnected (Set.Ioo (-b) (-a)))
  have ht₀rev : -t₀ ∈ Irev := by
    dsimp [Irev]
    constructor <;> linarith
  have hIrevNontriv : ∃ s ∈ Irev, ∃ t ∈ Irev, s < t := by
    refine ⟨-t₀, ht₀rev, (-t₀ + -a) / 2, ?_, ?_⟩
    · dsimp [Irev]
      constructor <;> linarith
    · linarith
  have htimeRev (t : ℝ) (ht : t ∈ Irev) : -t ∈ Set.Ioo a b := by
    dsimp [Irev] at ht
    have hright : -t < b := by simpa using (neg_lt_neg ht.1)
    have hleft : a < -t := by simpa using (neg_lt_neg ht.2)
    exact ⟨hleft, hright⟩
  have hgraphRev : ∀ t ∈ Irev, (t, xrev t) ∈ Drev := by
    intro t ht
    change ρ (t, xrev t) ∈ D
    simpa [ρ, xrev] using hgraph (-t) (htimeRev t ht)
  have hnegC1 : ContDiffOn ℝ 1 (fun t : ℝ => -t) Irev := by fun_prop
  have hC1rev : ContDiffOn ℝ 1 xrev Irev := by
    change ContDiffOn ℝ 1 (fun t : ℝ => x (-t)) Irev
    exact hC1.comp hnegC1 htimeRev
  have hderivRev : ∀ t ∈ Irev, HasDerivWithinAt xrev (Frev (t, xrev t)) Irev t := by
    intro t ht
    have htOrig := htimeRev t ht
    have houter : HasDerivAt x (F (-t, x (-t))) (0 - t) := by
      simpa only [zero_sub] using
        (hderiv (-t) htOrig).hasDerivAt (isOpen_Ioo.mem_nhds htOrig)
    have hAt : HasDerivAt xrev (Frev (t, xrev t)) t := by
      simpa [xrev, Frev, ρ] using (houter.comp_const_sub 0 t)
    exact hAt.hasDerivWithinAt
  have hsolrev : ClassicalSolution Drev Frev Irev (-t₀) x₀ xrev := by
    refine ⟨hIrevOrd, hIrevNontriv, ht₀rev, ?_, hgraphRev, hC1rev, hderivRev⟩
    simpa [xrev] using hinit
  have hStarDrev : (-a, xStar) ∈ Drev := by simpa [Drev, ρ] using hStarD
  have hlimrev : ∀ ε > 0, ∃ η > 0, ∀ t, -a - η < t → t < -a → dist (xrev t) xStar < ε := by
    intro ε hε
    obtain ⟨η, hη, hnear⟩ := hlim ε hε
    refine ⟨η, hη, ?_⟩
    intro t hleft hright
    have htime : a < -t ∧ -t < a + η := by constructor <;> linarith
    simpa [xrev] using hnear (-t) htime.1 htime.2
  obtain ⟨c, hc, z, hz⟩ := exists_classicalSolution_extension_right
    (D := Drev) (F := Frev) (a := -b) (t₀ := -t₀) (b := -a)
    (x₀ := x₀) (xStar := xStar) (x := xrev)
    (neg_lt_neg ht₀) (neg_lt_neg ha) hLiprev hFrevcont hsolrev hStarDrev hlimrev
  rcases hz with ⟨hzord, hzntriv, hzt₀, hzinit, hzgraph, hzC1, hzderiv⟩
  let Inew : Set ℝ := Set.Ioo (-c) b
  let zrev : ℝ → State n := fun t => z (-t)
  have hInewOrd : OrdConnected Inew := by
    simpa [Inew] using (ordConnected_Ioo : OrdConnected (Set.Ioo (-c) b))
  have ht₀new : t₀ ∈ Inew := by
    dsimp [Inew]
    constructor <;> linarith [hc, ha, ht₀]
  have hInewNontriv : ∃ s ∈ Inew, ∃ t ∈ Inew, s < t := by
    refine ⟨t₀, ht₀new, (t₀ + b) / 2, ?_, ?_⟩
    · dsimp [Inew]
      constructor <;> linarith [hc, ha, ht₀]
    · linarith [ht₀]
  have hnewToRev (t : ℝ) (ht : t ∈ Inew) : -t ∈ Set.Ioo (-b) c := by
    dsimp [Inew] at ht
    have hlow : -b < -t := neg_lt_neg ht.2
    have hhigh : -t < c := by simpa only [neg_neg] using (neg_lt_neg ht.1)
    exact ⟨hlow, hhigh⟩
  have hgraphNew : ∀ t ∈ Inew, (t, zrev t) ∈ D := by
    intro t ht
    have hzDrev : (-t, z (-t)) ∈ Drev := hzgraph (-t) (hnewToRev t ht)
    change ρ (-t, z (-t)) ∈ D at hzDrev
    simpa [ρ, zrev] using hzDrev
  have hnegC1new : ContDiffOn ℝ 1 (fun t : ℝ => -t) Inew := by fun_prop
  have hC1new : ContDiffOn ℝ 1 zrev Inew := by
    change ContDiffOn ℝ 1 (fun t : ℝ => z (-t)) Inew
    exact hzC1.comp hnegC1new hnewToRev
  have hderivNew : ∀ t ∈ Inew, HasDerivWithinAt zrev (F (t, zrev t)) Inew t := by
    intro t ht
    have htRev := hnewToRev t ht
    have houter : HasDerivAt z (Frev (-t, z (-t))) (0 - t) := by
      simpa only [zero_sub] using
        (hzderiv (-t) htRev).hasDerivAt (isOpen_Ioo.mem_nhds htRev)
    have hAt : HasDerivAt zrev (F (t, zrev t)) t := by
      simpa [zrev, Frev, ρ] using (houter.comp_const_sub 0 t)
    exact hAt.hasDerivWithinAt
  have hzsolorig : ClassicalSolution D F Inew t₀ x₀ zrev := by
    refine ⟨hInewOrd, hInewNontriv, ht₀new, ?_, hgraphNew, hC1new, hderivNew⟩
    simpa [zrev] using hzinit
  exact ⟨-c, by linarith [hc], zrev, by simpa [Inew, zrev] using hzsolorig⟩
set_option maxHeartbeats 1000000 in
/-- A maximal solution cannot approach an in-domain finite right endpoint. -/
theorem maximalClassicalSolution_no_right_endpoint_limit {n : ℕ}
    {D : Set (ℝ × State n)} {F : ℝ × State n → State n}
    {a t₀ b : ℝ} {x₀ xStar : State n} {x : ℝ → State n}
    (ha : a < t₀) (ht₀ : t₀ < b)
    (hLip : LocallyLipschitzInState D F) (hFcont : ContinuousOn F D)
    (hsol : ClassicalSolution D F (Set.Ioo a b) t₀ x₀ x)
    (hmax : MaximalIntervalOfExistence D F t₀ x₀ = Set.Ioo a b)
    (hStarD : (b, xStar) ∈ D) :
    ¬ (∀ ε > 0, ∃ η > 0, ∀ t, b - η < t → t < b → dist (x t) xStar < ε) := by
  intro hlim
  obtain ⟨c, hbc, z, hz⟩ := exists_classicalSolution_extension_right
    ha ht₀ hLip hFcont hsol hStarD hlim
  have hsubset : Set.Ioo a c ⊆ MaximalIntervalOfExistence D F t₀ x₀ :=
    classicalSolution_interval_subset_maximalInterval isOpen_Ioo hz
  let t : ℝ := (b + c) / 2
  have htI : t ∈ Set.Ioo a c := by
    dsimp [t]
    constructor <;> linarith [ha, hbc]
  have htmax : t ∈ Set.Ioo a b := by
    simpa [hmax] using hsubset htI
  have hbt : b < t := by dsimp [t]; linarith
  linarith [htmax.2]

set_option maxHeartbeats 1000000 in
/-- A maximal solution cannot approach an in-domain finite left endpoint. -/
theorem maximalClassicalSolution_no_left_endpoint_limit {n : ℕ}
    {D : Set (ℝ × State n)} {F : ℝ × State n → State n}
    {a t₀ b : ℝ} {x₀ xStar : State n} {x : ℝ → State n}
    (ha : a < t₀) (ht₀ : t₀ < b)
    (hLip : LocallyLipschitzInState D F) (hFcont : ContinuousOn F D)
    (hsol : ClassicalSolution D F (Set.Ioo a b) t₀ x₀ x)
    (hmax : MaximalIntervalOfExistence D F t₀ x₀ = Set.Ioo a b)
    (hStarD : (a, xStar) ∈ D) :
    ¬ (∀ ε > 0, ∃ η > 0, ∀ t, a < t → t < a + η → dist (x t) xStar < ε) := by
  intro hlim
  obtain ⟨c, hca, z, hz⟩ := exists_classicalSolution_extension_left
    ha ht₀ hLip hFcont hsol hStarD hlim
  have hsubset : Set.Ioo c b ⊆ MaximalIntervalOfExistence D F t₀ x₀ :=
    classicalSolution_interval_subset_maximalInterval isOpen_Ioo hz
  let t : ℝ := (c + a) / 2
  have htI : t ∈ Set.Ioo c b := by
    dsimp [t]
    constructor <;> linarith [hca, ha, ht₀]
  have htmax : t ∈ Set.Ioo a b := by
    simpa [hmax] using hsubset htI
  have hta : t < a := by dsimp [t]; linarith [hca]
  linarith [htmax.1]

/-- A maximal solution eventually leaves every compact subset of the domain at a finite right endpoint. -/
theorem maximalClassicalSolution_compact_escape_right {n : ℕ}
    {D : Set (ℝ × State n)} {F : ℝ × State n → State n}
    {a t₀ b : ℝ} {x₀ : State n} {x : ℝ → State n}
    (ha : a < t₀) (ht₀ : t₀ < b)
    (hDopen : IsOpen D) (hLip : LocallyLipschitzInState D F) (hFcont : ContinuousOn F D)
    (hsol : ClassicalSolution D F (Set.Ioo a b) t₀ x₀ x)
    (hmax : MaximalIntervalOfExistence D F t₀ x₀ = Set.Ioo a b)
    {K : Set (ℝ × State n)} (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ tK, tK ∈ Set.Ico t₀ b ∧ ∀ t ∈ Set.Ico tK b, (t, x t) ∉ K := by
  have hnoLimit : ∀ xStar, (b, xStar) ∈ D →
      ¬ (∀ ε > 0, ∃ η > 0, ∀ t, b - η < t → t < b → dist (x t) xStar < ε) := by
    intro xStar hStarD
    exact maximalClassicalSolution_no_right_endpoint_limit ha ht₀ hLip hFcont hsol hmax hStarD
  exact compact_escape_of_no_endpoint_limit ha ht₀ hDopen hFcont hsol hK hKD hnoLimit

/-- A maximal solution eventually leaves every compact subset of the domain at a finite left endpoint. -/
theorem maximalClassicalSolution_compact_escape_left {n : ℕ}
    {D : Set (ℝ × State n)} {F : ℝ × State n → State n}
    {a t₀ b : ℝ} {x₀ : State n} {x : ℝ → State n}
    (ha : a < t₀) (ht₀ : t₀ < b)
    (hDopen : IsOpen D) (hLip : LocallyLipschitzInState D F) (hFcont : ContinuousOn F D)
    (hsol : ClassicalSolution D F (Set.Ioo a b) t₀ x₀ x)
    (hmax : MaximalIntervalOfExistence D F t₀ x₀ = Set.Ioo a b)
    {K : Set (ℝ × State n)} (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ tK, tK ∈ Set.Ioc a t₀ ∧ ∀ t ∈ Set.Ioc a tK, (t, x t) ∉ K := by
  have hnoLimit : ∀ xStar, (a, xStar) ∈ D →
      ¬ (∀ ε > 0, ∃ η > 0, ∀ t, a < t → t < a + η → dist (x t) xStar < ε) := by
    intro xStar hStarD
    exact maximalClassicalSolution_no_left_endpoint_limit ha ht₀ hLip hFcont hsol hmax hStarD
  exact compact_escape_left_of_no_endpoint_limit ha ht₀ hDopen hFcont hsol hK hKD hnoLimit



/-- An autonomous state-Lipschitz vector field is continuous on its domain. -/
theorem autonomousLocallyLipschitz_continuousOn {n : ℕ} {U : Set (State n)}
    {F : State n → State n}
    (hLip : LocallyLipschitzInState (Set.univ ×ˢ U)
      (fun p : ℝ × State n => F p.2)) :
    ContinuousOn F U := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  obtain ⟨h, ρ, L, hh, hρ, hL, _, hLipQ⟩ := hLip 0 x ⟨trivial, hx⟩
  let δ : ℝ := min ρ (ε / (L + 1))
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min hρ (by positivity)
  refine ⟨δ, hδpos, ?_⟩
  intro y _ hyDist
  have hyClosed : y ∈ Metric.closedBall x ρ := by
    apply Metric.mem_closedBall.mpr
    exact (lt_of_lt_of_le hyDist (min_le_left _ _)).le
  have hxClosed : x ∈ Metric.closedBall x ρ := by
    apply Metric.mem_closedBall.mpr
    simpa using hρ.le
  have htime : (0 : ℝ) ∈ Set.Icc (0 - h) (0 + h) := by
    constructor <;> linarith [hh]
  have hLipAt : ‖F y - F x‖ ≤ L * ‖y - x‖ := by
    simpa using hLipQ 0 y x ⟨htime, hyClosed⟩ ⟨htime, hxClosed⟩
  have hden : 0 < L + 1 := by linarith [hL]
  have hratio : L / (L + 1) < 1 := (div_lt_one hden).2 (by linarith)
  calc
    dist (F y) (F x) = ‖F y - F x‖ := dist_eq_norm _ _
    _ ≤ L * ‖y - x‖ := hLipAt
    _ = L * dist y x := by rw [dist_eq_norm]
    _ < ε := by
      calc
        L * dist y x ≤ L * δ := mul_le_mul_of_nonneg_left hyDist.le hL
        _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL
        _ = ε * (L / (L + 1)) := by ring
        _ < ε := mul_lt_of_lt_one_right hε hratio

/-- Internal family-parametric criterion used by the intrinsic public corollary. -/
private theorem compact_positive_invariance_implies_global_forward_existence {n : ℕ}
    {U K : Set (State n)} {F : State n → State n}
    (hUopen : IsOpen U)
    (hLip : LocallyLipschitzInState (Set.univ ×ˢ U)
      (fun p : ℝ × State n => F p.2))
    (hKcompact : IsCompact K) (hKU : K ⊆ U)
    (I : State n → Set ℝ) (trajectory : State n → ℝ → State n)
    (hImax : ∀ x₀ ∈ K, I x₀ = MaximalIntervalOfExistence (Set.univ ×ˢ U)
      (fun p : ℝ × State n => F p.2) 0 x₀)
    (hsol : ∀ x₀ ∈ K, ClassicalSolution (Set.univ ×ˢ U)
      (fun p : ℝ × State n => F p.2) (I x₀) 0 x₀ (trajectory x₀))
    (hpos : PositivelyInvariant K I trajectory) :
    ∀ x₀ ∈ K, ∀ t, 0 ≤ t → t ∈ I x₀ ∧ trajectory x₀ t ∈ K := by
  let D : Set (ℝ × State n) := Set.univ ×ˢ U
  let G : ℝ × State n → State n := fun p => F p.2
  have hFcont : ContinuousOn F U := autonomousLocallyLipschitz_continuousOn hLip
  have hDopen : IsOpen D := by
    change IsOpen (Set.univ ×ˢ U)
    exact isOpen_univ.prod hUopen
  have hGcont : ContinuousOn G D := by
    change ContinuousOn (fun p : ℝ × State n => F p.2) (Set.univ ×ˢ U)
    exact hFcont.comp continuous_snd.continuousOn (by intro p hp; exact hp.2)
  intro x₀ hx₀ t ht
  let J : Set ℝ := I x₀
  let x : ℝ → State n := trajectory x₀
  have hJmax : J = MaximalIntervalOfExistence D G 0 x₀ := by
    simpa [J, D, G] using hImax x₀ hx₀
  have hSol : ClassicalSolution D G J 0 x₀ x := by
    simpa [J, D, G, x] using hsol x₀ hx₀
  have hJord : OrdConnected J := hSol.1
  have h0J : 0 ∈ J := hSol.2.2.1
  have hJopen : IsOpen J := by
    rw [hJmax]
    exact maximalIntervalOfExistence_isOpen D G 0 x₀
  have htJ : t ∈ J := by
    classical
    by_contra hnotJ
    have hJupper : ∀ s ∈ J, s ≤ t := by
      intro s hs
      by_contra hst
      have hts : t < s := lt_of_not_ge hst
      exact hnotJ (hJord.out h0J hs ⟨ht, hts.le⟩)
    have hJbounded : BddAbove J := ⟨t, hJupper⟩
    have hJnonempty : J.Nonempty := ⟨0, h0J⟩
    let b : ℝ := sSup J
    have hbLeT : b ≤ t := csSup_le hJnonempty hJupper
    obtain ⟨ε, hε, hball0⟩ := Metric.mem_nhds_iff.mp (hJopen.mem_nhds h0J)
    have hhalfBall : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    have hhalfJ : ε / 2 ∈ J := hball0 hhalfBall
    have hhalfLe : ε / 2 ≤ b := le_csSup hJbounded hhalfJ
    have hbpos : 0 < b := by linarith [hε, hhalfLe]
    have hJleB : ∀ s ∈ J, s ≤ b := by
      intro s hs
      exact le_csSup hJbounded hs
    have hbNotJ : b ∉ J := by
      intro hbJ
      obtain ⟨εb, hεb, hballb⟩ := Metric.mem_nhds_iff.mp (hJopen.mem_nhds hbJ)
      have hplusBall : b + εb / 2 ∈ Metric.ball b εb := by
        rw [Metric.mem_ball, Real.dist_eq]
        rw [show b + εb / 2 - b = εb / 2 by ring, abs_of_pos (by positivity)]
        linarith
      have hplusJ : b + εb / 2 ∈ J := hballb hplusBall
      have hplusLe : b + εb / 2 ≤ b := hJleB _ hplusJ
      linarith [hεb]
    let a : ℝ := -ε / 2
    have ha : a < 0 := by dsimp [a]; linarith [hε]
    have haBall : a ∈ Metric.ball (0 : ℝ) ε := by
      dsimp [a]
      rw [Metric.mem_ball, Real.dist_eq]
      rw [show -ε / 2 - (0 : ℝ) = -(ε / 2) by ring, abs_of_neg (by linarith [hε])]
      linarith
    have haJ : a ∈ J := hball0 haBall
    have hJsub : Set.Ioo a b ⊆ J := by
      intro s hs
      have hnear : ∃ v ∈ J, s < v := by
        by_contra hnone
        push_neg at hnone
        have hbLeS : b ≤ s := csSup_le hJnonempty hnone
        exact (not_le_of_gt hs.2) hbLeS
      obtain ⟨v, hvJ, hsv⟩ := hnear
      exact hJord.out haJ hvJ ⟨hs.1.le, hsv.le⟩
    let u : ℕ → ℝ := fun k => b - b / ((k : ℝ) + 1)
    have huTendsto : Tendsto u atTop (𝓝 b) := by
      have hrecip : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hmul : Tendsto (fun k : ℕ => b * (1 / ((k : ℝ) + 1))) atTop (𝓝 (b * 0)) := by
        simpa using (tendsto_const_nhds.mul hrecip)
      have hsub : Tendsto (fun k : ℕ => b - b * (1 / ((k : ℝ) + 1))) atTop
          (𝓝 (b - b * 0)) := by
        simpa using tendsto_const_nhds.sub hmul
      simpa [u, div_eq_mul_inv] using hsub
    have huIco (k : ℕ) : u k ∈ Set.Ico (0 : ℝ) b := by
      constructor
      · dsimp [u]
        have hk : 0 ≤ (k : ℝ) := by positivity
        have hden : 0 < (k : ℝ) + 1 := by linarith
        have hdiv : b / ((k : ℝ) + 1) ≤ b := by
          apply (div_le_iff₀ hden).2
          nlinarith [mul_nonneg (le_of_lt hbpos) hk]
        linarith
      · dsimp [u]
        have hdiv : 0 < b / ((k : ℝ) + 1) := div_pos hbpos (by positivity)
        linarith
    have huJ (k : ℕ) : u k ∈ J := by
      have huLt : u k < b := (huIco k).2
      have hnear : ∃ v ∈ J, u k < v := by
        by_contra hnone
        push_neg at hnone
        have hbLeU : b ≤ u k := csSup_le hJnonempty hnone
        exact (not_le_of_gt huLt) hbLeU
      obtain ⟨v, hvJ, huv⟩ := hnear
      exact hJord.out h0J hvJ ⟨(huIco k).1, huv.le⟩
    have hsolIoo : ClassicalSolution D G (Set.Ioo a b) 0 x₀ x := by
      rcases hSol with ⟨_, _, _, hxInit, hxGraph, hxC1, hxDeriv⟩
      refine ⟨ordConnected_Ioo, ?_, ⟨ha, hbpos⟩, hxInit, ?_, hxC1.mono hJsub, ?_⟩
      · refine ⟨0, ⟨ha, hbpos⟩, b / 2, ?_, ?_⟩
        · constructor <;> linarith
        · linarith
      · intro s hs
        exact hxGraph s (hJsub hs)
      · intro s hs
        exact (hxDeriv s (hJsub hs)).mono hJsub
    let KC : Set (ℝ × State n) := Set.Icc 0 b ×ˢ K
    have hKCcompact : IsCompact KC := by
      dsimp [KC]
      exact isCompact_Icc.prod hKcompact
    have hKCsub : KC ⊆ D := by
      rintro ⟨s, y⟩ ⟨hs, hy⟩
      exact ⟨trivial, hKU hy⟩
    have hreturn (k : ℕ) : (u k, x (u k)) ∈ KC := by
      have huI : u k ∈ I x₀ := by simpa [J] using huJ k
      have hxK : x (u k) ∈ K := by
        simpa [x] using hpos x₀ hx₀ (u k) (huIco k).1 huI
      change (u k ∈ Set.Icc (0 : ℝ) b) ∧ trajectory x₀ (u k) ∈ K
      exact ⟨⟨(huIco k).1, (huIco k).2.le⟩, hxK⟩
    obtain ⟨xStar, hxStarKC, hlim⟩ :=
      compact_returns_force_finite_endpoint_limit ha hbpos hDopen hGcont hsolIoo
        hKCcompact hKCsub u huIco huTendsto hreturn
    have hxStarK : xStar ∈ K := hxStarKC.2
    have hStarD : (b, xStar) ∈ D := ⟨trivial, hKU hxStarK⟩
    obtain ⟨c, hbc, z, hzsol⟩ :=
      exists_classicalSolution_extension_right ha hbpos hLip hGcont hsolIoo hStarD hlim
    have hExtSubset : Set.Ioo a c ⊆ MaximalIntervalOfExistence D G 0 x₀ :=
      classicalSolution_interval_subset_maximalInterval isOpen_Ioo hzsol
    have hbJ : b ∈ J := by
      rw [hJmax]
      exact hExtSubset ⟨lt_trans ha hbpos, hbc⟩
    exact hbNotJ hbJ
  have htI : t ∈ I x₀ := by simpa [J] using htJ
  exact ⟨htI, hpos x₀ hx₀ t ht htI⟩
set_option maxHeartbeats 1000000 in
/-- Locally Lipschitz vector fields have a classical solution on an open interval about each
initial point in the domain. -/
theorem exists_classicalSolution_openInterval_of_locallyLipschitz {n : ℕ}
    {D : Set (ℝ × State n)} {F : ℝ × State n → State n} {t₀ : ℝ} {x₀ : State n}
    (hLip : LocallyLipschitzInState D F) (hFcont : ContinuousOn F D)
    (hD₀ : (t₀, x₀) ∈ D) :
    ∃ ε > 0, ∃ x, ClassicalSolution D F (Set.Ioo (t₀ - ε) (t₀ + ε)) t₀ x₀ x := by
  classical
  obtain ⟨h, ρ, L, hh, hρ, hL, hQsub, hLipQ⟩ := hLip t₀ x₀ hD₀
  let Q : Set (ℝ × State n) := Set.Icc (t₀ - h) (t₀ + h) ×ˢ Metric.closedBall x₀ ρ
  have hQcompact : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall x₀ ρ)
  have hQcont : ContinuousOn (fun p : ℝ × State n => ‖F p‖) Q :=
    continuous_norm.comp_continuousOn (hFcont.mono hQsub)
  have hQbounded : BddAbove ((fun p : ℝ × State n => ‖F p‖) '' Q) :=
    hQcompact.bddAbove_image hQcont
  obtain ⟨B, hB⟩ := hQbounded
  let M : ℝ := max B 0
  have hMnonneg : 0 ≤ M := le_max_right B 0
  have hMbound : ∀ p ∈ Q, ‖F p‖ ≤ M := by
    intro p hp
    exact (hB ⟨p, hp, rfl⟩).trans (le_max_left B 0)
  let δ : ℝ := min (h / 2) (ρ / (4 * (M + 1)))
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδh : δ ≤ h := by dsimp [δ]; exact (min_le_left _ _).trans (by linarith)
  have hδbound : δ ≤ ρ / (4 * (M + 1)) := by dsimp [δ]; exact min_le_right _ _
  have hMδ : M * δ ≤ ρ / 4 := by
    calc
      M * δ ≤ M * (ρ / (4 * (M + 1))) := mul_le_mul_of_nonneg_left hδbound hMnonneg
      _ = (M * ρ) / (4 * (M + 1)) := by ring
      _ ≤ ρ / 4 := by
        apply (div_le_iff₀ (by positivity)).2
        nlinarith [hρ]
  let tmin : ℝ := t₀ - δ
  let tmax : ℝ := t₀ + δ
  have ht₀Icc : t₀ ∈ Set.Icc tmin tmax := by
    constructor <;> dsimp [tmin, tmax] <;> linarith [hδpos]
  have hTimeSub : Set.Icc tmin tmax ⊆ Set.Icc (t₀ - h) (t₀ + h) := by
    intro t ht
    constructor <;> dsimp [tmin, tmax] at * <;> linarith [ht.1, ht.2, hδh, hh]
  let f : ℝ → State n → State n := fun t y => F (t, y)
  let aNN : NNReal := ⟨ρ, le_of_lt hρ⟩
  let rNN : NNReal := 0
  let MNN : NNReal := ⟨M, hMnonneg⟩
  let KNN : NNReal := ⟨L, hL⟩
  have hdisp : max (tmax - t₀) (t₀ - tmin) = δ := by
    rw [show tmax - t₀ = δ by dsimp [tmax]; ring, show t₀ - tmin = δ by dsimp [tmin]; ring, max_self]
  have hPL : IsPicardLindelof f (⟨t₀, ht₀Icc⟩ : Set.Icc tmin tmax) x₀ aNN rNN MNN KNN := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro y hy z hz
      have htQ : t ∈ Set.Icc (t₀ - h) (t₀ + h) := hTimeSub ht
      calc
        dist (F (t, y)) (F (t, z)) = ‖F (t, y) - F (t, z)‖ := dist_eq_norm _ _
        _ ≤ L * ‖y - z‖ := hLipQ t y z ⟨htQ, hy⟩ ⟨htQ, hz⟩
        _ = (KNN : ℝ) * dist y z := by rw [dist_eq_norm]; rfl
    · intro y hy
      have hmapD : MapsTo (fun t : ℝ => (t, y)) (Set.Icc tmin tmax) D := by
        intro t ht
        exact hQsub ⟨hTimeSub ht, hy⟩
      exact hFcont.comp (continuousOn_id.prodMk continuousOn_const) hmapD
    · intro t ht y hy
      exact hMbound (t, y) ⟨hTimeSub ht, hy⟩
    · change M * max (tmax - t₀) (t₀ - tmin) ≤ ρ - 0
      rw [hdisp, sub_zero]
      linarith [hMδ, hρ]
  obtain ⟨β, hβinit, hβderiv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hβinitEq : β t₀ = x₀ := by simpa using hβinit
  have hβcontIcc : ContinuousOn β (Set.Icc tmin tmax) := by
    intro t ht
    exact (hβderiv t ht).continuousWithinAt
  have hQPL : Set.Icc tmin tmax ×ˢ Metric.closedBall x₀ ρ ⊆ D := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact hQsub ⟨hTimeSub ht, hy⟩
  have hMboundPL : ∀ t ∈ Set.Icc tmin tmax, ∀ y ∈ Metric.closedBall x₀ ρ,
      ‖F (t, y)‖ ≤ M := by
    intro t ht y hy
    exact hMbound (t, y) ⟨hTimeSub ht, hy⟩
  have hstep : ∀ t ∈ Set.Icc t₀ tmax, M * |t - t₀| ≤ ρ / 2 := by
    intro t ht
    have htime : |t - t₀| ≤ δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
      calc
        t - t₀ ≤ tmax - t₀ := sub_le_sub_right ht.2 t₀
        _ = δ := by dsimp [tmax]; ring
    calc
      M * |t - t₀| ≤ M * δ := mul_le_mul_of_nonneg_left htime hMnonneg
      _ ≤ ρ / 2 := by linarith [hMδ]
  have hβinitBall : dist (β t₀) x₀ < ρ / 2 := by
    rw [hβinitEq, dist_self]
    linarith [hρ]
  have hβrangeForward : ∀ t ∈ Set.Icc t₀ tmax, dist (β t) x₀ < ρ :=
    odeTrajectory_stays_in_closedBall_forward hβcontIcc hβderiv hFcont hQPL hMboundPL
      ht₀Icc hρ hβinitBall hstep
  have ht₀interior : tmin < t₀ ∧ t₀ < tmax := by
    constructor <;> dsimp [tmin, tmax] <;> linarith [hδpos]
  have hβAt : ContinuousAt β t₀ :=
    hβcontIcc.continuousAt (Icc_mem_nhds ht₀interior.1 ht₀interior.2)
  have hβnear : ∀ᶠ s in 𝓝 t₀, β s ∈ Metric.ball x₀ ρ :=
    hβAt.eventually (by
      rw [hβinitEq]
      exact Metric.ball_mem_nhds _ hρ)
  obtain ⟨η₀, hη₀, hballSub⟩ := Metric.mem_nhds_iff.mp hβnear
  let εleft : ℝ := min (η₀ / 2) (δ / 2)
  have hεpos : 0 < εleft := by dsimp [εleft]; positivity
  have hεδ : εleft ≤ δ / 2 := by dsimp [εleft]; exact min_le_right _ _
  have hεη : εleft ≤ η₀ / 2 := by dsimp [εleft]; exact min_le_left _ _
  have hβrangeLeft : ∀ s, t₀ - εleft < s → s < t₀ → β s ∈ Metric.ball x₀ ρ := by
    intro s hslo hshi
    have hsDist : dist s t₀ < η₀ := by
      rw [Real.dist_eq, abs_of_neg (by linarith [hshi])]
      linarith [hslo, hεη, hη₀]
    exact hballSub (Metric.mem_ball.mpr hsDist)
  let Iβ : Set ℝ := Set.Ioo (t₀ - εleft) (t₀ + εleft)
  have hIβopen : IsOpen Iβ := by simpa [Iβ] using isOpen_Ioo
  have hIβord : OrdConnected Iβ := by simpa [Iβ] using ordConnected_Ioo
  have ht₀Iβ : t₀ ∈ Iβ := by
    dsimp [Iβ]
    constructor <;> linarith [hεpos]
  have hIβnontriv : ∃ s ∈ Iβ, ∃ t ∈ Iβ, s < t := by
    refine ⟨t₀, ht₀Iβ, t₀ + εleft / 2, ?_, ?_⟩
    · dsimp [Iβ]
      constructor <;> linarith [hεpos]
    · linarith [hεpos]
  have hIβsubPL : Iβ ⊆ Set.Icc tmin tmax := by
    intro t ht
    constructor
    · have hlow : tmin ≤ t₀ - εleft := by dsimp [tmin]; linarith [hεδ, hδpos]
      exact hlow.trans (le_of_lt ht.1)
    · have hhigh : t₀ + εleft ≤ tmax := by dsimp [tmax]; linarith [hεδ, hδpos]
      exact (le_of_lt ht.2).trans hhigh
  have hβcont : ContinuousOn β Iβ := hβcontIcc.mono hIβsubPL
  have hβgraph : ∀ t ∈ Iβ, (t, β t) ∈ D := by
    intro t ht
    have htIcc : t ∈ Set.Icc tmin tmax := hIβsubPL ht
    have htQ : t ∈ Set.Icc (t₀ - h) (t₀ + h) := hTimeSub htIcc
    have hβball : β t ∈ Metric.closedBall x₀ ρ := by
      by_cases ht₀ : t₀ ≤ t
      · apply Metric.mem_closedBall.mpr
        exact (hβrangeForward t ⟨ht₀, htIcc.2⟩).le
      · exact Metric.ball_subset_closedBall (hβrangeLeft t ht.1 (lt_of_not_ge ht₀))
    exact hQsub ⟨htQ, hβball⟩
  have hβderivAt : ∀ t ∈ Iβ, HasDerivAt β (F (t, β t)) t := by
    intro t ht
    have htPL : t ∈ Set.Ioo tmin tmax := by
      constructor
      · have hlow : tmin < t₀ - εleft := by dsimp [tmin]; linarith [hεδ, hδpos]
        exact lt_trans hlow ht.1
      · have hhigh : t₀ + εleft < tmax := by dsimp [tmax]; linarith [hεδ, hδpos]
        exact lt_trans ht.2 hhigh
    exact (hβderiv t (Ioo_subset_Icc_self htPL)).hasDerivAt
      (Icc_mem_nhds htPL.1 htPL.2)
  have hgβcont : ContinuousOn (fun s => F (s, β s)) Iβ :=
    hFcont.comp (continuousOn_id.prodMk hβcont) hβgraph
  have hBetaIntegral : ∀ t ∈ Iβ, β t = x₀ + (∫ s in t₀..t, F (s, β s)) := by
    intro t ht
    have hseg : Set.uIcc t₀ t ⊆ Iβ := hIβord.uIcc_subset ht₀Iβ ht
    have hderivSeg : ∀ s ∈ Set.Ioo (min t₀ t) (max t₀ t),
        HasDerivWithinAt β (F (s, β s)) (Set.Ioi s) s := by
      intro s hs
      have hsU : s ∈ Set.uIcc t₀ t := by
        by_cases hle : t₀ ≤ t
        · have hs' : s ∈ Set.Ioo t₀ t := by
            simpa [min_eq_left hle, max_eq_right hle] using hs
          exact Icc_subset_uIcc ⟨hs'.1.le, hs'.2.le⟩
        · have hlt : t < t₀ := lt_of_not_ge hle
          have hs' : s ∈ Set.Ioo t t₀ := by
            simpa [min_eq_right hlt.le, max_eq_left hlt.le] using hs
          exact Icc_subset_uIcc' ⟨hs'.1.le, hs'.2.le⟩
      exact (hβderivAt s (hseg hsU)).hasDerivWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (hβcont.mono hseg) hderivSeg (hgβcont.mono hseg).intervalIntegrable
    rw [hftc, hβinitEq]
    abel
  have hBetaIff := classicalSolution_iff_integral_equation
    (D := D) (f := F) (I := Iβ) (t₀ := t₀) (x₀ := x₀) (x := β)
    hIβord hIβnontriv ht₀Iβ hFcont hβgraph
  have hβsol : ClassicalSolution D F Iβ t₀ x₀ β :=
    hBetaIff.mpr ⟨hβcont, hBetaIntegral⟩
  exact ⟨εleft, hεpos, β, by simpa [Iβ] using hβsol⟩
set_option maxHeartbeats 1000000 in
/-- An intrinsic positive-invariance hypothesis makes the canonical maximal trajectory from each
initial state in a compact set global forward, and every maximal solution has the same property. -/
@[book_ref "de-ode-prop-pos-inv"]
theorem compact_positive_invariance_implies_global_forward_existence_of_maximalSolutions {n : ℕ}
    {U K : Set (State n)} {F : State n → State n}
    (hUopen : IsOpen U)
    (hLip : LocallyLipschitzInState (Set.univ ×ˢ U)
      (fun p : ℝ × State n => F p.2))
    (hKcompact : IsCompact K) (hKU : K ⊆ U)
    (hpositive : ∀ x₀ ∈ K, ∀ x : ℝ → State n,
      ClassicalSolution (Set.univ ×ˢ U) (fun p : ℝ × State n => F p.2)
        (MaximalIntervalOfExistence (Set.univ ×ˢ U)
          (fun p : ℝ × State n => F p.2) 0 x₀) 0 x₀ x →
      ∀ t, 0 ≤ t → t ∈ MaximalIntervalOfExistence (Set.univ ×ˢ U)
        (fun p : ℝ × State n => F p.2) 0 x₀ → x t ∈ K) :
    ∀ x₀ ∈ K,
      (∃ x : ℝ → State n,
        ClassicalSolution (Set.univ ×ˢ U) (fun p : ℝ × State n => F p.2)
          (MaximalIntervalOfExistence (Set.univ ×ˢ U)
            (fun p : ℝ × State n => F p.2) 0 x₀) 0 x₀ x) ∧
      ∀ x : ℝ → State n,
        ClassicalSolution (Set.univ ×ˢ U) (fun p : ℝ × State n => F p.2)
          (MaximalIntervalOfExistence (Set.univ ×ˢ U)
            (fun p : ℝ × State n => F p.2) 0 x₀) 0 x₀ x →
        ∀ t, 0 ≤ t →
          t ∈ MaximalIntervalOfExistence (Set.univ ×ˢ U)
            (fun p : ℝ × State n => F p.2) 0 x₀ ∧ x t ∈ K := by
  classical
  let D : Set (ℝ × State n) := Set.univ ×ˢ U
  let G : ℝ × State n → State n := fun p => F p.2
  let I : State n → Set ℝ := fun x₀ => MaximalIntervalOfExistence D G 0 x₀
  have hFcont : ContinuousOn F U := autonomousLocallyLipschitz_continuousOn hLip
  have hGcont : ContinuousOn G D := by
    change ContinuousOn (fun p : ℝ × State n => F p.2) (Set.univ ×ˢ U)
    exact hFcont.comp continuous_snd.continuousOn (by intro p hp; exact hp.2)
  have hseed (x₀ : State n) (hx₀ : x₀ ∈ K) :
      ∃ x : ℝ → State n, ClassicalSolution D G (I x₀) 0 x₀ x := by
    have hx₀D : (0, x₀) ∈ D := ⟨trivial, hKU hx₀⟩
    obtain ⟨ε, hε, xlocal, hlocal⟩ :=
      exists_classicalSolution_openInterval_of_locallyLipschitz
        (D := D) (F := G) (t₀ := 0) (x₀ := x₀) hLip hGcont hx₀D
    have hmax := exists_classicalSolution_on_maximalInterval hLip hGcont isOpen_Ioo hlocal
    simpa [I, D, G] using hmax
  let trajectory : State n → ℝ → State n := fun x₀ =>
    if hx₀ : x₀ ∈ K then Classical.choose (hseed x₀ hx₀) else fun _ => 0
  have htrajectory (x₀ : State n) (hx₀ : x₀ ∈ K) :
      ClassicalSolution D G (I x₀) 0 x₀ (trajectory x₀) := by
    simpa [trajectory, hx₀] using Classical.choose_spec (hseed x₀ hx₀)
  have hfamilyPos : PositivelyInvariant K I trajectory := by
    intro x₀ hx₀ t ht htI
    exact hpositive x₀ hx₀ (trajectory x₀) (htrajectory x₀ hx₀) t ht htI
  have hglobal := compact_positive_invariance_implies_global_forward_existence
    (U := U) (K := K) (F := F) hUopen hLip hKcompact hKU I trajectory
    (by intro x₀ hx₀; rfl)
    (by intro x₀ hx₀; exact htrajectory x₀ hx₀)
    hfamilyPos
  intro x₀ hx₀
  refine ⟨⟨trajectory x₀, htrajectory x₀ hx₀⟩, ?_⟩
  intro x hx t ht
  have hsame := classicalSolution_unique_on_maximalInterval hLip
    (htrajectory x₀ hx₀) hx
  have hglobalSelected := hglobal x₀ hx₀ t ht
  refine ⟨hglobalSelected.1, ?_⟩
  rw [← hsame t hglobalSelected.1]
  exact hglobalSelected.2

/-- The Euclidean-operator exponential associated to a real matrix. -/
private theorem exists_first_crossing_continuous {g : ℝ → ℝ} {r t : ℝ}
    (hg : ContinuousOn g (Set.Icc 0 t)) (ht : 0 ≤ t)
    (hstart : g 0 < r) (hend : r ≤ g t) :
    ∃ s ∈ Set.Icc 0 t, g s = r ∧ ∀ u ∈ Set.Icc 0 s, g u ≤ r := by
  let S : Set ℝ := {s | s ∈ Set.Icc 0 t ∧ g s = r}
  have hSclosed : IsClosed S := by
    dsimp [S]
    exact hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hScompact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hSclosed (by intro s hs; exact hs.1)
  have hSnonempty : S.Nonempty := by
    have hrange : r ∈ Set.Icc (g 0) (g t) := ⟨hstart.le, hend⟩
    obtain ⟨s, hs, hsg⟩ := (intermediate_value_Icc ht hg) hrange
    refine ⟨s, ?_⟩
    change s ∈ Set.Icc 0 t ∧ g s = r
    exact ⟨hs, hsg⟩
  obtain ⟨s, hsS, hmin⟩ := hScompact.exists_isMinOn hSnonempty continuousOn_id
  refine ⟨s, hsS.1, hsS.2, ?_⟩
  intro u hu
  by_contra hnot
  have hgu : r < g u := lt_of_not_ge hnot
  have hut : u ≤ t := hu.2.trans hsS.1.2
  have hIccSub : Set.Icc 0 u ⊆ Set.Icc 0 t := by
    intro v hv
    exact ⟨hv.1, hv.2.trans hut⟩
  have hrange : r ∈ Set.Icc (g 0) (g u) := ⟨hstart.le, hgu.le⟩
  obtain ⟨v, hv, hvg⟩ := (intermediate_value_Icc hu.1 (hg.mono hIccSub)) hrange
  have hvS : v ∈ S := by
    dsimp [S]
    exact ⟨⟨hv.1, hv.2.trans hut⟩, hvg⟩
  have hminAll : ∀ v ∈ S, s ≤ v := by
    simpa [IsMinOn, IsMinFilter] using hmin
  have hmin' : s ≤ v := hminAll v hvS
  have hsu : s ≤ u := le_trans hmin' hv.2
  have hus : u ≤ s := hu.2
  have husEq : u = s := le_antisymm hus hsu
  rw [husEq, hsS.2] at hgu
  exact (lt_irrefl _ hgu)

noncomputable section
section LyapunovCalculus

local instance (priority := 10000) instRealAdd : AddCommGroup ℝ := Real.normedAddCommGroup.toAddCommGroup
local instance (priority := 10000) instRealModule : Module ℝ ℝ := (RCLike.toInnerProductSpaceReal : InnerProductSpace ℝ ℝ).toModule

/-- The orbital derivative of `V` along `F`, represented by its Fréchet derivative.
In Euclidean coordinates this is `∇V(x) · F(x)`. -/
noncomputable def lyapunovOrbitalDerivative {n : ℕ} (V : State n → ℝ)
    (F : State n → State n) (x : State n) : ℝ :=
  (fderiv ℝ V x) (F x)

private theorem lyapunov_value_hasDerivAt {n : ℕ} {U : Set (State n)}
    {F : State n → State n} {V : State n → ℝ} {I : Set ℝ}
    {t₀ : ℝ} {x₀ : State n} {x : ℝ → State n}
    (hUopen : IsOpen U) (hV : ContDiffOn ℝ 1 V U) (hIopen : IsOpen I)
    (hsol : ClassicalSolution (Set.univ ×ˢ U)
      (fun p : ℝ × State n => F p.2) I t₀ x₀ x)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s => V (x s)) (lyapunovOrbitalDerivative V F (x t)) t := by
  rcases hsol with ⟨_, _, _, _, hgraph, _, hderiv⟩
  have hxtU : x t ∈ U := (hgraph t ht).2
  have hVdiff : DifferentiableOn ℝ V U := hV.differentiableOn_one
  have hVAt : HasFDerivAt V (fderiv ℝ V (x t)) (x t) :=
    (hVdiff.differentiableAt (hUopen.mem_nhds hxtU)).hasFDerivAt
  have hxAt : HasDerivAt x (F (x t)) t := by
    simpa using (hderiv t ht).hasDerivAt (hIopen.mem_nhds ht)
  convert HasFDerivAt.comp_hasDerivAt t hVAt hxAt using 1
  rfl
  unfold lyapunovOrbitalDerivative
  rfl

private theorem lyapunov_value_antitoneOn_Icc {n : ℕ} {U : Set (State n)}
    {F : State n → State n} {V : State n → ℝ} {I : Set ℝ}
    {t₀ : ℝ} {x₀ : State n} {x : ℝ → State n} {a b : ℝ}
    (hUopen : IsOpen U) (hV : ContDiffOn ℝ 1 V U) (hIopen : IsOpen I)
    (hsol : ClassicalSolution (Set.univ ×ˢ U)
      (fun p : ℝ × State n => F p.2) I t₀ x₀ x)
    (hIcc : Set.Icc a b ⊆ I)
    (hVdot : ∀ t ∈ Set.Icc a b, lyapunovOrbitalDerivative V F (x t) ≤ 0) :
    AntitoneOn (fun t => V (x t)) (Set.Icc a b) := by
  rcases hsol with ⟨hIord, hnontriv, ht₀, hinit, hgraph, hC1, hderiv⟩
  let hsol' : ClassicalSolution (Set.univ ×ˢ U)
      (fun p : ℝ × State n => F p.2) I t₀ x₀ x :=
    ⟨hIord, hnontriv, ht₀, hinit, hgraph, hC1, hderiv⟩
  let g : ℝ → ℝ := fun t => V (x t)
  have hgcont : ContinuousOn g (Set.Icc a b) := by
    exact hV.continuousOn.comp (hC1.continuousOn.mono hIcc) (by
      intro t ht
      exact (hgraph t (hIcc ht)).2)
  have hgdifferentiable : DifferentiableOn ℝ g (interior (Set.Icc a b)) := by
    intro t ht
    have htI : t ∈ I := hIcc (interior_subset ht)
    exact (lyapunov_value_hasDerivAt hUopen hV hIopen hsol' htI).differentiableAt.differentiableWithinAt
  have hgderiv : ∀ t ∈ interior (Set.Icc a b), deriv g t ≤ 0 := by
    intro t ht
    have htIcc : t ∈ Set.Icc a b := interior_subset ht
    have htI : t ∈ I := hIcc htIcc
    have hAt := lyapunov_value_hasDerivAt hUopen hV hIopen hsol' htI
    calc
      deriv g t = lyapunovOrbitalDerivative V F (x t) := by
        simpa [g] using hAt.deriv
      _ ≤ 0 := hVdot t htIcc
  exact antitoneOn_of_deriv_nonpos (convex_Icc a b) hgcont hgdifferentiable hgderiv

private theorem exists_positive_lower_bound_on_sphere {n : ℕ} {xStar : State n} {r : ℝ}
    {V : State n → ℝ} (hVcont : ContinuousOn V (Metric.sphere xStar r))
    (hVpositive : ∀ x, x ∈ Metric.sphere xStar r → 0 < V x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x, x ∈ Metric.sphere xStar r → m ≤ V x := by
  classical
  by_cases hnonempty : (Metric.sphere xStar r).Nonempty
  · obtain ⟨x, hx, hmin⟩ := (isCompact_sphere xStar r).exists_isMinOn hnonempty hVcont
    refine ⟨V x, hVpositive x hx, ?_⟩
    have hminAll : ∀ y, y ∈ Metric.sphere xStar r → V x ≤ V y := by
      simpa [IsMinOn, IsMinFilter] using hmin
    exact hminAll
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx
    exact (hnonempty ⟨x, hx⟩).elim

private theorem lyapunov_solution_stays_in_strict_sublevel {n : ℕ} {U : Set (State n)}
    {F : State n → State n} {V : State n → ℝ} {xStar : State n} {r m c : ℝ}
    {I : Set ℝ} {x₀ : State n} {x : ℝ → State n}
    (hUopen : IsOpen U) (hV : ContDiffOn ℝ 1 V U) (hIopen : IsOpen I)
    (hsol : ClassicalSolution (Set.univ ×ˢ U) (fun p : ℝ × State n => F p.2) I 0 x₀ x)
    (hcm : c < m)
    (hboundary : ∀ y, y ∈ Metric.sphere xStar r → m ≤ V y)
    (hVdot : ∀ y, y ∈ Metric.closedBall xStar r → lyapunovOrbitalDerivative V F y ≤ 0)
    (hinitDist : ‖x₀ - xStar‖ < r) (hinitV : V x₀ ≤ c) :
    ∀ t, 0 ≤ t → t ∈ I → ‖x t - xStar‖ < r ∧ V (x t) ≤ c := by
  rcases hsol with ⟨hIord, hnontriv, h0I, hinit, hgraph, hC1, hderiv⟩
  have hsol' : ClassicalSolution (Set.univ ×ˢ U) (fun p : ℝ × State n => F p.2) I 0 x₀ x :=
    ⟨hIord, hnontriv, h0I, hinit, hgraph, hC1, hderiv⟩
  have hstay (u : ℝ) (huI : u ∈ I) (hu0 : 0 ≤ u) : ‖x u - xStar‖ < r := by
    by_contra hnot
    have hru : r ≤ ‖x u - xStar‖ := le_of_not_gt hnot
    have h0lt : ‖x 0 - xStar‖ < r := by simpa [hinit] using hinitDist
    have hIccu : Set.Icc 0 u ⊆ I := by
      intro s hs
      exact hIord.out h0I huI ⟨hs.1, hs.2⟩
    let g : ℝ → ℝ := fun s => ‖x s - xStar‖
    have hgcont : ContinuousOn g (Set.Icc 0 u) := by
      have hxcont : ContinuousOn x (Set.Icc 0 u) := hC1.continuousOn.mono hIccu
      exact (hxcont.sub continuousOn_const).norm
    obtain ⟨s, hs, hsg, hfirst⟩ := exists_first_crossing_continuous hgcont hu0 h0lt hru
    have hIccs : Set.Icc 0 s ⊆ I := by
      intro v hv
      apply hIccu
      exact ⟨hv.1, hv.2.trans hs.2⟩
    have hVdotIcc : ∀ v ∈ Set.Icc 0 s, lyapunovOrbitalDerivative V F (x v) ≤ 0 := by
      intro v hv
      have hbound : g v ≤ r := hfirst v hv
      apply hVdot
      apply Metric.mem_closedBall.mpr
      simpa [g, dist_eq_norm] using hbound
    have hanti := lyapunov_value_antitoneOn_Icc hUopen hV hIopen hsol' hIccs hVdotIcc
    have h0s : (0 : ℝ) ∈ Set.Icc 0 s := ⟨le_rfl, hs.1⟩
    have hss : s ∈ Set.Icc 0 s := ⟨hs.1, le_rfl⟩
    have hVs : V (x s) ≤ V x₀ := by
      have h := hanti h0s hss hs.1
      simpa [hinit] using h
    have hsphere : x s ∈ Metric.sphere xStar r := by
      apply Metric.mem_sphere.mpr
      rw [dist_eq_norm]
      simpa [g] using hsg
    have hVlower := hboundary (x s) hsphere
    have hVinit : V (x 0) ≤ c := by simpa [hinit] using hinitV
    linarith
  intro t ht htI
  have hIcc : Set.Icc 0 t ⊆ I := by
    intro s hs
    exact hIord.out h0I htI ⟨hs.1, hs.2⟩
  have hVdotIcc : ∀ s ∈ Set.Icc 0 t, lyapunovOrbitalDerivative V F (x s) ≤ 0 := by
    intro s hs
    have hnorm := hstay s (hIcc hs) hs.1
    have hsball : x s ∈ Metric.closedBall xStar r := by
      apply Metric.mem_closedBall.mpr
      rw [dist_eq_norm]
      exact hnorm.le
    exact hVdot (x s) hsball
  have hanti := lyapunov_value_antitoneOn_Icc hUopen hV hIopen hsol' hIcc hVdotIcc
  have h0t : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht⟩
  have htt : t ∈ Set.Icc 0 t := ⟨ht, le_rfl⟩
  have hVle : V (x t) ≤ c := by
    have h := hanti h0t htt ht
    have hVinit : V (x 0) ≤ c := by simpa [hinit] using hinitV
    exact h.trans hVinit
  exact ⟨hstay t htI ht, hVle⟩

/-- A positive-definite Lyapunov function with nonpositive orbital derivative yields stability
for any chosen family of maximal solutions. -/
theorem lyapunov_nonpositive_orbital_derivative_implies_stability {n : ℕ}
    {U : Set (State n)} {F : State n → State n} {xStar : State n} {V : State n → ℝ}
    (hUopen : IsOpen U)
    (hLip : LocallyLipschitzInState (Set.univ ×ˢ U) (fun p : ℝ × State n => F p.2))
    (hEq : IsEquilibrium U F xStar) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall xStar r ⊆ U)
    (hV : ContDiffOn ℝ 1 V U) (hV0 : V xStar = 0)
    (hVpositive : ∀ x, x ∈ Metric.closedBall xStar r → x ≠ xStar → 0 < V x)
    (hVdot : ∀ x, x ∈ Metric.closedBall xStar r → x ≠ xStar →
      lyapunovOrbitalDerivative V F x ≤ 0)
    {I : State n → Set ℝ} {trajectory : State n → ℝ → State n}
    (hImax : ∀ x₀ ∈ U, I x₀ = MaximalIntervalOfExistence (Set.univ ×ˢ U)
      (fun p : ℝ × State n => F p.2) 0 x₀)
    (htrajectory : ∀ x₀ ∈ U, ClassicalSolution (Set.univ ×ˢ U)
      (fun p : ℝ × State n => F p.2) (I x₀) 0 x₀ (trajectory x₀)) :
    LyapunovStable U xStar I trajectory := by
  have hdotStar : lyapunovOrbitalDerivative V F xStar = 0 := by
    simp [lyapunovOrbitalDerivative, hEq.2]
  have hVdotBall : ∀ x, x ∈ Metric.closedBall xStar r →
      lyapunovOrbitalDerivative V F x ≤ 0 := by
    intro x hx
    by_cases hne : x ≠ xStar
    · exact hVdot x hx hne
    · have hxeq : x = xStar := by
        by_contra hne'
        exact hne hne'
      subst x
      rw [hdotStar]
  intro ε hε _hεU
  let ρ : ℝ := min ε r
  have hρpos : 0 < ρ := lt_min hε hr
  have hρleε : ρ ≤ ε := min_le_left _ _
  have hρler : ρ ≤ r := min_le_right _ _
  have hρball : Metric.closedBall xStar ρ ⊆ Metric.closedBall xStar r := by
    intro x hx
    apply Metric.mem_closedBall.mpr
    exact (Metric.mem_closedBall.mp hx).trans hρler
  have hUρ : Metric.closedBall xStar ρ ⊆ U := fun x hx => hball (hρball hx)
  have hsphereBall : ∀ x, x ∈ Metric.sphere xStar ρ → x ∈ Metric.closedBall xStar ρ := by
    intro x hx
    apply Metric.mem_closedBall.mpr
    exact (Metric.mem_sphere.mp hx).le
  have hVcontSphere : ContinuousOn V (Metric.sphere xStar ρ) :=
    hV.continuousOn.mono (fun x hx => hUρ (hsphereBall x hx))
  have hVpositiveSphere : ∀ x, x ∈ Metric.sphere xStar ρ → 0 < V x := by
    intro x hx
    have hxne : x ≠ xStar := by
      intro heq
      subst x
      have hs : dist xStar xStar = ρ := Metric.mem_sphere.mp hx
      have hz : (0 : ℝ) = ρ := by simpa using hs
      linarith
    exact hVpositive x (hρball (hsphereBall x hx)) hxne
  obtain ⟨m, hmpos, hmboundary⟩ := exists_positive_lower_bound_on_sphere hVcontSphere hVpositiveSphere
  let c : ℝ := m / 2
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hcm : c < m := by dsimp [c]; linarith
  let K : Set (State n) := Metric.closedBall xStar ρ ∩ V ⁻¹' Set.Iic c
  have hVcontBall : ContinuousOn V (Metric.closedBall xStar ρ) :=
    hV.continuousOn.mono hUρ
  have hKclosed : IsClosed K := by
    dsimp [K]
    exact hVcontBall.preimage_isClosed_of_isClosed Metric.isClosed_closedBall isClosed_Iic
  have hKcompact : IsCompact K :=
    (isCompact_closedBall xStar ρ).of_isClosed_subset hKclosed (by intro x hx; exact hx.1)
  have hKU : K ⊆ U := by
    intro x hx
    exact hUρ hx.1
  have hVdotρ : ∀ x, x ∈ Metric.closedBall xStar ρ →
      lyapunovOrbitalDerivative V F x ≤ 0 := by
    intro x hx
    exact hVdotBall x (hρball hx)
  have hpositive : ∀ x₀ ∈ K, ∀ x : ℝ → State n,
      ClassicalSolution (Set.univ ×ˢ U) (fun p : ℝ × State n => F p.2)
        (MaximalIntervalOfExistence (Set.univ ×ˢ U)
          (fun p : ℝ × State n => F p.2) 0 x₀) 0 x₀ x →
      ∀ t, 0 ≤ t → t ∈ MaximalIntervalOfExistence (Set.univ ×ˢ U)
        (fun p : ℝ × State n => F p.2) 0 x₀ → x t ∈ K := by
    intro x₀ hx₀ x hsol t ht htI
    change x₀ ∈ Metric.closedBall xStar ρ ∧ x₀ ∈ V ⁻¹' Set.Iic c at hx₀
    have hx₀sub : x₀ ∈ V ⁻¹' Set.Iic c := hx₀.2
    have hVinit : V x₀ ≤ c := by
      change V x₀ ≤ c at hx₀sub
      exact hx₀sub
    have hinitDist : ‖x₀ - xStar‖ < ρ := by
      have hle : ‖x₀ - xStar‖ ≤ ρ := by
        have hdist := Metric.mem_closedBall.mp hx₀.1
        simpa [dist_eq_norm] using hdist
      by_contra hnot
      have heq : ‖x₀ - xStar‖ = ρ := le_antisymm hle (le_of_not_gt hnot)
      have hs : x₀ ∈ Metric.sphere xStar ρ := by
        apply Metric.mem_sphere.mpr
        rw [dist_eq_norm]
        exact heq
      have hm := hmboundary x₀ hs
      linarith
    have hsolStay := lyapunov_solution_stays_in_strict_sublevel
      hUopen hV (maximalIntervalOfExistence_isOpen (Set.univ ×ˢ U)
        (fun p : ℝ × State n => F p.2) 0 x₀) hsol hcm hmboundary hVdotρ hinitDist hVinit
    have hstay := hsolStay t ht htI
    change x t ∈ Metric.closedBall xStar ρ ∧ x t ∈ V ⁻¹' Set.Iic c
    constructor
    · apply Metric.mem_closedBall.mpr
      rw [dist_eq_norm]
      exact hstay.1.le
    · change V (x t) ≤ c
      exact hstay.2
  have hglobal := compact_positive_invariance_implies_global_forward_existence_of_maximalSolutions
    (U := U) (K := K) (F := F) hUopen hLip hKcompact hKU hpositive
  have hVcontAt : ContinuousAt V xStar := hV.continuousOn.continuousAt (hUopen.mem_nhds hEq.1)
  have hnearValue : Set.Iio c ∈ 𝓝 (V xStar) := by
    rw [hV0]
    exact Iio_mem_nhds hcpos
  have hVnear : V ⁻¹' Set.Iio c ∈ 𝓝 xStar := hVcontAt hnearValue
  obtain ⟨δV, hδVpos, hballV⟩ := Metric.mem_nhds_iff.mp hVnear
  let δ : ℝ := min δV ρ
  have hδpos : 0 < δ := lt_min hδVpos hρpos
  refine ⟨δ, hδpos, ?_⟩
  intro x₀ hx₀U hdist
  have hdistV : dist x₀ xStar < δV := by
    calc
      dist x₀ xStar = ‖x₀ - xStar‖ := dist_eq_norm _ _
      _ < δ := hdist
      _ ≤ δV := min_le_left _ _
  have hx₀ballV : x₀ ∈ Metric.ball xStar δV := Metric.mem_ball.mpr hdistV
  have hVx₀lt : V x₀ < c := by
    have hmem := hballV hx₀ballV
    exact hmem
  have hx₀ballρ : x₀ ∈ Metric.closedBall xStar ρ := by
    apply Metric.mem_closedBall.mpr
    exact (calc
      dist x₀ xStar = ‖x₀ - xStar‖ := dist_eq_norm _ _
      _ < δ := hdist
      _ ≤ ρ := min_le_right _ _).le
  have hx₀K : x₀ ∈ K := by
    change x₀ ∈ Metric.closedBall xStar ρ ∧ x₀ ∈ V ⁻¹' Set.Iic c
    exact ⟨hx₀ballρ, by change V x₀ ≤ c; exact hVx₀lt.le⟩
  have hmax := hglobal x₀ hx₀K
  have hsolMax : ClassicalSolution (Set.univ ×ˢ U) (fun p : ℝ × State n => F p.2)
      (MaximalIntervalOfExistence (Set.univ ×ˢ U) (fun p : ℝ × State n => F p.2) 0 x₀)
      0 x₀ (trajectory x₀) := by
    rw [← hImax x₀ hx₀U]
    exact htrajectory x₀ hx₀U
  have htrajGlobal := hmax.2 (trajectory x₀) hsolMax
  refine ⟨?_, ?_⟩
  · intro t ht
    change t ∈ I x₀
    rw [hImax x₀ hx₀U]
    exact (htrajGlobal t ht).1
  · intro t ht
    have hKt := (htrajGlobal t ht).2
    change trajectory x₀ t ∈ Metric.closedBall xStar ρ ∧
      trajectory x₀ t ∈ V ⁻¹' Set.Iic c at hKt
    have hnormle : ‖trajectory x₀ t - xStar‖ ≤ ρ := by
      have hdist := Metric.mem_closedBall.mp hKt.1
      simpa [dist_eq_norm] using hdist
    have hKV : trajectory x₀ t ∈ V ⁻¹' Set.Iic c := hKt.2
    have hVle : V (trajectory x₀ t) ≤ c := by
      change V (trajectory x₀ t) ≤ c at hKV
      exact hKV
    have hnormlt : ‖trajectory x₀ t - xStar‖ < ρ := by
      rcases lt_or_eq_of_le hnormle with hlt | heq
      · exact hlt
      · have hs : trajectory x₀ t ∈ Metric.sphere xStar ρ := by
          apply Metric.mem_sphere.mpr
          rw [dist_eq_norm]
          exact heq
        have hm := hmboundary (trajectory x₀ t) hs
        linarith
    exact lt_of_lt_of_le hnormlt hρleε

private theorem lyapunov_value_add_slope_antitoneOn_Icc {n : ℕ} {U : Set (State n)}
    {F : State n → State n} {V : State n → ℝ} {I : Set ℝ}
    {t₀ : ℝ} {x₀ : State n} {x : ℝ → State n} {a b α : ℝ}
    (hUopen : IsOpen U) (hV : ContDiffOn ℝ 1 V U) (hIopen : IsOpen I)
    (hsol : ClassicalSolution (Set.univ ×ˢ U) (fun p : ℝ × State n => F p.2) I t₀ x₀ x)
    (hIcc : Set.Icc a b ⊆ I)
    (hVdot : ∀ t ∈ Set.Icc a b, lyapunovOrbitalDerivative V F (x t) ≤ -α) :
    AntitoneOn (fun t => V (x t) + α * t) (Set.Icc a b) := by
  rcases hsol with ⟨hIord, hnontriv, ht₀, hinit, hgraph, hC1, hderiv⟩
  have hsol' : ClassicalSolution (Set.univ ×ˢ U) (fun p : ℝ × State n => F p.2) I t₀ x₀ x :=
    ⟨hIord, hnontriv, ht₀, hinit, hgraph, hC1, hderiv⟩
  let g : ℝ → ℝ := fun t => V (x t) + α * t
  have hgcont : ContinuousOn g (Set.Icc a b) := by
    have hcomp : ContinuousOn (fun t => V (x t)) (Set.Icc a b) := by
      exact hV.continuousOn.comp (hC1.continuousOn.mono hIcc) (by
        intro t ht
        exact (hgraph t (hIcc ht)).2)
    dsimp [g]
    exact hcomp.add (continuousOn_const.mul continuousOn_id)
  have hgdifferentiable : DifferentiableOn ℝ g (interior (Set.Icc a b)) := by
    intro t ht
    have htI : t ∈ I := hIcc (interior_subset ht)
    have hAtV := lyapunov_value_hasDerivAt hUopen hV hIopen hsol' htI
    have hAtLin : HasDerivAt (fun s : ℝ => α * s) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have hAt : HasDerivAt g (lyapunovOrbitalDerivative V F (x t) + α) t := by
      convert hAtV.add hAtLin using 1
    exact hAt.differentiableAt.differentiableWithinAt
  have hgderiv : ∀ t ∈ interior (Set.Icc a b), deriv g t ≤ 0 := by
    intro t ht
    have htIcc : t ∈ Set.Icc a b := interior_subset ht
    have htI : t ∈ I := hIcc htIcc
    have hAtV := lyapunov_value_hasDerivAt hUopen hV hIopen hsol' htI
    have hAtLin : HasDerivAt (fun s : ℝ => α * s) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have hAt : HasDerivAt g (lyapunovOrbitalDerivative V F (x t) + α) t := by
      convert hAtV.add hAtLin using 1
    calc
      deriv g t = lyapunovOrbitalDerivative V F (x t) + α := by simpa [g] using hAt.deriv
      _ ≤ 0 := by linarith [hVdot t htIcc]
  exact antitoneOn_of_deriv_nonpos (convex_Icc a b) hgcont hgdifferentiable hgderiv

/-- Strict orbital decrease away from an equilibrium gives local attraction. -/
theorem lyapunov_strict_orbital_derivative_implies_local_asymptotic_stability {n : ℕ}
    {U : Set (State n)} {F : State n → State n} {xStar : State n} {V : State n → ℝ}
    (hUopen : IsOpen U)
    (hLip : LocallyLipschitzInState (Set.univ ×ˢ U) (fun p : ℝ × State n => F p.2))
    (hEq : IsEquilibrium U F xStar) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall xStar r ⊆ U)
    (hV : ContDiffOn ℝ 1 V U) (hV0 : V xStar = 0)
    (hVpositive : ∀ x, x ∈ Metric.closedBall xStar r → x ≠ xStar → 0 < V x)
    (hVdotStrict : ∀ x, x ∈ Metric.closedBall xStar r → x ≠ xStar →
      lyapunovOrbitalDerivative V F x < 0)
    {I : State n → Set ℝ} {trajectory : State n → ℝ → State n}
    (hImax : ∀ x₀ ∈ U, I x₀ = MaximalIntervalOfExistence (Set.univ ×ˢ U)
      (fun p : ℝ × State n => F p.2) 0 x₀)
    (htrajectory : ∀ x₀ ∈ U, ClassicalSolution (Set.univ ×ˢ U)
      (fun p : ℝ × State n => F p.2) (I x₀) 0 x₀ (trajectory x₀)) :
    LocallyAsymptoticallyStable U xStar I trajectory := by
  have hVdotNonposBall : ∀ x, x ∈ Metric.closedBall xStar r →
      lyapunovOrbitalDerivative V F x ≤ 0 := by
    intro x hx
    by_cases hne : x ≠ xStar
    · exact (hVdotStrict x hx hne).le
    · have hxeq : x = xStar := by
        by_contra hne'
        exact hne hne'
      subst x
      simp [lyapunovOrbitalDerivative, hEq.2]
  have hstable := lyapunov_nonpositive_orbital_derivative_implies_stability
    hUopen hLip hEq hr hball hV hV0 hVpositive
    (fun x hx hne => (hVdotStrict x hx hne).le) hImax htrajectory
  obtain ⟨δ₀, hδ₀pos, hstableRadius⟩ := hstable r hr hball
  refine ⟨hstable, δ₀, hδ₀pos, ?_⟩
  intro x₀ hx₀U hnear
  have hstableAt := hstableRadius x₀ hx₀U hnear
  have hforward := hstableAt.1
  have hstayBall := hstableAt.2
  have hsol := htrajectory x₀ hx₀U
  have hinit : trajectory x₀ 0 = x₀ := hsol.2.2.2.1
  have hIopen : IsOpen (I x₀) := by
    rw [hImax x₀ hx₀U]
    exact maximalIntervalOfExistence_isOpen (Set.univ ×ˢ U)
      (fun p : ℝ × State n => F p.2) 0 x₀
  have hstateBall (t : ℝ) (ht : 0 ≤ t) : trajectory x₀ t ∈ Metric.closedBall xStar r := by
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm]
    exact (hstayBall t ht).le
  have hVdotStar : lyapunovOrbitalDerivative V F xStar = 0 := by
    simp [lyapunovOrbitalDerivative, hEq.2]
  have hVdotOnBall : ∀ x, x ∈ Metric.closedBall xStar r →
      lyapunovOrbitalDerivative V F x ≤ 0 := by
    intro x hx
    by_cases hne : x ≠ xStar
    · exact (hVdotStrict x hx hne).le
    · have hxeq : x = xStar := by
        by_contra hne'
        exact hne hne'
      subst x
      rw [hVdotStar]
  have hVantitone (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      V (trajectory x₀ t) ≤ V (trajectory x₀ s) := by
    have hIcc : Set.Icc s t ⊆ I x₀ := by
      intro u hu
      exact hforward u (hs.trans hu.1)
    have hVdotIcc : ∀ u ∈ Set.Icc s t,
        lyapunovOrbitalDerivative V F (trajectory x₀ u) ≤ 0 := by
      intro u hu
      exact hVdotOnBall (trajectory x₀ u) (hstateBall u (hs.trans hu.1))
    have hanti := lyapunov_value_antitoneOn_Icc hUopen hV hIopen hsol hIcc hVdotIcc
    exact hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  let normDistance : State n → ℝ := fun x => ‖x - xStar‖
  have hnormDistanceContinuous : Continuous normDistance := by
    dsimp [normDistance]
    exact (continuous_id.sub continuous_const).norm
  have hVcontAt : ContinuousAt V xStar := hV.continuousOn.continuousAt
    (hUopen.mem_nhds hEq.1)
  have hVderivCont : ContinuousOn (fun x => fderiv ℝ V x) U :=
    hV.continuousOn_fderiv_of_isOpen hUopen le_rfl
  have hFcont : ContinuousOn F U := autonomousLocallyLipschitz_continuousOn hLip
  have hVeventuallyBelow (η : ℝ) (hη : 0 < η) :
      ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → V (trajectory x₀ t) < η := by
    have hhit : ∃ t, 0 ≤ t ∧ V (trajectory x₀ t) < η := by
      by_contra hno
      have hVlowerTime (t : ℝ) (ht : 0 ≤ t) : η ≤ V (trajectory x₀ t) := by
        by_contra hnot
        exact hno ⟨t, ht, lt_of_not_ge hnot⟩
      have hnearValue : Set.Iio η ∈ 𝓝 (V xStar) := by
        rw [hV0]
        exact Iio_mem_nhds hη
      have hVnear : V ⁻¹' Set.Iio η ∈ 𝓝 xStar := hVcontAt hnearValue
      obtain ⟨δV, hδVpos, hballV⟩ := Metric.mem_nhds_iff.mp hVnear
      let s : ℝ := min δV (r / 2)
      have hspos : 0 < s := lt_min hδVpos (half_pos hr)
      have hsleδ : s ≤ δV := min_le_left _ _
      have hVsmall (y : State n) (hy : ‖y - xStar‖ < s) : V y < η := by
        have hdist : dist y xStar < δV := by
          calc
            dist y xStar = ‖y - xStar‖ := dist_eq_norm _ _
            _ < s := hy
            _ ≤ δV := hsleδ
        have hmem := hballV (Metric.mem_ball.mpr hdist)
        exact hmem
      have hnormLower (t : ℝ) (ht : 0 ≤ t) :
          s ≤ ‖trajectory x₀ t - xStar‖ := by
        by_contra hnot
        have hsmall := hVsmall (trajectory x₀ t) (lt_of_not_ge hnot)
        linarith [hVlowerTime t ht]
      let A : Set (State n) := normDistance ⁻¹' Set.Icc s r
      have hAclosed : IsClosed A := by
        dsimp [A, normDistance]
        exact isClosed_Icc.preimage ((continuous_id.sub continuous_const).norm)
      have hAball : A ⊆ Metric.closedBall xStar r := by
        intro y hy
        change normDistance y ∈ Set.Icc s r at hy
        apply Metric.mem_closedBall.mpr
        rw [dist_eq_norm]
        exact hy.2
      have hAcompact : IsCompact A :=
        (isCompact_closedBall xStar r).of_isClosed_subset hAclosed hAball
      have hAU : A ⊆ U := fun y hy => hball (hAball hy)
      have hAcont : ContinuousOn V A := hV.continuousOn.mono hAU
      have hDotCont : ContinuousOn (fun y => lyapunovOrbitalDerivative V F y) A := by
        have h := (hVderivCont.mono hAU).clm_apply (hFcont.mono hAU)
        simpa [lyapunovOrbitalDerivative] using h
      have hWcont : ContinuousOn (fun y => -lyapunovOrbitalDerivative V F y) A := hDotCont.neg
      have hWpositive : ∀ y, y ∈ A → 0 < -lyapunovOrbitalDerivative V F y := by
        intro y hy
        have hy' : normDistance y ∈ Set.Icc s r := by change normDistance y ∈ Set.Icc s r at hy; exact hy
        have hyne : y ≠ xStar := by
          intro heq
          subst y
          dsimp [normDistance] at hy'
          simp at hy'
          linarith
        exact neg_pos.mpr (hVdotStrict y (hAball hy) hyne)
      have hAtrajectory (t : ℝ) (ht : 0 ≤ t) : trajectory x₀ t ∈ A := by
        change normDistance (trajectory x₀ t) ∈ Set.Icc s r
        exact ⟨hnormLower t ht, (hstayBall t ht).le⟩
      have hAnonempty : A.Nonempty := ⟨trajectory x₀ 0, hAtrajectory 0 le_rfl⟩
      obtain ⟨y, hy, hmin⟩ := hAcompact.exists_isMinOn hAnonempty hWcont
      let α : ℝ := -lyapunovOrbitalDerivative V F y
      have hαpos : 0 < α := by dsimp [α]; exact hWpositive y hy
      have hαlower : ∀ z, z ∈ A → α ≤ -lyapunovOrbitalDerivative V F z := by
        have hminAll : ∀ z, z ∈ A → -lyapunovOrbitalDerivative V F y ≤
            -lyapunovOrbitalDerivative V F z := by
          simpa [IsMinOn, IsMinFilter] using hmin
        intro z hz
        simpa [α] using hminAll z hz
      have hAtrajectory' (t : ℝ) (ht : 0 ≤ t) :
          trajectory x₀ t ∈ A := hAtrajectory t ht
      have hVdotDecay : ∀ t ∈ Set.Icc 0 ((V x₀ + 1) / α),
          lyapunovOrbitalDerivative V F (trajectory x₀ t) ≤ -α := by
        intro t ht
        have hαle := hαlower (trajectory x₀ t) (hAtrajectory' t ht.1)
        linarith
      let T : ℝ := (V x₀ + 1) / α
      have hTpos : 0 < T := by
        dsimp [T]
        have hV0lower : η ≤ V x₀ := by simpa [hinit] using hVlowerTime 0 le_rfl
        exact div_pos (by linarith) hαpos
      have hαT : α * T = V x₀ + 1 := by
        dsimp [T]
        field_simp [ne_of_gt hαpos]
      have hIccT : Set.Icc 0 T ⊆ I x₀ := by
        intro t ht
        exact hforward t ht.1
      have hmono := lyapunov_value_add_slope_antitoneOn_Icc
        hUopen hV hIopen hsol hIccT hVdotDecay
      have hdrop := hmono ⟨le_rfl, hTpos.le⟩ ⟨hTpos.le, le_rfl⟩ hTpos.le
      have hdrop' : V (trajectory x₀ T) + α * T ≤ V x₀ := by
        simpa [hinit] using hdrop
      linarith [hVlowerTime T hTpos.le, hαT]
    obtain ⟨t₀, ht₀, hVt₀⟩ := hhit
    refine ⟨t₀, ht₀, ?_⟩
    intro t htt
    exact lt_of_le_of_lt (hVantitone t₀ t ht₀ htt) hVt₀
  refine ⟨?_, ?_⟩
  · intro t ht
    exact hforward t ht
  · apply Metric.tendsto_nhds.2
    intro ε hε
    by_cases hrε : r ≤ ε
    · refine Filter.eventually_atTop.2 ⟨0, ?_⟩
      intro t ht
      have hdist : dist (trajectory x₀ t) xStar < r := by
        rw [dist_eq_norm]
        exact hstayBall t ht
      exact lt_of_lt_of_le hdist hrε
    · have hεr : ε < r := lt_of_not_ge hrε
      let Aε : Set (State n) := normDistance ⁻¹' Set.Icc ε r
      have hAεclosed : IsClosed Aε := by
        dsimp [Aε, normDistance]
        exact isClosed_Icc.preimage hnormDistanceContinuous
      have hAεball : Aε ⊆ Metric.closedBall xStar r := by
        intro y hy
        change normDistance y ∈ Set.Icc ε r at hy
        apply Metric.mem_closedBall.mpr
        rw [dist_eq_norm]
        exact hy.2
      have hAεcompact : IsCompact Aε :=
        (isCompact_closedBall xStar r).of_isClosed_subset hAεclosed hAεball
      have hAεU : Aε ⊆ U := fun y hy => hball (hAεball hy)
      have hVAεcont : ContinuousOn V Aε := hV.continuousOn.mono hAεU
      have hVAεpositive : ∀ y, y ∈ Aε → 0 < V y := by
        intro y hy
        have hy' : normDistance y ∈ Set.Icc ε r := by change normDistance y ∈ Set.Icc ε r at hy; exact hy
        have hyne : y ≠ xStar := by
          intro heq
          subst y
          dsimp [normDistance] at hy'
          simp at hy'
          linarith
        exact hVpositive y (hAεball hy) hyne
      by_cases hAεnonempty : Aε.Nonempty
      · obtain ⟨y, hy, hmin⟩ := hAεcompact.exists_isMinOn hAεnonempty hVAεcont
        have hqpos : 0 < V y := hVAεpositive y hy
        have hqbound : ∀ z, z ∈ Aε → V y ≤ V z := by
          simpa [IsMinOn, IsMinFilter] using hmin
        obtain ⟨T, hTnonneg, hVlt⟩ := hVeventuallyBelow (V y) hqpos
        refine Filter.eventually_atTop.2 ⟨T, ?_⟩
        intro t ht
        have ht0 : 0 ≤ t := hTnonneg.trans ht
        have hnormUpper := hstayBall t ht0
        have hnormlt : normDistance (trajectory x₀ t) < ε := by
          by_contra hnot
          have hA : trajectory x₀ t ∈ Aε := by
            change normDistance (trajectory x₀ t) ∈ Set.Icc ε r
            exact ⟨le_of_not_gt hnot, hnormUpper.le⟩
          have hq := hqbound (trajectory x₀ t) hA
          linarith [hVlt t ht]
        rw [dist_eq_norm]
        exact hnormlt
      · refine Filter.eventually_atTop.2 ⟨0, ?_⟩
        intro t ht
        have hnormUpper := hstayBall t ht
        have hnormlt : normDistance (trajectory x₀ t) < ε := by
          by_contra hnot
          have hA : trajectory x₀ t ∈ Aε := by
            change normDistance (trajectory x₀ t) ∈ Set.Icc ε r
            exact ⟨le_of_not_gt hnot, hnormUpper.le⟩
          exact hAεnonempty ⟨trajectory x₀ t, hA⟩
        rw [dist_eq_norm]
        exact hnormlt

end LyapunovCalculus
end

noncomputable def expOperator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) : State n →L[ℝ] State n :=
  NormedSpace.exp (t • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A)
/-- The operator exponential agrees with the existing matrix exponential. -/
theorem expOperator_eq_matrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    expOperator A t = (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (MatrixExponential A t) := by
  simpa [expOperator] using (matrixExponential_toEuclideanCLM A t).symm
/-- The operator exponential satisfies the additive-time law. -/
theorem expOperator_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t s : ℝ) :
    expOperator A (t + s) = expOperator A t * expOperator A s := by
  calc
    expOperator A (t + s) = (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (MatrixExponential A (t + s)) := expOperator_eq_matrix A (t + s)
    _ = (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (MatrixExponential A t) * (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (MatrixExponential A s) := by
      rw [matrixExponential_add]
      simp
    _ = expOperator A t * expOperator A s := by rw [← expOperator_eq_matrix A t, ← expOperator_eq_matrix A s]
/-- The inverse of the operator exponential at `t` is its value at `-t`. -/
theorem expOperator_mul_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    expOperator A t * expOperator A (-t) = 1 := by
  calc
    expOperator A t * expOperator A (-t) = (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (MatrixExponential A t) * (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (MatrixExponential A (-t)) := by
      rw [expOperator_eq_matrix A t, expOperator_eq_matrix A (-t)]
    _ = (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (MatrixExponential A t * MatrixExponential A (-t)) := by rw [← map_mul]
    _ = 1 := by rw [matrixExponential_mul_neg]; simp
/-- The factorized variation-of-constants candidate using the operator exponential. -/
noncomputable def vocFactor {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ) (x₀ : State n)
    (g : ℝ → State n) (t : ℝ) : State n :=
  expOperator A t (expOperator A (-t₀) x₀ + ∫ s in t₀..t, expOperator A (-s) (g s))
/-- The explicit variation-of-constants formula for a linear inhomogeneous system. -/
noncomputable def vocFormula {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ) (x₀ : State n)
    (g : ℝ → State n) (t : ℝ) : State n :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (MatrixExponential A (t - t₀)) x₀ +
    ∫ s in t₀..t, (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) (MatrixExponential A (t - s)) (g s)
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 500000 in
/-- The factorized and explicit forms of variation of constants agree on the interval. -/
theorem vocFactor_eq_formula {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {J : Set ℝ}
    (hJ : OrdConnected J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (g : ℝ → State n)
    (hg : ContinuousOn g J) (x₀ : State n) {t : ℝ} (ht : t ∈ J) :
    vocFactor A t₀ x₀ g t = vocFormula A t₀ x₀ g t := by
  letI : NormedAlgebra ℚ (State n →L[ℝ] State n) :=
    NormedAlgebra.restrictScalars ℚ ℝ (State n →L[ℝ] State n)
  have hEcont : Continuous (expOperator A) := by
    change Continuous (fun s : ℝ => NormedSpace.exp
      (s • (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A))
    exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hucont : ContinuousOn (fun s => expOperator A (-s) (g s)) J :=
    (hEcont.comp continuous_neg).continuousOn.clm_apply hg
  have hseg : Set.uIcc t₀ t ⊆ J := hJ.uIcc_subset ht₀ ht
  have hint : IntervalIntegrable (fun s => expOperator A (-s) (g s)) MeasureTheory.volume t₀ t := by
    apply ContinuousOn.intervalIntegrable
    exact hucont.mono hseg
  have hInitial : expOperator A t (expOperator A (-t₀) x₀) = expOperator A (t - t₀) x₀ := by
    calc
      expOperator A t (expOperator A (-t₀) x₀) = (expOperator A t * expOperator A (-t₀)) x₀ := by simp [ContinuousLinearMap.mul_apply]
      _ = expOperator A (t + -t₀) x₀ := by rw [← expOperator_add]
      _ = expOperator A (t - t₀) x₀ := by congr 2 <;> ring
  have hMapInt : expOperator A t (∫ s in t₀..t, expOperator A (-s) (g s)) =
      ∫ s in t₀..t, expOperator A t (expOperator A (-s) (g s)) := by
    symm
    exact ContinuousLinearMap.intervalIntegral_comp_comm (expOperator A t) hint
  rw [vocFactor, vocFormula]
  calc
    expOperator A t (expOperator A (-t₀) x₀ + ∫ s in t₀..t, expOperator A (-s) (g s)) =
        expOperator A t (expOperator A (-t₀) x₀) + expOperator A t (∫ s in t₀..t, expOperator A (-s) (g s)) := by rw [map_add]
    _ = expOperator A (t - t₀) x₀ + ∫ s in t₀..t, expOperator A (t - s) (g s) := by
      rw [hInitial, hMapInt]
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      calc
        expOperator A t (expOperator A (-s) (g s)) = (expOperator A t * expOperator A (-s)) (g s) := by simp [ContinuousLinearMap.mul_apply]
        _ = expOperator A (t + -s) (g s) := by rw [← expOperator_add]
        _ = expOperator A (t - s) (g s) := by congr 2 <;> ring
    _ = vocFormula A t₀ x₀ g t := by simp [vocFormula, expOperator_eq_matrix]
/-- The linear vector field with constant matrix and time-dependent forcing. -/
noncomputable def linearVectorField {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : ℝ → State n) (p : ℝ × State n) : State n :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A p.2 + g p.1
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 500000 in
/-- The factorized candidate satisfies the forced differential equation on an open interval. -/
theorem vocFactor_hasDerivWithinAt {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {J : Set ℝ}
    (hJ : OrdConnected J) {t₀ : ℝ} (ht₀ : t₀ ∈ J) (hJopen : IsOpen J)
    (g : ℝ → State n) (hg : ContinuousOn g J) (x₀ : State n) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (vocFactor A t₀ x₀ g)
      (((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A) (vocFactor A t₀ x₀ g t) + g t) J t := by
  letI : NormedAlgebra ℚ (State n →L[ℝ] State n) :=
    NormedAlgebra.restrictScalars ℚ ℝ (State n →L[ℝ] State n)
  let C : State n →L[ℝ] State n := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A
  let u : ℝ → State n := fun s => expOperator A (-s) (g s)
  let q : ℝ → State n := fun s => expOperator A (-t₀) x₀ + ∫ r in t₀..s, u r
  have hEcont : Continuous (expOperator A) := by
    change Continuous (fun s : ℝ => NormedSpace.exp (s • C))
    exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hucont : ContinuousOn u J := by
    dsimp [u]
    exact (hEcont.comp continuous_neg).continuousOn.clm_apply hg
  have hprim (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt (fun s => ∫ r in t₀..s, u r) (u t) J t := by
    letI := ftcFilter_of_ordConnected hJ t ht
    have hseg : Set.uIcc t₀ t ⊆ J := hJ.uIcc_subset ht₀ ht
    have hint : IntervalIntegrable u MeasureTheory.volume t₀ t := by
      apply ContinuousOn.intervalIntegrable
      exact hucont.mono hseg
    exact intervalIntegral.integral_hasDerivWithinAt_right (s := J) (t := J) hint
      (hucont.stronglyMeasurableAtFilter_nhdsWithin hJopen.measurableSet t) (hucont t ht)
  have hq : HasDerivWithinAt q (expOperator A (-t) (g t)) J t := by
    simpa [q, u] using (hprim t ht).const_add (expOperator A (-t₀) x₀)
  have hExp : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • C))
      (C * NormedSpace.exp (t • C)) t := hasDerivAt_exp_smul_const' C t
  have hAct := hExp.hasDerivWithinAt.clm_apply hq
  have hcancel : NormedSpace.exp (t • C) (NormedSpace.exp (-t • C) (g t)) = g t := by
    have hprod : NormedSpace.exp (t • C) * NormedSpace.exp (-t • C) = 1 := by
      simpa [expOperator, C] using expOperator_mul_neg A t
    calc
      NormedSpace.exp (t • C) (NormedSpace.exp (-t • C) (g t)) =
          (NormedSpace.exp (t • C) * NormedSpace.exp (-t • C)) (g t) := by simp [ContinuousLinearMap.mul_apply]
      _ = g t := by rw [hprod]; simp
  have hval : (C * NormedSpace.exp (t • C)) (q t) + NormedSpace.exp (t • C) (u t) =
      C (vocFactor A t₀ x₀ g t) + g t := by
    simp [vocFactor, q, u, expOperator, C, hcancel]
  have hAct' := hAct.congr_deriv hval
  have hfun : (fun s => NormedSpace.exp (s • C) (q s)) = vocFactor A t₀ x₀ g := by
    funext s
    simp [vocFactor, q, u, expOperator, C]
  rw [hfun] at hAct'
  exact hAct'
/-- The factorized candidate has the prescribed initial value. -/
theorem vocFactor_initial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t₀ : ℝ)
    (x₀ : State n) (g : ℝ → State n) : vocFactor A t₀ x₀ g t₀ = x₀ := by
  rw [vocFactor]
  simp only [intervalIntegral.integral_same, add_zero]
  calc
    expOperator A t₀ (expOperator A (-t₀) x₀) = (expOperator A t₀ * expOperator A (-t₀)) x₀ := by simp [ContinuousLinearMap.mul_apply]
    _ = x₀ := by rw [expOperator_mul_neg]; simp
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 500000 in
/-- The factorized candidate is a classical solution. -/
theorem vocFactor_classicalSolution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {J : Set ℝ}
    (hJ : OrdConnected J) (hJopen : IsOpen J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (g : ℝ → State n) (hg : ContinuousOn g J) (x₀ : State n) :
    ClassicalSolution Set.univ (linearVectorField A g) J t₀ x₀ (vocFactor A t₀ x₀ g) := by
  letI : NormedAlgebra ℚ (State n →L[ℝ] State n) :=
    NormedAlgebra.restrictScalars ℚ ℝ (State n →L[ℝ] State n)
  let C : State n →L[ℝ] State n := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A
  have hnontriv : ∃ s ∈ J, ∃ t ∈ J, s < t := by
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hJopen.mem_nhds ht₀)
    have hr : t₀ + ε / 2 ∈ Metric.ball t₀ ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      rw [show t₀ + ε / 2 - t₀ = ε / 2 by ring]
      rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith
    exact ⟨t₀, ht₀, t₀ + ε / 2, hball hr, by linarith⟩
  have hderiv (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt (vocFactor A t₀ x₀ g)
        (C (vocFactor A t₀ x₀ g t) + g t) J t := by
    simpa [C] using vocFactor_hasDerivWithinAt A hJ ht₀ hJopen g hg x₀ ht
  have hxcont : ContinuousOn (vocFactor A t₀ x₀ g) J := fun t ht => (hderiv t ht).continuousWithinAt
  have hFcont : ContinuousOn (fun t => C (vocFactor A t₀ x₀ g t) + g t) J := by
    exact continuousOn_const.clm_apply hxcont |>.add hg
  have hC1 : ContDiffOn ℝ 1 (vocFactor A t₀ x₀ g) J := by
    rw [contDiffOn_one_iff_derivWithin hJopen.uniqueDiffOn]
    refine ⟨fun t ht => (hderiv t ht).differentiableWithinAt, ?_⟩
    have hderiv_eq : ∀ t ∈ J, derivWithin (vocFactor A t₀ x₀ g) J t = C (vocFactor A t₀ x₀ g t) + g t := by
      intro t ht
      exact (hderiv t ht).derivWithin (hJopen.uniqueDiffOn.uniqueDiffWithinAt ht)
    exact hFcont.congr hderiv_eq
  refine ⟨hJ, hnontriv, ht₀, vocFactor_initial A t₀ x₀ g, ?_, hC1, ?_⟩
  · intro t ht
    trivial
  · intro t ht
    simpa [linearVectorField, C] using hderiv t ht
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 500000 in
/-- Linear-system classical solutions are unique on an open interval. -/
theorem classicalSolution_unique_on_open_interval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {J : Set ℝ} (hJ : OrdConnected J) (hJopen : IsOpen J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (g : ℝ → State n) {x₀ : State n} {x y : ℝ → State n}
    (hx : ClassicalSolution Set.univ (linearVectorField A g) J t₀ x₀ x)
    (hy : ClassicalSolution Set.univ (linearVectorField A g) J t₀ x₀ y) :
    ∀ t ∈ J, x t = y t := by
  classical
  let C : State n →L[ℝ] State n := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A
  have hLip : LocallyLipschitzInState Set.univ (linearVectorField A g) := by
    intro s z hz
    refine ⟨1, 1, ‖C‖, by norm_num, by norm_num, norm_nonneg _, ?_, ?_⟩
    · intro p hp
      trivial
    · intro t u v htu htv
      calc
        ‖linearVectorField A g (t, u) - linearVectorField A g (t, v)‖ = ‖C (u - v)‖ := by simp [linearVectorField, C, map_sub]
        _ ≤ ‖C‖ * ‖u - v‖ := C.le_opNorm (u - v)
  rcases hx with ⟨hxOrd, hxNontriv, hxT₀, hxInit, hxGraph, hxC1, hxDeriv⟩
  rcases hy with ⟨hyOrd, hyNontriv, hyT₀, hyInit, hyGraph, hyC1, hyDeriv⟩
  have hballL (c ε : ℝ) (hε : 0 < ε) : c - ε / 2 ∈ Metric.ball c ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    rw [show c - ε / 2 - c = -ε / 2 by ring]
    rw [Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hballR (c ε : ℝ) (hε : 0 < ε) : c + ε / 2 ∈ Metric.ball c ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    rw [show c + ε / 2 - c = ε / 2 by ring]
    rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  intro t ht
  have restrictSolution {a b : ℝ} (z : ℝ → State n)
      (hz : ClassicalSolution Set.univ (linearVectorField A g) J t₀ x₀ z)
      (hsub : Set.Ioo a b ⊆ J) (ht₀I : t₀ ∈ Set.Ioo a b) (htI : t ∈ Set.Ioo a b)
      (horder : t₀ < t ∨ t < t₀) : ClassicalSolution Set.univ (linearVectorField A g)
        (Set.Ioo a b) t₀ x₀ z := by
    rcases hz with ⟨_, _, _, hzInit, hzGraph, hzC1, hzDeriv⟩
    refine ⟨ordConnected_Ioo, ?_, ht₀I, hzInit, ?_, hzC1.mono hsub, ?_⟩
    · rcases horder with h | h
      · exact ⟨t₀, ht₀I, t, htI, h⟩
      · exact ⟨t, htI, t₀, ht₀I, h⟩
    · intro s hs
      trivial
    · intro s hs
      exact (hzDeriv s (hsub hs)).mono hsub
  by_cases ht₀eq : t = t₀
  · rw [ht₀eq, hxInit, hyInit]
  · have htNe : t ≠ t₀ := ht₀eq
    obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.mem_nhds_iff.mp (hJopen.mem_nhds ht₀)
    obtain ⟨εt, hεt, hballt⟩ := Metric.mem_nhds_iff.mp (hJopen.mem_nhds ht)
    by_cases hlt : t₀ < t
    · let a := t₀ - ε₀ / 2
      let b := t + εt / 2
      have ha : a ∈ J := hball₀ (hballL t₀ ε₀ hε₀)
      have hb : b ∈ J := hballt (hballR t εt hεt)
      have hsub : Set.Ioo a b ⊆ J := by
        intro s hs
        exact hJ.out ha hb ⟨hs.1.le, hs.2.le⟩
      have ht₀I : t₀ ∈ Set.Ioo a b := by constructor <;> dsimp [a, b] <;> linarith
      have htI : t ∈ Set.Ioo a b := by constructor <;> dsimp [a, b] <;> linarith
      have hxI := restrictSolution x (⟨hxOrd, hxNontriv, hxT₀, hxInit, hxGraph, hxC1, hxDeriv⟩) hsub ht₀I htI (Or.inl hlt)
      have hyI := restrictSolution y (⟨hyOrd, hyNontriv, hyT₀, hyInit, hyGraph, hyC1, hyDeriv⟩) hsub ht₀I htI (Or.inl hlt)
      exact (classicalSolution_unique_on_Ioo ht₀I hLip hxI hyI) t htI
    · have hgt : t < t₀ := lt_of_le_of_ne (le_of_not_gt hlt) htNe
      let a := t - εt / 2
      let b := t₀ + ε₀ / 2
      have ha : a ∈ J := hballt (hballL t εt hεt)
      have hb : b ∈ J := hball₀ (hballR t₀ ε₀ hε₀)
      have hsub : Set.Ioo a b ⊆ J := by
        intro s hs
        exact hJ.out ha hb ⟨hs.1.le, hs.2.le⟩
      have htI : t ∈ Set.Ioo a b := by constructor <;> dsimp [a, b] <;> linarith
      have ht₀I : t₀ ∈ Set.Ioo a b := by constructor <;> dsimp [a, b] <;> linarith
      have hxI := restrictSolution x (⟨hxOrd, hxNontriv, hxT₀, hxInit, hxGraph, hxC1, hxDeriv⟩) hsub ht₀I htI (Or.inr hgt)
      have hyI := restrictSolution y (⟨hyOrd, hyNontriv, hyT₀, hyInit, hyGraph, hyC1, hyDeriv⟩) hsub ht₀I htI (Or.inr hgt)
      exact (classicalSolution_unique_on_Ioo ht₀I hLip hxI hyI) t htI
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 500000 in
/-- On an open interval, the variation-of-constants formula is the unique classical solution of
the linear system `x' = A x + g(t)` with initial state `x₀` at `t₀`. -/
@[book_ref "de-ode-thm-voc"]
theorem variation_of_constants_linear_system {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {J : Set ℝ}
    (hJ : OrdConnected J) (hJopen : IsOpen J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (g : ℝ → State n) (hg : ContinuousOn g J) (x₀ : State n) :
    ClassicalSolution Set.univ (linearVectorField A g) J t₀ x₀ (vocFormula A t₀ x₀ g) ∧
      ∀ x, ClassicalSolution Set.univ (linearVectorField A g) J t₀ x₀ x →
        ∀ t ∈ J, x t = vocFormula A t₀ x₀ g t := by
  let factor := vocFactor A t₀ x₀ g
  let formula := vocFormula A t₀ x₀ g
  have hfactor : ClassicalSolution Set.univ (linearVectorField A g) J t₀ x₀ factor := by
    simpa [factor] using vocFactor_classicalSolution A hJ hJopen ht₀ g hg x₀
  have hfactorEq : ∀ t ∈ J, factor t = formula t := by
    intro t ht
    exact vocFactor_eq_formula A hJ ht₀ g hg x₀ ht
  have hformula : ClassicalSolution Set.univ (linearVectorField A g) J t₀ x₀ formula := by
    rcases hfactor with ⟨hOrd, hNontriv, hT₀, hInit, hGraph, hC1, hDeriv⟩
    have hformulaInit : formula t₀ = x₀ := by
      calc
        formula t₀ = factor t₀ := (hfactorEq t₀ ht₀).symm
        _ = x₀ := hInit
    have hformulaC1 : ContDiffOn ℝ 1 formula J :=
      hC1.congr (fun t ht => (hfactorEq t ht).symm)
    refine ⟨hOrd, hNontriv, hT₀, hformulaInit, ?_, hformulaC1, ?_⟩
    · intro t ht
      trivial
    · intro t ht
      have hderivFormula := (hDeriv t ht).congr_of_mem
        (fun s hs => (hfactorEq s hs).symm) ht
      simpa [linearVectorField, hfactorEq t ht] using hderivFormula
  refine ⟨hformula, ?_⟩
  intro x hx t ht
  have huniq := classicalSolution_unique_on_open_interval A hJ hJopen ht₀ g hx hfactor
  calc
    x t = factor t := huniq t ht
    _ = formula t := hfactorEq t ht

/-- Quantitative dependence of classical ODE solutions on their initial values. -/
@[book_ref "de-ode-cor-dependence"]
theorem quantitative_continuous_dependence {n : ℕ}
    {D S : Set (ℝ × State n)} {f : ℝ × State n → State n}
    {t₀ T : ℝ} {L : NNReal} {a b : State n} {x y : ℝ → State n}
    (hT : 0 ≤ T) (hf : ContinuousOn f D) (hSD : S ⊆ D)
    (hLip : ∀ t, LipschitzOnWith L (fun z => f (t, z)) {z | (t, z) ∈ S})
    (hxS : ∀ t ∈ Set.Icc (t₀ - T) (t₀ + T), (t, x t) ∈ S)
    (hyS : ∀ t ∈ Set.Icc (t₀ - T) (t₀ + T), (t, y t) ∈ S)
    (hxsol : ClassicalSolution D f (Set.Icc (t₀ - T) (t₀ + T)) t₀ a x)
    (hysol : ClassicalSolution D f (Set.Icc (t₀ - T) (t₀ + T)) t₀ b y) :
    (∀ t ∈ Set.Icc (t₀ - T) (t₀ + T),
      ‖x t - y t‖ ≤ Real.exp ((L : ℝ) * |t - t₀|) * ‖a - b‖) ∧
    dist (⟨fun t : Set.Icc (t₀ - T) (t₀ + T) => x t,
      (continuousOn_iff_continuous_domRestrict.mp hxsol.2.2.2.2.2.1.continuousOn)⟩ :
        ContinuousMap (Set.Icc (t₀ - T) (t₀ + T)) (State n))
      ⟨fun t : Set.Icc (t₀ - T) (t₀ + T) => y t,
        (continuousOn_iff_continuous_domRestrict.mp hysol.2.2.2.2.2.1.continuousOn)⟩
      ≤ Real.exp ((L : ℝ) * T) * ‖a - b‖ ∧
    (a = b → ∀ t ∈ Set.Icc (t₀ - T) (t₀ + T), x t = y t) := by
  let I := Set.Icc (t₀ - T) (t₀ + T)
  let vf : ℝ → State n → State n := fun t z => f (t, z)
  let sf : ℝ → Set (State n) := fun t => {z | (t, z) ∈ S}
  let rmap : ℝ → ℝ := fun t => 2 * t₀ - t
  let xrev : ℝ → State n := fun t => x (rmap t)
  let yrev : ℝ → State n := fun t => y (rmap t)
  let vrev : ℝ → State n → State n := fun t z => -f (rmap t, z)
  let srev : ℝ → Set (State n) := fun t => {z | (rmap t, z) ∈ S}
  have ht₀I : t₀ ∈ I := by
    dsimp [I]
    constructor <;> linarith
  rcases hxsol with ⟨_, _, _, hxa, _, hxC1, hxderiv⟩
  rcases hysol with ⟨_, _, _, hyb, _, hyC1, hyderiv⟩
  have hxcont : ContinuousOn x I := hxC1.continuousOn
  have hycont : ContinuousOn y I := hyC1.continuousOn
  have hxFwd : ContinuousOn x (Set.Icc t₀ (t₀ + T)) :=
    hxcont.mono (by intro t ht; dsimp [I] at ht ⊢; exact ⟨by linarith [ht.1, hT], ht.2⟩)
  have hyFwd : ContinuousOn y (Set.Icc t₀ (t₀ + T)) :=
    hycont.mono (by intro t ht; dsimp [I] at ht ⊢; exact ⟨by linarith [ht.1, hT], ht.2⟩)
  have hLipFwd : ∀ t ∈ Set.Ico t₀ (t₀ + T),
      LipschitzOnWith L (vf t) (sf t) := by
    intro t ht
    simpa [vf, sf] using hLip t
  have hxMemFwd : ∀ t ∈ Set.Ico t₀ (t₀ + T), x t ∈ sf t := by
    intro t ht
    apply hxS t
    exact ⟨by linarith [ht.1, hT], ht.2.le⟩
  have hyMemFwd : ∀ t ∈ Set.Ico t₀ (t₀ + T), y t ∈ sf t := by
    intro t ht
    apply hyS t
    exact ⟨by linarith [ht.1, hT], ht.2.le⟩
  have hxDerivFwd : ∀ t ∈ Set.Ico t₀ (t₀ + T),
      HasDerivWithinAt x (vf t (x t)) (Set.Ici t) t := by
    intro t ht
    have htI : t ∈ I := by dsimp [I]; exact ⟨by linarith [ht.1, hT], ht.2.le⟩
    have hlocal : I ∈ 𝓝[Set.Ici t] t := by
      exact Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (by
        intro s hs
        dsimp [I]
        exact ⟨by linarith [ht.1, hT, hs.1], hs.2⟩)
    simpa [vf] using (hxderiv t htI).mono_of_mem_nhdsWithin hlocal
  have hyDerivFwd : ∀ t ∈ Set.Ico t₀ (t₀ + T),
      HasDerivWithinAt y (vf t (y t)) (Set.Ici t) t := by
    intro t ht
    have htI : t ∈ I := by dsimp [I]; exact ⟨by linarith [ht.1, hT], ht.2.le⟩
    have hlocal : I ∈ 𝓝[Set.Ici t] t := by
      exact Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (by
        intro s hs
        dsimp [I]
        exact ⟨by linarith [ht.1, hT, hs.1], hs.2⟩)
    simpa [vf] using (hyderiv t htI).mono_of_mem_nhdsWithin hlocal
  have hxInitDist : dist (x t₀) (y t₀) = ‖a - b‖ := by
    rw [hxa, hyb, dist_eq_norm]
  have hforward := dist_le_of_trajectories_ODE_of_mem
    (v := vf) (s := sf) (K := L) (f := x) (g := y)
    (a := t₀) (b := t₀ + T) (δ := ‖a - b‖)
    hLipFwd hxFwd hxDerivFwd hxMemFwd hyFwd hyDerivFwd hyMemFwd hxInitDist.le
  have hrevRange : MapsTo rmap (Set.Icc t₀ (t₀ + T)) I := by
    intro t ht
    dsimp [I, rmap]
    constructor <;> linarith [ht.1, ht.2, hT]
  have hrmapCont : ContinuousOn rmap (Set.Icc t₀ (t₀ + T)) := by fun_prop
  have hxrevCont : ContinuousOn xrev (Set.Icc t₀ (t₀ + T)) := by
    exact hxcont.comp hrmapCont hrevRange
  have hyrevCont : ContinuousOn yrev (Set.Icc t₀ (t₀ + T)) := by
    exact hycont.comp hrmapCont hrevRange
  have hLipRev : ∀ t ∈ Set.Ico t₀ (t₀ + T),
      LipschitzOnWith L (vrev t) (srev t) := by
    intro t ht
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have h := (hLip (rmap t)).dist_le_mul u hu v hv
    calc
      dist (vrev t u) (vrev t v) = ‖f (rmap t, u) - f (rmap t, v)‖ := by
        rw [dist_eq_norm]
        dsimp [vrev]
        rw [show -f (rmap t, u) - -f (rmap t, v) = -(f (rmap t, u) - f (rmap t, v)) by abel, norm_neg]
      _ ≤ (L : ℝ) * dist u v := by simpa [dist_eq_norm] using h
  have hxMemRev : ∀ t ∈ Set.Ico t₀ (t₀ + T), xrev t ∈ srev t := by
    intro t ht
    simpa [xrev, srev] using hxS (rmap t) (hrevRange ⟨ht.1, ht.2.le⟩)
  have hyMemRev : ∀ t ∈ Set.Ico t₀ (t₀ + T), yrev t ∈ srev t := by
    intro t ht
    simpa [yrev, srev] using hyS (rmap t) (hrevRange ⟨ht.1, ht.2.le⟩)
  have hxDerivRev : ∀ t ∈ Set.Ico t₀ (t₀ + T),
      HasDerivWithinAt xrev (vrev t (xrev t)) (Set.Ici t) t := by
    intro t ht
    have hr : rmap t ∈ Set.Ioo (t₀ - T) (t₀ + T) := by
      dsimp [rmap]
      constructor <;> linarith [ht.1, ht.2, hT]
    have hrI : rmap t ∈ I := by dsimp [I]; exact ⟨hr.1.le, hr.2.le⟩
    have houter : HasDerivAt x (f (rmap t, x (rmap t))) (rmap t) :=
      (hxderiv (rmap t) hrI).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    have hAt : HasDerivAt xrev (vrev t (xrev t)) t := by
      simpa [xrev, vrev, rmap] using (houter.comp_const_sub (2 * t₀) t)
    exact hAt.hasDerivWithinAt
  have hyDerivRev : ∀ t ∈ Set.Ico t₀ (t₀ + T),
      HasDerivWithinAt yrev (vrev t (yrev t)) (Set.Ici t) t := by
    intro t ht
    have hr : rmap t ∈ Set.Ioo (t₀ - T) (t₀ + T) := by
      dsimp [rmap]
      constructor <;> linarith [ht.1, ht.2, hT]
    have hrI : rmap t ∈ I := by dsimp [I]; exact ⟨hr.1.le, hr.2.le⟩
    have houter : HasDerivAt y (f (rmap t, y (rmap t))) (rmap t) :=
      (hyderiv (rmap t) hrI).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
    have hAt : HasDerivAt yrev (vrev t (yrev t)) t := by
      simpa [yrev, vrev, rmap] using (houter.comp_const_sub (2 * t₀) t)
    exact hAt.hasDerivWithinAt
  have hxRev0 : xrev t₀ = a := by
    dsimp [xrev, rmap]
    rw [show 2 * t₀ - t₀ = t₀ by ring, hxa]
  have hyRev0 : yrev t₀ = b := by
    dsimp [yrev, rmap]
    rw [show 2 * t₀ - t₀ = t₀ by ring, hyb]
  have hrevInitial : dist (xrev t₀) (yrev t₀) ≤ ‖a - b‖ := by
    rw [hxRev0, hyRev0]
    have hinit : dist a b = ‖a - b‖ := by simpa [hxa, hyb] using hxInitDist
    exact hinit.le
  have hreverse := dist_le_of_trajectories_ODE_of_mem
    (v := vrev) (s := srev) (K := L) (f := xrev) (g := yrev)
    (a := t₀) (b := t₀ + T) (δ := ‖a - b‖)
    hLipRev hxrevCont hxDerivRev hxMemRev hyrevCont hyDerivRev hyMemRev hrevInitial
  have hpoint : ∀ t ∈ I, ‖x t - y t‖ ≤ Real.exp ((L : ℝ) * |t - t₀|) * ‖a - b‖ := by
    intro t ht
    by_cases hforwardTime : t₀ ≤ t
    · have htFwd : t ∈ Set.Icc t₀ (t₀ + T) := ⟨hforwardTime, by dsimp [I] at ht; exact ht.2⟩
      have h := hforward t htFwd
      have habs : |t - t₀| = t - t₀ := abs_of_nonneg (sub_nonneg.mpr hforwardTime)
      simpa [dist_eq_norm, habs, mul_comm] using h
    · let τ := rmap t
      have hτ : τ ∈ Set.Icc t₀ (t₀ + T) := by
        dsimp [τ, rmap]
        dsimp [I] at ht
        constructor <;> linarith [ht.1, ht.2, hT]
      have h := hreverse τ hτ
      have habs : τ - t₀ = |t - t₀| := by
        dsimp [τ, rmap]
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hforwardTime)))]
        ring
      have hxRevτ : xrev τ = x t := by
        dsimp [τ, xrev, rmap]
        congr 1
        ring
      have hyRevτ : yrev τ = y t := by
        dsimp [τ, yrev, rmap]
        congr 1
        ring
      rw [hxRevτ, hyRevτ] at h
      simpa [dist_eq_norm, habs, mul_comm] using h
  haveI : Nonempty I := ⟨t₀, ht₀I⟩
  have hsup : dist
      (⟨fun t : I => x t, continuousOn_iff_continuous_domRestrict.mp hxcont⟩ : ContinuousMap I (State n))
      ⟨fun t : I => y t, continuousOn_iff_continuous_domRestrict.mp hycont⟩
      ≤ Real.exp ((L : ℝ) * T) * ‖a - b‖ := by
    rw [ContinuousMap.dist_le_iff_of_nonempty]
    intro t
    have hAbs : |(t : ℝ) - t₀| ≤ T := by
      rw [abs_le]
      constructor <;> dsimp [I] at t
      · linarith [t.2.1]
      · linarith [t.2.2]
    have hExp : Real.exp ((L : ℝ) * |(t : ℝ) - t₀|) ≤ Real.exp ((L : ℝ) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hAbs (show 0 ≤ (L : ℝ) from L.2))
    calc
      dist (x t) (y t) = ‖x t - y t‖ := by rw [dist_eq_norm]
      _ ≤ Real.exp ((L : ℝ) * |(t : ℝ) - t₀|) * ‖a - b‖ := hpoint t t.2
      _ ≤ Real.exp ((L : ℝ) * T) * ‖a - b‖ :=
        mul_le_mul_of_nonneg_right hExp (norm_nonneg _)
  refine ⟨hpoint, hsup, ?_⟩
  intro hab t ht
  have hz : ‖x t - y t‖ = 0 := by
    apply le_antisymm
    · simpa [hab] using hpoint t ht
    · exact norm_nonneg _
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- Picard--Lindelöf on a compact interval: the unique fixed point is a classical solution,
is unique among classical solutions whose graphs stay in the controlled state ball, and is the
uniform limit of its Picard iterates. -/
@[book_ref "de-ode-picard-lindelof"]
theorem picard_lindelof_picard_iterates {n : ℕ} {f : ℝ → State n → State n}
    {tmin tmax : ℝ} {t₀ : Set.Icc tmin tmax} {x₀ : State n}
    {a M K : NNReal}
    (hPL : IsPicardLindelof f t₀ x₀ a 0 M K)
    (ht₀left : tmin < t₀.1) (ht₀right : t₀.1 < tmax) :
    ∃! α : ODE.FunSpace t₀ x₀ 0 M,
      Function.IsFixedPt (ODE.FunSpace.next hPL (by simp : x₀ ∈ Metric.closedBall x₀ 0)) α ∧
      Tendsto (fun k : ℕ =>
        (ODE.FunSpace.next hPL (by simp : x₀ ∈ Metric.closedBall x₀ 0))^[k]
          (default : ODE.FunSpace t₀ x₀ 0 M)) atTop (𝓝 α) ∧
      ClassicalSolution (Set.Icc tmin tmax ×ˢ Metric.closedBall x₀ a)
        (fun p : ℝ × State n => f p.1 p.2) (Set.Icc tmin tmax) t₀.1 x₀ α.compProj ∧
      (∀ y, ClassicalSolution (Set.Icc tmin tmax ×ˢ Metric.closedBall x₀ a)
        (fun p : ℝ × State n => f p.1 p.2) (Set.Icc tmin tmax) t₀.1 x₀ y →
        ∀ t ∈ Set.Icc tmin tmax, y t = α.compProj t) := by
  let hx : x₀ ∈ Metric.closedBall x₀ (0 : NNReal) := by simp
  let T := ODE.FunSpace.next hPL hx
  let start : ODE.FunSpace t₀ x₀ 0 M := default
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hPL hx
  have hiterFixed {z : ODE.FunSpace t₀ x₀ 0 M} (hz : Function.IsFixedPt T z) :
      ∀ k : ℕ, T^[k] z = z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hz]
  obtain ⟨m, C, hcontract⟩ := ODE.FunSpace.exists_contractingWith_iterate_next hPL
  have hunique (β : ODE.FunSpace t₀ x₀ 0 M) (hβ : Function.IsFixedPt T β) : β = α := by
    have hcon := hcontract x₀ hx
    exact hcon.fixedPoint_unique' (hiterFixed hβ m) (hiterFixed hα m)
  let q : ℝ := (K : ℝ) * max (tmax - t₀.1) (t₀.1 - tmin)
  have hq : 0 ≤ q := by
    dsimp [q]
    exact mul_nonneg (NNReal.coe_nonneg K)
      (le_max_of_le_left (sub_nonneg_of_le t₀.2.2))
  have hdist (k : ℕ) :
      dist (T^[k] start) α ≤ q ^ k / (Nat.factorial k : ℝ) * dist start α := by
    have h := ODE.FunSpace.dist_iterate_next_iterate_next_le hPL hx start α k
    rw [hiterFixed hα k] at h
    simpa [T, q] using h
  have hfactor : Tendsto (fun k : ℕ => q ^ k / (Nat.factorial k : ℝ) * dist start α) atTop (𝓝 0) := by
    simpa [mul_comm] using
      (FloorSemiring.tendsto_pow_div_factorial_atTop q).const_mul (dist start α)
  have hTendsto : Tendsto (fun k : ℕ => T^[k] start) atTop (𝓝 α) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hfactor.eventually (Metric.ball_mem_nhds 0 hε)] with k hk
    have hnonneg : 0 ≤ q ^ k / (Nat.factorial k : ℝ) * dist start α := by positivity
    have hk' : q ^ k / (Nat.factorial k : ℝ) * dist start α < ε := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg hnonneg, abs_of_nonneg hq] using hk
    exact (hdist k).trans_lt hk'
  let I : Set ℝ := Set.Icc tmin tmax
  let D : Set (ℝ × State n) := I ×ˢ Metric.closedBall x₀ a
  let vf : ℝ × State n → State n := fun p => f p.1 p.2
  have hI : OrdConnected I := by
    simpa [I] using (ordConnected_Icc : OrdConnected (Set.Icc tmin tmax))
  have hI_nontrivial : ∃ s ∈ I, ∃ t ∈ I, s < t := by
    refine ⟨tmin, ?_, tmax, ?_, ?_⟩
    · exact ⟨le_rfl, (ht₀left.trans ht₀right).le⟩
    · exact ⟨(ht₀left.trans ht₀right).le, le_rfl⟩
    · exact ht₀left.trans ht₀right
  have hcont : ContinuousOn vf D := by
    change ContinuousOn (Function.uncurry f)
      (Set.Icc tmin tmax ×ˢ Metric.closedBall x₀ a)
    exact hPL.continuousOn_uncurry
  have hgraph (t : ℝ) (ht : t ∈ I) : (t, α.compProj t) ∈ D := by
    exact ⟨ht, α.compProj_mem_closedBall hPL.mul_max_le⟩
  have hfixed' := (ODE.FunSpace.isFixedPt_next_iff hPL hx).mp hα
  have hintegral (t : Set.Icc tmin tmax) :
      α.compProj t = x₀ + ∫ s in (t₀ : ℝ)..(t : ℝ), f s (α.compProj s) := by
    calc
      α.compProj t = α t := ODE.FunSpace.compProj_val
      _ = x₀ + ∫ s in (t₀ : ℝ)..(t : ℝ), f s (α.compProj s) := by
        simpa only [ODE.picard_apply] using hfixed' t
  have hClassical : ClassicalSolution D vf I t₀.1 x₀ α.compProj := by
    apply (classicalSolution_iff_integral_equation
      (D := D) (f := vf) (I := I) (t₀ := t₀.1) (x₀ := x₀) (x := α.compProj)
      hI hI_nontrivial t₀.2 hcont hgraph).2
    refine ⟨α.continuous_compProj.continuousOn, ?_⟩
    intro t ht
    simpa [vf, I] using hintegral ⟨t, ht⟩
  have hClassicalUnique : ∀ y, ClassicalSolution D vf I t₀.1 x₀ y →
      ∀ t ∈ I, y t = α.compProj t := by
    intro y hy
    rcases hClassical with ⟨_, _, _, hα₀, hαD, hαC1, hαderiv⟩
    rcases hy with ⟨_, _, _, hy₀, hyD, hyC1, hyderiv⟩
    have hLip : ∀ t ∈ Set.Ioo tmin tmax,
        LipschitzOnWith K (fun z => f t z) (Metric.closedBall x₀ a) := by
      intro t ht
      exact hPL.lipschitzOnWith t ⟨ht.1.le, ht.2.le⟩
    have hUnique := ODE_solution_unique_of_mem_Icc
      (a := tmin) (b := tmax) (t₀ := t₀.1) (v := f)
      (s := fun _ => Metric.closedBall x₀ a) hLip ⟨ht₀left, ht₀right⟩
      hαC1.continuousOn
      (by
        intro t ht
        exact (hαderiv t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (by
        intro t ht
        exact (hαD t ⟨ht.1.le, ht.2.le⟩).2)
      hyC1.continuousOn
      (by
        intro t ht
        exact (hyderiv t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (by
        intro t ht
        exact (hyD t ⟨ht.1.le, ht.2.le⟩).2)
      (by rw [hα₀, hy₀])
    intro t ht
    exact (hUnique ht).symm
  refine ⟨α, ⟨hα, ?_, hClassical, hClassicalUnique⟩, ?_⟩
  · simpa [T, hx, start] using hTendsto
  · intro β hβ
    exact hunique β hβ.1

end DifferentialEquations.OrdinaryDifferentialEquations

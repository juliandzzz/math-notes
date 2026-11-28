module

public import Mathlib
public meta import WebMeta
public import RealAnalysis.FunctionalAnalysis



@[expose] public section

namespace RealAnalysis.LpSpaces

open Filter Topology

universe u v

section WeakTopologies

variable (𝕜 : Type u) [RCLike 𝕜]
variable (E : Type (max u v)) [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The weak topology `σ(E, E*)` on the underlying normed space. -/
@[book_ref "co4-xd-def-weak-topologies", instance_reducible]
noncomputable def weakTopology : TopologicalSpace E :=
  TopologicalSpace.induced (toWeakSpace 𝕜 E)
    (inferInstance : TopologicalSpace (WeakSpace 𝕜 E))

/-- The weak-* topology `σ(E*, E)` on the continuous dual. -/
@[book_ref "co4-xd-def-weak-topologies", instance_reducible]
noncomputable def weakStarTopology : TopologicalSpace (StrongDual 𝕜 E) :=
  TopologicalSpace.induced (StrongDual.toWeakDual (𝕜 := 𝕜) (E := E))
    (inferInstance : TopologicalSpace (WeakDual 𝕜 E))

/-- The identity map from the norm topology to the weak topology is continuous. -/
@[book_ref "co4-xd-def-weak-topologies"]
theorem norm_to_weak_continuous : Continuous (toWeakSpaceCLM 𝕜 E) :=
  (toWeakSpaceCLM 𝕜 E).continuous

/-- The identity map from the dual norm topology to the weak-* topology is continuous. -/
@[book_ref "co4-xd-def-weak-topologies"]
theorem norm_dual_to_weakStar_continuous :
    Continuous (NormedSpace.Dual.continuousLinearMapToWeakDual (𝕜 := 𝕜) (E := E)) :=
  (NormedSpace.Dual.continuousLinearMapToWeakDual (𝕜 := 𝕜) (E := E)).continuous

/-- The identity from the weak topology on the dual to its weak-* topology. -/
noncomputable def weakToWeakStar (f : WeakSpace 𝕜 (StrongDual 𝕜 E)) : WeakDual 𝕜 E :=
  StrongDual.toWeakDual ((toWeakSpace 𝕜 (StrongDual 𝕜 E)).symm f)

/-- The weak-* topology on the dual is coarser than its weak topology. -/
@[book_ref "co4-xd-def-weak-topologies"]
theorem weakStar_coarser_than_weak_on_dual : Continuous (weakToWeakStar (𝕜 := 𝕜) (E := E)) := by
  apply WeakDual.continuous_of_continuous_eval
  intro x
  change Continuous fun f : WeakSpace 𝕜 (StrongDual 𝕜 E) =>
    (topDualPairing 𝕜 (StrongDual 𝕜 E)).flip f
      (NormedSpace.inclusionInDoubleDual 𝕜 E x)
  exact WeakBilin.eval_continuous
    (B := (topDualPairing 𝕜 (StrongDual 𝕜 E)).flip)
    (NormedSpace.inclusionInDoubleDual 𝕜 E x)

/-- Weak convergence is exactly pointwise convergence under every continuous linear functional. -/
@[book_ref "co4-xd-prop-weak-convergence"]
theorem weak_convergence_iff (x : ℕ → WeakSpace 𝕜 E) (y : WeakSpace 𝕜 E) :
    Tendsto x atTop (𝓝 y) ↔ ∀ f : E →L[𝕜] 𝕜,
      Tendsto (fun n => (topDualPairing 𝕜 E).flip (x n) f) atTop
        (𝓝 ((topDualPairing 𝕜 E).flip y f)) := by
  have hB : Function.Injective ((topDualPairing 𝕜 E).flip) := by
    change Function.Injective (ContinuousLinearMap.coeLM 𝕜).flip
    exact (separatingDual_iff_injective (R := 𝕜) (V := E)).mp
      (inferInstance : SeparatingDual 𝕜 E)
  exact WeakBilin.tendsto_iff_forall_eval_tendsto
    (B := (topDualPairing 𝕜 E).flip) hB (l := atTop) (f := x) (x := y)

/-- Weak-* convergence is exactly pointwise convergence on the original space. -/
@[book_ref "co4-xd-prop-weak-convergence"]
theorem weakStar_convergence_iff (f : ℕ → WeakDual 𝕜 E) (g : WeakDual 𝕜 E) :
    Tendsto f atTop (𝓝 g) ↔ ∀ x : E,
      Tendsto (fun n => topDualPairing 𝕜 E (f n) x) atTop
        (𝓝 (topDualPairing 𝕜 E g x)) :=
  tendsto_iff_forall_eval_tendsto_topDualPairing
    (𝕜 := 𝕜) (E := E) (l := atTop) (f := f) (x := g)

/-- The Banach--Alaoglu theorem: the closed unit ball of the continuous dual is compact
in the weak-* topology. -/
@[book_ref "co4-xd-thm-banach-alaoglu"]
theorem banach_alaoglu :
    IsCompact ((WeakDual.toStrongDual (𝕜 := 𝕜) (E := E)) ⁻¹'
      Metric.closedBall (0 : StrongDual 𝕜 E) 1) := by
  simpa using (WeakDual.isCompact_closedBall (𝕜 := 𝕜) (E := E)
    (0 : StrongDual 𝕜 E) (1 : ℝ))

/-- The norm is lower semicontinuous for the weak topology. -/
@[book_ref "co4-xd-prop-norm-lsc"]
theorem weak_norm_lowerSemicontinuous :
    LowerSemicontinuous (fun x : WeakSpace 𝕜 E => ‖(toWeakSpace 𝕜 E).symm x‖) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro a
  change IsOpen {x : WeakSpace 𝕜 E | a < ‖(toWeakSpace 𝕜 E).symm x‖}
  by_cases ha : 0 ≤ a
  · have hset : {x : WeakSpace 𝕜 E | a < ‖(toWeakSpace 𝕜 E).symm x‖} =
        ⋃ f : {f : StrongDual 𝕜 E // ‖f‖ = 1},
          {x : WeakSpace 𝕜 E | a < ‖(topDualPairing 𝕜 E).flip x f‖} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hx
        have hx0 : (toWeakSpace 𝕜 E).symm x ≠ 0 := by
          intro hzero
          rw [hzero] at hx
          have hneg : a < 0 := by simpa using hx
          exact (not_lt_of_ge ha) hneg
        obtain ⟨f, hfn, hfx⟩ :=
          RealAnalysis.FunctionalAnalysis.exists_norming_functional
            (𝕜 := 𝕜) (E := E) ((toWeakSpace 𝕜 E).symm x) hx0
        refine ⟨⟨f, hfn⟩, ?_⟩
        change a < ‖f ((toWeakSpace 𝕜 E).symm x)‖
        simpa [hfx] using hx
      · rintro ⟨⟨f, hfn⟩, hx⟩
        change a < ‖f ((toWeakSpace 𝕜 E).symm x)‖ at hx
        apply hx.trans_le
        calc
          ‖f ((toWeakSpace 𝕜 E).symm x)‖ ≤ ‖f‖ * ‖(toWeakSpace 𝕜 E).symm x‖ :=
            f.le_opNorm ((toWeakSpace 𝕜 E).symm x)
          _ = ‖(toWeakSpace 𝕜 E).symm x‖ := by rw [hfn]; simp
    rw [hset]
    refine isOpen_iUnion fun f => ?_
    exact isOpen_lt continuous_const <|
      continuous_norm.comp (WeakBilin.eval_continuous (B := (topDualPairing 𝕜 E).flip) f.1)
  · have ha' : a < 0 := lt_of_not_ge ha
    have hset : {x : WeakSpace 𝕜 E | a < ‖(toWeakSpace 𝕜 E).symm x‖} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ha'.trans_le (norm_nonneg ((toWeakSpace 𝕜 E).symm x))
    rw [hset]
    exact isOpen_univ

/-- The norm inequality for every weakly convergent sequence, with the liminf in `ℝ≥0∞`. -/
@[book_ref "co4-xd-prop-norm-lsc"]
theorem weak_norm_le_liminf (x : ℕ → WeakSpace 𝕜 E) (y : WeakSpace 𝕜 E)
    (hxy : Tendsto x atTop (𝓝 y)) :
    ENNReal.ofReal ‖(toWeakSpace 𝕜 E).symm y‖ ≤
      Filter.liminf (fun n => ENNReal.ofReal ‖(toWeakSpace 𝕜 E).symm (x n)‖) atTop := by
  rw [Filter.le_liminf_iff']
  intro b hb
  have hbtop : b ≠ ⊤ := ne_top_of_lt hb
  have hbr : b.toReal < ‖(toWeakSpace 𝕜 E).symm y‖ := by
    have hbr' : b.toReal < (ENNReal.ofReal ‖(toWeakSpace 𝕜 E).symm y‖).toReal :=
      (ENNReal.toReal_lt_toReal hbtop (by simp)).2 hb
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using hbr'
  have hlocal := (weak_norm_lowerSemicontinuous (𝕜 := 𝕜) (E := E)).lowerSemicontinuousAt y
  have hseq : ∀ᶠ n in atTop, b.toReal < ‖(toWeakSpace 𝕜 E).symm (x n)‖ :=
    hxy.eventually (hlocal b.toReal hbr)
  filter_upwards [hseq] with n hn
  calc
    b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hbtop).symm
    _ ≤ ENNReal.ofReal ‖(toWeakSpace 𝕜 E).symm (x n)‖ :=
      ENNReal.ofReal_le_ofReal hn.le

/-- Weak limits in a normed space are unique. -/
@[book_ref "co4-xd-prop-norm-lsc"]
theorem weak_limit_unique (x : ℕ → WeakSpace 𝕜 E) (y z : WeakSpace 𝕜 E)
    (hy : Tendsto x atTop (𝓝 y)) (hz : Tendsto x atTop (𝓝 z)) : y = z :=
  tendsto_nhds_unique hy hz

end WeakTopologies

end RealAnalysis.LpSpaces

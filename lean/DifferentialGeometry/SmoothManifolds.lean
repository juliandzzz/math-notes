module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.Notation
public import Mathlib
public meta import WebMeta


/-
Checked companions for Differential Geometry, Chapter 1. The declarations use
Mathlib's `ContMDiff` API on charted spaces; the smoothness level `n` and the
model-with-corners parameters remain explicit in the theorem assumptions.
-/

@[expose] public section

open scoped Manifold ContDiff

namespace DifferentialGeometry.SmoothManifolds

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
  {n : ℕ∞ω}

-- BEGIN: dg-smooth
/-- `C^n` maps between charted spaces are closed under composition. -/
theorem contMDiff_comp {f : M → M'} {g : M' → M''}
    (hg : ContMDiff I' I'' n g) (hf : ContMDiff I I' n f) :
    ContMDiff I I'' n (g ∘ f) :=
  hg.comp hf

/-- The identity map on a charted space is `C^n`. -/
theorem contMDiff_id : ContMDiff I I n (id : M → M) :=
  _root_.contMDiff_id
-- END: dg-smooth

end DifferentialGeometry.SmoothManifolds


/-
Checked companion for the immersion definition in Chapter 1. This imported
Mathlib result uses its local-normal-form notion of immersion; in infinite
dimensions it is not asserted to be equivalent to every derivative-only
definition used in geometry.
-/

@[expose] public section

open Function
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry.SmoothManifolds

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' E'' E''' : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  [NormedAddCommGroup E'''] [NormedSpace 𝕜 E''']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E'' G}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} {f : M → N}

-- BEGIN: dg-immersion-injective
/-- A Mathlib `C^n` immersion has an injective manifold derivative when `n ≠ 0`. -/
theorem immersion_mfderiv_injective
    (h : Manifold.IsImmersion I J n f) (hn : n ≠ 0) (x : M) :
    Injective (mfderiv% f x) :=
  h.mfderiv_injective hn x
-- END: dg-immersion-injective

end DifferentialGeometry.SmoothManifolds


/-
Checked companions for Differential Geometry, Chapters 1 and 6. These are
Mathlib's manifold Fréchet-derivative chain rule, not a new implementation of
tangent spaces or differential forms.
-/

@[expose] public section

open Function Set Bundle ChartedSpace
open scoped Topology Manifold

namespace DifferentialGeometry.SmoothManifolds

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners 𝕜 E'' H''}
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
  {f : M → M'} {g : M' → M''} {x : M}

-- BEGIN: dg-tangent-chain-rule
/-- The manifold derivative of a composite is the composite of the derivatives. -/
theorem mfderiv_chain_rule (hg : MDiffAt g (f x)) (hf : MDiffAt f x) :
    mfderiv% (g ∘ f) x = (mfderiv% g (f x)).comp (mfderiv% f x) :=
  mfderiv_comp x hg hf

/-- Evaluation of the chain rule on an individual tangent vector. -/
theorem mfderiv_chain_rule_apply (hg : MDiffAt g (f x)) (hf : MDiffAt f x)
    (v : TangentSpace% x) :
    mfderiv% (g ∘ f) x v = (mfderiv% g (f x)) ((mfderiv% f x) v) :=
  mfderiv_comp_apply x hg hf v
-- END: dg-tangent-chain-rule

end DifferentialGeometry.SmoothManifolds



@[expose] public section

namespace DifferentialGeometry.SmoothManifolds

open Function Set
open scoped Topology Manifold ContDiff

universe uM uN uH uH' uE uF

/-- A finite-dimensional smooth manifold, including the separation assumptions in the text.
Mathlib's `IsManifold` expresses the maximal-atlas compatibility condition. -/
@[book_ref "dg-def-atlas"]
def SmoothManifoldStructure {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type uM} [TopologicalSpace M]
    [ChartedSpace H M] : Prop :=
  IsManifold I ∞ M ∧ T2Space M ∧ SecondCountableTopology M

/-- A smooth map is an immersion when each differential is injective. -/
@[book_ref "dg-def-regular-maps"]
def IsImmersionByDifferential {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type uF} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type uH'} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
    {N : Type uN} [TopologicalSpace N] [ChartedSpace H' N] (f : M → N) : Prop :=
  ContMDiff I J ∞ f ∧ ∀ p, Function.Injective (mfderiv% f p)

/-- A smooth map is a submersion when each differential is surjective. -/
@[book_ref "dg-def-regular-maps"]
def IsSubmersionByDifferential {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type uF} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type uH'} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
    {N : Type uN} [TopologicalSpace N] [ChartedSpace H' N] (f : M → N) : Prop :=
  ContMDiff I J ∞ f ∧ ∀ p, Function.Surjective (mfderiv% f p)

/-- An embedding is an injective immersion which has the subspace topology on its image. -/
@[book_ref "dg-def-regular-maps"]
def IsEmbeddingByDifferential {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type uM} [TopologicalSpace M] [ChartedSpace H M]
    {E' : Type uF} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type uH'} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H')
    {N : Type uN} [TopologicalSpace N] [ChartedSpace H' N] (f : M → N) : Prop :=
  IsImmersionByDifferential I J f ∧ Topology.IsEmbedding f

/-- A smooth bump in an open set, with compact support contained in that set. -/
@[book_ref "dg-ch01-def-support-bump"]
def IsBumpIn {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (I : ModelWithCorners ℝ E H) (U : Set M) (b : M → ℝ) : Prop :=
  IsOpen U ∧ ContMDiff I 𝓘(ℝ, ℝ) ∞ b ∧ Set.range b ⊆ Set.Icc 0 1 ∧
    IsCompact (tsupport b) ∧ tsupport b ⊆ U

/-- A bump supported in `U` that is one on a compact subset `K`. -/
@[book_ref "dg-ch01-def-support-bump"]
def IsCutoffFor {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (I : ModelWithCorners ℝ E H) (K U : Set M) (b : M → ℝ) : Prop :=
  IsCompact K ∧ K ⊆ U ∧ IsBumpIn I U b ∧ ∀ p ∈ K, b p = 1

/-- The flat exponential cutoff `exp(-1/t)` for `t > 0`, extended by zero, is smooth. -/
@[book_ref "dg-ch01-ex-bump-rn"]
theorem expNegInvGlue_smooth : ContDiff ℝ ∞ expNegInvGlue :=
  expNegInvGlue.contDiff

/-- The differential of the fold map `x ↦ x^2` in its standard coordinate. -/
def foldDifferential (x : ℝ) : ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.toSpanSingleton ℝ (2 * x)

/-- The fold map has rank zero at the origin and rank one away from it. -/
@[book_ref "dg-ex-constant-rank-fold"]
theorem fold_differential_rank (x : ℝ) :
    HasFDerivAt (fun y : ℝ => y ^ 2) (foldDifferential x) x ∧
      Module.finrank ℝ (LinearMap.range (foldDifferential x).toLinearMap) =
        if x = 0 then 0 else 1 := by
  have hderiv : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  refine ⟨?_, ?_⟩
  · simpa [foldDifferential] using (hasDerivAt_iff_hasFDerivAt.1 hderiv)
  · by_cases hx : x = 0
    · subst x
      have hzero : (foldDifferential (0 : ℝ)).toLinearMap = 0 := by
        ext
        simp [foldDifferential]
      rw [hzero, LinearMap.range_zero]
      simp
    · have hcoeff : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx
      have hsurj : Function.Surjective (foldDifferential x).toLinearMap := by
        intro y
        refine ⟨y / (2 * x), ?_⟩
        change (y / (2 * x)) * (2 * x) = y
        exact div_mul_cancel₀ y hcoeff
      have hrank :
          Module.finrank ℝ (LinearMap.range (foldDifferential x).toLinearMap) = 1 := by
        rw [LinearMap.range_eq_top.mpr hsurj]
        simp
      simpa [hx] using hrank

/-- Every open cover of a smooth finite-dimensional Hausdorff second-countable manifold
admits a locally finite smooth partition of unity subordinate to that cover. -/
@[book_ref "dg-ch01-thm-partition-unity"]
theorem exists_smooth_partition_of_unity
    {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
    (U : ι → Set M) (hopen : ∀ i, IsOpen (U i))
    (hcover : ∀ x, ∃ i, x ∈ U i) :
    ∃ ρ : SmoothPartitionOfUnity ι I M, ρ.IsSubordinate U := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  exact SmoothPartitionOfUnity.exists_isSubordinate (I := I) isClosed_univ U hopen (by
    intro x _
    rcases hcover x with ⟨i, hi⟩
    exact Set.mem_iUnion.2 ⟨i, hi⟩)

/-- The Lie bracket of vector fields is skew-symmetric. -/
@[book_ref "dg-prop-lie-bracket"]
theorem manifold_lie_bracket_skew
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
    (X Y : ∀ x : M, TangentSpace I x) :
    VectorField.mlieBracket I X Y = -VectorField.mlieBracket I Y X :=
  VectorField.mlieBracket_swap

/-- The Lie bracket of twice differentiable vector fields satisfies the Jacobi identity. -/
@[book_ref "dg-prop-lie-bracket"]
theorem manifold_lie_bracket_jacobi
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
    [IsManifold I (minSmoothness ℝ 3) M]
    (X Y Z : ∀ x : M, TangentSpace I x)
    (hX : CMDiff (minSmoothness ℝ 2) (T% X))
    (hY : CMDiff (minSmoothness ℝ 2) (T% Y))
    (hZ : CMDiff (minSmoothness ℝ 2) (T% Z)) :
    VectorField.mlieBracket I X (VectorField.mlieBracket I Y Z) =
    VectorField.mlieBracket I (VectorField.mlieBracket I X Y) Z +
      VectorField.mlieBracket I Y (VectorField.mlieBracket I X Z) :=
  VectorField.leibniz_identity_mlieBracket hX hY hZ

end DifferentialGeometry.SmoothManifolds

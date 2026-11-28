module

public import Mathlib
public meta import WebMeta
public import ComplexHarmonicAnalysis.HolomorphicFunctions
public import ComplexHarmonicAnalysis.CauchyTheoryAndResidues



@[expose] public section

namespace ComplexHarmonicAnalysis.ConformalAndHarmonicMaps

open Filter Set Complex Metric InnerProductSpace
open scoped Topology ComplexConjugate

/-- The analytic local inverse furnished by the inverse function theorem. -/
@[book_ref "cha-c03-thm-complex-inverse-function"]
theorem analytic_local_inverse_at {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hderiv : deriv f z ≠ 0) :
    AnalyticAt ℂ (hf.hasStrictDerivAt.localInverse f (deriv f z) z hderiv) (f z) :=
  hf.analyticAt_localInverse hderiv

/-- A conformal map is a holomorphic map between domains with nonvanishing derivative. -/
@[book_ref "cha-c03-def-conformal"]
def IsConformalMap (U V : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ComplexHarmonicAnalysis.HolomorphicFunctions.Domain U ∧
  ComplexHarmonicAnalysis.HolomorphicFunctions.Domain V ∧
  DifferentiableOn ℂ f U ∧ Set.MapsTo f U V ∧ ∀ z ∈ U, deriv f z ≠ 0

/-- A biholomorphism is a conformal bijection onto its target domain. -/
@[book_ref "cha-c03-def-conformal"]
def IsBiholomorphism (U V : Set ℂ) (f : ℂ → ℂ) : Prop :=
  IsConformalMap U V f ∧ ∀ w ∈ V, ∃! z, z ∈ U ∧ f z = w

/-- Coefficients of a nondegenerate fractional-linear map. -/
@[book_ref "cha-c03-def-mobius"]
structure MobiusTransformation where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  determinant_ne_zero : a * d - b * c ≠ 0

/-- The ordinary complex domain of a Möbius formula, excluding its pole when one exists. -/
@[book_ref "cha-c03-def-mobius"]
def mobiusDomain (T : MobiusTransformation) : Set ℂ := {z | T.c * z + T.d ≠ 0}

/-- The rational formula of a Möbius transformation on its domain. -/
@[book_ref "cha-c03-def-mobius"]
noncomputable def mobiusMap (T : MobiusTransformation) (z : ℂ) : ℂ :=
  (T.a * z + T.b) / (T.c * z + T.d)

/-- Harmonicity on an open set, using Mathlib's `C²` and Laplacian definition. -/
@[book_ref "cha-c03-def-harmonic"]
def IsHarmonicOn (U : Set ℂ) (u : ℂ → ℝ) : Prop :=
  IsOpen U ∧ InnerProductSpace.HarmonicOnNhd u U

/-- A harmonic conjugate is the imaginary part of a holomorphic function whose real part is `u`. -/
@[book_ref "cha-c03-def-harmonic"]
def IsHarmonicConjugateOn (U : Set ℂ) (u v : ℂ → ℝ) : Prop :=
  IsOpen U ∧ AnalyticOnNhd ℂ (fun z ↦ (u z : ℂ) + Complex.I * (v z : ℂ)) U

/-- Holomorphic functions have harmonic real and imaginary parts. -/
@[book_ref "cha-c03-thm-harmonic-conjugate"]
theorem holomorphic_parts_are_harmonic {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ∀ z ∈ U, InnerProductSpace.HarmonicAt (fun w ↦ (f w).re) z ∧
      InnerProductSpace.HarmonicAt (fun w ↦ (f w).im) z := by
  have ha : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  intro z hz
  exact ⟨(ha z hz).harmonicAt_re, (ha z hz).harmonicAt_im⟩

/-- A harmonic function on a disk is the real part of a holomorphic function there. -/
@[book_ref "cha-c03-thm-harmonic-conjugate"]
theorem harmonic_on_disk_has_conjugate {u : ℂ → ℝ} {a : ℂ} {R : ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (ball a R)) (_hR : 0 < R) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (ball a R) ∧
      (ball a R).EqOn (fun z ↦ (F z).re) u :=
  InnerProductSpace.HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq hu

/-- The quadratic real and imaginary parts of `z²` are harmonic. -/
@[book_ref "cha-c03-ex-harmonic-poly"]
theorem square_parts_are_harmonic (z : ℂ) :
    InnerProductSpace.HarmonicAt (fun w ↦ w.re ^ 2 - w.im ^ 2) z ∧
    InnerProductSpace.HarmonicAt (fun w ↦ 2 * w.re * w.im) z := by
  have hreal : (fun w : ℂ ↦ (w ^ 2).re) = fun w ↦ w.re ^ 2 - w.im ^ 2 := by
    funext w
    simp [pow_two, Complex.mul_re]
  have himag : (fun w : ℂ ↦ (w ^ 2).im) = fun w ↦ 2 * w.re * w.im := by
    funext w
    simp [pow_two, Complex.mul_im]
    ring
  have h : AnalyticAt ℂ (fun w : ℂ ↦ w ^ 2) z := by fun_prop
  rw [← hreal, ← himag]
  exact ⟨h.harmonicAt_re, h.harmonicAt_im⟩

/-- Poisson's formula on the unit disk, expressed with Mathlib's circle average and kernel. -/
@[book_ref "cha-c03-thm-poisson"]
theorem poisson_formula_unit_disk {u : ℂ → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (closedBall 0 1)) {z : ℂ} (hz : z ∈ ball 0 1) :
    Real.circleAverage (poissonKernel 0 z • u) 0 1 = u z :=
  InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul hu hz

/-- The mean-value identity for a harmonic function on a neighborhood of a closed disk. -/
@[book_ref "cha-c03-thm-harmonic-mean-value"]
theorem harmonic_mean_value {u : ℂ → ℝ} {a : ℂ} {R : ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u (closedBall a |R|)) :
    Real.circleAverage u a R = u a :=
  InnerProductSpace.HarmonicOnNhd.circleAverage_eq hu

/-- Local uniform convergence on `U`, stated as uniform convergence on every compact subset. -/
@[book_ref "cha-c03-def-normal"]
def LocallyUniformlyConverges (U : Set ℂ) (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ U → TendstoUniformlyOn F f atTop K

/-- Local boundedness of a family on every compact subset of the domain. -/
@[book_ref "cha-c03-def-normal"]
def LocallyBoundedFamily (U : Set ℂ) (F : Set (ℂ → ℂ)) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∃ M : ℝ, ∀ f ∈ F, ∀ z ∈ K, ‖f z‖ ≤ M

/-- Equicontinuity on a compact subset of the domain. -/
@[book_ref "cha-c03-def-normal"]
def EquicontinuousFamilyOn (F : Set (ℂ → ℂ)) (K : Set ℂ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ f ∈ F, ∀ z₁ ∈ K, ∀ z₂ ∈ K,
    dist z₁ z₂ < δ → ‖f z₁ - f z₂‖ < ε

/-- A normal family is a family of holomorphic maps whose sequences have locally uniform subsequences. -/
@[book_ref "cha-c03-def-normal"]
def IsNormalFamily (U : Set ℂ) (F : Set (ℂ → ℂ)) : Prop :=
  IsOpen U ∧ (∀ f ∈ F, DifferentiableOn ℂ f U) ∧
    ∀ g : ℕ → ℂ → ℂ, (∀ n, g n ∈ F) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℂ → ℂ,
        LocallyUniformlyConverges U (fun j ↦ g (φ j)) f

/-- A locally bounded family of holomorphic functions is equicontinuous on every compact subset. -/
@[book_ref "cha-c03-lem-equicontinuity"]
theorem locally_bounded_family_equicontinuous_on {U : Set ℂ} (hUopen : IsOpen U)
    {F : Set (ℂ → ℂ)} (hF : LocallyBoundedFamily U F)
    (hHol : ∀ f ∈ F, DifferentiableOn ℂ f U)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    EquicontinuousFamilyOn F K := by
  by_cases hKempty : K = ∅
  · subst K
    intro ε hε
    refine ⟨1, by norm_num, ?_⟩
    intro f hf z₁ hz₁ z₂ hz₂ hdist
    simp at hz₁
  by_cases hFempty : F = ∅
  · subst F
    intro ε hε
    refine ⟨1, by norm_num, ?_⟩
    intro f hf z₁ hz₁ z₂ hz₂ hdist
    simp at hf
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_cthickening_subset_open hUopen hKU
  let r : ℝ := ρ / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hr0 : 0 ≤ r := le_of_lt hr
  let S : Set ℂ := cthickening ρ K
  have hScompact : IsCompact S := by simpa [S] using hK.cthickening
  have hSU : S ⊆ U := by simpa [S] using hρU
  have hrρ : r < ρ := by dsimp [r]; linarith
  have hsmallS : cthickening r K ⊆ S := by
    calc
      cthickening r K ⊆ thickening ρ K := cthickening_subset_thickening' hρ hrρ K
      _ ⊆ S := by simpa [S] using thickening_subset_cthickening ρ K
  obtain ⟨M, hM⟩ := hF S hScompact hSU
  obtain ⟨f₀, hf₀⟩ := Set.nonempty_iff_ne_empty.mpr hFempty
  obtain ⟨z₀, hz₀⟩ := Set.nonempty_iff_ne_empty.mpr hKempty
  have hz₀S : z₀ ∈ S := by
    simpa [S] using (self_subset_cthickening (δ := ρ) K) hz₀
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (hM f₀ hf₀ z₀ hz₀S)
  have hderiv : ∀ f ∈ F, ∀ w ∈ cthickening r K, ‖deriv f w‖ ≤ M / r := by
    intro f hf w hw
    have hclosed : closedBall w r ⊆ S := by
      calc
        closedBall w r ⊆ cthickening r ({w} : Set ℂ) := closedBall_subset_cthickening_singleton w r
        _ ⊆ cthickening r (cthickening r K) :=
          cthickening_subset_of_subset r (Set.singleton_subset_iff.mpr hw)
        _ ⊆ cthickening (r + r) K := cthickening_cthickening_subset hr0 hr0 K
        _ = S := by
          change cthickening (r + r) K = cthickening ρ K
          rw [show r + r = ρ by dsimp [r]; ring]
    have hclosedU : closedBall w r ⊆ U := fun z hz => hSU (hclosed hz)
    have hsphere : ∀ z ∈ sphere w r, ‖f z‖ ≤ M := by
      intro z hz
      exact hM f hf z (hclosed (sphere_subset_closedBall hz))
    have hest := ComplexHarmonicAnalysis.CauchyTheoryAndResidues.cauchy_estimates_at_center
      U w r M f hUopen hclosedU (hHol f hf) hr hsphere 1
    simpa using hest
  have hCnonneg : 0 ≤ M / r := div_nonneg hM_nonneg hr0
  intro ε hε
  refine ⟨min r (ε / (M / r + 1)), ?_, ?_⟩
  · exact lt_min hr (div_pos hε (by linarith))
  · intro f hf z₁ hz₁ z₂ hz₂ hdist
    have hsmall : dist z₁ z₂ < r := lt_of_lt_of_le hdist (min_le_left _ _)
    have hsmallε : dist z₁ z₂ < ε / (M / r + 1) :=
      lt_of_lt_of_le hdist (min_le_right _ _)
    have hz₁ball : z₁ ∈ ball z₁ r := mem_ball_self hr
    have hz₂ball : z₂ ∈ ball z₁ r := by simpa [mem_ball, dist_comm] using hsmall
    have hballS : ball z₁ r ⊆ cthickening r K :=
      (ball_subset_closedBall).trans (closedBall_subset_cthickening hz₁ r)
    have hsmallS' : ball z₁ r ⊆ S := fun w hw => hsmallS (hballS hw)
    have hdiffBall : ∀ w ∈ ball z₁ r, DifferentiableAt ℂ f w := by
      intro w hw
      exact (hHol f hf).differentiableAt
        (hUopen.mem_nhds (hSU (hsmallS' hw)))
    have hderivBall : ∀ w ∈ ball z₁ r, ‖deriv f w‖ ≤ M / r := by
      intro w hw
      exact hderiv f hf w (hballS hw)
    have hineq : ‖f z₂ - f z₁‖ ≤ (M / r) * ‖z₂ - z₁‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le hdiffBall hderivBall (convex_ball z₁ r) hz₁ball hz₂ball
    have hmul : (M / r) * ‖z₂ - z₁‖ < ε := by
      have hdist' : ‖z₂ - z₁‖ < ε / (M / r + 1) := by
        simpa [dist_eq_norm, norm_sub_rev] using hsmallε
      calc
        (M / r) * ‖z₂ - z₁‖ ≤ (M / r + 1) * ‖z₂ - z₁‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (M / r + 1) * (ε / (M / r + 1)) :=
          mul_lt_mul_of_pos_left hdist' (by linarith)
        _ = ε := by field_simp
    exact lt_of_le_of_lt (by simpa [norm_sub_rev] using hineq) hmul
/-- Montel's theorem for locally bounded families, with a holomorphic locally uniform limit. -/
@[book_ref "cha-c03-thm-montel"]
theorem montel_locally_bounded {U : Set ℂ} (hUopen : IsOpen U)
    {F : Set (ℂ → ℂ)} (hF : LocallyBoundedFamily U F)
    (hHol : ∀ f ∈ F, DifferentiableOn ℂ f U)
    (g : ℕ → ℂ → ℂ) (hg : ∀ n, g n ∈ F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f U ∧ LocallyUniformlyConverges U (fun j ↦ g (φ j)) f := by
  classical
  letI : SecondCountableTopology ℂ := inferInstance
  letI : SecondCountableTopology (↥U) := inferInstance
  letI : LocallyCompactSpace (↥U) := hUopen.locallyCompactSpace
  letI : SecondCountableTopology (ContinuousMap (↥U) ℂ) := inferInstance
  letI : FirstCountableTopology (ContinuousMap (↥U) ℂ) := inferInstance
  let gCM : ℕ → ContinuousMap (↥U) ℂ := fun n =>
    ⟨fun z ↦ g n z, (continuousOn_iff_continuous_restrict).mp ((hHol (g n) (hg n)).continuousOn)⟩
  let S : Set (ContinuousMap (↥U) ℂ) := Set.range gCM
  have hEqui : Equicontinuous ((↑) : S → ↥U → ℂ) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (hUopen.mem_nhds x.property)
    let K : Set ℂ := closedBall (x : ℂ) (R / 2)
    have hKcompact : IsCompact K := by simpa [K] using (isCompact_closedBall (x : ℂ) (R / 2))
    have hKU : K ⊆ U := by
      intro z hz
      apply hball
      have hz' : dist z (x : ℂ) ≤ R / 2 := by simpa [K, mem_closedBall] using hz
      change dist z (x : ℂ) < R
      linarith
    obtain ⟨δ, hδ, hEq⟩ :=
      locally_bounded_family_equicontinuous_on hUopen hF hHol hKcompact hKU ε hε
    refine ⟨min δ (R / 2), lt_min hδ (by linarith), ?_⟩
    intro y hxy i
    change dist (y : ℂ) (x : ℂ) < min δ (R / 2) at hxy
    have hyclose : dist (y : ℂ) (x : ℂ) < R / 2 :=
      lt_of_lt_of_le hxy (min_le_right _ _)
    have hdist : dist (x : ℂ) (y : ℂ) < δ :=
      lt_of_lt_of_le (by simpa [dist_comm] using hxy) (min_le_left _ _)
    have hxK : (x : ℂ) ∈ K := by
      change dist (x : ℂ) (x : ℂ) ≤ R / 2
      simp [dist_self, le_of_lt (half_pos hR)]
    have hyK : (y : ℂ) ∈ K := by
      change dist (y : ℂ) (x : ℂ) ≤ R / 2
      exact le_of_lt hyclose
    rcases i.property with ⟨n, hn⟩
    have hval := hEq (g n) (hg n) (x : ℂ) hxK (y : ℂ) hyK hdist
    have hresult : ‖(i : ContinuousMap (↥U) ℂ) x - (i : ContinuousMap (↥U) ℂ) y‖ < ε := by
      rw [← hn]
      change ‖g n (x : ℂ) - g n (y : ℂ)‖ < ε
      exact hval
    simpa [dist_eq_norm] using hresult
  have hSeqEq : ∀ K : Set (↥U), IsCompact K →
      EquicontinuousOn ((↑) : S → ↥U → ℂ) K := by
    intro K hK
    exact hEqui.equicontinuousOn K
  have hPoint : ∀ K : Set (↥U), IsCompact K → ∀ x ∈ K,
      ∃ Q : Set ℂ, IsCompact Q ∧ ∀ i ∈ S, i x ∈ Q := by
    intro K hK x hx
    obtain ⟨M, hM⟩ := hF ({(x : ℂ)} : Set ℂ) isCompact_singleton
      (Set.singleton_subset_iff.mpr x.property)
    refine ⟨closedBall 0 M, isCompact_closedBall 0 M, ?_⟩
    intro i hi
    rcases hi with ⟨n, hn⟩
    have hbound : ‖g n (x : ℂ)‖ ≤ M := hM (g n) (hg n) (x : ℂ) (by simp)
    have hresult : i x ∈ closedBall 0 M := by
      rw [← hn]
      change dist ((gCM n) x) 0 ≤ M
      rw [dist_eq_norm]
      simp only [sub_zero]
      change ‖g n (x : ℂ)‖ ≤ M
      exact hbound
    exact hresult
  have hCover : ⋃₀ {K : Set (↥U) | IsCompact K} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_sUnion.mpr ⟨{x}, isCompact_singleton, by simp⟩
  letI : T2Space (UniformOnFun (↥U) ℂ {K : Set (↥U) | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering hCover
  have hEmbed : Topology.IsClosedEmbedding
      (UniformOnFun.ofFun {K : Set (↥U) | IsCompact K} ∘
        (fun f : ContinuousMap (↥U) ℂ ↦ (f : ↥U → ℂ))) := by
    exact ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  have hclosure : IsCompact (closure S) :=
    ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (𝔖 := {K : Set (↥U) | IsCompact K})
      (F := fun f : ContinuousMap (↥U) ℂ ↦ (f : ↥U → ℂ))
      (s := S)
      (by intro K hK; exact hK) hEmbed hSeqEq hPoint
  obtain ⟨fCM, hfCM, φ, hφ, hlim⟩ := hclosure.tendsto_subseq fun n =>
    subset_closure (Set.mem_range_self n)
  have hconvU :=
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn).mp hlim
  let f : ℂ → ℂ := fun z ↦ if hz : z ∈ U then fCM ⟨z, hz⟩ else 0
  have hLoc : LocallyUniformlyConverges U (fun j ↦ g (φ j)) f := by
    intro K hK hKU
    letI : CompactSpace (↥K) := isCompact_iff_compactSpace.mp hK
    let lift : ↥K → ↥U := fun z ↦ ⟨z, hKU z.property⟩
    have hLift : Continuous lift := by
      apply continuous_induced_rng.2
      exact continuous_subtype_val
    let K' : Set (↥U) := lift '' Set.univ
    have hK' : IsCompact K' := by
      simpa [K'] using (isCompact_univ : IsCompact (Set.univ : Set (↥K))).image hLift
    have hcomp := (hconvU K' hK').comp lift
    have hpre : lift ⁻¹' K' = Set.univ := by ext z; simp [K']
    have hall : TendstoUniformlyOn
        (fun j (z : ↥K) ↦ gCM (φ j) (lift z)) (fun z ↦ fCM (lift z)) atTop Set.univ := by
      simpa [hpre, Function.comp_def] using hcomp
    have hFinal : TendstoUniformlyOn
        (fun j (z : ↥K) ↦ g (φ j) z) (fun z ↦ f z) atTop Set.univ := by
      have hSeq := hall.congr (Filter.Eventually.of_forall fun j z hz => by rfl)
      have hRight : EqOn (fun z : ↥K ↦ fCM (lift z)) (fun z ↦ f z) Set.univ := by
        intro z hz
        simp [f, lift, hKU z.property]
      exact hSeq.congr_right hRight
    apply (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe).2
    exact tendstoUniformlyOn_univ.mp hFinal
  have hLU : TendstoLocallyUniformlyOn (fun j ↦ g (φ j)) f atTop U :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hUopen).2 fun K hKU hK => hLoc K hK hKU
  have hseqHol : ∀ᶠ j in atTop, DifferentiableOn ℂ (g (φ j)) U :=
    Filter.Eventually.of_forall fun j => hHol (g (φ j)) (hg (φ j))
  have hfdiff : DifferentiableOn ℂ f U := hLU.differentiableOn hseqHol hUopen
  exact ⟨φ, hφ, f, hfdiff, hLoc⟩
/-- Hurwitz's theorem: a locally uniform limit of zero-free holomorphic functions on a connected
open set is zero-free or identically zero. -/
@[book_ref "cha-c03-thm-hurwitz"]
theorem hurwitz_theorem {U : Set ℂ} (hUopen : IsOpen U) (hUconn : IsConnected U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (F : ℕ → ℂ → ℂ) (hFn : ∀ n, DifferentiableOn ℂ (F n) U)
    (hFnZero : ∀ n z, z ∈ U → F n z ≠ 0)
    (hconv : LocallyUniformlyConverges U F f) :
    (∀ z ∈ U, f z ≠ 0) ∨ EqOn f (fun _ ↦ (0 : ℂ)) U := by
  by_cases hident : EqOn f (fun _ ↦ (0 : ℂ)) U
  · exact Or.inr hident
  · left
    intro a ha
    by_contra hnot
    have hfa0 : f a = 0 := hnot
    have hnonconst : ¬ ∃ c : ℂ, EqOn f (fun _ ↦ c) U := by
      rintro ⟨c, hc⟩
      apply hident
      intro z hz
      calc
        f z = c := hc hz
        _ = 0 := by
          calc
            c = f a := (hc ha).symm
            _ = 0 := hfa0
    obtain ⟨r, hr, hiso⟩ :=
      ComplexHarmonicAnalysis.CauchyTheoryAndResidues.zeros_are_isolated_of_nonconstant
        hUopen hUconn hf hnonconst a ha
    obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (hUopen.mem_nhds ha)
    let s : ℝ := min (r / 2) (R / 2)
    have hs : 0 < s := by dsimp [s]; exact lt_min (by linarith) (by linarith)
    have hsr : s < r := by dsimp [s]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hsR : s < R := by dsimp [s]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let D : Set ℂ := closedBall a s
    have hDball : D ⊆ ball a R := by
      intro z hz
      change dist z a ≤ s at hz
      change dist z a < R
      exact lt_of_le_of_lt hz hsR
    have hDU : D ⊆ U := hDball.trans hball
    have hIsoSphere : ∀ z ∈ sphere a s, f z ≠ 0 := by
      intro z hz
      have hnorm : ‖z - a‖ = s := by simpa [dist_eq_norm] using hz
      have hsmall : 0 < ‖z - a‖ ∧ ‖z - a‖ < r := by
        rw [hnorm]
        exact ⟨hs, hsr⟩
      exact hiso z (hDU (sphere_subset_closedBall hz)) hsmall
    have hcont : ContinuousOn f (sphere a s) := by
      intro z hz
      exact (hf.differentiableAt
        (hUopen.mem_nhds (hDU (sphere_subset_closedBall hz)))).continuousAt.continuousWithinAt
    have hnormCont : ContinuousOn (fun z ↦ ‖f z‖) (sphere a s) :=
      continuous_norm.comp_continuousOn hcont
    obtain ⟨δ, hδ, hδbound⟩ :=
      (isCompact_sphere a s).exists_forall_le' hnormCont (a := (0 : ℝ))
        (by intro z hz; exact norm_pos_iff.mpr (hIsoSphere z hz))
    have hDcompact : IsCompact D := by simpa [D] using isCompact_closedBall a s
    have hconvD : TendstoUniformlyOn F f atTop D := hconv D hDcompact hDU
    have hconvK : TendstoUniformly (fun n (z : D) ↦ F n z) (fun z : D ↦ f z) atTop :=
      (tendstoUniformlyOn_iff_tendstoUniformly_comp_coe).mp hconvD
    have hmetric := (Metric.tendstoUniformly_iff).mp hconvK
    have hnear : ∀ᶠ n in atTop, ∀ z : D, dist (F n z) (f z) < δ / 2 :=
      by simpa [dist_comm] using hmetric (δ / 2) (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
    have haD : a ∈ D := by
      change dist a a ≤ s
      simp [dist_self, le_of_lt hs]
    have hcenter : dist (F N a) (f a) < δ / 2 := hN N le_rfl ⟨a, haD⟩
    have hcenterSmall : ‖F N a‖ < δ / 2 := by simpa [hfa0, dist_eq_norm] using hcenter
    have happrox : ∀ z ∈ sphere a s, dist (F N z) (f z) < δ / 2 := by
      intro z hz
      have hzD : z ∈ D := by change z ∈ closedBall a s; exact sphere_subset_closedBall hz
      exact hN N le_rfl ⟨z, hzD⟩
    have hFNLower : ∀ z ∈ sphere a s, δ / 2 ≤ ‖F N z‖ := by
      intro z hz
      have happroxNorm : ‖F N z - f z‖ < δ / 2 := by simpa [dist_eq_norm] using happrox z hz
      have htri : ‖f z‖ ≤ ‖f z - F N z‖ + ‖F N z‖ := by
        calc
          ‖f z‖ = ‖(f z - F N z) + F N z‖ := by congr 1; ring
          _ ≤ _ := norm_add_le _ _
      have hrev : ‖f z - F N z‖ = ‖F N z - f z‖ := norm_sub_rev _ _
      linarith [hδbound z hz, htri, happroxNorm, hrev]
    let gN : ℂ → ℂ := fun z ↦ 1 / F N z
    have hgN : DifferentiableOn ℂ gN U := by
      intro z hz
      change DifferentiableWithinAt ℂ (fun w : ℂ ↦ 1 / F N w) U z
      exact ((differentiableAt_const (1 : ℂ)).div
        ((hFn N).differentiableAt (hUopen.mem_nhds hz)) (hFnZero N z hz)).differentiableWithinAt
    have hgBound : ∀ z ∈ sphere a s, ‖gN z‖ ≤ 2 / δ := by
      intro z hz
      calc
        ‖gN z‖ = 1 / ‖F N z‖ := by simp [gN, norm_div]
        _ ≤ 1 / (δ / 2) := one_div_le_one_div_of_le (by linarith) (hFNLower z hz)
        _ = 2 / δ := by field_simp [ne_of_gt hδ]
    have hcenterInv : ‖gN a‖ ≤ 2 / δ := by
      have hest := ComplexHarmonicAnalysis.CauchyTheoryAndResidues.cauchy_estimates_at_center
        U a s (2 / δ) gN hUopen (by simpa [D] using hDU) hgN hs hgBound 0
      simpa [gN] using hest
    have hnormPos : 0 < ‖F N a‖ := norm_pos_iff.mpr (hFnZero N a ha)
    have hrecip : 1 / ‖F N a‖ ≤ 2 / δ := by simpa [gN, norm_div] using hcenterInv
    have hmul : 1 ≤ (2 / δ) * ‖F N a‖ := (div_le_iff₀ hnormPos).mp hrecip
    have hdeltaMul : δ ≤ 2 * ‖F N a‖ := by
      calc
        δ = 1 * δ := by ring
        _ ≤ ((2 / δ) * ‖F N a‖) * δ := mul_le_mul_of_nonneg_right hmul (le_of_lt hδ)
        _ = 2 * ‖F N a‖ := by field_simp [ne_of_gt hδ] <;> ring
    have hcenterLower : δ / 2 ≤ ‖F N a‖ := by nlinarith [hdeltaMul]
    linarith



/-- The Cayley transform from the upper half-plane to the open unit disk. -/
@[book_ref "cha-c03-ex-cayley"]
noncomputable def cayleyTransform (z : ℂ) : ℂ := (z - Complex.I) / (z + Complex.I)

/-- The inverse formula for the Cayley transform. -/
@[book_ref "cha-c03-ex-cayley"]
noncomputable def cayleyInverse (w : ℂ) : ℂ := Complex.I * (1 + w) / (1 - w)

/-- The disk automorphism from Exercise 3. -/
@[book_ref "cha-ex-disk-map"]
noncomputable def diskAutomorphism (a z : ℂ) : ℂ := (z - a) / (1 - star a * z)

/-- The inverse formula for the disk automorphism from Exercise 3. -/
@[book_ref "cha-ex-disk-map"]
noncomputable def diskAutomorphismInverse (a w : ℂ) : ℂ := (w + a) / (1 + star a * w)

/-- The unit disk as a set of complex numbers. -/
def openUnitDisk : Set ℂ := {z | ‖z‖ < 1}

private theorem disk_automorphism_normSq_identity (a z : ℂ) :
    Complex.normSq (1 - star a * z) - Complex.normSq (z - a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq z) := by
  rw [Complex.normSq_sub (1 : ℂ) (star a * z), Complex.normSq_sub z a]
  simp only [Complex.normSq_one, Complex.normSq_mul, Complex.normSq_conj, Complex.star_def, one_mul]
  have hcross :
      ((starRingEnd ℂ) ((starRingEnd ℂ) a * z)).re = (z * (starRingEnd ℂ) a).re := by
    simp [Complex.mul_re]
    ring
  rw [hcross]
  ring

private theorem normSq_lt_one_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    Complex.normSq z < 1 := by
  rw [Complex.normSq_eq_norm_sq]
  have hnonneg : 0 ≤ ‖z‖ := norm_nonneg z
  have hprod : 0 < (1 - ‖z‖) * (1 + ‖z‖) :=
    mul_pos (by linarith) (by linarith)
  nlinarith

private theorem disk_automorphism_denominator_ne_zero {a z : ℂ}
    (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : 1 - star a * z ≠ 0 := by
  intro h
  have hformula := disk_automorphism_normSq_identity a z
  rw [h] at hformula
  simp only [Complex.normSq_zero] at hformula
  have ha' : Complex.normSq a < 1 := normSq_lt_one_of_norm_lt_one ha
  have hz' : Complex.normSq z < 1 := normSq_lt_one_of_norm_lt_one hz
  have hrhs : 0 < (1 - Complex.normSq a) * (1 - Complex.normSq z) :=
    mul_pos (by linarith) (by linarith)
  nlinarith [Complex.normSq_nonneg (z - a)]

private theorem disk_automorphism_inverse_denominator_ne_zero {a w : ℂ}
    (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) : 1 + star a * w ≠ 0 := by
  have h := disk_automorphism_denominator_ne_zero ha (z := -w) (by simpa using hw)
  simpa using h

/-- The disk automorphism maps the open unit disk into itself. -/
@[book_ref "cha-ex-disk-map"]
theorem disk_automorphism_maps_to {a : ℂ} (ha : ‖a‖ < 1) :
    Set.MapsTo (diskAutomorphism a) openUnitDisk openUnitDisk := by
  intro z hz
  change ‖diskAutomorphism a z‖ < 1
  change ‖z‖ < 1 at hz
  have hden := disk_automorphism_denominator_ne_zero ha hz
  have ha' : Complex.normSq a < 1 := normSq_lt_one_of_norm_lt_one ha
  have hz' : Complex.normSq z < 1 := normSq_lt_one_of_norm_lt_one hz
  have hrhs : 0 < (1 - Complex.normSq a) * (1 - Complex.normSq z) :=
    mul_pos (by linarith) (by linarith)
  have hformula := disk_automorphism_normSq_identity a z
  have hsq : Complex.normSq (z - a) < Complex.normSq (1 - star a * z) := by
    nlinarith
  have hnormsq : ‖z - a‖ ^ 2 < ‖1 - star a * z‖ ^ 2 := by
    simpa only [Complex.normSq_eq_norm_sq] using hsq
  have hnorm : ‖z - a‖ < ‖1 - star a * z‖ := by
    have hnum : 0 ≤ ‖z - a‖ := norm_nonneg _
    have hden' : 0 ≤ ‖1 - star a * z‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖1 - star a * z‖ - ‖z - a‖)]
  rw [diskAutomorphism, norm_div]
  exact (div_lt_one (norm_pos_iff.mpr hden)).2 hnorm

/-- The inverse disk formula also maps the open unit disk into itself. -/
@[book_ref "cha-ex-disk-map"]
theorem disk_automorphism_inverse_maps_to {a : ℂ} (ha : ‖a‖ < 1) :
    Set.MapsTo (diskAutomorphismInverse a) openUnitDisk openUnitDisk := by
  intro w hw
  change ‖diskAutomorphismInverse a w‖ < 1
  change ‖w‖ < 1 at hw
  have hmap := disk_automorphism_maps_to ha (x := -w) (by
    change ‖-w‖ < 1
    simpa using hw)
  have hformula : diskAutomorphismInverse a w = -diskAutomorphism a (-w) := by
    unfold diskAutomorphismInverse diskAutomorphism
    have hden : 1 + star a * w ≠ 0 := disk_automorphism_inverse_denominator_ne_zero ha hw
    field_simp [hden]
    ring
  change ‖diskAutomorphism a (-w)‖ < 1 at hmap
  rw [hformula]
  simpa using hmap

/-- The derivative of the disk automorphism is the textbook quotient-rule formula. -/
@[book_ref "cha-ex-disk-map"]
theorem disk_automorphism_derivative_formula (a z : ℂ)
    (hden : 1 - star a * z ≠ 0) :
    deriv (diskAutomorphism a) z = (1 - star a * a) / (1 - star a * z) ^ 2 := by
  have hnum : HasDerivAt (fun w : ℂ ↦ w - a) 1 z := by
    simpa using (hasDerivAt_id z).sub_const a
  have hlinear : HasDerivAt (fun w : ℂ ↦ star a * w) (star a) z := by
    simpa using (hasDerivAt_id z).const_mul (star a)
  have hdenfun : HasDerivAt (fun w : ℂ ↦ 1 - star a * w) (-star a) z := by
    simpa using HasDerivAt.const_sub (1 : ℂ) hlinear
  change deriv (fun w : ℂ ↦ (w - a) / (1 - star a * w)) z = _
  calc
    deriv (fun w : ℂ ↦ (w - a) / (1 - star a * w)) z =
        (1 * (1 - star a * z) - (z - a) * (-star a)) / (1 - star a * z) ^ 2 :=
      (hnum.div hdenfun hden).deriv
    _ = (1 - star a * a) / (1 - star a * z) ^ 2 := by ring

/-- The derivative of a disk automorphism never vanishes in the disk. -/
@[book_ref "cha-ex-disk-map"]
theorem disk_automorphism_derivative_ne_zero {a z : ℂ} (ha : ‖a‖ < 1)
    (hz : ‖z‖ < 1) : deriv (diskAutomorphism a) z ≠ 0 := by
  have hden := disk_automorphism_denominator_ne_zero ha hz
  rw [disk_automorphism_derivative_formula a z hden]
  have hnorma : Complex.normSq a < 1 := normSq_lt_one_of_norm_lt_one ha
  have hcast : (Complex.normSq a : ℂ) = star a * a := by
    simpa [Complex.star_def] using (Complex.normSq_eq_conj_mul_self (z := a))
  have hnum : 1 - star a * a ≠ 0 := by
    intro hzero
    have hreal : Complex.normSq a = 1 := by
      exact_mod_cast hcast.trans (sub_eq_zero.mp hzero).symm
    exact (ne_of_lt hnorma) hreal
  exact div_ne_zero hnum (pow_ne_zero 2 hden)

/-- Each radial Fourier mode has the Poisson extension `r^k cos(k θ)`. -/
@[book_ref "cha-c03-ex-poisson-mode"]
theorem poisson_mode_radial_decay (k : ℕ) (r θ : ℝ) (_hr : 0 ≤ r) (_hr1 : r < 1) :
    (circleMap 0 r θ ^ k).re = r ^ k * Real.cos (k * θ) := by
  rw [circleMap_zero_pow, circleMap_zero_re]

/-- The zero-free entire sequence used in Hurwitz's theorem's zero-limit alternative. -/
@[book_ref "cha-c03-ex-hurwitz"]
noncomputable def hurwitzZeroExample (n : ℕ) (z : ℂ) : ℂ := Complex.exp z / (n + 1)

/-- Every member of the textbook's exponential sequence is zero-free. -/
@[book_ref "cha-c03-ex-hurwitz"]
theorem hurwitz_zero_example_ne_zero (n : ℕ) (z : ℂ) : hurwitzZeroExample n z ≠ 0 := by
  apply div_ne_zero
  · exact Complex.exp_ne_zero _
  · exact_mod_cast Nat.succ_ne_zero n

/-- The exponential sequence converges pointwise to the identically-zero limit. -/
@[book_ref "cha-c03-ex-hurwitz"]
theorem hurwitz_zero_example_tendsto (z : ℂ) :
    Tendsto (fun n ↦ hurwitzZeroExample n z) atTop (𝓝 0) := by
  simpa [hurwitzZeroExample, div_eq_mul_inv, mul_comm] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul (Complex.exp z)

/-- The harmonic conjugate of `x²-y²` on the plane is `2xy`. -/
@[book_ref "cha-ex-conjugate"]
theorem quadratic_harmonic_conjugate :
    ∃ v : ℂ → ℝ, IsHarmonicConjugateOn Set.univ
      (fun z ↦ z.re ^ 2 - z.im ^ 2) v := by
  refine ⟨fun z ↦ 2 * z.re * z.im, ?_⟩
  have h : (fun z : ℂ ↦
      ((z.re ^ 2 - z.im ^ 2 : ℝ) : ℂ) + Complex.I * (2 * z.re * z.im : ℝ)) =
      fun z : ℂ ↦ z ^ 2 := by
    funext z
    apply Complex.ext
    · simp [pow_two, Complex.mul_re, Complex.mul_im]
    · simp [pow_two, Complex.mul_re, Complex.mul_im]
      ring
  constructor
  · exact isOpen_univ
  · change AnalyticOnNhd ℂ (fun z : ℂ ↦
      ((z.re ^ 2 - z.im ^ 2 : ℝ) : ℂ) + Complex.I * (2 * z.re * z.im : ℝ)) Set.univ
    rw [h]
    exact fun z _ ↦ by fun_prop

/-- Uniqueness for the disk Dirichlet problem, using the Poisson formula. -/
@[book_ref "cha-ex-dirichlet-unique"]
theorem dirichlet_unique_disk {u₁ u₂ : ℂ → ℝ}
    (h₁ : InnerProductSpace.HarmonicOnNhd u₁ (closedBall 0 1))
    (h₂ : InnerProductSpace.HarmonicOnNhd u₂ (closedBall 0 1))
    (hboundary : Set.EqOn u₁ u₂ (sphere 0 1)) :
    Set.EqOn u₁ u₂ (closedBall 0 1) := by
  intro z hz
  by_cases hboundaryPoint : z ∈ sphere 0 1
  · exact hboundary hboundaryPoint
  · have hnorm_le : ‖z‖ ≤ 1 := by simpa using hz
    have hnorm_ne : ‖z‖ ≠ 1 := by
      intro heq
      apply hboundaryPoint
      simp [heq]
    have hzball : z ∈ ball 0 1 := by
      simpa using lt_of_le_of_ne hnorm_le hnorm_ne
    have hsub := h₁.sub h₂
    have hpoisson := hsub.circleAverage_poissonKernel_smul hzball
    have hzero : Real.circleAverage (poissonKernel 0 z • (u₁ - u₂)) 0 1 = 0 := by
      calc
        Real.circleAverage (poissonKernel 0 z • (u₁ - u₂)) 0 1 =
            Real.circleAverage (fun _ : ℂ ↦ (0 : ℝ)) 0 1 := by
              apply Real.circleAverage_congr_sphere
              intro w hw
              have hw' : w ∈ sphere 0 1 := by simpa using hw
              change poissonKernel 0 z w * (u₁ w - u₂ w) = 0
              rw [hboundary hw']
              simp
        _ = 0 := Real.circleAverage_const 0 0 1
    have hzvalue : (u₁ - u₂) z = 0 := by
      rw [← hpoisson]
      exact hzero
    exact sub_eq_zero.mp hzvalue

end ComplexHarmonicAnalysis.ConformalAndHarmonicMaps

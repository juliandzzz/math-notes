module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace RealAnalysis.SeparationAndMetrization

open Filter Set TopologicalSpace Topology
open scoped Topology

/-- Compactness gives extrema for real-valued continuous functions, and every continuous
bijective map from a compact space to a Hausdorff space is a homeomorphism. -/
@[book_ref "ext3E-rem-what-compactness-buys"]
theorem compactness_consequences {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [T2Space Y] [Nonempty X] (f : C(X, ℝ))
    (g : X → Y) (hg : Continuous g) (hbij : Function.Bijective g) :
    (∃ xmin xmax, ∀ x, f xmin ≤ f x ∧ f x ≤ f xmax) ∧ ∃ e : X ≃ₜ Y, e = g := by
  obtain ⟨xmin, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty f.continuous.continuousOn
  obtain ⟨xmax, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty f.continuous.continuousOn
  have hbounds : ∀ x, f xmin ≤ f x ∧ f x ≤ f xmax := by
    intro x
    exact ⟨hmin (Set.mem_univ x), hmax (Set.mem_univ x)⟩
  let e : X ≃ Y := Equiv.ofBijective g hbij
  refine ⟨⟨xmin, xmax, hbounds⟩, ?_⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) hg, rfl⟩

/-- The empty compact Hausdorff space shows why the extreme-value claim needs nonemptiness. -/
theorem empty_compact_hausdorff_has_no_extremum :
    Nonempty (CompactSpace Empty) ∧ Nonempty (T2Space Empty) ∧
      ∃ f : C(Empty, ℝ), ¬ ∃ x, ∀ y, f y ≤ f x := by
  refine ⟨⟨inferInstance⟩, ⟨inferInstance⟩, 0, ?_⟩
  rintro ⟨x, _⟩
  exact isEmptyElim x

/-- A closed subset of an open set in a normal T₁ space has a closure-intermediate
open neighborhood. -/
@[book_ref "ext3E-lem-shrink"]
theorem shrink_closed_in_open {X : Type*} [TopologicalSpace X] [T4Space X]
    {A U : Set X} (hA : IsClosed A) (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ V, IsOpen V ∧ A ⊆ V ∧ closure V ⊆ U :=
  normal_exists_closure_subset hA hU hAU

/-- Tietze extension for bounded interval-valued and arbitrary real-valued maps on closed sets.
The ambient space is T₁ normal, as stipulated in this chapter. -/
@[book_ref "ext3E-thm-tietze"]
theorem tietze_extension {X : Type*} [TopologicalSpace X] [T4Space X] (A : Set X)
    (hA : IsClosed A) :
    (∀ f : C(A, ℝ), (∀ a, f a ∈ Icc (-1 : ℝ) 1) →
      ∃ F : C(X, ℝ), (∀ x, F x ∈ Icc (-1 : ℝ) 1) ∧ F.restrict A = f) ∧
    (∀ f : C(A, ℝ), ∃ F : C(X, ℝ), F.restrict A = f) := by
  constructor
  · intro f hf
    exact f.exists_restrict_eq_forall_mem_of_closed hf ⟨0, by norm_num⟩ hA
  · intro f
    exact f.exists_restrict_eq hA

/-- Uniform convergence of continuous real-valued functions on any topological domain preserves
continuity of the limit. -/
@[book_ref "ext3E-lem-uniform-limit-continuity"]
theorem uniform_limit_continuous {X : Type*} [TopologicalSpace X]
    {F : ℕ → X → ℝ} {f : X → ℝ} (hF : ∀ n, Continuous (F n))
    (hlim : TendstoUniformly F f atTop) : Continuous f :=
  hlim.continuous (Frequently.of_forall hF)

/-- A continuous map from a closed subset of a normal space into a finite-dimensional Euclidean
space extends continuously to the whole space. -/
@[book_ref "ext3E-cor-tietze-finite"]
theorem tietze_extension_fin {X : Type*} [TopologicalSpace X] [T4Space X] {A : Set X}
    (hA : IsClosed A) {n : ℕ} (f : C(A, Fin n → ℝ)) :
    ∃ F : C(X, Fin n → ℝ), F.restrict A = f :=
  f.exists_restrict_eq hA

/-- Pointwise finite sums of a locally finite family of continuous real-valued functions are
continuous. The locally finite family is the family of closed supports. -/
@[book_ref "ext3E-lem-locally-finite-sum"]
theorem locally_finite_sum_continuous {ι X : Type*} [TopologicalSpace X]
    (f : ι → C(X, ℝ)) (h : LocallyFinite fun i => tsupport (f i)) :
    Continuous fun x => ∑ᶠ i, f i x := by
  classical
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨t, ht, htfin⟩ := h x
  let S : Finset ι := htfin.toFinset
  have hsupp : ∀ y ∈ t, Function.support (fun i => f i y) ⊆ (S : Set ι) := by
    intro y hy i hi
    have hiy : f i y ≠ 0 := hi
    have hyts : y ∈ tsupport (f i) := subset_closure hiy
    have himem : i ∈ {j | (tsupport (f j) ∩ t).Nonempty} :=
      ⟨y, ⟨hyts, hy⟩⟩
    exact htfin.mem_toFinset.mpr himem
  have heq : (fun y => ∑ᶠ i, f i y) =ᶠ[𝓝 x] fun y => ∑ i ∈ S, f i y := by
    filter_upwards [ht] with y hy
    exact finsum_eq_sum_of_support_subset _ (hsupp y hy)
  have hsum : Continuous fun y => ∑ i ∈ S, f i y := by
    exact continuous_finsetSum S fun i hi => (f i).continuous
  have hval : (∑ᶠ i, f i x) = ∑ i ∈ S, f i x :=
    finsum_eq_sum_of_support_subset _ (hsupp x (mem_of_mem_nhds ht))
  change Tendsto (fun y => ∑ᶠ i, f i y) (𝓝 x) (𝓝 (∑ᶠ i, f i x))
  have hsumAt := hsum.continuousAt (x := x)
  change Tendsto (fun y => ∑ i ∈ S, f i y) (𝓝 x) (𝓝 (∑ i ∈ S, f i x)) at hsumAt
  rw [← hval] at hsumAt
  exact Tendsto.congr' heq.symm hsumAt

/-- Every locally finite open cover of a normal space has a subordinate locally finite
partition of unity. -/
@[book_ref "ext3E-thm-partition-unity"]
theorem partition_of_unity {X ι : Type*} [TopologicalSpace X] [T4Space X]
    (U : ι → Set X) (hopen : ∀ i, IsOpen (U i)) (hlf : LocallyFinite U)
    (hcover : univ ⊆ ⋃ i, U i) : ∃ φ : PartitionOfUnity ι X, φ.IsSubordinate U := by
  exact PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ U hopen hlf hcover

/-- A normal space with a countable base embeds topologically into the Hilbert cube
`[0,1]^ℕ`. -/
@[book_ref "ext3E-thm-embedding"]
theorem exists_embedding_hilbert_cube {X : Type*} [TopologicalSpace X] [T4Space X]
    [SecondCountableTopology X] : ∃ e : X → ℕ → Set.Icc (0 : ℝ) 1, IsEmbedding e := by
  have hsep : SeparableSpace X := inferInstance
  exact @Metric.PiNatEmbed.exists_embedding_to_hilbert_cube X
    (TopologicalSpace.metrizableSpaceMetric X) hsep

/-- Normal spaces with a countable base are metrizable. -/
@[book_ref "ext3E-cor-metrizable"]
theorem normal_second_countable_metrizable {X : Type*} [TopologicalSpace X] [T4Space X]
    [SecondCountableTopology X] : MetrizableSpace X := inferInstance

/-- Urysohn's metrization theorem: a regular T₁ space with a countable base is metrizable. -/
@[book_ref "ext3E-thm-metrization"]
theorem urysohn_metrization {X : Type*} [TopologicalSpace X] [T1Space X] [RegularSpace X]
    [SecondCountableTopology X] : MetrizableSpace X := inferInstance

/-- A regular Lindelöf T₁ space is normal. -/
@[book_ref "ext3E-lem-regular-lindelof-normal"]
theorem regular_lindelof_normal {X : Type*} [TopologicalSpace X] [T1Space X]
    [RegularSpace X] [LindelofSpace X] : T4Space X := inferInstance

/-- The Urysohn-function criterion for normality: disjoint closed sets are separated by continuous
functions valued in `[0,1]` exactly when the space is normal. -/
theorem urysohn_function_iff_normal {X : Type*} [TopologicalSpace X] [T1Space X] :
    NormalSpace X ↔ ∀ A B : Set X, IsClosed A → IsClosed B → Disjoint A B →
      ∃ f : C(X, ℝ), EqOn f 0 A ∧ EqOn f 1 B ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · intro h A B hA hB hAB
    exact exists_continuous_zero_one_of_isClosed hA hB hAB
  · intro h
    refine ⟨fun A B hA hB hAB => ?_⟩
    obtain ⟨f, h0, h1, _⟩ := h A B hA hB hAB
    refine ⟨f ⁻¹' Iio (1 / 3), f ⁻¹' Ioi (2 / 3), ?_, ?_, ?_, ?_, ?_⟩
    · exact isOpen_Iio.preimage f.continuous
    · exact isOpen_Ioi.preimage f.continuous
    · intro x hx
      change f x ∈ Iio (1 / 3)
      rw [h0 hx]
      norm_num
    · intro x hx
      change f x ∈ Ioi (2 / 3)
      rw [h1 hx]
      norm_num
    · rw [Set.disjoint_left]
      intro x hx₁ hx₂
      simp only [Set.mem_preimage, mem_Iio, mem_Ioi] at hx₁ hx₂
      linarith

/-- Mathlib's one-point compactification is compact Hausdorff, and its original space is an open
dense subspace when that space is locally compact, Hausdorff, and noncompact. -/
theorem one_point_compactification_basics {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [NoncompactSpace X] : CompactSpace (OnePoint X) ∧ T2Space (OnePoint X) ∧
      IsOpenEmbedding ((↑) : X → OnePoint X) ∧ DenseRange ((↑) : X → OnePoint X) := by
  exact ⟨inferInstance, inferInstance, OnePoint.isOpenEmbedding_coe, OnePoint.denseRange_coe⟩

/-- Countably infinite discrete spaces embed in the Hilbert cube, while uncountable discrete spaces
cannot embed in its second-countable topology. -/
@[book_ref "ext3E-exer-hilbert-cube-discrete"]
theorem discrete_hilbert_cube_embedding :
    (∃ e : ℕ → ℕ → Set.Icc (0 : ℝ) 1, IsEmbedding e) ∧
    (∀ (X : Type*) [TopologicalSpace X] [DiscreteTopology X], ¬ Countable X →
      ¬ ∃ e : X → ℕ → Set.Icc (0 : ℝ) 1, IsEmbedding e) := by
  constructor
  · exact Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := ℕ)
  · intro X _ _ hunc ⟨e, he⟩
    have hs : SeparableSpace X :=
      @SecondCountableTopology.to_separableSpace X _ he.secondCountableTopology
    exact hunc ((TopologicalSpace.separableSpace_iff_countable).mp hs)

end RealAnalysis.SeparationAndMetrization

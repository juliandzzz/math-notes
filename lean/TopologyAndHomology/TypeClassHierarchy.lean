module

public import Mathlib
public meta import WebMeta



@[expose] public section

/-
Checked formal counterparts for the type-class hierarchy discussed in the extended note on
Lean and Mathlib. Claims about categorical equivalences, functorial adjunctions, or the
interpretation of every prose exercise are deliberately not replaced by proxy predicates. -/
namespace TopologyAndHomology.TypeClassHierarchy

/-! ## Classes, propositions, and definitional identification -/

/-- A structure class is data, while continuity is a proposition: the group structure is supplied
as an instance, while continuity appears as an explicit proof argument. -/
@[book_ref "ext3F-rem-classes"]
def classDataAndContinuityProp {G X Y : Type*} [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] (f : X → Y) (hf : Continuous f) : PProd (Group G) (Continuous f) :=
  ⟨inferInstance, hf⟩

/-- An ideal is definitionally a submodule of the ring over itself, so no equivalence or
transport is needed. -/
@[book_ref "ext3F-rem-defeq" "ext3F-exer-kernels"]
def idealAsSubmodule (R : Type*) [Ring R] (I : Ideal R) : Submodule R R := I

/-! ## The combined hierarchy recorded by the note -/

/-- The group, ideal, and metric-space forgetful chains coexist on their original carriers. -/
@[book_ref "ext3F-rem-hierarchy"]
def hierarchyWitness {G R X : Type*} [Group G] [Ring R] [MetricSpace X] (I : Ideal R) :
    Submodule R R × (Semigroup G × (Monoid G × DivInvMonoid G)) ×
      (UniformSpace X × TopologicalSpace X) :=
  (I, (inferInstance, (inferInstance, inferInstance)),
    (inferInstance, inferInstance))

/-! ## The algebraic hierarchy and explicit forgetting -/

@[instance_reducible] def groupToMonoid (G : Type*) [Group G] : Monoid G := inferInstance

@[instance_reducible] def groupToSemigroup (G : Type*) [Group G] : Semigroup G := inferInstance

@[instance_reducible] def groupToDivInvMonoid (G : Type*) [Group G] : DivInvMonoid G := inferInstance

@[instance_reducible] def commGroupToGroup (G : Type*) [CommGroup G] : Group G := inferInstance

@[instance_reducible] def fieldToCommRing (K : Type*) [Field K] : CommRing K := inferInstance

@[instance_reducible] def fieldUnitsAreGroup (K : Type*) [Field K] : Group Kˣ := inferInstance

/-- The exercise's instance-search answer paired with an explicit bundled forgetful map.
Unlike the group-to-monoid passage, forgetting scalar closure from a submodule to its
underlying additive subgroup is an operation on a bundled object, and is written explicitly
as `N.toAddSubgroup`; it is not a type-class inference step. -/
@[book_ref "ext3F-exer-forget"]
def forgetfulInferenceAndExplicitMap {G R M : Type*} [Group G] [Ring R]
    [AddCommGroup M] [Module R M] (N : Submodule R M) : Monoid G × AddSubgroup M :=
  (inferInstance, N.toAddSubgroup)

/-! ## Kernels and quotient facts -/

/-- The kernels have different ambient subobject types: a group kernel is a subgroup, while
a unital ring-homomorphism kernel is an ideal (closed under ambient ring multiplication). -/
@[book_ref "ext3F-exer-kernels"]
def kernelTypes {G H R S : Type*} [Group G] [Group H] [Ring R] [Ring S]
    (f : G →* H) (g : R →+* S) : Subgroup G × Ideal R :=
  (f.ker, RingHom.ker g)

def subgroupToSubmonoid {G : Type*} [Group G] (S : Subgroup G) : Submonoid G :=
  S.toSubmonoid

noncomputable def quotientKerEquivRange {G H : Type*} [Group G] [Group H]
    (φ : G →* H) : G ⧸ φ.ker ≃* φ.range :=
  QuotientGroup.quotientKerEquivRange φ

@[instance_reducible] def normalSubgroupQuotientGroup {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    Group (G ⧸ N) := inferInstance

/-! ## Modules and freeness -/

@[book_ref "ext3F-exer-free"]
theorem fieldModuleIsFree (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Module.Free K V := inferInstance

/-- `Module.Free R M` is exactly existence of a basis (here indexed by a subset of `M`).
The class stores a `Nonempty` basis witness: this is existence, not a distinguished or
canonical basis. -/
@[book_ref "ext3F-exer-free"]
theorem moduleFreeIffExistsBasis (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    Module.Free R M ↔ ∃ S : Set M, Nonempty (Module.Basis S R M) :=
  Module.free_iff_set R M

@[book_ref "ext3F-exer-free"]
theorem zmodTwoNotFree : ¬ Module.Free ℤ (ZMod 2) := by
  intro h
  have htorsionFree : Module.IsTorsionFree ℤ (ZMod 2) :=
    @Module.Free.instIsTorsionFree ℤ (ZMod 2) inferInstance inferInstance inferInstance h
  have hregular : IsRegular (2 : ℤ) :=
    isRegular_iff_ne_zero.mpr (by norm_num)
  have hinjective : Function.Injective (fun x : ZMod 2 => (2 : ℤ) • x) := by
    change IsSMulRegular (ZMod 2) (2 : ℤ)
    exact htorsionFree.isSMulRegular hregular
  have hzero : (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • (0 : ZMod 2) := by
    change (2 : ZMod 2) * 1 = (2 : ZMod 2) * 0
    rw [mul_one, mul_zero]
    exact ZMod.natCast_self 2
  have hone : (1 : ZMod 2) = 0 := hinjective hzero
  exact one_ne_zero hone

@[book_ref "ext3F-exer-free"]
theorem spanTwoIdealHasRankOneBasis :
    Nonempty (Module.Basis PUnit ℤ (Ideal.span ({2} : Set ℤ))) := by
  let I : Ideal ℤ := Ideal.span ({2} : Set ℤ)
  let x : I := ⟨2, Ideal.mem_span_singleton_self 2⟩
  apply (Module.Basis.basis_singleton_iff PUnit).2
  refine ⟨x, ?_, ?_⟩
  · intro hx
    have h : (2 : ℤ) = 0 := congrArg Subtype.val hx
    norm_num at h
  · intro y
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp y.property
    refine ⟨r, Subtype.ext ?_⟩
    change r * 2 = y.val
    exact hr

@[book_ref "ext3F-exer-free"]
theorem spanTwoIdealNotDirectSummand (J : Ideal ℤ) :
    ¬ IsCompl (Ideal.span ({2} : Set ℤ)) J := by
  intro h
  let I : Ideal ℤ := Ideal.span ({2} : Set ℤ)
  have hone : (1 : ℤ) ∈ I ⊔ J := by
    rw [h.sup_eq_top]
    simp
  rcases Submodule.mem_sup.mp hone with ⟨a, ha, b, hb, hab⟩
  have htwoI : (2 : ℤ) ∈ I := Ideal.mem_span_singleton_self 2
  have htwoB_I : (2 : ℤ) • b ∈ I := by
    have hmul : b • (2 : ℤ) ∈ I := I.smul_mem b htwoI
    simpa [smul_eq_mul, mul_comm] using hmul
  have htwoB_J : (2 : ℤ) • b ∈ J := J.smul_mem 2 hb
  have htwoB_bot : (2 : ℤ) • b ∈ (⊥ : Submodule ℤ ℤ) := by
    rw [← h.inf_eq_bot]
    exact ⟨htwoB_I, htwoB_J⟩
  have hbzero : b = 0 := by
    have hmul : (2 : ℤ) * b = 0 := by simpa [zsmul_eq_mul] using htwoB_bot
    rcases mul_eq_zero.mp hmul with htwo | hbzero
    · norm_num at htwo
    · exact hbzero
  have honeI : (1 : ℤ) ∈ I := by
    rw [← hab, hbzero, add_zero]
    exact ha
  have hdiv : (2 : ℤ) ∣ (1 : ℤ) := Ideal.mem_span_singleton.mp honeI
  norm_num at hdiv

/-! ## Topological structure -/

@[instance_reducible] def metricToUniformSpace (X : Type*) [MetricSpace X] : UniformSpace X := inferInstance

@[instance_reducible] def metricToTopologicalSpace (X : Type*) [MetricSpace X] : TopologicalSpace X := inferInstance

@[instance_reducible] def uniformToTopologicalSpace (X : Type*) [UniformSpace X] : TopologicalSpace X :=
  inferInstance

theorem continuousComposition {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : X → Y) (g : Y → Z) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => g (f x) := hg.comp hf

theorem arctanEmbedding : Topology.IsEmbedding Real.arctan := by
  have hsubtype : Topology.IsEmbedding (Real.tanOrderIso.symm.toHomeomorph : ℝ →
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    Real.tanOrderIso.symm.toHomeomorph.isEmbedding
  convert Topology.IsEmbedding.subtypeVal.comp hsubtype using 1
  ext x
  rfl



/-! Untagged gaps: the bundled categories `Met_cont` and `Top`, their forgetful functor, and
the claim that it is not an equivalence are not modeled here. The same-topology arctangent
metrics from Part V Chapter 1 are also not compared as separate bundled metrics, so their
different Cauchy-sequence and uniform-continuity behavior remains unformalized. The instance
chain and continuity-composition theorem below do not establish those categorical or metric
claims. -/

/-- The instance chain preserves the carrier type: both inferred structures are on `X`;
continuity composition requires only topologies, not metrics. The stronger exercise-level
claims comparing Cauchy sequences and uniform continuity for distinct metrics are not asserted
here unless an explicit example is formalized. -/
def metricInstanceChain {X : Type*} [MetricSpace X] : UniformSpace X × TopologicalSpace X :=
  (inferInstance, inferInstance)

end TopologyAndHomology.TypeClassHierarchy

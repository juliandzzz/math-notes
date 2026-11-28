module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UniformSpace.Basic
public import Mathlib.Topology.Basic
public import Mathlib
public meta import WebMeta


/-
Copyright: Part III notes.
-/


@[expose]
public section

/-!
# The structure hierarchy in Lean

The checked content of Note F, *The Hierarchy in Lean and Mathlib*. Every
displayed region of the note is a region of this file, so each claim the prose
makes about what Lean accepts is a claim `lake build` has verified.

The notes of Part III are about structures and structure-preserving maps. In
mathlib a structure is a *type class*: the data and the axioms are fields of a
class, an instance is a term of that class for a particular type, and
"forgetting structure" is the anonymous instance from a stronger class to a
weaker one. The declarations below are deliberately small; each one is a
statement about the shape of the hierarchy rather than a theorem of algebra.
-/

namespace TopologyAndHomology.StructuralSynthesis

/-! ## The group ladder as class extension -/

-- BEGIN: co3-hierarchy-chain
/-- A group is a monoid: the forgetful step is an instance, not a coercion of
structures. -/
example (G : Type*) [Group G] : Monoid G := inferInstance

/-- A group is a semigroup, two steps down the ladder. -/
example (G : Type*) [Group G] : Semigroup G := inferInstance

/-- An abelian group is a group. -/
example (G : Type*) [CommGroup G] : Group G := inferInstance

/-- A group carries a `DivInvMonoid` structure, which is where the inverse and
the division operation live in this library. -/
example (G : Type*) [Group G] : DivInvMonoid G := inferInstance
-- END: co3-hierarchy-chain

/-! ## Kernels land in the right subobject type -/

-- BEGIN: co3-hierarchy-maps
/-- The kernel of a group homomorphism is a subgroup. -/
example {G H : Type*} [Group G] [Group H] (f : G →* H) : Subgroup G := f.ker

/-- Every subgroup is a submonoid, by the forgetful instance `toSubmonoid`. -/
example {G : Type*} [Group G] (S : Subgroup G) : Submonoid G := S.toSubmonoid

/-- The kernel of a unital ring homomorphism is a two-sided ideal (not merely an additive subgroup). -/
example {R S : Type*} [Ring R] [Ring S] (f : R →+* S) : Ideal R := RingHom.ker f

/-- An ideal of `R` *is* an `R`-submodule of `R`: the coercion below is the
definitional equality that makes the two theories the same in this library. -/
example (R : Type*) [Ring R] (I : Ideal R) : Submodule R R := I
-- END: co3-hierarchy-maps

/-! ## Quotients and the first isomorphism theorem -/

-- BEGIN: co3-hierarchy-quotient
/-- Noether's first isomorphism theorem, as a group isomorphism out of the
quotient by the kernel. -/
noncomputable example {G H : Type*} [Group G] [Group H] (φ : G →* H) :
    G ⧸ φ.ker ≃* φ.range :=
  QuotientGroup.quotientKerEquivRange φ

/-- The quotient by a normal subgroup is again a group. -/
example {G : Type*} [Group G] (N : Subgroup G) [N.Normal] : Group (G ⧸ N) :=
  inferInstance
-- END: co3-hierarchy-quotient

/-! ## Modules: one class, two regimes -/

-- BEGIN: co3-hierarchy-modules
/-- Over a field, a module is a vector space, and this library has no separate
`VectorSpace` class: the same `Module` class is used for both. -/
example (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Module K V := inferInstance

/-- Over a *division ring* every module is free — in this library that is an
instance (`Module.Free.of_divisionRing`), so a basis is available without a
hypothesis. -/
example (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    Module.Free K V := inferInstance

/-- A field is a commutative ring; the multiplicative group of units is where
invertibility is recorded. -/
example (K : Type*) [Field K] : CommRing K := inferInstance

example (K : Type*) [Field K] : Group Kˣ := inferInstance
-- END: co3-hierarchy-modules

/-! ## Spaces: metric, uniform, topological as a chain of instances -/

-- BEGIN: co3-hierarchy-spaces
/-- A metric space is a uniform space: the uniformity is derived from the
metric, not assumed. -/
example (X : Type*) [MetricSpace X] : UniformSpace X := inferInstance

/-- A metric space is a topological space, again by an instance. -/
example (X : Type*) [MetricSpace X] : TopologicalSpace X := inferInstance

/-- Continuity composes: this is the statement that continuous maps, and not
merely the spaces, form a category once the topology is fixed. -/
example {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : X → Y) (g : Y → Z) (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => g (f x) := hg.comp hf
-- END: co3-hierarchy-spaces

end TopologyAndHomology.StructuralSynthesis



@[expose] public section

namespace TopologyAndHomology.StructuralSynthesis

open CategoryTheory CategoryTheory.Limits

universe u

/-- The free module on a type is left adjoint to the underlying-set functor. -/
@[book_ref "co3-prop-syn-free-module"]
noncomputable def freeModule_adjunction (R : Type u) [Ring R] :
    ModuleCat.free R ⊣ CategoryTheory.forget (ModuleCat.{u} R) :=
  ModuleCat.adj R

/-- The indiscrete-topology functor is right adjoint to forgetting topology. -/
@[book_ref "co3-prop-top-indiscrete-adjunction"]
def indiscreteTopology_rightAdjunction :
    CategoryTheory.forget TopCat.{u} ⊣ TopCat.trivial :=
  TopCat.adj₂

/-- In `TopCat`, monomorphisms are exactly the injective maps and
epimorphisms are exactly the surjective maps. -/
@[book_ref "co3-thm-syn-top-mono-epi"]
theorem top_mono_iff_injective_and_epi_iff_surjective
    {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (Mono f ↔ Function.Injective f) ∧ (Epi f ↔ Function.Surjective f) := by
  exact ⟨TopCat.mono_iff_injective f, TopCat.epi_iff_surjective f⟩

/-- In `TopCat`, monomorphisms are exactly the injective maps. -/
@[book_ref "co3-prop-syn-mono"]
theorem top_mono_iff_injective {X Y : TopCat.{u}} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f :=
  TopCat.mono_iff_injective f

/-- In `GrpCat`, monomorphisms are exactly the injective homomorphisms. -/
@[book_ref "co3-prop-syn-mono"]
theorem group_mono_iff_injective {G H : GrpCat.{u}} (f : G ⟶ H) :
    Mono f ↔ Function.Injective f :=
  GrpCat.mono_iff_injective f

/-- In the category of sets, monomorphisms are exactly the injective functions. -/
@[book_ref "co3-prop-syn-mono"]
theorem set_mono_iff_injective {X Y : Type u} (f : X ⟶ Y) :
    Mono f ↔ Function.Injective f :=
  CategoryTheory.mono_iff_injective f

/-- The forgetful functor from topological spaces to sets is faithful. -/
@[book_ref "co3-prop-syn-forgetful"]
theorem topForgetful_isFaithful :
    (CategoryTheory.forget TopCat.{u}).Faithful := inferInstance

/-- The forgetful functor from modules to sets is faithful. -/
@[book_ref "co3-prop-syn-forgetful"]
theorem moduleForgetful_isFaithful (R : Type u) [Ring R] :
    (CategoryTheory.forget (ModuleCat.{u} R)).Faithful := inferInstance

/-- The forgetful functor from groups to sets is faithful. -/
@[book_ref "co3-prop-syn-forgetful"]
theorem groupForgetful_isFaithful :
    (CategoryTheory.forget GrpCat.{u}).Faithful := inferInstance

/-- The forgetful functor from unital rings to sets is faithful. -/
@[book_ref "co3-prop-syn-forgetful"]
theorem ringForgetful_isFaithful :
    (CategoryTheory.forget RingCat.{u}).Faithful := inferInstance

/-- A module-category monomorphism is injective. -/
@[book_ref "co3-prop-syn-mono"]
theorem module_mono_iff_injective {R : Type u} [Ring R]
    {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    Mono f ↔ Function.Injective f :=
  ModuleCat.mono_iff_injective f

/-- In the category of modules, a morphism that is both mono and epi is an isomorphism. -/
@[book_ref "co3-thm-syn-mono-epi"]
theorem module_mono_epi_isIso {R : Type u} [Ring R]
    {M N : ModuleCat.{u} R} (f : M ⟶ N) (hm : Mono f) (he : Epi f) : IsIso f := by
  have hbij : Function.Bijective f :=
    ⟨(ModuleCat.mono_iff_injective f).mp hm,
      (ModuleCat.epi_iff_surjective f).mp he⟩
  exact (LinearEquiv.ofBijective f.hom hbij).toModuleIso.isIso_hom

/-- In the category of sets, a morphism that is both mono and epi is an isomorphism. -/
@[book_ref "co3-thm-syn-mono-epi"]
theorem set_mono_epi_isIso {X Y : Type u} (f : X ⟶ Y)
    (hm : Mono f) (he : Epi f) : IsIso f := by
  apply (CategoryTheory.isIso_iff_bijective f).2
  exact ⟨(CategoryTheory.mono_iff_injective f).mp hm,
    (CategoryTheory.epi_iff_surjective f).mp he⟩

/-- In the category of groups, a morphism that is both mono and epi is an isomorphism. -/
@[book_ref "co3-thm-syn-mono-epi"]
theorem group_mono_epi_isIso {G H : GrpCat.{u}} (f : G ⟶ H)
    (hm : Mono f) (he : Epi f) : IsIso f := by
  apply ConcreteCategory.isIso_iff_bijective f |>.2
  exact ⟨(GrpCat.mono_iff_injective f).mp hm,
    (GrpCat.epi_iff_surjective f).mp he⟩

/-- A zero function from `ℤ` to `ℤ` is not a unital ring homomorphism. -/
@[book_ref "co3-ex-syn-morphisms"]
theorem no_zero_unital_integerRingHom :
    ¬ ∃ f : ℤ →+* ℤ, ∀ n, f n = 0 := by
  rintro ⟨f, h⟩
  have h01 : (0 : ℤ) = 1 := (h 1).symm.trans f.map_one
  exact Int.zero_ne_one h01

/-- The rational inclusion into the reals is not epic in `TopCat`. -/
@[book_ref "co3-ex-syn-hausdorff-epi"]
theorem ratInclusion_not_epi_in_Top :
    ¬ Epi (TopCat.ofHom ⟨algebraMap ℚ ℝ, continuous_algebraMap ℚ ℝ⟩) := by
  let f : TopCat.of ℚ ⟶ TopCat.of ℝ :=
    TopCat.ofHom ⟨algebraMap ℚ ℝ, continuous_algebraMap ℚ ℝ⟩
  intro hf
  obtain ⟨q, hq⟩ := (TopCat.epi_iff_surjective f).mp hf (Real.sqrt 2)
  exact irrational_sqrt_two ⟨q, by simpa [f] using hq⟩

/-- Continuous maps from `ℝ` to a Hausdorff space are determined by their
values on the rational subspace. -/
@[book_ref "co3-ex-syn-hausdorff-epi"]
theorem ratDense_hom_ext_hausdorff {Z : Type} [TopologicalSpace Z] [T2Space Z]
    (f g : TopCat.of ℝ ⟶ TopCat.of Z)
    (h : ∀ q : ℚ, f (q : ℝ) = g (q : ℝ)) : f = g := by
  apply TopCat.hom_ext
  have hfun : (f.hom : ℝ → Z) = g.hom :=
    Continuous.ext_on Rat.isDenseEmbedding_coe_real.dense f.hom.continuous g.hom.continuous
      (fun x hx => by
        rcases hx with ⟨q, rfl⟩
        exact h q)
  exact ContinuousMap.ext fun x => congrFun hfun x

/-- A map is short when it does not increase distance. -/
def IsShortMap {X Y : Type*} (dX : MetricSpace X) (dY : MetricSpace Y)
    (f : X → Y) : Prop :=
  ∀ x y, dY.toDist.dist (f x) (f y) ≤ dX.toDist.dist x y

/-- Mathlib's metric on a product is the maximum of the factor metrics. -/
@[book_ref "co3-prop-syn-products"]
theorem productMetric_dist_eq_max {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (p q : X × Y) :
    dist p q = max (dist p.1 q.1) (dist p.2 q.2) :=
  Prod.dist_eq

/-- The maximum metric is the only metric on a product for which both projections
and every pairing of short maps are short. -/
@[book_ref "co3-exer-syn-products"]
theorem metricProductDistance_unique {X Y : Type u} [MetricSpace X] [MetricSpace Y]
    (d : MetricSpace (X × Y))
    (hfst : ∀ p q : X × Y, dist p.1 q.1 ≤ d.toDist.dist p q)
    (hsnd : ∀ p q : X × Y, dist p.2 q.2 ≤ d.toDist.dist p q)
    (hpair : ∀ {Z : Type u} (dZ : MetricSpace Z) (f : Z → X) (g : Z → Y),
      IsShortMap dZ inferInstance f → IsShortMap dZ inferInstance g →
      ∀ z z', d.toDist.dist (f z, g z) (f z', g z') ≤ dZ.toDist.dist z z') :
    ∀ p q : X × Y, d.toDist.dist p q = max (dist p.1 q.1) (dist p.2 q.2) := by
  intro p q
  apply le_antisymm
  · let dProd : MetricSpace (X × Y) := Prod.metricSpaceMax
    have hfstShort : IsShortMap dProd inferInstance (Prod.fst : X × Y → X) := by
      intro a b
      rw [Prod.dist_eq]
      exact le_max_left _ _
    have hsndShort : IsShortMap dProd inferInstance (Prod.snd : X × Y → Y) := by
      intro a b
      rw [Prod.dist_eq]
      exact le_max_right _ _
    simpa [Prod.dist_eq, dProd] using
      hpair dProd Prod.fst Prod.snd hfstShort hsndShort p q
  · exact max_le (hfst p q) (hsnd p q)

/-- The initial unital ring is the integer ring. -/
@[book_ref "co3-syn-zero-object"]
def intRing_isInitial : IsInitial (RingCat.of.{0} ℤ) :=
  IsInitial.ofUnique (h := fun R =>
    ⟨⟨RingCat.ofHom (Int.castRingHom R)⟩, fun f =>
      RingCat.hom_ext (RingHom.ext_int f.hom (Int.castRingHom R))⟩)

/-- The zero ring is terminal among unital rings. -/
@[book_ref "co3-syn-zero-object"]
def zeroRing_isTerminal : IsTerminal (RingCat.of.{0} PUnit) :=
  IsTerminal.ofUniqueHom
    (fun R => RingCat.ofHom ⟨1, rfl, by simp⟩)
    (fun R f => by
      apply RingCat.hom_ext
      ext x)

/-- The category of sets has no zero object. -/
@[book_ref "co3-exer-syn-epi"]
theorem setCategory_hasNoZeroObject : ¬ ∃ X : Type u, IsZero X := by
  rintro ⟨X, hX⟩
  let i : PUnit ⟶ X := hX.from_ _
  let t : X ⟶ PEmpty := hX.to_ _
  exact PEmpty.elim ((i ≫ t) PUnit.unit)

/-- The category of topological spaces has no zero object. -/
@[book_ref "co3-exer-syn-epi"]
theorem topCategory_hasNoZeroObject : ¬ ∃ X : TopCat.{0}, IsZero X := by
  rintro ⟨X, hX⟩
  let i : TopCat.of PUnit ⟶ X := hX.from_ _
  let t : X ⟶ TopCat.of PEmpty := hX.to_ _
  exact PEmpty.elim ((i ≫ t) PUnit.unit)

/-- The category of unital rings has no zero object. -/
@[book_ref "co3-syn-zero-object"]
theorem ringCat_hasNoZeroObject : ¬ ∃ X : RingCat.{0}, IsZero X := by
  rintro ⟨X, hX⟩
  let i : RingCat.of.{0} PUnit ⟶ X := hX.from_ _
  let t : X ⟶ RingCat.of.{0} ℤ := hX.to_ _
  let f : RingCat.of.{0} PUnit ⟶ RingCat.of.{0} ℤ := i ≫ t
  have h01 : (0 : ℤ) = 1 := by
    calc
      0 = f.hom 0 := by simp
      _ = f.hom 1 := congrArg f.hom (Subsingleton.elim _ _)
      _ = 1 := by simp
  exact Int.zero_ne_one h01

/-- The usual integer subring of `ℚ` is not closed under multiplication
by arbitrary rational scalars: multiplying `2` by `1/3` leaves it. -/
@[book_ref "co3-ex-syn-z-in-q"]
theorem intCast_two_mul_third_not_integer :
    (2 : ℚ) * (1 / 3) ∉ Set.range (Int.castRingHom ℚ) := by
  rintro ⟨n, hn⟩
  have hnq : (2 : ℚ) / 3 = (n : ℚ) := by
    calc
      (2 : ℚ) / 3 = (2 : ℚ) * (1 / 3) := by ring
      _ = (Int.castRingHom ℚ) n := hn.symm
      _ = (n : ℚ) := rfl
  have hq : (3 : ℚ) * (n : ℚ) = 2 := by
    rw [← hnq]
    norm_num
  have hi : (3 : ℤ) * n = 2 := by exact_mod_cast hq
  omega

/-- The ideal generated in `ℚ` by the image of `ℤ` is the whole field. -/
@[book_ref "co3-exer-syn-z-in-q"]
theorem ideal_generated_by_integer_image_eq_top :
    Ideal.span (Set.range (Int.castRingHom ℚ)) = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  exact Ideal.subset_span ⟨1, by simp⟩

end TopologyAndHomology.StructuralSynthesis

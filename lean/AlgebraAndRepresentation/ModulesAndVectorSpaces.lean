module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib
public meta import WebMeta


/-
Copyright: Part III notes.
-/


@[expose]
public section

/-!
# Modules, bases, duality, tensor products and operators

The Lean companion to Units 3 and 4 of Part III. Each marked region is displayed
in the textbook by `#lean-source` and `#lean-snippet`:

* `co3-modules` — the span, kernels, quotients and the first isomorphism
  theorem for modules;
* `co3-bases` — bases, finite dimension, the rank–nullity theorem;
* `co3-dual` — the dual basis, the dimension of the dual, the transpose;
* `co3-tensor` — the tensor product and its universal property;
* `co3-operators` — eigenspaces, the diagonalisation criterion in the form of the
  sum of the eigenspaces, and the real spectral theorem.

The declarations are mathlib's theorems restated under the names used in the
notes, so that the informal and the formal statement can be compared line by
line; none of them is a new proof.
-/

namespace AlgebraAndRepresentation.ModulesAndVectorSpaces

open _root_.Submodule

/-! ## Modules, submodules and quotients -/

-- BEGIN: co3-modules
section Modules

variable {R M N : Type*} [Ring R]
  [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- The span is the least submodule containing a set: `span R s ≤ p` exactly when
`s ⊆ p`. This is the intersection description of the span. -/
theorem span_le_iff {s : Set M} {p : Submodule R M} :
    Submodule.span R s ≤ p ↔ s ⊆ p :=
  Submodule.span_le

/-- The quotient map `M → M ⧸ p` has kernel exactly `p`: the exactness of
`0 → p → M → M ⧸ p → 0` at the middle term. -/
theorem ker_mkQ (p : Submodule R M) : LinearMap.ker p.mkQ = p :=
  Submodule.ker_mkQ p

/-- First isomorphism theorem for modules. No hypothesis on `R` and no
finiteness: this part of the theory survives over an arbitrary ring. -/
noncomputable def quotKerEquivRange (f : M →ₗ[R] N) :
    (M ⧸ LinearMap.ker f) ≃ₗ[R] LinearMap.range f :=
  LinearMap.quotKerEquivRange f

end Modules
-- END: co3-modules

/-! ## Bases, finite dimension, rank–nullity -/

-- BEGIN: co3-bases
section Bases

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]

/-- A finite-dimensional space has a basis indexed by `Fin (finrank K V)`; the
existence needs `K` to be a field. -/
noncomputable def finBasis [FiniteDimensional K V] :
    Module.Basis (Fin (Module.finrank K V)) K V :=
  Module.finBasis K V

/-- Any two bases of a finite-dimensional space have the same cardinality, namely
`finrank`: the Steinitz exchange conclusion as mathlib records it. -/
theorem finrank_eq_card_basis [FiniteDimensional K V] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K V) : Module.finrank K V = Fintype.card ι :=
  Module.finrank_eq_card_basis b

/-- Rank–nullity: `dim (range f) + dim (ker f) = dim V` for a linear map of
finite-dimensional vector spaces. -/
theorem finrank_range_add_finrank_ker [FiniteDimensional K V] [FiniteDimensional K W]
    (f : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f) =
      Module.finrank K V :=
  LinearMap.finrank_range_add_finrank_ker f

end Bases
-- END: co3-bases

/-! ## The dual space -/

-- BEGIN: co3-dual
section Dual

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]

/-- A basis of a finite-dimensional space gives a basis of the dual space. The
instance argument `[Finite ι]` is exactly the finiteness that the spanning
argument uses; in infinite dimension the coordinate functionals are independent
but do not span. -/
@[book_ref "co3-thm-dual-basis"]
noncomputable def dualBasis [FiniteDimensional K V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι K V) : Module.Basis ι K (Module.Dual K V) :=
  b.dualBasis

/-- In finite dimension the dual space has the same dimension as the space. -/
@[book_ref "co3-thm-dual-basis"]
theorem finrank_dual_eq [FiniteDimensional K V] :
    Module.finrank K (Module.Dual K V) = Module.finrank K V :=
  Subspace.dual_finrank_eq

/-- The transpose of a linear map, by precomposition of functionals; its matrix in
dual bases is the transpose matrix. -/
@[book_ref "co3-def-dual"]
def dualMap (f : V →ₗ[K] W) : Module.Dual K W →ₗ[K] Module.Dual K V :=
  f.dualMap

end Dual
-- END: co3-dual

/-! ## The tensor product -/

-- BEGIN: co3-tensor
section Tensor

variable {R M N P : Type*} [CommRing R]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module R M] [Module R N] [Module R P]

open scoped TensorProduct

/-- The universal bilinear map `M × N → M ⊗[R] N`, bundled as a linear map in the
first variable with values in linear maps in the second. -/
def tmul : M →ₗ[R] N →ₗ[R] M ⊗[R] N :=
  TensorProduct.mk R M N

/-- The universal property of the tensor product: bilinear maps `M × N → P` are
the same thing as linear maps `M ⊗[R] N → P`. -/
noncomputable def liftEquiv :
    (M →ₗ[R] N →ₗ[R] P) ≃ₗ[R] (M ⊗[R] N →ₗ[R] P) :=
  TensorProduct.lift.equiv (RingHom.id R) M N P

/-- The unit of the tensor product: `R ⊗[R] M ≅ M`, with inverse `m ↦ 1 ⊗ₜ m`. -/
noncomputable def lid : R ⊗[R] M ≃ₗ[R] M :=
  TensorProduct.lid R M

end Tensor
-- END: co3-tensor

/-! ## Operators, eigenspaces, the spectral theorem -/

-- BEGIN: co3-operators
section Operators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The eigenspace of `f` for `μ` is the kernel of `f - μ • 1`: the eigenvalue
condition is non-injectivity of `f - μ • 1`, and in finite dimension that is
non-invertibility. -/
theorem eigenspace_eq_ker (f : Module.End K V) (μ : K) :
    f.eigenspace μ = LinearMap.ker (f - μ • 1) :=
  Module.End.genEigenspace_one

/-- The diagonalisation criterion as the sum of the eigenspaces: an operator
satisfying a square-free polynomial equation has eigenspaces that span the space.
Over an algebraically closed field this says that the operator is diagonalisable. -/
theorem iSup_eigenspace_eq_top [FiniteDimensional K V] [IsAlgClosed K]
    {f : Module.End K V} {p : Polynomial K} (hp : Squarefree p)
    (hpf : Polynomial.aeval f p = 0) : ⨆ μ : K, f.eigenspace μ = ⊤ :=
  (Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp hpf).iSup_eigenspace_eq_top

end Operators

section Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The real spectral theorem: a self-adjoint operator on a finite-dimensional
real inner product space has an orthonormal basis of eigenvectors. The hypotheses
are the inner product, self-adjointness and finite dimension. -/
theorem exists_orthonormalBasis_eigenvectors (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
      (μ : Fin (Module.finrank ℝ E) → ℝ),
      ∀ i, Module.End.HasEigenvector T (μ i) (b i) :=
  ⟨hT.eigenvectorBasis rfl, hT.eigenvalues rfl,
    fun i => hT.hasEigenvector_eigenvectorBasis rfl i⟩

end Spectral
-- END: co3-operators

universe u v w t

open scoped TensorProduct
open Module Submodule

/-! # Modules and vector spaces -/

/-- An abelian group with a unital left action of a ring. -/
@[book_ref "co3-def-module"]
abbrev LeftModule (R M : Type*) [Ring R] [AddCommGroup M] := Module R M

/-- A vector space is a module over a field. -/
@[book_ref "co3-def-vector-space"]
abbrev VectorSpace (K V : Type*) [Field K] [AddCommGroup V] := Module K V

/-- Every abelian group has a unique compatible integer-module structure. -/
@[book_ref "co3-prop-z-modules", book_ref "co3-exer-mod-zaction"]
theorem int_module_structure_unique (A : Type*) [AddCommGroup A] :
    ∃! (_ : Module ℤ A), True := by
  refine ⟨inferInstance, trivial, ?_⟩
  intro other _
  exact AddCommGroup.uniqueIntModule.uniq other

/-- Additive homomorphisms between abelian groups are exactly integer-linear maps. -/
@[book_ref "co3-prop-z-modules", book_ref "co3-exer-mod-zaction"]
def intLinearEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] :
    (A →+ B) ≃ (A →ₗ[ℤ] B) where
  toFun := AddMonoidHom.toIntLinearMap
  invFun := LinearMap.toAddMonoidHom
  left_inv f := by ext x; rfl
  right_inv f := by ext x; rfl

/-- In the forced integer action, twice a vector is its sum with itself. -/
@[book_ref "co3-exer-mod-zaction"]
theorem int_module_two_smul {A : Type*} [AddCommGroup A] (a : A) :
    ((1 + 1 : ℤ) • a) = a + a := by
  rw [show (1 + 1 : ℤ) = 2 by norm_num, two_smul]

/-- The forgetful functor identifies integer modules with abelian groups. -/
@[book_ref "co3-prop-z-modules"]
theorem intModuleForgetfulIsEquivalence :
    (CategoryTheory.forget₂ (ModuleCat ℤ) AddCommGrpCat).IsEquivalence :=
  ModuleCat.forget₂AddCommGroupIsEquivalence

/-- The subgroup of even integers has no direct-sum complement in the integers. -/
@[book_ref "co3-ex-two-z-not-summand"]
theorem even_integers_not_a_direct_summand :
    ¬ ∃ C : Submodule ℤ ℤ,
      IsCompl (Submodule.span ℤ ({(2 : ℤ)} : Set ℤ)) C := by
  rintro ⟨C, hC⟩
  let P : Submodule ℤ ℤ := Submodule.span ℤ ({(2 : ℤ)} : Set ℤ)
  have h1mem : (1 : ℤ) ∈ P ⊔ C := by
    rw [hC.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := (Submodule.mem_sup).mp h1mem
  have h2P : (2 : ℤ) • b ∈ P := by
    have h21 : (2 : ℤ) • (1 : ℤ) ∈ P := by
      change (2 : ℤ) ∈ P
      exact Submodule.subset_span (by simp)
    have ha2 : (2 : ℤ) • a ∈ P := P.smul_mem _ ha
    have hcalc : (2 : ℤ) • b = (2 : ℤ) • (1 : ℤ) - (2 : ℤ) • a := by
      calc
        _ = (2 : ℤ) • (a + b) - (2 : ℤ) • a := by rw [smul_add]; abel
        _ = _ := by rw [hab]
    rw [hcalc]
    exact P.sub_mem h21 ha2
  have h2C : (2 : ℤ) • b ∈ C := C.smul_mem _ hb
  have hb0 : b = 0 := by
    have hz : (2 : ℤ) * b = 0 := by
      simpa using (Submodule.disjoint_def.mp hC.disjoint _ h2P h2C)
    omega
  have h1P : (1 : ℤ) ∈ P := by
    have hab' := hab
    rw [hb0, add_zero] at hab'
    rw [← hab']
    exact ha
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1P
  have hmul : c * 2 = 1 := by simpa using hc
  omega

set_option linter.style.haveILetI false
/-- The additive group of integers admits no vector-space structure over any field. -/
@[book_ref "co3-ex-z-not-vector-space"]
theorem int_has_no_field_module_structure (K : Type*) [Field K] :
    ¬ Nonempty (Module K ℤ) := by
  rintro ⟨hK⟩
  haveI : Module K ℤ := hK
  by_cases h2 : (2 : K) = 0
  · have hm : (2 : K) • (1 : ℤ) = 0 := by rw [h2]; simp
    have hz : (1 : ℤ) + 1 = 0 := by
      rw [two_smul] at hm
      exact hm
    norm_num at hz
  · let c : K := (2 : K)⁻¹
    have hc : (2 : K) * c = 1 := by dsimp [c]; exact mul_inv_cancel₀ h2
    have hmul : (2 : K) • (c • (1 : ℤ)) = (1 : ℤ) := by
      rw [← mul_smul, hc, one_smul]
    let z : ℤ := c • (1 : ℤ)
    have heq : (1 : ℤ) = z + z := by
      have hz : z + z = (1 : ℤ) := by
        rw [← (two_smul (R := K) (x := z))]
        simpa [z] using hmul
      exact hz.symm
    omega
set_option linter.style.haveILetI true

/-- A submodule, represented by a subset closed under the module operations. -/
@[book_ref "co3-def-submodule"]
abbrev ModuleSubmodule (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] := Submodule R M

/-- The span of a set, as the least submodule containing it. -/
@[book_ref "co3-def-span"]
noncomputable abbrev moduleSpan (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] (s : Set M) : Submodule R M := Submodule.span R s

/-- Membership in a span is precisely a finite linear combination of its generators. -/
@[book_ref "co3-lem-span-combinations"]
theorem span_membership_iff_finite_linear_combination {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] (S : Set M) (x : M) :
    x ∈ Submodule.span R S ↔
      ∃ c : S →₀ R, Finsupp.linearCombination R (↑) c = x :=
  Finsupp.mem_span_iff_linearCombination (R := R) S x

/-- A basis is a linearly independent spanning family. -/
@[book_ref "co3-def-basis"]
abbrev ModuleBasis (ι R V : Type*) [Ring R] [AddCommGroup V] [Module R V] := Module.Basis ι R V

/-- Dimension of a finite-dimensional vector space. -/
@[book_ref "co3-def-dimension"]
noncomputable abbrev dimension (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] : ℕ := Module.finrank K V

/-- Rank of a linear map between finite-dimensional vector spaces. -/
@[book_ref "co3-def-dimension"]
noncomputable abbrev rank {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (T : V →ₗ[K] W) : ℕ := Module.finrank K (LinearMap.range T)

/-- Nullity of a linear map between finite-dimensional vector spaces. -/
@[book_ref "co3-def-dimension"]
noncomputable abbrev nullity {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W] [FiniteDimensional K V] [FiniteDimensional K W] (T : V →ₗ[K] W) : ℕ := Module.finrank K (LinearMap.ker T)

/-- A linear map between modules. -/
@[book_ref "co3-def-kernel-image"]
abbrev ModuleHom (R M N : Type*) [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] := M →ₗ[R] N

/-- The quotient module by a submodule. -/
@[book_ref "co3-def-module-quotient"]
abbrev ModuleQuotient {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (N : Submodule R M) := M ⧸ N

/-- The quotient map is surjective and has the submodule as its kernel. -/
@[book_ref "co3-def-module-quotient"]
theorem quotientMap_surjective_and_kernel {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (N : Submodule R M) : Function.Surjective N.mkQ ∧ LinearMap.ker N.mkQ = N := by
  exact ⟨N.mkQ_surjective, Submodule.ker_mkQ N⟩

/-- Every map vanishing on a submodule factors uniquely through the quotient. -/
@[book_ref "co3-thm-module-quotient-universal"]
theorem quotient_universal_property {R M P : Type*} [Ring R] [AddCommGroup M] [AddCommGroup P] [Module R M] [Module R P] (N : Submodule R M) (f : M →ₗ[R] P) (hN : N ≤ LinearMap.ker f) : ∃! g : (M ⧸ N) →ₗ[R] P, g.comp N.mkQ = f := by
  refine ⟨N.liftQ f hN, ?_, ?_⟩
  · exact Submodule.liftQ_mkQ (p := N) f hN
  · intro g hg
    ext m
    have hgm : g (N.mkQ m) = f m := by
      have h := congrArg (fun F : M →ₗ[R] P => F m) hg
      simpa using h
    calc
      g (N.mkQ m) = f m := hgm
      _ = N.liftQ f hN (N.mkQ m) := by simp

/-- A linear map is injective exactly when its kernel is zero. -/
@[book_ref "co3-def-kernel-image"]
theorem injective_iff_kernel_eq_bot {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N) : Function.Injective f ↔ LinearMap.ker f = ⊥ := by
  constructor
  · intro hf
    apply Submodule.ext
    intro x
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hx
      exact hf (by simpa using hx)
    · intro hx
      simp [hx]
  · intro hker x y hxy
    have hsub : f (x - y) = 0 := by
      simp [map_sub, hxy]
    have hmem : x - y ∈ LinearMap.ker f := by
      simpa only [LinearMap.mem_ker] using hsub
    have hxbot : x - y ∈ (⊥ : Submodule R M) := by
      simpa [hker] using hmem
    have hxzero : x - y = 0 := by simpa using hxbot
    exact sub_eq_zero.mp hxzero

/-- The first isomorphism theorem for modules over an arbitrary ring. -/
@[book_ref "co3-thm-first-iso-modules"]
noncomputable def quotientKernelEquivRange {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N) : (M ⧸ LinearMap.ker f) ≃ₗ[R] LinearMap.range f := LinearMap.quotKerEquivRange f

/-- Any two finite bases of a finite-dimensional space have the same cardinality. -/
@[book_ref "co3-cor-bases-same-size"]
theorem bases_have_same_cardinality {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {ι κ : Type*} [Fintype ι] [Fintype κ] (b : Module.Basis ι K V) (c : Module.Basis κ K V) : Fintype.card ι = Fintype.card κ := by
  calc
    Fintype.card ι = Module.finrank K V := (Module.finrank_eq_card_basis b).symm
    _ = Fintype.card κ := Module.finrank_eq_card_basis c

/-- A finitely generated vector space has a finite basis. -/
@[book_ref "co3-prop-basis-exists"]
theorem finitely_generated_has_finite_basis {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] :
    Nonempty (Module.Basis (Fin (Module.finrank K V)) K V) :=
  ⟨Module.finBasis K V⟩

/-- A linearly independent subset of a finitely generated vector space is finite and extends to a finite basis. -/
@[book_ref "co3-prop-extend-to-basis"]
theorem independent_set_extends_to_finite_basis {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] (S : Set V)
    (hS : LinearIndepOn K id S) :
    S.Finite ∧ ∃ b : Module.Basis (hS.extend (Set.subset_univ S)) K V,
      Finite (hS.extend (Set.subset_univ S)) ∧ S ⊆ Set.range b := by
  let b : Module.Basis (hS.extend (Set.subset_univ S)) K V := Module.Basis.extend hS
  have hSfinite : S.Finite := LinearIndependent.setFinite hS
  have hbfinite : Finite (hS.extend (Set.subset_univ S)) := Module.Finite.finite_basis b
  have hsubset : S ⊆ Set.range b := by
    rw [Module.Basis.range_extend]
    exact hS.subset_extend (Set.subset_univ S)
  exact ⟨hSfinite, b, hbfinite, hsubset⟩

/-- Steinitz exchange: an independent set has size at most a finite spanning set. -/
@[book_ref "co3-thm-steinitz"]
theorem steinitz_exchange {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {S T : Set V} (hT : T.Finite) (hS : LinearIndepOn K id S)
    (hspan : Submodule.span K T = ⊤) :
    ∃ hS : S.Finite, hS.toFinset.card ≤ hT.toFinset.card :=
  exists_finite_card_le_of_finite_of_linearIndependent_of_span hT hS (by
    intro x hx
    rw [hspan]
    exact Set.mem_univ x)

/-- Replacing one vector in a finite spanning family by a nonzero vector preserves spanning. -/
@[book_ref "co3-lem-exchange"]
theorem exchange_lemma {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (v : Fin n → V) (hv : span K (Set.range v) = ⊤) (w : V) (hw : w ≠ 0) :
    ∃ i : Fin n, span K (Set.range (Function.update v i w)) = ⊤ := by
  classical
  have hmem : w ∈ span K (Set.range v) := by rw [hv]; exact mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  have hcne : c ≠ 0 := by
    intro hz
    subst c
    exact hw (by simpa using hc.symm)
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hcne
  have hci : c i ≠ 0 := Finsupp.mem_support_iff.mp hi
  let d := c.erase i
  have hdecomp : c i • v i + d.sum (fun j a => a • v j) = w := by
    simpa [d] using (Finsupp.add_sum_erase c i (fun j a => a • v j) hi).trans hc
  have hsum_eq : d.sum (fun j a => a • v j) =
      d.sum (fun j a => a • Function.update v i w j) := by
    apply Finsupp.sum_congr
    intro j hj
    by_cases hji : j = i
    · subst j; simp [d]
    · simp [Function.update, hji]
  have hsolve : v i = (c i)⁻¹ • (w - d.sum (fun j a => a • v j)) := by
    have hcoeff : c i • v i = w - d.sum (fun j a => a • v j) := by
      rw [← hdecomp]
      simp [sub_eq_add_neg, add_assoc, add_comm]
    calc
      v i = (c i)⁻¹ • (c i • v i) := by
        rw [smul_smul, inv_mul_cancel₀ hci, one_smul]
      _ = (c i)⁻¹ • (w - d.sum (fun j a => a • v j)) := by rw [hcoeff]
  refine ⟨i, ?_⟩
  let q := span K (Set.range (Function.update v i w))
  have hwq : w ∈ q := by
    apply subset_span
    exact ⟨i, by simp [Function.update]⟩
  have hsumq : d.sum (fun j a => a • Function.update v i w j) ∈ q := by
    exact (Finsupp.mem_span_range_iff_exists_finsupp).2 ⟨d, rfl⟩
  have hsumq' : d.sum (fun j a => a • v j) ∈ q := by rw [hsum_eq]; exact hsumq
  have hvi : v i ∈ q := by
    rw [hsolve]
    exact smul_mem q _ (q.sub_mem hwq hsumq')
  have hle : span K (Set.range v) ≤ q := by
    apply span_le.2
    intro x hx
    rcases Set.mem_range.mp hx with ⟨j, rfl⟩
    by_cases hji : j = i
    · subst j; exact hvi
    · apply subset_span
      exact ⟨j, by simp [Function.update, hji]⟩
  change span K (Set.range (Function.update v i w)) = ⊤
  apply top_unique
  change ⊤ ≤ q
  rw [← hv]
  exact hle

/-- Dimension formula for the sum and intersection of finite-dimensional subspaces. -/
@[book_ref "co3-thm-dimension-formula"]
theorem dimension_formula_for_subspaces {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (U W : Submodule K V) [FiniteDimensional K U] [FiniteDimensional K W] :
    Module.finrank K ((U ⊔ W : Submodule K V)) + Module.finrank K ((U ⊓ W : Submodule K V)) =
      Module.finrank K U + Module.finrank K W :=
  Submodule.finrank_sup_add_finrank_inf_eq U W

/-- Every subspace of a finite-dimensional vector space has a complement. -/
@[book_ref "co3-prop-subspace-complement"]
theorem exists_complement_of_subspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : Submodule K V) : ∃ W : Submodule K V, IsCompl U W :=
  Submodule.exists_isCompl U

/-- Rank--nullity for a linear map with finite-dimensional domain. -/
@[book_ref "co3-thm-rank-nullity"]
theorem rank_nullity {K V W : Type*} [Field K] [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W] [FiniteDimensional K V] (T : V →ₗ[K] W) : Module.finrank K V = Module.finrank K (LinearMap.ker T) + Module.finrank K (LinearMap.range T) := by
  simpa [Nat.add_comm] using (LinearMap.finrank_range_add_finrank_ker T).symm

/-- The dual space is the space of linear functionals. -/
@[book_ref "co3-def-dual"]
abbrev DualSpace (K V : Type*) [Field K] [AddCommGroup V] [Module K V] := Module.Dual K V




/-- A bilinear map is linear in each variable separately. -/
@[book_ref "co3-def-bilinear"]
abbrev BilinearMap (R M N P : Type*) [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P] := M →ₗ[R] N →ₗ[R] P

/-- An uncurried map is bilinear exactly when its curried map is linear in each variable. -/
@[book_ref "co3-def-bilinear"]
abbrev BilinearMapOn (R M N P : Type*) [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module R M] [Module R N] [Module R P] (β : M × N → P) : Prop :=
  IsBilinearMap R (fun m n => β (m, n))

def realMultiplication (p : ℝ × ℝ) : ℝ := p.1 * p.2

def realDotProduct (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  ∑ i, p.1 i * p.2 i

/-- Multiplication and the standard dot product are bilinear but not linear on the product spaces. -/
@[book_ref "co3-ex-bilinear-nonlinear"]
theorem bilinear_maps_are_not_jointly_linear :
    BilinearMapOn ℝ ℝ ℝ ℝ realMultiplication ∧
      BilinearMapOn ℝ (Fin 2 → ℝ) (Fin 2 → ℝ) ℝ realDotProduct ∧
      (¬ ∃ f : (ℝ × ℝ) →ₗ[ℝ] ℝ, ∀ p, f p = realMultiplication p) ∧
      (¬ ∃ f : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] ℝ, ∀ p, f p = realDotProduct p) := by
  have hmul : IsBilinearMap ℝ (fun x y : ℝ => realMultiplication (x, y)) := by
    constructor
    · intro x₁ x₂ y
      change (x₁ + x₂) * y = x₁ * y + x₂ * y
      ring
    · intro c x y
      change (c * x) * y = c * (x * y)
      ring
    · intro x y₁ y₂
      change x * (y₁ + y₂) = x * y₁ + x * y₂
      ring
    · intro c x y
      change x * (c * y) = c * (x * y)
      ring
  have hdot : IsBilinearMap ℝ (fun u v : Fin 2 → ℝ => realDotProduct (u, v)) := by
    constructor
    · intro u v w
      change (∑ i, (u i + v i) * w i) =
        (∑ i, u i * w i) + (∑ i, v i * w i)
      calc
        _ = ∑ i, (u i * w i + v i * w i) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = _ := by rw [Finset.sum_add_distrib]
    · intro c u v
      change (∑ i, (c * u i) * v i) = c * (∑ i, u i * v i)
      calc
        _ = ∑ i, c * (u i * v i) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = _ := by rw [Finset.mul_sum]
    · intro u v w
      change (∑ i, u i * (v i + w i)) =
        (∑ i, u i * v i) + (∑ i, u i * w i)
      calc
        _ = ∑ i, (u i * v i + u i * w i) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = _ := by rw [Finset.sum_add_distrib]
    · intro c u v
      change (∑ i, u i * (c * v i)) = c * (∑ i, u i * v i)
      calc
        _ = ∑ i, c * (u i * v i) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = _ := by rw [Finset.mul_sum]
  refine ⟨hmul, hdot, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have h := f.map_smul (2 : ℝ) ((1 : ℝ), 1)
    rw [hf] at h
    rw [hf] at h
    norm_num [realMultiplication] at h
  · rintro ⟨f, hf⟩
    let e₁ : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
    have h := f.map_smul (2 : ℝ) (e₁, e₁)
    rw [hf] at h
    rw [hf] at h
    norm_num [realDotProduct, e₁] at h

/-- The tensor product module and its universal bilinear map. -/
@[book_ref "co3-def-tensor-product"]
abbrev ModuleTensorProduct (R M N : Type*) [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] := M ⊗[R] N
@[book_ref "co3-def-tensor-product"]
def tensorProductBilinearMap {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] : M →ₗ[R] N →ₗ[R] M ⊗[R] N := TensorProduct.mk R M N

/-- A module with the universal property of the tensor product of two modules. -/
@[book_ref "co3-def-tensor-product"]
def HasTensorProduct (R : Type u) [CommRing R] (M : Type v) (N : Type w)
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (T : Type t)
    [AddCommGroup T] [Module R T] (τ : M →ₗ[R] N →ₗ[R] T) : Prop :=
  ∀ {P : Type t} [AddCommGroup P] [Module R P] (β : M →ₗ[R] N →ₗ[R] P),
    ∃! F : T →ₗ[R] P, ∀ m n, F (τ m n) = β m n

/-- The canonical tensor product exists and satisfies its universal property. -/
@[book_ref "co3-thm-tensor-exists"]
theorem tensor_product_exists (R : Type u) [CommRing R] (M : Type v) (N : Type w)
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] :
    HasTensorProduct R M N (M ⊗[R] N) (TensorProduct.mk R M N) := by
  intro P _ _ β
  refine ⟨TensorProduct.lift β, ?_, ?_⟩
  · intro m n
    simp
  · intro F h
    exact TensorProduct.lift.unique h

/-- Two tensor products satisfying the universal property are uniquely isomorphic. -/
@[book_ref "co3-thm-tensor-unique"]
theorem tensor_product_unique (R : Type u) [CommRing R] (M : Type v) (N : Type w)
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (T T' : Type t)
    [AddCommGroup T] [Module R T] [AddCommGroup T'] [Module R T']
    (τ : M →ₗ[R] N →ₗ[R] T) (τ' : M →ₗ[R] N →ₗ[R] T')
    (hT : HasTensorProduct R M N T τ) (hT' : HasTensorProduct R M N T' τ') :
    ∃! e : T ≃ₗ[R] T', ∀ m n, e (τ m n) = τ' m n := by
  classical
  have hf := hT τ'
  have hg := hT' τ
  obtain ⟨f, hfprop, hfunique⟩ := hf
  obtain ⟨g, hgprop, hgunique⟩ := hg
  have hgfprop : ∀ m n, (g.comp f) (τ m n) = τ m n := by
    intro m n; rw [LinearMap.comp_apply, hfprop, hgprop]
  have hfgprop : ∀ m n, (f.comp g) (τ' m n) = τ' m n := by
    intro m n; rw [LinearMap.comp_apply, hgprop, hfprop]
  have hgf : g.comp f = LinearMap.id :=
    ExistsUnique.unique (hT τ) (y₁ := g.comp f) hgfprop (y₂ := LinearMap.id) (by intro m n; rfl)
  have hfg : f.comp g = LinearMap.id :=
    ExistsUnique.unique (hT' τ') (y₁ := f.comp g) hfgprop (y₂ := LinearMap.id) (by intro m n; rfl)
  let e : T ≃ₗ[R] T' := LinearEquiv.ofLinearMap f g hfg hgf
  refine ⟨e, ?_, ?_⟩
  · exact hfprop
  · intro e' he'
    have heq : e'.toLinearMap = f :=
      ExistsUnique.unique (hT τ') (y₁ := e'.toLinearMap) he' (y₂ := f) hfprop
    apply LinearEquiv.ext
    intro x; change e'.toLinearMap x = f x; rw [heq]

/-- The universal property of the tensor product as a linear equivalence of map spaces. -/
noncomputable def tensorLiftEquiv {R M N P : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P] : (M →ₗ[R] N →ₗ[R] P) ≃ₗ[R] ((M ⊗[R] N) →ₗ[R] P) := TensorProduct.lift.equiv (RingHom.id R) M N P

/-- Currying realizes the tensor--hom adjunction. -/
@[book_ref "co3-thm-tensor-hom"]
noncomputable def tensorHomEquiv {R M N P : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] [Module R M] [Module R N] [Module R P] :
    (M ⊗[R] N →ₗ[R] P) ≃ₗ[R] (M →ₗ[R] N →ₗ[R] P) :=
  (tensorLiftEquiv (R := R) (M := M) (N := N) (P := P)).symm

/-- The tensor--hom equivalence is natural in all three variables, on elementary tensors. -/
@[book_ref "co3-thm-tensor-hom"]
theorem tensorHom_natural_apply (R : Type u) [CommRing R] {M M' : Type v} {N N' : Type w}
    {P P' : Type t} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup N] [AddCommGroup N']
    [AddCommGroup P] [AddCommGroup P'] [Module R M] [Module R M'] [Module R N] [Module R N']
    [Module R P] [Module R P'] (uMap : M' →ₗ[R] M) (vMap : N' →ₗ[R] N)
    (wMap : P →ₗ[R] P') (F : M ⊗[R] N →ₗ[R] P) (m : M') (n : N') :
    tensorHomEquiv (R := R) (M := M') (N := N') (P := P')
      (wMap.comp (F.comp (TensorProduct.map uMap vMap))) m n =
      wMap ((tensorHomEquiv (R := R) (M := M) (N := N) (P := P) F) (uMap m) (vMap n)) := by
  simp [tensorHomEquiv, tensorLiftEquiv, TensorProduct.map_tmul]

/-- Elementary tensors span the tensor product. -/
@[book_ref "co3-lem-elementary-span"]
theorem elementary_tensors_span {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] : Submodule.span R (Set.range (fun p : M × N => p.1 ⊗ₜ[R] p.2)) = ⊤ := by
  have hrange : Set.range (fun p : M × N => p.1 ⊗ₜ[R] p.2) =
      {t | ∃ m n, m ⊗ₜ[R] n = t} := by
    ext t
    simp
  rw [hrange, TensorProduct.span_tmul_eq_top]

/-- Every tensor is a finite sum of elementary tensors. -/
@[book_ref "co3-lem-elementary-span"]
theorem tensor_is_finite_sum_of_elementary_tensors {R M N : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (x : M ⊗[R] N) :
    ∃ l : List (M × N), x = (l.map fun p => p.1 ⊗ₜ[R] p.2).sum := by
  induction x using TensorProduct.inductionOn with
  | tmul m n => exact ⟨[(m, n)], by simp⟩
  | add x y hx hy =>
      obtain ⟨xs, hx⟩ := hx
      obtain ⟨ys, hy⟩ := hy
      refine ⟨xs ++ ys, ?_⟩
      simp [List.map_append, List.sum_append, hx, hy]

/-- Tensoring with the scalar ring returns the module. -/
@[book_ref "co3-thm-tensor-unit"]
noncomputable def tensorUnitEquiv {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] : R ⊗[R] M ≃ₗ[R] M := TensorProduct.lid R M

/-- The elementary tensors of standard basis vectors form a basis of a tensor product of coordinate spaces. -/
@[book_ref "co3-thm-tensor-kmn"]
noncomputable def coordinateTensorBasis (K : Type u) [Field K] (m n : ℕ) :
    Module.Basis (Fin m × Fin n) K ((Fin m → K) ⊗[K] (Fin n → K)) :=
  (Pi.basisFun K (Fin m)).tensorProduct (Pi.basisFun K (Fin n))

/-- The dimension of the tensor product of coordinate spaces is the product of their dimensions. -/
@[book_ref "co3-thm-tensor-kmn"]
theorem coordinateTensor_finrank (K : Type u) [Field K] (m n : ℕ) :
    Module.finrank K ((Fin m → K) ⊗[K] (Fin n → K)) = m * n := by
  simp

/-- Tensoring with a quotient ring computes quotienting by the submodule generated by the ideal action. -/
@[book_ref "co3-exer-mod-tensor-quotient"]
noncomputable def quotientTensorEquiv (R : Type u) [CommRing R] (I : Ideal R) (M : Type v)
    [AddCommGroup M] [Module R M] :
    ((R ⧸ I) ⊗[R] M) ≃ₗ[R] M ⧸ (I • (⊤ : Submodule R M)) :=
  TensorProduct.quotTensorEquivQuotSMul M I

/-- The quotient `(ℤ/2) ⊗[ℤ] (ℤ/3)` is zero. -/
@[book_ref "co3-exer-mod-tensor-z"]
theorem zmod_two_scalar (a : ZMod 2) : (2 : ℤ) • a = 0 := by
  rw [← Int.cast_smul_eq_zsmul (R := ZMod 2)]
  have hz : ((2 : ℤ) : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 2).2 ⟨1, by norm_num⟩
  rw [hz, zero_smul]

@[book_ref "co3-exer-mod-tensor-z"]
theorem zmod_three_scalar (a : ZMod 3) : (3 : ℤ) • a = 0 := by
  rw [← Int.cast_smul_eq_zsmul (R := ZMod 3)]
  have hz : ((3 : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 3).2 ⟨1, by norm_num⟩
  rw [hz, zero_smul]

@[book_ref "co3-exer-mod-tensor-z"]
theorem zmod23_tmul_zero (a : ZMod 2) (b : ZMod 3) : a ⊗ₜ[ℤ] b = 0 := by
  let x := a ⊗ₜ[ℤ] b
  have h2 : (2 : ℤ) • x = 0 := by
    dsimp [x]
    rw [TensorProduct.smul_tmul', zmod_two_scalar, TensorProduct.zero_tmul]
  have h3 : (3 : ℤ) • x = 0 := by
    dsimp [x]
    rw [← TensorProduct.tmul_smul, zmod_three_scalar, TensorProduct.tmul_zero]
  have h : (1 : ℤ) • x = 0 := by
    calc
      (1 : ℤ) • x = (3 - 2 : ℤ) • x := by norm_num
      _ = (3 : ℤ) • x - (2 : ℤ) • x := by rw [sub_smul]
      _ = 0 := by rw [h3, h2, sub_zero]
  simpa using h

/-- Every element of `(ℤ/2) ⊗[ℤ] (ℤ/3)` vanishes. -/
@[book_ref "co3-exer-mod-tensor-z"]
theorem zmod23_tensor_zero (x : ZMod 2 ⊗[ℤ] ZMod 3) : x = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact zmod23_tmul_zero a b
  | add x y hx hy => rw [hx, hy, add_zero]

/-- The canonical calculation of `(ℤ/2) ⊗[ℤ] (ℤ/2)`. -/
noncomputable def zmod22_alg : (ℤ ⧸ Ideal.span ({(2 : ℤ)} : Set ℤ)) ≃ₐ[ℤ] ZMod 2 :=
  AlgEquiv.ofRingEquiv (R := ℤ) (f := Int.quotientSpanNatEquivZMod 2) (by intro z; simp)

@[book_ref "co3-exer-mod-tensor-z", book_ref "co3-exer-mod-tensor-quotient"]
noncomputable def zmod22_equiv : ZMod 2 ⊗[ℤ] ZMod 2 ≃ₗ[ℤ] ZMod 2 := by
  let I : Ideal ℤ := Ideal.span ({(2 : ℤ)} : Set ℤ)
  let e : (ℤ ⧸ I) ≃ₐ[ℤ] ZMod 2 := zmod22_alg
  have hI : I = RingHom.ker (Int.castRingHom (ZMod 2)) := by
    simpa [I] using (ZMod.ker_intCastRingHom 2).symm
  have hbot : I • (⊤ : Submodule ℤ (ZMod 2)) = (⊥ : Submodule ℤ (ZMod 2)) := by
    apply le_antisymm
    · apply Submodule.smul_le.2
      intro r hr m hm
      have hrker : r ∈ RingHom.ker (Int.castRingHom (ZMod 2)) := by simpa [hI] using hr
      have hr0 : (r : ZMod 2) = 0 := RingHom.mem_ker.mp hrker
      rw [← Int.cast_smul_eq_zsmul (R := ZMod 2), hr0, zero_smul]
      simp
    · exact bot_le
  exact (TensorProduct.congr e.symm.toLinearEquiv (LinearEquiv.refl ℤ (ZMod 2))).trans
    ((TensorProduct.quotTensorEquivQuotSMul (ZMod 2) I).trans ((I • (⊤ : Submodule ℤ (ZMod 2))).quotEquivOfEqBot hbot))

/-- The pure-tensor map from the product to the tensor product is not injective here. -/
@[book_ref "co3-exer-mod-tensor-z"]
theorem zmod23_not_injective :
    ¬ Function.Injective (fun p : ZMod 2 × ZMod 3 => p.1 ⊗ₜ[ℤ] p.2) := by
  intro hinj
  have heq : ((0 : ZMod 2), (0 : ZMod 3)) = ((1 : ZMod 2), (1 : ZMod 3)) :=
    hinj (by simp [zmod23_tmul_zero])
  have hfirst := congrArg Prod.fst heq
  norm_num at hfirst

/-- A short exact sequence of modules. -/
@[book_ref "co3-def-short-exact"]
structure ShortExactSequence (R U V W : Type*) [Ring R] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module R U] [Module R V] [Module R W] where
  inclusion : U →ₗ[R] V
  projection : V →ₗ[R] W
  inclusion_injective : Function.Injective inclusion
  exact_at_middle : LinearMap.range inclusion = LinearMap.ker projection
  projection_surjective : LinearMap.range projection = ⊤

namespace ShortExactSequence
variable {R U V W : Type*} [Ring R] [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module R U] [Module R V] [Module R W]
/-- The sequence splits when its projection has a linear section. -/
@[book_ref "co3-def-short-exact"]
def Splits (S : ShortExactSequence R U V W) : Prop := ∃ s : W →ₗ[R] V, S.projection.comp s = LinearMap.id
end ShortExactSequence

/-- Over a field, finite modules have bases, subspaces have complements, and finite short exact sequences split. -/
@[book_ref "co3-thm-field-splits"]
theorem field_modules_split {K M U V W : Type*} [Field K]
    [AddCommGroup M] [Module K M] [Module.Finite K M]
    [AddCommGroup U] [Module K U] [Module.Finite K U]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W] :
    Nonempty (Module.Basis (Fin (Module.finrank K M)) K M) ∧
      (∀ S : Submodule K M, ∃ T : Submodule K M, IsCompl S T) ∧
      (∀ S : ShortExactSequence K U V W, S.Splits) := by
  refine ⟨⟨Module.finBasis K M⟩, ?_, ?_⟩
  · intro S
    exact S.exists_isCompl
  · intro S
    obtain ⟨s, hs⟩ := S.projection.exists_rightInverse_of_surjective S.projection_surjective
    exact ⟨s, hs⟩

end AlgebraAndRepresentation.ModulesAndVectorSpaces

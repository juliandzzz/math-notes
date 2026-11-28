module

public import Mathlib
public meta import WebMeta
public import AlgebraAndRepresentation.ModulesAndVectorSpaces



@[expose] public section

open scoped TensorProduct
open Cardinal

namespace AlgebraAndRepresentation.InfiniteDimensionalSpaces

universe u v w

/-- Any linearly independent set in a vector space is contained in a basis. -/
@[book_ref "ext3D-thm-basis-exists"]
theorem every_independent_set_extends_to_basis {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    (S : Set V) (hS : LinearIndepOn K id S) :
    ∃ b : Module.Basis (hS.extend (Set.subset_univ S)) K V, S ⊆ Set.range b := by
  let b : Module.Basis (hS.extend (Set.subset_univ S)) K V := Module.Basis.extend hS
  refine ⟨b, ?_⟩
  rw [Module.Basis.range_extend]
  exact hS.subset_extend (Set.subset_univ S)

/-- Every subspace has a basis, each of its bases extends to an ambient basis, and it has a complement. -/
@[book_ref "ext3D-cor-complement"]
theorem subspace_has_basis_extension_and_complement {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) :
    Nonempty (Module.Basis (Module.Basis.ofVectorSpaceIndex K U) K U) ∧
      (∀ {ι : Type v} (b : Module.Basis ι K U),
        ∃ κ : Type u, ∃ c : Module.Basis κ K V,
          Set.range (fun i => (b i : V)) ⊆ Set.range c) ∧
      ∃ W : Submodule K V, IsCompl U W := by
  refine ⟨⟨Module.Basis.ofVectorSpace K U⟩, ?_, Submodule.exists_isCompl U⟩
  intro ι b
  let hLinear : LinearIndependent K (fun i => (b i : V)) :=
    b.linearIndependent.map' U.subtype U.ker_subtype
  let h : LinearIndepOn K id (Set.range fun i => (b i : V)) := hLinear.linearIndepOn_id
  let c : Module.Basis (h.extend (Set.subset_univ _)) K V := Module.Basis.extend h
  refine ⟨_, c, ?_⟩
  rw [Module.Basis.range_extend]
  exact h.subset_extend (Set.subset_univ _)

/-- Any two bases of a vector space have the same cardinality. -/
@[book_ref "ext3D-thm-dimension"]
theorem bases_have_same_cardinality {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {ι κ : Type u} (b : Module.Basis ι K V) (c : Module.Basis κ K V) : Cardinal.mk ι = Cardinal.mk κ := by
  rw [b.mk_eq_rank'', c.mk_eq_rank'']

/-- Coordinate functionals are independent, and the algebraic dual has rank at least that
of the scalar field when the original space is infinite-dimensional. -/
@[book_ref "ext3D-lem-dual-independent"]
theorem independent_dual_families {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    {ι : Type u} (b : Module.Basis ι K V)
    (hV : Cardinal.aleph0.{u} ≤ Module.rank K V) :
    LinearIndependent K b.coord ∧ Cardinal.mk K ≤ Module.rank K (Module.Dual K V) := by
  classical
  refine ⟨?_, ?_⟩
  · simp
  · let bV := Module.Basis.ofVectorSpace K V
    have hIndex : Infinite (Module.Basis.ofVectorSpaceIndex K V) := by
      have h' := hV
      rw [← bV.mk_eq_rank'', aleph0_le_mk_iff] at h'
      exact h'
    let i : Module.Basis.ofVectorSpaceIndex K V := Classical.choice (inferInstance :
      Nonempty (Module.Basis.ofVectorSpaceIndex K V))
    have hInj : Function.Injective (fun c : K => c • bV.coord i) := by
      intro c d hcd
      have hEval := congrArg (fun φ : Module.Dual K V => φ (bV i)) hcd
      simpa using hEval
    have hRank := rank_dual_eq_card_dual_of_aleph0_le_rank hV
    calc
      Cardinal.mk K ≤ Cardinal.mk (Module.Dual K V) := Cardinal.mk_le_of_injective hInj
      _ = Module.rank K (Module.Dual K V) := hRank.symm

/-- The algebraic dual of an infinite-dimensional vector space has strictly larger rank. -/
@[book_ref "ext3D-thm-dual-larger"]
theorem dual_has_strictly_larger_rank {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    (hV : Cardinal.aleph0.{u} ≤ Module.rank K V) : Module.rank K V < Module.rank K (Module.Dual K V) :=
  rank_lt_rank_dual hV

/-- In infinite dimension, the space is not isomorphic to its dual, and its canonical
map into its double dual is injective but not surjective. -/
@[book_ref "ext3D-cor-no-duality"]
theorem no_algebraic_duality {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    (hV : Cardinal.aleph0.{u} ≤ Module.rank K V) :
    ¬ Nonempty (V ≃ₗ[K] Module.Dual K V) ∧
      Function.Injective (Module.Dual.eval K V) ∧
      ¬ Function.Surjective (Module.Dual.eval K V) := by
  have hstrict := dual_has_strictly_larger_rank hV
  have hdouble : Module.rank K (Module.Dual K V) <
      Module.rank K (Module.Dual K (Module.Dual K V)) :=
    rank_lt_rank_dual (le_trans hV hstrict.le)
  refine ⟨?_, Module.Basis.eval_injective (Module.Basis.ofVectorSpace K V), ?_⟩
  · rintro ⟨e⟩
    exact (ne_of_lt hstrict) e.rank_eq
  · intro hsurj
    have hrank := (Module.Dual.eval K V).rank_eq_of_surjective hsurj
    rw [Module.Basis.eval_ker (Module.Basis.ofVectorSpace K V), rank_bot, add_zero] at hrank
    exact (ne_of_lt (hstrict.trans hdouble)) hrank

/-- The annihilator in the dual of a subspace of the original space. -/
@[book_ref "ext3D-def-annihilator"]
def annihilatorInDual {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    (W : Submodule K V) : Submodule K (Module.Dual K V) := W.dualAnnihilator

/-- The annihilator in the original space of a subspace of its algebraic dual. -/
@[book_ref "ext3D-def-annihilator"]
def annihilatorInSpace {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    (M : Submodule K (Module.Dual K V)) : Submodule K V := M.dualCoannihilator

/-- Double annihilation, order reversal, and the finite-dimensional annihilator correspondence. -/
@[book_ref "ext3D-prop-annihilators"]
theorem annihilator_properties {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    (W W' : Submodule K V) (M : Submodule K (Module.Dual K V)) :
    W ≤ W.dualAnnihilator.dualCoannihilator ∧
      M ≤ M.dualCoannihilator.dualAnnihilator ∧
      W.dualAnnihilator.dualCoannihilator = W ∧
      (W ≤ W' → W'.dualAnnihilator ≤ W.dualAnnihilator) ∧
      (W.dualAnnihilator = W'.dualAnnihilator → W = W') ∧
      (∀ [FiniteDimensional K V],
        (Module.finrank K W + Module.finrank K W.dualAnnihilator = Module.finrank K V) ∧
          ∃ U : Submodule K V, U.dualAnnihilator = M) := by
  refine ⟨?_, ?_, Subspace.dualAnnihilator_dualCoannihilator_eq, ?_, ?_, ?_⟩
  · exact le_of_eq Subspace.dualAnnihilator_dualCoannihilator_eq.symm
  · intro φ hφ
    rw [Submodule.mem_dualAnnihilator]
    intro v hv
    exact (Submodule.mem_dualCoannihilator v).mp hv φ hφ
  · intro hWW'
    exact (Subspace.dualAnnihilator_le_dualAnnihilator_iff (W := W') (W' := W)).2 hWW'
  · exact Subspace.dualAnnihilator_inj.mp
  · intro _
    exact ⟨Subspace.finrank_add_finrank_dualAnnihilator_eq W,
      ⟨M.dualCoannihilator, Subspace.dualCoannihilator_dualAnnihilator_eq⟩⟩

/-- Coordinates of a linear endomorphism in a basis, as an infinite matrix. -/
@[book_ref "ext3D-def-infinite-matrix"]
noncomputable def operatorMatrix {K V : Type u} [Field K] [AddCommGroup V] [Module K V] {ι : Type v}
    (b : Module.Basis ι K V) (T : V →ₗ[K] V) : ι → ι → K :=
  fun i j => b.repr (T (b j)) i

/-- Cardinal rank-nullity for arbitrary vector spaces. -/
@[book_ref "ext3D-thm-rank-nullity-cardinal"]
theorem cardinal_rank_nullity {K V W : Type u} [Field K] [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] (T : V →ₗ[K] W) :
    Module.rank K V = Module.rank K (LinearMap.ker T) + Module.rank K (LinearMap.range T) := by
  calc
    Module.rank K V = Module.rank K (LinearMap.range T) + Module.rank K (LinearMap.ker T) :=
      T.rank_range_add_rank_ker.symm
    _ = Module.rank K (LinearMap.ker T) + Module.rank K (LinearMap.range T) :=
      by simp [add_comm]

/-- An infinite-dimensional vector space is linearly equivalent to its square. -/
@[book_ref "ext3D-thm-self-square"]
theorem infinite_space_isomorphic_to_square {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
    (hV : Cardinal.aleph0.{u} ≤ Module.rank K V) : Nonempty (V ≃ₗ[K] V × V) := by
  have hrank : Module.rank K (V × V) = Module.rank K V := by
    rw [rank_prod']
    exact Cardinal.add_eq_self hV
  exact nonempty_linearEquiv_of_rank_eq hrank.symm

/-- Cardinal addition makes cancellation fail for infinite-dimensional vector spaces. -/
@[book_ref "ext3D-cor-no-cancellation"]
theorem cancellation_fails_for_infinite_spaces {K U W Z : Type u} [Field K]
    [AddCommGroup U] [AddCommGroup W] [AddCommGroup Z]
    [Module K U] [Module K W] [Module K Z]
    (hZ : Cardinal.aleph0.{u} ≤ Module.rank K Z)
    (hU : Module.rank K U ≤ Module.rank K Z) (hW : Module.rank K W ≤ Module.rank K Z) :
    Nonempty ((U × Z) ≃ₗ[K] (W × Z)) ∧
      Nonempty ((K × Z) ≃ₗ[K] ((K × K) × Z)) ∧
      ¬ Nonempty (K ≃ₗ[K] (K × K)) := by
  have hUZ : Module.rank K (U × Z) = Module.rank K Z := by
    rw [rank_prod']
    rw [add_comm, Cardinal.add_eq_left hZ hU]
  have hWZ : Module.rank K (W × Z) = Module.rank K Z := by
    rw [rank_prod']
    rw [add_comm, Cardinal.add_eq_left hZ hW]
  have hK : Module.rank K K ≤ Module.rank K Z := by
    rw [Module.rank_self K]
    exact (show (1 : Cardinal.{u}) ≤ Cardinal.aleph0.{u} by norm_num).trans hZ
  have hKK : Module.rank K (K × K) ≤ Module.rank K Z := by
    have htwo : Module.rank K (K × K) = 2 := by
      rw [rank_prod']
      norm_num
    rw [htwo]
    exact (show (2 : Cardinal.{u}) ≤ Cardinal.aleph0.{u} by norm_num).trans hZ
  refine ⟨?_, ?_, ?_⟩
  · have h₁ := nonempty_linearEquiv_of_rank_eq hUZ
    have h₂ := nonempty_linearEquiv_of_rank_eq hWZ
    rcases h₁ with ⟨e₁⟩
    rcases h₂ with ⟨e₂⟩
    exact ⟨e₁.trans e₂.symm⟩
  · have h₁ : Module.rank K (K × Z) = Module.rank K Z := by
      rw [rank_prod']
      rw [add_comm, Cardinal.add_eq_left hZ hK]
    have h₂ : Module.rank K ((K × K) × Z) = Module.rank K Z := by
      rw [rank_prod']
      rw [add_comm, Cardinal.add_eq_left hZ hKK]
    exact nonempty_linearEquiv_of_rank_eq (h₁.trans h₂.symm)
  · intro ⟨e⟩
    have he := e.rank_eq
    have hleft : Module.rank K K = 1 := by simp
    have hright : Module.rank K (K × K) = 2 := by
      rw [rank_prod']
      norm_num
    rw [hleft, hright] at he
    norm_num at he

/-- The dimension of a tensor product is the cardinal product of dimensions. -/
@[book_ref "ext3D-thm-tensor-dim"]
theorem cardinal_rank_tensorProduct {K V W : Type u} [Field K] [AddCommGroup V] [AddCommGroup W]
    [Module K V] [Module K W] :
    Module.rank K (V ⊗[K] W) = Module.rank K V * Module.rank K W :=
  rank_tensorProduct'

/-- The unilateral shift on finitely supported sequences. -/
noncomputable def rightShift {K : Type u} [Semiring K] :
    (ℕ →₀ K) →ₗ[K] (ℕ →₀ K) :=
  Finsupp.lmapDomain K K Nat.succ

/-- The unilateral shift is injective. -/
theorem rightShift_injective {K : Type u} [Semiring K] :
    Function.Injective (rightShift (K := K)) := by
  intro f g hfg
  apply Finsupp.ext
  intro n
  change Finsupp.mapDomain Nat.succ f = Finsupp.mapDomain Nat.succ g at hfg
  have hn := congrArg (fun z : ℕ →₀ K => z (Nat.succ n)) hfg
  rw [Finsupp.mapDomain_apply_of_injective Nat.succ_injective f n,
    Finsupp.mapDomain_apply_of_injective Nat.succ_injective g n] at hn
  exact hn

/-- The unilateral shift is not surjective: its image has zero zeroth coordinate. -/
theorem rightShift_not_surjective {K : Type u} [Semiring K] [Nontrivial K] :
    ¬ Function.Surjective (rightShift (K := K)) := by
  intro hsurj
  obtain ⟨f, hf⟩ := hsurj (Finsupp.single 0 (1 : K))
  have hzero := congrArg (fun z : ℕ →₀ K => z 0) hf
  simp [rightShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range] at hzero

/-- The shift on finitely supported sequences has no nonzero eigenvector over any field. -/
@[book_ref "ext3D-ex-shift-no-eigenvalue"]
theorem rightShift_has_no_nonzero_eigenvector {K : Type u} [Field K]
    (v : ℕ →₀ K) (eigenvalue : K) (heigen : rightShift v = eigenvalue • v) : v = 0 := by
  classical
  by_contra hv
  have hsupport : v.support.Nonempty := Finsupp.support_nonempty_iff.mpr hv
  let n := v.support.max' hsupport
  have hnmem : n ∈ v.support := Finset.max'_mem _ _
  have hnnext : Nat.succ n ∉ v.support := by
    intro hmem
    have hle := Finset.le_max' v.support (Nat.succ n) hmem
    omega
  have hcoeff := congrArg (fun z : ℕ →₀ K => z (Nat.succ n)) heigen
  have hval : v n = eigenvalue * v (Nat.succ n) := by
    change Finsupp.mapDomain Nat.succ v (Nat.succ n) =
      (eigenvalue • v) (Nat.succ n) at hcoeff
    rw [Finsupp.mapDomain_apply_of_injective Nat.succ_injective v n] at hcoeff
    simpa [smul_eq_mul] using hcoeff
  have hnextzero : v (Nat.succ n) = 0 := Finsupp.notMem_support_iff.mp hnnext
  have hne : v n ≠ 0 := Finsupp.mem_support_iff.mp hnmem
  exact hne (hval.trans (by simp [hnextzero]))

/-- For the unilateral shift on finitely supported sequences, cardinal rank-nullity holds while
the finite-dimensional quotient-nullity formula fails. -/
@[book_ref "ext3D-ex-rank-nullity"]
theorem rightShift_rank_nullity_example {K : Type u} [Field K] :
    Module.rank K (ℕ →₀ K) = Cardinal.aleph0.{u} ∧
      Module.rank K (LinearMap.ker (rightShift (K := K))) = 0 ∧
      Module.rank K (LinearMap.range (rightShift (K := K))) = Cardinal.aleph0.{u} ∧
      Module.rank K ((ℕ →₀ K) ⧸ LinearMap.range (rightShift (K := K))) = 1 ∧
      Module.rank K (ℕ →₀ K) =
        Module.rank K (LinearMap.ker (rightShift (K := K))) +
          Module.rank K (LinearMap.range (rightShift (K := K))) ∧
      Module.rank K ((ℕ →₀ K) ⧸ LinearMap.range (rightShift (K := K))) ≠
        Module.rank K (LinearMap.ker (rightShift (K := K))) := by
  classical
  let T := rightShift (K := K)
  let coord0 : (ℕ →₀ K) →ₗ[K] K := Finsupp.lapply 0
  have hVrank : Module.rank K (ℕ →₀ K) = Cardinal.aleph0.{u} := by simp
  have hker : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot_of_injective rightShift_injective
  have hkerRank : Module.rank K (LinearMap.ker T) = 0 := by rw [hker, rank_bot]
  have hker0 : LinearMap.ker coord0 = LinearMap.range T := by
    ext x
    constructor
    · intro hx
      have hx0 : x 0 = 0 := by simpa [coord0] using hx
      rw [LinearMap.mem_range]
      refine ⟨Finsupp.lcomapDomain (R := K) (M := K) Nat.succ Nat.succ_injective x, ?_⟩
      apply Finsupp.ext
      intro n
      cases n with
      | zero =>
          simp only [T, rightShift, Finsupp.lmapDomain_apply]
          rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
          exact hx0.symm
      | succ n =>
          simp only [T, rightShift, Finsupp.lmapDomain_apply]
          rw [Finsupp.mapDomain_apply_of_injective Nat.succ_injective]
          simp [Finsupp.comapDomain_apply]
    · intro hx
      rw [LinearMap.mem_range] at hx
      obtain ⟨y, rfl⟩ := hx
      simp [coord0, T, rightShift, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_of_notMem_range]
  have hcoordSurj : Function.Surjective coord0 := by
    intro a
    refine ⟨Finsupp.single 0 a, ?_⟩
    simp [coord0]
  let quotientEquiv : ((ℕ →₀ K) ⧸ LinearMap.range T) ≃ₗ[K] K :=
    (Submodule.quotEquivOfEq _ _ hker0.symm).trans
      (coord0.quotKerEquivOfSurjective hcoordSurj)
  have hquotientRank :
      Module.rank K ((ℕ →₀ K) ⧸ LinearMap.range T) = 1 := by
    rw [quotientEquiv.rank_eq, Module.rank_self K]
  have hrankNullity := cardinal_rank_nullity T
  have hrangeRank : Module.rank K (LinearMap.range T) = Cardinal.aleph0.{u} := by
    rw [hker, rank_bot, zero_add, hVrank] at hrankNullity
    exact hrankNullity.symm
  refine ⟨hVrank, hkerRank, hrangeRank, hquotientRank, hrankNullity, ?_⟩
  rw [hquotientRank, hkerRank]
  norm_num

end AlgebraAndRepresentation.InfiniteDimensionalSpaces

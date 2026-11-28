module

public import Mathlib
public meta import WebMeta



@[expose] public section

/-! # Spectral Graph Theory and Expanders -/

namespace DiscreteMathematics.SpectralGraphTheory

open Filter Matrix SimpleGraph
open scoped RealInnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The adjacency matrix, degree matrix, and unnormalized Laplacian of a finite simple graph. -/
@[book_ref "dm-s-def-matrices"]
def graphMatrices : Matrix V V ℝ × Matrix V V ℝ × Matrix V V ℝ :=
  (G.adjMatrix ℝ, G.degMatrix ℝ, G.lapMatrix ℝ)

/-- The edge energy is the sum of squared differences over undirected edges,
represented as half the sum over ordered adjacent pairs. -/
noncomputable def laplacianEdgeEnergy (x : V → ℝ) : ℝ :=
  (∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0) / 2

/-- The Laplacian quadratic form is the edge energy and is nonnegative. -/
@[book_ref "dm-s-thm-quadratic"]
theorem laplacian_quadratic_form (x : V → ℝ) :
    Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x x = laplacianEdgeEnergy G x ∧
      0 ≤ Matrix.toLinearMap₂' ℝ (G.lapMatrix ℝ) x x := by
  constructor
  · exact G.lapMatrix_toLinearMap₂' ℝ x
  · rw [G.lapMatrix_toLinearMap₂' ℝ x]
    positivity

/-- The Laplacian kernel consists of functions constant on each component;
its dimension is the number of connected components. -/
@[book_ref "dm-s-thm-components"]
theorem laplacian_kernel_and_components :
    (∀ x : V → ℝ, ((G.lapMatrix ℝ).toLin' x = 0 ↔
      ∀ u v : V, G.Reachable u v → x u = x v)) ∧
      Fintype.card G.ConnectedComponent =
        Module.finrank ℝ (G.lapMatrix ℝ).toLin'.ker := by
  constructor
  · intro x
    rw [Matrix.toLin'_apply]
    exact G.lapMatrix_mulVec_eq_zero_iff_forall_reachable
  · exact G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix

/-- The second-smallest Laplacian eigenvalue, using Mathlib's descending
ordering of the real eigenvalues of a symmetric operator. -/
@[book_ref "dm-s-def-algebraic-connectivity"]
noncomputable def algebraicConnectivity (hV : 2 ≤ Fintype.card V) : ℝ := by
  let T := (G.lapMatrix ℝ).toEuclideanLin
  have hT : T.IsSymmetric := by
    rw [Matrix.isSymmetric_toEuclideanLin_iff]
    exact G.isHermitian_lapMatrix ℝ
  exact hT.eigenvalues (n := Fintype.card V) (by simp)
    ⟨Fintype.card V - 2, by omega⟩

/-- The Laplacian as a linear operator on Euclidean coordinate space. -/
noncomputable def laplacianOperator : (EuclideanSpace ℝ V) →ₗ[ℝ] EuclideanSpace ℝ V :=
  (G.lapMatrix ℝ).toEuclideanLin

/-- Symmetry of the Laplacian operator. -/
theorem laplacianOperator_isSymmetric : (laplacianOperator G).IsSymmetric := by
  rw [laplacianOperator, Matrix.isSymmetric_toEuclideanLin_iff]
  exact G.isHermitian_lapMatrix ℝ

/-- The ordered orthonormal eigenbasis supplied by the real spectral theorem. -/
noncomputable def laplacianEigenvectorBasis :
    OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
  (laplacianOperator_isSymmetric G).eigenvectorBasis (by simp)

/-- The Laplacian eigenvalues in Mathlib's descending order. -/
noncomputable def laplacianEigenvalue (i : Fin (Fintype.card V)) : ℝ :=
  (laplacianOperator_isSymmetric G).eigenvalues (by simp) i

/-- Each vector of the spectral basis has its indexed Laplacian eigenvalue. -/
theorem laplacianEigenvectorBasis_spec (i : Fin (Fintype.card V)) :
    laplacianOperator G (laplacianEigenvectorBasis G i) =
      laplacianEigenvalue G i • laplacianEigenvectorBasis G i := by
  exact (laplacianOperator_isSymmetric G).apply_eigenvectorBasis (by simp) i

/-- The Euclidean and function-coordinate Laplacian operators agree under `EuclideanSpace.equiv`. -/
theorem laplacianOperator_equiv_apply (x : EuclideanSpace ℝ V) :
    EuclideanSpace.equiv V ℝ (laplacianOperator G x) =
      (G.lapMatrix ℝ).toLin' (EuclideanSpace.equiv V ℝ x) := by
  rfl

/-- The Laplacian quadratic form expands as a weighted sum in its eigenbasis. -/
theorem laplacianOperator_quadratic_expansion (x : EuclideanSpace ℝ V) :
    inner ℝ x (laplacianOperator G x) =
      ∑ i : Fin (Fintype.card V), laplacianEigenvalue G i *
        (inner ℝ (laplacianEigenvectorBasis G i) x) ^ 2 := by
  let b := laplacianEigenvectorBasis G
  rw [← b.sum_inner_mul_inner x (laplacianOperator G x)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← (laplacianOperator_isSymmetric G) (b i) x, laplacianEigenvectorBasis_spec G i]
  simp [real_inner_comm, inner_smul_left]
  ring

/-- Parseval's identity for the Laplacian eigenbasis. -/
theorem laplacianEigenbasis_norm_sq (x : EuclideanSpace ℝ V) :
    ∑ i : Fin (Fintype.card V), (inner ℝ (laplacianEigenvectorBasis G i) x) ^ 2 = ‖x‖ ^ 2 := by
  exact (laplacianEigenvectorBasis G).sum_sq_inner_right x

/-- Laplacian eigenvalues are nonnegative. -/
theorem laplacianEigenvalue_nonneg (i : Fin (Fintype.card V)) :
    0 ≤ laplacianEigenvalue G i := by
  have hpos : (laplacianOperator G).IsPositive := by
    rw [laplacianOperator, Matrix.isPositive_toEuclideanLin_iff]
    exact G.posSemidef_lapMatrix ℝ
  exact hpos.nonneg_eigenvalues (by simp) i

/-- The Laplacian eigenvalue list is descending. -/
theorem laplacianEigenvalue_antitone : Antitone (laplacianEigenvalue G) := by
  exact (laplacianOperator_isSymmetric G).eigenvalues_antitone (by simp)

/-- Algebraic connectivity selects the penultimate eigenvalue in descending order. -/
theorem algebraicConnectivity_eq_laplacianEigenvalue (hV : 2 ≤ Fintype.card V) :
    algebraicConnectivity G hV = laplacianEigenvalue G ⟨Fintype.card V - 2, by omega⟩ := by
  unfold algebraicConnectivity laplacianEigenvalue
  rfl

/-- The Euclidean and function-coordinate kernels are linearly equivalent. -/
noncomputable def laplacianKernelEquiv :
    LinearMap.ker (laplacianOperator G) ≃ₗ[ℝ] LinearMap.ker ((G.lapMatrix ℝ).toLin') where
  toFun x := ⟨EuclideanSpace.equiv V ℝ x.val, by
    change (G.lapMatrix ℝ).toLin' (EuclideanSpace.equiv V ℝ x.val) = 0
    rw [← laplacianOperator_equiv_apply G x.val, x.property]
    simp
  ⟩
  invFun x := ⟨(EuclideanSpace.equiv V ℝ).symm x.val, by
    change laplacianOperator G ((EuclideanSpace.equiv V ℝ).symm x.val) = 0
    apply (EuclideanSpace.equiv V ℝ).injective
    rw [laplacianOperator_equiv_apply G ((EuclideanSpace.equiv V ℝ).symm x.val)]
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero]
    exact x.property
  ⟩
  left_inv x := by
    apply Subtype.ext
    change (EuclideanSpace.equiv V ℝ).symm (EuclideanSpace.equiv V ℝ x.val) = x.val
    exact (EuclideanSpace.equiv V ℝ).symm_apply_apply x.val
  right_inv x := by
    apply Subtype.ext
    change EuclideanSpace.equiv V ℝ ((EuclideanSpace.equiv V ℝ).symm x.val) = x.val
    exact (EuclideanSpace.equiv V ℝ).apply_symm_apply x.val
  map_add' x y := by apply Subtype.ext; simp
  map_smul' c x := by apply Subtype.ext; simp
/-- The dimension of the Euclidean Laplacian kernel is the component count. -/
theorem laplacianOperator_kernel_finrank :
    Module.finrank ℝ (LinearMap.ker (laplacianOperator G)) = Fintype.card G.ConnectedComponent := by
  calc
    Module.finrank ℝ (LinearMap.ker (laplacianOperator G)) =
        Module.finrank ℝ (LinearMap.ker ((G.lapMatrix ℝ).toLin')) :=
      (laplacianKernelEquiv G).finrank_eq
    _ = Fintype.card G.ConnectedComponent :=
      G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix.symm

/-- The multiplicity of the zero Laplacian eigenvalue is the number of components. -/
theorem laplacian_zeroEigenvalue_count :
    (Finset.univ.filter (fun i : Fin (Fintype.card V) => laplacianEigenvalue G i = 0)).card =
      Fintype.card G.ConnectedComponent := by
  have hn : Module.finrank ℝ (EuclideanSpace ℝ V) = Fintype.card V := by simp
  have hmult := (laplacianOperator_isSymmetric G).card_filter_eigenvalues_eq hn (0 : ℝ)
  calc
    (Finset.univ.filter (fun i : Fin (Fintype.card V) => laplacianEigenvalue G i = 0)).card =
        Module.finrank ℝ (Module.End.eigenspace (laplacianOperator G) 0) := by
      exact hmult
    _ = Module.finrank ℝ (LinearMap.ker (laplacianOperator G)) := by
      rw [Module.End.eigenspace_zero]
    _ = Fintype.card G.ConnectedComponent := laplacianOperator_kernel_finrank G

/-- For a nonnegative decreasing finite eigenvalue list with a zero last entry,
the second-smallest entry is positive exactly when zero has multiplicity one. -/
theorem secondLast_pos_iff_zero_count_one {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → ℝ) (hanti : Antitone f) (hnonneg : ∀ i, 0 ≤ f i)
    (hlast : f ⟨n - 1, by omega⟩ = 0) :
    0 < f ⟨n - 2, by omega⟩ ↔
      (Finset.univ.filter (fun i : Fin n => f i = 0)).card = 1 := by
  classical
  let i₂ : Fin n := ⟨n - 2, by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hi₂lt : i₂ < ilast := by
    rw [Fin.lt_def]
    simp [i₂, ilast]
    omega
  constructor
  · intro h₂
    have hfilter : Finset.univ.filter (fun i : Fin n => f i = 0) = {ilast} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hi
        by_contra hne
        have hval : (i : ℕ) ≤ n - 2 := by
          have hiLt := i.isLt
          have hnot : (i : ℕ) ≠ n - 1 := by
            intro h
            apply hne
            exact Fin.ext h
          omega
        have hle : i ≤ i₂ := by
          rw [Fin.le_iff_val_le_val]
          dsimp [i₂]
          exact hval
        have hpos : 0 < f i := lt_of_lt_of_le h₂ (hanti hle)
        exact (ne_of_gt hpos) hi
      · intro hi
        subst i
        simpa [ilast] using hlast
    simp [hfilter, ilast]
  · intro hcount
    by_contra h₂
    have hzero : f i₂ = 0 := le_antisymm (le_of_not_gt h₂) (hnonneg i₂)
    have hleone : (Finset.univ.filter (fun i : Fin n => f i = 0)).card ≤ 1 := by
      rw [hcount]
    have hEq := Finset.card_le_one.mp hleone i₂ (by simp [hzero]) ilast (by simpa [ilast] using hlast)
    exact (ne_of_lt hi₂lt) hEq

/-- A finite graph is connected exactly when it has one connected component. -/
theorem connected_iff_card_components_eq_one (hV : 2 ≤ Fintype.card V) :
    G.Connected ↔ Fintype.card G.ConnectedComponent = 1 := by
  constructor
  · intro hconn
    obtain ⟨v, hv⟩ := G.connected_iff_exists_forall_reachable.mp hconn
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨G.connectedComponentMk v, ?_⟩
    intro c
    obtain ⟨w, hw⟩ : ∃ w, G.connectedComponentMk w = c := Quot.exists_rep c
    rw [← hw, ConnectedComponent.eq]
    exact (hv w).symm
  · intro hcard
    obtain ⟨c, hc⟩ := Fintype.card_eq_one_iff.mp hcard
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := hne
    apply G.connected_iff_exists_forall_reachable.mpr
    refine ⟨v, fun w => ?_⟩
    rw [← ConnectedComponent.eq]
    exact (hc (G.connectedComponentMk v)).trans (hc (G.connectedComponentMk w)).symm

/-- Algebraic connectivity is positive exactly for connected finite graphs with at least two vertices. -/
@[book_ref "dm-s-cor-connected"]
theorem algebraicConnectivity_pos_iff_connected (hV : 2 ≤ Fintype.card V) :
    G.Connected ↔ 0 < algebraicConnectivity G hV := by
  let n := Fintype.card V
  let ilast : Fin n := ⟨n - 1, by omega⟩
  have hfilterPos : 0 < (Finset.univ.filter
      (fun i : Fin n => laplacianEigenvalue G i = 0)).card := by
    rw [laplacian_zeroEigenvalue_count G]
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := hne
    exact Fintype.card_pos_iff.mpr ⟨G.connectedComponentMk v⟩
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hfilterPos
  have hle : i ≤ ilast := by
    rw [Fin.le_iff_val_le_val]
    dsimp [ilast, n]
    omega
  have hlast : laplacianEigenvalue G ilast = 0 := by
    have hzero : laplacianEigenvalue G i = 0 := (Finset.mem_filter.mp hi).2
    have hle0 : laplacianEigenvalue G ilast ≤ 0 := by
      simpa [hzero] using laplacianEigenvalue_antitone G hle
    exact le_antisymm hle0 (laplacianEigenvalue_nonneg G ilast)
  have hseq := secondLast_pos_iff_zero_count_one (n := n) (by change 2 ≤ Fintype.card V; exact hV)
    (laplacianEigenvalue G) (laplacianEigenvalue_antitone G)
    (laplacianEigenvalue_nonneg G) hlast
  have hAlg : 0 < algebraicConnectivity G hV ↔
      (Finset.univ.filter (fun i : Fin n => laplacianEigenvalue G i = 0)).card = 1 := by
    rw [algebraicConnectivity_eq_laplacianEigenvalue G hV]
    exact hseq
  have hcomp := connected_iff_card_components_eq_one G hV
  have hcount : Fintype.card G.ConnectedComponent =
      (Finset.univ.filter (fun i : Fin n => laplacianEigenvalue G i = 0)).card := by
    exact (laplacian_zeroEigenvalue_count G).symm
  have hcompFilter : Fintype.card G.ConnectedComponent = 1 ↔
      (Finset.univ.filter (fun i : Fin n => laplacianEigenvalue G i = 0)).card = 1 := by
    rw [hcount]
  exact hcomp.trans (hcompFilter.trans hAlg.symm)

/-- The centered indicator vector of a finite vertex cut. -/
noncomputable def cutVector (S : Finset V) : V → ℝ :=
  fun v => (if v ∈ S then 1 else 0) - (S.card : ℝ) / Fintype.card V

/-- The cut vector is orthogonal to the constant vector. -/
theorem cutVector_sum_eq_zero (S : Finset V) (hV : 0 < Fintype.card V) :
    ∑ v : V, cutVector S v = 0 := by
  classical
  simp [cutVector, Finset.sum_sub_distrib]
  field_simp [show (Fintype.card V : ℝ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hV]
  ring

/-- Squared Euclidean norm of the centered indicator vector. -/
theorem cutVector_norm_sq (S : Finset V) (hV : 0 < Fintype.card V) :
    ∑ v : V, (cutVector S v) ^ 2 =
      (S.card : ℝ) * (1 - (S.card : ℝ) / Fintype.card V) := by
  classical
  let a : ℝ := (S.card : ℝ) / Fintype.card V
  have hinside : ∑ v ∈ S, (cutVector S v) ^ 2 = (S.card : ℝ) * (1 - a) ^ 2 := by
    calc
      ∑ v ∈ S, (cutVector S v) ^ 2 = ∑ v ∈ S, (1 - a) ^ 2 := by
        apply Finset.sum_congr rfl
        intro v hv
        simp [cutVector, a, hv]
      _ = (S.card : ℝ) * (1 - a) ^ 2 := by simp
  have houtside : ∑ v ∈ Sᶜ, (cutVector S v) ^ 2 =
      (Fintype.card V - S.card : ℕ) * a ^ 2 := by
    calc
      ∑ v ∈ Sᶜ, (cutVector S v) ^ 2 = ∑ v ∈ Sᶜ, a ^ 2 := by
        apply Finset.sum_congr rfl
        intro v hv
        simp [cutVector, a, Finset.mem_compl.mp hv]
      _ = (Fintype.card V - S.card : ℕ) * a ^ 2 := by simp [Finset.card_compl]
  have hsplit :
      ∑ v : V, (cutVector S v) ^ 2 =
        (S.card : ℝ) * (1 - a) ^ 2 +
          (Fintype.card V - S.card : ℕ) * a ^ 2 := by
    calc
      ∑ v : V, (cutVector S v) ^ 2 =
          (∑ v ∈ S, (cutVector S v) ^ 2) + (∑ v ∈ Sᶜ, (cutVector S v) ^ 2) :=
        (Finset.sum_add_sum_compl S (fun v : V => (cutVector S v) ^ 2)).symm
      _ = _ := by rw [hinside, houtside]
  rw [hsplit]
  dsimp [a]
  have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hV
  field_simp [hn]
  have hsle : S.card ≤ Fintype.card V := Finset.card_le_univ S
  rw [Nat.cast_sub hsle]
  ring_nf

/-- The edge boundary size counts each crossing edge in both orientations and divides by two. -/
@[book_ref "dm-s-def-expansion"]
noncomputable def edgeBoundarySize (S : Finset V) : ℝ :=
  (∑ u : V, ∑ v : V, if G.Adj u v ∧
    ((u ∈ S ∧ v ∉ S) ∨ (u ∉ S ∧ v ∈ S)) then 1 else 0) / 2

/-- The edge energy of the centered cut vector is the cut boundary size. -/
theorem laplacianEdgeEnergy_cutVector (S : Finset V) :
    laplacianEdgeEnergy G (cutVector S) = edgeBoundarySize G S := by
  classical
  unfold laplacianEdgeEnergy edgeBoundarySize cutVector
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hadj : G.Adj u v
  · by_cases huS : u ∈ S
    · by_cases hvS : v ∈ S
      · simp [hadj, huS, hvS]
      · simp [hadj, huS, hvS]
    · by_cases hvS : v ∈ S
      · simp [hadj, huS, hvS]
        ring_nf
        simp
      · simp [hadj, huS, hvS]
  · simp [hadj]

/-- The edge expansion is the minimum boundary-to-size ratio over nonempty
sets of size at most half the vertices, represented by the infimum of this finite set. -/
@[book_ref "dm-s-def-expansion"]
noncomputable def edgeExpansion (_hV : 2 ≤ Fintype.card V) : ℝ :=
  sInf {r : ℝ | ∃ S : Finset V, 0 < S.card ∧ 2 * S.card ≤ Fintype.card V ∧
    r = edgeBoundarySize G S / S.card}

/-- A fixed-degree expander family has growing vertex sets and a uniform positive
lower bound on edge expansion. -/
@[book_ref "dm-s-def-expander-family"]
noncomputable def IsFixedDegreeExpanderFamily (sizes : ℕ → ℕ)
    (graphs : ∀ i, SimpleGraph (Fin (sizes i))) (d : ℕ) : Prop :=
  by
  classical
  exact ∃ hsize : ∀ i, 2 ≤ sizes i,
    (∀ i, (graphs i).IsRegularOfDegree d) ∧
      Tendsto sizes atTop atTop ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ i,
        ε ≤ edgeExpansion (graphs i) (by simpa using hsize i)

/-- The simple random-walk transition matrix of a positive-degree regular graph. -/
@[book_ref "dm-s-def-random-walk"]
noncomputable def simpleRandomWalkTransition (d : ℕ) (_hd : 0 < d)
    (_hreg : G.IsRegularOfDegree d) : Matrix V V ℝ :=
  ((d : ℝ)⁻¹) • G.adjMatrix ℝ

/-- The lazy walk stays put with probability one half and otherwise takes one simple step. -/
@[book_ref "dm-s-def-random-walk"]
noncomputable def lazyRandomWalkTransition (d : ℕ) (hd : 0 < d)
    (hreg : G.IsRegularOfDegree d) : Matrix V V ℝ :=
  (1 / 2 : ℝ) • (1 + simpleRandomWalkTransition G d hd hreg)



/-- The normalized Laplacian of a positive-degree regular graph. -/
noncomputable def normalizedLaplacian (d : ℕ) (_hd : 0 < d) : Matrix V V ℝ :=
  1 - ((d : ℝ)⁻¹) • G.adjMatrix ℝ

/-- On a regular graph, the normalized Laplacian is the unnormalized one divided by the degree. -/
@[book_ref "dm-s-rem-normalization"]
theorem normalizedLaplacian_eq_scaled_laplacian (d : ℕ) (hd : 0 < d)
    (hreg : G.IsRegularOfDegree d) :
    normalizedLaplacian G d hd = ((d : ℝ)⁻¹) • G.lapMatrix ℝ := by
  rw [normalizedLaplacian, SimpleGraph.lapMatrix, hreg.degMatrix_eq ℝ, smul_sub]
  congr 1
  have hD : (d : Matrix V V ℝ) = (d : ℝ) • (1 : Matrix V V ℝ) := by
    ext i j
    simp [Matrix.smul_apply, Matrix.one_apply, Matrix.natCast_apply]
  rw [hD, smul_smul]
  simp [hd.ne']

/-- For a regular graph, the simple random walk is `I - L/d`. -/
theorem simpleRandomWalkTransition_eq_identity_sub_scaled_laplacian (d : ℕ) (hd : 0 < d)
    (hreg : G.IsRegularOfDegree d) :
    simpleRandomWalkTransition G d hd hreg =
      1 - ((d : ℝ)⁻¹) • G.lapMatrix ℝ := by
  ext i j
  have h := congrArg (fun M : Matrix V V ℝ => M i j)
    (normalizedLaplacian_eq_scaled_laplacian G d hd hreg)
  simp [simpleRandomWalkTransition, normalizedLaplacian, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply] at h ⊢
  linarith

/-- The lazy transition matrix is `I - L/(2d)` on a regular graph. -/
theorem lazyRandomWalkTransition_eq_identity_sub_scaled_laplacian (d : ℕ) (hd : 0 < d)
    (hreg : G.IsRegularOfDegree d) :
    lazyRandomWalkTransition G d hd hreg =
      1 - ((2 * (d : ℝ))⁻¹) • G.lapMatrix ℝ := by
  rw [lazyRandomWalkTransition, simpleRandomWalkTransition_eq_identity_sub_scaled_laplacian
    G d hd hreg]
  ext i j
  simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply]
  field_simp [hd.ne']
  ring

end DiscreteMathematics.SpectralGraphTheory

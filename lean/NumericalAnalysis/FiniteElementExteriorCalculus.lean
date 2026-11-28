module

public import Mathlib
public meta import WebMeta

@[expose] public section
namespace NumericalAnalysis.FiniteElementExteriorCalculus

universe u

/-- A cochain complex of real Hilbert spaces with bounded differentials. -/
@[book_ref "p13-feec-def-hilbert-complex"]
structure HilbertComplex (V : ℤ → Type u) [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)] where
  edge : ∀ i j : ℤ, i + 1 = j → V i →L[ℝ] V j
  edge_squared : ∀ i j l (hij : i + 1 = j) (hjl : j + 1 = l),
    (edge j l hjl).comp (edge i j hij) = 0

/-- The differential out of degree `k`. -/
def d {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    (C : HilbertComplex V) (k : ℤ) : V k →L[ℝ] V (k + 1) :=
  C.edge k (k + 1) rfl

@[book_ref "p13-feec-def-hilbert-complex"]
theorem d_squared {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    (C : HilbertComplex V) (k : ℤ) : (d C (k + 1)).comp (d C k) = 0 := by
  exact C.edge_squared k (k + 1) (k + 1 + 1) rfl rfl

/-- The differential entering degree `k`, with the integer-index equality made explicit. -/
def prevD {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    (C : HilbertComplex V) (k : ℤ) : V (k - 1) →L[ℝ] V k :=
  C.edge (k - 1) k (by omega)

theorem d_comp_prevD {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    (C : HilbertComplex V) (k : ℤ) : (d C k).comp (prevD C k) = 0 := by
  exact C.edge_squared (k - 1) k (k + 1) (by omega) rfl

/-- Cycles are the kernel of the degree-`k` differential. -/
@[book_ref "p13-feec-def-hilbert-complex"]
def cycles {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    (C : HilbertComplex V) (k : ℤ) : Submodule ℝ (V k) :=
  LinearMap.ker ((d C k).toLinearMap)

/-- Boundaries are the range of the preceding differential. -/
@[book_ref "p13-feec-def-hilbert-complex"]
def boundaries {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    (C : HilbertComplex V) (k : ℤ) : Submodule ℝ (V k) :=
  LinearMap.range ((prevD C k).toLinearMap)

/-- Every boundary is a cycle. -/
@[book_ref "p13-feec-def-hilbert-complex"]
theorem boundaries_le_cycles {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    (C : HilbertComplex V) (k : ℤ) : boundaries C k ≤ cycles C k := by
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
  change d C k (prevD C k y) = 0
  have h := congrArg (fun f => f y) (d_comp_prevD C k)
  simpa [ContinuousLinearMap.comp_apply] using h

/-- Cohomology is cycles modulo boundaries. -/
@[book_ref "p13-feec-def-hilbert-complex"]
abbrev Cohomology {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    (C : HilbertComplex V) (k : ℤ) :=
  cycles C k ⧸ (boundaries C k).comap (cycles C k).subtype

/-- Harmonic vectors are cycles orthogonal to all boundaries. -/
@[book_ref "p13-feec-def-hilbert-complex"]
noncomputable def harmonicSpace {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    (C : HilbertComplex V) (k : ℤ) : Submodule ℝ (V k) :=
  cycles C k ⊓ (boundaries C k)ᗮ

/-- A graded family of subspaces preserved by every differential of a Hilbert complex. -/
@[book_ref "p13-feec-def-cochain-proj"]
structure Subcomplex {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    (C : HilbertComplex V) where
  V_h : ∀ k, Submodule ℝ (V k)
  d_mem : ∀ i j (hij : i + 1 = j) (x : V i), x ∈ V_h i → C.edge i j hij x ∈ V_h j

/-- The differential of a subcomplex, restricted to its subspaces. -/
def edge_h {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} (S : Subcomplex C) (i j : ℤ) (hij : i + 1 = j) :
    S.V_h i →ₗ[ℝ] S.V_h j :=
  LinearMap.codRestrict (S.V_h j)
    ((C.edge i j hij).toLinearMap.domRestrict (S.V_h i))
    (fun x => S.d_mem i j hij x.1 x.2)

@[simp] theorem edge_h_val {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} (S : Subcomplex C) (i j : ℤ) (hij : i + 1 = j) (x : S.V_h i) :
    ((edge_h S i j hij x : S.V_h j) : V j) = C.edge i j hij x := rfl

def d_h {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} (S : Subcomplex C) (k : ℤ) : S.V_h k →ₗ[ℝ] S.V_h (k + 1) :=
  edge_h S k (k + 1) rfl

def prevD_h {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} (S : Subcomplex C) (k : ℤ) : S.V_h (k - 1) →ₗ[ℝ] S.V_h k :=
  edge_h S (k - 1) k (by omega)

theorem edge_h_squared {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} (S : Subcomplex C) (i j l : ℤ)
    (hij : i + 1 = j) (hjl : j + 1 = l) :
    (edge_h S j l hjl).comp (edge_h S i j hij) = 0 := by
  ext x
  change C.edge j l hjl (C.edge i j hij x.1) = 0
  have h := congrArg (fun f => f x.1) (C.edge_squared i j l hij hjl)
  simpa [ContinuousLinearMap.comp_apply] using h

def cycles_h {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} (S : Subcomplex C) (k : ℤ) : Submodule ℝ (S.V_h k) :=
  LinearMap.ker (d_h S k)

def boundaries_h {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} (S : Subcomplex C) (k : ℤ) : Submodule ℝ (S.V_h k) :=
  LinearMap.range (prevD_h S k)

theorem boundaries_h_le_cycles_h {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} (S : Subcomplex C) (k : ℤ) :
    boundaries_h S k ≤ cycles_h S k := by
  intro x hx
  obtain ⟨y, rfl⟩ := LinearMap.mem_range.mp hx
  change d_h S k (prevD_h S k y) = 0
  have h := congrArg (fun f => f y) (edge_h_squared S (k - 1) k (k + 1) (by omega) rfl)
  simpa [d_h, prevD_h] using h

abbrev Cohomology_h {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} (S : Subcomplex C) (k : ℤ) :=
  cycles_h S k ⧸ (boundaries_h S k).comap (cycles_h S k).subtype

/-- A uniformly bounded projection onto a subcomplex that commutes with the differential. -/
@[book_ref "p13-feec-def-cochain-proj"]
structure BoundedCochainProjection {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} (S : Subcomplex C) where
  π : ∀ k, V k →L[ℝ] V k
  mapsTo : ∀ k x, π k x ∈ S.V_h k
  fixes : ∀ k x, x ∈ S.V_h k → π k x = x
  commutes : ∀ i j (hij : i + 1 = j) x,
    C.edge i j hij (π i x) = π j (C.edge i j hij x)
  operatorBound : ℝ
  bound_nonneg : 0 ≤ operatorBound
  norm_le : ∀ k, ‖π k‖ ≤ operatorBound

def toSubspace {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} {S : Subcomplex C} (P : BoundedCochainProjection S) (k : ℤ) :
    V k →ₗ[ℝ] S.V_h k :=
  LinearMap.codRestrict (S.V_h k) (P.π k).toLinearMap (P.mapsTo k)

@[book_ref "p13-feec-exer-cochain"]
theorem cochainProjection_maps_cycles {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} {S : Subcomplex C} (P : BoundedCochainProjection S) (k : ℤ) :
    (cycles C k).map (toSubspace P k) ≤ cycles_h S k := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  change C.edge k (k + 1) rfl (P.π k y) = 0
  rw [P.commutes k (k + 1) rfl y]
  simpa [d] using congrArg (P.π (k + 1)) (LinearMap.mem_ker.mp hy)

@[book_ref "p13-feec-exer-cochain"]
theorem cochainProjection_maps_boundaries {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} {S : Subcomplex C} (P : BoundedCochainProjection S) (k : ℤ) :
    (boundaries C k).map (toSubspace P k) ≤ boundaries_h S k := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
  refine ⟨toSubspace P (k - 1) z, ?_⟩
  apply Subtype.ext
  change C.edge (k - 1) k (by omega) (P.π (k - 1) z) = P.π k (C.edge (k - 1) k (by omega) z)
  exact P.commutes (k - 1) k (by omega) z


def projectionOnCycles {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} {S : Subcomplex C} (P : BoundedCochainProjection S) (k : ℤ) :
    cycles C k →ₗ[ℝ] cycles_h S k :=
  LinearMap.codRestrict (cycles_h S k)
    ((toSubspace P k).comp (cycles C k).subtype)
    (fun x => by
      change d_h S k (toSubspace P k x) = 0
      apply Subtype.ext
      change C.edge k (k + 1) rfl (P.π k x) = 0
      rw [P.commutes k (k + 1) rfl x]
      simpa [d] using congrArg (P.π (k + 1)) (LinearMap.mem_ker.mp x.2))

def inclusionOnCycles {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} (S : Subcomplex C) (k : ℤ) :
    cycles_h S k →ₗ[ℝ] cycles C k :=
  LinearMap.codRestrict (cycles C k)
    ((S.V_h k).subtype.comp (cycles_h S k).subtype)
    (fun x => by
      have hx := LinearMap.mem_ker.mp x.2
      have hx' := congrArg (fun v : S.V_h (k + 1) => (v : V (k + 1))) hx
      change C.edge k (k + 1) rfl (x.1.1) = 0
      simpa [d_h] using hx')


@[book_ref "p13-feec-exer-cochain"]
theorem inclusion_maps_boundaries {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} (S : Subcomplex C) (k : ℤ) :
    (boundaries_h S k).map (S.V_h k).subtype ≤ boundaries C k := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hy
  refine ⟨(z : V (k - 1)), ?_⟩
  rfl

@[book_ref "p13-feec-exer-cochain"]
noncomputable def cohomologyMap {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} {S : Subcomplex C} (P : BoundedCochainProjection S) (k : ℤ) :
    Cohomology C k →ₗ[ℝ] Cohomology_h S k := by
  let p := (boundaries C k).comap (cycles C k).subtype
  let q := (boundaries_h S k).comap (cycles_h S k).subtype
  let f := projectionOnCycles P k
  have hf : p ≤ q.comap f := by
    intro x hx
    change f x ∈ q
    change (f x : S.V_h k) ∈ boundaries_h S k
    have hxB : (x : V k) ∈ boundaries C k := by
      simpa [p] using hx
    have hm : toSubspace P k (x : V k) ∈ (boundaries C k).map (toSubspace P k) :=
      Submodule.mem_map.mpr ⟨(x : V k), hxB, rfl⟩
    exact cochainProjection_maps_boundaries P k hm
  exact p.mapQ q f hf

@[book_ref "p13-feec-exer-cochain"]
noncomputable def cohomologyMapInclusion {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} {S : Subcomplex C} (k : ℤ) :
    Cohomology_h S k →ₗ[ℝ] Cohomology C k := by
  let p := (boundaries_h S k).comap (cycles_h S k).subtype
  let q := (boundaries C k).comap (cycles C k).subtype
  let f := inclusionOnCycles S k
  have hf : p ≤ q.comap f := by
    intro x hx
    change f x ∈ q
    change (f x : V k) ∈ boundaries C k
    have hxB : (x : S.V_h k) ∈ boundaries_h S k := by
      simpa [p] using hx
    have hm : ((S.V_h k).subtype) x ∈ (boundaries_h S k).map (S.V_h k).subtype :=
      Submodule.mem_map.mpr ⟨(x : S.V_h k), hxB, rfl⟩
    exact inclusion_maps_boundaries S k hm
  exact p.mapQ q f hf

@[book_ref "p13-feec-thm-cohomology-iso"]
theorem cohomologyMap_comp_inclusion {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} {S : Subcomplex C} (P : BoundedCochainProjection S) (k : ℤ) :
    (cohomologyMap P k).comp (cohomologyMapInclusion (S := S) k) = LinearMap.id := by
  ext q
  have hq : projectionOnCycles P k (inclusionOnCycles S k q) = q := by
    apply Subtype.ext
    apply Subtype.ext
    change P.π k (q.1.1) = q.1.1
    exact P.fixes k (q.1.1) q.1.2
  simp [cohomologyMap, cohomologyMapInclusion, hq]

@[book_ref "p13-feec-thm-cohomology-iso"]
theorem cohomologyMap_surjective {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} {S : Subcomplex C} (P : BoundedCochainProjection S) (k : ℤ) :
    Function.Surjective (cohomologyMap P k) := by
  intro y
  refine ⟨cohomologyMapInclusion (S := S) k y, ?_⟩
  have h := congrArg (fun f => f y) (cohomologyMap_comp_inclusion P k)
  simpa [LinearMap.comp_apply] using h

@[book_ref "p13-feec-thm-cohomology-iso"]
theorem cohomologyMapInclusion_injective {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} {S : Subcomplex C} (P : BoundedCochainProjection S) (k : ℤ) :
    Function.Injective (cohomologyMapInclusion (S := S) k) := by
  intro x y h
  have hcomp (a : Cohomology_h S k) : cohomologyMap P k (cohomologyMapInclusion (S := S) k a) = a := by
    have h' := congrArg (fun f => f a) (cohomologyMap_comp_inclusion P k)
    simpa [LinearMap.comp_apply] using h'
  calc
    x = cohomologyMap P k (cohomologyMapInclusion (S := S) k x) := (hcomp x).symm
    _ = cohomologyMap P k (cohomologyMapInclusion (S := S) k y) := by rw [h]
    _ = y := hcomp y

@[book_ref "p13-feec-thm-cohomology-iso"]
theorem discrete_poincare_transfer {V : ℤ → Type u} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
    {C : HilbertComplex V} {S : Subcomplex C} (P : BoundedCochainProjection S) (k : ℤ)
    (u : V k) (hu : u ∈ S.V_h k)
    (horth : ∀ v : S.V_h k, v ∈ cycles_h S k → inner ℝ u (v : V k) = 0)
    (cP : ℝ) (z w : V k)
    (hz : z ∈ cycles C k) (hdecomp : u = z + w)
    (hw : ‖w‖ ≤ cP * ‖d C k w‖) :
    ‖u‖ ≤ P.operatorBound * cP * ‖d C k u‖ := by
  have hz0 : d C k z = 0 := LinearMap.mem_ker.mp hz
  have hdu : d C k w = d C k u := by
    rw [hdecomp, map_add, hz0]
    simp
  let zh := projectionOnCycles P k ⟨z, hz⟩
  have horthz : inner ℝ u (P.π k z) = 0 := by
    have h := horth zh.1 zh.2
    simpa [zh, projectionOnCycles, toSubspace] using h
  have hproj : u = P.π k z + P.π k w := by
    calc
      u = P.π k u := (P.fixes k u hu).symm
      _ = P.π k (z + w) := by rw [hdecomp]
      _ = P.π k z + P.π k w := by simp
  have hinner : inner ℝ u u = inner ℝ u (P.π k w) := by
    calc
      inner ℝ u u = inner ℝ u (P.π k z + P.π k w) := congrArg (inner ℝ u) hproj
      _ = inner ℝ u (P.π k z) + inner ℝ u (P.π k w) := inner_add_right _ _ _
      _ = inner ℝ u (P.π k w) := by rw [horthz]; simp
  have hcs : ‖u‖ ^ 2 ≤ ‖u‖ * ‖P.π k w‖ := by
    calc
      ‖u‖ ^ 2 = inner ℝ u u := (real_inner_self_eq_norm_sq u).symm
      _ = inner ℝ u (P.π k w) := hinner
      _ ≤ ‖u‖ * ‖P.π k w‖ := real_inner_le_norm _ _
  have hπw : ‖P.π k w‖ ≤ P.operatorBound * cP * ‖d C k u‖ := by
    calc
      ‖P.π k w‖ ≤ ‖P.π k‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ P.operatorBound * ‖w‖ := mul_le_mul_of_nonneg_right (P.norm_le k) (norm_nonneg _) 
      _ ≤ P.operatorBound * (cP * ‖d C k w‖) :=
        mul_le_mul_of_nonneg_left hw P.bound_nonneg
      _ = P.operatorBound * cP * ‖d C k u‖ := by rw [hdu]; ring
  by_cases hu0 : u = 0
  · simp [hu0]
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hkey : ‖u‖ * ‖u‖ ≤ ‖u‖ * (P.operatorBound * cP * ‖d C k u‖) := by
      calc
        ‖u‖ * ‖u‖ ≤ ‖u‖ * ‖P.π k w‖ := by simpa [pow_two] using hcs
        _ ≤ ‖u‖ * (P.operatorBound * cP * ‖d C k u‖) :=
          mul_le_mul_of_nonneg_left hπw (norm_nonneg _) 
    exact le_of_mul_le_mul_left hkey hpos

@[book_ref "p13-feec-exer-hodge"]
theorem finiteDimensional_hodge_laplacian_ker
    {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (d : E →L[ℝ] F) (dPrev : G →L[ℝ] E) :
    LinearMap.ker ((d.adjoint.comp d + dPrev.comp dPrev.adjoint).toLinearMap) =
      LinearMap.ker d.toLinearMap ⊓ LinearMap.ker dPrev.adjoint.toLinearMap := by
  have hfirst (x : E) : inner ℝ ((d.adjoint.comp d) x) x = ‖d x‖ ^ 2 := by
    calc
      inner ℝ ((d.adjoint.comp d) x) x = inner ℝ (d.adjoint (d x)) x := rfl
      _ = inner ℝ (d x) (d x) := ContinuousLinearMap.adjoint_inner_left d x (d x)
      _ = ‖d x‖ ^ 2 := real_inner_self_eq_norm_sq (d x)
  have hsecond (x : E) : inner ℝ ((dPrev.comp dPrev.adjoint) x) x = ‖dPrev.adjoint x‖ ^ 2 := by
    calc
      inner ℝ ((dPrev.comp dPrev.adjoint) x) x = inner ℝ x (dPrev (dPrev.adjoint x)) := by
        rw [real_inner_comm, ContinuousLinearMap.comp_apply]
      _ = inner ℝ (dPrev.adjoint x) (dPrev.adjoint x) :=
        (ContinuousLinearMap.adjoint_inner_left dPrev (dPrev.adjoint x) x).symm
      _ = ‖dPrev.adjoint x‖ ^ 2 := real_inner_self_eq_norm_sq _
  have hsum (x : E) :
      inner ℝ ((d.adjoint.comp d + dPrev.comp dPrev.adjoint) x) x =
        ‖d x‖ ^ 2 + ‖dPrev.adjoint x‖ ^ 2 := by
    calc
      inner ℝ ((d.adjoint.comp d + dPrev.comp dPrev.adjoint) x) x =
          inner ℝ ((d.adjoint.comp d) x + (dPrev.comp dPrev.adjoint) x) x := by simp
      _ = inner ℝ ((d.adjoint.comp d) x) x + inner ℝ ((dPrev.comp dPrev.adjoint) x) x :=
          inner_add_left _ _ _
      _ = ‖d x‖ ^ 2 + ‖dPrev.adjoint x‖ ^ 2 := by rw [hfirst, hsecond]
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_inf]
  constructor
  · intro hx
    change (d.adjoint.comp d + dPrev.comp dPrev.adjoint) x = 0 at hx
    have hs := hsum x
    rw [hx, inner_zero_left] at hs
    have hd : ‖d x‖ = 0 := by nlinarith [norm_nonneg (d x), norm_nonneg (dPrev.adjoint x)]
    have hp : ‖dPrev.adjoint x‖ = 0 := by nlinarith [norm_nonneg (d x), norm_nonneg (dPrev.adjoint x)]
    exact ⟨norm_eq_zero.mp hd, norm_eq_zero.mp hp⟩
  · rintro ⟨hd, hp⟩
    change d x = 0 at hd
    change dPrev.adjoint x = 0 at hp
    change d.adjoint (d x) + dPrev (dPrev.adjoint x) = 0
    simp [hd, hp]
end NumericalAnalysis.FiniteElementExteriorCalculus

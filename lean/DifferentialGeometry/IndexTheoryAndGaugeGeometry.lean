module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace DifferentialGeometry.IndexTheoryAndGaugeGeometry

noncomputable section

variable {Vminus V Vplus : Type*}
  [NormedAddCommGroup Vminus] [InnerProductSpace ℝ Vminus] [FiniteDimensional ℝ Vminus]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Vplus] [InnerProductSpace ℝ Vplus] [FiniteDimensional ℝ Vplus]

/-- The finite-dimensional Hodge Laplacian in degree `k`, for adjacent differentials.
The inner-product spaces are real and finite-dimensional; no elliptic or manifold
regularity claim is encoded here. -/
@[book_ref "p9-ih-thm-hodge"]
def hodgeLaplacian (dPrev : Vminus →ₗ[ℝ] V) (d : V →ₗ[ℝ] Vplus) : V →ₗ[ℝ] V :=
  dPrev.comp (LinearMap.adjoint dPrev) + (LinearMap.adjoint d).comp d

/-- Harmonic vectors for the finite-dimensional Laplacian. -/
@[book_ref "p9-ih-thm-hodge"]
def harmonicSpace (dPrev : Vminus →ₗ[ℝ] V) (d : V →ₗ[ℝ] Vplus) : Submodule ℝ V :=
  (hodgeLaplacian dPrev d).ker

/-- Exact vectors in degree `k`. -/
@[book_ref "p9-ih-thm-hodge"]
def exactSpace (dPrev : Vminus →ₗ[ℝ] V) : Submodule ℝ V := dPrev.range

/-- Coexact vectors in degree `k`. -/
@[book_ref "p9-ih-thm-hodge"]
def coexactSpace (d : V →ₗ[ℝ] Vplus) : Submodule ℝ V :=
  (LinearMap.adjoint d).range

/-- The Hodge energy identity: the quadratic form of the Laplacian is the
sum of the squared norms of `d` and `dPrev*`. -/
theorem hodge_energy_identity (dPrev : Vminus →ₗ[ℝ] V) (d : V →ₗ[ℝ] Vplus) (x : V) :
    inner ℝ (hodgeLaplacian dPrev d x) x =
      ‖LinearMap.adjoint dPrev x‖ ^ 2 + ‖d x‖ ^ 2 := by
  simp only [hodgeLaplacian, LinearMap.add_apply, LinearMap.comp_apply, inner_add_left]
  have h1 : inner ℝ (dPrev (LinearMap.adjoint dPrev x)) x =
      ‖LinearMap.adjoint dPrev x‖ ^ 2 := by
    calc
      inner ℝ (dPrev (LinearMap.adjoint dPrev x)) x =
          inner ℝ x (dPrev (LinearMap.adjoint dPrev x)) := real_inner_comm _ _
      _ = inner ℝ (LinearMap.adjoint dPrev x) (LinearMap.adjoint dPrev x) :=
        (LinearMap.adjoint_inner_left dPrev (LinearMap.adjoint dPrev x) x).symm
      _ = ‖LinearMap.adjoint dPrev x‖ ^ 2 := by simp [inner_self_eq_norm_sq_to_K]
  have h2 : inner ℝ (LinearMap.adjoint d (d x)) x = ‖d x‖ ^ 2 := by
    calc
      inner ℝ (LinearMap.adjoint d (d x)) x = inner ℝ (d x) (d x) :=
        LinearMap.adjoint_inner_left d x (d x)
      _ = ‖d x‖ ^ 2 := by simp [inner_self_eq_norm_sq_to_K]
  rw [h1, h2]

/-- A vector is harmonic exactly when it is closed and coclosed. -/
@[book_ref "p9-ih-thm-hodge"]
theorem harmonic_iff_closed_coclosed (dPrev : Vminus →ₗ[ℝ] V) (d : V →ₗ[ℝ] Vplus) (x : V) :
    hodgeLaplacian dPrev d x = 0 ↔ d x = 0 ∧ LinearMap.adjoint dPrev x = 0 := by
  constructor
  · intro h
    have hs : ‖LinearMap.adjoint dPrev x‖ ^ 2 + ‖d x‖ ^ 2 = 0 := by
      calc
        _ = inner ℝ (hodgeLaplacian dPrev d x) x := (hodge_energy_identity dPrev d x).symm
        _ = 0 := by simp [h]
    have hPrevNorm : ‖LinearMap.adjoint dPrev x‖ = 0 := by
      nlinarith [norm_nonneg (LinearMap.adjoint dPrev x), norm_nonneg (d x)]
    have hNorm : ‖d x‖ = 0 := by
      nlinarith [norm_nonneg (LinearMap.adjoint dPrev x), norm_nonneg (d x)]
    exact ⟨norm_eq_zero.mp hNorm, norm_eq_zero.mp hPrevNorm⟩
  · rintro ⟨hd, hPrev⟩
    simp [hodgeLaplacian, hd, hPrev]

/-- Membership form of the harmonic characterization. -/
theorem harmonic_mem_iff (dPrev : Vminus →ₗ[ℝ] V) (d : V →ₗ[ℝ] Vplus) (x : V) :
    x ∈ harmonicSpace dPrev d ↔ d x = 0 ∧ LinearMap.adjoint dPrev x = 0 := by
  change hodgeLaplacian dPrev d x = 0 ↔ _
  exact harmonic_iff_closed_coclosed dPrev d x

/-- The three Hodge summands span the whole finite-dimensional cochain space.
The orthogonal-sum property is proved separately below using the complex identity. -/
@[book_ref "p9-ih-exer-finite-hodge"]
theorem finite_hodge_span (dPrev : Vminus →ₗ[ℝ] V) (d : V →ₗ[ℝ] Vplus)
    (_hcomplex : ∀ a, d (dPrev a) = 0) :
    harmonicSpace dPrev d ⊔ (exactSpace dPrev ⊔ coexactSpace d) = ⊤ := by
  have horth : (harmonicSpace dPrev d ⊔
      (exactSpace dPrev ⊔ coexactSpace d))ᗮ = ⊥ := by
    ext x
    constructor
    · intro hx
      have hxorth := (Submodule.mem_orthogonal _ _).mp hx
      have hEx (a : Vminus) : inner ℝ (dPrev a) x = 0 := by
        apply hxorth (dPrev a)
        apply (Submodule.mem_sup).2
        refine ⟨0, Submodule.zero_mem _, dPrev a, ?_, by simp⟩
        apply (Submodule.mem_sup).2
        exact ⟨dPrev a, LinearMap.mem_range_self dPrev a, 0, Submodule.zero_mem _, by simp⟩
      have hCx (b : Vplus) : inner ℝ (LinearMap.adjoint d b) x = 0 := by
        apply hxorth (LinearMap.adjoint d b)
        apply (Submodule.mem_sup).2
        refine ⟨0, Submodule.zero_mem _, LinearMap.adjoint d b, ?_, by simp⟩
        apply (Submodule.mem_sup).2
        exact ⟨0, Submodule.zero_mem _, LinearMap.adjoint d b, LinearMap.mem_range_self _ _, by simp⟩
      have hPrevSelf : inner ℝ (LinearMap.adjoint dPrev x) (LinearMap.adjoint dPrev x) = 0 := by
        calc
          _ = inner ℝ (dPrev (LinearMap.adjoint dPrev x)) x :=
            LinearMap.adjoint_inner_right dPrev (LinearMap.adjoint dPrev x) x
          _ = 0 := hEx (LinearMap.adjoint dPrev x)
      have hDSelf : inner ℝ (d x) (d x) = 0 := by
        calc
          _ = inner ℝ (LinearMap.adjoint d (d x)) x :=
            (LinearMap.adjoint_inner_left d x (d x)).symm
          _ = 0 := hCx (d x)
      have hClosed : d x = 0 := inner_self_eq_zero.mp hDSelf
      have hCoclosed : LinearMap.adjoint dPrev x = 0 := inner_self_eq_zero.mp hPrevSelf
      have hxH : x ∈ harmonicSpace dPrev d :=
        (harmonic_mem_iff dPrev d x).2 ⟨hClosed, hCoclosed⟩
      have hxAll : x ∈ harmonicSpace dPrev d ⊔
          (exactSpace dPrev ⊔ coexactSpace d) := by
        apply (Submodule.mem_sup).2
        exact ⟨x, hxH, 0, Submodule.zero_mem _, by simp⟩
      have hzero := hxorth x hxAll
      exact inner_self_eq_zero.mp hzero
    · intro hx
      change x = 0 at hx
      subst x
      exact Submodule.zero_mem _
  exact (Submodule.orthogonal_eq_bot_iff).mp horth

/-- Pairwise orthogonality of the harmonic, exact, and coexact subspaces of a
finite-dimensional real cochain complex. -/
theorem finite_hodge_orthogonality (dPrev : Vminus →ₗ[ℝ] V) (d : V →ₗ[ℝ] Vplus)
    (hcomplex : ∀ a, d (dPrev a) = 0) :
    (∀ h ∈ harmonicSpace dPrev d, ∀ e ∈ exactSpace dPrev, inner ℝ h e = 0) ∧
    (∀ h ∈ harmonicSpace dPrev d, ∀ c ∈ coexactSpace d, inner ℝ h c = 0) ∧
    (∀ e ∈ exactSpace dPrev, ∀ c ∈ coexactSpace d, inner ℝ e c = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h hh e he
    obtain ⟨a, rfl⟩ := (LinearMap.mem_range.mp he)
    have hprev := (harmonic_mem_iff dPrev d h).mp hh |>.2
    calc
      inner ℝ h (dPrev a) = inner ℝ (LinearMap.adjoint dPrev h) a :=
        (LinearMap.adjoint_inner_left dPrev a h).symm
      _ = 0 := by simp [hprev]
  · intro h hh c hc
    obtain ⟨b, rfl⟩ := (LinearMap.mem_range.mp hc)
    have hclosed := (harmonic_mem_iff dPrev d h).mp hh |>.1
    calc
      inner ℝ h (LinearMap.adjoint d b) = inner ℝ (d h) b :=
        LinearMap.adjoint_inner_right d h b
      _ = 0 := by simp [hclosed]
  · intro e he c hc
    obtain ⟨a, rfl⟩ := (LinearMap.mem_range.mp he)
    obtain ⟨b, rfl⟩ := (LinearMap.mem_range.mp hc)
    calc
      inner ℝ (dPrev a) (LinearMap.adjoint d b) = inner ℝ (d (dPrev a)) b :=
        LinearMap.adjoint_inner_right d (dPrev a) b
      _ = 0 := by simp [hcomplex a]

/-- Every vector is a sum of a harmonic, exact, and coexact component. -/
theorem finite_hodge_decomposition (dPrev : Vminus →ₗ[ℝ] V) (d : V →ₗ[ℝ] Vplus)
    (hcomplex : ∀ a, d (dPrev a) = 0) (x : V) :
    ∃ h e c, h ∈ harmonicSpace dPrev d ∧ e ∈ exactSpace dPrev ∧
      c ∈ coexactSpace d ∧ x = h + e + c := by
  have hx : x ∈ (⊤ : Submodule ℝ V) := by simp
  rw [← finite_hodge_span dPrev d hcomplex] at hx
  obtain ⟨h, hh, rest, hrest, hsum⟩ := (Submodule.mem_sup).mp hx
  obtain ⟨e, he, c, hc, hrestEq⟩ := (Submodule.mem_sup).mp hrest
  refine ⟨h, e, c, hh, he, hc, ?_⟩
  calc
    x = h + rest := hsum.symm
    _ = h + (e + c) := by rw [hrestEq]
    _ = h + e + c := by simp [add_assoc]

/-- Unique harmonic representative of each closed vector modulo exact vectors.
This is the finite-dimensional cohomology-representative content of Hodge theory. -/
@[book_ref "p9-ih-thm-hodge"]
theorem harmonic_representative_exists (dPrev : Vminus →ₗ[ℝ] V) (d : V →ₗ[ℝ] Vplus)
    (hcomplex : ∀ a, d (dPrev a) = 0) (x : V) (hx : d x = 0) :
    ∃ h ∈ harmonicSpace dPrev d, ∃ a, x = h + dPrev a := by
  obtain ⟨h, e, c, hh, he, hc, hsum⟩ := finite_hodge_decomposition dPrev d hcomplex x
  have hdh : d h = 0 := (harmonic_mem_iff dPrev d h).mp hh |>.1
  obtain ⟨a, rfl⟩ := (LinearMap.mem_range.mp he)
  have hdc : d c = 0 := by
    rw [hsum] at hx
    simp [map_add, hdh, hcomplex a] at hx
    exact hx
  obtain ⟨b, rfl⟩ := (LinearMap.mem_range.mp hc)
  have hself : inner ℝ (LinearMap.adjoint d b) (LinearMap.adjoint d b) = 0 := by
    calc
      _ = inner ℝ b (d (LinearMap.adjoint d b)) := LinearMap.adjoint_inner_left d (LinearMap.adjoint d b) b
      _ = 0 := by simp [hdc]
  have hczero : LinearMap.adjoint d b = 0 := inner_self_eq_zero.mp hself
  refine ⟨h, hh, a, ?_⟩
  simpa [hczero] using hsum

/-- Harmonic representatives are unique: a harmonic exact vector is zero. -/
theorem harmonic_representative_unique (dPrev : Vminus →ₗ[ℝ] V) (d : V →ₗ[ℝ] Vplus)
    (hcomplex : ∀ a, d (dPrev a) = 0) (h₁ h₂ : V)
    (hh₁ : h₁ ∈ harmonicSpace dPrev d) (hh₂ : h₂ ∈ harmonicSpace dPrev d)
    (hexact : h₁ - h₂ ∈ exactSpace dPrev) : h₁ = h₂ := by
  have hdiffH : h₁ - h₂ ∈ harmonicSpace dPrev d := by
    apply (harmonic_mem_iff dPrev d (h₁ - h₂)).2
    have h₁parts := (harmonic_mem_iff dPrev d h₁).mp hh₁
    have h₂parts := (harmonic_mem_iff dPrev d h₂).mp hh₂
    constructor <;> simp [map_sub, h₁parts, h₂parts]
  have horth := (finite_hodge_orthogonality dPrev d hcomplex).1 (h₁ - h₂) hdiffH (h₁ - h₂) hexact
  have hzero : inner ℝ (h₁ - h₂) (h₁ - h₂) = 0 := horth
  have hdiff : h₁ - h₂ = 0 := inner_self_eq_zero.mp hzero
  exact sub_eq_zero.mp hdiff

/-- A vector satisfying `D* D x = λx` is sent by `D` to the matching
`D D*` eigenspace. -/
theorem mckean_singer_eigenvector_map {Hplus Hminus : Type*}
    [NormedAddCommGroup Hplus] [InnerProductSpace ℝ Hplus] [FiniteDimensional ℝ Hplus]
    [NormedAddCommGroup Hminus] [InnerProductSpace ℝ Hminus] [FiniteDimensional ℝ Hminus]
    (D : Hplus →ₗ[ℝ] Hminus) (eigenvalue : ℝ) (x : Hplus)
    (hx : LinearMap.adjoint D (D x) = eigenvalue • x) :
    D (LinearMap.adjoint D (D x)) = eigenvalue • D x := by
  rw [hx, map_smul]

/-- On a nonzero eigenspace, `λ⁻¹ D*` is the inverse of `D` on eigenvectors. -/
theorem mckean_singer_eigenvector_inverse {Hplus Hminus : Type*}
    [NormedAddCommGroup Hplus] [InnerProductSpace ℝ Hplus] [FiniteDimensional ℝ Hplus]
    [NormedAddCommGroup Hminus] [InnerProductSpace ℝ Hminus] [FiniteDimensional ℝ Hminus]
    (D : Hplus →ₗ[ℝ] Hminus) (eigenvalue : ℝ) (x : Hplus) (heigenvalue : eigenvalue ≠ 0)
    (hx : LinearMap.adjoint D (D x) = eigenvalue • x) :
    eigenvalue⁻¹ • LinearMap.adjoint D (D x) = x := by
  rw [hx, smul_smul, inv_mul_cancel₀ heigenvalue, one_smul]

/-- Positive-eigenvalue eigenspaces of `D*D` and `DD*` are isomorphic. The
equivalence is implemented by `D`, with inverse `λ⁻¹D*`; all spaces here are
finite-dimensional real inner-product spaces. -/
@[book_ref "p9-ih-thm-mckean-singer"]
def mckean_singer_eigenspace_equiv {Hplus Hminus : Type*}
    [NormedAddCommGroup Hplus] [InnerProductSpace ℝ Hplus] [FiniteDimensional ℝ Hplus]
    [NormedAddCommGroup Hminus] [InnerProductSpace ℝ Hminus] [FiniteDimensional ℝ Hminus]
    (D : Hplus →ₗ[ℝ] Hminus) (eigenvalue : ℝ) (heigenvalue : eigenvalue ≠ 0) :
    {x : Hplus // LinearMap.adjoint D (D x) = eigenvalue • x} ≃
      {y : Hminus // D (LinearMap.adjoint D y) = eigenvalue • y} :=
  { toFun := fun x => ⟨D x.1, mckean_singer_eigenvector_map D eigenvalue x.1 x.2⟩
    invFun := fun y => ⟨eigenvalue⁻¹ • LinearMap.adjoint D y.1, by
      have hy' : LinearMap.adjoint D (D (LinearMap.adjoint D y.1)) =
          eigenvalue • LinearMap.adjoint D y.1 := by
        calc
          _ = LinearMap.adjoint D (eigenvalue • y.1) := by rw [y.2]
          _ = eigenvalue • LinearMap.adjoint D y.1 := by simp
      calc
        LinearMap.adjoint D (D (eigenvalue⁻¹ • LinearMap.adjoint D y.1)) =
            eigenvalue⁻¹ • LinearMap.adjoint D (D (LinearMap.adjoint D y.1)) := by simp [map_smul]
        _ = eigenvalue⁻¹ • (eigenvalue • LinearMap.adjoint D y.1) := by rw [hy']
        _ = eigenvalue • (eigenvalue⁻¹ • LinearMap.adjoint D y.1) := by
          simp [smul_smul, heigenvalue]
      ⟩
    left_inv := by
      rintro ⟨x, hx⟩
      apply Subtype.ext
      change eigenvalue⁻¹ • LinearMap.adjoint D (D x) = x
      exact mckean_singer_eigenvector_inverse D eigenvalue x heigenvalue hx
    right_inv := by
      rintro ⟨y, hy⟩
      apply Subtype.ext
      change D (eigenvalue⁻¹ • LinearMap.adjoint D y) = y
      calc
        D (eigenvalue⁻¹ • LinearMap.adjoint D y) =
            eigenvalue⁻¹ • D (LinearMap.adjoint D y) := by simp [map_smul]
        _ = eigenvalue⁻¹ • (eigenvalue • y) := by rw [hy]
        _ = y := by rw [smul_smul, inv_mul_cancel₀ heigenvalue, one_smul] }

/-- Finite spectral data for the heat-trace cancellation argument.  The data are
the positive eigenvalue lists and multiplicities supplied by a finite-dimensional
self-adjoint spectral decomposition; the eigenvector lemmas above prove the matching
multiplicity mechanism. -/
@[book_ref "p9-ih-thm-mckean-singer"]
structure McKeanSingerSpectralData where
  positiveSpectrum : Finset ℝ
  plusMultiplicity : ℝ → ℕ
  minusMultiplicity : ℝ → ℕ
  plusNullity : ℕ
  minusNullity : ℕ
  multiplicity_eq : ∀ eigenvalue ∈ positiveSpectrum,
    plusMultiplicity eigenvalue = minusMultiplicity eigenvalue

@[book_ref "p9-ih-thm-mckean-singer"]
def heatTracePlus (S : McKeanSingerSpectralData) (t : ℝ) : ℝ :=
  (S.plusNullity : ℝ) + ∑ eigenvalue ∈ S.positiveSpectrum,
    (S.plusMultiplicity eigenvalue : ℝ) * Real.exp (-t * eigenvalue)

@[book_ref "p9-ih-thm-mckean-singer"]
def heatTraceMinus (S : McKeanSingerSpectralData) (t : ℝ) : ℝ :=
  (S.minusNullity : ℝ) + ∑ eigenvalue ∈ S.positiveSpectrum,
    (S.minusMultiplicity eigenvalue : ℝ) * Real.exp (-t * eigenvalue)

/-- McKean–Singer cancellation for finite spectral data, valid for every real time.
For data coming from `D*D` and `DD*`, the paired positive eigenvalues cancel and
only the nullities remain. -/
@[book_ref "p9-ih-thm-mckean-singer"]
theorem mckean_singer_heat_trace (S : McKeanSingerSpectralData) (t : ℝ) :
    heatTracePlus S t - heatTraceMinus S t =
      (S.plusNullity : ℝ) - (S.minusNullity : ℝ) := by
  have hsum :
      (∑ eigenvalue ∈ S.positiveSpectrum,
        (S.plusMultiplicity eigenvalue : ℝ) * Real.exp (-t * eigenvalue)) =
      (∑ eigenvalue ∈ S.positiveSpectrum,
        (S.minusMultiplicity eigenvalue : ℝ) * Real.exp (-t * eigenvalue)) := by
    apply Finset.sum_congr rfl
    intro eigenvalue heigenvalue
    rw [S.multiplicity_eq eigenvalue heigenvalue]
  unfold heatTracePlus heatTraceMinus
  rw [hsum]
  ring

/-- The Yang–Mills action in the orthogonal self-dual/anti-self-dual splitting. -/
@[book_ref "p9-ih-thm-bogomolnyi"]
def yangMillsAction (energyPlus energyMinus : ℝ) : ℝ := energyPlus + energyMinus

/-- Bogomol'nyi scalar data: nonnegative squared norms and the topological
identity `8π²k = ‖F⁺‖² - ‖F⁻‖²`. This is the exact finite-energy algebra
behind the four-dimensional bound. -/
@[book_ref "p9-ih-thm-bogomolnyi"]
theorem yang_mills_bogomolnyi_bound (energyPlus energyMinus k : ℝ)
    (hPlus : 0 ≤ energyPlus) (hMinus : 0 ≤ energyMinus)
    (hTop : 8 * Real.pi ^ 2 * k = energyPlus - energyMinus) :
    yangMillsAction energyPlus energyMinus ≥ 8 * Real.pi ^ 2 * |k| := by
  have hconst : 0 ≤ 8 * Real.pi ^ 2 := by positivity
  have habs : |energyPlus - energyMinus| ≤ energyPlus + energyMinus := by
    apply abs_le.mpr
    constructor <;> linarith
  have htopabs : |energyPlus - energyMinus| = 8 * Real.pi ^ 2 * |k| := by
    rw [← hTop, abs_mul, abs_of_nonneg hconst]
  unfold yangMillsAction
  rw [← htopabs]
  exact habs

/-- Equality in the scalar Bogomol'nyi bound holds exactly when one duality
component vanishes: `energyMinus=0` is self-dual and `energyPlus=0` anti-self-dual. -/
@[book_ref "p9-ih-thm-bogomolnyi"]
theorem yang_mills_equality_iff (energyPlus energyMinus k : ℝ)
    (hPlus : 0 ≤ energyPlus) (hMinus : 0 ≤ energyMinus)
    (hTop : 8 * Real.pi ^ 2 * k = energyPlus - energyMinus) :
    yangMillsAction energyPlus energyMinus = 8 * Real.pi ^ 2 * |k| ↔
      energyPlus = 0 ∨ energyMinus = 0 := by
  have hconst : 0 < 8 * Real.pi ^ 2 := by positivity
  have htopabs : |energyPlus - energyMinus| = 8 * Real.pi ^ 2 * |k| := by
    rw [← hTop, abs_mul, abs_of_pos hconst]
  constructor
  · intro heq
    have hsum : energyPlus + energyMinus = |energyPlus - energyMinus| := by
      calc
        energyPlus + energyMinus = 8 * Real.pi ^ 2 * |k| := heq
        _ = |energyPlus - energyMinus| := htopabs.symm
    by_cases hle : energyPlus ≤ energyMinus
    · left
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hsum
      linarith
    · right
      have hle : energyMinus ≤ energyPlus := le_of_not_ge hle
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hsum
      linarith
  · rintro (hplus0 | hminus0)
    · have hk : k ≤ 0 := by
        by_contra hk
        have hpos : 0 < 8 * Real.pi ^ 2 * k := mul_pos hconst (lt_of_not_ge hk)
        rw [hTop, hplus0] at hpos
        linarith
      rw [yangMillsAction, hplus0, abs_of_nonpos hk]
      have hTop' : 8 * Real.pi ^ 2 * k = -energyMinus := by
        simpa [hplus0] using hTop
      nlinarith [hTop']
    · have hk : 0 ≤ k := by
        by_contra hk
        have hneg : 8 * Real.pi ^ 2 * k < 0 := mul_neg_of_pos_of_neg hconst (lt_of_not_ge hk)
        rw [hTop, hminus0] at hneg
        linarith
      rw [yangMillsAction, hminus0, abs_of_nonneg hk]
      have hTop' : 8 * Real.pi ^ 2 * k = energyPlus := by
        simpa [hminus0] using hTop
      nlinarith [hTop']

end
end DifferentialGeometry.IndexTheoryAndGaugeGeometry

module

public import Mathlib
public import Optimization.FinitelyGeneratedCones
import Optimization.ConvexGeometry
public meta import WebMeta


@[expose] public section

namespace Optimization.DualityAndKkt

/-- The decision-variable space `ℝⁿ`, represented as functions on `Fin n`. -/
abbrev Variable (n : ℕ) := Fin n → ℝ

/-- A nonempty optimization domain in a finite-dimensional real vector space. -/
structure Domain (n : ℕ) where
  carrier : Set (Variable n)
  nonempty : carrier.Nonempty

/-- Primal feasibility for inequalities `gᵢ x ≤ 0` and equalities `hⱼ x = 0`. -/
def Feasible {n m r : ℕ} (D : Domain n) (g : Fin m → Variable n → ℝ)
    (h : Fin r → Variable n → ℝ) (x : Variable n) : Prop :=
  x ∈ D.carrier ∧ (∀ i, g i x ≤ 0) ∧ ∀ j, h j x = 0

/-- The Lagrangian for a finite family of inequality and equality constraints. -/
@[book_ref "oc-u3-def-dual"]
def lagrangian {n m r : ℕ} (f : Variable n → ℝ) (g : Fin m → Variable n → ℝ)
    (h : Fin r → Variable n → ℝ) (x : Variable n) (lambda : Fin m → ℝ)
    (nu : Fin r → ℝ) : ℝ :=
  f x + (∑ i : Fin m, lambda i * g i x) + (∑ j : Fin r, nu j * h j x)

/-- The Lagrange dual function, as an extended-real infimum over the whole domain. -/
@[book_ref "oc-u3-def-dual"]
noncomputable def dualFunction {n m r : ℕ} (D : Domain n) (f : Variable n → ℝ)
    (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (lambda : Fin m → ℝ) (nu : Fin r → ℝ) : EReal :=
  sInf ((fun x => (lagrangian f g h x lambda nu : EReal)) '' D.carrier)

/-- The primal optimal value, with `+∞` for an empty feasible set. -/
@[book_ref "oc-u3-def-dual"]
noncomputable def primalValue {n m r : ℕ} (D : Domain n) (f : Variable n → ℝ)
    (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ) : EReal :=
  sInf ((fun x => (f x : EReal)) '' {x | Feasible D g h x})

/-- Dual feasibility: inequality multipliers are nonnegative and equality multipliers are unrestricted. -/
def DualFeasible {m : ℕ} (lambda : Fin m → ℝ) : Prop := ∀ i, 0 ≤ lambda i

/-- The optimal dual value, the supremum over all dual-feasible multiplier pairs. -/
@[book_ref "oc-u3-def-dual"]
noncomputable def dualValue {n m r : ℕ} (D : Domain n) (f : Variable n → ℝ)
    (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ) : EReal :=
  sSup ((fun z => dualFunction D f g h z.1 z.2) ''
    {z : (Fin m → ℝ) × (Fin r → ℝ) | DualFeasible z.1})

private theorem lagrangian_le_objective {n m r : ℕ} (f : Variable n → ℝ)
    (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ) (x : Variable n)
    (lambda : Fin m → ℝ) (nu : Fin r → ℝ) (hLam : DualFeasible lambda)
    (hg : ∀ i, g i x ≤ 0) (hh : ∀ j, h j x = 0) :
    lagrangian f g h x lambda nu ≤ f x := by
  have hineq : (∑ i : Fin m, lambda i * g i x) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    exact mul_nonpos_of_nonneg_of_nonpos (hLam i) (hg i)
  have heq : (∑ j : Fin r, nu j * h j x) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hh j, mul_zero]
  unfold lagrangian
  rw [heq]
  linarith

private theorem dualFunction_le_feasible {n m r : ℕ} (D : Domain n)
    (f : Variable n → ℝ) (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (lambda : Fin m → ℝ) (nu : Fin r → ℝ) (hLam : DualFeasible lambda)
    (x : Variable n) (hxD : x ∈ D.carrier) (hg : ∀ i, g i x ≤ 0) (hh : ∀ j, h j x = 0) :
    dualFunction D f g h lambda nu ≤ (f x : EReal) := by
  calc
    dualFunction D f g h lambda nu ≤ (lagrangian f g h x lambda nu : EReal) :=
      sInf_le (Set.mem_image_of_mem _ hxD)
    _ ≤ (f x : EReal) := by
      exact EReal.coe_le_coe_iff.mpr (lagrangian_le_objective f g h x lambda nu hLam hg hh)

private theorem dualFunction_le_primalValue {n m r : ℕ} (D : Domain n)
    (f : Variable n → ℝ) (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (lambda : Fin m → ℝ) (nu : Fin r → ℝ) (hLam : DualFeasible lambda) :
    dualFunction D f g h lambda nu ≤ primalValue D f g h := by
  unfold primalValue
  apply le_sInf
  rintro y ⟨x, hx, rfl⟩
  exact dualFunction_le_feasible D f g h lambda nu hLam x hx.1 hx.2.1 hx.2.2

/-- Weak duality: `q(λ,ν) ≤ d* ≤ p* ≤ f(x)` for every primal-feasible `x` and dual-feasible `λ`. -/
@[book_ref "oc-u3-thm-weak-duality"]
theorem weak_duality {n m r : ℕ} (D : Domain n) (f : Variable n → ℝ)
    (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (x : Variable n) (lambda : Fin m → ℝ) (nu : Fin r → ℝ)
    (hfeas : Feasible D g h x) (hLam : DualFeasible lambda) :
    dualFunction D f g h lambda nu ≤ dualValue D f g h ∧
    dualValue D f g h ≤ primalValue D f g h ∧
    primalValue D f g h ≤ (f x : EReal) := by
  have hqd : dualFunction D f g h lambda nu ≤ dualValue D f g h := by
    unfold dualValue
    apply le_sSup
    exact ⟨(lambda, nu), hLam, rfl⟩
  have hdp : dualValue D f g h ≤ primalValue D f g h := by
    unfold dualValue
    apply sSup_le
    rintro y ⟨z, hz, rfl⟩
    exact dualFunction_le_primalValue D f g h z.1 z.2 hz
  have hpx : primalValue D f g h ≤ (f x : EReal) := by
    unfold primalValue
    apply sInf_le
    exact Set.mem_image_of_mem _ (show x ∈ {y | Feasible D g h y} from hfeas)
  exact ⟨hqd, hdp, hpx⟩
/-- The dual function is concave on its dual-feasible finite domain. -/
@[book_ref "oc-u3-prop-dual-concave"]
theorem dual_function_concave {n m r : ℕ} (D : Domain n) (f : Variable n → ℝ)
    (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (lambdaA lambdaB : Fin m → ℝ) (nuA nuB : Fin r → ℝ) (t : ℝ)
    (h_t_nonneg : 0 ≤ t) (h_t_le_one : t ≤ 1)
    (h_lambdaA : DualFeasible lambdaA) (h_lambdaB : DualFeasible lambdaB)
    (h_qA : (⊥ : EReal) < dualFunction D f g h lambdaA nuA)
    (h_qB : (⊥ : EReal) < dualFunction D f g h lambdaB nuB) :
    DualFeasible (fun i => (1 - t) * lambdaA i + t * lambdaB i) ∧
      (⊥ : EReal) < dualFunction D f g h (fun i => (1 - t) * lambdaA i + t * lambdaB i)
        (fun j => (1 - t) * nuA j + t * nuB j) ∧
      (((1 - t) * (dualFunction D f g h lambdaA nuA).toReal +
          t * (dualFunction D f g h lambdaB nuB).toReal : ℝ) : EReal) ≤
        dualFunction D f g h (fun i => (1 - t) * lambdaA i + t * lambdaB i)
          (fun j => (1 - t) * nuA j + t * nuB j) := by
  let lambdaMid : Fin m → ℝ := fun i => (1 - t) * lambdaA i + t * lambdaB i
  let nuMid : Fin r → ℝ := fun j => (1 - t) * nuA j + t * nuB j
  let qA := dualFunction D f g h lambdaA nuA
  let qB := dualFunction D f g h lambdaB nuB
  have hweight1 : 0 ≤ 1 - t := by linarith
  have hqA_gt : (⊥ : EReal) < qA := by simpa [qA] using h_qA
  have hqB_gt : (⊥ : EReal) < qB := by simpa [qB] using h_qB
  have hqA_bot : qA ≠ (⊥ : EReal) := ne_of_gt hqA_gt
  have hqB_bot : qB ≠ (⊥ : EReal) := ne_of_gt hqB_gt
  have hqA_top : qA ≠ ⊤ := by
    obtain ⟨x, hx⟩ := D.nonempty
    have hqA_le : qA ≤ (lagrangian f g h x lambdaA nuA : EReal) := by
      dsimp [qA, dualFunction]
      exact sInf_le (Set.mem_image_of_mem _ hx)
    exact ne_of_lt (lt_of_le_of_lt hqA_le (EReal.coe_lt_top _))
  have hqB_top : qB ≠ ⊤ := by
    obtain ⟨x, hx⟩ := D.nonempty
    have hqB_le : qB ≤ (lagrangian f g h x lambdaB nuB : EReal) := by
      dsimp [qB, dualFunction]
      exact sInf_le (Set.mem_image_of_mem _ hx)
    exact ne_of_lt (lt_of_le_of_lt hqB_le (EReal.coe_lt_top _))
  have hqA_repr : (qA.toReal : EReal) = qA := EReal.coe_toReal hqA_top hqA_bot
  have hqB_repr : (qB.toReal : EReal) = qB := EReal.coe_toReal hqB_top hqB_bot
  have h_lambdaMid : DualFeasible lambdaMid := by
    intro i
    dsimp [lambdaMid]
    exact add_nonneg (mul_nonneg hweight1 (h_lambdaA i))
      (mul_nonneg h_t_nonneg (h_lambdaB i))
  have hconcave : (((1 - t) * qA.toReal + t * qB.toReal : ℝ) : EReal) ≤
      dualFunction D f g h lambdaMid nuMid := by
    unfold dualFunction
    apply le_sInf
    rintro y ⟨x, hx, rfl⟩
    have hqA_le : qA ≤ (lagrangian f g h x lambdaA nuA : EReal) := by
      dsimp [qA, dualFunction]
      exact sInf_le (Set.mem_image_of_mem _ hx)
    have hqB_le : qB ≤ (lagrangian f g h x lambdaB nuB : EReal) := by
      dsimp [qB, dualFunction]
      exact sInf_le (Set.mem_image_of_mem _ hx)
    have hqA_real_le : qA.toReal ≤ lagrangian f g h x lambdaA nuA := by
      have hle : (qA.toReal : EReal) ≤ (lagrangian f g h x lambdaA nuA : EReal) := by
        rw [hqA_repr]
        exact hqA_le
      exact EReal.coe_le_coe_iff.mp hle
    have hqB_real_le : qB.toReal ≤ lagrangian f g h x lambdaB nuB := by
      have hle : (qB.toReal : EReal) ≤ (lagrangian f g h x lambdaB nuB : EReal) := by
        rw [hqB_repr]
        exact hqB_le
      exact EReal.coe_le_coe_iff.mp hle
    have hlinear : lagrangian f g h x lambdaMid nuMid =
        (1 - t) * lagrangian f g h x lambdaA nuA +
          t * lagrangian f g h x lambdaB nuB := by
      simp [lagrangian, lambdaMid, nuMid, Finset.mul_sum, Finset.sum_add_distrib,
        mul_add, add_mul]
      ring
    apply EReal.coe_le_coe_iff.mpr
    rw [hlinear]
    exact add_le_add (mul_le_mul_of_nonneg_left hqA_real_le hweight1)
      (mul_le_mul_of_nonneg_left hqB_real_le h_t_nonneg)
  have hfinite_mid : (⊥ : EReal) < dualFunction D f g h lambdaMid nuMid :=
    lt_of_lt_of_le (EReal.bot_lt_coe _) hconcave
  refine ⟨h_lambdaMid, hfinite_mid, ?_⟩
  exact hconcave

/-- The coordinate gradient, using the derivative along each coordinate axis. -/
noncomputable def gradient {n : ℕ} (f : Variable n → ℝ) (x : Variable n) : Variable n :=
  fun i => deriv (fun t : ℝ => f (Function.update x i t)) (x i)

private theorem gradient_fderiv_single {n : ℕ} (f : Variable n → ℝ) (x : Variable n)
    (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    gradient f x i = fderiv ℝ f x (Pi.single i (1 : ℝ)) := by
  unfold gradient
  have hfx : DifferentiableAt ℝ f (Function.update x i (x i)) := by simpa using hf
  simpa [Function.comp_def, Function.update_self, deriv_update] using
    (fderiv_comp_deriv (x := x i) hfx (hasDerivAt_update x i (x i)).differentiableAt)

private theorem fderiv_eq_gradient_sum {n : ℕ} (f : Variable n → ℝ) (x y : Variable n)
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ f x (y - x) = ∑ i : Fin n, gradient f x i * (y i - x i) := by
  have hdecomp : y - x = ∑ i : Fin n, (y i - x i) • Pi.single i (1 : ℝ) := by
    classical
    ext k
    simp [Pi.single, Function.update_apply]
  calc
    fderiv ℝ f x (y - x) = fderiv ℝ f x (∑ i : Fin n, (y i - x i) • Pi.single i (1 : ℝ)) := by
      rw [hdecomp]
    _ = ∑ i : Fin n, fderiv ℝ f x ((y i - x i) • Pi.single i (1 : ℝ)) := map_sum _ _ _
    _ = ∑ i : Fin n, gradient f x i * (y i - x i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul, smul_eq_mul, ← gradient_fderiv_single f x hf i]
      ring

/-- The supporting-gradient inequality for a convex differentiable function on an open domain. -/
private theorem convex_gradient_support {n : ℕ} {s : Set (Variable n)} {f : Variable n → ℝ}
    (hconv : ConvexOn ℝ s f) (hopen : IsOpen s) (hdiff : DifferentiableOn ℝ f s)
    (x y : Variable n) (hx : x ∈ s) (hy : y ∈ s) :
    (∑ i : Fin n, gradient f x i * (y i - x i)) ≤ f y - f x := by
  let ψ : ℝ → ℝ := fun t => f (x + t • (y - x))
  have hpath : HasDerivAt (fun t : ℝ => x + t • (y - x)) (y - x) 0 := by
    simpa [add_comm] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).add_const x
  have hfx : DifferentiableAt ℝ f x := hdiff.differentiableAt (hopen.mem_nhds hx)
  have hψ : HasDerivAt ψ (fderiv ℝ f x (y - x)) 0 := by
    have hfx0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (y - x)) := by
      simpa using hfx.hasFDerivAt
    have hcomp : HasDerivAt (fun t : ℝ => f (x + t • (y - x)))
        (fderiv ℝ f x (y - x)) 0 := HasFDerivAt.comp_hasDerivAt (x := 0) hfx0 hpath
    simpa [ψ] using hcomp
  have hψ_zero : ψ 0 = f x := by simp [ψ]
  have hcombo (t : ℝ) : x + t • (y - x) = (1 - t) • x + t • y := by
    ext i
    simp
    ring
  have hconvex_point {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      ψ t ≤ (1 - t) * f x + t * f y := by
    have h := hconv.2 hx hy (sub_nonneg.mpr ht1) ht0 (by ring : (1 - t) + t = 1)
    change f (x + t • (y - x)) ≤ _
    rw [hcombo t]
    simpa only [smul_eq_mul] using h
  have hslope_bound {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
      t⁻¹ * (ψ t - ψ 0) ≤ f y - f x := by
    have hnum : ψ t - ψ 0 ≤ t * (f y - f x) := by
      rw [hψ_zero]
      nlinarith [hconvex_point (le_of_lt ht0) ht1]
    calc
      t⁻¹ * (ψ t - ψ 0) ≤ t⁻¹ * (t * (f y - f x)) :=
        mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr (le_of_lt ht0))
      _ = f y - f x := by field_simp [ne_of_gt ht0]
  have hbound : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), t⁻¹ * (ψ t - ψ 0) ≤ f y - f x := by
    have hlt1 : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)), t < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [self_mem_nhdsWithin, hlt1] with t ht0 ht1
    exact hslope_bound ht0 (le_of_lt ht1)
  have hlimit : Filter.Tendsto (fun t : ℝ => t⁻¹ * (ψ t - ψ 0)) (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds (fderiv ℝ f x (y - x))) := by
    simpa [ψ, smul_eq_mul] using hψ.tendsto_slope_zero_right
  have hderiv_bound : fderiv ℝ f x (y - x) ≤ f y - f x := le_of_tendsto hlimit hbound
  rw [fderiv_eq_gradient_sum f x y hfx] at hderiv_bound
  exact hderiv_bound

private theorem gradient_neg {n : ℕ} (f : Variable n → ℝ) (x : Variable n) (i : Fin n) :
    gradient (fun z => -f z) x i = -gradient f x i := by
  simp [gradient]


/-- The KKT system: primal and dual feasibility, stationarity, and complementary slackness. -/
@[book_ref "oc-u3-def-kkt"]
def KKTSystem {n m r : ℕ} (D : Domain n) (f : Variable n → ℝ)
    (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (x : Variable n) (lambda : Fin m → ℝ) (nu : Fin r → ℝ) : Prop :=
  IsOpen D.carrier ∧ DifferentiableOn ℝ f D.carrier ∧
    (∀ i, DifferentiableOn ℝ (g i) D.carrier) ∧ (∀ j, DifferentiableOn ℝ (h j) D.carrier) ∧
    Feasible D g h x ∧ DualFeasible lambda ∧ (∀ i, lambda i * g i x = 0) ∧
      (∀ k, gradient f x k + (∑ i : Fin m, lambda i * gradient (g i) x k) +
        (∑ j : Fin r, nu j * gradient (h j) x k) = 0)
/-- KKT conditions are sufficient for global optimality in a convex differentiable problem. -/
@[book_ref "oc-u3-thm-kkt-sufficiency"]
theorem kkt_sufficiency {n m r : ℕ} (D : Domain n) (f : Variable n → ℝ)
    (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (hDconv : Convex ℝ D.carrier) (hfconv : ConvexOn ℝ D.carrier f)
    (hgconv : ∀ i, ConvexOn ℝ D.carrier (g i))
    (hAffine : ∀ j, ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ, h j = fun z => A z + c)
    (x : Variable n) (lambda : Fin m → ℝ) (nu : Fin r → ℝ)
    (hKKT : KKTSystem D f g h x lambda nu) :
    (∀ y, Feasible D g h y → f x ≤ f y) ∧
      dualFunction D f g h lambda nu = dualValue D f g h ∧
      dualValue D f g h = primalValue D f g h := by
  rcases hKKT with ⟨hOpen, hfDiff, hgDiff, hhDiff, hxFeas, hDual, hComp, hStationary⟩
  let tangent : (Variable n → ℝ) → Variable n → ℝ := fun φ z =>
    ∑ k : Fin n, gradient φ x k * (z k - x k)
  have hAffineConvex (A : Variable n →ₗ[ℝ] ℝ) (c : ℝ) :
      ConvexOn ℝ D.carrier (fun z => A z + c) := by
    refine ⟨hDconv, ?_⟩
    intro u hu v hv a b ha hb hab
    have hcombo : A (a • u + b • v) + c = a • (A u + c) + b • (A v + c) := by
      calc
        A (a • u + b • v) + c = a • A u + b • A v + c := by simp only [map_add, map_smul]
        _ = a • (A u + c) + b • (A v + c) := by
          simp only [smul_eq_mul]
          calc
            a * A u + b * A v + c = a * A u + b * A v + (a + b) * c := by rw [hab]; ring
            _ = a * (A u + c) + b * (A v + c) := by ring
    exact hcombo.le

  have hAffineTangent (j : Fin r) (z : Variable n) (hz : z ∈ D.carrier) :
      tangent (h j) z = h j z - h j x := by
    obtain ⟨A, c, hA⟩ := hAffine j
    have hHconv : ConvexOn ℝ D.carrier (h j) := by
      simpa [hA] using hAffineConvex A c
    have hHnegConv : ConvexOn ℝ D.carrier (fun w => -h j w) := by
      have hBase : ConvexOn ℝ D.carrier (fun w => -A w + -c) := hAffineConvex (-A) (-c)
      have hEq : (fun w => -h j w) = fun w => -A w + -c := by
        funext w
        rw [hA]
        ring
      rw [hEq]
      exact hBase
    have hHlower : tangent (h j) z ≤ h j z - h j x := by
      simpa [tangent] using convex_gradient_support hHconv hOpen (hhDiff j) x z hxFeas.1 hz
    have hHneg := convex_gradient_support hHnegConv hOpen (hhDiff j).neg x z hxFeas.1 hz
    have hHupper : -(tangent (h j) z) ≤ -(h j z - h j x) := by
      simpa [tangent, gradient_neg, Finset.sum_neg_distrib, mul_neg, neg_sub] using hHneg
    exact le_antisymm hHlower (neg_le_neg_iff.mp hHupper)
  have hStationaryTangent (z : Variable n) :
      tangent f z + (∑ i : Fin m, lambda i * tangent (g i) z) +
        (∑ j : Fin r, nu j * tangent (h j) z) = 0 := by
    have hsumInterchange {p : ℕ} (a : Fin p → ℝ) (v : Fin p → Variable n) :
        (∑ k : Fin n, (∑ i : Fin p, a i * v i k) * (z k - x k)) =
          ∑ i : Fin p, a i * (∑ k : Fin n, v i k * (z k - x k)) := by
      calc
        _ = ∑ k : Fin n, ∑ i : Fin p, (a i * v i k) * (z k - x k) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.sum_mul]
        _ = ∑ i : Fin p, ∑ k : Fin n, (a i * v i k) * (z k - x k) := Finset.sum_comm
        _ = ∑ i : Fin p, a i * (∑ k : Fin n, v i k * (z k - x k)) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          ring
    have hsum : ∑ k : Fin n,
        (gradient f x k + (∑ i : Fin m, lambda i * gradient (g i) x k) +
          (∑ j : Fin r, nu j * gradient (h j) x k)) * (z k - x k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [hStationary k]
      simp
    have hExpand :
        (∑ k : Fin n,
          (gradient f x k + (∑ i : Fin m, lambda i * gradient (g i) x k) +
            (∑ j : Fin r, nu j * gradient (h j) x k)) * (z k - x k)) =
          tangent f z + (∑ i : Fin m, lambda i * tangent (g i) z) +
            (∑ j : Fin r, nu j * tangent (h j) z) := by
      calc
        _ = (∑ k : Fin n, gradient f x k * (z k - x k)) +
              (∑ k : Fin n, (∑ i : Fin m, lambda i * gradient (g i) x k) * (z k - x k)) +
              (∑ k : Fin n, (∑ j : Fin r, nu j * gradient (h j) x k) * (z k - x k)) := by
          simp only [add_mul, Finset.sum_add_distrib]
        _ = tangent f z + (∑ i : Fin m, lambda i * tangent (g i) z) +
              (∑ j : Fin r, nu j * tangent (h j) z) := by
          dsimp [tangent]
          rw [hsumInterchange lambda (fun i => gradient (g i) x)]
          rw [hsumInterchange nu (fun j => gradient (h j) x)]
    calc
      tangent f z + (∑ i : Fin m, lambda i * tangent (g i) z) +
          (∑ j : Fin r, nu j * tangent (h j) z) =
          ∑ k : Fin n,
            (gradient f x k + (∑ i : Fin m, lambda i * gradient (g i) x k) +
              (∑ j : Fin r, nu j * gradient (h j) x k)) * (z k - x k) := hExpand.symm
      _ = 0 := hsum
  have hFineq (z : Variable n) (hz : z ∈ D.carrier) : tangent f z ≤ f z - f x := by
    simpa [tangent] using convex_gradient_support hfconv hOpen hfDiff x z hxFeas.1 hz
  have hGineq (z : Variable n) (hz : z ∈ D.carrier) :
      (∑ i : Fin m, lambda i * tangent (g i) z) ≤
        ∑ i : Fin m, lambda i * (g i z - g i x) := by
    apply Finset.sum_le_sum
    intro i hi
    have hiSupport := convex_gradient_support (hgconv i) hOpen (hgDiff i) x z hxFeas.1 hz
    exact mul_le_mul_of_nonneg_left (by simpa [tangent] using hiSupport) (hDual i)
  have hHsum (z : Variable n) (hz : z ∈ D.carrier) :
      (∑ j : Fin r, nu j * tangent (h j) z) =
        ∑ j : Fin r, nu j * (h j z - h j x) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hAffineTangent j z hz]
  have hDeltaNonneg (z : Variable n) (hz : z ∈ D.carrier) :
      0 ≤ (f z - f x) + (∑ i : Fin m, lambda i * (g i z - g i x)) +
        (∑ j : Fin r, nu j * (h j z - h j x)) := by
    have hstationary := hStationaryTangent z
    rw [hHsum z hz] at hstationary
    linarith [hFineq z hz, hGineq z hz]
  have hLdiff (z : Variable n) :
      lagrangian f g h z lambda nu - lagrangian f g h x lambda nu =
        (f z - f x) + (∑ i : Fin m, lambda i * (g i z - g i x)) +
          (∑ j : Fin r, nu j * (h j z - h j x)) := by
    simp [lagrangian, Finset.sum_sub_distrib, mul_sub]
    ring
  have hLmin (z : Variable n) (hz : z ∈ D.carrier) :
      lagrangian f g h x lambda nu ≤ lagrangian f g h z lambda nu := by
    have hnonneg := hDeltaNonneg z hz
    have hdiff := hLdiff z
    linarith
  have hLx : lagrangian f g h x lambda nu = f x := by
    unfold lagrangian
    have hI : (∑ i : Fin m, lambda i * g i x) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact hComp i
    have hJ : (∑ j : Fin r, nu j * h j x) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [hxFeas.2.2 j, mul_zero]
    rw [hI, hJ]
    ring
  have hGlobal : ∀ z, Feasible D g h z → f x ≤ f z := by
    intro z hz
    have hLz := lagrangian_le_objective f g h z lambda nu hDual hz.2.1 hz.2.2
    have hmin := hLmin z hz.1
    linarith
  have hqeq : dualFunction D f g h lambda nu = (f x : EReal) := by
    apply le_antisymm
    · calc
        dualFunction D f g h lambda nu ≤ (lagrangian f g h x lambda nu : EReal) := by
          unfold dualFunction
          exact sInf_le (Set.mem_image_of_mem _ hxFeas.1)
        _ = (f x : EReal) := by rw [hLx]
    · unfold dualFunction
      apply le_sInf
      rintro v ⟨z, hz, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (by rw [← hLx]; exact hLmin z hz)
  have hprimal_upper : primalValue D f g h ≤ (f x : EReal) := by
    unfold primalValue
    apply sInf_le
    exact Set.mem_image_of_mem _ (show x ∈ {z | Feasible D g h z} from hxFeas)
  have hprimal_lower : (f x : EReal) ≤ primalValue D f g h := by
    unfold primalValue
    apply le_sInf
    rintro v ⟨z, hz, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hGlobal z hz)
  have hprimal_eq : primalValue D f g h = (f x : EReal) := le_antisymm hprimal_upper hprimal_lower
  have hweak := weak_duality D f g h x lambda nu hxFeas hDual
  have hdual_eq_primal : dualValue D f g h = primalValue D f g h := by
    apply le_antisymm hweak.2.1
    calc
      primalValue D f g h = (f x : EReal) := hprimal_eq
      _ = dualFunction D f g h lambda nu := hqeq.symm
      _ ≤ dualValue D f g h := hweak.1
  have hdual_pair_optimal : dualFunction D f g h lambda nu = dualValue D f g h := by
    calc
      dualFunction D f g h lambda nu = (f x : EReal) := hqeq
      _ = primalValue D f g h := hprimal_eq.symm
      _ = dualValue D f g h := hdual_eq_primal.symm
  exact ⟨hGlobal, hdual_pair_optimal, hdual_eq_primal⟩

/-- The active inequality indices at a point. -/
@[book_ref "oc-u3-def-cq"]
def ActiveSet {n m : ℕ} (g : Fin m → Variable n → ℝ) (x : Variable n) : Set (Fin m) :=
  {i | g i x = 0}

/-- LICQ: active inequality and equality gradients are linearly independent. -/
@[book_ref "oc-u3-def-cq"]
def LICQ {n m r : ℕ} (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (x : Variable n) : Prop :=
  ∀ alpha : Fin m → ℝ, (∀ i, i ∉ ActiveSet g x → alpha i = 0) → ∀ beta : Fin r → ℝ,
    (∀ k, (∑ i : Fin m, alpha i * gradient (g i) x k) +
      (∑ j : Fin r, beta j * gradient (h j) x k) = 0) →
    alpha = 0 ∧ beta = 0

/-- MFCQ: equality gradients are independent and there is a direction strictly decreasing all active inequalities. -/
@[book_ref "oc-u3-def-cq"]
def MFCQ {n m r : ℕ} (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (x : Variable n) : Prop :=
  (∀ beta : Fin r → ℝ,
    (∀ k, ∑ j : Fin r, beta j * gradient (h j) x k = 0) → beta = 0) ∧
    ∃ d : Variable n, (∀ j, ∑ k : Fin n, gradient (h j) x k * d k = 0) ∧
      ∀ i : ActiveSet g x, ∑ k : Fin n, gradient (g i.1) x k * d k < 0

private theorem licq_implies_mfcq {n m r : ℕ} (g : Fin m → Variable n → ℝ)
    (h : Fin r → Variable n → ℝ) (x : Variable n) (hlicq : LICQ g h x) : MFCQ g h x := by
  classical
  constructor
  · intro beta hbeta
    have hzero := hlicq (fun _ => 0) (by intro i hi; rfl) beta (by
      intro k
      simpa using hbeta k)
    exact hzero.2
  · let Q := (ActiveSet g x) ⊕ Fin r
    let M : Matrix Q (Fin n) ℝ := fun q k =>
      match q with
      | Sum.inl i => gradient (g i.1) x k
      | Sum.inr j => gradient (h j) x k
    have hRows : LinearIndependent ℝ M.row := by
      rw [Fintype.linearIndependent_iff]
      intro a ha
      let alpha : Fin m → ℝ := fun i =>
        if hi : i ∈ ActiveSet g x then a (Sum.inl ⟨i, hi⟩) else 0
      let beta : Fin r → ℝ := fun j => a (Sum.inr j)
      have hactive (k : Fin n) :
          (∑ i : ActiveSet g x, a (Sum.inl i) * gradient (g i.1) x k) =
            ∑ i : Fin m, alpha i * gradient (g i) x k := by
        calc
          (∑ i : ActiveSet g x, a (Sum.inl i) * gradient (g i.1) x k) =
              ∑ i : ActiveSet g x, alpha i.1 * gradient (g i.1) x k := by
                apply Finset.sum_congr rfl
                intro i hi
                simp [alpha, i.2]
          _ = ∑ i ∈ Finset.univ with i ∈ ActiveSet g x, alpha i * gradient (g i) x k := by
                rw [← Finset.sum_subtype_eq_sum_filter]
                simp
          _ = ∑ i : Fin m, alpha i * gradient (g i) x k := by
                apply Finset.sum_subset (Finset.filter_subset _ _)
                intro i hi hnot
                have hInactive : i ∉ ActiveSet g x := by
                  intro hmem
                  exact hnot (by simp [hmem])
                simp [alpha, hInactive]
      have hcoord (k : Fin n) : (∑ q : Q, a q * M q k) = 0 := by
        have hk := congrFun ha k
        simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
        change (∑ q : Q, a q * M q k) = 0 at hk
        simpa only [smul_eq_mul] using hk
      have hcombo (k : Fin n) :
          (∑ i : Fin m, alpha i * gradient (g i) x k) +
            (∑ j : Fin r, beta j * gradient (h j) x k) = 0 := by
        have hk := hcoord k
        have hs :
            (∑ i : ActiveSet g x, a (Sum.inl i) * gradient (g i.1) x k) +
              (∑ j : Fin r, a (Sum.inr j) * gradient (h j) x k) = 0 := by
          simpa [Fintype.sum_sum_type, Q, M] using hk
        rw [hactive k] at hs
        simpa [beta] using hs
      have hzero := hlicq alpha (by
        intro i hi
        simp [alpha, hi]) beta hcombo
      intro q
      cases q with
      | inl i =>
          have hi := congrFun hzero.1 i.1
          simpa [alpha, i.2] using hi
      | inr j =>
          exact congrFun hzero.2 j
    have hsurj := hRows.mulVec_surjective
    let target : Q → ℝ := fun q => match q with | Sum.inl _ => -1 | Sum.inr _ => 0
    obtain ⟨d, hd⟩ := hsurj target
    refine ⟨d, ?_, ?_⟩
    · intro j
      have hj := congrFun hd (Sum.inr j)
      simpa [Matrix.mulVec, M, target, dotProduct, mul_comm] using hj
    · intro i
      have hi := congrFun hd (Sum.inl i)
      have hi' : (∑ k : Fin n, gradient (g i.1) x k * d k) = -1 := by
        simpa [Matrix.mulVec, M, target, dotProduct, mul_comm] using hi
      linarith

private theorem eventually_lt_zero_of_hasDerivAt_neg {φ : ℝ → ℝ} {c : ℝ}
    (hderiv : HasDerivAt φ c 0) (hc : c < 0) (hzero : φ 0 = 0) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), φ t < 0 := by
  have hslope : Filter.Tendsto (slope φ 0) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds c) :=
    hderiv.tendsto_slope.mono_left (nhdsWithin_mono (0 : ℝ) (by
      intro t ht
      simpa using (ne_of_gt ht)))
  have hnegative : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), slope φ 0 t < 0 :=
    hslope.eventually (Iio_mem_nhds hc)
  have hpositive : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa using ht
  filter_upwards [hnegative, hpositive] with t hst ht
  have hquot : (φ t - φ 0) / t < 0 := by
    simpa [slope_def_field] using hst
  /- The strict positivity of `t` turns the negative slope into a negative value. -/
  have hquot' : φ t / t < 0 := by simpa [hzero] using hquot
  calc
    φ t = t * (φ t / t) := by field_simp [ne_of_gt ht]
    _ < t * 0 := mul_lt_mul_of_pos_left hquot' ht
    _ = 0 := by ring

private theorem nonneg_of_hasDerivAt_right_localMin {φ : ℝ → ℝ} {c : ℝ}
    (hderiv : HasDerivAt φ c 0)
    (hmin : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), φ 0 ≤ φ t) : 0 ≤ c := by
  have hslope : Filter.Tendsto (slope φ 0) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds c) :=
    hderiv.tendsto_slope.mono_left (nhdsWithin_mono (0 : ℝ) (by
      intro t ht
      simpa using (ne_of_gt ht)))
  have hnonneg : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ slope φ 0 t := by
    filter_upwards [hmin, self_mem_nhdsWithin] with t hmin ht
    have htpos : 0 < t := by simpa using ht
    have hquot : 0 ≤ (φ t - φ 0) / t :=
      div_nonneg (sub_nonneg.mpr hmin) (le_of_lt htpos)
    simpa [slope_def_field] using hquot
  by_contra hnot
  have hc : c < 0 := lt_of_not_ge hnot
  have hnegative : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), slope φ 0 t < 0 :=
    hslope.eventually (Iio_mem_nhds hc)
  have hfalse : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), False := by
    filter_upwards [hnonneg, hnegative] with t hge hlt
    exact (not_lt_of_ge hge) hlt
  obtain ⟨t, ht⟩ := hfalse.exists
  exact ht

private theorem fderiv_eq_gradient_direction {n : ℕ} (φ : Variable n → ℝ)
    (x d : Variable n) (hφ : DifferentiableAt ℝ φ x) :
    fderiv ℝ φ x d = ∑ k : Fin n, gradient φ x k * d k := by
  simpa using fderiv_eq_gradient_sum φ x (x + d) hφ

private theorem exists_feasible_curve_of_strict_direction {n m r : ℕ}
    (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ) (x : Variable n)
    (hEqIndep : ∀ beta : Fin r → ℝ,
      (∀ k, ∑ j : Fin r, beta j * gradient (h j) x k = 0) → beta = 0)
    (hgC1 : ∀ i, ContDiffAt ℝ 1 (g i) x) (hhC1 : ∀ j, ContDiffAt ℝ 1 (h j) x)
    (hgFeas : ∀ i, g i x ≤ 0) (hhFeas : ∀ j, h j x = 0)
    (d : Variable n) (hdh : ∀ j, ∑ k : Fin n, gradient (h j) x k * d k = 0)
    (hdg : ∀ i : ActiveSet g x, ∑ k : Fin n, gradient (g i.1) x k * d k < 0) :
    ∃ gamma : ℝ → Variable n, gamma 0 = x ∧ HasDerivAt gamma d 0 ∧
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (∀ i, g i (gamma t) ≤ 0) ∧ ∀ j, h j (gamma t) = 0 := by
  classical
  let B : Matrix (Fin r) (Fin n) ℝ := fun j k => gradient (h j) x k
  have hRows : LinearIndependent ℝ B.row := by
    rw [Fintype.linearIndependent_iff]
    intro beta hsum j
    apply congrFun (hEqIndep beta ?_) j
    intro k
    have hk := congrFun hsum k
    simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
    simpa [B, Matrix.row] using hk
  have hBsurj : Function.Surjective B.mulVec := hRows.mulVec_surjective
  let H : Variable n → Variable r := fun y j => h j y
  have hHC1 : ContDiffAt ℝ 1 H x := (contDiffAt_pi).2 hhC1
  have hHdiff (j : Fin r) : DifferentiableAt ℝ (h j) x :=
    (hhC1 j).differentiableAt (by norm_num)
  have hHderiv (v : Variable n) : fderiv ℝ H x v = Matrix.mulVec B v := by
    ext j
    rw [fderiv_pi hHdiff]
    simpa [Matrix.mulVec, B, dotProduct] using
      fderiv_eq_gradient_direction (h j) x v (hHdiff j)
  have hsurj : Function.Surjective (fderiv ℝ H x) := by
    intro y
    obtain ⟨v, hv⟩ := hBsurj y
    refine ⟨v, ?_⟩
    rw [hHderiv v]
    exact hv
  have hrange : (fderiv ℝ H x).range = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hdH : fderiv ℝ H x d = 0 := by
    rw [hHderiv d]
    ext j
    simpa [Matrix.mulVec, B, dotProduct] using hdh j
  let dker : (fderiv ℝ H x).ker := ⟨d, hdH⟩
  have hHstrict : HasStrictFDerivAt H (fderiv ℝ H x) x :=
    hHC1.hasStrictFDerivAt (by norm_num)
  let gamma : ℝ → Variable n := fun t =>
    hHstrict.implicitFunction H (fderiv ℝ H x) hrange (H x) (t • dker)
  have hgamma0 : gamma 0 = x := by simp [gamma]
  have hparam : HasDerivAt (fun t : ℝ => t • dker) dker 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const dker
  have hgammaDeriv : HasDerivAt gamma d 0 := by
    have hcurve := (hHstrict.to_implicitFunction hrange).hasFDerivAt
    have hcomp := hcurve.comp_hasDerivAt_of_eq (0 : ℝ) hparam (by simp)
    simpa [gamma, dker, Function.comp_def] using hcomp
  have hgammaTendsto : Filter.Tendsto gamma (nhds 0) (nhds x) := by
    have h := hgammaDeriv.continuousAt.tendsto
    simpa [hgamma0] using h
  have hparamTendsto : Filter.Tendsto (fun t : ℝ => (H x, t • dker))
      (nhds 0) (nhds (H x, (0 : (fderiv ℝ H x).ker))) := by
    simpa using Filter.Tendsto.prodMk_nhds tendsto_const_nhds hparam.continuousAt.tendsto
  have hmap := hparamTendsto.eventually (hHstrict.map_implicitFunction_eq hrange)
  have hHcurve : ∀ᶠ t in nhds 0, H (gamma t) = H x := by
    filter_upwards [hmap] with t ht
    simpa [gamma] using ht
  have hEqCurve : ∀ᶠ t in nhds 0, ∀ j, h j (gamma t) = 0 := by
    filter_upwards [hHcurve] with t ht j
    have hj := congrFun ht j
    simpa [H, hhFeas j] using hj
  have hEqCurveWithin : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ∀ j, h j (gamma t) = 0 := hEqCurve.filter_mono nhdsWithin_le_nhds
  have hpathDeriv (φ : Variable n → ℝ) (hφ : ContDiffAt ℝ 1 φ x) :
      HasDerivAt (fun t : ℝ => φ (gamma t)) (fderiv ℝ φ x d) 0 := by
    have hφdiff := hφ.differentiableAt (by norm_num)
    have hφderiv : HasFDerivAt φ (fderiv ℝ φ x) x := hφdiff.hasFDerivAt
    simpa [hgamma0, Function.comp_def] using
      hφderiv.comp_hasDerivAt_of_eq (0 : ℝ) hgammaDeriv (by simp [hgamma0])
  have hactiveNeg (i : ActiveSet g x) :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), g i.1 (gamma t) < 0 := by
    have hderiv := hpathDeriv (g i.1) (hgC1 i.1)
    rw [fderiv_eq_gradient_direction (g i.1) x d ((hgC1 i.1).differentiableAt (by norm_num))] at hderiv
    exact eventually_lt_zero_of_hasDerivAt_neg hderiv (hdg i)
      (by simpa [hgamma0, ActiveSet] using i.2)
  have hinactiveNeg (i : Fin m) (hi : i ∉ ActiveSet g x) :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), g i (gamma t) < 0 := by
    have hgxi : g i x < 0 := by
      rcases eq_or_lt_of_le (hgFeas i) with hzero | hlt
      · exact (hi (by simpa [ActiveSet] using hzero)).elim
      · exact hlt
    have hlimit : Filter.Tendsto (fun t : ℝ => g i (gamma t)) (nhds 0) (nhds (g i x)) :=
      (hgC1 i).continuousAt.tendsto.comp hgammaTendsto
    exact (hlimit.eventually (Iio_mem_nhds hgxi)).filter_mono nhdsWithin_le_nhds
  have hineq (i : Fin m) :
      ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), g i (gamma t) ≤ 0 := by
    by_cases hi : i ∈ ActiveSet g x
    · exact (hactiveNeg ⟨i, hi⟩).mono fun _ hgi => le_of_lt hgi
    · exact (hinactiveNeg i hi).mono fun _ hgi => le_of_lt hgi
  have hineqAll : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ i, g i (gamma t) ≤ 0 := by
    simpa using (Finset.eventually_all (Finset.univ : Finset (Fin m))).2 (by
      intro i hi
      exact hineq i)
  refine ⟨gamma, hgamma0, hgammaDeriv, ?_⟩
  filter_upwards [hineqAll, hEqCurveWithin] with t hineqt heqt
  exact ⟨hineqt, heqt⟩

private theorem first_order_nonneg_of_strict_direction {n m r : ℕ}
    (f : Variable n → ℝ) (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (x : Variable n) (hfC1 : ContDiffAt ℝ 1 f x)
    (hgC1 : ∀ i, ContDiffAt ℝ 1 (g i) x) (hhC1 : ∀ j, ContDiffAt ℝ 1 (h j) x)
    (hEqIndep : ∀ beta : Fin r → ℝ,
      (∀ k, ∑ j : Fin r, beta j * gradient (h j) x k = 0) → beta = 0)
    (hgFeas : ∀ i, g i x ≤ 0) (hhFeas : ∀ j, h j x = 0)
    (hopt : ∀ᶠ y in nhdsWithin x
      {y : Variable n | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0}, f x ≤ f y)
    (d : Variable n) (hdh : ∀ j, ∑ k : Fin n, gradient (h j) x k * d k = 0)
    (hdg : ∀ i : ActiveSet g x, ∑ k : Fin n, gradient (g i.1) x k * d k < 0) :
    0 ≤ ∑ k : Fin n, gradient f x k * d k := by
  obtain ⟨gamma, hgamma0, hgammaDeriv, hgammaFeas⟩ :=
    exists_feasible_curve_of_strict_direction g h x hEqIndep hgC1 hhC1 hgFeas hhFeas
      d hdh hdg
  have hgammaTendsto : Filter.Tendsto gamma (nhds 0) (nhds x) := by
    simpa [hgamma0] using hgammaDeriv.continuousAt.tendsto
  have hgammaWithin : Filter.Tendsto gamma (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhdsWithin x {y : Variable n | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0}) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hgammaTendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hgammaFeas] with t ht
    exact ht
  have hpathOpt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), f x ≤ f (gamma t) :=
    hgammaWithin.eventually hopt
  let psi : ℝ → ℝ := fun t => f (gamma t)
  have hpsiMin : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), psi 0 ≤ psi t := by
    filter_upwards [hpathOpt] with t ht
    simpa [psi, hgamma0] using ht
  have hfdiff := hfC1.differentiableAt (by norm_num)
  have hpsiDeriv : HasDerivAt psi (∑ k : Fin n, gradient f x k * d k) 0 := by
    have hfderiv : HasFDerivAt f (fderiv ℝ f x) x := hfdiff.hasFDerivAt
    have hcomp := hfderiv.comp_hasDerivAt_of_eq (0 : ℝ) hgammaDeriv (by simp [hgamma0])
    rw [fderiv_eq_gradient_direction f x d hfdiff] at hcomp
    simpa [psi, Function.comp_def] using hcomp
  exact nonneg_of_hasDerivAt_right_localMin hpsiDeriv hpsiMin

private theorem coordinate_sum_add_smul {n : ℕ} (a d e : Variable n) (ε : ℝ) :
    (∑ k : Fin n, a k * (d + ε • e) k) =
      (∑ k : Fin n, a k * d k) + ε * (∑ k : Fin n, a k * e k) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    (∑ k : Fin n, a k * (d k + ε * e k)) =
        ∑ k : Fin n, (a k * d k + ε * (a k * e k)) := by
          apply Finset.sum_congr rfl
          intro k hk
          ring
    _ = (∑ k : Fin n, a k * d k) + ε * (∑ k : Fin n, a k * e k) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]

private theorem first_order_nonneg_of_weak_direction {n m r : ℕ}
    (f : Variable n → ℝ) (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (x : Variable n) (hMFCQ : MFCQ g h x) (hfC1 : ContDiffAt ℝ 1 f x)
    (hgC1 : ∀ i, ContDiffAt ℝ 1 (g i) x) (hhC1 : ∀ j, ContDiffAt ℝ 1 (h j) x)
    (hgFeas : ∀ i, g i x ≤ 0) (hhFeas : ∀ j, h j x = 0)
    (hopt : ∀ᶠ y in nhdsWithin x
      {y : Variable n | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0}, f x ≤ f y)
    (d : Variable n) (hdh : ∀ j, ∑ k : Fin n, gradient (h j) x k * d k = 0)
    (hdg : ∀ i : ActiveSet g x, ∑ k : Fin n, gradient (g i.1) x k * d k ≤ 0) :
    0 ≤ ∑ k : Fin n, gradient f x k * d k := by
  rcases hMFCQ with ⟨hEqIndep, d0, hd0h, hd0g⟩
  let base : ℝ := ∑ k : Fin n, gradient f x k * d k
  let c : ℝ := ∑ k : Fin n, gradient f x k * d0 k
  by_contra hnot
  have hbase : base < 0 := lt_of_not_ge hnot
  let ε : ℝ := -base / (2 * (|c| + 1))
  have hε : 0 < ε := by
    dsimp [ε]
    exact div_pos (neg_pos.mpr hbase) (by positivity)
  have hεdenom : |c| + 1 ≠ 0 := by positivity
  have hεproduct : ε * (|c| + 1) = -base / 2 := by
    dsimp [ε]
    field_simp [hεdenom]
  have hboundc : c ≤ |c| + 1 := by
    have hc := le_abs_self c
    linarith
  have hεc : ε * c ≤ -base / 2 := by
    calc
      ε * c ≤ ε * (|c| + 1) := mul_le_mul_of_nonneg_left hboundc (le_of_lt hε)
      _ = -base / 2 := hεproduct
  have hdhε (j : Fin r) :
      ∑ k : Fin n, gradient (h j) x k * (d + ε • d0) k = 0 := by
    rw [coordinate_sum_add_smul]
    rw [hdh j, hd0h j]
    simp
  have hdgε (i : ActiveSet g x) :
      ∑ k : Fin n, gradient (g i.1) x k * (d + ε • d0) k < 0 := by
    rw [coordinate_sum_add_smul]
    have hεdecrease : ε * (∑ k : Fin n, gradient (g i.1) x k * d0 k) < 0 :=
      mul_neg_of_pos_of_neg hε (hd0g i)
    linarith [hdg i]
  have hstrict := first_order_nonneg_of_strict_direction f g h x hfC1 hgC1 hhC1
    hEqIndep hgFeas hhFeas hopt (d + ε • d0) hdhε hdgε
  have hbaseExpand : (∑ k : Fin n, gradient f x k * (d + ε • d0) k) = base + ε * c := by
    rw [coordinate_sum_add_smul]
  have hperturbedNegative : base + ε * c < 0 := by nlinarith
  rw [hbaseExpand] at hstrict
  exact (not_lt_of_ge hstrict) hperturbedNegative

/-- KKT multipliers exist at a feasible local minimizer under LICQ or MFCQ. -/
@[book_ref "oc-u3-thm-kkt-necessity-cq"]
theorem kkt_necessity_under_cq {n m r : ℕ}
    (f : Variable n → ℝ) (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (x : Variable n) (hfC1 : ContDiffAt ℝ 1 f x)
    (hgC1 : ∀ i, ContDiffAt ℝ 1 (g i) x) (hhC1 : ∀ j, ContDiffAt ℝ 1 (h j) x)
    (hfeas : (∀ i, g i x ≤ 0) ∧ ∀ j, h j x = 0)
    (hopt : IsLocalMinOn f
      {y : Variable n | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0} x)
    (hCQ : LICQ g h x ∨ MFCQ g h x) :
    ∃ lambda : Fin m → ℝ, ∃ nu : Fin r → ℝ,
      DualFeasible lambda ∧
      (∀ k, gradient f x k + (∑ i : Fin m, lambda i * gradient (g i) x k) +
        (∑ j : Fin r, nu j * gradient (h j) x k) = 0) ∧
      ∀ i, lambda i * g i x = 0 := by
  classical
  have hMFCQ : MFCQ g h x := hCQ.elim (licq_implies_mfcq g h x) id
  have hoptEvent : ∀ᶠ y in nhdsWithin x
      {y : Variable n | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0}, f x ≤ f y := by
    change ∀ᶠ y in nhdsWithin x
      {y : Variable n | (∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0}, f x ≤ f y at hopt
    exact hopt
  have hweak (d : Variable n)
      (hdh : ∀ j, ∑ k : Fin n, gradient (h j) x k * d k = 0)
      (hdg : ∀ i : ActiveSet g x, ∑ k : Fin n, gradient (g i.1) x k * d k ≤ 0) :
      0 ≤ ∑ k : Fin n, gradient f x k * d k :=
    first_order_nonneg_of_weak_direction f g h x hMFCQ hfC1 hgC1 hhC1
      hfeas.1 hfeas.2 hoptEvent d hdh hdg
  let A : Matrix (Fin m) (Fin n) ℝ := fun i k =>
    if i ∈ ActiveSet g x then -gradient (g i) x k else 0
  let B : Matrix (Fin r) (Fin n) ℝ := fun j k => gradient (h j) x k
  have hmem : ∃ lambdaRaw : Fin m → ℝ, (∀ i, 0 ≤ lambdaRaw i) ∧
      ∃ nuRaw : Fin r → ℝ,
        gradient f x = Matrix.mulVec (Matrix.transpose A) lambdaRaw +
          Matrix.mulVec (Matrix.transpose B) nuRaw := by
    apply ((Optimization.FinitelyGeneratedCones.finitely_generated_cone_closed_duality A B).2.2
      (gradient f x)).2
    intro d hA hB
    have hEqDir (j : Fin r) : ∑ k : Fin n, gradient (h j) x k * d k = 0 := by
      have hj := congrFun hB j
      simpa [Matrix.mulVec, B, dotProduct] using hj
    have hIneqDir (i : ActiveSet g x) :
        ∑ k : Fin n, gradient (g i.1) x k * d k ≤ 0 := by
      have hi : 0 ≤ -(∑ k : Fin n, gradient (g i.1) x k * d k) := by
        simpa [Matrix.mulVec, A, i.2, dotProduct, Finset.sum_neg_distrib] using hA i.1
      linarith
    simpa [dotProduct] using hweak d hEqDir hIneqDir
  rcases hmem with ⟨lambdaRaw, hlambdaRaw, nuRaw, hconeStationarity⟩
  let lambda : Fin m → ℝ := fun i =>
    if i ∈ ActiveSet g x then lambdaRaw i else 0
  let nu : Fin r → ℝ := fun j => -nuRaw j
  have hlambda : DualFeasible lambda := by
    intro i
    by_cases hi : i ∈ ActiveSet g x
    · simpa [lambda, hi] using hlambdaRaw i
    · simp [lambda, hi]
  have hstationCoord (k : Fin n) :
      gradient f x k =
        (∑ i : Fin m, A i k * lambdaRaw i) + (∑ j : Fin r, B j k * nuRaw j) := by
    have hk := congrFun hconeStationarity k
    simpa [Matrix.mulVec, Matrix.transpose, Matrix.row, dotProduct] using hk
  have hAeq (k : Fin n) :
      (∑ i : Fin m, A i k * lambdaRaw i) =
        -(∑ i : Fin m, lambda i * gradient (g i) x k) := by
    calc
      (∑ i : Fin m, A i k * lambdaRaw i) =
          ∑ i : Fin m, -(lambda i * gradient (g i) x k) := by
            apply Finset.sum_congr rfl
            intro i hi
            by_cases hactive : i ∈ ActiveSet g x
            · simp [A, lambda, hactive]
              ring
            · simp [A, lambda, hactive]
      _ = -(∑ i : Fin m, lambda i * gradient (g i) x k) := by
            rw [Finset.sum_neg_distrib]
  have hBeq (k : Fin n) :
      (∑ j : Fin r, B j k * nuRaw j) =
        -(∑ j : Fin r, nu j * gradient (h j) x k) := by
    calc
      (∑ j : Fin r, B j k * nuRaw j) =
          ∑ j : Fin r, -(nu j * gradient (h j) x k) := by
            apply Finset.sum_congr rfl
            intro j hj
            simp [B, nu]
            ring
      _ = -(∑ j : Fin r, nu j * gradient (h j) x k) := by
            rw [Finset.sum_neg_distrib]
  have hstationarity (k : Fin n) :
      gradient f x k + (∑ i : Fin m, lambda i * gradient (g i) x k) +
        (∑ j : Fin r, nu j * gradient (h j) x k) = 0 := by
    rw [hstationCoord k, hAeq k, hBeq k]
    ring
  have hcomplementary : ∀ i, lambda i * g i x = 0 := by
    intro i
    by_cases hi : i ∈ ActiveSet g x
    · have hgi : g i x = 0 := by simpa [ActiveSet] using hi
      simp [lambda, hi, hgi]
    · simp [lambda, hi]
  exact ⟨lambda, nu, hlambda, hstationarity, hcomplementary⟩

/-- Relative interior: an open ambient neighborhood meets the affine hull only inside the set. -/
def RelativeInterior {n : ℕ} (D : Set (Variable n)) (x : Variable n) : Prop :=
  x ∈ D ∧ ∃ U : Set (Variable n), IsOpen U ∧ x ∈ U ∧
    ∀ y, y ∈ U → y ∈ affineSpan ℝ D → y ∈ D

/-- Slater's condition with a strictly feasible point in the relative interior of the domain. -/
@[book_ref "oc-u3-def-slater", book_ref "oc-u3-exer-slater"]
def SlaterCondition {n m r : ℕ} (D : Domain n) (g : Fin m → Variable n → ℝ)
    (h : Fin r → Variable n → ℝ) : Prop :=
  ∃ xs, RelativeInterior D.carrier xs ∧ (∀ i, g i xs < 0) ∧ ∀ j, h j xs = 0

private theorem relativeInterior_affineBall {n : ℕ} {D : Set (Variable n)}
    {x : Variable n} (hx : RelativeInterior D x) :
    ∃ ε > 0, ∀ v, v ∈ (affineSpan ℝ D).direction → ‖v‖ < ε → x + v ∈ D := by
  rcases hx with ⟨hxD, U, hUopen, hxU, hU⟩
  have hxAffine : x ∈ affineSpan ℝ D := subset_affineSpan ℝ D hxD
  have hUmem := hUopen.mem_nhds hxU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hUmem
  refine ⟨ε, hε, ?_⟩
  intro v hv hnorm
  have hvAffine : v ∈ (affineSpan ℝ D).direction := hv
  have hyAffine : x + v ∈ affineSpan ℝ D := by
    simpa [vadd_eq_add, add_comm] using
      (AffineSubspace.vadd_mem_of_mem_direction hvAffine hxAffine)
  have hdist : dist (x + v) x < ε := by
    rw [dist_eq_norm]
    have hnormEq : ‖x + v - x‖ = ‖v‖ := by congr 1 <;> abel
    rw [hnormEq]
    exact hnorm
  exact hU (x + v) (hball (Metric.mem_ball.mpr hdist)) hyAffine

private theorem exists_small_preimage_of_surjective_linearMap
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (T : V →ₗ[ℝ] W) (hT : Function.Surjective T) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ w : W, ‖w‖ < δ → ∃ v : V, ‖v‖ < η ∧ T v = w := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  letI : CompleteSpace W := FiniteDimensional.complete ℝ W
  let Tcont : V →L[ℝ] W := ⟨T, T.continuous_of_finiteDimensional⟩
  have hballOpen : IsOpen (Tcont '' Metric.ball (0 : V) η) :=
    Tcont.isOpenMap hT _ Metric.isOpen_ball
  have hzero : Tcont 0 ∈ Tcont '' Metric.ball (0 : V) η := by
    refine ⟨0, Metric.mem_ball_self hη, ?_⟩
    simp [Tcont]
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hballOpen.mem_nhds hzero)
  refine ⟨δ, hδ, ?_⟩
  intro w hw
  have hwball : w ∈ Metric.ball (Tcont 0) δ := by
    rw [show Tcont 0 = 0 by simp]
    exact Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hw)
  obtain ⟨v, hv, hTv⟩ := hball hwball
  refine ⟨v, ?_, ?_⟩
  · simpa [Metric.mem_ball, dist_eq_norm] using hv
  · simpa [Tcont] using hTv

private noncomputable def equalityLinearPart {n r : ℕ} {h : Fin r → Variable n → ℝ}
    (hAffine : ∀ j, ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ, h j = fun z => A z + c) :
    Variable n →ₗ[ℝ] (Fin r → ℝ) where
  toFun := fun x j => Classical.choose (hAffine j) x
  map_add' := by
    intro x y
    ext j
    exact (Classical.choose (hAffine j)).map_add x y
  map_smul' := by
    intro a x
    ext j
    exact (Classical.choose (hAffine j)).map_smul a x

private noncomputable def equalityOffset {n r : ℕ} {h : Fin r → Variable n → ℝ}
    (hAffine : ∀ j, ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ, h j = fun z => A z + c) :
    Fin r → ℝ := fun j => Classical.choose (Classical.choose_spec (hAffine j))

private theorem equalityAffine_representation {n r : ℕ} {h : Fin r → Variable n → ℝ}
    (hAffine : ∀ j, ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ, h j = fun z => A z + c)
    (x : Variable n) : (fun j => h j x) = equalityLinearPart hAffine x + equalityOffset hAffine := by
  funext j
  simpa [equalityLinearPart, equalityOffset] using
    congrFun (Classical.choose_spec (Classical.choose_spec (hAffine j))) x

private theorem equalityAffine_zero_value {n r : ℕ} {h : Fin r → Variable n → ℝ}
    (hAffine : ∀ j, ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ, h j = fun z => A z + c)
    {xs : Variable n} (hxs : ∀ j, h j xs = 0) (x : Variable n) :
    (fun j => h j x) = equalityLinearPart hAffine (x - xs) := by
  funext j
  have hx := congrFun (equalityAffine_representation hAffine x) j
  have hxs' := congrFun (equalityAffine_representation hAffine xs) j
  have hbase : equalityLinearPart hAffine xs j + equalityOffset hAffine j = 0 := by
    calc
      _ = (equalityLinearPart hAffine xs + equalityOffset hAffine) j := rfl
      _ = h j xs := hxs'.symm
      _ = 0 := hxs j
  have hoffset : equalityOffset hAffine j = -equalityLinearPart hAffine xs j := by linarith
  calc
    h j x = equalityLinearPart hAffine x j + equalityOffset hAffine j := hx
    _ = equalityLinearPart hAffine x j - equalityLinearPart hAffine xs j := by rw [hoffset]; ring
    _ = equalityLinearPart hAffine (x - xs) j := by rw [map_sub]; rfl

private noncomputable def equalityImageSubspace {n r : ℕ} (D : Domain n)
    {h : Fin r → Variable n → ℝ}
    (hAffine : ∀ j, ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ, h j = fun z => A z + c) :
    Submodule ℝ (Fin r → ℝ) :=
  ((equalityLinearPart hAffine).comp (affineSpan ℝ D.carrier).direction.subtype).range

private theorem equalityValue_mem_imageSubspace {n r : ℕ} (D : Domain n)
    {h : Fin r → Variable n → ℝ}
    (hAffine : ∀ j, ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ, h j = fun z => A z + c)
    {xs x : Variable n} (hxsD : xs ∈ D.carrier) (hxD : x ∈ D.carrier)
    (hxs : ∀ j, h j xs = 0) :
    (fun j => h j x) ∈ equalityImageSubspace D hAffine := by
  have hxSpan : x ∈ affineSpan ℝ D.carrier := subset_affineSpan ℝ D.carrier hxD
  have hxsSpan : xs ∈ affineSpan ℝ D.carrier := subset_affineSpan ℝ D.carrier hxsD
  have hv : x - xs ∈ (affineSpan ℝ D.carrier).direction := by
    simpa [vsub_eq_sub] using
      (AffineSubspace.vsub_mem_direction hxSpan hxsSpan)
  change ∃ v : (affineSpan ℝ D.carrier).direction,
    (equalityLinearPart hAffine).comp (affineSpan ℝ D.carrier).direction.subtype v =
      (fun j => h j x)
  refine ⟨⟨x - xs, hv⟩, ?_⟩
  change equalityLinearPart hAffine (x - xs) = (fun j => h j x)
  exact (equalityAffine_zero_value hAffine hxs x).symm

private def slaterAttainableSet {n m r : ℕ} (D : Domain n) (f : Variable n → ℝ)
    (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (S : Submodule ℝ (Fin r → ℝ)) : Set ((Fin m → ℝ) × S × ℝ) :=
  {z | ∃ x, x ∈ D.carrier ∧ (∀ i, g i x ≤ z.1 i) ∧
    ((z.2.1 : Fin r → ℝ) = fun j => h j x) ∧ f x ≤ z.2.2}

private theorem slaterAttainable_equality_directions {n m r : ℕ} (D : Domain n)
    (f : Variable n → ℝ) (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (hAffine : ∀ j, ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ, h j = fun z => A z + c)
    {xs : Variable n} (hxsD : xs ∈ D.carrier) (hxs : ∀ j, h j xs = 0)
    (hxsRI : RelativeInterior D.carrier xs) :
    ∀ w : equalityImageSubspace D hAffine,
      (0, w, 0) ∈ (affineSpan ℝ
        (slaterAttainableSet D f g h (equalityImageSubspace D hAffine))).direction := by
  classical
  let V : Submodule ℝ (Variable n) := (affineSpan ℝ D.carrier).direction
  let B : V →ₗ[ℝ] (Fin r → ℝ) := (equalityLinearPart hAffine).comp V.subtype
  let S : Submodule ℝ (Fin r → ℝ) := equalityImageSubspace D hAffine
  let T : V →ₗ[ℝ] S := B.rangeRestrict
  have hTsurj : Function.Surjective T := by
    change Function.Surjective B.rangeRestrict
    exact LinearMap.surjective_rangeRestrict B
  obtain ⟨η, hη, hdomain⟩ := relativeInterior_affineBall hxsRI
  obtain ⟨δ, hδ, hpreimage⟩ := exists_small_preimage_of_surjective_linearMap T hTsurj hη
  let C := slaterAttainableSet D f g h S
  let y0 : (Fin m → ℝ) × S × ℝ := (fun i => g i xs, 0, f xs)
  have hy0 : y0 ∈ C := by
    refine ⟨xs, hxsD, ?_, ?_, le_rfl⟩
    · intro i
      rfl
    · change ((0 : S) : Fin r → ℝ) = (fun j => h j xs)
      funext j
      simp [hxs j]
  let F : AffineSubspace ℝ ((Fin m → ℝ) × S × ℝ) := affineSpan ℝ C
  intro w
  let α : ℝ := δ / (2 * (‖w‖ + 1))
  have hα : 0 < α := div_pos hδ (by positivity)
  have hsmall : ‖α • w‖ < δ := by
    have hratio : ‖w‖ / (2 * (‖w‖ + 1)) < 1 := by
      apply (div_lt_iff₀ (by positivity)).2
      nlinarith [norm_nonneg w]
    calc
      ‖α • w‖ = |α| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = α * ‖w‖ := by rw [abs_of_pos hα]
      _ = δ * (‖w‖ / (2 * (‖w‖ + 1))) := by
        dsimp [α]
        have hden : 0 < 2 * (‖w‖ + 1) := by positivity
        field_simp [ne_of_gt hden]
      _ < δ := by
        calc
          δ * (‖w‖ / (2 * (‖w‖ + 1))) < δ * 1 := mul_lt_mul_of_pos_left hratio hδ
          _ = δ := by ring
  obtain ⟨v, hv, hTv⟩ := hpreimage (α • w) hsmall
  have hvnorm : ‖(v : Variable n)‖ < η := by simpa using hv
  have hxD : xs + (v : Variable n) ∈ D.carrier := hdomain v v.property hvnorm
  have hsub : xs + (v : Variable n) - xs = (v : Variable n) := by abel
  have hEq₀ := equalityAffine_zero_value hAffine hxs (xs + (v : Variable n))
  rw [hsub] at hEq₀
  have hTcoerce : (T v : Fin r → ℝ) = equalityLinearPart hAffine (v : Variable n) := by
    rfl
  have hEq : (fun j => h j (xs + (v : Variable n))) = (T v : Fin r → ℝ) :=
    hEq₀.trans hTcoerce.symm
  let u : Fin m → ℝ := fun i => max (g i xs) (g i (xs + (v : Variable n)))
  let t : ℝ := max (f xs) (f (xs + (v : Variable n)))
  let p0 : (Fin m → ℝ) × S × ℝ := (u, 0, t)
  let p1 : (Fin m → ℝ) × S × ℝ := (u, T v, t)
  have hp0 : p0 ∈ C := by
    refine ⟨xs, hxsD, ?_, ?_, ?_⟩
    · intro i
      change g i xs ≤ max (g i xs) (g i (xs + (v : Variable n)))
      exact le_max_left _ _
    · change ((0 : S) : Fin r → ℝ) = (fun j => h j xs)
      funext j
      simp [hxs j]
    · change f xs ≤ max (f xs) (f (xs + (v : Variable n)))
      exact le_max_left _ _
  have hp1 : p1 ∈ C := by
    refine ⟨xs + (v : Variable n), hxD, ?_, ?_, ?_⟩
    · intro i
      change g i (xs + (v : Variable n)) ≤ max (g i xs) (g i (xs + (v : Variable n)))
      exact le_max_right _ _
    · change (T v : Fin r → ℝ) = (fun j => h j (xs + (v : Variable n)))
      exact hEq.symm
    · change f (xs + (v : Variable n)) ≤ max (f xs) (f (xs + (v : Variable n)))
      exact le_max_right _ _
  have hp0F : p0 ∈ F := subset_affineSpan ℝ C hp0
  have hp1F : p1 ∈ F := subset_affineSpan ℝ C hp1
  have hdiff : p1 - p0 ∈ F.direction := by
    have h := F.vsub_mem_direction hp1F hp0F
    simpa [vsub_eq_sub] using h
  have hdiffEq : p1 - p0 = (0, α • w, 0) := by
    ext i <;> simp [p0, p1, hTv]
  have hscaled := F.direction.smul_mem α⁻¹ (hdiffEq ▸ hdiff)
  have hscaledEq : α⁻¹ • ((0 : Fin m → ℝ), α • w, (0 : ℝ)) =
      ((0 : Fin m → ℝ), w, (0 : ℝ)) := by
    ext <;> simp [smul_smul, inv_mul_cancel₀ (ne_of_gt hα)]
  rw [hscaledEq] at hscaled
  exact hscaled

private theorem linearMap_pi_sum {m : ℕ} (L : (Fin m → ℝ) →ₗ[ℝ] ℝ) (u : Fin m → ℝ) :
    L u = ∑ i : Fin m, L (Pi.single i (1 : ℝ)) * u i := by
  classical
  have hdecomp : u = ∑ i : Fin m, u i • Pi.single i (1 : ℝ) := by
    ext k
    simp [Pi.single, Function.update_apply]
  calc
    L u = L (∑ i : Fin m, u i • Pi.single i (1 : ℝ)) := congrArg L hdecomp
    _ = ∑ i : Fin m, L (u i • Pi.single i (1 : ℝ)) := map_sum L _ _
    _ = ∑ i : Fin m, L (Pi.single i (1 : ℝ)) * u i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [map_smul]
      simp [smul_eq_mul, mul_comm]

private theorem nonneg_of_ray_lower_bound {a b c : ℝ}
    (hbase : a ≤ b) (hray : ∀ t, 0 ≤ t → a ≤ b + t * c) : 0 ≤ c := by
  by_contra hc
  have hcneg : c < 0 := lt_of_not_ge hc
  let t : ℝ := (b - a + 1) / (-c)
  have hnum : 0 < b - a + 1 := by linarith
  have hden : 0 < -c := neg_pos.mpr hcneg
  have ht : 0 ≤ t := by
    dsimp [t]
    exact le_of_lt (div_pos hnum hden)
  have hcalc : b + t * c = a - 1 := by
    dsimp [t]
    field_simp [ne_of_gt hden]
    simp [ne_of_lt hcneg]
    ring
  have hcontra := hray t ht
  linarith

private theorem slaterAttainable_small_equality_image {n r : ℕ} (D : Domain n)
    (h : Fin r → Variable n → ℝ)
    (hAffine : ∀ j, ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ, h j = fun z => A z + c)
    {xs : Variable n} (hxs : ∀ j, h j xs = 0)
    (hxsRI : RelativeInterior D.carrier xs) :
    ∃ δ > 0, ∀ w : equalityImageSubspace D hAffine, ‖w‖ < δ →
      ∃ x, x ∈ D.carrier ∧ (fun j => h j x) = (w : Fin r → ℝ) := by
  classical
  let V : Submodule ℝ (Variable n) := (affineSpan ℝ D.carrier).direction
  let B : V →ₗ[ℝ] (Fin r → ℝ) := (equalityLinearPart hAffine).comp V.subtype
  let S : Submodule ℝ (Fin r → ℝ) := equalityImageSubspace D hAffine
  let T : V →ₗ[ℝ] S := B.rangeRestrict
  have hTsurj : Function.Surjective T := by
    change Function.Surjective B.rangeRestrict
    exact LinearMap.surjective_rangeRestrict B
  obtain ⟨η, hη, hdomain⟩ := relativeInterior_affineBall hxsRI
  obtain ⟨δ, hδ, hpreimage⟩ := exists_small_preimage_of_surjective_linearMap T hTsurj hη
  refine ⟨δ, hδ, ?_⟩
  intro w hw
  obtain ⟨v, hv, hTv⟩ := hpreimage w hw
  have hvnorm : ‖(v : Variable n)‖ < η := by simpa using hv
  have hxD : xs + (v : Variable n) ∈ D.carrier := hdomain v v.property hvnorm
  have hsub : xs + (v : Variable n) - xs = (v : Variable n) := by abel
  have hEq₀ := equalityAffine_zero_value hAffine hxs (xs + (v : Variable n))
  rw [hsub] at hEq₀
  have hTcoerce : (T v : Fin r → ℝ) = equalityLinearPart hAffine (v : Variable n) := by rfl
  have hEq : (fun j => h j (xs + (v : Variable n))) = (T v : Fin r → ℝ) :=
    hEq₀.trans hTcoerce.symm
  refine ⟨xs + (v : Variable n), hxD, ?_⟩
  calc
    (fun j => h j (xs + (v : Variable n))) = (T v : Fin r → ℝ) := hEq
    _ = w := congrArg Subtype.val hTv

private theorem slaterAttainable_full_affineSpan {n m r : ℕ} (D : Domain n)
    (f : Variable n → ℝ) (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (hAffine : ∀ j, ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ, h j = fun z => A z + c)
    {xs : Variable n} (hxsD : xs ∈ D.carrier) (hxs : ∀ j, h j xs = 0)
    (hxsRI : RelativeInterior D.carrier xs) :
    affineSpan ℝ (slaterAttainableSet D f g h (equalityImageSubspace D hAffine)) = ⊤ := by
  classical
  let S : Submodule ℝ (Fin r → ℝ) := equalityImageSubspace D hAffine
  let C : Set ((Fin m → ℝ) × S × ℝ) := slaterAttainableSet D f g h S
  let y0 : (Fin m → ℝ) × S × ℝ := (fun i => g i xs, 0, f xs)
  have hy0 : y0 ∈ C := by
    refine ⟨xs, hxsD, ?_, ?_, le_rfl⟩
    · intro i
      rfl
    · change ((0 : S) : Fin r → ℝ) = (fun j => h j xs)
      funext j
      simp [hxs j]
  let F : AffineSubspace ℝ ((Fin m → ℝ) × S × ℝ) := affineSpan ℝ C
  let W : Submodule ℝ ((Fin m → ℝ) × S × ℝ) := F.direction
  have hy0F : y0 ∈ F := subset_affineSpan ℝ C hy0
  have hUplus (u : Fin m → ℝ) (hu : ∀ i, 0 ≤ u i) : y0 + (u, 0, 0) ∈ C := by
    refine ⟨xs, hxsD, ?_, ?_, ?_⟩
    · intro i
      change g i xs ≤ g i xs + u i
      exact le_add_of_nonneg_right (hu i)
    · change (((y0 + (u, 0, 0)).2.1 : S) : Fin r → ℝ) = (fun j => h j xs)
      funext j
      simp [y0, hxs]
    · change f xs ≤ f xs + 0
      simp
  have hTplus (t : ℝ) (ht : 0 ≤ t) : y0 + (0, 0, t) ∈ C := by
    refine ⟨xs, hxsD, ?_, ?_, ?_⟩
    · intro i
      change g i xs ≤ g i xs + 0
      simp
    · change (((y0 + (0, 0, t)).2.1 : S) : Fin r → ℝ) = (fun j => h j xs)
      funext j
      simp [y0, hxs]
    · change f xs ≤ f xs + t
      exact le_add_of_nonneg_right ht
  have hUdir (u : Fin m → ℝ) (hu : ∀ i, 0 ≤ u i) : (u, 0, 0) ∈ W := by
    have hpoint : y0 + (u, 0, 0) ∈ F := subset_affineSpan ℝ C (hUplus u hu)
    have hdir := F.vsub_mem_direction hpoint hy0F
    have htranslate : y0 + (u, 0, 0) - y0 = (u, 0, 0) := by
      ext i <;> simp [y0]
    have hdir' : y0 + (u, 0, 0) - y0 ∈ W := by simpa [W, vsub_eq_sub] using hdir
    rw [← htranslate]
    exact hdir'
  have hUdirAll (u : Fin m → ℝ) : (u, 0, 0) ∈ W := by
    let uPlus : Fin m → ℝ := fun i => max (u i) 0
    let uMinus : Fin m → ℝ := fun i => max (-u i) 0
    have hplus : (uPlus, 0, 0) ∈ W := hUdir uPlus (fun i => le_max_right _ _)
    have hminus : (uMinus, 0, 0) ∈ W := hUdir uMinus (fun i => le_max_right _ _)
    have hfun : uPlus - uMinus = u := by
      funext i
      by_cases hi : 0 ≤ u i
      · simp [uPlus, uMinus, hi]
      · have hnonpos : u i ≤ 0 := le_of_not_ge hi
        simp [uPlus, uMinus, max_eq_right hnonpos, max_eq_left (neg_nonneg.mpr hnonpos)]
    have hdecomp : ((uPlus, 0, 0) : (Fin m → ℝ) × S × ℝ) -
        (uMinus, 0, 0) = (u, 0, 0) := by
      apply Prod.ext
      · exact hfun
      · apply Prod.ext <;> simp
    exact (congrArg (fun z : (Fin m → ℝ) × S × ℝ => z ∈ W) hdecomp).mp
      (W.sub_mem hplus hminus)
  have hTdir (t : ℝ) (ht : 0 ≤ t) : (0, 0, t) ∈ W := by
    have hpoint : y0 + (0, 0, t) ∈ F := subset_affineSpan ℝ C (hTplus t ht)
    have hdir := F.vsub_mem_direction hpoint hy0F
    have htranslate : y0 + (0, 0, t) - y0 = (0, 0, t) := by
      ext i <;> simp [y0]
    have hdir' : y0 + (0, 0, t) - y0 ∈ W := by simpa [W, vsub_eq_sub] using hdir
    rw [← htranslate]
    exact hdir'
  have hTdirAll (t : ℝ) : (0, 0, t) ∈ W := by
    let tPlus : ℝ := max t 0
    let tMinus : ℝ := max (-t) 0
    have hplus : (0, 0, tPlus) ∈ W := hTdir tPlus (le_max_right _ _)
    have hminus : (0, 0, tMinus) ∈ W := hTdir tMinus (le_max_right _ _)
    have hfun : tPlus - tMinus = t := by
      by_cases ht : 0 ≤ t
      · simp [tPlus, tMinus, ht]
      · have hnonpos : t ≤ 0 := le_of_not_ge ht
        simp [tPlus, tMinus, max_eq_right hnonpos, max_eq_left (neg_nonneg.mpr hnonpos)]
    have hdecomp : ((0, 0, tPlus) : (Fin m → ℝ) × S × ℝ) -
        (0, 0, tMinus) = (0, 0, t) := by
      apply Prod.ext
      · simp
      · apply Prod.ext
        · simp
        · exact hfun
    exact (congrArg (fun z : (Fin m → ℝ) × S × ℝ => z ∈ W) hdecomp).mp
      (W.sub_mem hplus hminus)
  have hSdir (w : S) : (0, w, 0) ∈ W := by
    simpa [C, F, W, S] using
      slaterAttainable_equality_directions D f g h hAffine hxsD hxs hxsRI w
  have hAll : ∀ z : (Fin m → ℝ) × S × ℝ, z ∈ W := by
    intro z
    rcases z with ⟨u, w, t⟩
    have hdecomp : (u, w, t) = (u, 0, 0) + (0, w, 0) + (0, 0, t) := by
      ext i <;> simp
    rw [hdecomp]
    exact W.add_mem (W.add_mem (hUdirAll u) (hSdir w)) (hTdirAll t)
  have hWtop : W = ⊤ := by
    ext z
    constructor
    · intro _
      trivial
    · intro _
      exact hAll z
  have hFne : (F : Set ((Fin m → ℝ) × S × ℝ)).Nonempty := ⟨y0, hy0F⟩
  have hFtop : F = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty hFne).mp (by simpa [W] using hWtop)
  simpa [C, S, F] using hFtop

private theorem convex_slaterAttainableSet {n m r : ℕ} (D : Domain n)
    (f : Variable n → ℝ) (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (S : Submodule ℝ (Fin r → ℝ)) (hDconv : Convex ℝ D.carrier)
    (hfconv : ConvexOn ℝ D.carrier f) (hgconv : ∀ i, ConvexOn ℝ D.carrier (g i))
    (hAffine : ∀ j, ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ, h j = fun z => A z + c) :
    Convex ℝ (slaterAttainableSet D f g h S) := by
  intro z hz z' hz' a b ha hb hab
  rcases hz with ⟨x, hxD, hxineq, hxeq, hxf⟩
  rcases hz' with ⟨y, hyD, hyineq, hyeq, hyf⟩
  refine ⟨a • x + b • y, hDconv hxD hyD ha hb hab, ?_, ?_, ?_⟩
  · intro i
    have hg := (hgconv i).2 hxD hyD ha hb hab
    have hu := add_le_add
      (mul_le_mul_of_nonneg_left (hxineq i) ha)
      (mul_le_mul_of_nonneg_left (hyineq i) hb)
    have hcoord : (a • z + b • z').1 i = a * z.1 i + b * z'.1 i := by simp [smul_eq_mul]
    calc
      g i (a • x + b • y) ≤ a * g i x + b * g i y := hg
      _ ≤ a * z.1 i + b * z'.1 i := hu
      _ = (a • z + b • z').1 i := hcoord.symm
  · have hAffineComb : (fun j => h j (a • x + b • y)) =
        a • (fun j => h j x) + b • (fun j => h j y) := by
      funext j
      change h j (a • x + b • y) = a * h j x + b * h j y
      obtain ⟨A, c, hAj⟩ := hAffine j
      simp only [hAj]
      simp only [LinearMap.map_add, LinearMap.map_smul, smul_eq_mul]
      have hconst : c = a * c + b * c := by
        calc
          c = (a + b) * c := by rw [hab]; ring
          _ = a * c + b * c := by ring
      calc
        a * A x + b * A y + c = a * A x + b * A y + (a * c + b * c) := by
          nlinarith [hconst]
        _ = a * (A x + c) + b * (A y + c) := by ring
    calc
      ((a • z + b • z').2.1 : Fin r → ℝ) =
          a • (z.2.1 : Fin r → ℝ) + b • (z'.2.1 : Fin r → ℝ) := by simp
      _ = a • (fun j => h j x) + b • (fun j => h j y) := by rw [hxeq, hyeq]
      _ = (fun j => h j (a • x + b • y)) := hAffineComb.symm
  · have hf := hfconv.2 hxD hyD ha hb hab
    have hobj := add_le_add
      (mul_le_mul_of_nonneg_left hxf ha)
      (mul_le_mul_of_nonneg_left hyf hb)
    have hcoord : (a • z + b • z').2.2 = a * z.2.2 + b * z'.2.2 := by simp [smul_eq_mul]
    exact hf.trans (hobj.trans_eq hcoord.symm)

/-- A relative-interior point admits small displacements along every direction of its affine hull. -/
theorem relativeInterior_small_affine_displacements {n : ℕ} {D : Set (Variable n)}
    {x v : Variable n} (hx : RelativeInterior D x)
    (hv : v ∈ (affineSpan ℝ D).direction) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → x + t • v ∈ D := by
  rcases hx with ⟨hxD, U, hUopen, hxU, hU⟩
  have hUmem := hUopen.mem_nhds hxU
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hUmem
  let ε : ℝ := δ / (‖v‖ + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  refine ⟨ε, hε, ?_⟩
  intro t ht
  have hnorm : ‖x + t • v - x‖ = |t| * ‖v‖ := by
    calc
      ‖x + t • v - x‖ = ‖t • v‖ := by congr 1 <;> abel
      _ = ‖t‖ * ‖v‖ := norm_smul _ _
      _ = |t| * ‖v‖ := by rw [Real.norm_eq_abs]
  have hproduct : (ε - |t|) * ‖v‖ ≥ 0 :=
    mul_nonneg (sub_nonneg.mpr (le_of_lt ht)) (norm_nonneg v)
  have hdist : dist (x + t • v) x < δ := by
    rw [dist_eq_norm, hnorm]
    have hscale : |t| * ‖v‖ < ε * (‖v‖ + 1) := by nlinarith [hproduct, hε]
    have hεscale : ε * (‖v‖ + 1) = δ := by
      dsimp [ε]
      field_simp [ne_of_gt (by positivity : (0 : ℝ) < ‖v‖ + 1)]
    linarith
  have hU' : x + t • v ∈ U := hball (Metric.mem_ball.mpr hdist)
  have hxAffine : x ∈ affineSpan ℝ D := subset_affineSpan ℝ D hxD
  have htaffine : t • v ∈ (affineSpan ℝ D).direction := Submodule.smul_mem _ _ hv
  have hAffine : x + t • v ∈ affineSpan ℝ D := by
    simpa [vadd_eq_add, add_comm] using
      (AffineSubspace.vadd_mem_of_mem_direction htaffine hxAffine)
  exact hU (x + t • v) hU' hAffine

private theorem relativeInterior_mem_intrinsicInterior {n : ℕ} {D : Set (Variable n)}
    {x : Variable n} (hx : RelativeInterior D x) : x ∈ intrinsicInterior ℝ D := by
  rcases hx with ⟨hxD, U, hUopen, hxU, hU⟩
  have hxAffine : x ∈ affineSpan ℝ D := subset_affineSpan ℝ D hxD
  let x' : affineSpan ℝ D := ⟨x, hxAffine⟩
  let U' : Set (affineSpan ℝ D) := Subtype.val ⁻¹' U
  have hU'open : IsOpen U' := hUopen.preimage continuous_subtype_val
  have hxU' : x' ∈ U' := hxU
  have hU'sub : U' ⊆ Subtype.val ⁻¹' D := by
    rintro y hy
    exact hU y hy y.property
  have hxInterior : x' ∈ interior U' :=
    mem_interior_iff_mem_nhds.mpr (hU'open.mem_nhds hxU')
  have hxInteriorD : x' ∈ interior (Subtype.val ⁻¹' D) := interior_mono hU'sub hxInterior
  rw [mem_intrinsicInterior]
  exact ⟨x', hxInteriorD, rfl⟩

private theorem relativeInterior_small_affine_displacement_mem_intrinsicInterior
    {n : ℕ} {D : Set (Variable n)} {x : Variable n}
    (hx : RelativeInterior D x) :
    ∃ ε > 0, ∀ v, v ∈ (affineSpan ℝ D).direction → ‖v‖ < ε →
      x + v ∈ intrinsicInterior ℝ D := by
  rcases hx with ⟨hxD, U, hUopen, hxU, hU⟩
  have hxAffine : x ∈ affineSpan ℝ D := subset_affineSpan ℝ D hxD
  have hUmem := hUopen.mem_nhds hxU
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hUmem
  let ε : ℝ := δ / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  refine ⟨ε, hε, ?_⟩
  intro w hw hnorm
  have hwAffine : w ∈ (affineSpan ℝ D).direction := hw
  have hyAffine : x + w ∈ affineSpan ℝ D := by
    simpa [vadd_eq_add, add_comm] using
      (AffineSubspace.vadd_mem_of_mem_direction hwAffine hxAffine)
  have hnormEq : ‖x + w - x‖ = ‖w‖ := by congr 1 <;> abel
  have hdistSmall : dist (x + w) x < ε := by
    rw [dist_eq_norm]
    rw [hnormEq]
    exact hnorm
  have hdist : dist (x + w) x < δ := by
    have hεδ : ε < δ := by dsimp [ε]; linarith
    exact hdistSmall.trans hεδ
  have hyD : x + w ∈ D := hU (x + w) (hball (Metric.mem_ball.mpr hdist)) hyAffine
  let U' : Set (Variable n) := Metric.ball (x + w) ε
  have hU'open : IsOpen U' := Metric.isOpen_ball
  have hyU' : x + w ∈ U' := Metric.mem_ball_self hε
  have hU'sub : ∀ y, y ∈ U' → y ∈ affineSpan ℝ D → y ∈ D := by
    intro y hyU' hyAffine'
    have hyDist : dist y x < δ := by
      calc
        dist y x ≤ dist y (x + w) + dist (x + w) x := dist_triangle y (x + w) x
        _ < ε + ε := add_lt_add hyU' hdistSmall
        _ = δ := by dsimp [ε]; ring
    exact hU y (hball (Metric.mem_ball.mpr hyDist)) hyAffine'
  have hyRI : RelativeInterior D (x + w) := ⟨hyD, U', hU'open, hyU', hU'sub⟩
  exact relativeInterior_mem_intrinsicInterior hyRI

private theorem convex_function_locally_bounded_at_relativeInterior
    {n : ℕ} {D : Set (Variable n)} {f : Variable n → ℝ} {x : Variable n}
    (hconv : ConvexOn ℝ D f) (hx : RelativeInterior D x) :
    ∃ ε > 0, ∀ v, v ∈ (affineSpan ℝ D).direction → ‖v‖ < ε → f (x + v) < f x + 1 := by
  have hxIntrinsic : x ∈ intrinsicInterior ℝ D := relativeInterior_mem_intrinsicInterior hx
  have hcontinuous : ContinuousWithinAt f (intrinsicInterior ℝ D) x :=
    hconv.continuousOn_intrinsicInterior x hxIntrinsic
  obtain ⟨δ, hδ, hclose⟩ :=
    (Metric.continuousWithinAt_iff.mp hcontinuous) 1 (by norm_num)
  obtain ⟨ε₀, hε₀, hdisplacement⟩ :=
    relativeInterior_small_affine_displacement_mem_intrinsicInterior hx
  let ε : ℝ := min ε₀ δ
  have hε : 0 < ε := lt_min hε₀ hδ
  refine ⟨ε, hε, ?_⟩
  intro v hv hnorm
  have hnorm₀ : ‖v‖ < ε₀ := lt_of_lt_of_le hnorm (min_le_left _ _)
  have hnormδ : ‖v‖ < δ := lt_of_lt_of_le hnorm (min_le_right _ _)
  have hnear : x + v ∈ intrinsicInterior ℝ D := hdisplacement v hv hnorm₀
  have hdist : dist (x + v) x < δ := by
    rw [dist_eq_norm]
    have hnormEq : ‖x + v - x‖ = ‖v‖ := by congr 1 <;> abel
    rw [hnormEq]
    exact hnormδ
  have hvalue := hclose hnear hdist
  have hvalueAbs : |f (x + v) - f x| < 1 := by
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hvalue
  linarith [abs_lt.mp hvalueAbs]

private theorem finite_primal_value_bounds {n m r : ℕ} (D : Domain n)
    (f : Variable n → ℝ) (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (p : ℝ) (hp : primalValue D f g h = (p : EReal)) :
    (∀ x, Feasible D g h x → p ≤ f x) ∧
      (∀ ε, 0 < ε → ∃ x, Feasible D g h x ∧ f x < p + ε) := by
  constructor
  · intro x hx
    have hle : (p : EReal) ≤ (f x : EReal) := by
      rw [← hp]
      exact sInf_le (Set.mem_image_of_mem _ hx)
    exact EReal.coe_le_coe_iff.mp hle
  · intro ε hε
    by_contra hnot
    push_neg at hnot
    have hle : ((p + ε : ℝ) : EReal) ≤ primalValue D f g h := by
      unfold primalValue
      apply le_sInf
      rintro y ⟨x, hx, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hnot x hx)
    rw [hp] at hle
    have hreal : p + ε ≤ p := EReal.coe_le_coe_iff.mp hle
    linarith

private theorem slater_strong_duality_core {n m r : ℕ} (D : Domain n)
    (f : Variable n → ℝ) (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (hDconv : Convex ℝ D.carrier) (hfconv : ConvexOn ℝ D.carrier f)
    (hgconv : ∀ i, ConvexOn ℝ D.carrier (g i))
    (hAffine : ∀ j, ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ, h j = fun z => A z + c)
    (hSlater : SlaterCondition D g h) (p : ℝ)
    (hp : primalValue D f g h = (p : EReal)) :
    dualValue D f g h = (p : EReal) ∧
      ∃ lambda nu, DualFeasible lambda ∧ dualFunction D f g h lambda nu = (p : EReal) := by
  classical
  rcases hSlater with ⟨xs, hxsRI, hxsStrict, hxsEq⟩
  have hxsD : xs ∈ D.carrier := hxsRI.1
  let S : Submodule ℝ (Fin r → ℝ) := equalityImageSubspace D hAffine
  let E : Type := (Fin m → ℝ) × S × ℝ
  let C : Set E := slaterAttainableSet D f g h S
  let y0 : E := (fun i => g i xs, (0 : S), f xs)
  let q : E := ((0 : Fin m → ℝ), (0 : S), p)
  have hy0 : y0 ∈ C := by
    refine ⟨xs, hxsD, ?_, ?_, le_rfl⟩
    · intro i
      simpa [y0] using le_of_lt (hxsStrict i)
    · change ((0 : S) : Fin r → ℝ) = (fun j => h j xs)
      funext j
      simp [hxsEq j]
  have hCconvex : Convex ℝ C := by
    simpa [C] using convex_slaterAttainableSet D f g h S hDconv hfconv hgconv hAffine
  have hCfull : affineSpan ℝ C = ⊤ := by
    simpa [C, S] using
      slaterAttainable_full_affineSpan D f g h hAffine hxsD hxsEq hxsRI
  have hCinterior : (interior C).Nonempty :=
    (Convex.interior_nonempty_iff_affineSpan_eq_top hCconvex).2 hCfull
  have hpBounds := finite_primal_value_bounds D f g h p hp
  have hqclosure : q ∈ closure C := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨x, hxfeas, hxf⟩ := hpBounds.2 δ hδ
    let z : E := (fun _ => 0, (0 : S), p + δ)
    have hzC : z ∈ C := by
      refine ⟨x, hxfeas.1, ?_, ?_, ?_⟩
      · intro i
        exact hxfeas.2.1 i
      · change ((0 : S) : Fin r → ℝ) = (fun j => h j x)
        funext j
        simp [hxfeas.2.2 j]
      · change f x ≤ p + δ
        exact le_of_lt hxf
    refine ⟨z, hzC, ?_⟩
    have hdist : dist q z = δ := by
      change dist ((0 : Fin m → ℝ), ((0 : S), p))
        ((0 : Fin m → ℝ), ((0 : S), p + δ)) = δ
      rw [dist_prod_same_left, dist_prod_same_left, Real.dist_eq]
      simp [abs_of_pos hδ]
    rw [hdist]
    dsimp [δ]
    linarith
  have hqNotInterior : q ∉ interior C := by
    intro hqInterior
    obtain ⟨ε, hε, hball⟩ :=
      Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hqInterior)
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let z : E := (fun _ => 0, (0 : S), p - δ)
    have hdist : dist z q < ε := by
      have hdistEq : dist z q = δ := by
        change dist ((0 : Fin m → ℝ), ((0 : S), p - δ))
          ((0 : Fin m → ℝ), ((0 : S), p)) = δ
        rw [dist_prod_same_left, dist_prod_same_left, Real.dist_eq]
        simp [abs_of_pos hδ]
      rw [hdistEq]
      dsimp [δ]
      linarith
    have hzC : z ∈ C := interior_subset (hball (Metric.mem_ball.mpr hdist))
    change slaterAttainableSet D f g h S z at hzC
    rcases hzC with ⟨x, hxD, hxineq, hxeq, hxf⟩
    simp [z] at hxineq hxeq hxf
    have hhx : ∀ j, h j x = 0 := by
      intro j
      have hj := congrFun hxeq j
      simpa using hj.symm
    have hxfeas : Feasible D g h x := ⟨hxD, hxineq, hhx⟩
    have hpLower : p ≤ f x := hpBounds.1 x hxfeas
    linarith
  obtain ⟨sep, hsepNe, hsepBound⟩ :=
    geometric_hahn_banach_of_nonempty_interior_point hCconvex hqNotInterior hCinterior
  let embedU : (Fin m → ℝ) →ₗ[ℝ] E := LinearMap.inl ℝ (Fin m → ℝ) (S × ℝ)
  let embedS : S →ₗ[ℝ] E :=
    (LinearMap.inr ℝ (Fin m → ℝ) (S × ℝ)).comp (LinearMap.inl ℝ S ℝ)
  let embedT : ℝ →ₗ[ℝ] E :=
    (LinearMap.inr ℝ (Fin m → ℝ) (S × ℝ)).comp (LinearMap.inr ℝ S ℝ)
  let N : E →ₗ[ℝ] ℝ := -(sep.toLinearMap)
  let lU : (Fin m → ℝ) →ₗ[ℝ] ℝ := N.comp embedU
  let lS : S →ₗ[ℝ] ℝ := N.comp embedS
  let lT : ℝ →ₗ[ℝ] ℝ := N.comp embedT
  obtain ⟨lSfull, hExtend⟩ := LinearMap.exists_extend lS
  let lambdaTilde : Fin m → ℝ := fun i => lU (Pi.single i (1 : ℝ))
  let nuTilde : Fin r → ℝ := fun j => lSfull (Pi.single j (1 : ℝ))
  let muTilde : ℝ := lT 1
  have hUform (u : Fin m → ℝ) : lU u = ∑ i : Fin m, lambdaTilde i * u i := by
    simpa [lambdaTilde] using linearMap_pi_sum lU u
  have hSform (w : S) : lS w = ∑ j : Fin r, nuTilde j * (w : Fin r → ℝ) j := by
    have hExtendAt : lSfull (w : Fin r → ℝ) = lS w := by
      have heq := congrArg (fun L : S →ₗ[ℝ] ℝ => L w) hExtend
      simpa [LinearMap.comp_apply] using heq
    calc
      lS w = lSfull (w : Fin r → ℝ) := hExtendAt.symm
      _ = ∑ j : Fin r, lSfull (Pi.single j (1 : ℝ)) * (w : Fin r → ℝ) j :=
        linearMap_pi_sum lSfull (w : Fin r → ℝ)
      _ = ∑ j : Fin r, nuTilde j * (w : Fin r → ℝ) j := by simp [nuTilde]
  have hTform (t : ℝ) : lT t = muTilde * t := by
    calc
      lT t = lT (t • (1 : ℝ)) := by simp
      _ = t * lT 1 := by rw [map_smul]; simp [smul_eq_mul]
      _ = muTilde * t := by dsimp [muTilde]; ring
  have hNdecomp (u : Fin m → ℝ) (w : S) (t : ℝ) :
      N (u, w, t) = lU u + lS w + lT t := by
    have htuple : (u, w, t) = embedU u + embedS w + embedT t := by
      change (u, (w, t)) =
        ((u, ((0 : S), (0 : ℝ))) + ((0 : Fin m → ℝ), (w, (0 : ℝ)))) +
          ((0 : Fin m → ℝ), ((0 : S), t))
      ext i <;> simp
    rw [htuple, map_add, map_add]
    rfl
  have hNq : N q = muTilde * p := by
    change N (embedT p) = muTilde * p
    rw [← hTform]
    rfl
  have hsep (z : E) (hz : z ∈ C) : N q ≤ N z := by
    change -sep q ≤ -sep z
    exact neg_le_neg (hsepBound z hz)
  have hsepFormula (u : Fin m → ℝ) (w : S) (t : ℝ)
      (hz : (u, w, t) ∈ C) :
      muTilde * p ≤ (∑ i : Fin m, lambdaTilde i * u i) +
        (∑ j : Fin r, nuTilde j * (w : Fin r → ℝ) j) + muTilde * t := by
    have h := hsep (u, w, t) hz
    rw [hNq, hNdecomp, hUform, hSform, hTform] at h
    exact h
  have hy0Lower : N q ≤ N y0 := hsep y0 hy0
  have embedU_apply (u : Fin m → ℝ) : embedU u = (u, ((0 : S), (0 : ℝ))) := rfl
  have embedT_apply (t : ℝ) : embedT t = ((0 : Fin m → ℝ), ((0 : S), t)) := rfl
  have hUrayPoint (i : Fin m) (t : ℝ) (ht : 0 ≤ t) :
      y0 + t • embedU (Pi.single i (1 : ℝ)) ∈ C := by
    let e : Fin m → ℝ := Pi.single i (1 : ℝ)
    have hunit : ∀ k, 0 ≤ e k := by
      intro k
      by_cases hki : i = k <;> simp [e, Pi.single_apply, hki]
    refine ⟨xs, hxsD, ?_, ?_, ?_⟩
    · intro k
      rw [embedU_apply]
      simp only [y0, Prod.fst_add, Prod.smul_mk, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, zero_smul, smul_zero, add_zero]
      exact le_add_of_nonneg_right (mul_nonneg ht (hunit k))
    · rw [embedU_apply]
      change ((y0.2.1 + t • (0 : S) : S) : Fin r → ℝ) = (fun j => h j xs)
      funext j
      simp [y0, hxsEq j]
    · rw [embedU_apply]
      change f xs ≤ y0.2.2 + t • (0 : ℝ)
      simp [y0]
  have hTreyPoint (t : ℝ) (ht : 0 ≤ t) : y0 + t • embedT 1 ∈ C := by
    refine ⟨xs, hxsD, ?_, ?_, ?_⟩
    · intro i
      rw [embedT_apply]
      change g i xs ≤ y0.1 i + t • (0 : ℝ)
      simp [y0]
    · rw [embedT_apply]
      change ((y0.2.1 + t • (0 : S) : S) : Fin r → ℝ) = (fun j => h j xs)
      funext j
      simp [y0, hxsEq j]
    · rw [embedT_apply]
      change f xs ≤ y0.2.2 + t • (1 : ℝ)
      rw [smul_eq_mul, mul_one]
      change f xs ≤ f xs + t
      exact le_add_of_nonneg_right ht
  have hLamTilde : ∀ i, 0 ≤ lambdaTilde i := by
    intro i
    have hcoeff : N (embedU (Pi.single i (1 : ℝ))) = lambdaTilde i := by
      simp [lambdaTilde, lU]
    have hray : ∀ t, 0 ≤ t → N q ≤ N y0 + t * lambdaTilde i := by
      intro t ht
      have h := hsep (y0 + t • embedU (Pi.single i (1 : ℝ))) (hUrayPoint i t ht)
      have hlinear : N (y0 + t • embedU (Pi.single i (1 : ℝ))) =
          N y0 + t * lambdaTilde i := by
        calc
          N (y0 + t • embedU (Pi.single i (1 : ℝ))) =
              N y0 + t • N (embedU (Pi.single i (1 : ℝ))) := by rw [map_add, map_smul]
          _ = N y0 + t * lambdaTilde i := by rw [hcoeff, smul_eq_mul]
      rw [hlinear] at h
      exact h
    exact nonneg_of_ray_lower_bound hy0Lower hray
  have hMuTilde : 0 ≤ muTilde := by
    have hcoeff : N (embedT 1) = muTilde := by simp [muTilde, lT]
    have hray : ∀ t, 0 ≤ t → N q ≤ N y0 + t * muTilde := by
      intro t ht
      have h := hsep (y0 + t • embedT 1) (hTreyPoint t ht)
      have hlinear : N (y0 + t • embedT 1) = N y0 + t * muTilde := by
        calc
          N (y0 + t • embedT 1) = N y0 + t • N (embedT 1) := by rw [map_add, map_smul]
          _ = N y0 + t * muTilde := by rw [hcoeff, smul_eq_mul]
      rw [hlinear] at h
      exact h
    exact nonneg_of_ray_lower_bound hy0Lower hray
  have hMuPositive : 0 < muTilde := by
    by_contra hnot
    have hMuZero : muTilde = 0 := le_antisymm (le_of_not_gt hnot) hMuTilde
    have hSlaterSum : 0 ≤ ∑ i : Fin m, lambdaTilde i * g i xs := by
      have h := hsepFormula (fun i => g i xs) 0 (f xs) hy0
      simpa [hMuZero] using h
    have hterms : ∀ i ∈ Finset.univ, lambdaTilde i * g i xs ≤ 0 := by
      intro i hi
      exact mul_nonpos_of_nonneg_of_nonpos (hLamTilde i) (le_of_lt (hxsStrict i))
    have hsumUpper : (∑ i : Fin m, lambdaTilde i * g i xs) ≤ 0 := by
      simpa using (Finset.sum_nonpos hterms)
    have hsumZero : (∑ i : Fin m, lambdaTilde i * g i xs) = 0 :=
      le_antisymm hsumUpper hSlaterSum
    have htermsZero : ∀ i, lambdaTilde i * g i xs = 0 := by
      intro i
      have hzero := (Finset.sum_eq_zero_iff_of_nonpos hterms).mp hsumZero
      exact hzero i (Finset.mem_univ i)
    have hLamZero : lambdaTilde = 0 := by
      funext i
      have hmul := htermsZero i
      have hgi : g i xs ≠ 0 := ne_of_lt (hxsStrict i)
      exact (mul_eq_zero.mp hmul).resolve_right hgi
    have hlUzero (u : Fin m → ℝ) : lU u = 0 := by
      rw [hUform]
      simp [hLamZero]
    have hlTzero (t : ℝ) : lT t = 0 := by
      rw [hTform, hMuZero]
      simp
    have hSzero : ∀ w : S, lS w = 0 := by
      intro w
      obtain ⟨δ, hδ, hsmall⟩ :=
        slaterAttainable_small_equality_image D h hAffine hxsEq hxsRI
      let α : ℝ := δ / (2 * (‖w‖ + 1))
      have hα : 0 < α := div_pos hδ (by positivity)
      have hratio : ‖w‖ / (2 * (‖w‖ + 1)) < 1 := by
        apply (div_lt_iff₀ (by positivity)).2
        nlinarith [norm_nonneg w]
      have hnorm : ‖α • w‖ < δ := by
        calc
          ‖α • w‖ = |α| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ = α * ‖w‖ := by rw [abs_of_pos hα]
          _ = δ * (‖w‖ / (2 * (‖w‖ + 1))) := by
            dsimp [α]
            field_simp [ne_of_gt (by positivity : (0 : ℝ) < 2 * (‖w‖ + 1))]
          _ < δ := by
            calc
              δ * (‖w‖ / (2 * (‖w‖ + 1))) < δ * 1 := mul_lt_mul_of_pos_left hratio hδ
              _ = δ := by ring
      have hnormNeg : ‖-(α • w)‖ < δ := by simpa [norm_neg] using hnorm
      obtain ⟨xPlus, hxPlusD, hxPlusEq⟩ := hsmall (α • w) hnorm
      obtain ⟨xMinus, hxMinusD, hxMinusEq⟩ := hsmall (-(α • w)) hnormNeg
      have hzPlus : (fun i => g i xPlus, α • w, f xPlus) ∈ C := by
        refine ⟨xPlus, hxPlusD, ?_, ?_, le_rfl⟩
        · intro i
          rfl
        · change (α • w : S) = (fun j => h j xPlus)
          exact hxPlusEq.symm
      have hzMinus : (fun i => g i xMinus, -(α • w), f xMinus) ∈ C := by
        refine ⟨xMinus, hxMinusD, ?_, ?_, le_rfl⟩
        · intro i
          rfl
        · change (-(α • w) : S) = (fun j => h j xMinus)
          exact hxMinusEq.symm
      have hsepPlus := hsep (fun i => g i xPlus, α • w, f xPlus) hzPlus
      have hsepMinus := hsep (fun i => g i xMinus, -(α • w), f xMinus) hzMinus
      rw [hNq, hNdecomp, hlUzero, hlTzero, hMuZero] at hsepPlus
      rw [hNq, hNdecomp, hlUzero, hlTzero, hMuZero] at hsepMinus
      have hscalePlus : 0 ≤ α * lS w := by
        simpa [map_smul, smul_eq_mul] using hsepPlus
      have hscaleMinus : 0 ≤ -(α * lS w) := by
        simpa [map_neg, map_smul, smul_eq_mul] using hsepMinus
      have hprod : α * lS w = 0 := le_antisymm (by linarith [hscaleMinus]) hscalePlus
      exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hα)
    have hNzero : N = 0 := by
      apply LinearMap.ext
      intro z
      rcases z with ⟨u, w, t⟩
      rw [hNdecomp u w t, hlUzero u, hSzero w, hlTzero t]
      simp
    have hNlinzero : -(sep.toLinearMap) = 0 := by simpa [N] using hNzero
    have hSepLinzero : sep.toLinearMap = 0 := neg_eq_zero.mp hNlinzero
    have hSepZero : sep = 0 := by
      apply ContinuousLinearMap.ext
      intro z
      have hz := congrArg (fun L : E →ₗ[ℝ] ℝ => L z) hSepLinzero
      simpa using hz
    exact hsepNe hSepZero
  let lambda : Fin m → ℝ := fun i => lambdaTilde i / muTilde
  let nu : Fin r → ℝ := fun j => nuTilde j / muTilde
  have hDual : DualFeasible lambda := by
    intro i
    dsimp [lambda]
    exact div_nonneg (hLamTilde i) (le_of_lt hMuPositive)
  have hLlower (x : Variable n) (hx : x ∈ D.carrier) :
      p ≤ lagrangian f g h x lambda nu := by
    let wx : S := ⟨(fun j => h j x),
      equalityValue_mem_imageSubspace D hAffine hxsD hx hxsEq⟩
    have hz : (fun i => g i x, wx, f x) ∈ C := by
      refine ⟨x, hx, (by intro i; rfl), rfl, le_rfl⟩
    have hsepineq := hsepFormula (fun i => g i x) wx (f x) hz
    have hmulU (i : Fin m) :
        muTilde * ((lambdaTilde i / muTilde) * g i x) = lambdaTilde i * g i x := by
      field_simp [ne_of_gt hMuPositive]
    have hmulS (j : Fin r) :
        muTilde * ((nuTilde j / muTilde) * h j x) = nuTilde j * h j x := by
      field_simp [ne_of_gt hMuPositive]
    have hscale : muTilde * lagrangian f g h x lambda nu =
        (∑ i : Fin m, lambdaTilde i * g i x) +
          (∑ j : Fin r, nuTilde j * h j x) + muTilde * f x := by
      simp only [lagrangian, lambda, nu, mul_add, Finset.mul_sum]
      simp_rw [hmulU, hmulS]
      ring
    have hmulineq : muTilde * p ≤ muTilde * lagrangian f g h x lambda nu := by
      rw [hscale]
      simpa [wx] using hsepineq
    exact (mul_le_mul_iff_of_pos_left hMuPositive).mp hmulineq
  have hxsFeasible : Feasible D g h xs := by
    refine ⟨hxsD, ?_, hxsEq⟩
    intro i
    exact le_of_lt (hxsStrict i)
  have hweak := weak_duality D f g h xs lambda nu hxsFeasible hDual
  have hdualUpper : dualValue D f g h ≤ (p : EReal) := by
    rw [← hp]
    exact hweak.2.1
  have hqLower : (p : EReal) ≤ dualFunction D f g h lambda nu := by
    unfold dualFunction
    apply le_sInf
    rintro y ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hLlower x hx)
  have hprimalLower : (p : EReal) ≤ dualValue D f g h := hqLower.trans hweak.1
  have hdualEq : dualValue D f g h = (p : EReal) := le_antisymm hdualUpper hprimalLower
  have hqUpper : dualFunction D f g h lambda nu ≤ (p : EReal) := by
    rw [← hdualEq]
    exact hweak.1
  have hqEq : dualFunction D f g h lambda nu = (p : EReal) := le_antisymm hqUpper hqLower
  exact ⟨hdualEq, lambda, nu, hDual, hqEq⟩

private theorem affine_differentiableAt {n : ℕ} {f : Variable n → ℝ}
    (hAffine : ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ, f = fun z => A z + c)
    (x : Variable n) : DifferentiableAt ℝ f x := by
  obtain ⟨A, c, hA⟩ := hAffine
  let A' : Variable n →L[ℝ] ℝ := ⟨A, A.continuous_of_finiteDimensional⟩
  have hDiff : DifferentiableAt ℝ (fun z => A z + c) x := by
    simpa [A'] using A'.differentiableAt.add (differentiableAt_const c)
  simpa [hA] using hDiff

/-- An affine function's coordinate gradient recovers its exact increment. -/
private theorem affine_gradient_expansion {n : ℕ} {f : Variable n → ℝ}
    (hAffine : ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ, f = fun z => A z + c)
    (x y : Variable n) :
    f y - f x = ∑ k : Fin n, gradient f x k * (y k - x k) := by
  obtain ⟨A, c, hA⟩ := hAffine
  let A' : Variable n →L[ℝ] ℝ := ⟨A, A.continuous_of_finiteDimensional⟩
  have hderiv : HasFDerivAt f A' x := by
    have h := A'.hasFDerivAt (x := x)
    have h' := h.add_const c
    simpa [hA, A'] using h'
  have hfderiv : fderiv ℝ f x = A' := hderiv.fderiv
  have hdiff := affine_differentiableAt ⟨A, c, hA⟩ x
  have hinc : f y - f x = fderiv ℝ f x (y - x) := by
    rw [hfderiv, hA]
    change (A y + c) - (A x + c) = A (y - x)
    rw [map_sub A y x]
    ring
  rw [hinc, fderiv_eq_gradient_sum f x y hdiff]

/-- Strong duality and dual attainment under Slater, with its interior-optimum KKT clause. -/
@[book_ref "oc-u3-thm-slater"]
theorem slater_strong_duality {n m r : ℕ} (D : Domain n)
    (f : Variable n → ℝ) (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (hDconv : Convex ℝ D.carrier) (hfconv : ConvexOn ℝ D.carrier f)
    (hgconv : ∀ i, ConvexOn ℝ D.carrier (g i))
    (hAffine : ∀ j, ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ, h j = fun z => A z + c)
    (hSlater : SlaterCondition D g h) (p : ℝ)
    (hp : primalValue D f g h = (p : EReal)) :
    dualValue D f g h = (p : EReal) ∧
      ∃ lambda nu, DualFeasible lambda ∧
        dualFunction D f g h lambda nu = (p : EReal) ∧
        ∀ x, x ∈ interior D.carrier → Feasible D g h x → f x = p →
          DifferentiableAt ℝ f x → (∀ i, DifferentiableAt ℝ (g i) x) →
          Feasible D g h x ∧ DualFeasible lambda ∧ (∀ i, lambda i * g i x = 0) ∧
            (∀ k, gradient (fun z => lagrangian f g h z lambda nu) x k = 0) := by
  obtain ⟨hdual, lambda, nu, hDual, hq⟩ :=
    slater_strong_duality_core D f g h hDconv hfconv hgconv hAffine hSlater p hp
  refine ⟨hdual, lambda, nu, hDual, hq, ?_⟩
  intro x hxInterior hxFeasible hfx hfDiff hgDiff
  have hLlower (y : Variable n) (hy : y ∈ D.carrier) :
      p ≤ lagrangian f g h y lambda nu := by
    have hEReal : (p : EReal) ≤ (lagrangian f g h y lambda nu : EReal) := by
      rw [← hq]
      exact sInf_le (Set.mem_image_of_mem _ hy)
    exact EReal.coe_le_coe_iff.mp hEReal
  have hLupper : lagrangian f g h x lambda nu ≤ f x :=
    lagrangian_le_objective f g h x lambda nu hDual hxFeasible.2.1 hxFeasible.2.2
  have hLx : lagrangian f g h x lambda nu = p :=
    le_antisymm (by simpa [hfx] using hLupper) (hLlower x hxFeasible.1)
  have hEqSum : (∑ j : Fin r, nu j * h j x) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [hxFeasible.2.2 j]
  have hLxExpanded : f x + (∑ i : Fin m, lambda i * g i x) +
      (∑ j : Fin r, nu j * h j x) = p := by
    simpa [lagrangian] using hLx
  have hIneqSum : (∑ i : Fin m, lambda i * g i x) = 0 := by
    rw [hEqSum] at hLxExpanded
    linarith [hfx]
  have hTermsNonpos : ∀ i ∈ Finset.univ, lambda i * g i x ≤ 0 := by
    intro i hi
    exact mul_nonpos_of_nonneg_of_nonpos (hDual i) (hxFeasible.2.1 i)
  have hComp : ∀ i, lambda i * g i x = 0 := by
    intro i
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos hTermsNonpos).mp hIneqSum
    exact hzero i (Finset.mem_univ i)
  let L : Variable n → ℝ := fun z => lagrangian f g h z lambda nu
  have hIneqDiff (i : Fin m) : DifferentiableAt ℝ (fun z => lambda i * g i z) x :=
    (hgDiff i).const_mul (lambda i)
  have hEqDiff (j : Fin r) : DifferentiableAt ℝ (fun z => nu j * h j z) x :=
    (affine_differentiableAt (hAffine j) x).const_mul (nu j)
  have hIneqSumDiff : DifferentiableAt ℝ (fun z => ∑ i : Fin m, lambda i * g i z) x := by
    have hsum : DifferentiableAt ℝ (∑ i : Fin m, fun z => lambda i * g i z) x :=
      DifferentiableAt.sum (fun i hi => hIneqDiff i)
    convert hsum using 1 <;> ext z <;> simp
  have hEqSumDiff : DifferentiableAt ℝ (fun z => ∑ j : Fin r, nu j * h j z) x := by
    have hsum : DifferentiableAt ℝ (∑ j : Fin r, fun z => nu j * h j z) x :=
      DifferentiableAt.sum (fun j hj => hEqDiff j)
    convert hsum using 1 <;> ext z <;> simp
  have hLDiff : DifferentiableAt ℝ L x := by
    dsimp [L, lagrangian]
    exact (hfDiff.add hIneqSumDiff).add hEqSumDiff
  have hInteriorNhd : ∀ᶠ y in nhds x, y ∈ D.carrier := by
    have h : ∀ᶠ y in nhds x, y ∈ interior D.carrier :=
      isOpen_interior.mem_nhds hxInterior
    filter_upwards [h] with y hy
    exact interior_subset hy
  have hLlocalMin : IsLocalMin L x := by
    change ∀ᶠ y in nhds x, L x ≤ L y
    filter_upwards [hInteriorNhd] with y hy
    rw [show L x = p by exact hLx]
    exact hLlower y hy
  have hLderivZero : fderiv ℝ L x = 0 := hLlocalMin.fderiv_eq_zero
  have hStationary (k : Fin n) : gradient L x k = 0 := by
    rw [gradient_fderiv_single L x hLDiff k, hLderivZero]
    simp
  refine ⟨hxFeasible, hDual, hComp, ?_⟩
  intro k
  simpa [L] using hStationary k

/-- Every finite convex function on the full finite-dimensional space has a
supporting subgradient at each point. This is proved here from the Slater
duality theorem by imposing the point with affine coordinate equalities. -/
def coordinateSubdifferential {n : ℕ} (f : Variable n → ℝ) (x : Variable n) :
    Set (Variable n) :=
  {u | ∀ y, f y ≥ f x + ∑ k : Fin n, u k * (y k - x k)}

private theorem coordinate_subgradient_const_zero {n : ℕ} (x u : Variable n)
    (hu : u ∈ coordinateSubdifferential (fun _ : Variable n => 0) x) : u = 0 := by
  classical
  change ∀ y : Variable n, 0 ≥ 0 + ∑ k : Fin n, u k * (y k - x k) at hu
  ext k
  have hplus := hu (Function.update x k (x k + 1))
  have hminus := hu (Function.update x k (x k - 1))
  have hsumplus : (∑ j : Fin n, u j *
      (Function.update x k (x k + 1) j - x j)) = u k := by
    let q : Fin n → ℝ := fun j => u j * (Function.update x k (x k + 1) j - x j)
    change Finset.univ.sum q = u k
    calc
      Finset.univ.sum q = q k := Finset.sum_eq_single (s := Finset.univ) (f := q) k
        (by
          intro j hj hjne
          have hupdate : Function.update x k (x k + 1) j = x j :=
            Function.update_of_ne hjne _ _
          simp [q, hupdate])
        (by intro hnot; exact (hnot (Finset.mem_univ k)).elim)
      _ = u k := by simp [q, Function.update_self]
  have hsumminus : (∑ j : Fin n, u j *
      (Function.update x k (x k - 1) j - x j)) = -u k := by
    let q : Fin n → ℝ := fun j => u j * (Function.update x k (x k - 1) j - x j)
    change Finset.univ.sum q = -u k
    calc
      Finset.univ.sum q = q k := Finset.sum_eq_single (s := Finset.univ) (f := q) k
        (by
          intro j hj hjne
          have hupdate : Function.update x k (x k - 1) j = x j :=
            Function.update_of_ne hjne _ _
          simp [q, hupdate])
        (by intro hnot; exact (hnot (Finset.mem_univ k)).elim)
      _ = -u k := by simp [q, Function.update_self]
  have hp : 0 ≥ u k := by
    rw [hsumplus] at hplus
    linarith
  have hm : 0 ≥ -u k := by
    rw [hsumminus] at hminus
    linarith
  change u k = 0
  linarith

/-- The unconstrained full-space domain for a finite-dimensional problem. -/
def fullDomain (n : ℕ) : Domain n :=
  ⟨Set.univ, Set.univ_nonempty⟩

private theorem exists_subgradient_univ {n : ℕ} (f : Variable n → ℝ)
    (hf : ConvexOn ℝ (Set.univ : Set (Variable n)) f) (x : Variable n) :
    ∃ u, u ∈ coordinateSubdifferential f x := by
  classical
  let D : Domain n := ⟨Set.univ, Set.univ_nonempty⟩
  let g0 : Fin 0 → Variable n → ℝ := Fin.elim0
  let hfix : Fin n → Variable n → ℝ := fun k y => y k - x k
  have hDconv : Convex ℝ D.carrier := by
    simpa [D] using (convex_univ : Convex ℝ (Set.univ : Set (Variable n)))
  have hfD : ConvexOn ℝ D.carrier f := by simpa [D] using hf
  have hg0 : ∀ i : Fin 0, ConvexOn ℝ D.carrier (g0 i) := by
    intro i
    exact Fin.elim0 i
  have hAffine : ∀ k : Fin n, ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ,
      hfix k = fun y => A y + c := by
    intro k
    let A : Variable n →ₗ[ℝ] ℝ :=
      { toFun := fun y => y k
        map_add' := by intro y z; rfl
        map_smul' := by intro a y; rfl }
    refine ⟨A, -x k, ?_⟩
    funext y
    change y k - x k = y k + -x k
    ring
  have hxRI : RelativeInterior (Set.univ : Set (Variable n)) x := by
    refine ⟨Set.mem_univ x, Set.univ, isOpen_univ, Set.mem_univ x, ?_⟩
    intro y hy hspan
    exact Set.mem_univ y
  have hSlater : SlaterCondition D g0 hfix := by
    refine ⟨x, ?_, ?_, ?_⟩
    · simpa [D] using hxRI
    · intro i
      exact Fin.elim0 i
    · intro k
      simp [hfix]
  have hp : primalValue D f g0 hfix = (f x : EReal) := by
    unfold primalValue
    apply le_antisymm
    · apply sInf_le
      refine ⟨x, ?_, rfl⟩
      refine ⟨Set.mem_univ x, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro k
        simp [hfix]
    · apply le_sInf
      rintro y ⟨z, hz, rfl⟩
      have hzx : z = x := by
        funext k
        have hk := hz.2.2 k
        dsimp [hfix] at hk
        linarith
      subst z
      rfl
  have hDualResult :=
    slater_strong_duality D f g0 hfix hDconv hfD hg0 hAffine hSlater (f x) hp
  rcases hDualResult with ⟨_, hExists⟩
  rcases hExists with ⟨mu, hExists⟩
  rcases hExists with ⟨nu, hExists⟩
  rcases hExists with ⟨hdualFeasible, hExists⟩
  rcases hExists with ⟨hq, _⟩
  have hlower (y : Variable n) :
      f x ≤ lagrangian f g0 hfix y mu nu := by
    have hE : (f x : EReal) ≤ (lagrangian f g0 hfix y mu nu : EReal) := by
      rw [← hq]
      exact sInf_le (Set.mem_image_of_mem _ (Set.mem_univ y))
    exact EReal.coe_le_coe_iff.mp hE
  refine ⟨fun k => -nu k, ?_⟩
  change ∀ y, f y ≥ f x + ∑ k : Fin n, (-nu k) * (y k - x k)
  intro y
  have hreal : f x ≤ f y + ∑ k : Fin n, nu k * (y k - x k) := by
    simpa [lagrangian, g0, hfix] using hlower y
  have hsum : ∑ k : Fin n, (-nu k) * (y k - x k) =
      -(∑ k : Fin n, nu k * (y k - x k)) := by
    simp_rw [neg_mul]
    rw [Finset.sum_neg_distrib]
  rw [hsum]
  linarith

/-- The Slater dual pair at an attained optimum gives global Lagrangian
minimality and complementary slackness, without a differentiability premise. -/
private theorem slater_optimum_multiplier_data {n m r : ℕ}
    (f : Variable n → ℝ) (g : Fin m → Variable n → ℝ)
    (h : Fin r → Variable n → ℝ)
    (hfconv : ConvexOn ℝ (Set.univ : Set (Variable n)) f)
    (hgconv : ∀ i, ConvexOn ℝ (Set.univ : Set (Variable n)) (g i))
    (hAffine : ∀ j, ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ, h j = fun z => A z + c)
    (hSlater : SlaterCondition (fullDomain n) g h) (x : Variable n)
    (hx : Feasible (fullDomain n) g h x)
    (hopt : ∀ y, Feasible (fullDomain n) g h y → f x ≤ f y) :
    ∃ lambda nu, DualFeasible lambda ∧ (∀ i, lambda i * g i x = 0) ∧
      ∀ y, f x ≤ lagrangian f g h y lambda nu := by
  have hDconv : Convex ℝ (fullDomain n).carrier := by
    simpa [fullDomain] using (convex_univ : Convex ℝ (Set.univ : Set (Variable n)))
  have hfD : ConvexOn ℝ (fullDomain n).carrier f := by
    simpa [fullDomain] using hfconv
  have hgD : ∀ i, ConvexOn ℝ (fullDomain n).carrier (g i) := by
    intro i
    simpa [fullDomain] using hgconv i
  have hp : primalValue (fullDomain n) f g h = (f x : EReal) := by
    unfold primalValue
    apply le_antisymm
    · apply sInf_le
      exact ⟨x, hx, rfl⟩
    · apply le_sInf
      rintro y ⟨z, hz, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (hopt z hz)
  have hDualResult :=
    slater_strong_duality (fullDomain n) f g h hDconv hfD hgD hAffine hSlater (f x) hp
  rcases hDualResult with ⟨_, hExists⟩
  rcases hExists with ⟨lambda, hExists⟩
  rcases hExists with ⟨nu, hExists⟩
  rcases hExists with ⟨hDual, hExists⟩
  rcases hExists with ⟨hq, _⟩
  have hLlower (y : Variable n) : f x ≤ lagrangian f g h y lambda nu := by
    have hE : (f x : EReal) ≤ (lagrangian f g h y lambda nu : EReal) := by
      rw [← hq]
      exact sInf_le (Set.mem_image_of_mem _ (Set.mem_univ y))
    exact EReal.coe_le_coe_iff.mp hE
  have hLupper : lagrangian f g h x lambda nu ≤ f x :=
    lagrangian_le_objective f g h x lambda nu hDual hx.2.1 hx.2.2
  have hLx : lagrangian f g h x lambda nu = f x := le_antisymm hLupper (hLlower x)
  have hEqSum : (∑ j : Fin r, nu j * h j x) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [hx.2.2 j]
  have hExpanded : f x + (∑ i : Fin m, lambda i * g i x) +
      (∑ j : Fin r, nu j * h j x) = f x := by
    simpa [lagrangian] using hLx
  have hIneqSum : (∑ i : Fin m, lambda i * g i x) = 0 := by
    rw [hEqSum] at hExpanded
    linarith
  have hTermsNonpos : ∀ i ∈ Finset.univ, lambda i * g i x ≤ 0 := by
    intro i hi
    exact mul_nonpos_of_nonneg_of_nonpos (hDual i) (hx.2.1 i)
  have hComp : ∀ i, lambda i * g i x = 0 := by
    intro i
    have hzero := (Finset.sum_eq_zero_iff_of_nonpos hTermsNonpos).mp hIneqSum
    exact hzero i (Finset.mem_univ i)
  exact ⟨lambda, nu, hDual, hComp, hLlower⟩

private def consensusBlockMap {m n : ℕ} (i : Fin (m + 1)) :
    Variable ((m + 1) * n) →ₗ[ℝ] Variable n :=
  { toFun := fun z k => z (finProdFinEquiv (i, k))
    map_add' := by intro z w; ext k; rfl
    map_smul' := by intro a z; ext k; rfl }

private def encodeConsensusBlocks {m n : ℕ} (b : Fin (m + 1) → Variable n) :
    Variable ((m + 1) * n) :=
  fun q => b (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q).2

@[simp] private theorem consensusBlockMap_encode {m n : ℕ}
    (b : Fin (m + 1) → Variable n) (i : Fin (m + 1)) :
    consensusBlockMap i (encodeConsensusBlocks b) = b i := by
  funext k
  simp [consensusBlockMap, encodeConsensusBlocks]

private def consensusEquality {m n : ℕ} (q : Fin (m * n))
    (z : Variable ((m + 1) * n)) : ℝ :=
  let ik := finProdFinEquiv.symm q
  z (finProdFinEquiv (Fin.succ ik.1, ik.2)) -
    z (finProdFinEquiv (0, ik.2))

private def consensusCoefficient {m n : ℕ} (mu : Fin (m * n) → ℝ) :
    Fin (m + 1) → Variable n :=
  Fin.cases
    (fun k => -(∑ i : Fin m, mu (finProdFinEquiv (i, k))))
    (fun i k => mu (finProdFinEquiv (i, k)))

private theorem consensusPenalty_encode {m n : ℕ} (mu : Fin (m * n) → ℝ)
    (b : Fin (m + 1) → Variable n) :
    (∑ q : Fin (m * n), mu q * consensusEquality q (encodeConsensusBlocks b)) =
      ∑ i : Fin (m + 1), ∑ k : Fin n, consensusCoefficient mu i k * b i k := by
  classical
  rw [← finProdFinEquiv.sum_comp (fun q : Fin (m * n) =>
    mu q * consensusEquality q (encodeConsensusBlocks b))]
  simp only [consensusEquality, encodeConsensusBlocks, consensusCoefficient,
    finProdFinEquiv.symm_apply_apply, finProdFinEquiv.apply_symm_apply]
  simp_rw [Fintype.sum_prod_type, Fin.sum_univ_succ, mul_sub, Finset.sum_sub_distrib]
  have hB : (∑ i : Fin m, ∑ k : Fin n,
      mu (finProdFinEquiv (i, k)) * b 0 k) =
      ∑ k : Fin n, ∑ i : Fin m, mu (finProdFinEquiv (i, k)) * b 0 k := by
    rw [Finset.sum_comm]
  rw [hB]
  simp [Fin.cases, Fin.sum_univ_succ, Finset.sum_mul]
  ring

private def splitComponent {m n r : ℕ} (f : Variable n → ℝ)
    (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (lambda : Fin m → ℝ) (nu : Fin r → ℝ) : Fin (m + 1) → Variable n → ℝ :=
  Fin.cases
    (fun y => f y + ∑ j : Fin r, nu j * h j y)
    (fun i y => lambda i * g i y)

private def splitObjectiveTerm {m n r : ℕ} (f : Variable n → ℝ)
    (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (lambda : Fin m → ℝ) (nu : Fin r → ℝ) :
    Fin (m + 1) → Variable ((m + 1) * n) → ℝ :=
  fun i z => splitComponent f g h lambda nu i (consensusBlockMap i z)

private def splitObjective {m n r : ℕ} (f : Variable n → ℝ)
    (g : Fin m → Variable n → ℝ) (h : Fin r → Variable n → ℝ)
    (lambda : Fin m → ℝ) (nu : Fin r → ℝ)
    (z : Variable ((m + 1) * n)) : ℝ :=
  ∑ i : Fin (m + 1), splitObjectiveTerm f g h lambda nu i z

/-- Splitting the summands onto independent blocks and tying those blocks by
affine equalities produces a supporting vector for every summand. -/
private theorem split_component_support {n m r : ℕ}
    (f : Variable n → ℝ) (g : Fin m → Variable n → ℝ)
    (h : Fin r → Variable n → ℝ) (lambda : Fin m → ℝ) (nu : Fin r → ℝ)
    (hfconv : ConvexOn ℝ (Set.univ : Set (Variable n)) f)
    (hgconv : ∀ i, ConvexOn ℝ (Set.univ : Set (Variable n)) (g i))
    (hAffine : ∀ j, ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ, h j = fun z => A z + c)
    (hlambda : ∀ i, 0 ≤ lambda i) (x : Variable n)
    (hhx : ∀ j, h j x = 0) (hcomp : ∀ i, lambda i * g i x = 0)
    (hLmin : ∀ y, f x ≤ lagrangian f g h y lambda nu) :
    ∃ mu : Fin (m * n) → ℝ, ∀ i : Fin (m + 1),
      (fun k => -consensusCoefficient mu i k) ∈
        coordinateSubdifferential (splitComponent f g h lambda nu i) x := by
  classical
  let N : ℕ := (m + 1) * n
  let Daux : Domain N := fullDomain N
  let gaux : Fin 0 → Variable N → ℝ := Fin.elim0
  let haux : Fin (m * n) → Variable N → ℝ := consensusEquality
  let F : Variable N → ℝ := splitObjective f g h lambda nu
  let zstar : Variable N := encodeConsensusBlocks (fun _ : Fin (m + 1) => x)
  let affinePart : Variable n → ℝ := fun y => ∑ j : Fin r, nu j * h j y
  have hAffineCombo (u v : Variable n) (a b : ℝ) (hab : a + b = 1)
      (j : Fin r) : h j (a • u + b • v) = a * h j u + b * h j v := by
    obtain ⟨A, c, hA⟩ := hAffine j
    rw [hA]
    calc
      A (a • u + b • v) + c = A (a • u) + A (b • v) + c := by rw [map_add]
      _ = a * A u + b * A v + c := by simp [map_smul, smul_eq_mul]
      _ = a * A u + b * A v + (a + b) * c := by simp [hab]
      _ = a * (A u + c) + b * (A v + c) := by ring
  have hAffineSumCombo (u v : Variable n) (a b : ℝ) (hab : a + b = 1) :
      affinePart (a • u + b • v) = a * affinePart u + b * affinePart v := by
    dsimp [affinePart]
    calc
      (∑ j : Fin r, nu j * h j (a • u + b • v)) =
          ∑ j : Fin r, nu j * (a * h j u + b * h j v) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hAffineCombo u v a b hab j]
      _ = ∑ j : Fin r, (a * (nu j * h j u) + b * (nu j * h j v)) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = a * (∑ j : Fin r, nu j * h j u) + b * (∑ j : Fin r, nu j * h j v) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hAffineSumConvex : ConvexOn ℝ (Set.univ : Set (Variable n)) affinePart := by
    refine ⟨convex_univ, ?_⟩
    intro u hu v hv a b ha hb hab
    change affinePart (a • u + b • v) ≤ a * affinePart u + b * affinePart v
    rw [hAffineSumCombo u v a b hab]
  have hfcomp : ConvexOn ℝ (Set.univ : Set (Variable N))
      (fun z => f (consensusBlockMap 0 z)) := by
    simpa [Function.comp_def] using hfconv.comp_linearMap (consensusBlockMap 0)
  have hafcomp : ConvexOn ℝ (Set.univ : Set (Variable N))
      (fun z => affinePart (consensusBlockMap 0 z)) := by
    simpa [Function.comp_def] using hAffineSumConvex.comp_linearMap (consensusBlockMap 0)
  have htermConv : ∀ i : Fin (m + 1), ConvexOn ℝ (Set.univ : Set (Variable N))
      (splitObjectiveTerm f g h lambda nu i) := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · change ConvexOn ℝ (Set.univ : Set (Variable N))
        (fun z => f (consensusBlockMap 0 z) + affinePart (consensusBlockMap 0 z))
      exact hfcomp.add hafcomp
    · have hgcomp : ConvexOn ℝ (Set.univ : Set (Variable N))
          (fun z => g i (consensusBlockMap (Fin.succ i) z)) := by
        simpa [Function.comp_def] using (hgconv i).comp_linearMap (consensusBlockMap (Fin.succ i))
      change ConvexOn ℝ (Set.univ : Set (Variable N))
        (fun z => lambda i * g i (consensusBlockMap (Fin.succ i) z))
      simpa only [smul_eq_mul] using hgcomp.smul (hlambda i)
  have hFconv : ConvexOn ℝ (Set.univ : Set (Variable N)) F := by
    change ConvexOn ℝ (Set.univ : Set (Variable N))
      (fun z => ∑ i : Fin (m + 1), splitObjectiveTerm f g h lambda nu i z)
    simpa [F, splitObjective] using
      (Optimization.ConvexGeometry.finite_nonnegative_weighted_sum_convex
        (Set.univ : Set (Variable N)) m (splitObjectiveTerm f g h lambda nu)
        (fun _ => (1 : ℝ)) htermConv (by intro i; norm_num))
  have hDconv : Convex ℝ Daux.carrier := by
    simpa [Daux, fullDomain] using (convex_univ : Convex ℝ (Set.univ : Set (Variable N)))
  have hFaux : ConvexOn ℝ Daux.carrier F := by simpa [Daux, fullDomain] using hFconv
  have hgaux : ∀ i : Fin 0, ConvexOn ℝ Daux.carrier (gaux i) := by
    intro i
    exact Fin.elim0 i
  have hAuxAffine : ∀ q : Fin (m * n), ∃ A : Variable N →ₗ[ℝ] ℝ, ∃ c : ℝ,
      haux q = fun z => A z + c := by
    intro q
    let ik := finProdFinEquiv.symm q
    let A : Variable N →ₗ[ℝ] ℝ :=
      { toFun := fun z => z (finProdFinEquiv (Fin.succ ik.1, ik.2)) -
            z (finProdFinEquiv (0, ik.2))
        map_add' := by intro z w; simp; ring
        map_smul' := by intro a z; simp; ring }
    refine ⟨A, 0, ?_⟩
    funext z
    simp [haux, consensusEquality, A, ik]
  have hzRI : RelativeInterior (Set.univ : Set (Variable N)) zstar := by
    refine ⟨Set.mem_univ zstar, Set.univ, isOpen_univ, Set.mem_univ zstar, ?_⟩
    intro y hy hspan
    exact Set.mem_univ y
  have hAuxSlater : SlaterCondition Daux gaux haux := by
    refine ⟨zstar, ?_, ?_, ?_⟩
    · simpa [Daux, fullDomain] using hzRI
    · intro i
      exact Fin.elim0 i
    · intro q
      simp [haux, consensusEquality, zstar, encodeConsensusBlocks]
  have hCompSum : (∑ i : Fin m, lambda i * g i x) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    exact hcomp i
  have hEqSum : (∑ j : Fin r, nu j * h j x) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [hhx j]
  have hSplitSum (y : Variable n) :
      (∑ i : Fin (m + 1), splitComponent f g h lambda nu i y) =
        f y + (∑ i : Fin m, lambda i * g i y) + (∑ j : Fin r, nu j * h j y) := by
    rw [Fin.sum_univ_succ]
    simp [splitComponent]
    ring
  have hObjStar : F zstar = lagrangian f g h x lambda nu := by
    calc
      F zstar = ∑ i : Fin (m + 1), splitComponent f g h lambda nu i x := by
        simp [F, splitObjective, splitObjectiveTerm, zstar, consensusBlockMap_encode]
      _ = f x + (∑ i : Fin m, lambda i * g i x) + (∑ j : Fin r, nu j * h j x) := hSplitSum x
      _ = lagrangian f g h x lambda nu := by rfl
  have hObjStarVal : F zstar = f x := by
    rw [hObjStar]
    simp [lagrangian, hCompSum, hEqSum]
  have hAuxEqStar (q : Fin (m * n)) : haux q zstar = 0 := by
    simp [haux, consensusEquality, zstar, encodeConsensusBlocks]
  have hStarFeas : Feasible Daux gaux haux zstar := by
    refine ⟨Set.mem_univ zstar, ?_, hAuxEqStar⟩
    intro i
    exact Fin.elim0 i
  have hBlocksEq {z : Variable N} (hz : ∀ q, haux q z = 0) :
      ∀ i : Fin (m + 1), consensusBlockMap i z = consensusBlockMap 0 z := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    ·
      ext k
      have hq := hz (finProdFinEquiv (i, k))
      have hdiff : z (finProdFinEquiv (Fin.succ i, k)) -
          z (finProdFinEquiv (0, k)) = 0 := by
        simpa [haux, consensusEquality] using hq
      simpa [consensusBlockMap] using (sub_eq_zero.mp hdiff)
  have hObjConsensus (z : Variable N)
      (hz : ∀ q, haux q z = 0) :
      F z = lagrangian f g h (consensusBlockMap 0 z) lambda nu := by
    have hblocks := hBlocksEq hz
    calc
      F z = ∑ i : Fin (m + 1), splitComponent f g h lambda nu i (consensusBlockMap i z) := by
        rfl
      _ = ∑ i : Fin (m + 1), splitComponent f g h lambda nu i (consensusBlockMap 0 z) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hblocks i]
      _ = lagrangian f g h (consensusBlockMap 0 z) lambda nu := hSplitSum _
  have hAuxPrimal : primalValue Daux F gaux haux = (f x : EReal) := by
    unfold primalValue
    apply le_antisymm
    · apply sInf_le
      exact ⟨zstar, hStarFeas, congrArg (fun t : ℝ => (t : EReal)) hObjStarVal⟩
    · apply le_sInf
      rintro v ⟨z, hz, rfl⟩
      have hreal := hLmin (consensusBlockMap 0 z)
      have hobj := hObjConsensus z hz.2.2
      calc
        (f x : EReal) ≤ (lagrangian f g h (consensusBlockMap 0 z) lambda nu : EReal) :=
          EReal.coe_le_coe_iff.mpr hreal
        _ = (F z : EReal) := by rw [← hobj]
  have hDualResult :=
    slater_strong_duality Daux F gaux haux hDconv hFaux hgaux hAuxAffine hAuxSlater (f x) hAuxPrimal
  rcases hDualResult with ⟨_, hExists⟩
  rcases hExists with ⟨lambdaAux, hExists⟩
  rcases hExists with ⟨mu, hExists⟩
  rcases hExists with ⟨hDualAux, hExists⟩
  rcases hExists with ⟨hqAux, _⟩
  have hAuxLlower (z : Variable N) :
      f x ≤ lagrangian F gaux haux z lambdaAux mu := by
    have hE : (f x : EReal) ≤ (lagrangian F gaux haux z lambdaAux mu : EReal) := by
      rw [← hqAux]
      exact sInf_le (Set.mem_image_of_mem _ (Set.mem_univ z))
    exact EReal.coe_le_coe_iff.mp hE
  have hAuxLstar : lagrangian F gaux haux zstar lambdaAux mu = f x := by
    simp [lagrangian, gaux, haux, hObjStarVal, hAuxEqStar]
  let Qmu : Fin (m + 1) → Variable n → ℝ := fun i y =>
    splitComponent f g h lambda nu i y +
      ∑ k : Fin n, consensusCoefficient mu i k * y k
  have hAuxLagEncode (b : Fin (m + 1) → Variable n) :
      lagrangian F gaux haux (encodeConsensusBlocks b) lambdaAux mu =
        ∑ i : Fin (m + 1), Qmu i (b i) := by
    unfold lagrangian
    have hIneqZero : (∑ i : Fin 0, lambdaAux i * gaux i (encodeConsensusBlocks b)) = 0 := by
      simp
    rw [hIneqZero]
    simp only [add_zero]
    change splitObjective f g h lambda nu (encodeConsensusBlocks b) +
        ∑ q : Fin (m * n), mu q * consensusEquality q (encodeConsensusBlocks b) = _
    have hObjEncode : splitObjective f g h lambda nu (encodeConsensusBlocks b) =
        ∑ i : Fin (m + 1), splitComponent f g h lambda nu i (b i) := by
      simp [splitObjective, splitObjectiveTerm, consensusBlockMap_encode]
    rw [hObjEncode, consensusPenalty_encode]
    simp only [Qmu]
    rw [← Finset.sum_add_distrib]
  let hBaseBlocks : Fin (m + 1) → Variable n := fun _ => x
  have hBaseAuxEq : lagrangian F gaux haux (encodeConsensusBlocks hBaseBlocks) lambdaAux mu = f x := by
    simpa [zstar, hBaseBlocks] using hAuxLstar
  have hBaseSum : (∑ i : Fin (m + 1), Qmu i x) = f x := by
    rw [hAuxLagEncode hBaseBlocks] at hBaseAuxEq
    simpa [hBaseBlocks] using hBaseAuxEq
  have hQmin (i : Fin (m + 1)) (y : Variable n) : Qmu i x ≤ Qmu i y := by
    let b : Fin (m + 1) → Variable n := Function.update hBaseBlocks i y
    have hglobal := hAuxLlower (encodeConsensusBlocks b)
    rw [hAuxLagEncode b] at hglobal
    have hvarSum : (∑ j : Fin (m + 1), Qmu j (b j)) =
        (∑ j ∈ Finset.univ.erase i, Qmu j x) + Qmu i y := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [b, hBaseBlocks, Function.update_of_ne hji]
      · simp [b, hBaseBlocks, Function.update_self]
    have hbaseSum' : (∑ j : Fin (m + 1), Qmu j (hBaseBlocks j)) =
        (∑ j ∈ Finset.univ.erase i, Qmu j x) + Qmu i x := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    rw [hvarSum] at hglobal
    rw [hbaseSum'] at hBaseSum
    linarith
  refine ⟨mu, ?_⟩
  intro i
  change ∀ y, splitComponent f g h lambda nu i y ≥
    splitComponent f g h lambda nu i x +
      ∑ k : Fin n, (-consensusCoefficient mu i k) * (y k - x k)
  intro y
  have hmin := hQmin i y
  dsimp [Qmu] at hmin
  have hsum : ∑ k : Fin n, (-consensusCoefficient mu i k) * (y k - x k) =
      (∑ k : Fin n, consensusCoefficient mu i k * x k) -
        (∑ k : Fin n, consensusCoefficient mu i k * y k) := by
    calc
      _ = ∑ k : Fin n, (consensusCoefficient mu i k * x k -
          consensusCoefficient mu i k * y k) := by
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = _ := by rw [Finset.sum_sub_distrib]
  linarith

/-- Translate the split-summand supports into the textbook subgradient KKT
stationarity equation, including zero inequality multipliers. -/
private theorem split_supports_to_stationarity {n m r : ℕ}
    (f : Variable n → ℝ) (g : Fin m → Variable n → ℝ)
    (h : Fin r → Variable n → ℝ) (lambda : Fin m → ℝ) (nu : Fin r → ℝ)
    (hgconv : ∀ i, ConvexOn ℝ (Set.univ : Set (Variable n)) (g i))
    (hAffine : ∀ j, ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ, h j = fun z => A z + c)
    (hlambda : ∀ i, 0 ≤ lambda i) (x : Variable n)
    (hSupports : ∃ mu : Fin (m * n) → ℝ, ∀ i : Fin (m + 1),
      (fun k => -consensusCoefficient mu i k) ∈
        coordinateSubdifferential (splitComponent f g h lambda nu i) x) :
    ∃ uf : Variable n, uf ∈ coordinateSubdifferential f x ∧
      ∃ ug : Fin m → Variable n, (∀ i, ug i ∈ coordinateSubdifferential (g i) x) ∧
        ∀ k, uf k + (∑ i : Fin m, lambda i * ug i k) +
          (∑ j : Fin r, nu j * gradient (h j) x k) = 0 := by
  classical
  obtain ⟨mu, hSupports⟩ := hSupports
  let muVec : Fin m → Variable n := fun i k => mu (finProdFinEquiv (i, k))
  let muTotal : Variable n := fun k => ∑ i : Fin m, muVec i k
  let affinePart : Variable n → ℝ := fun y => ∑ j : Fin r, nu j * h j y
  let affineGrad : Variable n := fun k => ∑ j : Fin r, nu j * gradient (h j) x k
  have hFirst : muTotal ∈ coordinateSubdifferential
      (fun y => f y + affinePart y) x := by
    simpa [muTotal, muVec, consensusCoefficient, splitComponent, affinePart] using hSupports 0
  have hSecond (i : Fin m) : (fun k => -muVec i k) ∈
      coordinateSubdifferential (fun y => lambda i * g i y) x := by
    simpa [muVec, consensusCoefficient, splitComponent] using hSupports (Fin.succ i)
  have hAffineInc (y : Variable n) : affinePart y - affinePart x =
      ∑ k : Fin n, affineGrad k * (y k - x k) := by
    dsimp [affinePart, affineGrad]
    calc
      (∑ j : Fin r, nu j * h j y) - (∑ j : Fin r, nu j * h j x) =
          ∑ j : Fin r, (nu j * h j y - nu j * h j x) := by rw [Finset.sum_sub_distrib]
      _ = ∑ j : Fin r, nu j * (h j y - h j x) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = ∑ j : Fin r, nu j *
          (∑ k : Fin n, gradient (h j) x k * (y k - x k)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [affine_gradient_expansion (hAffine j) x y]
      _ = ∑ j : Fin r, ∑ k : Fin n,
          (nu j * gradient (h j) x k) * (y k - x k) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = ∑ k : Fin n, ∑ j : Fin r,
          (nu j * gradient (h j) x k) * (y k - x k) := by
        rw [Finset.sum_comm]
      _ = ∑ k : Fin n, affineGrad k * (y k - x k) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [← Finset.sum_mul]
  let uf : Variable n := fun k => muTotal k - affineGrad k
  have hFsupport : uf ∈ coordinateSubdifferential f x := by
    change ∀ y : Variable n, f y ≥ f x +
      ∑ k : Fin n, (muTotal k - affineGrad k) * (y k - x k)
    intro y
    have hFirstAt := hFirst y
    have hdot : (∑ k : Fin n, (muTotal k - affineGrad k) * (y k - x k)) =
        (∑ k : Fin n, muTotal k * (y k - x k)) - (affinePart y - affinePart x) := by
      calc
        _ = ∑ k : Fin n,
            (muTotal k * (y k - x k) - affineGrad k * (y k - x k)) := by
          apply Finset.sum_congr rfl
          intro k hk
          ring
        _ = (∑ k : Fin n, muTotal k * (y k - x k)) -
            (∑ k : Fin n, affineGrad k * (y k - x k)) := by
          rw [Finset.sum_sub_distrib]
        _ = _ := by rw [hAffineInc y]
    linarith [hFirstAt, hdot]
  have hExistsUi (i : Fin m) :
      ∃ u, u ∈ coordinateSubdifferential (g i) x ∧
        ∀ k, lambda i * u k = -muVec i k := by
    by_cases hzero : lambda i = 0
    · obtain ⟨u, hu⟩ := exists_subgradient_univ (g i) (hgconv i) x
      have hconst : (fun k => -muVec i k) ∈
          coordinateSubdifferential (fun _ : Variable n => 0) x := by
        simpa [hzero] using hSecond i
      have hvec : muVec i = 0 := by
        have hzeroVec := coordinate_subgradient_const_zero x (fun k => -muVec i k) hconst
        funext k
        have hk : -muVec i k = 0 := by simpa using congrFun hzeroVec k
        change muVec i k = 0
        linarith
      refine ⟨u, hu, ?_⟩
      intro k
      simp [hzero, hvec]
    · have hpos : 0 < lambda i := lt_of_le_of_ne (hlambda i) (Ne.symm hzero)
      let u : Variable n := fun k => (-muVec i k) / lambda i
      have hscale (k : Fin n) : lambda i * u k = -muVec i k := by
        dsimp [u]
        field_simp [ne_of_gt hpos]
      have hsum (y : Variable n) :
          (∑ k : Fin n, (-muVec i k) * (y k - x k)) =
            lambda i * (∑ k : Fin n, u k * (y k - x k)) := by
        calc
          _ = ∑ k : Fin n, (lambda i * u k) * (y k - x k) := by
            apply Finset.sum_congr rfl
            intro k hk
            rw [hscale k]
          _ = lambda i * (∑ k : Fin n, u k * (y k - x k)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            ring
      have hu : u ∈ coordinateSubdifferential (g i) x := by
        change ∀ y : Variable n, g i y ≥ g i x +
          ∑ k : Fin n, u k * (y k - x k)
        intro y
        have hraw := hSecond i y
        have hscaled : lambda i * (g i x +
            ∑ k : Fin n, u k * (y k - x k)) ≤ lambda i * g i y := by
          rw [mul_add, ← hsum y]
          linarith [hraw]
        exact (mul_le_mul_iff_of_pos_left hpos).mp hscaled
      exact ⟨u, hu, hscale⟩
  choose ug hug hscale using hExistsUi
  have hscaleSum (k : Fin n) :
      (∑ i : Fin m, lambda i * ug i k) = ∑ i : Fin m, -muVec i k := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hscale i k
  refine ⟨uf, hFsupport, ug, hug, ?_⟩
  intro k
  rw [hscaleSum k]
  simp [uf, affineGrad, muTotal, muVec, Finset.sum_neg_distrib]
  ring

/-- Nonsmooth KKT conditions under Slater for finite-valued convex functions
on the full coordinate space. Subdifferentials are expressed by the global
coordinate supporting inequalities in `coordinateSubdifferential`. -/
@[book_ref "oc-u3-prop-nonsmooth-kkt"]
theorem nonsmooth_kkt_under_slater {n m r : ℕ}
    (f : Variable n → ℝ) (g : Fin m → Variable n → ℝ)
    (h : Fin r → Variable n → ℝ)
    (hfconv : ConvexOn ℝ (Set.univ : Set (Variable n)) f)
    (hgconv : ∀ i, ConvexOn ℝ (Set.univ : Set (Variable n)) (g i))
    (hAffine : ∀ j, ∃ A : Variable n →ₗ[ℝ] ℝ, ∃ c : ℝ, h j = fun z => A z + c)
    (hSlater : SlaterCondition (fullDomain n) g h) (x : Variable n)
    (hx : Feasible (fullDomain n) g h x)
    (hopt : ∀ y, Feasible (fullDomain n) g h y → f x ≤ f y) :
    ∃ lambda : Fin m → ℝ, ∃ nu : Fin r → ℝ,
      DualFeasible lambda ∧ Feasible (fullDomain n) g h x ∧
      (∀ i, lambda i * g i x = 0) ∧
      ∃ uf : Variable n, uf ∈ coordinateSubdifferential f x ∧
        ∃ ug : Fin m → Variable n, (∀ i, ug i ∈ coordinateSubdifferential (g i) x) ∧
          ∀ k, uf k + (∑ i : Fin m, lambda i * ug i k) +
            (∑ j : Fin r, nu j * gradient (h j) x k) = 0 := by
  obtain ⟨lam, nu, hDual, hComp, hLmin⟩ :=
    slater_optimum_multiplier_data f g h hfconv hgconv hAffine hSlater x hx hopt
  have hSupports :=
    split_component_support f g h lam nu hfconv hgconv hAffine hDual x hx.2.2 hComp hLmin
  obtain ⟨uf, huf, ug, hug, hStationarity⟩ :=
    split_supports_to_stationarity f g h lam nu hgconv hAffine hDual x hSupports
  exact ⟨lam, nu, hDual, hx, hComp, uf, huf, ug, hug, hStationarity⟩

/-- Scalar quadratic Lagrangian for minimizing `(x-a)^2` subject to `x ≥ b`. -/
def scalarBoundLagrangian (a b x lambda : ℝ) : ℝ := (x - a) ^ 2 + lambda * (b - x)

/-- The dual function for the scalar lower-bound problem. -/
noncomputable def scalarBoundDualFunction (a b lambda : ℝ) : EReal :=
  sInf ((fun x => (scalarBoundLagrangian a b x lambda : EReal)) '' Set.univ)

/-- The primal value for the scalar lower-bound problem. -/
noncomputable def scalarBoundPrimalValue (a b : ℝ) : EReal :=
  sInf ((fun x : ℝ => (((x - a) ^ 2 : ℝ) : EReal)) '' {x : ℝ | b ≤ x})

/-- The dual value for the scalar lower-bound problem. -/
noncomputable def scalarBoundDualValue (a b : ℝ) : EReal :=
  sSup ((fun lambda => scalarBoundDualFunction a b lambda) '' {lambda | 0 ≤ lambda})

/-- Completing the square gives the exact scalar dual function. -/
private theorem scalar_bound_dual_function (a b lambda : ℝ) :
    scalarBoundDualFunction a b lambda = ((lambda * (b - a) - lambda ^ 2 / 4 : ℝ) : EReal) := by
  unfold scalarBoundDualFunction
  apply le_antisymm
  · apply sInf_le
    refine ⟨a + lambda / 2, Set.mem_univ _, ?_⟩
    apply congrArg (fun z : ℝ => (z : EReal))
    dsimp [scalarBoundLagrangian]
    ring
  · apply le_sInf
    rintro y ⟨x, hx, rfl⟩
    apply EReal.coe_le_coe_iff.mpr
    have hidentity : scalarBoundLagrangian a b x lambda =
        (x - a - lambda / 2) ^ 2 + lambda * (b - a) - lambda ^ 2 / 4 := by
      unfold scalarBoundLagrangian
      ring
    rw [hidentity]
    nlinarith [sq_nonneg (x - a - lambda / 2)]

/-- If `b > a`, the constrained scalar quadratic has optimum `(b-a)^2` at `x=b`. -/
private theorem scalar_bound_primal_value {a b : ℝ} (hab : a ≤ b) :
    scalarBoundPrimalValue a b = (((b - a) ^ 2 : ℝ) : EReal) := by
  unfold scalarBoundPrimalValue
  apply le_antisymm
  · apply sInf_le
    exact Set.mem_image_of_mem _ (by simp)
  · apply le_sInf
    rintro y ⟨x, hx, rfl⟩
    apply EReal.coe_le_coe_iff.mpr
    change b ≤ x at hx
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hxa : b - a ≤ x - a := by linarith [hx]
    have hdiff : 0 ≤ (x - a) - (b - a) := sub_nonneg.mpr hxa
    have hsum : 0 ≤ (x - a) + (b - a) := by linarith
    have hprod := mul_nonneg hdiff hsum
    nlinarith

/-- If `b > a`, the scalar dual supremum equals the primal value. -/
private theorem scalar_bound_dual_value {a b : ℝ} (hab : a < b) :
    scalarBoundDualValue a b = (((b - a) ^ 2 : ℝ) : EReal) := by
  unfold scalarBoundDualValue
  apply le_antisymm
  · apply sSup_le
    rintro y ⟨lambda, hLam, rfl⟩
    change scalarBoundDualFunction a b lambda ≤ (((b - a) ^ 2 : ℝ) : EReal)
    rw [scalar_bound_dual_function]
    apply EReal.coe_le_coe_iff.mpr
    nlinarith [sq_nonneg (lambda - 2 * (b - a))]
  · apply le_sSup
    refine ⟨2 * (b - a), ?_, ?_⟩
    · exact mul_nonneg (by norm_num) (le_of_lt (sub_pos.mpr hab))
    · change scalarBoundDualFunction a b (2 * (b - a)) = (((b - a) ^ 2 : ℝ) : EReal)
      rw [scalar_bound_dual_function]
      have hreal : 2 * (b - a) * (b - a) - (2 * (b - a)) ^ 2 / 4 = (b - a) ^ 2 := by ring
      exact congrArg (fun z : ℝ => (z : EReal)) hreal

/-- The perturbed scalar-budget value for minimizing `(x-2)^2` subject to `3-x ≤ u`. -/
noncomputable def scalarBudgetValue (u : ℝ) : EReal :=
  sInf ((fun x : ℝ => (((x - 2) ^ 2 : ℝ) : EReal)) '' {x : ℝ | 3 - x ≤ u})

private theorem scalar_budget_value_formula (u : ℝ) :
    scalarBudgetValue u = if u ≤ 1 then (((1 - u) ^ 2 : ℝ) : EReal) else (0 : EReal) := by
  by_cases hu : u ≤ 1
  · have hba : (2 : ℝ) ≤ 3 - u := by linarith
    have hval := scalar_bound_primal_value (a := 2) (b := 3 - u) hba
    have hset : {x : ℝ | 3 - x ≤ u} = {x : ℝ | 3 - u ≤ x} := by
      ext x
      simp
      constructor <;> intro hx <;> linarith
    unfold scalarBudgetValue
    rw [hset]
    split_ifs
    unfold scalarBoundPrimalValue at hval
    calc
      sInf ((fun x : ℝ => ((x - 2) ^ 2 : EReal)) '' {x : ℝ | 3 - u ≤ x}) =
          (((3 - u - 2) ^ 2 : ℝ) : EReal) := hval
      _ = (((1 - u) ^ 2 : ℝ) : EReal) := by
        exact congrArg (fun z : ℝ => (z : EReal)) (by ring)
  · have hu' : (1 : ℝ) ≤ u := le_of_lt (lt_of_not_ge hu)
    unfold scalarBudgetValue
    split_ifs
    apply le_antisymm
    · apply sInf_le
      refine ⟨(2 : ℝ), ?_, ?_⟩
      · change 3 - 2 ≤ u
        linarith [hu']
      · simp
    · apply le_sInf
      rintro y ⟨x, hx, rfl⟩
      exact EReal.coe_le_coe_iff.mpr (sq_nonneg (x - 2))

/-- The scalar sensitivity example has the stated piecewise value and supporting lower bound. -/
@[book_ref "oc-u3-ex-sensitivity"]
theorem scalar_budget_sensitivity_example :
    (∀ u, scalarBudgetValue u = if u ≤ 1 then (((1 - u) ^ 2 : ℝ) : EReal) else (0 : EReal)) ∧
    scalarBudgetValue 0 = (1 : EReal) ∧
    scalarBoundDualFunction 2 3 2 = (1 : EReal) ∧
    (∀ u, ((1 - 2 * u : ℝ) : EReal) ≤ scalarBudgetValue u) := by
  refine ⟨scalar_budget_value_formula, ?_, ?_, ?_⟩
  · have hv := scalar_budget_value_formula 0
    rw [hv]
    norm_num
  · have hq := scalar_bound_dual_function 2 3 2
    have hqr : (2 : ℝ) * (3 - 2) - 2 ^ 2 / 4 = 1 := by norm_num
    rw [hq, hqr]
    simp
  · intro u
    rw [scalar_budget_value_formula]
    by_cases hu : u ≤ 1
    · simp [hu]
      apply EReal.coe_le_coe_iff.mpr
      nlinarith [sq_nonneg u]
    · simp [hu]
      apply EReal.coe_le_coe_iff.mpr
      linarith [lt_of_not_ge hu]

/-- The scalar-bound exercise: exact dual function, matching optimum, and KKT multiplier. -/
@[book_ref "oc-u3-exer-scalar-dual"]
theorem scalar_bound_exercise {a b : ℝ} (hab : a < b) :
    (∀ lambda, scalarBoundDualFunction a b lambda =
      ((lambda * (b - a) - lambda ^ 2 / 4 : ℝ) : EReal)) ∧
    scalarBoundPrimalValue a b = (((b - a) ^ 2 : ℝ) : EReal) ∧
    scalarBoundDualValue a b = (((b - a) ^ 2 : ℝ) : EReal) ∧
    0 ≤ 2 * (b - a) ∧ 2 * (b - a) * (b - b) = 0 ∧
    2 * (b - a) - 2 * (b - a) = 0 := by
  refine ⟨fun lambda => scalar_bound_dual_function a b lambda,
    scalar_bound_primal_value (le_of_lt hab), scalar_bound_dual_value hab, ?_, ?_, ?_⟩
  · exact mul_nonneg (by norm_num) (le_of_lt (sub_pos.mpr hab))
  · ring
  · ring

/-- The worked one-dimensional certificate at `a=2`, `b=3`, including strict feasibility. -/
@[book_ref "oc-u3-ex-one-dimensional"]
theorem one_dimensional_certificate :
    scalarBoundPrimalValue 2 3 = (1 : EReal) ∧
    scalarBoundDualValue 2 3 = (1 : EReal) ∧
    scalarBoundDualFunction 2 3 2 = (1 : EReal) ∧
    0 ≤ (2 : ℝ) ∧ (2 : ℝ) * (3 - 2) - 2 = 0 ∧ (2 : ℝ) * (3 - 3) = 0 ∧ (3 : ℝ) - 4 < 0 := by
  have hab : (2 : ℝ) < 3 := by norm_num
  have hp := scalar_bound_primal_value (a := 2) (b := 3) (le_of_lt hab)
  have hd := scalar_bound_dual_value (a := 2) (b := 3) hab
  have hq := scalar_bound_dual_function 2 3 2
  have hpr : ((3 : ℝ) - 2) ^ 2 = 1 := by norm_num
  have hqr : (2 : ℝ) * (3 - 2) - 2 ^ 2 / 4 = 1 := by norm_num
  have hp' : scalarBoundPrimalValue 2 3 = (1 : EReal) := by
    rw [hp, hpr]
    simp
  have hd' : scalarBoundDualValue 2 3 = (1 : EReal) := by
    rw [hd, hpr]
    simp
  have hq' : scalarBoundDualFunction 2 3 2 = (1 : EReal) := by
    rw [hq, hqr]
    simp
  refine ⟨hp', ?_⟩
  refine ⟨hd', ?_⟩
  refine ⟨hq', ?_⟩
  refine ⟨by norm_num, ?_⟩
  refine ⟨by norm_num, ?_⟩
  refine ⟨by norm_num, ?_⟩
  norm_num

/-- A multiplier `λ=3` gives a lower bound exactly `1/4` below the optimum `4` for `x²`, `x≥2`. -/
@[book_ref "oc-u3-exer-bound"]
theorem scalar_dual_lower_bound_within_quarter :
    scalarBoundDualFunction 0 2 3 = (15 / 4 : EReal) ∧
    scalarBoundPrimalValue 0 2 = ((4 : ℝ) : EReal) ∧
    scalarBoundDualValue 0 2 = ((4 : ℝ) : EReal) ∧
    scalarBoundDualFunction 0 2 4 = (4 : EReal) ∧
    0 ≤ (3 : ℝ) ∧ 0 ≤ (4 : ℝ) ∧ (4 : ℝ) - 15 / 4 = (1 / 4 : ℝ) := by
  have hab : (0 : ℝ) < 2 := by norm_num
  have hq := scalar_bound_dual_function 0 2 3
  have hp := scalar_bound_primal_value (a := 0) (b := 2) (le_of_lt hab)
  have hd := scalar_bound_dual_value (a := 0) (b := 2) hab
  have hq4 := scalar_bound_dual_function 0 2 4
  have hqr : (3 : ℝ) * (2 - 0) - 3 ^ 2 / 4 = 15 / 4 := by norm_num
  have hqr4 : (4 : ℝ) * (2 - 0) - 4 ^ 2 / 4 = 4 := by norm_num
  have hpr : ((2 : ℝ) - 0) ^ 2 = 4 := by norm_num
  have hq' : scalarBoundDualFunction 0 2 3 = (15 / 4 : EReal) := by
    rw [hq, hqr]
    exact EReal.coe_div 15 4
  have hp' : scalarBoundPrimalValue 0 2 = (4 : EReal) := by
    rw [hp, hpr]
    rfl
  have hd' : scalarBoundDualValue 0 2 = (4 : EReal) := by
    rw [hd, hpr]
    rfl
  have hq4' : scalarBoundDualFunction 0 2 4 = (4 : EReal) := by
    rw [hq4, hqr4]
    rfl
  refine ⟨hq', ?_⟩
  refine ⟨hp', ?_⟩
  refine ⟨hd', ?_⟩
  refine ⟨hq4', ?_⟩
  refine ⟨by norm_num, ?_⟩
  refine ⟨by norm_num, by norm_num⟩

/-- Objective and feasible set in the two-dimensional KKT example. -/
def planeObjective (x : ℝ × ℝ) : ℝ := (x.1 - 2) ^ 2 + (x.2 - 2) ^ 2
def planeFeasible (x : ℝ × ℝ) : Prop := x.1 + x.2 ≤ 2 ∧ 0 ≤ x.1

/-- The stated point is optimal and has the active multiplier `2` and inactive multiplier `0`. -/
@[book_ref "oc-u3-ex-2d-kkt"]
theorem two_dimensional_kkt_example :
    planeFeasible ((1 : ℝ), (1 : ℝ)) ∧ planeObjective (1, 1) = 2 ∧
    (∀ x, planeFeasible x → 2 ≤ planeObjective x) ∧
    (0 ≤ (2 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧
      (2 : ℝ) * (1 - 2) + 2 = 0 ∧ (2 : ℝ) * (1 - 2) + 2 = 0 ∧
      (2 : ℝ) * ((1 + 1) - 2) = 0 ∧ (0 : ℝ) * (-1 : ℝ) = 0 ∧ (-1 : ℝ) < 0) := by
  refine ⟨by norm_num [planeFeasible], by norm_num [planeObjective], ?_, by norm_num⟩
  intro x hx
  rcases hx with ⟨hsum, hnonneg⟩
  unfold planeObjective
  nlinarith [sq_nonneg (x.1 - 1), sq_nonneg (x.2 - 1)]

/-- The scalar degenerate constraint has a unique optimum but no KKT multiplier. -/
@[book_ref "oc-u3-rem-cq"]
theorem failure_of_kkt_without_constraint_qualification :
    (∀ x : ℝ, x ^ 2 ≤ 0 ↔ x = 0) ∧
    ¬ ∃ lambda : ℝ, 0 ≤ lambda ∧
      deriv (fun x : ℝ => x) 0 + lambda * deriv (fun x : ℝ => x ^ 2) 0 = 0 := by
  constructor
  · intro x
    constructor
    · intro hx
      have hs := sq_nonneg x
      nlinarith
    · rintro rfl
      norm_num
  · intro h
    rcases h with ⟨lambda, hnonneg, hstationary⟩
    have hid : deriv (fun x : ℝ => x) 0 = 1 := by simp
    have hsquare : deriv (fun x : ℝ => x ^ 2) 0 = 0 := by
      simp
    rw [hid, hsquare, mul_zero, add_zero] at hstationary
    norm_num at hstationary

/-- Feasible tangent directions at the singleton constraint, by the sequential tangent criterion. -/
def DegenerateTangentDirection (d : ℝ) : Prop :=
  ∀ epsilon, 0 < epsilon → ∃ t, 0 < t ∧ t < epsilon ∧ (t * d) ^ 2 ≤ 0

/-- The degenerate example's feasible tangent cone is `{0}`, although no multiplier exists. -/
@[book_ref "oc-u3-exer-degenerate"]
theorem degenerate_constraint_exercise :
    (∀ x : ℝ, x ^ 2 ≤ 0 ↔ x = 0) ∧
    (∀ d, DegenerateTangentDirection d ↔ d = 0) ∧
    ¬ ∃ lambda : ℝ, 0 ≤ lambda ∧
      deriv (fun x : ℝ => x) 0 + lambda * deriv (fun x : ℝ => x ^ 2) 0 = 0 := by
  have hfailure := failure_of_kkt_without_constraint_qualification
  refine ⟨hfailure.1, ?_, hfailure.2⟩
  intro d
  constructor
  · intro hd
    by_contra hne
    obtain ⟨t, ht, hte, hfeas⟩ := hd 1 (by norm_num)
    have htd : t * d ≠ 0 := mul_ne_zero (ne_of_gt ht) hne
    have hpositive : 0 < (t * d) ^ 2 := sq_pos_of_ne_zero htd
    linarith
  · intro hd
    subst d
    intro epsilon hepsilon
    refine ⟨epsilon / 2, by linarith, by linarith, ?_⟩
    simp

/-- The two lower bounds have solution `x=1`; the first is active and the second inactive. -/
@[book_ref "oc-u3-exer-complementary"]
theorem complementary_slackness_example :
    (1 ≤ (1 : ℝ) ∧ -2 ≤ (1 : ℝ)) ∧
    (∀ x : ℝ, 1 ≤ x → -2 ≤ x → 1 ≤ x ^ 2) ∧
    ((1 : ℝ) ^ 2 = 1 ∧ 1 - 1 = 0 ∧ -2 - 1 < 0) ∧
    (0 ≤ (2 : ℝ) ∧ 0 ≤ (0 : ℝ) ∧ 2 - 2 - 0 = 0 ∧
      2 * (1 - 1) = 0 ∧ 0 * (-2 - 1) = 0) := by
  refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
  intro x hx1 hx2
  have hleft : 0 ≤ x - 1 := by linarith
  have hright : 0 ≤ x + 1 := by linarith
  have hprod := mul_nonneg hleft hright
  nlinarith

/-- The three linear inequality functions in the LICQ/MFCQ comparison. -/
def cqConstraint1 (x : ℝ × ℝ) : ℝ := -x.1
def cqConstraint2 (x : ℝ × ℝ) : ℝ := -x.2
def cqConstraint3 (x : ℝ × ℝ) : ℝ := -x.1 - x.2
def cqObjective (x : ℝ × ℝ) : ℝ := x.1 + x.2
def cqFeasible (x : ℝ × ℝ) : Prop :=
  cqConstraint1 x ≤ 0 ∧ cqConstraint2 x ≤ 0 ∧ cqConstraint3 x ≤ 0

/-- The coordinate gradient of a real function on the plane. -/
noncomputable def pairGradient (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (deriv (fun t : ℝ => f (t, x.2)) x.1, deriv (fun t : ℝ => f (x.1, t)) x.2)

/-- The example has dependent active gradients, an MFCQ direction, and a bounded segment of KKT multipliers. -/
@[book_ref "oc-u3-ex-licq-mfcq"]
theorem licq_mfcq_plane_example :
    cqFeasible (0, 0) ∧ cqObjective (0, 0) = 0 ∧
    (∀ x, cqFeasible x → 0 ≤ cqObjective x) ∧
    (cqConstraint1 (0, 0) = 0 ∧ cqConstraint2 (0, 0) = 0 ∧ cqConstraint3 (0, 0) = 0) ∧
    (pairGradient cqConstraint1 (0, 0) = (-1, 0) ∧
     pairGradient cqConstraint2 (0, 0) = (0, -1) ∧
     pairGradient cqConstraint3 (0, 0) = (-1, -1)) ∧
    (((1 : ℝ) * (-1) + 1 * 0 + (-1) * (-1) = 0) ∧
     (1 * 0 + 1 * (-1) + (-1) * (-1) = 0) ∧
     ((1 : ℝ), (1 : ℝ), (-1 : ℝ)) ≠ (0, 0, 0)) ∧
    (-1 : ℝ) < 0 ∧ (-1 : ℝ) < 0 ∧ (-2 : ℝ) < 0 ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
     0 ≤ 1 - t ∧ 0 ≤ 1 - t ∧ 0 ≤ t ∧
      1 - (1 - t) - t = 0 ∧ 1 - (1 - t) - t = 0) ∧
    ((1 : ℝ), (1 : ℝ), (0 : ℝ)) ≠ (0, 0, 1) := by
  refine ⟨by norm_num [cqFeasible, cqConstraint1, cqConstraint2, cqConstraint3],
    by norm_num [cqObjective], ?_, by norm_num [cqConstraint1, cqConstraint2, cqConstraint3], ?_⟩
  · intro x hx
    rcases hx with ⟨hx1, hx2, hx3⟩
    simp [cqConstraint1] at hx1
    simp [cqConstraint2] at hx2
    unfold cqObjective
    linarith
  simp [pairGradient, cqConstraint1, cqConstraint2, cqConstraint3]
  intro t ht0 ht1
  exact ⟨ht1, ht0⟩

end Optimization.DualityAndKkt

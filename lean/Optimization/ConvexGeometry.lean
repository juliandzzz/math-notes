module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace Optimization.ConvexGeometry

open Set Finset

universe u v

section ConvexSets

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- The value of the finite affine combination with the indicated points and weights. -/
@[book_ref "oc-u1-def-convex-set"]
def convexCombination (m : ℕ) (points : Fin m → E) (weights : Fin m → ℝ) : E :=
  ∑ i, weights i • points i

/-- The weights of a finite convex combination are nonnegative and sum to one. -/
@[book_ref "oc-u1-def-convex-set"]
def IsConvexWeights (m : ℕ) (weights : Fin m → ℝ) : Prop :=
  (∀ i, 0 ≤ weights i) ∧ ∑ i, weights i = 1

/-- Affine combinations use real weights summing to one, without a sign restriction. -/
@[book_ref "oc-u1-def-hull-cone"]
def IsAffineWeights (m : ℕ) (weights : Fin m → ℝ) : Prop := ∑ i, weights i = 1

/-- The value of a finite affine combination. -/
@[book_ref "oc-u1-def-hull-cone"]
def affineCombination (m : ℕ) (points : Fin m → E) (weights : Fin m → ℝ) : E :=
  ∑ i, weights i • points i

/-- A cone is closed under nonnegative scaling. -/
@[book_ref "oc-u1-def-hull-cone"]
def IsCone (K : Set E) : Prop := ∀ x ∈ K, ∀ a : ℝ, 0 ≤ a → a • x ∈ K

/-- A convex cone is closed under nonnegative linear combinations. -/
@[book_ref "oc-u1-def-hull-cone"]
def IsConvexCone (K : Set E) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a • x + b • y ∈ K

/-- The convex hull consists of finite convex mixtures of points of the set. -/
@[book_ref "oc-u1-def-hull-cone"]
theorem mem_convexHull_iff_finite_combination {S : Set E} {x : E} :
    x ∈ convexHull ℝ S ↔
      ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (z : ι → E),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ S) ∧ ∑ i, w i • z i = x :=
  mem_convexHull_iff_exists_fintype

/-- Convexity is exactly closure under every two-point convex combination. -/
@[book_ref "oc-u1-def-convex-set"]
theorem convex_iff_segment_combinations (C : Set E) :
    Convex ℝ C ↔ ∀ x ∈ C, ∀ y ∈ C, ∀ t : ℝ, t ∈ Set.Icc 0 1 → (1 - t) • x + t • y ∈ C := by
  constructor
  · intro h x hx y hy t ht
    have hleft : 0 ≤ 1 - t := by linarith [ht.2]
    have hsum : (1 - t) + t = 1 := by ring
    have hmem := (convex_iff_add_mem.mp h) hx hy hleft ht.1 hsum
    simpa using hmem
  · intro h
    apply (convex_iff_add_mem).2
    intro x hx y hy a b ha hb hab
    have hb1 : b ≤ 1 := by linarith
    have hmem := h x hx y hy b ⟨hb, hb1⟩
    have hba : 1 - b = a := by linarith
    simpa [hba] using hmem

/-- Intersections of arbitrary families of convex sets are convex. -/
@[book_ref "oc-u1-prop-set-operations"]
theorem convex_iInter {ι : Type v} (C : ι → Set E) (hC : ∀ i, Convex ℝ (C i)) :
    Convex ℝ (⋂ i, C i) := by
  apply (convex_iff_add_mem).2
  intro x hx y hy a b ha hb hab
  simp only [mem_iInter] at hx hy ⊢
  intro i
  exact hC i (hx i) (hy i) ha hb hab

/-- Affine preimages of convex sets are convex. -/
@[book_ref "oc-u1-prop-set-operations"]
theorem convex_affine_preimage {F : Type v} [AddCommGroup F] [Module ℝ F]
    (A : E →ᵃ[ℝ] F) {C : Set F} (hC : Convex ℝ C) : Convex ℝ (A ⁻¹' C) :=
  hC.affine_preimage A

/-- Affine images of convex sets are convex. -/
@[book_ref "oc-u1-exer-affine-image"]
theorem convex_affine_image {F : Type v} [AddCommGroup F] [Module ℝ F]
    (A : E →ᵃ[ℝ] F) {C : Set E} (hC : Convex ℝ C) : Convex ℝ (A '' C) :=
  Convex.affine_image A hC

/-- Two separated real points do not form a convex set. -/
@[book_ref "oc-u1-exer-affine-image"]
def twoPointSet : Set ℝ := {-1, 1}

@[book_ref "oc-u1-exer-affine-image"]
theorem twoPointSet_not_convex : ¬ Convex ℝ twoPointSet := by
  intro h
  have hm := (convex_iff_add_mem.mp h) (x := (-1 : ℝ)) (by simp [twoPointSet])
    (y := (1 : ℝ)) (by simp [twoPointSet]) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [twoPointSet] at hm

def collapsedAffineMap : ℝ →ᵃ[ℝ] ℝ := AffineMap.const ℝ ℝ 0

/-- A constant affine map sends the nonconvex two-point set to a convex singleton. -/
@[book_ref "oc-u1-exer-affine-image"]
theorem constant_affine_map_convexifies :
    ¬ Convex ℝ twoPointSet ∧ Convex ℝ (collapsedAffineMap '' twoPointSet) := by
  constructor
  · exact twoPointSet_not_convex
  · have himage : collapsedAffineMap '' twoPointSet = {0} := by
      ext y
      simp [collapsedAffineMap, twoPointSet, AffineMap.const_apply]
    rw [himage]
    exact convex_singleton 0

/-- The convex hull is convex. -/
@[book_ref "oc-u1-exer-convex-hull"]
theorem convex_convexHull (S : Set E) : Convex ℝ (convexHull ℝ S) := _root_.convex_convexHull (𝕜 := ℝ) (s := S)

/-- The convex hull lies in every convex set containing its generators. -/
@[book_ref "oc-u1-exer-convex-hull"]
theorem convexHull_subset_of_convex {S C : Set E} (hS : S ⊆ C) (hC : Convex ℝ C) :
    convexHull ℝ S ⊆ C := convexHull_min hS hC

/-- In a finite-dimensional real vector space, a hull point has a representation using at most
`finrank + 1` affinely independent generators. -/
@[book_ref "oc-u1-thm-caratheodory"]
theorem caratheodory_finite_dimensional [FiniteDimensional ℝ E] {S : Set E} {x : E}
    (hx : x ∈ convexHull ℝ S) :
    ∃ t : Finset E, (↑t : Set E) ⊆ S ∧ x ∈ convexHull ℝ (↑t : Set E) ∧
      t.card ≤ Module.finrank ℝ E + 1 := by
  rw [convexHull_eq_union] at hx
  simp only [exists_prop, Set.mem_iUnion] at hx
  obtain ⟨t, hts, hi, hxt⟩ := hx
  refine ⟨t, hts, hxt, ?_⟩
  have hdim : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → E))) ≤ Module.finrank ℝ E :=
    Submodule.finrank_le _
  have hcard := (AffineIndependent.card_le_finrank_succ hi).trans
    (Nat.add_le_add_right hdim 1)
  simpa using hcard

end ConvexSets

section SetExamples

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- A nonzero real linear functional defines a convex closed half-space. -/
@[book_ref "oc-u1-ex-sets"]
theorem nonzero_linear_halfspace_convex (L : E →ₗ[ℝ] ℝ) (_hL : L ≠ 0) (b : ℝ) :
    Convex ℝ {x | L x ≤ b} := by
  rw [convex_iff_add_mem]
  intro x hx y hy a c ha hc hac
  change L (a • x + c • y) ≤ b
  rw [L.map_add, L.map_smul, L.map_smul]
  simp only [smul_eq_mul]
  calc
    a * L x + c * L y ≤ a * b + c * b :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hc)
    _ = b := by rw [← add_mul, hac, one_mul]

/-- A hyperplane given by one affine equality is convex. -/
@[book_ref "oc-u1-ex-sets"]
theorem linear_level_set_convex (L : E →ₗ[ℝ] ℝ) (b : ℝ) :
    Convex ℝ {x | L x = b} := by
  simpa [Set.preimage] using convex_affine_preimage L.toAffineMap (convex_singleton b)

/-- The unit circle is not convex: its two opposite points have a midpoint off the circle. -/
@[book_ref "oc-u1-ex-sets"]
def unitCircle : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1}

@[book_ref "oc-u1-ex-sets"]
theorem unitCircle_not_convex : ¬ Convex ℝ unitCircle := by
  intro h
  have hm := (convex_iff_add_mem.mp h) (x := (1, 0)) (by norm_num [unitCircle])
    (y := (-1, 0)) (by norm_num [unitCircle]) (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [unitCircle] at hm

/-- The origin and the unit circle have no strict separating hyperplane. -/
@[book_ref "oc-u1-ex-separation-failure"]
theorem unitCircle_origin_no_strict_separator :
    ¬ ∃ v : ℝ × ℝ, ∃ c : ℝ, v ≠ (0, 0) ∧
      (∀ z ∈ unitCircle, v.1 * z.1 + v.2 * z.2 ≤ c) ∧ c < 0 := by
  rintro ⟨v, c, hv, hbound, hc⟩
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := by
      intro h
      apply hv
      exact Prod.ext h1 h
    rcases lt_trichotomy v.2 0 with hneg | heq | hpos
    · have hh := hbound (0, -1) (by norm_num [unitCircle])
      norm_num at hh
      linarith
    · exact h2 heq
    · have hh := hbound (0, 1) (by norm_num [unitCircle])
      norm_num at hh
      linarith
  · rcases lt_trichotomy v.1 0 with hneg | heq | hpos
    · have hh := hbound (-1, 0) (by norm_num [unitCircle])
      norm_num at hh
      linarith
    · exact h1 heq
    · have hh := hbound (1, 0) (by norm_num [unitCircle])
      norm_num at hh
      linarith

end SetExamples

section BallExample

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Euclidean norm balls are convex. -/
@[book_ref "oc-u1-ex-sets"]
theorem closedNormBall_convex (x : E) (r : ℝ) : Convex ℝ (Metric.closedBall x r) :=
  convex_closedBall x r

end BallExample

section ProjectionExample

/-- The Euclidean dot product in the textbook's two-dimensional coordinates. -/
@[book_ref "oc-u1-ex-projection"]
def dot2 (x y : ℝ × ℝ) : ℝ := x.1 * y.1 + x.2 * y.2

/-- Squared Euclidean distance in two-dimensional coordinates. -/
@[book_ref "oc-u1-ex-projection"]
def squaredDistance2 (x y : ℝ × ℝ) : ℝ := dot2 (x - y) (x - y)

def leftHalfspace2 : Set (ℝ × ℝ) := {z | z.1 ≤ 0}
def projectionExamplePoint : ℝ × ℝ := (2, 1)
def projectionExampleProjection : ℝ × ℝ := (0, 1)
def projectionExampleNormal : ℝ × ℝ := (2, 0)

/-- The projection and separating hyperplane data for the point `(2,1)` and left half-space. -/
@[book_ref "oc-u1-ex-projection"]
theorem projection_to_halfspace_example :
    projectionExampleNormal ≠ (0, 0) ∧ projectionExampleProjection ∈ leftHalfspace2 ∧
      (∀ z ∈ leftHalfspace2,
        squaredDistance2 projectionExamplePoint projectionExampleProjection ≤
          squaredDistance2 projectionExamplePoint z) ∧
      (∀ z ∈ leftHalfspace2, dot2 projectionExampleNormal z ≤
        dot2 projectionExampleNormal projectionExampleProjection) ∧
      dot2 projectionExampleNormal projectionExampleProjection = 0 ∧
        0 < 2 ∧ 2 < dot2 projectionExampleNormal projectionExamplePoint := by
  refine ⟨by norm_num [projectionExampleNormal], by simp [leftHalfspace2, projectionExampleProjection], ?_, ?_, ?_⟩
  · intro z hz
    change z.1 ≤ 0 at hz
    simp [squaredDistance2, dot2, projectionExamplePoint, projectionExampleProjection]
    nlinarith [sq_nonneg z.1, sq_nonneg (1 - z.2)]
  · intro z hz
    change z.1 ≤ 0 at hz
    simp [dot2, projectionExampleNormal, projectionExampleProjection]
    nlinarith
  · norm_num [dot2, projectionExampleNormal, projectionExampleProjection, projectionExamplePoint]

end ProjectionExample

section ProjectionTheorem

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Projection of an exterior point gives the exact strict separator determined by the
closest point. The minimizing point is unique. -/
@[book_ref "oc-u1-thm-separation"]
theorem projection_separates_closed_convex_set (C : Set E) (hCne : C.Nonempty)
    (hCclosed : IsClosed C) (hCconvex : Convex ℝ C) (p : E) (hp : p ∉ C) :
    ∃! y : E, y ∈ C ∧ ‖p - y‖ = ⨅ z : C, ‖p - z‖ ∧
      (p - y ≠ 0 ∧ (∀ z ∈ C, inner ℝ (p - y) z ≤ inner ℝ (p - y) y) ∧
        inner ℝ (p - y) y < (inner ℝ (p - y) y + inner ℝ (p - y) p) / 2 ∧
          (inner ℝ (p - y) y + inner ℝ (p - y) p) / 2 < inner ℝ (p - y) p) := by
  obtain ⟨y, hy, hmin⟩ :=
    exists_norm_eq_iInf_of_complete_convex hCne hCclosed.isComplete hCconvex p
  have hvar : ∀ z ∈ C, inner ℝ (p - y) (z - y) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hCconvex hy).1 hmin
  have hv : p - y ≠ 0 := by
    intro h
    have hpY : p = y := sub_eq_zero.mp h
    exact hp (hpY ▸ hy)
  have hle : ∀ z ∈ C, inner ℝ (p - y) z ≤ inner ℝ (p - y) y := by
    intro z hz
    have hzvar := hvar z hz
    rw [inner_sub_right] at hzvar
    linarith
  have hinner : inner ℝ (p - y) p = inner ℝ (p - y) y + inner ℝ (p - y) (p - y) := by
    have hpdecomp : p = y + (p - y) := by abel
    have harg : inner ℝ (p - y) p = inner ℝ (p - y) (y + (p - y)) :=
      congrArg (fun q : E => inner ℝ (p - y) q) hpdecomp
    rw [harg, inner_add_right]
  have hpos : 0 < inner ℝ (p - y) (p - y) := real_inner_self_pos.mpr hv
  have hleft : inner ℝ (p - y) y <
      (inner ℝ (p - y) y + inner ℝ (p - y) p) / 2 := by
    rw [hinner]
    nlinarith
  have hright : (inner ℝ (p - y) y + inner ℝ (p - y) p) / 2 <
      inner ℝ (p - y) p := by
    rw [hinner]
    nlinarith
  refine ⟨y, ⟨hy, hmin, hv, hle, hleft, hright⟩, ?_⟩
  intro z hz
  rcases hz with ⟨hzC, hzmin, -⟩
  have hzvar : ∀ w ∈ C, inner ℝ (p - z) (w - z) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero hCconvex hzC).1 hzmin
  have hfirst := hvar z hzC
  have hsecond := hzvar y hy
  let d : E := z - y
  have hfirst : inner ℝ ((p - y) - d) (-d) =
      -inner ℝ (p - y) d + ‖d‖ ^ 2 := by
    conv_lhs => rw [inner_sub_left, inner_neg_right]
    simp only [inner_neg_right, real_inner_self_eq_norm_sq]
    ring
  have hidentity : inner ℝ (p - z) (y - z) =
      - inner ℝ (p - y) (z - y) + ‖z - y‖ ^ 2 := by
    have hpz : p - z = (p - y) - d := by dsimp [d]; abel
    have hyz : y - z = -d := by dsimp [d]; abel
    rw [hpz, hyz]
    simpa [d] using hfirst
  have hnormsq : ‖z - y‖ ^ 2 ≤ inner ℝ (p - y) (z - y) := by
    rw [hidentity] at hsecond
    linarith
  have hzero : ‖z - y‖ = 0 := by
    nlinarith [norm_nonneg (z - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

end ProjectionTheorem

section HessianRemark

/-- The quartic examples have identical zero second derivatives at the origin but opposite
extremal behavior. -/
@[book_ref "oc-u1-rem-hessian"]
theorem quartic_hessian_is_inconclusive :
    (∀ x : ℝ, 0 ≤ x ^ 4) ∧ (∀ x : ℝ, x ≠ 0 → 0 < x ^ 4) ∧
      (∀ x : ℝ, -x ^ 4 ≤ 0) ∧ (∀ x : ℝ, x ≠ 0 → -x ^ 4 < 0) ∧
      deriv (fun x : ℝ => deriv (fun t : ℝ => t ^ 4) x) 0 = 0 ∧
        deriv (fun x : ℝ => deriv (fun t : ℝ => -(t ^ 4)) x) 0 = 0 := by
  have hderiv4 : ∀ x : ℝ, deriv (fun t : ℝ => t ^ 4) x = 4 * x ^ 3 := by
    intro x
    exact (hasDerivAt_pow 4 x).deriv
  have hderivNeg4 : ∀ x : ℝ, deriv (fun t : ℝ => -(t ^ 4)) x = -(4 * x ^ 3) := by
    intro x
    exact (hasDerivAt_pow 4 x).neg.deriv
  have hsecond4 : deriv (fun x : ℝ => deriv (fun t : ℝ => t ^ 4) x) 0 = 0 := by
    have heq : (fun x : ℝ => deriv (fun t : ℝ => t ^ 4) x) = fun x => 4 * x ^ 3 :=
      funext hderiv4
    rw [heq, deriv_const_mul_field (u := (4 : ℝ)), deriv_pow_field 3]
    norm_num
  have hsecondNeg4 : deriv (fun x : ℝ => deriv (fun t : ℝ => -(t ^ 4)) x) 0 = 0 := by
    have heq : (fun x : ℝ => deriv (fun t : ℝ => -(t ^ 4)) x) = fun x => -(4 * x ^ 3) :=
      funext hderivNeg4
    rw [heq]
    have hfun : (fun x : ℝ => -(4 * x ^ 3)) = fun x => (-4) * x ^ 3 := by
      funext x
      ring
    rw [hfun, deriv_const_mul_field (u := (-4 : ℝ)), deriv_pow_field 3]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, hsecond4, hsecondNeg4⟩
  · intro x; positivity
  · intro x hx
    have hne : x ^ 4 ≠ 0 := pow_ne_zero 4 hx
    exact lt_of_le_of_ne (by positivity) (Ne.symm hne)
  · intro x; exact neg_nonpos.mpr (by positivity)
  · intro x hx
    have hpos : 0 < x ^ 4 := by
      have hne : x ^ 4 ≠ 0 := pow_ne_zero 4 hx
      exact lt_of_le_of_ne (by positivity) (Ne.symm hne)
    linarith

end HessianRemark

section QuadraticForms

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

private theorem quadraticMap_combo_formula (Q : QuadraticForm ℝ E) (x y : E)
    (a b : ℝ) :
    Q (a • x + b • y) = a ^ 2 * Q x + b ^ 2 * Q y + (a * b) * QuadraticMap.polar Q x y := by
  rw [QuadraticMap.map_add (Q : E → ℝ), Q.map_smul, Q.map_smul,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right]
  simp only [smul_eq_mul]
  ring

private theorem quadraticMap_sub_formula (Q : QuadraticForm ℝ E) (x y : E) :
    Q (x - y) = Q x + Q y - QuadraticMap.polar Q x y := by
  simpa [QuadraticMap.map_neg, QuadraticMap.polar_neg_right, sub_eq_add_neg,
    add_comm, add_left_comm, add_assoc] using QuadraticMap.map_add (Q : E → ℝ) x (-y)

/-- A quadratic form is convex exactly when it is positive semidefinite. -/
@[book_ref "oc-u1-exer-quadratic-form"]
theorem quadratic_form_convex_iff_nonnegative (Q : QuadraticForm ℝ E) :
    ConvexOn ℝ Set.univ Q ↔ ∀ x, 0 ≤ Q x := by
  constructor
  · intro h x
    have hmid := h.2 (Set.mem_univ x) (Set.mem_univ (-x))
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1)
    have hmid' : Q 0 ≤ (1 / 2 : ℝ) * Q x + (1 / 2 : ℝ) * Q x := by
      simpa [smul_eq_mul, Q.map_zero, Q.map_neg] using hmid
    have hsum : (1 / 2 : ℝ) * Q x + (1 / 2 : ℝ) * Q x = Q x := by ring
    rw [hsum, Q.map_zero] at hmid'
    exact hmid'
  · intro h
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    have hdiff : a • Q x + b • Q y - Q (a • x + b • y) = a * b * Q (x - y) := by
      rw [quadraticMap_combo_formula Q x y a b, quadraticMap_sub_formula Q x y]
      have hb' : b = 1 - a := by linarith
      rw [hb']
      simp only [smul_eq_mul]
      ring
    have hnonneg : 0 ≤ a * b * Q (x - y) := mul_nonneg (mul_nonneg ha hb) (h (x - y))
    change Q (a • x + b • y) ≤ a • Q x + b • Q y
    simp only [smul_eq_mul] at hdiff ⊢
    nlinarith [hdiff, hnonneg]

/-- A positive-definite quadratic form has the unique minimizer zero. -/
@[book_ref "oc-u1-exer-quadratic-form"]
theorem positive_definite_quadratic_unique_minimizer (Q : QuadraticForm ℝ E)
    (hQ : Q.PosDef) : ∀ x, 0 ≤ Q x ∧ (Q x = 0 → x = 0) := by
  intro x
  constructor
  · exact hQ.nonneg x
  · intro hzero
    by_contra hx
    have hpos := hQ x hx
    linarith [hzero]

end QuadraticForms

section CaratheodorySharpness

/-- The three vertices of the standard triangle in `ℝ²`. -/
@[book_ref "oc-u1-ex-caratheodory"]
def sharpTriangleVertices : Set (ℝ × ℝ) := {(0, 0), (1, 0), (0, 1)}

@[book_ref "oc-u1-ex-caratheodory"]
noncomputable def sharpTriangleCentroid : ℝ × ℝ := (1 / 3, 1 / 3)

/-- The centroid is a convex combination with weight `1/3` on each vertex. -/
@[book_ref "oc-u1-ex-caratheodory"]
theorem sharpTriangle_centroid_three_point_mixture :
    0 ≤ (1 / 3 : ℝ) ∧ (1 / 3 : ℝ) + 1 / 3 + 1 / 3 = 1 ∧
      (1 / 3 : ℝ) • (0, 0) + (1 / 3 : ℝ) • (1, 0) + (1 / 3 : ℝ) • (0, 1) =
        sharpTriangleCentroid := by
  norm_num [sharpTriangleCentroid]

/-- No convex combination of two triangle vertices gives the centroid. -/
@[book_ref "oc-u1-ex-caratheodory"]
theorem sharpTriangle_centroid_not_two_point_mixture (x y : ℝ × ℝ)
    (hx : x ∈ sharpTriangleVertices) (hy : y ∈ sharpTriangleVertices)
    (a b : ℝ) (hab : a + b = 1) :
    sharpTriangleCentroid ≠ a • x + b • y := by
  simp only [sharpTriangleVertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
  all_goals
    subst x
    subst y
    intro heq
    have hfst := congrArg Prod.fst heq
    have hsnd := congrArg Prod.snd heq
    simp [sharpTriangleCentroid] at hfst hsnd
    try nlinarith

end CaratheodorySharpness

section FunctionConvexity

variable {E : Type u} [AddCommGroup E] [Module ℝ E]

/-- Convexity of a real-valued function on a convex domain. -/
@[book_ref "oc-u1-def-convex-function"]
def IsConvexFunction (C : Set E) (f : E → ℝ) : Prop := ConvexOn ℝ C f

/-- Strict convexity on a convex domain. -/
@[book_ref "oc-u1-def-convex-function"]
def IsStrictlyConvexFunction (C : Set E) (f : E → ℝ) : Prop := StrictConvexOn ℝ C f

/-- Concavity on a convex domain. -/
@[book_ref "oc-u1-def-convex-function"]
def IsConcaveFunction (C : Set E) (f : E → ℝ) : Prop := ConcaveOn ℝ C f

/-- The epigraph of a real-valued function over its specified domain. -/
@[book_ref "oc-u1-def-convex-function"]
def epigraph (C : Set E) (f : E → ℝ) : Set (E × ℝ) :=
  {p | p.1 ∈ C ∧ f p.1 ≤ p.2}

/-- A function is convex exactly when its epigraph is convex. -/
@[book_ref "oc-u1-prop-epigraph"]
theorem convex_iff_epigraph_convex (C : Set E) (f : E → ℝ) :
    IsConvexFunction C f ↔ Convex ℝ (epigraph C f) := by
  simpa [IsConvexFunction, epigraph] using
    (convexOn_iff_convex_epigraph (𝕜 := ℝ) (s := C) (f := f))

/-- Sublevel sets of a convex function are convex. -/
@[book_ref "oc-u1-prop-epigraph"]
theorem convex_sublevel_set {C : Set E} {f : E → ℝ} (hf : IsConvexFunction C f) (α : ℝ) :
    Convex ℝ {x ∈ C | f x ≤ α} := by
  exact hf.convex_le α

/-- Jensen's inequality for a finite convex mixture. -/
@[book_ref "oc-u1-prop-jensen"]
theorem finite_jensen {ι : Type v} (C : Set E) (f : E → ℝ) (t : Finset ι)
    (w : ι → ℝ) (p : ι → E) (hf : IsConvexFunction C f)
    (hw : ∀ i ∈ t, 0 ≤ w i) (hsum : ∑ i ∈ t, w i = 1)
    (hmem : ∀ i ∈ t, p i ∈ C) :
    f (∑ i ∈ t, w i • p i) ≤ ∑ i ∈ t, w i * f (p i) := by
  exact hf.map_sum_le hw hsum hmem

/-- Affine precomposition preserves convexity on the corresponding preimage domain. -/
@[book_ref "oc-u1-prop-func-operations"]
theorem convexOn_affine_precomposition {F : Type v} [AddCommGroup F] [Module ℝ F]
    (C : Set F) (f : F → ℝ) (A : E →ᵃ[ℝ] F) (hf : ConvexOn ℝ C f) :
    ConvexOn ℝ (A ⁻¹' C) (f ∘ A) := hf.comp_affineMap A

/-- A finite nonnegative weighted sum of convex functions is convex. -/
@[book_ref "oc-u1-prop-func-operations"]
theorem finite_nonnegative_weighted_sum_convex (C : Set E) (m : ℕ)
    (f : Fin (m + 1) → E → ℝ) (w : Fin (m + 1) → ℝ)
    (hf : ∀ i, ConvexOn ℝ C (f i)) (hw : ∀ i, 0 ≤ w i) :
    ConvexOn ℝ C (fun x => ∑ i, w i * f i x) := by
  refine ⟨(hf 0).1, ?_⟩
  intro x hx y hy a b ha hb hab
  change (∑ i, w i * f i (a • x + b • y)) ≤
    a * (∑ i, w i * f i x) + b * (∑ i, w i * f i y)
  calc
    (∑ i, w i * f i (a • x + b • y)) ≤
        ∑ i, w i * (a * f i x + b * f i y) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (by simpa [smul_eq_mul] using (hf i).2 hx hy ha hb hab) (hw i)
    _ = a * (∑ i, w i * f i x) + b * (∑ i, w i * f i y) := by
      calc
        _ = ∑ i, (a * (w i * f i x) + b * (w i * f i y)) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- A finite-valued pointwise supremum of convex functions is convex. -/
@[book_ref "oc-u1-prop-func-operations"]
theorem convexOn_pointwise_supremum {ι : Type v} [Nonempty ι] (C : Set E) (hC : Convex ℝ C)
    (g : ι → E → ℝ) (f : E → ℝ) (hg : ∀ i, ConvexOn ℝ C (g i))
    (hbdd : ∀ x ∈ C, BddAbove (Set.range fun i => g i x))
    (hsup : ∀ x ∈ C, f x = sSup (Set.range fun i => g i x)) : ConvexOn ℝ C f := by
  refine ⟨hC, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : a • x + b • y ∈ C := hC hx hy ha hb hab
  calc
    f (a • x + b • y) = sSup (Set.range fun i => g i (a • x + b • y)) := hsup _ hz
    _ ≤ a * sSup (Set.range fun i => g i x) + b * sSup (Set.range fun i => g i y) := by
      apply csSup_le
      rcases ‹Nonempty ι› with ⟨i⟩
      exact ⟨g i (a • x + b • y), ⟨i, rfl⟩⟩
      rintro r ⟨i, rfl⟩
      calc
        g i (a • x + b • y) ≤ a * g i x + b * g i y := by
          simpa [smul_eq_mul] using (hg i).2 hx hy ha hb hab
        _ ≤ a * sSup (Set.range fun j => g j x) + b * sSup (Set.range fun j => g j y) :=
          add_le_add
            (mul_le_mul_of_nonneg_left
              (le_csSup (hbdd x hx) ⟨i, rfl⟩) ha)
            (mul_le_mul_of_nonneg_left
              (le_csSup (hbdd y hy) ⟨i, rfl⟩) hb)
    _ = a • f x + b • f y := by rw [smul_eq_mul, smul_eq_mul, ← hsup _ hx, ← hsup _ hy]

end FunctionConvexity

section FirstOrderCharacterization

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A differentiable function on an open convex domain is convex exactly when every tangent
affine function is a global lower bound on that domain. -/
@[book_ref "oc-u1-thm-first-order"]
theorem convexOn_iff_firstOrder (C : Set E) (f : E → ℝ) (hCopen : IsOpen C)
    (hCconvex : Convex ℝ C) (hfd : DifferentiableOn ℝ f C) :
    ConvexOn ℝ C f ↔
      ∀ x ∈ C, ∀ y ∈ C, f y ≥ f x + inner ℝ (gradient f x) (y - x) := by
  constructor
  · intro hconv x hx y hy
    let γ : ℝ →ᴬ[ℝ] E := ContinuousAffineMap.lineMap x y
    let γa : ℝ →ᵃ[ℝ] E := γ.toAffineMap
    let φ : ℝ → ℝ := f ∘ γ
    have hsubset : Set.Icc (0 : ℝ) 1 ⊆ γa ⁻¹' C := by
      intro t ht
      change AffineMap.lineMap x y t ∈ C
      rw [AffineMap.lineMap_apply_module]
      exact hCconvex hx hy (by linarith [ht.2]) ht.1 (by linarith)
    have hφconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ := by
      refine ((hconv.comp_affineMap γa).subset hsubset (convex_Icc 0 1)).congr ?_
      intro t ht
      rfl
    have hfx : DifferentiableAt ℝ f x :=
      (hfd x hx).differentiableAt (hCopen.mem_nhds hx)
    have hγ : HasFDerivAt (γ : ℝ → E) γ.contLinear 0 := γ.hasFDerivAt (x := 0)
    have hγderiv : HasDerivAt (γ : ℝ → E) (γ.contLinear 1) 0 := hγ.hasDerivAt
    have hγlin : γ.contLinear 1 = y - x := by
      simp [γ, ContinuousAffineMap.contLinear, AffineMap.lineMap_linear]
    have hγderiv' : HasDerivAt (γ : ℝ → E) (y - x) 0 := by
      rw [← hγlin]
      exact hγderiv
    have hslope : fderiv ℝ f x (y - x) ≤ slope φ 0 1 :=
      hφconv.le_slope_of_hasDerivAt (x := 0) (y := 1) (by norm_num) (by norm_num)
        (by norm_num)
        (hfx.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγderiv' (by
          change x = AffineMap.lineMap (k := ℝ) x y 0
          simp))
    have hγ0 : γ 0 = x := by
      change AffineMap.lineMap (k := ℝ) x y 0 = x
      simp
    have hγ1 : γ 1 = y := by
      change AffineMap.lineMap (k := ℝ) x y 1 = y
      simp
    have hslope' : fderiv ℝ f x (y - x) ≤ f y - f x := by
      rw [slope_def_field] at hslope
      simp only [sub_zero, div_one] at hslope
      simpa [φ, hγ0, hγ1] using hslope
    have hfirst : inner ℝ (gradient f x) (y - x) ≤ f y - f x := by
      simpa [inner_gradient_left] using hslope'
    linarith
  · intro htangent
    refine ⟨hCconvex, ?_⟩
    intro x hx y hy a b ha hb hab
    let z : E := a • x + b • y
    have hz : z ∈ C := by
      exact hCconvex hx hy ha hb hab
    have hleft := htangent z hz x hx
    have hright := htangent z hz y hy
    have hvec : a • (x - z) + b • (y - z) = 0 := by
      calc
        a • (x - z) + b • (y - z) = (a • x + b • y) - (a • z + b • z) := by
          rw [smul_sub, smul_sub]
          abel
        _ = z - (a + b) • z := by
          rw [← add_smul]
        _ = 0 := by simp [hab, z]
    have hcancel :
        a * inner ℝ (gradient f z) (x - z) + b * inner ℝ (gradient f z) (y - z) = 0 := by
      calc
        _ = inner ℝ (gradient f z) (a • (x - z) + b • (y - z)) := by
          simp [inner_add_right, inner_smul_right]
        _ = 0 := by simp [hvec]
    calc
      f z = a * f z + b * f z := by rw [← add_mul, hab, one_mul]
      _ = a * (f z + inner ℝ (gradient f z) (x - z)) +
          b * (f z + inner ℝ (gradient f z) (y - z)) := by
        rw [mul_add, mul_add]
        linarith [hcancel]
      _ ≤ a * f x + b * f y := add_le_add
        (mul_le_mul_of_nonneg_left hleft ha) (mul_le_mul_of_nonneg_left hright hb)

end FirstOrderCharacterization

section SecondOrderCharacterization

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second derivative of a real-valued function in the same direction twice. -/
noncomputable def secondDirectionalDerivative (f : E → ℝ) (x d : E) : ℝ :=
  fderiv ℝ (fun z : E => fderiv ℝ f z d) x d

/-- On an open convex domain, convexity is equivalent to positive semidefiniteness of the
second derivative (the Hessian quadratic form). -/
@[book_ref "oc-u1-thm-second-order-convex"]
theorem convexOn_iff_secondDirectionalDerivative_nonneg (C : Set E) (f : E → ℝ)
    (hCopen : IsOpen C) (hCconvex : Convex ℝ C) (hf : ContDiffOn ℝ 2 f C) :
    ConvexOn ℝ C f ↔ ∀ x ∈ C, ∀ d, 0 ≤ secondDirectionalDerivative f x d := by
  have hfdOn : DifferentiableOn ℝ f C := hf.differentiableOn (by norm_num)
  have hfderivC1 : ContDiffOn ℝ 1 (fderiv ℝ f) C :=
    hf.fderiv_of_isOpen hCopen (by norm_num)
  constructor
  · intro hconv x hx d
    let γ : ℝ →ᴬ[ℝ] E := ContinuousAffineMap.lineMap x (x + d)
    let γa : ℝ →ᵃ[ℝ] E := γ.toAffineMap
    let S : Set ℝ := γa ⁻¹' C
    let φ : ℝ → ℝ := f ∘ γ
    let qf : E → ℝ := fun z => fderiv ℝ f z d
    let q : ℝ → ℝ := qf ∘ γ
    have hγ0 : γ 0 = x := by
      change AffineMap.lineMap (k := ℝ) x (x + d) 0 = x
      simp
    have hγlin : γ.contLinear 1 = d := by
      simp [γ, ContinuousAffineMap.contLinear, AffineMap.lineMap_linear]
    have hγderiv : ∀ t : ℝ, HasDerivAt (γ : ℝ → E) d t := by
      intro t
      have h := (γ.hasFDerivAt (x := t)).hasDerivAt
      simpa [hγlin] using h
    have hSopen : IsOpen S := by
      change IsOpen (γ ⁻¹' C)
      exact hCopen.preimage γ.continuous
    have hSconv : Convex ℝ S := by
      change Convex ℝ (γa ⁻¹' C)
      exact hCconvex.affine_preimage γa
    have h0 : (0 : ℝ) ∈ S := by
      change γ 0 ∈ C
      rw [hγ0]
      exact hx
    have hconvφ : ConvexOn ℝ S φ := hconv.comp_affineMap γa
    have hfdqC1 : ContDiffOn ℝ 1 qf C := by
      exact hfderivC1.clm_apply contDiffOn_const
    have hfdqOn : DifferentiableOn ℝ qf C := hfdqC1.differentiableOn (by norm_num)
    have hφAt : ∀ t ∈ S, HasDerivAt φ (q t) t := by
      intro t ht
      have htC : γ t ∈ C := by change γa t ∈ C at ht; exact ht
      have hft : DifferentiableAt ℝ f (γ t) :=
        (hfdOn (γ t) htC).differentiableAt (hCopen.mem_nhds htC)
      have h := hft.hasFDerivAt.comp_hasDerivAt t (hγderiv t)
      simpa [φ, q, qf] using h
    have hφWithin : ∀ t ∈ S, HasDerivWithinAt φ (q t) S t := by
      intro t ht
      exact (hφAt t ht).hasDerivWithinAt
    have hderivEq : S.EqOn (deriv φ) q := deriv_eqOn hSopen hφWithin
    have hmono : MonotoneOn (deriv φ) S :=
      hconvφ.monotoneOn_deriv (fun t ht => (hφAt t ht).differentiableAt)
    have hqAt : DifferentiableAt ℝ qf x :=
      (hfdqOn x hx).differentiableAt (hCopen.mem_nhds hx)
    have hqLine : HasDerivAt q (fderiv ℝ qf x d) 0 := by
      have h := hqAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hγderiv 0) (by rw [hγ0])
      simpa [q, qf] using h
    have hEq : deriv φ =ᶠ[nhds (0 : ℝ)] q := by
      filter_upwards [hSopen.mem_nhds h0] with t ht
      exact hderivEq ht
    have hsecond : HasDerivAt (deriv φ) (fderiv ℝ qf x d) 0 :=
      hqLine.congr_of_eventuallyEq hEq
    have hnonneg : 0 ≤ derivWithin (deriv φ) S 0 := hmono.derivWithin_nonneg
    rw [derivWithin_of_isOpen hSopen h0, hsecond.deriv] at hnonneg
    simpa [secondDirectionalDerivative, qf] using hnonneg
  · intro hpsd
    refine ⟨hCconvex, ?_⟩
    intro x hx y hy a b ha hb hab
    let d : E := y - x
    let γ : ℝ →ᴬ[ℝ] E := ContinuousAffineMap.lineMap x y
    let γa : ℝ →ᵃ[ℝ] E := γ.toAffineMap
    let I : Set ℝ := Set.Icc 0 1
    let φ : ℝ → ℝ := f ∘ γ
    let qf : E → ℝ := fun z => fderiv ℝ f z d
    let q : ℝ → ℝ := qf ∘ γ
    have hγ0 : γ 0 = x := by
      change AffineMap.lineMap (k := ℝ) x y 0 = x
      simp
    have hγ1 : γ 1 = y := by
      change AffineMap.lineMap (k := ℝ) x y 1 = y
      simp
    have hγlin : γ.contLinear 1 = d := by
      simp [d, γ, ContinuousAffineMap.contLinear, AffineMap.lineMap_linear]
    have hγderiv : ∀ t : ℝ, HasDerivAt (γ : ℝ → E) d t := by
      intro t
      have h := (γ.hasFDerivAt (x := t)).hasDerivAt
      simpa [hγlin] using h
    have hsubset : I ⊆ γa ⁻¹' C := by
      intro t ht
      change AffineMap.lineMap x y t ∈ C
      rw [AffineMap.lineMap_apply_module]
      exact hCconvex hx hy (by linarith [ht.2]) ht.1 (by linarith)
    have hfdOn : DifferentiableOn ℝ f C := hf.differentiableOn (by norm_num)
    have hfderivC1 : ContDiffOn ℝ 1 (fderiv ℝ f) C :=
      hf.fderiv_of_isOpen hCopen (by norm_num)
    have hfdqC1 : ContDiffOn ℝ 1 qf C := by
      exact hfderivC1.clm_apply contDiffOn_const
    have hfdqOn : DifferentiableOn ℝ qf C := hfdqC1.differentiableOn (by norm_num)
    have hφcont : ContinuousOn φ I := by
      exact hf.continuousOn.comp γ.continuous.continuousOn hsubset
    have hφWithin : ∀ t ∈ interior I, HasDerivWithinAt φ (q t) (interior I) t := by
      intro t ht
      have htC : γ t ∈ C := hsubset (interior_subset ht)
      have hft : DifferentiableAt ℝ f (γ t) :=
        (hfdOn (γ t) htC).differentiableAt (hCopen.mem_nhds htC)
      have h := hft.hasFDerivAt.comp_hasDerivAt t (hγderiv t)
      exact h.hasDerivWithinAt
    have hqWithin : ∀ t ∈ interior I,
        HasDerivWithinAt q (secondDirectionalDerivative f (γ t) d) (interior I) t := by
      intro t ht
      have htC : γ t ∈ C := hsubset (interior_subset ht)
      have hqt : DifferentiableAt ℝ qf (γ t) :=
        (hfdqOn (γ t) htC).differentiableAt (hCopen.mem_nhds htC)
      have h := hqt.hasFDerivAt.comp_hasDerivAt t (hγderiv t)
      simpa [q, qf, secondDirectionalDerivative] using h.hasDerivWithinAt
    have hsecondNonneg : ∀ t ∈ interior I,
        0 ≤ secondDirectionalDerivative f (γ t) d := by
      intro t ht
      have htC : γ t ∈ C := hsubset (interior_subset ht)
      exact hpsd (γ t) htC d
    have hφconv : ConvexOn ℝ I φ :=
      convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) hφcont hφWithin hqWithin
        hsecondNonneg
    have hab' : 1 - b = a := by linarith
    have hγb : γ b = a • x + b • y := by
      change AffineMap.lineMap x y b = a • x + b • y
      rw [AffineMap.lineMap_apply_module, hab']
    have hmix := hφconv.2 (show (0 : ℝ) ∈ I from by norm_num [I])
      (show (1 : ℝ) ∈ I from by norm_num [I]) ha hb hab
    have hmix' : φ b ≤ a • φ 0 + b • φ 1 := by
      simpa using hmix
    simpa [φ, hγ0, hγ1, hγb] using hmix'

end SecondOrderCharacterization



section Subgradients

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subgradient gives a global affine lower support at a point of the domain. -/
@[book_ref "oc-u1-def-subgradient"]
def subdifferential (C : Set E) (f : E → ℝ) (x : E) : Set E :={
  g | x ∈ C ∧ ∀ y ∈ C, f y ≥ f x + inner ℝ g (y - x)
}

/-- Subdifferential membership is exactly the global supporting inequality. -/
@[book_ref "oc-u1-prop-subgradient"]
theorem mem_subdifferential_iff (C : Set E) (f : E → ℝ) (x g : E) :
    g ∈ subdifferential C f x ↔ x ∈ C ∧ ∀ y ∈ C, f y ≥ f x + inner ℝ g (y - x) := Iff.rfl

/-- A point minimizes a convex function exactly when zero is a subgradient there. -/
@[book_ref "oc-u1-prop-subgradient"]
theorem zero_subgradient_iff_minimum {C : Set E} {f : E → ℝ} (_hf : IsConvexFunction C f)
    {x : E} (hx : x ∈ C) :
    (∀ y ∈ C, f x ≤ f y) ↔ (0 : E) ∈ subdifferential C f x := by
  simp [subdifferential, hx]

/-- At the kink of the absolute value, the subdifferential is the interval `[-1,1]`. -/
@[book_ref "oc-u1-ex-abs-subgrad"]
theorem abs_subdifferential_at_zero :
    subdifferential (Set.univ : Set ℝ) (fun x : ℝ => |x|) 0 = Set.Icc (-1) 1 := by
  ext g
  simp only [subdifferential, Set.mem_ofPred_eq, Set.mem_univ, true_and, true_implies,
    abs_zero, zero_add, sub_zero, Set.mem_Icc, RCLike.inner_apply]
  change (∀ y : ℝ, y * g ≤ |y|) ↔ (-1 : ℝ) ≤ g ∧ g ≤ 1
  constructor
  · intro hg
    have hpos : g ≤ 1 := by have h := hg 1; norm_num at h; linarith
    have hneg : -1 ≤ g := by have h := hg (-1); norm_num at h; linarith
    exact ⟨hneg, hpos⟩
  · rintro ⟨hlo, hhi⟩ y
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy]
      nlinarith [mul_le_mul_of_nonneg_right hhi hy]
    · rw [abs_of_nonpos hy]
      have hmul := mul_le_mul_of_nonpos_right hlo hy
      calc
        y * g = g * y := by ring
        _ ≤ (-1) * y := hmul
        _ = -y := by ring

/-- At a positive point the absolute value has the unique subgradient `1`. -/
@[book_ref "oc-u1-ex-abs-subgrad"]
theorem abs_subdifferential_of_pos {x : ℝ} (hx : 0 < x) :
    subdifferential (Set.univ : Set ℝ) (fun y : ℝ => |y|) x = {1} := by
  ext g
  simp only [subdifferential, Set.mem_ofPred_eq, Set.mem_univ, true_and, true_implies,
    Set.mem_singleton_iff]
  constructor
  · intro hg
    have h0 := hg 0
    have h2 := hg (2 * x)
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial] at h0 h2
    have h2pos : 0 < 2 * x := by positivity
    rw [abs_of_pos hx] at h0 h2
    rw [abs_of_pos h2pos] at h2
    simp only [abs_zero] at h0
    have hglo : 1 ≤ g := by
      have h0' : x * 1 ≤ x * g := by nlinarith [h0]
      exact (mul_le_mul_iff_of_pos_left hx).1 h0'
    have hghi : g ≤ 1 := by
      have h2' : x * g ≤ x * 1 := by nlinarith [h2]
      exact (mul_le_mul_iff_of_pos_left hx).1 h2'
    exact le_antisymm hghi hglo
  · rintro rfl y
    simpa [abs_of_pos hx, RCLike.inner_apply] using (le_abs_self y)

/-- At a negative point the absolute value has the unique subgradient `-1`. -/
@[book_ref "oc-u1-ex-abs-subgrad"]
theorem abs_subdifferential_of_neg {x : ℝ} (hx : x < 0) :
    subdifferential (Set.univ : Set ℝ) (fun y : ℝ => |y|) x = {-1} := by
  ext g
  simp only [subdifferential, Set.mem_ofPred_eq, Set.mem_univ, true_and, true_implies,
    Set.mem_singleton_iff]
  constructor
  · intro hg
    have h0 := hg 0
    have h2 := hg (2 * x)
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial] at h0 h2
    have h2neg : 2 * x < 0 := mul_neg_of_pos_of_neg (by norm_num) hx
    rw [abs_of_neg hx] at h0
    rw [abs_of_neg hx, abs_of_neg h2neg] at h2
    simp only [abs_zero] at h0
    have h0pos : 0 < -x := by linarith
    have hghi : g ≤ -1 := by
      have hmul : (-x) * g ≤ (-x) * (-1) := by nlinarith [h0]
      exact (mul_le_mul_iff_of_pos_left h0pos).1 hmul
    have hglo : -1 ≤ g := by
      have hmul : (-x) * (-1) ≤ (-x) * g := by nlinarith [h2]
      exact (mul_le_mul_iff_of_pos_left h0pos).1 hmul
    exact le_antisymm hghi hglo
  · rintro rfl y
    have hy : -y ≤ |y| := by simpa [abs_neg] using (le_abs_self (-y))
    rw [abs_of_neg hx]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    nlinarith [hy]

end Subgradients

section StrongConvexity

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The shifted function in the definition of strong convexity is convex. -/
@[book_ref "oc-u1-def-strong-convexity"]
def IsStronglyConvexFunction (C : Set E) (μ : ℝ) (f : E → ℝ) : Prop :=
  0 < μ ∧ ConvexOn ℝ C (fun x => f x - μ / 2 * ‖x‖ ^ 2)

/-- A strongly convex function has at most one minimizer. -/
@[book_ref "oc-u1-prop-strong-convexity"]
theorem stronglyConvex_unique_minimizer {C : Set E} {μ : ℝ} {f : E → ℝ}
    (hf : IsStronglyConvexFunction C μ f) {x y : E}
    (hx : x ∈ C) (hy : y ∈ C) (hminx : ∀ z ∈ C, f x ≤ f z)
    (hminy : ∀ z ∈ C, f y ≤ f z) : x = y := by
  have hstrong : StrongConvexOn C μ f := (strongConvexOn_iff_convex).2 hf.2
  have hstrict := hstrong.strictConvexOn hf.1
  by_contra hxy
  let m : E := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hm : m ∈ C := hstrict.1 hx hy (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1)
  have hlt := hstrict.2 hx hy hxy (by norm_num : 0 < (1 / 2 : ℝ))
    (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1)
  have heq : f x = f y := le_antisymm (hminx y hy) (hminy x hx)
  have hmidvalue : (1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • f y = f x := by
    rw [← heq]
    ring
  have hlt' : f m < f x := by
    calc
      f m < (1 / 2 : ℝ) • f x + (1 / 2 : ℝ) • f y := by simpa [m] using hlt
      _ = f x := hmidvalue
  exact (not_lt_of_ge (hminx m hm)) hlt'

end StrongConvexity

section SupportingGeometry

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A nonzero normal defines a hyperplane supporting a set at a boundary point. -/
@[book_ref "oc-u1-def-supporting-hyperplane"]
def SupportsAt (C : Set E) (x₀ v : E) : Prop :=
  v ≠ 0 ∧ ∀ x ∈ C, inner ℝ v x ≤ inner ℝ v x₀

/-- Every boundary point of a nonempty convex set in finite dimension admits a supporting hyperplane. -/
@[book_ref "oc-u1-thm-supporting-hyperplane"]
theorem exists_supporting_hyperplane_at_frontier [FiniteDimensional ℝ E]
    {C : Set E} {x₀ : E} (hCne : C.Nonempty) (hCconvex : Convex ℝ C)
    (hx₀ : x₀ ∈ frontier C) : ∃ v, SupportsAt C x₀ v := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  change x₀ ∈ closure C ∧ x₀ ∉ interior C at hx₀
  rcases hx₀ with ⟨hxclosure, hxnotinterior⟩
  by_cases hspan : affineSpan ℝ C = ⊤
  · have hCinterior : (interior C).Nonempty :=
      (Convex.interior_nonempty_iff_affineSpan_eq_top hCconvex).2 hspan
    obtain ⟨f, hfne, hsupport⟩ :
        ∃ f : StrongDual ℝ E, f ≠ 0 ∧ ∀ y ∈ C, f y ≤ f x₀ :=
      geometric_hahn_banach_of_nonempty_interior_point hCconvex hxnotinterior hCinterior
    let v : E := (InnerProductSpace.toDual ℝ E).symm f
    have hvne : v ≠ 0 := by
      intro hv
      apply hfne
      ext y
      have hfy : f y = 0 := by
        have h := InnerProductSpace.toDual_symm_apply (x := y) (y := f)
        simpa [v, hv] using h.symm
      exact hfy
    refine ⟨v, hvne, ?_⟩
    intro y hy
    simpa [v] using hsupport y hy
  · let A : AffineSubspace ℝ E := affineSpan ℝ C
    have hAclosed : IsClosed (A : Set E) := A.closed_of_finiteDimensional
    have hCsubsetA : C ⊆ (A : Set E) := subset_affineSpan ℝ C
    have hclosureA : closure C ⊆ (A : Set E) :=
      closure_minimal hCsubsetA hAclosed
    have hxA : x₀ ∈ A := hclosureA hxclosure
    have hAne : (A : Set E).Nonempty := by
      rcases hCne with ⟨c, hc⟩
      exact ⟨c, hCsubsetA hc⟩
    have hdirection_ne : A.direction ≠ ⊤ := by
      intro hdir
      apply hspan
      exact (A.direction_eq_top_iff_of_nonempty hAne).mp hdir
    have hdirection_lt : A.direction < ⊤ :=
      lt_top_iff_ne_top.mpr hdirection_ne
    obtain ⟨L, hLne, hLdir⟩ :
        ∃ L : E →ₗ[ℝ] ℝ, L ≠ 0 ∧ A.direction ≤ LinearMap.ker L :=
      Submodule.exists_le_ker_of_lt_top A.direction hdirection_lt
    let f : StrongDual ℝ E := ⟨L, L.continuous_of_finiteDimensional⟩
    let v : E := (InnerProductSpace.toDual ℝ E).symm f
    have hvne : v ≠ 0 := by
      intro hv
      apply hLne
      ext y
      have hfy : f y = 0 := by
        have h := InnerProductSpace.toDual_symm_apply (x := y) (y := f)
        simpa [v, hv] using h.symm
      change L y = 0
      simpa [f] using hfy
    refine ⟨v, hvne, ?_⟩
    intro y hy
    have hyA : y ∈ A := hCsubsetA hy
    have hdiff : y - x₀ ∈ A.direction := by
      simpa using A.vsub_mem_direction hyA hxA
    have hLdiff : L (y - x₀) = 0 := hLdir hdiff
    have hLvalues : L y = L x₀ := by
      have hmap := L.map_sub y x₀
      rw [hLdiff] at hmap
      exact sub_eq_zero.mp hmap.symm
    have hfvalues : f y = f x₀ := by
      change L y = L x₀
      exact hLvalues
    have hvalues : inner ℝ v y = inner ℝ v x₀ := by
      simpa [v] using hfvalues
    rw [hvalues]


end SupportingGeometry

section SupportingLineExercise

/-- Every point in the epigraph of `x ↦ x²` lies above its tangent line at `a`. -/
@[book_ref "oc-u1-exer-support-line"]
theorem parabola_epigraph_above_tangent (a x y : ℝ) (hy : x ^ 2 ≤ y) :
    2 * a * x - a ^ 2 ≤ y := by
  nlinarith [sq_nonneg (x - a)]

/-- The tangent line meets the parabola at the point `(a, a²)`. -/
@[book_ref "oc-u1-exer-support-line"]
theorem parabola_tangent_equality (a : ℝ) : 2 * a * a - a ^ 2 = a ^ 2 := by ring

end SupportingLineExercise

section SeparationCounterexamples

/-- An open interval and its endpoint cannot be strictly separated by a positive gap. -/
@[book_ref "oc-u1-ex-separation-failure" "oc-u1-exer-separation-limit"]
theorem openInterval_endpoint_no_strict_gap :
    ¬ ∃ v b : ℝ, v ≠ 0 ∧ (∀ z ∈ Set.Ioo 0 1, v * z ≤ b) ∧ b < v := by
  rintro ⟨v, b, hv, hbound, hgap⟩
  rcases lt_trichotomy v 0 with hvneg | rfl | hvpos
  · have h := hbound (1 / 2) (by norm_num)
    nlinarith
  · exact hv rfl
  · by_cases hb : b < 0
    · have h := hbound (1 / 2) (by norm_num)
      nlinarith
    · have hb0 : 0 ≤ b := le_of_not_gt hb
      let z : ℝ := (b / v + 1) / 2
      have hratio0 : 0 ≤ b / v := div_nonneg hb0 hvpos.le
      have hratio1 : b / v < 1 := (div_lt_one hvpos).2 hgap
      have hz : z ∈ Set.Ioo 0 1 := by
        constructor <;> dsimp [z] <;> linarith
      have h := hbound z hz
      have hvz : v * z = (b + v) / 2 := by
        dsimp [z]
        field_simp [ne_of_gt hvpos]
      rw [hvz] at h
      nlinarith

/-- The interval and endpoint are disjoint convex sets; the interval is not closed. -/
@[book_ref "oc-u1-ex-separation-failure" "oc-u1-exer-separation-limit"]
theorem openInterval_endpoint_witness :
    Convex ℝ (Set.Ioo (0 : ℝ) 1) ∧ Convex ℝ ({1} : Set ℝ) ∧
      Disjoint (Set.Ioo (0 : ℝ) 1) {1} ∧ ¬ IsClosed (Set.Ioo (0 : ℝ) 1) := by
  refine ⟨convex_Ioo 0 1, convex_singleton 1, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro x hx hxeq
    simp only [Set.mem_singleton_iff] at hxeq
    rw [hxeq] at hx
    norm_num at hx
  · rw [isClosed_Ioo_iff]
    norm_num

end SeparationCounterexamples

end Optimization.ConvexGeometry

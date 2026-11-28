module

public import Mathlib
public meta import WebMeta
public import DifferentialGeometry.DifferentialForms



@[expose] public section

namespace DifferentialGeometry.DeRhamCohomology

open DifferentialGeometry.DifferentialForms

/-!
The locally constant degree-zero forms and global de Rham constructions in this
chapter require a differential-form complex on arbitrary smooth manifolds. The
current Mathlib API defines `extDeriv` only for forms on normed spaces; see
`Mathlib/Analysis/Calculus/DifferentialForm/Basic.lean`. Accordingly this module
formalizes only chapter statements whose exact coordinate/algebraic content is
available without replacing manifold forms by an abstract proxy.
-/

/-- The restriction-difference map for the two-arc cover of the circle.
In the coordinates of the chapter, it sends `(a,b)` to `(a-b,a-b)`. -/
@[book_ref "dg-ex-mayer-vietoris-circle"]
def circleMVRestrictionDifference : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 - p.2, p.1 - p.2)
  map_add' p q := by
    ext <;> simp <;> ring
  map_smul' c p := by
    ext <;> simp <;> ring

/-- In the circle Mayer–Vietoris example, the kernel of the restriction-difference
map is the diagonal copy of `ℝ`. -/
@[book_ref "dg-ex-mayer-vietoris-circle"]
theorem circleMVRestrictionDifference_ker :
    LinearMap.ker circleMVRestrictionDifference = {p : ℝ × ℝ | p.1 = p.2} := by
  ext p
  simp [circleMVRestrictionDifference, sub_eq_zero]

/-- In the circle Mayer–Vietoris example, the image of the restriction-difference
map is the diagonal subspace of `ℝ × ℝ`. -/
@[book_ref "dg-ex-mayer-vietoris-circle"]
theorem circleMVRestrictionDifference_range :
    LinearMap.range circleMVRestrictionDifference = {p : ℝ × ℝ | p.1 = p.2} := by
  ext p
  constructor
  · rintro ⟨q, hq⟩
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    change q.1 - q.2 = p.1 at h1
    change q.1 - q.2 = p.2 at h2
    exact h1.symm.trans h2
  · intro hp
    change p.1 = p.2 at hp
    refine ⟨(p.1, 0), ?_⟩
    ext <;> simp [circleMVRestrictionDifference, hp]

/-- The displayed angular one-form has period `2π` on the unit circle,
expressed using its standard parametrization. -/
@[book_ref "dg-ex-h0-and-punctured"]
theorem polarAngleForm_unitCircle_period :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      polarAngleForm (circlePoint 1 t) (circleVelocity 1 t) = 2 * Real.pi := by
  have hR : (1 : ℝ) ≠ 0 := by norm_num
  calc
    ∫ t in (0 : ℝ)..(2 * Real.pi),
        polarAngleForm (circlePoint 1 t) (circleVelocity 1 t) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact polarAngleForm_on_circle 1 t hR
    _ = (2 * Real.pi - 0) * 1 := by rw [intervalIntegral.integral_const]; simp
    _ = 2 * Real.pi := by ring

end DifferentialGeometry.DeRhamCohomology

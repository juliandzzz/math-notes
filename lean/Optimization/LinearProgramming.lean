module

public import Mathlib
public import RealAnalysis.Differentiation
import Optimization.FinitelyGeneratedCones
public meta import WebMeta



@[expose]
public section

/-!
# Linear programming in standard form

Weak duality and complementary slackness give optimality certificates. Finite cone
separation supplies Farkas and strong duality; independent columns characterize
vertices, optimal bases, and the local shadow price of a right-hand side.
-/

namespace Optimization.LinearProgramming

/-- A feasible primal point and feasible dual multiplier satisfy weak duality
for the scalar LP `max c*x` subject to `a*x ≤ b`, `x ≥ 0`. -/
-- BEGIN: scalar_weak_duality
theorem scalar_lp_weak_duality {a b c x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h_primal : a * x ≤ b) (h_dual : c ≤ a * y) :
    c * x ≤ b * y := by
  calc
    c * x ≤ (a * y) * x := mul_le_mul_of_nonneg_right h_dual hx
    _ = (a * x) * y := by ring
    _ ≤ b * y := mul_le_mul_of_nonneg_right h_primal hy
-- END: scalar_weak_duality

end Optimization.LinearProgramming



@[expose] public section

namespace Optimization.LinearProgramming

open scoped BigOperators
open Optimization.FinitelyGeneratedCones

/-- Vectors with finitely many real coordinates. -/
abbrev Vec (n : ℕ) := Fin n → ℝ

/-- The dot product written as a finite coordinate sum. -/
def dot {n : ℕ} (x y : Vec n) : ℝ := ∑ i, x i * y i

/-- Matrix-vector multiplication, expanded in coordinates. -/
def matVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Vec n) : Vec m :=
  fun i => ∑ j, A i j * x j

/-- The coordinate formula for multiplication by the transpose of a matrix. -/
def transposeVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y : Vec m) : Vec n :=
  fun j => ∑ i, A i j * y i

/-- Coordinatewise nonnegativity. -/
def Nonnegative {n : ℕ} (x : Vec n) : Prop := ∀ i, 0 ≤ x i

/-- A set cut out by finitely many real linear inequalities and equalities. -/
@[book_ref "oc-u5-def-polyhedron"]
def IsPolyhedron {n : ℕ} (P : Set (Vec n)) : Prop :=
  ∃ (m k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m)
    (C : Matrix (Fin k) (Fin n) ℝ) (d : Vec k),
    P = {x | (∀ i, matVec A x i ≤ b i) ∧ (∀ j, matVec C x j = d j)}

/-- An extreme point: every strict two-point convex decomposition in the set is trivial. -/
@[book_ref "oc-u5-def-polyhedron"]
def IsVertex {n : ℕ} (P : Set (Vec n)) (x : Vec n) : Prop :=
  x ∈ P ∧ ∀ u v (θ : ℝ), u ∈ P → v ∈ P → 0 < θ → θ < 1 →
    x = θ • u + (1 - θ) • v → u = x ∧ v = x

/-- The empty face, whole polyhedron, or intersection with a supporting hyperplane. -/
@[book_ref "oc-u5-def-polyhedron"]
def IsFace {n : ℕ} (P F : Set (Vec n)) : Prop :=
  F = ∅ ∨ F = P ∨ ∃ (a : Vec n) (α : ℝ), (∃ i, a i ≠ 0) ∧
    (∀ x, x ∈ P → dot a x ≤ α) ∧ F = {x | x ∈ P ∧ dot a x = α}

/-- Full row rank, expressed as linear independence of the rows. -/
def FullRowRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ y : Vec m, (∀ j, transposeVec A y j = 0) → ∀ i, y i = 0

/-- Data for a standard-form LP, including the stated full-row-rank condition. -/
@[book_ref "oc-u5-def-bfs"]
structure StandardFormLP (m n : ℕ) where
  A : Matrix (Fin m) (Fin n) ℝ
  b : Vec m
  c : Vec n
  fullRowRank : FullRowRank A
  rows_le_columns : m ≤ n

/-- A selected list of `m` distinct columns forms a basis when its square matrix is nonsingular. -/
def BasisColumns {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (e : Fin m → Fin n) : Prop :=
  Function.Injective e ∧ ∀ z : Vec m,
    (∀ i, ∑ k, A k (e i) * z k = 0) → ∀ i, z i = 0

/-- A basic solution has zero nonbasic coordinates and satisfies the equality system. -/
@[book_ref "oc-u5-def-bfs"]
def IsBasicSolution {m n : ℕ} (lp : StandardFormLP m n) (x : Vec n)
    (e : Fin m → Fin n) : Prop :=
  BasisColumns lp.A e ∧ (∀ j, j ∉ Set.range e → x j = 0) ∧ matVec lp.A x = lp.b

/-- A basic feasible solution is a basic solution with nonnegative coordinates. -/
@[book_ref "oc-u5-def-bfs"]
def IsBasicFeasibleSolution {m n : ℕ} (lp : StandardFormLP m n) (x : Vec n)
    (e : Fin m → Fin n) : Prop := IsBasicSolution lp x e ∧ Nonnegative x

/-- A basic feasible solution is degenerate when a basic coordinate vanishes. -/
@[book_ref "oc-u5-def-bfs"]
def IsDegenerateBFS {m n : ℕ} (lp : StandardFormLP m n) (x : Vec n)
    (e : Fin m → Fin n) : Prop := IsBasicFeasibleSolution lp x e ∧ ∃ i, x (e i) = 0

/-- Coefficients defining the standard-form primal and its Lagrange dual. -/
@[book_ref "oc-u5-def-lp-dual"]
structure PrimalDualLP (m n : ℕ) where
  A : Matrix (Fin m) (Fin n) ℝ
  b : Vec m
  c : Vec n

@[book_ref "oc-u5-def-lp-dual"]
def primalFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) (x : Vec n) : Prop :=
  matVec A x = b ∧ Nonnegative x

@[book_ref "oc-u5-def-lp-dual"]
def dualFeasible {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : Vec n) (y : Vec m) : Prop :=
  ∀ j, transposeVec A y j ≤ c j

@[book_ref "oc-u5-def-lp-dual"]
def primalObjective {n : ℕ} (c x : Vec n) : ℝ := dot c x
@[book_ref "oc-u5-def-lp-dual"]
def dualObjective {m : ℕ} (b y : Vec m) : ℝ := dot b y

/-- LP weak duality, with equality exactly when every complementary-slackness product vanishes. -/
@[book_ref "oc-u5-thm-lp-weak-duality"]
theorem lpWeakDualityAndComplementarySlackness {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) (c : Vec n) (x : Vec n) (y : Vec m)
    (hₚ : primalFeasible A b x) (hdual : dualFeasible A c y) :
    dualObjective b y ≤ primalObjective c x ∧
      (dualObjective b y = primalObjective c x ↔
        ∀ j, x j * (c j - transposeVec A y j) = 0) := by
  have htranspose : dot (matVec A x) y = ∑ j, transposeVec A y j * x j := by
    unfold dot matVec transposeVec
    calc
      (∑ i, (∑ j, A i j * x j) * y i) = ∑ i, ∑ j, (A i j * x j) * y i := by
        simp_rw [Finset.sum_mul]
      _ = ∑ j, ∑ i, (A i j * x j) * y i := Finset.sum_comm
      _ = ∑ j, (∑ i, A i j * y i) * x j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have htranspose' : (∑ i, matVec A x i * y i) = ∑ j, transposeVec A y j * x j := by
    simpa [dot] using htranspose
  have hdiff : primalObjective c x - dualObjective b y =
      ∑ j, x j * (c j - transposeVec A y j) := by
    unfold primalObjective dualObjective dot
    rw [← hₚ.1, htranspose', ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  have hterm : ∀ j, 0 ≤ x j * (c j - transposeVec A y j) := by
    intro j
    exact mul_nonneg (hₚ.2 j) (sub_nonneg.mpr (hdual j))
  have hsum : 0 ≤ ∑ j, x j * (c j - transposeVec A y j) :=
    Finset.sum_nonneg fun j hj => hterm j
  constructor
  · linarith [hdiff, hsum]
  · constructor
    · intro heq j
      have hzero : ∑ k, x k * (c k - transposeVec A y k) = 0 := by linarith [hdiff, heq]
      have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ x k * (c k - transposeVec A y k) :=
        fun k hk => hterm k
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero j (Finset.mem_univ j)
    · intro hcs
      have hzero : ∑ j, x j * (c j - transposeVec A y j) = 0 :=
        Finset.sum_eq_zero fun j hj => hcs j
      linarith [hdiff]

/-- Complementary slackness makes both feasible points optimal. -/
@[book_ref "oc-u5-thm-lp-weak-duality"]
theorem complementarySlackness_certifiesOptimality {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) (c : Vec n) (x : Vec n) (y : Vec m)
    (hₚ : primalFeasible A b x) (hdual : dualFeasible A c y)
    (hcs : ∀ j, x j * (c j - transposeVec A y j) = 0) :
    (∀ x', primalFeasible A b x' → primalObjective c x ≤ primalObjective c x') ∧
      (∀ y', dualFeasible A c y' → dualObjective b y' ≤ dualObjective b y) := by
  have heq := (lpWeakDualityAndComplementarySlackness A b c x y hₚ hdual).2.mpr hcs
  constructor
  · intro x' hx'
    have hbound := (lpWeakDualityAndComplementarySlackness A b c x' y hx' hdual).1
    rw [← heq]
    exact hbound
  · intro y' hy'
    have hbound := (lpWeakDualityAndComplementarySlackness A b c x y' hₚ hy').1
    rw [heq]
    exact hbound
/-- The scalar expression of the Lagrangian for the equality-form primal. -/
def lagrangian {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) (c : Vec n)
    (x : Vec n) (y : Vec m) : ℝ := dot c x + dot y (fun i => b i - matVec A x i)



/-! ## Finite examples and certificates -/

def workedPrimalFeasible (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 4 ∧ x ≤ 2 ∧ y ≤ 3

def workedDualFeasible (u v w : ℝ) : Prop :=
  0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 3 ≤ u + v ∧ 2 ≤ u + w

/- The equal-value certificate checks every primal and dual slack in the worked example. -/
@[book_ref "oc-u5-ex-lp" "oc-u5-exer-slackness"]
theorem workedLP_certificate :
    workedPrimalFeasible 2 2 ∧ workedDualFeasible 2 1 0 ∧
      3 * 2 + 2 * 2 = 4 * 2 + 2 * 1 + 3 * 0 ∧
      (2 * (2 + 1 - 3) = 0 ∧ 2 * (2 + 0 - 2) = 0 ∧ 0 * (2 + 0 - 2) = 0) := by
  norm_num [workedPrimalFeasible, workedDualFeasible]

/- The primal certificate bounds the objective by the displayed value. -/
@[book_ref "oc-u5-ex-lp"]
theorem workedLP_primal_upper_bound :
    ∀ x y, workedPrimalFeasible x y → 3 * x + 2 * y ≤ 10 := by
  intro x y h
  rcases h with ⟨hx, hy, hxy, hx2, hy3⟩
  nlinarith

/- The dual certificate bounds every feasible dual objective below by the same value. -/
@[book_ref "oc-u5-ex-lp"]
theorem workedLP_dual_lower_bound :
    ∀ u v w, workedDualFeasible u v w → 10 ≤ 4 * u + 2 * v + 3 * w := by
  intro u v w h
  rcases h with ⟨hu, hv, hw, huv, huw⟩
  nlinarith

def simplexWalkFeasible (x : Vec 5) : Prop :=
  x 0 + x 1 + x 2 = 4 ∧ x 0 + x 3 = 2 ∧ x 1 + x 4 = 3 ∧ Nonnegative x

def simplexWalkCost (x : Vec 5) : ℝ := -3 * x 0 - 2 * x 1

def simplexCorner0 : Vec 5 := ![0, 0, 4, 2, 3]
def simplexCorner1 : Vec 5 := ![2, 0, 2, 0, 3]
def simplexCorner2 : Vec 5 := ![2, 2, 0, 0, 1]

/- The three corners in the stated simplex walk satisfy the equations and costs. -/
@[book_ref "oc-u5-ex-simplex-walk"]
theorem simplexWalk_corners_and_costs :
    simplexWalkFeasible simplexCorner0 ∧ simplexWalkFeasible simplexCorner1 ∧
      simplexWalkFeasible simplexCorner2 ∧ simplexWalkCost simplexCorner0 = 0 ∧
      simplexWalkCost simplexCorner1 = -6 ∧ simplexWalkCost simplexCorner2 = -10 := by
  norm_num [simplexWalkFeasible, simplexWalkCost, simplexCorner0, simplexCorner1, simplexCorner2, Nonnegative]
  repeat' constructor
  all_goals
    intro i
    fin_cases i <;> norm_num [simplexCorner0, simplexCorner1, simplexCorner2]

def simultaneousInfeasibilityPrimal (x₁ x₂ : ℝ) : Prop :=
  x₁ - x₂ = 1 ∧ x₁ - x₂ = 2 ∧ 0 ≤ x₁ ∧ 0 ≤ x₂

def simultaneousInfeasibilityDual (y₁ y₂ : ℝ) : Prop :=
  y₁ + y₂ ≤ -1 ∧ -(y₁ + y₂) ≤ -1

/- Both the contradictory primal equalities and dual inequalities are infeasible. -/
@[book_ref "oc-u5-ex-both-infeasible"]
theorem primal_and_dual_both_infeasible :
    (∀ x₁ x₂, ¬ simultaneousInfeasibilityPrimal x₁ x₂) ∧
      (∀ y₁ y₂, ¬ simultaneousInfeasibilityDual y₁ y₂) := by
  constructor
  · intro x₁ x₂ h
    rcases h with ⟨h₁, h₂, hx₁, hx₂⟩
    linarith
  · intro y₁ y₂ h
    rcases h with ⟨h₁, h₂⟩
    linarith

def gapPrimalFeasible (x : ℝ) : Prop := 0 ≤ x ∧ x ≤ 1
def gapDualFeasible (y : ℝ) : Prop := 0 ≤ y ∧ 1 ≤ y

/- A primal-dual feasible pair can have a strict objective gap. -/
@[book_ref "oc-u5-exer-gap"]
theorem primal_dual_gap_example :
    gapPrimalFeasible 0 ∧ gapDualFeasible 1 ∧ 0 < (1 : ℝ) - 0 ∧
      (∀ x y, gapPrimalFeasible x → gapDualFeasible y → x ≤ y) := by
  constructor
  · norm_num [gapPrimalFeasible]
  constructor
  · norm_num [gapDualFeasible]
  constructor
  · norm_num
  · intro x y hx hy
    exact le_trans hx.2 hy.2

/- The certificate uses multipliers 1 and 1 on `x₁+x₂≤1` and `-x₁-x₂≤-3`. -/
@[book_ref "oc-u5-exer-farkas"]
theorem exerciseFarkasCertificate :
    (∀ x₁ x₂, x₁ + x₂ ≤ 1 → 3 ≤ x₁ + x₂ → False) ∧
      (0 ≤ (1 : ℝ) ∧ 0 ≤ (1 : ℝ) ∧ (1 : ℝ) + (-1) = 0 ∧ (1 : ℝ) + (-3) < 0) := by
  constructor
  · intro x₁ x₂ h₁ h₂
    linarith
  · norm_num

def segmentFeasible (x : Vec 2) : Prop := x 0 + x 1 = 2 ∧ Nonnegative x
def segmentObjective (x : Vec 2) : ℝ := x 0 + 3 * x 1
def segmentPolyhedron : Set (Vec 2) := {x | segmentFeasible x}
def segmentEndpointLeft : Vec 2 := ![2, 0]
def segmentEndpointRight : Vec 2 := ![0, 2]
def segmentMidpoint : Vec 2 := ![1, 1]

/- Feasible endpoints, a strictly positive feasible point, and the minimum cost. -/
@[book_ref "oc-u5-exer-basis"]
theorem segmentExercise_certificate :
    segmentFeasible segmentEndpointLeft ∧ segmentFeasible segmentEndpointRight ∧
      segmentFeasible segmentMidpoint ∧ segmentObjective segmentEndpointLeft = 2 ∧
      segmentObjective segmentEndpointRight = 6 ∧ Nonnegative segmentMidpoint ∧
      (∀ x, segmentFeasible x → 2 ≤ segmentObjective x) := by
  constructor
  · constructor
    · norm_num [segmentEndpointLeft]
    · intro i; fin_cases i <;> norm_num [segmentEndpointLeft]
  constructor
  · constructor
    · norm_num [segmentEndpointRight]
    · intro i; fin_cases i <;> norm_num [segmentEndpointRight]
  constructor
  · constructor
    · norm_num [segmentMidpoint]
    · intro i; fin_cases i <;> norm_num [segmentMidpoint]
  constructor
  · norm_num [segmentObjective, segmentEndpointLeft]
  constructor
  · norm_num [segmentObjective, segmentEndpointRight]
  constructor
  · intro i; fin_cases i <;> norm_num [segmentMidpoint]
  · intro x hx
    rcases hx with ⟨heq, hnonneg⟩
    dsimp [segmentObjective]
    nlinarith [hnonneg 1]

def degenerateExampleFeasible (x : Vec 4) : Prop :=
  x 0 + x 1 + x 2 = 1 ∧ x 1 + x 3 = 0 ∧ Nonnegative x
def degenerateExamplePolyhedron : Set (Vec 4) := {x | degenerateExampleFeasible x}
def degenerateExamplePoint : Vec 4 := ![1, 0, 0, 0]

/- The displayed degenerate standard-form point is a geometric vertex. -/
@[book_ref "oc-u5-ex-bfs-degenerate"]
theorem degenerateExamplePoint_isVertex : IsVertex degenerateExamplePolyhedron degenerateExamplePoint := by
  constructor
  · change degenerateExampleFeasible degenerateExamplePoint
    constructor
    · norm_num [degenerateExamplePoint]
    constructor
    · norm_num [degenerateExamplePoint]
    · intro i; fin_cases i <;> norm_num [degenerateExamplePoint]
  · intro u v θ hu hv hθ hθ1 hcomb
    change degenerateExampleFeasible u at hu
    change degenerateExampleFeasible v at hv
    have hθ' : 0 < 1 - θ := by linarith
    have hc := congrFun hcomb (2 : Fin 4)
    simp [degenerateExamplePoint] at hc
    have hu2prod : 0 ≤ θ * u 2 := mul_nonneg (le_of_lt hθ) (hu.2.2 2)
    have hv2prod : 0 ≤ (1 - θ) * v 2 := mul_nonneg (le_of_lt hθ') (hv.2.2 2)
    have hu2zero : θ * u 2 = 0 := by nlinarith [hc, hu2prod, hv2prod]
    have hv2zero : (1 - θ) * v 2 = 0 := by nlinarith [hc, hu2prod, hv2prod]
    have hu2 : u 2 = 0 := (mul_eq_zero.mp hu2zero).resolve_left (ne_of_gt hθ)
    have hv2 : v 2 = 0 := (mul_eq_zero.mp hv2zero).resolve_left (ne_of_gt hθ')
    have hu1 : u 1 = 0 := by nlinarith [hu.2.1, hu.2.2 1, hu.2.2 3]
    have hu3 : u 3 = 0 := by nlinarith [hu.2.1, hu.2.2 1, hu.2.2 3]
    have hv1 : v 1 = 0 := by nlinarith [hv.2.1, hv.2.2 1, hv.2.2 3]
    have hv3 : v 3 = 0 := by nlinarith [hv.2.1, hv.2.2 1, hv.2.2 3]
    have hu0 : u 0 = 1 := by nlinarith [hu.1, hu1, hu2]
    have hv0 : v 0 = 1 := by nlinarith [hv.1, hv1, hv2]
    constructor
    · ext i; fin_cases i <;> simp [degenerateExamplePoint, hu0, hu1, hu2, hu3]
    · ext i; fin_cases i <;> simp [degenerateExamplePoint, hv0, hv1, hv2, hv3]
/-- Matrix-vector products are adjoint to the coordinate transpose under the dot product. -/
lemma dot_matVec_transposeVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : Vec n) (y : Vec m) :
    dot (matVec A x) y = dot (transposeVec A y) x := by
  unfold dot matVec transposeVec
  calc
    (∑ i, (∑ j, A i j * x j) * y i) = ∑ i, ∑ j, (A i j * x j) * y i := by
      simp_rw [Finset.sum_mul]
    _ = ∑ j, ∑ i, (A i j * x j) * y i := Finset.sum_comm
    _ = ∑ j, (∑ i, A i j * y i) * x j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- The Lagrangian separates into the unrestricted dual objective and coordinate slacks. -/
@[book_ref "oc-u5-exer-standard-dual"]
theorem lagrangian_separation {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m)
    (c x : Vec n) (y : Vec m) :
    lagrangian A b c x y = dualObjective b y +
      dot (fun j => c j - transposeVec A y j) x := by
  have htranspose := dot_matVec_transposeVec A x y
  have hlagrange : dot y (fun i => b i - matVec A x i) =
      dot b y - dot (matVec A x) y := by
    unfold dot
    calc
      (∑ i, y i * (b i - matVec A x i)) =
          ∑ i, (y i * b i - y i * matVec A x i) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = (∑ i, y i * b i) - (∑ i, y i * matVec A x i) := by
        rw [← Finset.sum_sub_distrib]
      _ = dot b y - dot (matVec A x) y := by
        unfold dot
        congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
  have hslack : dot (fun j => c j - transposeVec A y j) x =
      dot c x - dot (transposeVec A y) x := by
    unfold dot
    calc
      (∑ j, (c j - transposeVec A y j) * x j) =
          ∑ j, (c j * x j - transposeVec A y j * x j) := by
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = (∑ j, c j * x j) - (∑ j, transposeVec A y j * x j) := by
        rw [← Finset.sum_sub_distrib]
  unfold lagrangian
  rw [hlagrange, htranspose, hslack]
  unfold dualObjective
  ring

/-- The Lagrangian at zero equals the dual objective, so a feasible multiplier attains this bound. -/
@[book_ref "oc-u5-exer-standard-dual"]
theorem lagrangian_zero_value {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m)
    (c : Vec n) (y : Vec m) :
    lagrangian A b c (fun _ => 0) y = dualObjective b y := by
  simp [lagrangian, dualObjective, dot, matVec]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- The Lagrangian is bounded below by its value at zero exactly for dual-feasible multipliers. -/
@[book_ref "oc-u5-exer-standard-dual"]
theorem lagrangian_dual_feasibility_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Vec m) (c : Vec n) (y : Vec m) :
    (∀ x, Nonnegative x → dualObjective b y ≤ lagrangian A b c x y) ↔ dualFeasible A c y := by
  constructor
  · intro h j
    classical
    let e : Vec n := fun k => if k = j then 1 else 0
    have he : Nonnegative e := by
      intro k
      dsimp [e]
      split_ifs <;> norm_num
    have htest := h e he
    have heval : dot (fun k => c k - transposeVec A y k) e = c j - transposeVec A y j := by
      unfold dot
      simp [e]
    rw [lagrangian_separation, heval] at htest
    linarith
  · intro h x hx
    rw [lagrangian_separation]
    have hnonneg : 0 ≤ dot (fun j => c j - transposeVec A y j) x := by
      unfold dot
      apply Finset.sum_nonneg
      intro j hj
      exact mul_nonneg (sub_nonneg.mpr (h j)) (hx j)
    linarith
private def farkasGenerator {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Sum (Fin m) (Sum (Fin n) (Fin n)) → Vec m
  | .inl i => fun k => if k = i then 1 else 0
  | .inr (.inl j) => fun i => A i j
  | .inr (.inr j) => fun i => -A i j

private lemma farkasGenerator_sum_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (z : Sum (Fin m) (Sum (Fin n) (Fin n)) → ℝ) (i : Fin m) :
    (∑ k, z k • farkasGenerator A k) i =
      z (.inl i) + (∑ j, z (.inr (.inl j)) * A i j) - ∑ j, z (.inr (.inr j)) * A i j := by
  classical
  simp [farkasGenerator, Finset.sum_ite_eq]
  ring
private theorem farkasCone_mem_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) :
    b ∈ conicHull (farkasGenerator A) ↔ ∃ x : Vec n, ∀ i, matVec A x i ≤ b i := by
  classical
  change (∃ z : Sum (Fin m) (Sum (Fin n) (Fin n)) → ℝ, (∀ k, 0 ≤ z k) ∧
      ∑ k, z k • farkasGenerator A k = b) ↔ _
  constructor
  · rintro ⟨z, hz, hsum⟩
    let x : Vec n := fun j => z (.inr (.inl j)) - z (.inr (.inr j))
    refine ⟨x, ?_⟩
    intro i
    have hcoord := congrFun hsum i
    rw [farkasGenerator_sum_apply] at hcoord
    have hAx : matVec A x i =
        (∑ j, z (.inr (.inl j)) * A i j) - ∑ j, z (.inr (.inr j)) * A i j := by
      simp only [matVec, x]
      calc
        (∑ j, A i j * (z (.inr (.inl j)) - z (.inr (.inr j)))) =
            ∑ j, (A i j * z (.inr (.inl j)) - A i j * z (.inr (.inr j))) := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = (∑ j, A i j * z (.inr (.inl j))) - ∑ j, A i j * z (.inr (.inr j)) := by
          rw [Finset.sum_sub_distrib]
        _ = (∑ j, z (.inr (.inl j)) * A i j) - ∑ j, z (.inr (.inr j)) * A i j := by
          congr 1
          · apply Finset.sum_congr rfl
            intro j hj
            ring
          · apply Finset.sum_congr rfl
            intro j hj
            ring
    rw [hAx]
    linarith [hcoord, hz (.inl i)]
  · rintro ⟨x, hx⟩
    let z : Sum (Fin m) (Sum (Fin n) (Fin n)) → ℝ
      | .inl i => b i - matVec A x i
      | .inr (.inl j) => max (x j) 0
      | .inr (.inr j) => max (-x j) 0
    have hparts : ∀ j, max (x j) 0 - max (-x j) 0 = x j := by
      intro j
      by_cases hj : 0 ≤ x j
      · rw [max_eq_left hj, max_eq_right (by linarith)]
        ring
      · have hj' : x j < 0 := lt_of_not_ge hj
        rw [max_eq_right (le_of_lt hj'), max_eq_left (by linarith)]
        ring
    refine ⟨z, ?_, ?_⟩
    · intro k
      cases k with
      | inl i => dsimp [z]; exact sub_nonneg.mpr (hx i)
      | inr q => cases q with
        | inl j => dsimp [z]; exact le_max_right _ _
        | inr j => dsimp [z]; exact le_max_right _ _
    · ext i
      have hAx :
          (∑ j, z (.inr (.inl j)) * A i j) - ∑ j, z (.inr (.inr j)) * A i j = matVec A x i := by
        calc
          _ = ∑ j, (z (.inr (.inl j)) - z (.inr (.inr j))) * A i j := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro j hj
            ring
          _ = ∑ j, x j * A i j := by
            apply Finset.sum_congr rfl
            intro j hj
            simpa [z] using congrArg (fun t => t * A i j) (hparts j)
          _ = matVec A x i := by
            simp [matVec, mul_comm]
      rw [farkasGenerator_sum_apply, add_sub_assoc, hAx]
      simp [z]
private theorem exists_farkasCertificate_of_not_mem {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m)
    (hbnot : b ∉ conicHull (farkasGenerator A)) :
    ∃ y : Vec m, Nonnegative y ∧ (∀ j, transposeVec A y j = 0) ∧ dot y b < 0 := by
  classical
  obtain ⟨f, hf, hfb⟩ := exists_conicHull_separator (farkasGenerator A) hbnot
  let y : Vec m := fun i => f (farkasGenerator A (.inl i))
  have hy : Nonnegative y := by
    intro i
    have h := hf (.inl i)
    simpa [y] using h
  have hcolumn : ∀ j, f (fun i : Fin m => A i j) = transposeVec A y j := by
    intro j
    have hvec : (fun i : Fin m => A i j) = ∑ i, A i j • farkasGenerator A (.inl i) := by
      ext i
      simp [farkasGenerator, Finset.sum_ite_eq']
    rw [hvec, map_sum]
    simp [transposeVec, y, mul_comm]
  have hstation : ∀ j, transposeVec A y j = 0 := by
    intro j
    have hp := hf (.inr (.inl j))
    have hn := hf (.inr (.inr j))
    have hp' : 0 ≤ f (fun i : Fin m => A i j) := by simpa [farkasGenerator] using hp
    have hnegvec : (fun i : Fin m => -A i j) = -(fun i => A i j) := by ext i; rfl
    have hn' : 0 ≤ -f (fun i : Fin m => A i j) := by
      change 0 ≤ f (fun i : Fin m => -A i j) at hn
      rw [hnegvec, map_neg] at hn
      exact hn
    have hz : f (fun i : Fin m => A i j) = 0 := by linarith
    rw [hcolumn j] at hz
    exact hz
  have hbdecomp : b = ∑ i, b i • farkasGenerator A (.inl i) := by
    ext i
    simp [farkasGenerator, Finset.sum_ite_eq']
  have hf_b : f b = ∑ i, b i * y i := by
    calc
      f b = f (∑ i, b i • farkasGenerator A (.inl i)) := congrArg f hbdecomp
      _ = ∑ i, b i * f (farkasGenerator A (.inl i)) := by simp [map_sum]
      _ = ∑ i, b i * y i := rfl
  have hdot : dot y b = f b := by
    unfold dot
    calc
      (∑ i, y i * b i) = ∑ i, b i * y i := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = f b := hf_b.symm
  refine ⟨y, hy, hstation, ?_⟩
  rw [hdot]
  exact hfb
@[book_ref "oc-u5-thm-farkas"]
theorem farkasAlternative {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) :
    ((∃ x : Vec n, ∀ i, matVec A x i ≤ b i) ∧
      ¬ (∃ y : Vec m, Nonnegative y ∧ (∀ j, transposeVec A y j = 0) ∧ dot y b < 0)) ∨
    ((∃ y : Vec m, Nonnegative y ∧ (∀ j, transposeVec A y j = 0) ∧ dot y b < 0) ∧
      ¬ (∃ x : Vec n, ∀ i, matVec A x i ≤ b i)) := by
  classical
  let P : Prop := ∃ x : Vec n, ∀ i, matVec A x i ≤ b i
  let Q : Prop := ∃ y : Vec m, Nonnegative y ∧ (∀ j, transposeVec A y j = 0) ∧ dot y b < 0
  change (P ∧ ¬ Q) ∨ (Q ∧ ¬ P)
  have hQ : Q → ¬ P := by
    rintro ⟨y, hy, hyt, hyb⟩ ⟨x, hx⟩
    have htranspose : transposeVec A y = 0 := by
      ext j
      exact hyt j
    have hsym : dot y (matVec A x) = dot (matVec A x) y := by
      unfold dot
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hzero : dot y (matVec A x) = 0 := by
      rw [hsym, dot_matVec_transposeVec, htranspose]
      simp [dot]
    have hle : dot y (matVec A x) ≤ dot y b := by
      unfold dot
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hx i) (hy i)
    linarith
  have hnotP : ¬ P → Q := by
    intro hn
    have hbnot : b ∉ conicHull (farkasGenerator A) := by
      intro hmem
      exact hn ((farkasCone_mem_iff A b).mp hmem)
    exact exists_farkasCertificate_of_not_mem A b hbnot
  by_cases hp : P
  · left
    refine ⟨hp, ?_⟩
    intro hq
    exact hQ hq hp
  · exact Or.inr ⟨hnotP hp, hp⟩
private theorem exists_farkasCertificateOn_of_not_feasible {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (A : ι → Fin n → ℝ) (b : ι → ℝ)
    (hn : ¬ ∃ x : Vec n, ∀ i, (∑ j, A i j * x j) ≤ b i) :
    ∃ y : ι → ℝ, (∀ i, 0 ≤ y i) ∧
      (∀ j, ∑ i, A i j * y i = 0) ∧ ∑ i, y i * b i < 0 := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let A' : Matrix (Fin (Fintype.card ι)) (Fin n) ℝ := fun i j => A (e.symm i) j
  let b' : Vec (Fintype.card ι) := fun i => b (e.symm i)
  let Pfin : Prop := ∃ x : Vec n, ∀ i, matVec A' x i ≤ b' i
  have hpiff : (∃ x : Vec n, ∀ i, (∑ j, A i j * x j) ≤ b i) ↔ Pfin := by
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      intro i
      simpa [Pfin, matVec, A', b'] using hx (e.symm i)
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_⟩
      intro i
      simpa [Pfin, matVec, A', b'] using hx (e i)
  have hnfin : ¬ Pfin := by
    intro hp
    exact hn (hpiff.mpr hp)
  rcases farkasAlternative A' b' with ⟨hP, hnotQ⟩ | ⟨hQ, hnotP'⟩
  · exact False.elim (hnfin hP)
  · rcases hQ with ⟨y', hy', ⟨hty', hobj'⟩⟩
    let y : ι → ℝ := fun i => y' (e i)
    have hy : ∀ i, 0 ≤ y i := fun i => hy' (e i)
    have htrans : ∀ j, ∑ i, A i j * y i = 0 := by
      intro j
      have hsum : transposeVec A' y' j = ∑ i, A i j * y i := by
        unfold transposeVec
        simpa [A', y] using e.symm.sum_comp (fun i => A i j * y i)
      have h := hty' j
      rw [hsum] at h
      exact h
    have hdot : dot y' b' = ∑ i, y i * b i := by
      unfold dot
      simpa [b', y] using e.symm.sum_comp (fun i => y i * b i)
    rw [hdot] at hobj'
    exact ⟨y, hy, htrans, hobj'⟩

private lemma matVec_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x z : Vec n) :
    matVec A (fun j => x j + z j) = fun i => matVec A x i + matVec A z i := by
  ext i
  simp only [matVec]
  calc
    (∑ j, A i j * (x j + z j)) = ∑ j, (A i j * x j + A i j * z j) := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = (∑ j, A i j * x j) + ∑ j, A i j * z j := by rw [Finset.sum_add_distrib]

private lemma matVec_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℝ) (x : Vec n) :
    matVec A (fun j => r * x j) = fun i => r * matVec A x i := by
  ext i
  simp only [matVec]
  calc
    (∑ j, A i j * (r * x j)) = ∑ j, r * (A i j * x j) := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = r * ∑ j, A i j * x j := by rw [Finset.mul_sum]

private lemma matVec_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x z : Vec n) :
    matVec A (fun j => x j - z j) = fun i => matVec A x i - matVec A z i := by
  ext i
  simp only [matVec]
  calc
    (∑ j, A i j * (x j - z j)) = ∑ j, (A i j * x j - A i j * z j) := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = (∑ j, A i j * x j) - ∑ j, A i j * z j := by rw [Finset.sum_sub_distrib]

private lemma transposeVec_add {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (y z : Vec m) :
    transposeVec A (fun i => y i + z i) = fun j => transposeVec A y j + transposeVec A z j := by
  ext j
  simp only [transposeVec]
  calc
    (∑ i, A i j * (y i + z i)) = ∑ i, (A i j * y i + A i j * z i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = (∑ i, A i j * y i) + ∑ i, A i j * z i := by rw [Finset.sum_add_distrib]

private lemma transposeVec_smul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (r : ℝ) (y : Vec m) :
    transposeVec A (fun i => r * y i) = fun j => r * transposeVec A y j := by
  ext j
  simp only [transposeVec]
  calc
    (∑ i, A i j * (r * y i)) = ∑ i, r * (A i j * y i) := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = r * ∑ i, A i j * y i := by rw [Finset.mul_sum]

private lemma dot_add {n : ℕ} (c x z : Vec n) :
    dot c (fun j => x j + z j) = dot c x + dot c z := by
  unfold dot
  calc
    (∑ j, c j * (x j + z j)) = ∑ j, (c j * x j + c j * z j) := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = (∑ j, c j * x j) + ∑ j, c j * z j := by rw [Finset.sum_add_distrib]

private lemma dot_smul {n : ℕ} (c : Vec n) (r : ℝ) (x : Vec n) :
    dot c (fun j => r * x j) = r * dot c x := by
  unfold dot
  calc
    (∑ j, c j * (r * x j)) = ∑ j, r * (c j * x j) := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = r * ∑ j, c j * x j := by rw [Finset.mul_sum]

private lemma dot_sub {n : ℕ} (c x z : Vec n) :
    dot c (fun j => x j - z j) = dot c x - dot c z := by
  unfold dot
  calc
    (∑ j, c j * (x j - z j)) = ∑ j, (c j * x j - c j * z j) := by
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = (∑ j, c j * x j) - ∑ j, c j * z j := by rw [Finset.sum_sub_distrib]

private noncomputable def lpPositiveSupport {n : ℕ} (x : Vec n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => 0 < x j)

private theorem fullRowRank_span_columns {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : FullRowRank A) : Submodule.span ℝ (Set.range A.col) = ⊤ := by
  classical
  have hrows : LinearIndependent ℝ A.row := by
    rw [Fintype.linearIndependent_iff]
    intro y hy i
    have htrans : ∀ j, transposeVec A y j = 0 := by
      intro j
      have h := congrFun hy j
      simpa [transposeVec, Matrix.row, mul_comm] using h
    exact hA y htrans i
  have hrank : A.rank = Fintype.card (Fin m) := hrows.rank_matrix
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_cols, hrank]
  simp

private theorem noDirection_iff_positiveColumnsIndependent {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (x : Vec n) (hx : Nonnegative x) :
    (∀ d : Vec n, matVec A d = 0 → (∀ j, x j = 0 → d j = 0) → d = 0) ↔
      LinearIndepOn ℝ A.col (lpPositiveSupport x : Set (Fin n)) := by
  classical
  let J := lpPositiveSupport x
  constructor
  · intro hdir
    rw [linearIndepOn_finset_iff]
    intro d hrel i hi
    let d0 : Vec n := fun j => if j ∈ J then d j else 0
    have hAd : matVec A d0 = 0 := by
      ext k
      change (∑ j, A k j * d0 j) = 0
      have hrelk := congrFun hrel k
      have hsum : (∑ j, A k j * d0 j) = ∑ j ∈ J, d j * A k j := by
        simp [d0, mul_comm]
      rw [hsum]
      simpa [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hrelk
    have hsupport : ∀ j, x j = 0 → d0 j = 0 := by
      intro j hj
      simp [d0, J, lpPositiveSupport, hj]
    have hzero := hdir d0 hAd hsupport
    have hcoord : (if i ∈ J then d i else 0) = 0 := by
      simpa [d0] using congrFun hzero i
    rw [if_pos hi] at hcoord
    exact hcoord
  · intro hcols d hAd hsupport
    have hrel : (∑ j ∈ J, d j • A.col j) = 0 := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply]
      have hfull : (∑ j, d j * A k j) = 0 := by
        simpa [matVec, mul_comm] using congrFun hAd k
      calc
        (∑ j ∈ J, d j * A k j) = ∑ j, if 0 < x j then d j * A k j else 0 := by simp [J, lpPositiveSupport, Finset.sum_filter]
        _ = ∑ j, d j * A k j := by
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hpos : 0 < x j
          · simp [hpos]
          · have hxzero : x j = 0 := le_antisymm (le_of_not_gt hpos) (hx j)
            simp [hpos, hsupport j hxzero]
        _ = 0 := hfull
    have hcoeff := (linearIndepOn_finset_iff.mp hcols) d hrel
    ext j
    by_cases hxzero : x j = 0
    · exact hsupport j hxzero
    · have hpos : 0 < x j := lt_of_le_of_ne (hx j) (Ne.symm hxzero)
      exact hcoeff j (by simp [lpPositiveSupport, hpos])
private lemma exists_pos_abs_step_bound {n : ℕ} (x d : Vec n) (hx : Nonnegative x)
    (hsupport : ∀ j, x j = 0 → d j = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j, ε * |d j| ≤ x j := by
  classical
  cases n with
  | zero =>
      refine ⟨1, by norm_num, ?_⟩
      intro j
      exact Fin.elim0 j
  | succ n =>
      let ratio : Fin (n + 1) → ℝ := fun j => if hd : d j = 0 then 1 else x j / |d j|
      have hratio : ∀ j, 0 < ratio j := by
        intro j
        by_cases hd : d j = 0
        · simp [ratio, hd]
        · have hxne : x j ≠ 0 := fun hz => hd (hsupport j hz)
          have hxpos : 0 < x j := lt_of_le_of_ne (hx j) (Ne.symm hxne)
          simpa [ratio, hd] using div_pos hxpos (abs_pos.mpr hd)
      obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image Finset.univ ratio Finset.univ_nonempty
      let ε : ℝ := ratio j₀ / 2
      refine ⟨ε, ?_, ?_⟩
      · dsimp [ε]
        exact div_pos (hratio j₀) (by norm_num)
      · intro j
        by_cases hd : d j = 0
        · simp [hd, hx j]
        · have hratioj : ratio j = x j / |d j| := by simp [ratio, hd]
          have hr : ε ≤ ratio j := by
            dsimp [ε]
            have hminj := hmin j (Finset.mem_univ j)
            nlinarith [hratio j₀]
          rw [hratioj] at hr
          exact (le_div_iff₀ (abs_pos.mpr hd)).mp hr
private theorem isVertex_iff_noSupportedNullDirection {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) (x : Vec n)
    (hx : primalFeasible A b x) :
    IsVertex {z | primalFeasible A b z} x ↔
      ∀ d : Vec n, matVec A d = 0 → (∀ j, x j = 0 → d j = 0) → d = 0 := by
  constructor
  · intro hvertex d hAd hsupport
    by_contra hdn
    obtain ⟨ε, hε, hbound⟩ := exists_pos_abs_step_bound x d hx.2 hsupport
    let u : Vec n := fun j => x j + ε * d j
    let v : Vec n := fun j => x j - ε * d j
    have hu_nonneg : Nonnegative u := by
      intro j
      have habs : |ε * d j| ≤ x j := by
        simpa [abs_mul, abs_of_pos hε] using hbound j
      rcases abs_le.mp habs with ⟨hlo, hhi⟩
      dsimp [u]
      linarith
    have hv_nonneg : Nonnegative v := by
      intro j
      have habs : |ε * d j| ≤ x j := by
        simpa [abs_mul, abs_of_pos hε] using hbound j
      rcases abs_le.mp habs with ⟨hlo, hhi⟩
      dsimp [v]
      linarith
    have hu_eq : matVec A u = b := by
      simpa [u, matVec_add, matVec_smul, hx.1, hAd]
    have hv_eq : matVec A v = b := by
      simpa [v, matVec_sub, matVec_smul, hx.1, hAd]
    have hu : u ∈ {z | primalFeasible A b z} := ⟨hu_eq, hu_nonneg⟩
    have hv : v ∈ {z | primalFeasible A b z} := ⟨hv_eq, hv_nonneg⟩
    have hmid : x = (1 / 2 : ℝ) • u + (1 - (1 / 2 : ℝ)) • v := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v]
      ring
    have hθ : 0 < (1 / 2 : ℝ) := by norm_num
    have hθ1 : (1 / 2 : ℝ) < 1 := by norm_num
    rcases hvertex.2 u v (1 / 2 : ℝ) hu hv hθ hθ1 hmid with ⟨hu_x, hv_x⟩
    have hmul : ∀ j, ε * d j = 0 := by
      intro j
      have h := congrFun hu_x j
      dsimp [u] at h
      linarith
    have hd0 : d = 0 := by
      ext j
      exact (mul_eq_zero.mp (hmul j)).resolve_left (ne_of_gt hε)
    exact hdn hd0
  · intro hdir
    refine ⟨hx, ?_⟩
    intro u v θ hu hv hθ hθ1 hcomb
    change primalFeasible A b u at hu
    change primalFeasible A b v at hv
    have hθ' : 0 < 1 - θ := by linarith
    let d : Vec n := fun j => u j - v j
    have hAd : matVec A d = 0 := by
      dsimp [d]
      rw [matVec_sub, hu.1, hv.1]
      ext i
      simp
    have hsupport : ∀ j, x j = 0 → d j = 0 := by
      intro j hxj
      have hcoord : θ * u j + (1 - θ) * v j = 0 := by
        have h := congrFun hcomb j
        simpa [hxj, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h.symm
      have hu_nonneg : 0 ≤ θ * u j := mul_nonneg (le_of_lt hθ) (hu.2 j)
      have hv_nonneg : 0 ≤ (1 - θ) * v j := mul_nonneg (le_of_lt hθ') (hv.2 j)
      have hu0 : u j = 0 := by
        have hprod : θ * u j = 0 := by nlinarith [hcoord, hu_nonneg, hv_nonneg]
        exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hθ)
      have hv0 : v j = 0 := by
        have hprod : (1 - θ) * v j = 0 := by nlinarith [hcoord, hu_nonneg, hv_nonneg]
        exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hθ')
      simp [d, hu0, hv0]
    have hd0 := hdir d hAd hsupport
    have huv : u = v := by
      ext j
      exact sub_eq_zero.mp (by simpa [d] using congrFun hd0 j)
    have hux : u = x := by
      ext j
      have h := congrFun hcomb j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      rw [huv] at h
      calc
        u j = v j := congrFun huv j
        _ = θ * v j + (1 - θ) * v j := by ring
        _ = x j := h.symm
    exact ⟨hux, huv.symm.trans hux⟩
private theorem basisColumns_linearIndepOn {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (e : Fin m → Fin n)
    (hB : BasisColumns A e) : LinearIndepOn ℝ A.col (Set.range e) := by
  classical
  let M : Matrix (Fin m) (Fin m) ℝ := fun k i => A k (e i)
  have hker : ∀ z : Vec m, Matrix.mulVec M.transpose z = 0 → z = 0 := by
    intro z hz
    have hcoeff : ∀ i, ∑ k, A k (e i) * z k = 0 := by
      intro i
      have hi := congrFun hz i
      change (∑ k, M k i * z k) = 0 at hi
      simpa [M] using hi
    ext i
    exact hB.2 z hcoeff i
  have hinj : Function.Injective (Matrix.mulVec M.transpose) := by
    intro z w hzw
    have hzero : z - w = 0 := hker (z - w) (by simpa [Matrix.mulVec_sub, hzw])
    exact sub_eq_zero.mp hzero
  have hMtli : LinearIndependent ℝ M.transpose.col := by
    rw [← Matrix.mulVec_injective_iff]
    exact hinj
  have hMtns : M.transpose.Nonsingular := Matrix.Nonsingular.of_linearIndependent_col hMtli
  have hMli : LinearIndependent ℝ M.col := hMtns.transpose.linearIndependent_col
  have hcomp : LinearIndependent ℝ (fun i : Fin m => A.col (e i)) := by
    change LinearIndependent ℝ M.col
    exact hMli
  exact (linearIndepOn_range_iff hB.1 A.col).mpr hcomp

private theorem exists_basisColumns_covering {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : FullRowRank A)
    (S : Finset (Fin n)) (hS : LinearIndepOn ℝ A.col (S : Set (Fin n))) :
    ∃ e : Fin m → Fin n, BasisColumns A e ∧ ∀ j ∈ S, j ∈ Set.range e := by
  classical
  let I : Set (Fin n) := hS.extend (Set.subset_univ (S : Set (Fin n)))
  have hIind : LinearIndepOn ℝ A.col I := by
    exact hS.linearIndepOn_extend (Set.subset_univ (S : Set (Fin n)))
  have hSI : (S : Set (Fin n)) ⊆ I := by
    exact hS.subset_extend (Set.subset_univ (S : Set (Fin n)))
  have hIspan : Submodule.span ℝ (A.col '' I) = ⊤ := by
    calc
      Submodule.span ℝ (A.col '' I) = Submodule.span ℝ (A.col '' Set.univ) :=
        hS.span_image_extend_eq_span_image (Set.subset_univ (S : Set (Fin n)))
      _ = Submodule.span ℝ (Set.range A.col) := by simp
      _ = ⊤ := fullRowRank_span_columns A hA
  letI : Fintype I := (Set.toFinite I).fintype
  have hIli : LinearIndependent ℝ (fun i : I => A.col i) := by
    exact (linearIndepOn_range_iff Subtype.val_injective A.col).mp (by simpa using hIind)
  have himage : Set.range (fun i : I => A.col i) = A.col '' I := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.val, i.property, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, rfl⟩
  have hIspanRange : Submodule.span ℝ (Set.range (fun i : I => A.col i)) = ⊤ := by
    rw [himage]
    exact hIspan
  have hIcard : Fintype.card I = m := by
    calc
      Fintype.card I = Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i : I => A.col i))) :=
        (finrank_span_eq_card hIli).symm
      _ = Module.finrank ℝ (⊤ : Submodule ℝ (Vec m)) := by rw [hIspanRange]
      _ = m := by simp
  let eI : Fin m ≃ I := (Fintype.equivFinOfCardEq hIcard).symm
  let e : Fin m → Fin n := fun i => (eI i).val
  have heinj : Function.Injective e := by
    intro i k hik
    change (eI i).val = (eI k).val at hik
    exact eI.injective (Subtype.ext hik)
  have hrange : ∀ j ∈ S, j ∈ Set.range e := by
    intro j hj
    let jI : I := ⟨j, hSI hj⟩
    refine ⟨eI.symm jI, ?_⟩
    change (eI (eI.symm jI)).val = j
    simp [jI]
  have hMli : LinearIndependent ℝ (fun i : Fin m => A.col (e i)) := by
    have hcomp := hIli.comp eI eI.injective
    have hcomp := hIli.comp eI eI.injective
    change LinearIndependent ℝ (fun i : Fin m => A.col (e i)) at hcomp
    exact hcomp
  have hM : BasisColumns A e := by
    refine ⟨heinj, ?_⟩
    intro z hz i
    let M : Matrix (Fin m) (Fin m) ℝ := fun k i => A k (e i)
    have hcol : LinearIndependent ℝ M.col := by
      change LinearIndependent ℝ (fun i : Fin m => A.col (e i))
      exact hMli
    have hMt : M.transpose.Nonsingular := (Matrix.Nonsingular.of_linearIndependent_col hcol).transpose
    have hinj : Function.Injective (Matrix.mulVec M.transpose) := Matrix.mulVec_injective_iff.mpr hMt.linearIndependent_col
    have hzM : Matrix.mulVec M.transpose z = 0 := by
      ext k
      have hk := hz k
      change (∑ j, M j k * z j) = 0
      simpa [M] using hk
    have hz0 : z = 0 := hinj (by simpa [hzM])
    simpa using congrFun hz0 i
  exact ⟨e, hM, hrange⟩
/-- In a full-row-rank standard-form polyhedron, vertexhood is equivalent to the absence of a supported null direction, independence of the positive-support columns, and being a basic feasible solution. -/
@[book_ref "oc-u5-prop-vertex-bfs"]
theorem standardForm_vertex_iff_positiveSupportIndependent_iff_bfs {m n : ℕ}
    (lp : StandardFormLP m n) (x : Vec n) (hx : primalFeasible lp.A lp.b x) :
    (IsVertex {z | primalFeasible lp.A lp.b z} x ↔
      ∀ d : Vec n, matVec lp.A d = 0 → (∀ j, x j = 0 → d j = 0) → d = 0) ∧
    ((∀ d : Vec n, matVec lp.A d = 0 → (∀ j, x j = 0 → d j = 0) → d = 0) ↔
      LinearIndepOn ℝ lp.A.col ((Finset.univ.filter (fun j => 0 < x j) : Finset (Fin n)) : Set (Fin n))) ∧
    (LinearIndepOn ℝ lp.A.col ((Finset.univ.filter (fun j => 0 < x j) : Finset (Fin n)) : Set (Fin n)) ↔
      ∃ e : Fin m → Fin n, IsBasicFeasibleSolution lp x e) := by
  refine ⟨isVertex_iff_noSupportedNullDirection lp.A lp.b x hx, ?_⟩
  constructor
  · simpa [lpPositiveSupport] using noDirection_iff_positiveColumnsIndependent lp.A x hx.2
  · constructor
    · intro hcols
      obtain ⟨e, hBasis, hsupport⟩ :=
        exists_basisColumns_covering lp.A lp.fullRowRank (Finset.univ.filter (fun j => 0 < x j))
          (by simpa [lpPositiveSupport] using hcols)
      have hzero : ∀ j, j ∉ Set.range e → x j = 0 := by
        intro j hj
        by_contra hxne
        have hxpos : 0 < x j := lt_of_le_of_ne (hx.2 j) (Ne.symm hxne)
        have hjpos : j ∈ (Finset.univ.filter (fun j => 0 < x j) : Finset (Fin n)) := by simp [hxpos]
        exact hj (hsupport j hjpos)
      exact ⟨e, ⟨hBasis, hzero, hx.1⟩, hx.2⟩
    · rintro ⟨e, hBFS⟩
      have hcolumns : LinearIndepOn ℝ lp.A.col (Set.range e) :=
        basisColumns_linearIndepOn lp.A e hBFS.1.1
      have hsupport : ((Finset.univ.filter (fun j => 0 < x j) : Finset (Fin n)) : Set (Fin n)) ⊆ Set.range e := by
        intro j hj
        have hxpos : 0 < x j := by simpa using hj
        by_contra hnot
        have hxzero := hBFS.1.2.1 j hnot
        linarith
      exact hcolumns.mono hsupport
private theorem exists_optimal_with_smaller_positiveSupport_aux {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) (c x : Vec n)
    (hx : primalFeasible A b x)
    (hopt : ∀ y, primalFeasible A b y → dot c x ≤ dot c y)
    (d : Vec n) (hAd : matVec A d = 0) (hsupport : ∀ j, x j = 0 → d j = 0)
    (hcost : dot c d ≤ 0) (hnegative : ∃ j, d j < 0) :
    ∃ y : Vec n, primalFeasible A b y ∧ dot c y = dot c x ∧
      (lpPositiveSupport y).card < (lpPositiveSupport x).card := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter (fun j => d j < 0)
  have hSne : S.Nonempty := by
    rcases hnegative with ⟨j, hj⟩
    exact ⟨j, by simp [S, hj]⟩
  let ratio : Fin n → ℝ := fun j => x j / (-d j)
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_min_image S ratio hSne
  have hdneg₀ : d j₀ < 0 := (Finset.mem_filter.mp hj₀).2
  have hxne₀ : x j₀ ≠ 0 := by
    intro hxzero
    have hdzero := hsupport j₀ hxzero
    linarith
  have hxpos₀ : 0 < x j₀ := lt_of_le_of_ne (hx.2 j₀) (Ne.symm hxne₀)
  let t : ℝ := ratio j₀
  have htpos : 0 < t := by
    dsimp [t, ratio]
    exact div_pos hxpos₀ (neg_pos.mpr hdneg₀)
  let y : Vec n := fun j => x j + t * d j
  have hy_nonneg : Nonnegative y := by
    intro j
    change 0 ≤ x j + t * d j
    by_cases hjneg : d j < 0
    · have hxne : x j ≠ 0 := by
        intro hxzero
        have hdzero := hsupport j hxzero
        linarith
      have hxpos : 0 < x j := lt_of_le_of_ne (hx.2 j) (Ne.symm hxne)
      have hratio : t ≤ ratio j := hmin j (by simp [S, hjneg])
      have hstep : t * (-d j) ≤ x j :=
        (le_div_iff₀ (neg_pos.mpr hjneg)).mp hratio
      nlinarith
    · exact add_nonneg (hx.2 j) (mul_nonneg (le_of_lt htpos) (le_of_not_gt hjneg))
  have hy_feas : primalFeasible A b y := by
    constructor
    · simpa [y, matVec_add, matVec_smul, hx.1, hAd]
    · exact hy_nonneg
  have hdot : dot c y = dot c x + t * dot c d := by
    simpa [y, dot_add, dot_smul]
  have hy_value : dot c y = dot c x := by
    apply le_antisymm
    · rw [hdot]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (le_of_lt htpos) hcost]
    · exact hopt y hy_feas
  let Jx : Finset (Fin n) := lpPositiveSupport x
  let Jy : Finset (Fin n) := lpPositiveSupport y
  have hJy_subset : Jy ⊆ Jx := by
    intro j hj
    have hypos : 0 < y j := by simpa [Jy, lpPositiveSupport] using hj
    by_contra hxnot
    have hxzero : x j = 0 := by
      have hnotpos : ¬ 0 < x j := by
        intro hxpos
        exact hxnot (by simp [Jx, lpPositiveSupport, hxpos])
      exact le_antisymm (le_of_not_gt hnotpos) (hx.2 j)
    have hdzero := hsupport j hxzero
    have hyzero : y j = 0 := by simp [y, hxzero, hdzero]
    linarith
  have hj₀x : j₀ ∈ Jx := by simp [Jx, lpPositiveSupport, hxpos₀]
  have hdiv : t * (-d j₀) = x j₀ := by
    dsimp [t, ratio]
    exact div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hdneg₀))
  have hyj₀zero : y j₀ = 0 := by
    have htd : t * d j₀ = -x j₀ := by nlinarith [hdiv]
    dsimp [y]
    rw [htd]
    ring
  have hj₀noty : j₀ ∉ Jy := by simp [Jy, lpPositiveSupport, hyj₀zero]
  have hJy_ne : Jy ≠ Jx := by
    intro hEq
    have hj₀y : j₀ ∈ Jy := by rw [hEq]; exact hj₀x
    exact hj₀noty hj₀y
  have hJy_ssub : Jy ⊂ Jx := Finset.ssubset_iff_subset_ne.mpr ⟨hJy_subset, hJy_ne⟩
  have hcard : Jy.card < Jx.card := Finset.card_lt_card hJy_ssub
  exact ⟨y, hy_feas, hy_value, by simpa [Jy, Jx] using hcard⟩

private theorem exists_optimal_with_smaller_positiveSupport {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) (c x : Vec n)
    (hx : primalFeasible A b x)
    (hopt : ∀ y, primalFeasible A b y → dot c x ≤ dot c y)
    (hdirection : ∃ d : Vec n, matVec A d = 0 ∧ (∀ j, x j = 0 → d j = 0) ∧ d ≠ 0) :
    ∃ y : Vec n, primalFeasible A b y ∧ dot c y = dot c x ∧
      (lpPositiveSupport y).card < (lpPositiveSupport x).card := by
  classical
  rcases hdirection with ⟨d, hAd, hsupport, hdne⟩
  let d₀ : Vec n := if hcost : dot c d ≤ 0 then d else fun j => -d j
  have hAd₀ : matVec A d₀ = 0 := by
    by_cases hc : dot c d ≤ 0
    · simpa [d₀, hc] using hAd
    · have hscaled := matVec_smul A (-1 : ℝ) d
      ext i
      have hi := congrFun hscaled i
      simpa [d₀, hc, hAd] using hi
  have hcost₀ : dot c d₀ ≤ 0 := by
    by_cases hc : dot c d ≤ 0
    · simpa [d₀, hc] using hc
    · have hneg : dot c (fun j => -d j) = -dot c d := by
        simpa using dot_smul c (-1 : ℝ) d
      have hnegcost : dot c (fun j => -d j) ≤ 0 := by
        rw [hneg]
        linarith
      simpa [d₀, hc] using hnegcost
  have hsupport₀ : ∀ j, x j = 0 → d₀ j = 0 := by
    intro j hj
    by_cases hc : dot c d ≤ 0
    · simpa [d₀, hc] using hsupport j hj
    · simp [d₀, hc, hsupport j hj]
  have hd₀ne : d₀ ≠ 0 := by
    by_cases hc : dot c d ≤ 0
    · simpa [d₀, hc] using hdne
    · intro h
      apply hdne
      ext j
      have hj := congrFun h j
      simpa [d₀, hc] using hj
  by_cases hnegative : ∃ j, d₀ j < 0
  · let d₁ : Vec n := d₀
    have hcost₁ : dot c d₁ ≤ 0 := by simpa [d₁] using hcost₀
    have hAd₁ : matVec A d₁ = 0 := by simpa [d₁] using hAd₀
    have hsupport₁ : ∀ j, x j = 0 → d₁ j = 0 := by simpa [d₁] using hsupport₀
    have hnegative₁ : ∃ j, d₁ j < 0 := by simpa [d₁] using hnegative
    exact exists_optimal_with_smaller_positiveSupport_aux A b c x hx hopt d₁ hAd₁ hsupport₁ hcost₁ hnegative₁
  · have hd₀nonneg : Nonnegative d₀ := by
      intro j
      exact le_of_not_gt (fun hj => hnegative ⟨j, hj⟩)
    let xplus : Vec n := fun j => x j + d₀ j
    have hplus : primalFeasible A b xplus := by
      constructor
      · simpa [xplus, matVec_add, hx.1, hAd₀]
      · intro j
        exact add_nonneg (hx.2 j) (hd₀nonneg j)
    have hcost₀zero : dot c d₀ = 0 := by
      have hplusopt := hopt xplus hplus
      have hplusobj : dot c x ≤ dot c x + dot c d₀ := by
        simpa [xplus, dot_add] using hplusopt
      linarith
    have hsome : ∃ j, d₀ j ≠ 0 := by
      by_contra h
      push_neg at h
      have hzero : d₀ = 0 := by ext j; exact h j
      exact hd₀ne hzero
    obtain ⟨j₀, hj₀ne⟩ := hsome
    have hj₀pos : 0 < d₀ j₀ := lt_of_le_of_ne (hd₀nonneg j₀) (Ne.symm hj₀ne)
    let d₁ : Vec n := fun j => -d₀ j
    have hcost₁ : dot c d₁ ≤ 0 := by
      have hneg : dot c d₁ = -dot c d₀ := by simpa [d₁] using dot_smul c (-1 : ℝ) d₀
      rw [hneg, hcost₀zero]
      norm_num
    have hAd₁ : matVec A d₁ = 0 := by
      have hscaled := matVec_smul A (-1 : ℝ) d₀
      ext i
      have hi := congrFun hscaled i
      simpa [d₁, hAd₀] using hi
    have hsupport₁ : ∀ j, x j = 0 → d₁ j = 0 := by
      intro j hj
      simp [d₁, hsupport₀ j hj]
    have hnegative₁ : ∃ j, d₁ j < 0 := by
      refine ⟨j₀, ?_⟩
      exact neg_lt_zero.mpr hj₀pos
    exact exists_optimal_with_smaller_positiveSupport_aux A b c x hx hopt d₁ hAd₁ hsupport₁ hcost₁ hnegative₁








private theorem exists_dualOptimal_of_primalOptimal {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) (c : Vec n) (x₀ : Vec n)
    (hx₀ : primalFeasible A b x₀)
    (hopt : ∀ x, primalFeasible A b x → dot c x₀ ≤ dot c x) :
    ∃ y : Vec m, dualFeasible A c y ∧ dot c x₀ = dot b y := by
  classical
  let R := Sum (Fin n) Unit
  let M : R → Fin m → ℝ := fun r i => match r with
    | .inl j => A i j
    | .inr _ => -b i
  let rhs : R → ℝ := fun r => match r with
    | .inl j => c j
    | .inr _ => -dot c x₀
  by_cases hsys : ∃ y : Vec m, ∀ r, (∑ i, M r i * y i) ≤ rhs r
  · rcases hsys with ⟨y, hy⟩
    have hdual : dualFeasible A c y := by
      intro j
      have h := hy (.inl j)
      simpa [M, rhs, transposeVec] using h
    have hlarge : dot c x₀ ≤ dot b y := by
      have h := hy (.inr ())
      have h' : -dot b y ≤ -dot c x₀ := by
        simpa [M, rhs, dot, mul_comm, Finset.sum_neg_distrib] using h
      linarith
    have hweak := (lpWeakDualityAndComplementarySlackness A b c x₀ y hx₀ hdual).1
    have hweak' : dot b y ≤ dot c x₀ := by simpa [dualObjective, primalObjective] using hweak
    exact ⟨y, hdual, le_antisymm hlarge hweak'⟩
  · obtain ⟨u, hu, hstat, hbound⟩ := exists_farkasCertificateOn_of_not_feasible M rhs hsys
    let t : ℝ := u (.inr ())
    let p : Vec n := fun j => u (.inl j)
    have ht : 0 ≤ t := hu (.inr ())
    have hsum (i : Fin m) : (∑ j, A i j * p j) - t * b i = 0 := by
      have h := hstat i
      rw [Fintype.sum_sum_type] at h
      have h' : (∑ j, A i j * p j) + (-(b i * t)) = 0 := by
        simpa [M, p, t] using h
      nlinarith [h']
    have hAp : matVec A p = fun i => t * b i := by
      ext i
      have h := hsum i
      change (∑ j, A i j * p j) = t * b i
      linarith
    have hcost : dot c p - t * dot c x₀ < 0 := by
      have h := hbound
      rw [Fintype.sum_sum_type] at h
      simpa [rhs, p, t, dot, mul_comm, Finset.sum_neg_distrib] using h
    by_cases ht0 : t = 0
    · have hpnull : matVec A p = 0 := by
        ext i
        have h := congrFun hAp i
        simp [ht0] at h
        exact h
      have hpcost : dot c p < 0 := by simpa [ht0] using hcost
      let x : Vec n := fun j => x₀ j + p j
      have hx : primalFeasible A b x := by
        constructor
        · have hadd : matVec A x = fun i => matVec A x₀ i + matVec A p i := by
            simpa [x] using matVec_add A x₀ p
          simpa [hadd, hx₀.1, hpnull]
        · intro j
          exact add_nonneg (hx₀.2 j) (hu (.inl j))
      have hcostadd : dot c x = dot c x₀ + dot c p := by
        simpa [x] using dot_add c x₀ p
      have hopt' := hopt x hx
      rw [hcostadd] at hopt'
      linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hinv : 0 < 1 / t := by positivity
      let x : Vec n := fun j => (1 / t) * p j
      have hx : primalFeasible A b x := by
        constructor
        · change matVec A (fun j => (1 / t) * p j) = b
          rw [matVec_smul]
          ext i
          rw [hAp]
          field_simp [ne_of_gt htpos]
        · intro j
          exact mul_nonneg (le_of_lt hinv) (hu (.inl j))
      have hcostx : dot c x = (1 / t) * dot c p := by
        simpa [x] using dot_smul c (1 / t) p
      have hscaled := mul_lt_mul_of_pos_left hcost hinv
      have hcancel : (1 / t) * (t * dot c x₀) = dot c x₀ := by
        field_simp [ne_of_gt htpos]
      have hlt : dot c x < dot c x₀ := by
        rw [hcostx]
        linarith
      have hopt' := hopt x hx
      linarith

private theorem exists_primalOptimal_of_dualOptimal {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) (c : Vec n) (y₀ : Vec m)
    (hy₀ : dualFeasible A c y₀)
    (hopt : ∀ y, dualFeasible A c y → dot b y ≤ dot b y₀) :
    ∃ x : Vec n, primalFeasible A b x ∧ dot c x = dot b y₀ := by
  classical
  let R := Sum (Fin m) (Sum (Fin m) (Sum (Fin n) Unit))
  let M : R → Fin n → ℝ := fun r j => match r with
    | .inl i => A i j
    | .inr (.inl i) => -A i j
    | .inr (.inr (.inl i)) => if j = i then -1 else 0
    | .inr (.inr (.inr _)) => c j
  let rhs : R → ℝ := fun r => match r with
    | .inl i => b i
    | .inr (.inl i) => -b i
    | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr _)) => dot b y₀
  by_cases hsys : ∃ x : Vec n, ∀ r, (∑ j, M r j * x j) ≤ rhs r
  · rcases hsys with ⟨x, hx⟩
    have hA₁ : ∀ i, matVec A x i ≤ b i := by
      intro i
      have h := hx (.inl i)
      simpa [M, rhs, matVec] using h
    have hA₂ : ∀ i, -matVec A x i ≤ -b i := by
      intro i
      have h := hx (.inr (.inl i))
      simpa [M, rhs, matVec, Finset.sum_neg_distrib] using h
    have hnonneg : Nonnegative x := by
      intro j
      have h := hx (.inr (.inr (.inl j)))
      have h' : -x j ≤ 0 := by simpa [M, rhs, Finset.sum_ite_eq] using h
      linarith
    have hcost : dot c x ≤ dot b y₀ := by
      have h := hx (.inr (.inr (.inr ())))
      simpa [M, rhs, dot] using h
    have hA : matVec A x = b := by
      ext i
      exact le_antisymm (hA₁ i) (by linarith [hA₂ i])
    have hprimal : primalFeasible A b x := ⟨hA, hnonneg⟩
    have hweak := (lpWeakDualityAndComplementarySlackness A b c x y₀ hprimal hy₀).1
    have hweak' : dot b y₀ ≤ dot c x := by simpa [dualObjective, primalObjective] using hweak
    exact ⟨x, hprimal, le_antisymm hcost hweak'⟩
  · obtain ⟨u, hu, hstat, hbound⟩ := exists_farkasCertificateOn_of_not_feasible M rhs hsys
    let u₀ : Vec m := fun i => u (.inl i)
    let u₁ : Vec m := fun i => u (.inr (.inl i))
    let q : Vec n := fun j => u (.inr (.inr (.inl j)))
    let t : ℝ := u (.inr (.inr (.inr ())) )
    let d : Vec m := fun i => u₁ i - u₀ i
    have ht : 0 ≤ t := hu (.inr (.inr (.inr ())) )
    have hstat' : ∀ j, (∑ i, A i j * u₀ i) - (∑ i, A i j * u₁ i) - q j + c j * t = 0 := by
      intro j
      have h := hstat j
      rw [Fintype.sum_sum_type] at h
      rw [Fintype.sum_sum_type] at h
      rw [Fintype.sum_sum_type] at h
      simp [M, u₀, u₁, q, t, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm] at h
      linarith
    have htrans : ∀ j, transposeVec A d j ≤ t * c j := by
      intro j
      have hsum : transposeVec A d j = (∑ i, A i j * u₁ i) - (∑ i, A i j * u₀ i) := by
        unfold transposeVec d
        calc
          (∑ i, A i j * (u₁ i - u₀ i)) = ∑ i, (A i j * u₁ i - A i j * u₀ i) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
          _ = (∑ i, A i j * u₁ i) - ∑ i, A i j * u₀ i := by rw [Finset.sum_sub_distrib]
      have hval : transposeVec A d j = c j * t - q j := by
        rw [hsum]
        linarith [hstat' j]
      rw [hval]
      have hq := hu (.inr (.inr (.inl j)))
      nlinarith
    have hbound' : dot b u₀ - dot b u₁ + t * dot b y₀ < 0 := by
      have h := hbound
      rw [Fintype.sum_sum_type] at h
      rw [Fintype.sum_sum_type] at h
      rw [Fintype.sum_sum_type] at h
      simp [rhs, u₀, u₁, q, t, dot, mul_comm] at h
      unfold dot
      nlinarith [h]
    have hdot : t * dot b y₀ < dot b d := by
      have hsum : dot b d = dot b u₁ - dot b u₀ := by simpa [d] using dot_sub b u₁ u₀
      rw [hsum]
      linarith [hbound']
    by_cases ht0 : t = 0
    · have hdir : ∀ j, transposeVec A d j ≤ 0 := by
        intro j
        have h := htrans j
        simpa [ht0] using h
      let y : Vec m := fun i => y₀ i + d i
      have hy : dualFeasible A c y := by
        intro j
        have hadd : transposeVec A y j = transposeVec A y₀ j + transposeVec A d j := by
          simpa [y] using congrFun (transposeVec_add A y₀ d) j
        rw [hadd]
        have h := add_le_add (hy₀ j) (hdir j)
        simpa using h
      have hcostadd : dot b y = dot b y₀ + dot b d := by simpa [y] using dot_add b y₀ d
      have hdot0 : 0 < dot b d := by simpa [ht0] using hdot
      have hgreater : dot b y₀ < dot b y := by
        rw [hcostadd]
        linarith [hdot0]
      have hopt' := hopt y hy
      linarith
    · have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      have hinv : 0 < 1 / t := by positivity
      let y : Vec m := fun i => (1 / t) * d i
      have hy : dualFeasible A c y := by
        intro j
        have hscaled := mul_le_mul_of_nonneg_left (htrans j) hinv.le
        have hlin : transposeVec A y j = (1 / t) * transposeVec A d j := by
          simpa [y] using congrFun (transposeVec_smul A (1 / t) d) j
        have hcancel : (1 / t) * (t * c j) = c j := by field_simp [ne_of_gt htpos]
        calc
          transposeVec A y j = (1 / t) * transposeVec A d j := hlin
          _ ≤ (1 / t) * (t * c j) := hscaled
          _ = c j := hcancel
      have hscaled := mul_lt_mul_of_pos_left hdot hinv
      have hcancel : (1 / t) * (t * dot b y₀) = dot b y₀ := by field_simp [ne_of_gt htpos]
      have hcosty : dot b y = (1 / t) * dot b d := by
        simpa [y] using dot_smul b (1 / t) d
      have hgreater : dot b y₀ < dot b y := by rw [hcosty]; linarith
      have hopt' := hopt y hy
      linarith

/-- If either side of a standard-form LP has an attained finite optimum, the other side has a feasible optimizer with the same value. -/
private theorem lpStrongDuality_of_attained {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) (c : Vec n) :
    (∀ x₀, primalFeasible A b x₀ →
      (∀ x, primalFeasible A b x → dot c x₀ ≤ dot c x) →
      ∃ y, dualFeasible A c y ∧ dot c x₀ = dot b y) ∧
    (∀ y₀, dualFeasible A c y₀ →
      (∀ y, dualFeasible A c y → dot b y ≤ dot b y₀) →
      ∃ x, primalFeasible A b x ∧ dot c x = dot b y₀) := by
  constructor
  · exact exists_dualOptimal_of_primalOptimal A b c
  · exact exists_primalOptimal_of_dualOptimal A b c

private def lpValueGenerator {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : Vec n) :
    Sum (Fin n) Unit → Vec (m + 1)
  | .inl j => Fin.snoc (fun i => A i j) (c j)
  | .inr _ => Fin.snoc (fun _ => 0) 1

private theorem lpObjectiveCone_mem_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) (c : Vec n) (r : ℝ) :
    Fin.snoc b r ∈ conicHull (lpValueGenerator A c) ↔
      ∃ x : Vec n, primalFeasible A b x ∧ dot c x ≤ r := by
  classical
  constructor
  · intro hmem
    change ∃ q : Sum (Fin n) Unit → ℝ, (∀ k, 0 ≤ q k) ∧
      ∑ k, q k • lpValueGenerator A c k = Fin.snoc b r at hmem
    rcases hmem with ⟨q, hq, hrep⟩
    let x : Vec n := fun j => q (.inl j)
    have hAx : matVec A x = b := by
      ext i
      have h := congrFun hrep i.castSucc
      rw [Fintype.sum_sum_type] at h
      simpa [x, lpValueGenerator, Fin.snoc_castSucc, matVec, mul_comm] using h
    have hlast : dot c x + q (.inr ()) = r := by
      have h := congrFun hrep (Fin.last m)
      rw [Fintype.sum_sum_type] at h
      simpa [x, lpValueGenerator, Fin.snoc_last, dot, mul_comm] using h
    have hnonneg : Nonnegative x := fun j => hq (.inl j)
    have hcost : dot c x ≤ r := by rw [← hlast]; linarith [hq (.inr ())]
    exact ⟨x, ⟨hAx, hnonneg⟩, hcost⟩
  · rintro ⟨x, hx, hcost⟩
    let q : Sum (Fin n) Unit → ℝ := fun k => match k with
      | .inl j => x j
      | .inr _ => r - dot c x
    change ∃ q : Sum (Fin n) Unit → ℝ, (∀ k, 0 ≤ q k) ∧
      ∑ k, q k • lpValueGenerator A c k = Fin.snoc b r
    refine ⟨q, ?_, ?_⟩
    · intro k
      cases k with
      | inl j => exact hx.2 j
      | inr _ => linarith
    · ext i
      cases i using Fin.lastCases with
      | cast i =>
          rw [Fintype.sum_sum_type]
          simpa [q, lpValueGenerator, Fin.snoc_castSucc, matVec, mul_comm] using congrFun hx.1 i
      | last =>
          rw [Fintype.sum_sum_type]
          simp [q, lpValueGenerator, Fin.snoc_last, dot, mul_comm]

private theorem exists_primalOptimal_of_finiteInfimum {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) (c : Vec n)
    (hfeas : ∃ x : Vec n, primalFeasible A b x)
    (hbelow : BddBelow {r : ℝ | ∃ x : Vec n, primalFeasible A b x ∧ dot c x = r}) :
    ∃ x : Vec n, primalFeasible A b x ∧
      dot c x = sInf {r : ℝ | ∃ x : Vec n, primalFeasible A b x ∧ dot c x = r} := by
  classical
  let S : Set ℝ := {r | ∃ x : Vec n, primalFeasible A b x ∧ dot c x = r}
  let T : Set ℝ := {r | (Fin.snoc b r : Vec (m + 1)) ∈ conicHull (lpValueGenerator A c)}
  let p : ℝ := sInf S
  have hSbelow : BddBelow S := by simpa [S] using hbelow
  have hSnonempty : S.Nonempty := by
    rcases hfeas with ⟨x, hx⟩
    exact ⟨dot c x, x, hx, rfl⟩
  have hcontinuous : Continuous (fun r : ℝ => (Fin.snoc b r : Vec (m + 1))) := by fun_prop
  have hTclosed : IsClosed T := by
    change IsClosed ((fun r : ℝ => (Fin.snoc b r : Vec (m + 1))) ⁻¹' conicHull (lpValueGenerator A c))
    exact (conicHull_isClosed (lpValueGenerator A c)).preimage hcontinuous
  have hTnonempty : T.Nonempty := by
    rcases hfeas with ⟨x, hx⟩
    refine ⟨dot c x, ?_⟩
    exact (lpObjectiveCone_mem_iff A b c (dot c x)).2 ⟨x, hx, le_rfl⟩
  have hST : S ⊆ T := by
    rintro r ⟨x, hx, rfl⟩
    exact (lpObjectiveCone_mem_iff A b c (dot c x)).2 ⟨x, hx, le_rfl⟩
  have hTbelow : BddBelow T := by
    refine ⟨p, ?_⟩
    intro r hr
    obtain ⟨x, hx, hcost⟩ := (lpObjectiveCone_mem_iff A b c r).1 hr
    have hobj : dot c x ∈ S := ⟨x, hx, rfl⟩
    exact le_trans (csInf_le hSbelow hobj) hcost
  have hpEq : p = sInf T := by
    apply le_antisymm
    · apply le_csInf hTnonempty
      intro r hr
      obtain ⟨x, hx, hcost⟩ := (lpObjectiveCone_mem_iff A b c r).1 hr
      have hobj : dot c x ∈ S := ⟨x, hx, rfl⟩
      exact le_trans (csInf_le hSbelow hobj) hcost
    · exact csInf_le_csInf hTbelow hSnonempty hST
  have hpT : p ∈ T := by
    rw [hpEq]
    exact hTclosed.csInf_mem hTnonempty hTbelow
  obtain ⟨x, hx, hcost⟩ := (lpObjectiveCone_mem_iff A b c p).1 hpT
  have hobj : dot c x ∈ S := ⟨x, hx, rfl⟩
  have hple : p ≤ dot c x := csInf_le hSbelow hobj
  exact ⟨x, hx, le_antisymm hcost hple⟩
/-- A feasible standard-form LP with a finite infimum attains its value at a vertex. -/
@[book_ref "oc-u5-thm-vertex-optimum"]
theorem finiteOptimumOccursAtVertex {m n : ℕ} (lp : StandardFormLP m n)
    (hfeas : ∃ x : Vec n, primalFeasible lp.A lp.b x)
    (hbelow : BddBelow {r : ℝ | ∃ x : Vec n, primalFeasible lp.A lp.b x ∧ dot lp.c x = r}) :
    ∃ x : Vec n, primalFeasible lp.A lp.b x ∧
      dot lp.c x = sInf {r : ℝ | ∃ x : Vec n, primalFeasible lp.A lp.b x ∧ dot lp.c x = r} ∧
      IsVertex {z | primalFeasible lp.A lp.b z} x := by
  classical
  let V : Set ℝ := {r : ℝ | ∃ y : Vec n, primalFeasible lp.A lp.b y ∧ dot lp.c y = r}
  have hVbelow : BddBelow V := by simpa [V] using hbelow
  obtain ⟨x₀, hx₀, hval₀⟩ := exists_primalOptimal_of_finiteInfimum lp.A lp.b lp.c hfeas hVbelow
  have hval₀' : dot lp.c x₀ = sInf V := by simpa [V] using hval₀
  let P : ℕ → Prop := fun k => ∃ x : Vec n, primalFeasible lp.A lp.b x ∧
    dot lp.c x = sInf V ∧ (lpPositiveSupport x).card = k
  have hP : ∃ k, P k := ⟨(lpPositiveSupport x₀).card, x₀, hx₀, hval₀', rfl⟩
  let k := Nat.find hP
  obtain ⟨x, hx, hval, hcard⟩ := Nat.find_spec hP
  have hmin : ∀ y : Vec n, primalFeasible lp.A lp.b y → dot lp.c y = sInf V →
      k ≤ (lpPositiveSupport y).card := by
    intro y hy hyval
    have hPy : P (lpPositiveSupport y).card := ⟨y, hy, hyval, rfl⟩
    exact Nat.find_min' hP hPy
  have hopt : ∀ y, primalFeasible lp.A lp.b y → dot lp.c x ≤ dot lp.c y := by
    intro y hy
    rw [hval]
    exact csInf_le hVbelow ⟨y, hy, rfl⟩
  have hind : LinearIndepOn ℝ lp.A.col (lpPositiveSupport x : Set (Fin n)) := by
    by_contra hnot
    have hnotdir : ¬ (∀ d : Vec n, matVec lp.A d = 0 →
        (∀ j, x j = 0 → d j = 0) → d = 0) := by
      intro hdir
      exact hnot ((noDirection_iff_positiveColumnsIndependent lp.A x hx.2).mp hdir)
    push_neg at hnotdir
    rcases hnotdir with ⟨d, hAd, hsupport, hdne⟩
    obtain ⟨y, hy, hyvalue, hycard⟩ :=
      exists_optimal_with_smaller_positiveSupport lp.A lp.b lp.c x hx hopt ⟨d, hAd, hsupport, hdne⟩
    have hyval : dot lp.c y = sInf V := by rw [hyvalue, hval]
    have hminy := hmin y hy hyval
    have hminx : (lpPositiveSupport x).card ≤ (lpPositiveSupport y).card := by
      rw [hcard]
      exact hminy
    exact (Nat.not_lt_of_ge hminx) hycard
  have hdir := (noDirection_iff_positiveColumnsIndependent lp.A x hx.2).mpr hind
  have hvertex := (isVertex_iff_noSupportedNullDirection lp.A lp.b x hx).mpr hdir
  exact ⟨x, hx, by simpa [V] using hval, hvertex⟩


private def lpDualValueGenerator {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) :
    Sum (Fin m) (Sum (Fin m) (Sum (Fin n) Unit)) → Vec (n + 1)
  | .inl i => Fin.snoc (fun j => A i j) (-b i)
  | .inr (.inl i) => Fin.snoc (fun j => -A i j) (b i)
  | .inr (.inr (.inl j)) => Fin.snoc (fun k => if k = j then 1 else 0) 0
  | .inr (.inr (.inr _)) => Fin.snoc (fun _ => 0) 1

private theorem lpDualValueCone_mem_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) (c : Vec n) (r : ℝ) :
    Fin.snoc c r ∈ conicHull (lpDualValueGenerator A b) ↔
      ∃ y : Vec m, dualFeasible A c y ∧ -dot b y ≤ r := by
  classical
  constructor
  · intro hmem
    change ∃ q : Sum (Fin m) (Sum (Fin m) (Sum (Fin n) Unit)) → ℝ, (∀ k, 0 ≤ q k) ∧
      ∑ k, q k • lpDualValueGenerator A b k = Fin.snoc c r at hmem
    rcases hmem with ⟨q, hq, hrep⟩
    let qplus : Vec m := fun i => q (.inl i)
    let qminus : Vec m := fun i => q (.inr (.inl i))
    let slack : Vec n := fun j => q (.inr (.inr (.inl j)))
    let tau : ℝ := q (.inr (.inr (.inr ())) )
    let y : Vec m := fun i => qplus i - qminus i
    have hcoord (j : Fin n) :
        (∑ i, A i j * qplus i) - (∑ i, A i j * qminus i) + slack j = c j := by
      have h := congrFun hrep j.castSucc
      rw [Fintype.sum_sum_type] at h
      rw [Fintype.sum_sum_type] at h
      rw [Fintype.sum_sum_type] at h
      simp [lpDualValueGenerator, qplus, qminus, slack, tau, Fin.snoc_castSucc,
        Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm] at h
      dsimp [qplus, qminus, slack] at h ⊢
      nlinarith [h]
    have htrans (j : Fin n) : transposeVec A y j =
        (∑ i, A i j * qplus i) - (∑ i, A i j * qminus i) := by
      unfold transposeVec y
      calc
        (∑ i, A i j * (qplus i - qminus i)) =
            ∑ i, (A i j * qplus i - A i j * qminus i) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = (∑ i, A i j * qplus i) - ∑ i, A i j * qminus i := by rw [Finset.sum_sub_distrib]
    have hdual : dualFeasible A c y := by
      intro j
      have h := hcoord j
      rw [← htrans j] at h
      have hslack : 0 ≤ slack j := hq (.inr (.inr (.inl j)))
      linarith
    have hdot : dot b y = (∑ i, b i * qplus i) - (∑ i, b i * qminus i) := by
      simpa [y, qplus, qminus, dot] using dot_sub b qplus qminus
    have hlast : -dot b y + tau = r := by
      have h := congrFun hrep (Fin.last n)
      rw [Fintype.sum_sum_type] at h
      rw [Fintype.sum_sum_type] at h
      rw [Fintype.sum_sum_type] at h
      simp [lpDualValueGenerator, qplus, qminus, slack, tau, Fin.snoc_last,
        Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm] at h
      nlinarith [h, hdot]
    have hcost : -dot b y ≤ r := by
      rw [← hlast]
      linarith [hq (.inr (.inr (.inr ())) )]
    exact ⟨y, hdual, hcost⟩
  · rintro ⟨y, hy, hcost⟩
    let qplus : Vec m := fun i => max (y i) 0
    let qminus : Vec m := fun i => max (-y i) 0
    let slack : Vec n := fun j => c j - transposeVec A y j
    let tau : ℝ := r + dot b y
    let q : Sum (Fin m) (Sum (Fin m) (Sum (Fin n) Unit)) → ℝ := fun k => match k with
      | .inl i => qplus i
      | .inr (.inl i) => qminus i
      | .inr (.inr (.inl j)) => slack j
      | .inr (.inr (.inr _)) => tau
    have hparts : ∀ i, qplus i - qminus i = y i := by
      intro i
      by_cases hi : 0 ≤ y i
      · have hneg : -y i ≤ 0 := by linarith
        simp [qplus, qminus, max_eq_left hi, max_eq_right hneg]
      · have hi' : y i < 0 := lt_of_not_ge hi
        have hpos : 0 ≤ -y i := by linarith
        simp [qplus, qminus, max_eq_right (le_of_lt hi'), max_eq_left hpos]
    have htrans (j : Fin n) : transposeVec A y j =
        (∑ i, A i j * qplus i) - (∑ i, A i j * qminus i) := by
      have hyq : y = fun i => qplus i - qminus i := by
        ext i
        exact (hparts i).symm
      rw [hyq]
      unfold transposeVec
      calc
        (∑ i, A i j * (qplus i - qminus i)) =
            ∑ i, (A i j * qplus i - A i j * qminus i) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = (∑ i, A i j * qplus i) - ∑ i, A i j * qminus i := by rw [Finset.sum_sub_distrib]
    have hsumPlus (j : Fin n) : (∑ i, qplus i * A i j) = ∑ i, A i j * qplus i := by
      apply Finset.sum_congr rfl
      intro i hi
      ring

    have hsumPlusMinus (j : Fin n) : (∑ i, qminus i * A i j) = ∑ i, A i j * qminus i := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hsumMinus (j : Fin n) : (∑ i, qminus i * (-A i j)) = -(∑ i, A i j * qminus i) := by
      calc
        (∑ i, qminus i * (-A i j)) = ∑ i, -(A i j * qminus i) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = -(∑ i, A i j * qminus i) := by rw [Finset.sum_neg_distrib]
    have hcoord (j : Fin n) :
        (∑ i, qplus i * A i j) + (∑ i, qminus i * (-A i j)) + slack j = c j := by
      rw [hsumPlus j, hsumMinus j]
      dsimp [slack]
      nlinarith [htrans j]
    have hdot : dot b y = dot b qplus - dot b qminus := by
      have hy : y = fun i => qplus i - qminus i := by ext i; exact (hparts i).symm
      rw [hy]
      exact dot_sub b qplus qminus
    have hplusCost : (∑ i, qplus i * (-b i)) = -(dot b qplus) := by
      unfold dot
      calc
        (∑ i, qplus i * (-b i)) = ∑ i, -(b i * qplus i) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = -(∑ i, b i * qplus i) := by rw [Finset.sum_neg_distrib]
    have hminusCost : (∑ i, qminus i * b i) = dot b qminus := by
      unfold dot
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hlast : (∑ i, qplus i * (-b i)) + (∑ i, qminus i * b i) + tau = r := by
      rw [hplusCost, hminusCost]
      dsimp [tau]
      nlinarith [hdot]
    change ∃ q : Sum (Fin m) (Sum (Fin m) (Sum (Fin n) Unit)) → ℝ, (∀ k, 0 ≤ q k) ∧
      ∑ k, q k • lpDualValueGenerator A b k = Fin.snoc c r
    refine ⟨q, ?_, ?_⟩
    · intro k
      cases k with
      | inl i => exact le_max_right _ _
      | inr t => cases t with
        | inl i => exact le_max_right _ _
        | inr t => cases t with
          | inl j => exact sub_nonneg.mpr (hy j)
          | inr _ => linarith
    · ext k
      cases k using Fin.lastCases with
      | cast j =>
          rw [Fintype.sum_sum_type]
          rw [Fintype.sum_sum_type]
          rw [Fintype.sum_sum_type]
          simp [lpDualValueGenerator, q, qplus, qminus, slack, tau, Fin.snoc_castSucc,
            Finset.sum_ite_eq, Finset.sum_ite_eq'] <;>
            (have hcoord' := hcoord j
             rw [hsumMinus j, ← hsumPlusMinus j] at hcoord'
             dsimp [qplus, qminus, slack] at hcoord'
             linear_combination hcoord')
      | last =>
          rw [Fintype.sum_sum_type]
          rw [Fintype.sum_sum_type]
          rw [Fintype.sum_sum_type]
          simp [lpDualValueGenerator, q, qplus, qminus, slack, tau, Fin.snoc_last,
            Finset.sum_ite_eq, Finset.sum_ite_eq']
          have hlast' := hlast
          simp only [mul_neg, Finset.sum_neg_distrib] at hlast'
          linear_combination hlast'
private theorem exists_dualOptimal_of_finiteSupremum {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) (c : Vec n)
    (hfeas : ∃ y : Vec m, dualFeasible A c y)
    (habove : BddAbove {r : ℝ | ∃ y : Vec m, dualFeasible A c y ∧ dot b y = r}) :
    ∃ y : Vec m, dualFeasible A c y ∧
      ∀ z : Vec m, dualFeasible A c z → dot b z ≤ dot b y := by
  classical
  let S : Set ℝ := {r | ∃ y : Vec m, dualFeasible A c y ∧ -dot b y = r}
  let T : Set ℝ := {r | (Fin.snoc c r : Vec (n + 1)) ∈ conicHull (lpDualValueGenerator A b)}
  let p : ℝ := sInf S
  have hSbelow : BddBelow S := by
    rcases habove with ⟨u, hu⟩
    refine ⟨-u, ?_⟩
    intro r hr
    rcases hr with ⟨y, hy, rfl⟩
    exact neg_le_neg (hu ⟨y, hy, rfl⟩)
  have hSnonempty : S.Nonempty := by
    rcases hfeas with ⟨y, hy⟩
    exact ⟨-dot b y, y, hy, rfl⟩
  have hcontinuous : Continuous (fun r : ℝ => (Fin.snoc c r : Vec (n + 1))) := by fun_prop
  have hTclosed : IsClosed T := by
    change IsClosed ((fun r : ℝ => (Fin.snoc c r : Vec (n + 1))) ⁻¹' conicHull (lpDualValueGenerator A b))
    exact (conicHull_isClosed (lpDualValueGenerator A b)).preimage hcontinuous
  have hTnonempty : T.Nonempty := by
    rcases hfeas with ⟨y, hy⟩
    refine ⟨-dot b y, ?_⟩
    exact (lpDualValueCone_mem_iff A b c (-dot b y)).2 ⟨y, hy, le_rfl⟩
  have hST : S ⊆ T := by
    rintro r ⟨y, hy, rfl⟩
    exact (lpDualValueCone_mem_iff A b c (-dot b y)).2 ⟨y, hy, le_rfl⟩
  have hTbelow : BddBelow T := by
    refine ⟨p, ?_⟩
    intro r hr
    obtain ⟨y, hy, hcost⟩ := (lpDualValueCone_mem_iff A b c r).1 hr
    have hobj : -dot b y ∈ S := ⟨y, hy, rfl⟩
    exact le_trans (csInf_le hSbelow hobj) hcost
  have hpEq : p = sInf T := by
    apply le_antisymm
    · apply le_csInf hTnonempty
      intro r hr
      obtain ⟨y, hy, hcost⟩ := (lpDualValueCone_mem_iff A b c r).1 hr
      have hobj : -dot b y ∈ S := ⟨y, hy, rfl⟩
      exact le_trans (csInf_le hSbelow hobj) hcost
    · exact csInf_le_csInf hTbelow hSnonempty hST
  have hpT : p ∈ T := by
    rw [hpEq]
    exact hTclosed.csInf_mem hTnonempty hTbelow
  obtain ⟨y, hy, hcost⟩ := (lpDualValueCone_mem_iff A b c p).1 hpT
  have hobj : -dot b y ∈ S := ⟨y, hy, rfl⟩
  have hple : p ≤ -dot b y := csInf_le hSbelow hobj
  have hopt : -dot b y = p := le_antisymm hcost hple
  refine ⟨y, hy, ?_⟩
  intro z hz
  have hzT : (Fin.snoc c (-dot b z) : Vec (n + 1)) ∈ conicHull (lpDualValueGenerator A b) :=
    (lpDualValueCone_mem_iff A b c (-dot b z)).2 ⟨z, hz, le_rfl⟩
  have hpz : p ≤ -dot b z := by
    rw [hpEq]
    exact csInf_le hTbelow hzT
  linarith

/-- A feasible standard-form linear program with a finite optimal value has an optimal dual, and conversely. -/
@[book_ref "oc-u5-thm-lp-strong-duality"]
theorem lpStrongDuality {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) (c : Vec n) :
    (((∃ x : Vec n, primalFeasible A b x) ∧
        BddBelow {r : ℝ | ∃ x : Vec n, primalFeasible A b x ∧ dot c x = r}) →
      ∃ y : Vec m, dualFeasible A c y ∧
        dot b y = sInf {r : ℝ | ∃ x : Vec n, primalFeasible A b x ∧ dot c x = r}) ∧
    (((∃ y : Vec m, dualFeasible A c y) ∧
        BddAbove {r : ℝ | ∃ y : Vec m, dualFeasible A c y ∧ dot b y = r}) →
      ∃ x : Vec n, primalFeasible A b x ∧
        dot c x = sSup {r : ℝ | ∃ y : Vec m, dualFeasible A c y ∧ dot b y = r}) := by
  constructor
  · rintro ⟨⟨x₀, hx₀⟩, hbelow⟩
    obtain ⟨x, hx, hvalue⟩ := exists_primalOptimal_of_finiteInfimum A b c ⟨x₀, hx₀⟩ hbelow
    have hopt : ∀ z, primalFeasible A b z → dot c x ≤ dot c z := by
      intro z hz
      rw [hvalue]
      exact csInf_le hbelow ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hmatch⟩ := exists_dualOptimal_of_primalOptimal A b c x hx hopt
    exact ⟨y, hy, hmatch.symm.trans hvalue⟩
  · rintro ⟨⟨y₀, hy₀⟩, habove⟩
    obtain ⟨y, hy, hopt⟩ := exists_dualOptimal_of_finiteSupremum A b c ⟨y₀, hy₀⟩ habove
    obtain ⟨x, hx, hmatch⟩ := exists_primalOptimal_of_dualOptimal A b c y hy hopt
    let D : Set ℝ := {r | ∃ y : Vec m, dualFeasible A c y ∧ dot b y = r}
    have hDnonempty : D.Nonempty := by
      exact ⟨dot b y₀, y₀, hy₀, rfl⟩
    have hvalue : dot b y = sSup D := by
      apply le_antisymm
      · exact le_csSup habove ⟨y, hy, rfl⟩
      · apply csSup_le hDnonempty
        rintro r ⟨z, hz, rfl⟩
        exact hopt z hz
    exact ⟨x, hx, hmatch.trans hvalue⟩

/-- A standard-form objective is unbounded below exactly when there is a negative recession ray.
    The condition `∀ r, ∃ x` expresses that the feasible objective values have infimum `-∞`. -/
@[book_ref "oc-u5-thm-recession-ray"]
theorem recessionRayCriterion {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Vec m) (c : Vec n) :
    ((∃ x₀ : Vec n, matVec A x₀ = b ∧ Nonnegative x₀) ∧
      ∀ r : ℝ, ∃ x : Vec n, matVec A x = b ∧ Nonnegative x ∧ dot c x < r) ↔
    ((∃ x₀ : Vec n, matVec A x₀ = b ∧ Nonnegative x₀) ∧
      ∃ d : Vec n, Nonnegative d ∧ matVec A d = 0 ∧ dot c d < 0) := by
  classical
  constructor
  · rintro ⟨hfeasible, hunbounded⟩
    refine ⟨hfeasible, ?_⟩
    by_contra hNoRay
    let R := Sum (Fin n) (Sum (Fin m) (Sum (Fin m) Unit))
    let M : R → Fin n → ℝ := fun r j => match r with
      | .inl i => if j = i then -1 else 0
      | .inr (.inl i) => A i j
      | .inr (.inr (.inl i)) => -A i j
      | .inr (.inr (.inr _)) => c j
    let rhs : R → ℝ := fun r => match r with
      | .inl _ => 0
      | .inr (.inl _) => 0
      | .inr (.inr (.inl _)) => 0
      | .inr (.inr (.inr _)) => -1
    have hnosol : ¬ ∃ d : Vec n, ∀ r : R, (∑ j, M r j * d j) ≤ rhs r := by
      rintro ⟨d, hd⟩
      have hdnonneg : Nonnegative d := by
        intro i
        have h := hd (.inl i)
        have h' : -d i ≤ 0 := by simpa [M, rhs, Finset.sum_ite_eq] using h
        linarith
      have hA : ∀ i, matVec A d i ≤ 0 := by
        intro i
        have h := hd (.inr (.inl i))
        simpa [M, rhs, matVec] using h
      have hAneg : ∀ i, -matVec A d i ≤ 0 := by
        intro i
        have h := hd (.inr (.inr (.inl i)))
        simpa [M, rhs, matVec, Finset.sum_neg_distrib] using h
      have hAd : matVec A d = 0 := by
        ext i
        have hi : matVec A d i = 0 := le_antisymm (hA i) (by linarith [hAneg i])
        simpa using hi
      have hcost : dot c d ≤ -1 := by
        have h := hd (.inr (.inr (.inr ())))
        simpa [M, rhs, dot] using h
      exact hNoRay ⟨d, hdnonneg, hAd, lt_of_le_of_lt hcost (by norm_num)⟩
    obtain ⟨u, hu, hstat, hbound⟩ := exists_farkasCertificateOn_of_not_feasible M rhs hnosol
    let tail : R := .inr (.inr (.inr ()))
    have htail : -u tail < 0 := by
      have hbound' := hbound
      rw [Fintype.sum_sum_type] at hbound'
      rw [Fintype.sum_sum_type] at hbound'
      rw [Fintype.sum_sum_type] at hbound'
      simpa [rhs, tail] using hbound'
    let t : ℝ := u tail
    have ht : 0 < t := by dsimp [t]; linarith
    let z : Vec m := fun i => (u (.inr (.inr (.inl i))) - u (.inr (.inl i))) / t
    have hstat' : ∀ j, -u (.inl j) +
        (∑ i, A i j * u (.inr (.inl i))) -
        (∑ i, A i j * u (.inr (.inr (.inl i)))) + c j * t = 0 := by
      intro j
      have h := hstat j
      rw [Fintype.sum_sum_type] at h
      rw [Fintype.sum_sum_type] at h
      rw [Fintype.sum_sum_type] at h
      simp [M, t, tail, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm] at h
      linarith
    have htransMul : ∀ j, t * transposeVec A z j =
        (∑ i, A i j * u (.inr (.inr (.inl i)))) -
        (∑ i, A i j * u (.inr (.inl i))) := by
      intro j
      unfold transposeVec z
      calc
        t * (∑ i, A i j * ((u (.inr (.inr (.inl i))) - u (.inr (.inl i))) / t)) =
            ∑ i, t * (A i j * ((u (.inr (.inr (.inl i))) - u (.inr (.inl i))) / t)) := by
          rw [Finset.mul_sum]
        _ = ∑ i, A i j * (u (.inr (.inr (.inl i))) - u (.inr (.inl i))) := by
          apply Finset.sum_congr rfl
          intro i hi
          field_simp [ne_of_gt ht]
        _ = ∑ i, (A i j * u (.inr (.inr (.inl i))) - A i j * u (.inr (.inl i))) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = (∑ i, A i j * u (.inr (.inr (.inl i)))) -
            (∑ i, A i j * u (.inr (.inl i))) := by rw [Finset.sum_sub_distrib]
    have hdual : dualFeasible A c z := by
      intro j
      have hmul : t * (c j - transposeVec A z j) = u (.inl j) := by
        have h1 := hstat' j
        have h2 := htransMul j
        nlinarith
      have hnum : 0 ≤ t * (c j - transposeVec A z j) := by rw [hmul]; exact hu (.inl j)
      have hdiv : (t * (c j - transposeVec A z j)) / t = c j - transposeVec A z j := by
        field_simp [ne_of_gt ht]
      have hdiff : 0 ≤ c j - transposeVec A z j := by
        rw [← hdiv]
        exact div_nonneg hnum ht.le
      exact sub_nonneg.mp hdiff
    obtain ⟨x, hx, hxnonneg, hcost⟩ := hunbounded (dualObjective b z)
    have hweak := (lpWeakDualityAndComplementarySlackness A b c x z ⟨hx, hxnonneg⟩ hdual).1
    have hweak' : dot b z ≤ dot c x := by simpa [dualObjective, primalObjective] using hweak
    have hcost' : dot c x < dot b z := by simpa [dualObjective] using hcost
    linarith
  · rintro ⟨hfeasible, hdir⟩
    rcases hfeasible with ⟨x₀, hx₀, hx₀nonneg⟩
    rcases hdir with ⟨d, hd, hAd, hcd⟩
    refine ⟨⟨x₀, hx₀, hx₀nonneg⟩, ?_⟩
    intro r
    let q : ℝ := dot c x₀ - r
    let δ : ℝ := -dot c d
    have hδ : 0 < δ := neg_pos.mpr hcd
    let t : ℝ := max 0 q / δ + 1
    have ht : 0 ≤ t := by positivity
    have hprod : q < t * δ := by
      dsimp [t]
      calc
        q < max 0 q + δ := lt_of_le_of_lt (le_max_right 0 q) (by linarith)
        _ = (max 0 q / δ + 1) * δ := by
          rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hδ)]
          ring
    let x : Vec n := fun j => x₀ j + t * d j
    have hmat (i : Fin m) : matVec A x i = matVec A x₀ i + t * matVec A d i := by
      simp only [matVec, x]
      calc
        (∑ j, A i j * (x₀ j + t * d j)) =
            ∑ j, (A i j * x₀ j + t * (A i j * d j)) := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = (∑ j, A i j * x₀ j) + ∑ j, t * (A i j * d j) := by rw [Finset.sum_add_distrib]
        _ = (∑ j, A i j * x₀ j) + t * (∑ j, A i j * d j) := by rw [Finset.mul_sum]
    have hx : matVec A x = b := by
      ext i
      rw [hmat i, hx₀, hAd]
      simp
    have hxnonneg : Nonnegative x := by
      intro j
      dsimp [x]
      exact add_nonneg (hx₀nonneg j) (mul_nonneg ht (hd j))
    have hcostx : dot c x = dot c x₀ + t * dot c d := by
      unfold dot
      calc
        (∑ j, c j * (x₀ j + t * d j)) =
            ∑ j, (c j * x₀ j + t * (c j * d j)) := by
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = (∑ j, c j * x₀ j) + ∑ j, t * (c j * d j) := by rw [Finset.sum_add_distrib]
        _ = (∑ j, c j * x₀ j) + t * (∑ j, c j * d j) := by rw [Finset.mul_sum]
    have hcostlt : dot c x < r := by
      rw [hcostx]
      dsimp [q, δ] at hprod
      nlinarith
    exact ⟨x, hx, hxnonneg, hcostlt⟩

/-- Primal optimal value as a function of the right-hand side; used only where the feasible
objective has a finite minimum. -/
noncomputable def rhsValue {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : Vec n) (b : Vec m) : ℝ :=
  sInf {r : ℝ | ∃ x, primalFeasible A b x ∧ dot c x = r}

/-- Extend a vector of selected basic coordinates by zero in all nonbasic columns. -/
private def extendBasis {m n : ℕ} (e : Fin m → Fin n) (z : Vec m) : Vec n :=
  ∑ i, Pi.single (e i) (z i)

private theorem dot_extendBasis {m n : ℕ} (e : Fin m → Fin n) (z : Vec m) (w : Vec n) :
    dot w (extendBasis e z) = dot (w ∘ e) z := by
  change dotProduct w (∑ i, Pi.single (e i) (z i)) = _
  simp only [dotProduct_sum, dotProduct_single, dot, Function.comp_apply]

/-- As long as the same basis stays feasible, the true optimal value is linear in the
right-hand side: the basic solution attains it and its coordinate gradient is the dual vector. -/
@[book_ref "oc-u5-prop-basis-sensitivity"]
theorem basisSensitivity {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (c : Vec n)
    (e : Fin m → Fin n) (hB : BasisColumns A e) (y : Vec m) (U : Set (Vec m))
    (hU : IsOpen U) (hdual : dualFeasible A c y)
    (htight : (A.submatrix id e).transpose.mulVec y = c ∘ e)
    (hfeas : ∀ b ∈ U, Nonnegative ((A.submatrix id e)⁻¹.mulVec b)) :
    ∀ b ∈ U,
      (∃ x, primalFeasible A b x ∧ x ∘ e = (A.submatrix id e)⁻¹.mulVec b ∧
        (∀ j ∉ Set.range e, x j = 0) ∧ dot c x = rhsValue A c b) ∧
      rhsValue A c b = dot (c ∘ e) ((A.submatrix id e)⁻¹.mulVec b) ∧
      rhsValue A c b = dot y b ∧ RealAnalysis.Differentiation.Gradient (rhsValue A c) b = y := by
  classical
  let B := A.submatrix id e
  have hcols : LinearIndependent ℝ B.col :=
    (linearIndepOn_range_iff hB.1 A.col).mp (basisColumns_linearIndepOn A e hB)
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp hcols)
  have certificate (b : Vec m) (hb : b ∈ U) := by
    let z := B⁻¹.mulVec b
    let x := extendBasis e z
    have hBz : B.mulVec z = b := by
      rw [show z = B⁻¹.mulVec b from rfl, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hx : primalFeasible A b x := by
      constructor
      · ext i
        exact (dot_extendBasis e z (A i)).trans (congrFun hBz i)
      · intro j
        change 0 ≤ (∑ k, Pi.single (e k) (z k) : Vec n) j
        rw [Finset.sum_apply]
        apply Finset.sum_nonneg
        intro k _
        by_cases hk : j = e k
        · simpa [Pi.single_apply, hk] using hfeas b hb k
        · simp [hk]
    have hrestricted : x ∘ e = z := by
      ext i
      simp [x, extendBasis, Pi.single_apply, hB.1.eq_iff]
    have hoff (j : Fin n) (hj : j ∉ Set.range e) : x j = 0 := by
      have hne (i : Fin m) : j ≠ e i := fun he => hj ⟨i, he.symm⟩
      simp [x, extendBasis, hne]
    have hcs := lpWeakDualityAndComplementarySlackness A b c x y hx hdual
    have heq : dot b y = dot c x := hcs.2.mpr (by
      intro j
      by_cases hj : j ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hj
        have hi : transposeVec A y (e i) = c (e i) := congrFun htight i
        rw [hi, sub_self, mul_zero]
      · rw [hoff j hj, zero_mul])
    have hvalue : rhsValue A c b = dot b y := by
      apply IsLeast.csInf_eq
      refine ⟨⟨x, hx, heq.symm⟩, ?_⟩
      rintro r ⟨w, hw, rfl⟩
      exact (lpWeakDualityAndComplementarySlackness A b c w y hw hdual).1
    have hbcost : dot c x = dot (c ∘ e) z := dot_extendBasis e z c
    exact And.intro (show ∃ w, primalFeasible A b w ∧ w ∘ e = z ∧
        (∀ j ∉ Set.range e, w j = 0) ∧ dot c w = rhsValue A c b from
      ⟨x, hx, hrestricted, hoff, heq.symm.trans hvalue.symm⟩)
      (And.intro (hvalue.trans (heq.trans hbcost))
        (hvalue.trans (show dot b y = dot y b from dotProduct_comm b y)))
  intro b hb
  obtain ⟨hopt, hbasic, hprice⟩ := certificate b hb
  refine ⟨hopt, hbasic, hprice, ?_⟩
  let L : Vec m →L[ℝ] ℝ := ∑ i, y i • ContinuousLinearMap.proj i
  have hL (v : Vec m) : L v = dot y v := by
    simp [L, dot, smul_eq_mul]
  have hv : HasFDerivAt (rhsValue A c) L b := by
    apply L.hasFDerivAt.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hb] with b' hb'
    exact (certificate b' hb').2.2.trans (hL b').symm
  ext i
  have hline : HasDerivAt (rhsValue A c ∘ Function.update b i) (L (Pi.single i 1)) (b i) :=
    HasFDerivAt.comp_hasDerivAt_of_eq (x := b i) hv (hasDerivAt_update b i (b i)) (by simp)
  change deriv (fun t => rhsValue A c (Function.update b i t)) (b i) = y i
  calc
    _ = L (Pi.single i (1 : ℝ)) := hline.deriv
    _ = y i := by rw [hL]; exact dotProduct_single_one y i

end Optimization.LinearProgramming

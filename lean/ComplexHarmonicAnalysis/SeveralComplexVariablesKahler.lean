module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace ComplexHarmonicAnalysis.SeveralComplexVariablesKahler

open scoped BigOperators

/-!
# Several complex variables and Kähler geometry

This companion records finite algebraic kernels that occur in the chapter: a
rectangular truncation of the scalar geometric-series expansion, the local
four-state Lefschetz representation for one complex coordinate, and explicit
finite monomial-basis counts for the two standard Hodge-number arrays.

These are deliberately finite models. They do not formalize the multivariable
Cauchy integral theorem, convergence of analytic series, Kähler identities on
a manifold, Hodge theory, or the global Hard Lefschetz theorem.
-/

-- BEGIN: p7-skg-thm-polydisc-cauchy
/-- The finite geometric-sum identity used in each coordinate of the polydisc
power-series expansion. This is only a polynomial identity; it contains no
holomorphicity, contour integration, or convergence assertion. -/
@[book_ref "p7-skg-thm-polydisc-cauchy"]
theorem finite_geometric_series_identity (z : ℂ) (N : ℕ) :
    (1 - z) * (∑ k ∈ Finset.range N, z ^ k) = 1 - z ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    calc
      (1 - z) * ((∑ k ∈ Finset.range N, z ^ k) + z ^ N) =
          (1 - z) * (∑ k ∈ Finset.range N, z ^ k) + (1 - z) * z ^ N := by ring
      _ = (1 - z ^ N) + (z ^ N - z ^ (N + 1)) := by rw [ih]; ring
      _ = 1 - z ^ (N + 1) := by ring

/-- The finite rectangular product of scalar geometric series, obtained by
multiplying the coordinatewise polynomial identities. This is a finite model
for the product expansion in the polydisc proof, not the analytic theorem. -/
@[book_ref "p7-skg-thm-polydisc-cauchy"]
theorem finite_product_geometric_series_identity {ι : Type*} [Fintype ι]
    (z : ι → ℂ) (N : ℕ) :
    (∏ i, (1 - z i)) * (∏ i, ∑ k ∈ Finset.range N, (z i) ^ k) =
      ∏ i, (1 - (z i) ^ N) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  exact finite_geometric_series_identity (z i) N
-- END: p7-skg-thm-polydisc-cauchy

-- BEGIN: p7-skg-thm-hard-lefschetz
/-- The four-dimensional coefficient model for the exterior algebra on one
complex coordinate, in the ordered basis `1`, `dz`, `dbarz`, `dz ∧ dbarz`. -/
abbrev OneCoordinateForms := Fin 4 → ℂ

/-- Wedge multiplication by the coordinate Kähler form in the one-coordinate
finite exterior-algebra model. -/
def localLefschetz (v : OneCoordinateForms) : OneCoordinateForms :=
  fun i => if i.val = 3 then v 0 else 0

/-- The lowering operator paired with `localLefschetz` in the finite model. -/
def localDualLefschetz (v : OneCoordinateForms) : OneCoordinateForms :=
  fun i => if i.val = 0 then v 3 else 0

/-- Degree minus one on the four basis vectors of the one-coordinate model. -/
def localDegreeWeight (v : OneCoordinateForms) : OneCoordinateForms :=
  fun i => if i.val = 0 then -v i else if i.val = 3 then v i else 0

/-- The three `sl₂` commutator relations in the one-coordinate exterior-algebra
model. The statement concerns this local four-state representation only; it
does not assert commutation with a Laplacian or Hard Lefschetz on cohomology. -/
@[book_ref "p7-skg-thm-hard-lefschetz"]
theorem oneCoordinate_lefschetz_sl2_relations (v : OneCoordinateForms) :
    localDegreeWeight (localLefschetz v) - localLefschetz (localDegreeWeight v) =
        (2 : ℂ) • localLefschetz v ∧
      localDegreeWeight (localDualLefschetz v) - localDualLefschetz (localDegreeWeight v) =
        (-2 : ℂ) • localDualLefschetz v ∧
      localLefschetz (localDualLefschetz v) - localDualLefschetz (localLefschetz v) =
        localDegreeWeight v := by
  constructor
  · ext i
    fin_cases i
    all_goals simp [localDegreeWeight, localLefschetz]
    all_goals ring
  constructor
  · ext i
    fin_cases i
    all_goals simp [localDegreeWeight, localDualLefschetz]
    all_goals ring
  · ext i
    fin_cases i
    all_goals simp [localDegreeWeight, localLefschetz, localDualLefschetz]
-- END: p7-skg-thm-hard-lefschetz

-- BEGIN: p7-skg-exer-fubini-study-hodge
/-- The finite coordinate-monomial basis for bidegree `(p,q)` forms on an
`n`-dimensional complex torus model: choose `p` holomorphic and `q`
antiholomorphic coordinate directions independently. -/
def torusHodgeMonomialBasis (n p q : ℕ) :
    Finset (Finset (Fin n) × Finset (Fin n)) :=
  Finset.powersetCard p Finset.univ ×ˢ Finset.powersetCard q Finset.univ

/-- The cardinality of the finite constant-form basis model for the torus Hodge
number. The definition counts monomials; identifying them with harmonic forms
uses the constant-coefficient analytic model mentioned in the exercise. -/
def torusHodgeNumberModel (n p q : ℕ) : ℕ :=
  (torusHodgeMonomialBasis n p q).card

/-- Counting the independent holomorphic and antiholomorphic coordinate subsets
gives the familiar binomial-product array in the finite torus model. -/
@[book_ref "p7-skg-exer-fubini-study-hodge"]
theorem torus_hodge_number_model_eq (n p q : ℕ) :
    torusHodgeNumberModel n p q = Nat.choose n p * Nat.choose n q := by
  simp [torusHodgeNumberModel, torusHodgeMonomialBasis]

/-- Hodge symmetry in the finite torus monomial-counting model. -/
@[book_ref "p7-skg-exer-fubini-study-hodge"]
theorem torus_hodge_number_model_symm (n p q : ℕ) :
    torusHodgeNumberModel n p q = torusHodgeNumberModel n q p := by
  simp only [torus_hodge_number_model_eq]
  exact Nat.mul_comm _ _

/-- Serre-duality symmetry of the finite torus binomial model. -/
@[book_ref "p7-skg-exer-fubini-study-hodge"]
theorem torus_hodge_number_model_serre (n p q : ℕ) (hp : p ≤ n) (hq : q ≤ n) :
    torusHodgeNumberModel n p q = torusHodgeNumberModel n (n - p) (n - q) := by
  simp only [torus_hodge_number_model_eq]
  rw [Nat.choose_symm hp, Nat.choose_symm hq]

/-- The finite projective-space cohomology model has one monomial `h^k` for each
`k : Fin (n + 1)`, with bidegree `(k,k)`. The Hodge basis in a fixed bidegree is
the subset of these monomials of that type. -/
def projectiveHodgeMonomialBasis (n p q : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun k => k.val = p ∧ k.val = q)

/-- The dimension count of the diagonal projective-space cohomology model. -/
def projectiveHodgeNumberModel (n p q : ℕ) : ℕ :=
  (projectiveHodgeMonomialBasis n p q).card

/-- In the finite model with basis `1,h,…,h^n` and bidegree `(k,k)`, the
bidegree-`(p,q)` basis is a singleton exactly when `p=q≤n`. This is a
combinatorial model, not a proof of the projective-space Hodge theorem. -/
@[book_ref "p7-skg-exer-fubini-study-hodge"]
theorem projective_hodge_number_model_eq (n p q : ℕ) :
    projectiveHodgeNumberModel n p q = if p = q ∧ p ≤ n then 1 else 0 := by
  by_cases hpq : p = q
  · subst q
    by_cases hp : p ≤ n
    · have hset : projectiveHodgeMonomialBasis n p p = {⟨p, Nat.lt_succ_of_le hp⟩} := by
        ext k
        simp only [projectiveHodgeMonomialBasis, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hkp, _⟩
          apply Fin.ext
          simpa using hkp
        · intro hk
          have hkp : k.val = p := by
            have hk' := congrArg Fin.val hk
            simpa using hk'
          exact ⟨hkp, hkp⟩
      simp [projectiveHodgeNumberModel, hset, hp]
    · have hempty : projectiveHodgeMonomialBasis n p p = ∅ := by
        ext k
        simp only [projectiveHodgeMonomialBasis, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.notMem_empty]
        constructor
        · intro hk
          have hklt : k.val < n + 1 := k.isLt
          omega
        · intro hk
          exact False.elim hk
      simp [projectiveHodgeNumberModel, hempty, hp]
  · have hempty : projectiveHodgeMonomialBasis n p q = ∅ := by
      ext k
      simp only [projectiveHodgeMonomialBasis, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty]
      constructor
      · rintro ⟨hkp, hkq⟩
        exact hpq (hkp.symm.trans hkq)
      · intro hk
        exact False.elim hk
    simp [projectiveHodgeNumberModel, hempty, hpq]
-- END: p7-skg-exer-fubini-study-hodge

end ComplexHarmonicAnalysis.SeveralComplexVariablesKahler


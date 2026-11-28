module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace AlgebraicGeometryAndNumberTheory.SheafCohomologyRiemannRochEtale

open scoped BigOperators

/-!
# Sheaf cohomology, Riemann--Roch, and étale cohomology

The geometric input is isolated in explicit data structures.  The results below prove the
numerical consequences of exactness, Serre duality, canonical-divisor pullback, and the
low-degree characteristic-class formulas without postulating any global theorem as an
unproved constant.
-/

/-- Additivity of Euler characteristic for a short exact sequence of finite-dimensional
vector spaces, expressed by its injective and surjective differentials and exactness at the
middle term. -/
@[book_ref "p10-cre-def-sheaf-cohomology"]
theorem finrank_add_of_short_exact {K A B C : Type*} [Field K]
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hexact : LinearMap.range f = LinearMap.ker g) :
    Module.finrank K A + Module.finrank K C = Module.finrank K B := by
  have hrangeF : Module.finrank K (LinearMap.range f) = Module.finrank K A :=
    LinearMap.finrank_range_of_inj hf
  have hrangeG : Module.finrank K (LinearMap.range g) = Module.finrank K C := by
    rw [LinearMap.range_eq_top.2 hg, finrank_top]
  rw [← hrangeF, ← hrangeG, hexact, add_comm]
  exact LinearMap.finrank_range_add_finrank_ker g

/-- The Euler characteristic of two finite-dimensional cohomology groups. -/
def eulerCharacteristic (h0 h1 : ℤ → ℕ) (d : ℤ) : ℤ := (h0 d : ℤ) - h1 d

/-- Numerical curve-cohomology data: `degree_one_increment` is the Euler-characteristic
change along a degree-one divisor, while `serre_duality` is the dimension identity
`h¹(D) = h⁰(K-D)`. -/
structure CurveRRData where
  genus : ℕ
  canonicalDegree : ℤ
  h0 : ℤ → ℕ
  h1 : ℤ → ℕ
  h0_zero : h0 0 = 1
  genus_eq_h1_zero : genus = h1 0
  serre_duality : ∀ d, h1 d = h0 (canonicalDegree - d)
  degree_one_increment : ∀ d, eulerCharacteristic h0 h1 (d + 1) = eulerCharacteristic h0 h1 d + 1

namespace CurveRRData

variable (C : CurveRRData)

theorem eulerCharacteristic_formula (d : ℤ) :
    eulerCharacteristic C.h0 C.h1 d = d + 1 - (C.genus : ℤ) := by
  have hzero : eulerCharacteristic C.h0 C.h1 0 = 1 - (C.genus : ℤ) := by
    simp [eulerCharacteristic, C.h0_zero, ← C.genus_eq_h1_zero]
  induction d using Int.induction_on with
  | zero => simpa using hzero
  | succ n ih =>
      rw [C.degree_one_increment, ih]
      omega
  | pred n ih =>
      have hstep := C.degree_one_increment (- (n : ℤ) - 1)
      have hstep' : eulerCharacteristic C.h0 C.h1 (-(n : ℤ)) =
          eulerCharacteristic C.h0 C.h1 (-(n : ℤ) - 1) + 1 := by
        simpa using hstep
      have hprev : eulerCharacteristic C.h0 C.h1 (-(n : ℤ) - 1) =
          eulerCharacteristic C.h0 C.h1 (-(n : ℤ)) - 1 := by omega
      rw [hprev, ih]
      omega

/-- Algebraic Riemann--Roch for a curve, obtained by iterating the degree-one Euler
characteristic increment and then applying Serre duality. -/
@[book_ref "p10-cre-thm-riemann-roch"]
theorem riemann_roch (d : ℤ) :
    (C.h0 d : ℤ) - C.h0 (C.canonicalDegree - d) = d + 1 - (C.genus : ℤ) := by
  rw [← C.serre_duality d]
  exact C.eulerCharacteristic_formula d

/-- The canonical divisor has degree `2g - 2`, deduced from the curve Riemann--Roch
identity, `h⁰(O_C)=1`, and Serre duality at the trivial divisor. -/
@[book_ref "p10-cre-cor-deg-canonical"]
theorem canonical_degree : C.canonicalDegree = 2 * (C.genus : ℤ) - 2 := by
  have hcanonical : C.h0 C.canonicalDegree = C.genus := by
    calc
      C.h0 C.canonicalDegree = C.h1 0 := by simpa using (C.serre_duality 0).symm
      _ = C.genus := C.genus_eq_h1_zero.symm
  have hrr := C.riemann_roch C.canonicalDegree
  have hdegree : (C.genus : ℤ) - 1 = C.canonicalDegree + 1 - (C.genus : ℤ) := by
    simpa [hcanonical, C.h0_zero] using hrr
  omega

end CurveRRData

/-- The canonical-divisor degree relation for a finite map of smooth projective curves.
The field `canonical_pullback` records the divisor identity `K_C = f* K_C' + R`; the
formula below derives Riemann--Hurwitz from it and the canonical degree formulas. -/
structure CurveCoverData where
  sourceGenus : ℤ
  targetGenus : ℤ
  degree : ℤ
  ramificationDegree : ℤ
  sourceCanonicalDegree : ℤ
  targetCanonicalDegree : ℤ
  source_canonical_degree : sourceCanonicalDegree = 2 * sourceGenus - 2
  target_canonical_degree : targetCanonicalDegree = 2 * targetGenus - 2
  canonical_pullback : sourceCanonicalDegree = degree * targetCanonicalDegree + ramificationDegree

/-- Riemann--Hurwitz in genus form, obtained by taking degrees in the canonical pullback
formula. -/
@[book_ref "p10-cre-thm-riemann-hurwitz"]
theorem riemann_hurwitz (f : CurveCoverData) :
    2 * f.sourceGenus - 2 = f.degree * (2 * f.targetGenus - 2) + f.ramificationDegree := by
  calc
    2 * f.sourceGenus - 2 = f.sourceCanonicalDegree := f.source_canonical_degree.symm
    _ = f.degree * f.targetCanonicalDegree + f.ramificationDegree := f.canonical_pullback
    _ = f.degree * (2 * f.targetGenus - 2) + f.ramificationDegree := by
      rw [f.target_canonical_degree]

/-- Adjunction for a smooth plane curve implies its classical degree--genus formula. -/
@[book_ref "p10-cre-exer-plane-curve-genus"]
theorem plane_curve_genus_from_adjunction {d g : ℚ}
    (hadjunction : 2 * g - 2 = d * (d - 3)) :
    g = ((d - 1) * (d - 2)) / 2 := by
  nlinarith [hadjunction]

/-- The Chow ring presentation `ℤ[H]/(H^(n+1))` for projective `n`-space. -/
@[book_ref "p10-cre-def-chow-ring"]
abbrev ProjectiveSpaceChowRing (n : ℕ) :=
  Polynomial ℤ ⧸ Ideal.span ({(Polynomial.X : Polynomial ℤ) ^ (n + 1)} : Set (Polynomial ℤ))

/-- The hyperplane class in the projective-space Chow ring. -/
noncomputable def hyperplaneClass (n : ℕ) : ProjectiveSpaceChowRing n :=
  Ideal.Quotient.mk _ Polynomial.X

/-- The defining Chow relation `H^(n+1)=0`. -/
@[book_ref "p10-cre-def-chow-ring"]
theorem hyperplane_power_eq_zero (n : ℕ) : hyperplaneClass n ^ (n + 1) = 0 := by
  change Ideal.Quotient.mk _ ((Polynomial.X : Polynomial ℤ) ^ (n + 1)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (by simp)

/-- The total Chern polynomial of a split bundle with a list of formal Chern roots. -/
noncomputable def totalChernPolynomial {R : Type*} [CommRing R] : List R → Polynomial R
  | [] => 1
  | root :: roots => (1 + Polynomial.C root * Polynomial.X) * totalChernPolynomial roots

/-- Concatenating Chern roots multiplies total Chern polynomials: the formal-root Whitney
sum identity. -/
@[book_ref "p10-cre-prop-splitting-whitney"]
theorem totalChernPolynomial_append {R : Type*} [CommRing R] (roots₁ roots₂ : List R) :
    totalChernPolynomial (roots₁ ++ roots₂) =
      totalChernPolynomial roots₁ * totalChernPolynomial roots₂ := by
  induction roots₁ with
  | nil => simp [totalChernPolynomial]
  | cons root roots ih =>
      simp [totalChernPolynomial, ih, mul_assoc]

/-- A Chow class truncated above codimension two, represented by its three graded pieces. -/
structure ChowClassUpToTwo where
  degreeZero : ℚ
  degreeOne : ℚ
  degreeTwo : ℚ

/-- Multiplication in a graded ring, truncated after codimension two. -/
def truncatedChowProduct (a b : ChowClassUpToTwo) : ChowClassUpToTwo :=
  ⟨a.degreeZero * b.degreeZero,
    a.degreeZero * b.degreeOne + a.degreeOne * b.degreeZero,
    a.degreeZero * b.degreeTwo + a.degreeOne * b.degreeOne + a.degreeTwo * b.degreeZero⟩

/-- Degree-one Todd class of a curve with tangent first Chern number `c₁`. -/
def curveToddClass (c₁ : ℚ) : ChowClassUpToTwo := ⟨1, c₁ / 2, 0⟩

/-- Chern character of a line bundle of degree `d`, through codimension two. -/
def lineBundleChernCharacter (d : ℚ) : ChowClassUpToTwo := ⟨1, d, d ^ 2 / 2⟩

/-- Todd class of a surface through codimension two. -/
def surfaceToddClass (c₁ c₂ : ℚ) : ChowClassUpToTwo := ⟨1, c₁ / 2, (c₁ ^ 2 + c₂) / 12⟩

/-- Multiplying the line-bundle Chern character by the curve Todd class gives the
Riemann--Roch degree `deg(D)+1-g` when `deg(T_C)=2-2g`. -/
@[book_ref "p10-cre-rem-hrr-low-dim"]
theorem curve_hrr_todd_identity {d g c₁ : ℚ} (hc₁ : c₁ = 2 - 2 * g) :
    (truncatedChowProduct (lineBundleChernCharacter d) (curveToddClass c₁)).degreeOne = d + 1 - g := by
  simp [truncatedChowProduct, lineBundleChernCharacter, curveToddClass, hc₁]
  ring

/-- The degree-two Todd component gives Noether's `((c₁)^2+c₂)/12` expression. -/
@[book_ref "p10-cre-rem-hrr-low-dim"]
theorem noether_todd_identity (c₁ c₂ : ℚ) :
    12 * (surfaceToddClass c₁ c₂).degreeTwo = c₁ ^ 2 + c₂ := by
  change 12 * ((c₁ ^ 2 + c₂) / 12) = c₁ ^ 2 + c₂
  field_simp

/-- The projective `n`-space over `K`, realized as the projectivization of the `(n+1)`-dimensional
coordinate vector space. -/
abbrev ProjectiveSpacePoints (K : Type*) [DivisionRing K] (n : ℕ) :=
  Projectivization K (Fin (n + 1) → K)

/-- The finite-field point count of projective space, as a geometric sum in the cardinality of
the base field. -/
@[book_ref "p10-cre-thm-weil-conjectures"]
theorem projectiveSpace_point_count {K : Type*} [Field K] [Finite K] (n : ℕ) :
    Nat.card (ProjectiveSpacePoints K n) =
      ∑ i ∈ Finset.range (n + 1), Nat.card K ^ i := by
  exact Projectivization.card_of_finrank K (Fin (n + 1) → K) (by simp)

/-- The factorized Hasse--Weil zeta function of projective space, regarded as a rational
function in the formal variable `T`. -/
@[book_ref "p10-cre-def-zeta-function"]
noncomputable def projectiveSpaceZeta (q : ℕ) (n : ℕ) : RatFunc ℚ :=
  (∏ i : Fin (n + 1), (1 - algebraMap ℚ (RatFunc ℚ) ((q : ℚ) ^ i.val) * RatFunc.X))⁻¹

/-- The projective-space zeta function is rational and factors into its Frobenius eigenvalue
factors, one for each `H^(2i)` summand. -/
@[book_ref "p10-cre-thm-weil-conjectures"]
theorem projectiveSpace_zeta_product (q : ℕ) (n : ℕ) :
    projectiveSpaceZeta q n = ∏ i : Fin (n + 1), (1 - algebraMap ℚ (RatFunc ℚ) ((q : ℚ) ^ i.val) * RatFunc.X)⁻¹ := by
  simp only [projectiveSpaceZeta, ← Finset.prod_inv_distrib]
/-- Alternating sum of a finite sequence of rational traces. -/
def alternatingTraceSum (n : ℕ) (traceValue : ℕ → ℚ) : ℚ :=
  ∑ i ∈ Finset.range (n + 1), (-1 : ℚ) ^ i * traceValue i

theorem alternatingBoundaryTraceSum (n : ℕ) (boundaryTrace : ℕ → ℚ) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℚ) ^ i * (boundaryTrace i + boundaryTrace (i + 1)) =
      boundaryTrace 0 + (-1 : ℚ) ^ n * boundaryTrace (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

/-- Alternating traces on a finite split cochain complex agree with the alternating traces
on cohomology: the boundary traces cancel in adjacent degrees.  The splitting hypothesis is
the trace-level consequence of decomposing each cochain group into boundaries and cohomology. -/
@[book_ref "p10-cre-thm-grothendieck-lefschetz"]
theorem grothendieck_lefschetz_alternating_trace {n : ℕ}
    (cochainTrace cohomologyTrace boundaryTrace : ℕ → ℚ)
    (hsplit : ∀ i, i ≤ n → cochainTrace i =
      cohomologyTrace i + (boundaryTrace i + boundaryTrace (i + 1)))
    (hboundary_zero : boundaryTrace 0 = 0)
    (hboundary_top : boundaryTrace (n + 1) = 0) :
    alternatingTraceSum n cochainTrace = alternatingTraceSum n cohomologyTrace := by
  have hsum :
      ∑ i ∈ Finset.range (n + 1), (-1 : ℚ) ^ i * cochainTrace i =
        (∑ i ∈ Finset.range (n + 1), (-1 : ℚ) ^ i * cohomologyTrace i) +
          ∑ i ∈ Finset.range (n + 1), (-1 : ℚ) ^ i * (boundaryTrace i + boundaryTrace (i + 1)) := by
    calc
      _ = ∑ i ∈ Finset.range (n + 1),
          (-1 : ℚ) ^ i * (cohomologyTrace i + (boundaryTrace i + boundaryTrace (i + 1))) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hsplit i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
      _ = _ := by simp only [mul_add, Finset.sum_add_distrib]
  have hboundary :
      ∑ i ∈ Finset.range (n + 1), (-1 : ℚ) ^ i * (boundaryTrace i + boundaryTrace (i + 1)) = 0 := by
    have h := alternatingBoundaryTraceSum n boundaryTrace
    rw [hboundary_zero, hboundary_top] at h
    simpa using h
  unfold alternatingTraceSum
  rw [hsum, hboundary]
  simp

/-- The trace of a block-diagonal endomorphism is the sum of the traces on its summands,
the finite-dimensional linear-algebra identity underlying alternating cohomological trace
formulas. -/
@[book_ref "p10-cre-thm-grothendieck-lefschetz"]
theorem trace_additive_on_direct_sum {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : V →ₗ[K] V) (g : W →ₗ[K] W) :
    LinearMap.trace K (V × W) (LinearMap.prodMap f g) =
      LinearMap.trace K V f + LinearMap.trace K W g := by
  exact LinearMap.trace_prodMap' f g

end AlgebraicGeometryAndNumberTheory.SheafCohomologyRiemannRochEtale
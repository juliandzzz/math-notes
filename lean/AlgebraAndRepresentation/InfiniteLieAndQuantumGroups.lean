module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace AlgebraAndRepresentation.InfiniteLieAndQuantumGroups

open LieModule.Cohomology WithConv
open scoped RingTheory.LinearMap

/-- Alternating bilinear forms on a complex Lie algebra with values in a trivial one-dimensional module.
The alternating condition is part of Mathlib's `twoCochain` type; over `ℂ` it is equivalent to skew-symmetry. -/
@[book_ref "p4-il-prop-cocycle"]
abbrev CentralExtensionCochains (L : Type*) [LieRing L] [LieAlgebra ℂ L] :=
  LieModule.Cohomology.twoCochain ℂ L (TrivialLieModule ℂ L ℂ)

/-- Lie 2-cocycles for the trivial scalar module, as a submodule of alternating cochains. -/
@[book_ref "p4-il-prop-cocycle"]
abbrev CentralExtensionCocycles (L : Type*) [LieRing L] [LieAlgebra ℂ L] :=
  LieModule.Cohomology.twoCocycle ℂ L (TrivialLieModule ℂ L ℂ)

/-- The cyclic cocycle identity for a bilinear alternating form with trivial coefficients.
By the `twoCochain` domain, bilinearity and alternation are already required. -/
@[book_ref "p4-il-prop-cocycle"]
def IsCentralLieTwoCocycle {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (ω : CentralExtensionCochains L) : Prop :=
  ∀ x y z, ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y = 0

/-- For trivial coefficients, the cocycle identity is exactly the condition that the scalar
central-extension bracket satisfies Jacobi. The model uses Mathlib's split extension by a trivial
one-dimensional module; the note's full classification of arbitrary extensions is not asserted here. -/
@[book_ref "p4-il-prop-cocycle"]
theorem centralExtension_cocycle_iff {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (ω : CentralExtensionCochains L) :
    IsCentralLieTwoCocycle ω ↔ ω ∈ CentralExtensionCocycles L := by
  have hmem : ω ∈ CentralExtensionCocycles L ↔
      ∀ x y z, ω x ⁅y, z⁆ = ω ⁅x, y⁆ z + ω y ⁅x, z⁆ := by
    simpa [CentralExtensionCocycles] using
      (LieModule.Cohomology.mem_twoCocycle_iff_of_trivial (R := ℂ) (L := L)
        (M := TrivialLieModule ℂ L ℂ) ω)
  constructor
  · intro hcyc
    apply hmem.mpr
    intro x y z
    have hskew₁ : ω ⁅y, z⁆ x = -ω x ⁅y, z⁆ := by
      have hs := LieModule.Cohomology.twoCochain_skew ω ⁅y, z⁆ x
      calc
        ω ⁅y, z⁆ x = -(-ω ⁅y, z⁆ x) := by simp
        _ = -ω x ⁅y, z⁆ := by rw [hs]
    have hbracket : ⁅z, x⁆ = -⁅x, z⁆ := by
      exact (lie_skew (x := z) (y := x)).symm
    have hskew₂ : ω ⁅z, x⁆ y = ω y ⁅x, z⁆ := by
      calc
        ω ⁅z, x⁆ y = ω (-⁅x, z⁆) y := by rw [hbracket]
        _ = -ω ⁅x, z⁆ y := by simp only [map_neg, LinearMap.neg_apply]
        _ = ω y ⁅x, z⁆ := LieModule.Cohomology.twoCochain_skew ω ⁅x, z⁆ y
    have h0 : ω ⁅x, y⁆ z - ω x ⁅y, z⁆ + ω y ⁅x, z⁆ = 0 := by
      calc
        ω ⁅x, y⁆ z - ω x ⁅y, z⁆ + ω y ⁅x, z⁆ =
            ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y := by rw [hskew₁, hskew₂]; abel
        _ = 0 := hcyc x y z
    calc
      ω x ⁅y, z⁆ = ω x ⁅y, z⁆ + 0 := by simp
      _ = ω x ⁅y, z⁆ + (ω ⁅x, y⁆ z - ω x ⁅y, z⁆ + ω y ⁅x, z⁆) :=
        congrArg (fun t => ω x ⁅y, z⁆ + t) h0.symm
      _ = ω ⁅x, y⁆ z + ω y ⁅x, z⁆ := by abel
  · intro hmem' x y z
    have hstd := hmem.mp hmem'
    have hskew₁ : ω ⁅y, z⁆ x = -ω x ⁅y, z⁆ := by
      have hs := LieModule.Cohomology.twoCochain_skew ω ⁅y, z⁆ x
      calc
        ω ⁅y, z⁆ x = -(-ω ⁅y, z⁆ x) := by simp
        _ = -ω x ⁅y, z⁆ := by rw [hs]
    have hbracket : ⁅z, x⁆ = -⁅x, z⁆ := by
      exact (lie_skew (x := z) (y := x)).symm
    have hskew₂ : ω ⁅z, x⁆ y = ω y ⁅x, z⁆ := by
      calc
        ω ⁅z, x⁆ y = ω (-⁅x, z⁆) y := by rw [hbracket]
        _ = -ω ⁅x, z⁆ y := by simp only [map_neg, LinearMap.neg_apply]
        _ = ω y ⁅x, z⁆ := LieModule.Cohomology.twoCochain_skew ω ⁅x, z⁆ y
    calc
      ω ⁅x, y⁆ z + ω ⁅y, z⁆ x + ω ⁅z, x⁆ y =
          ω ⁅x, y⁆ z - ω x ⁅y, z⁆ + ω y ⁅x, z⁆ := by rw [hskew₁, hskew₂]; abel
      _ = 0 := by rw [hstd x y z]; abel

/-- The split central extension associated to a scalar-valued Lie 2-cocycle.
Its bracket is the standard cocycle deformation on the direct product, as implemented by
`LieAlgebra.ofTwoCocycle`; the central coefficient module is explicitly trivial. -/
@[book_ref "p4-il-prop-cocycle"]
abbrev centralExtension {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (c : CentralExtensionCocycles L) := LieAlgebra.ofTwoCocycle c

/-- In the split model the bracket is `([x₁,y₁], ω(x₁,y₁))`, independent of the central
coordinates. Thus cocycle membership produces the Lie algebra bracket described in the note. -/
@[book_ref "p4-il-prop-cocycle"]
theorem centralExtension_bracket_formula {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (c : CentralExtensionCocycles L) (x y : centralExtension c) :
    ⁅x, y⁆ = LieAlgebra.ofProd c
      (⁅x.carrier.1, y.carrier.1⁆,
        (c : L →ₗ[ℂ] L →ₗ[ℂ] TrivialLieModule ℂ L ℂ) x.carrier.1 y.carrier.1) := by
  simpa [centralExtension, LieAlgebra.ofProd, trivial_lie_zero] using
    (LieAlgebra.bracket_ofTwoCocycle (R := ℂ) (M := TrivialLieModule ℂ L ℂ) (c := c) x y)

/-- If two split scalar central extensions differ by the coboundary of a specified one-cochain,
Mathlib's translation map gives a Lie algebra equivalence. This is the forward direction for
split models; no classification of arbitrary extensions or converse is claimed. -/
@[book_ref "p4-il-prop-cocycle"]
def centralExtensions_equiv_of_coboundary {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    (c c' : CentralExtensionCocycles L)
    (f : LieModule.Cohomology.oneCochain ℂ L (TrivialLieModule ℂ L ℂ))
    (h : c' = c + LieModule.Cohomology.d₁₂ ℂ L (TrivialLieModule ℂ L ℂ) f) :
    centralExtension c ≃ₗ⁅ℂ⁆ centralExtension c' :=
  LieAlgebra.LieEquiv.ofCoboundary (c := c) c' f h

/-- The Witt basis bracket structure constant in `[d_m,d_n]=(m-n)d_(m+n)`. -/
@[book_ref "p4-il-def-virasoro-km"]
def wittBracketCoefficient (m n : ℤ) : ℤ := m - n

/-- Jacobi for the Witt basis bracket, checked on its structure constants. -/
@[book_ref "p4-il-def-virasoro-km"]
theorem wittBracketCoefficient_jacobi (m n r : ℤ) :
    wittBracketCoefficient m n * wittBracketCoefficient (m + n) r +
      wittBracketCoefficient n r * wittBracketCoefficient (n + r) m +
      wittBracketCoefficient r m * wittBracketCoefficient (r + m) n = 0 := by
  simp only [wittBracketCoefficient]
  ring

/-- The Virasoro central-term coefficient `(m^3-m) δ_(m+n,0)` on complex Witt modes. -/
@[book_ref "p4-il-def-virasoro-km"]
def virasoroCocycle (m n : ℤ) : ℂ :=
  if m + n = 0 then (m : ℂ) ^ 3 - (m : ℂ) else 0

/-- The mode-level coboundary `f([d_m,d_n])` for a linear functional specified on Witt modes. -/
@[book_ref "p4-il-exer-vir-cocycle"]
def wittModeCoboundary (f : ℤ → ℂ) (m n : ℤ) : ℂ :=
  ((m - n : ℤ) : ℂ) * f (m + n)

/-- The linear central term `α m δ_(m+n,0)` appearing in the Witt cocycle exercise. -/
@[book_ref "p4-il-exer-vir-cocycle"]
def virasoroLinearTerm (α : ℂ) (m n : ℤ) : ℂ :=
  if m + n = 0 then α * (m : ℂ) else 0

/-- The Virasoro coefficient is a Lie 2-cocycle on Witt basis modes.
The identity is stated in structure-constant form, so it is a scalar-level verification rather
than a construction of the full derivation algebra of Laurent polynomials. -/
@[book_ref "p4-il-exer-vir-cocycle"]
theorem virasoroCocycle_identity (m n r : ℤ) :
    ((m - n : ℤ) : ℂ) * virasoroCocycle (m + n) r +
      ((n - r : ℤ) : ℂ) * virasoroCocycle (n + r) m +
      ((r - m : ℤ) : ℂ) * virasoroCocycle (r + m) n = 0 := by
  by_cases h : m + n + r = 0
  · have hr : r = -(m + n) := by omega
    subst r
    simp [virasoroCocycle]
    ring
  · have h₁ : m + n + r ≠ 0 := h
    have h₂ : n + r + m ≠ 0 := by omega
    have h₃ : r + m + n ≠ 0 := by omega
    simp [virasoroCocycle, h₁, h₂, h₃]

/-- Every linear Virasoro term `α m δ_(m+n,0)` is a coboundary.
The witness is supported on the zero mode and takes value `α/2`, matching the convention
`ω_f(X,Y)=f([X,Y])`; this is valid because the scalar field is `ℂ`. -/
@[book_ref "p4-il-exer-vir-cocycle"]
theorem virasoroLinearTerm_isCoboundary (α : ℂ) :
    ∃ f : ℤ → ℂ, ∀ m n, wittModeCoboundary f m n = virasoroLinearTerm α m n := by
  refine ⟨fun k => if k = 0 then α / 2 else 0, ?_⟩
  intro m n
  by_cases h : m + n = 0
  · have hn : n = -m := by omega
    subst n
    simp [wittModeCoboundary, virasoroLinearTerm, h]
    field_simp
    ring
  · simp [wittModeCoboundary, virasoroLinearTerm, h]

/-- The endomorphism space of a Hopf algebra with its convolution product. -/
@[book_ref "p4-il-def-hopf"]
abbrev HopfConvolution (R A : Type*) [CommSemiring R] [Semiring A] [HopfAlgebra R A] :=
  WithConv (A →ₗ[R] A)

/-- Coassociativity of the coproduct and associativity of multiplication make convolution associative.
Together with the displayed counit unit, this is the monoid structure on `HopfConvolution R A`. -/
@[book_ref "p4-il-def-hopf"]
theorem hopfConvolution_mul_assoc (R A : Type*) [CommSemiring R] [Semiring A]
    [HopfAlgebra R A] (f g h : HopfConvolution R A) : (f * g) * h = f * (g * h) :=
  mul_assoc _ _ _

/-- The counit map is a left unit for convolution. -/
@[book_ref "p4-il-def-hopf"]
theorem hopfConvolution_one_mul (R A : Type*) [CommSemiring R] [Semiring A]
    [HopfAlgebra R A] (f : HopfConvolution R A) : (1 : HopfConvolution R A) * f = f :=
  one_mul f

/-- The counit map is a right unit for convolution. -/
@[book_ref "p4-il-def-hopf"]
theorem hopfConvolution_mul_one (R A : Type*) [CommSemiring R] [Semiring A]
    [HopfAlgebra R A] (f : HopfConvolution R A) : f * (1 : HopfConvolution R A) = f :=
  mul_one f

/-- Pointwise convolution is multiplication after applying the tensor product of the two maps
to the comultiplication. This is the finite Sweedler-sum formula in tensor form. -/
@[book_ref "p4-il-def-hopf"]
theorem hopfConvolution_apply (R A : Type*) [CommSemiring R] [Semiring A]
    [HopfAlgebra R A] (f g : HopfConvolution R A) (a : A) :
    (f * g) a = LinearMap.mul' R A (TensorProduct.map f.ofConv g.ofConv (Coalgebra.comul a)) := by
  rfl

/-- The convolution unit is the unit map composed with the counit. -/
@[book_ref "p4-il-def-hopf"]
theorem hopfConvolution_one_apply (R A : Type*) [CommSemiring R] [Semiring A]
    [HopfAlgebra R A] (a : A) :
    (1 : HopfConvolution R A) a = algebraMap R A (Coalgebra.counit a) := rfl

/-- Any left convolution inverse of the identity is the Hopf antipode, hence it is unique.
Only the left-inverse hypothesis is needed, since the Hopf antipode is already a two-sided inverse. -/
@[book_ref "p4-il-prop-antipode"]
theorem antipode_unique (R A : Type*) [CommSemiring R] [Semiring A] [HopfAlgebra R A]
    (T : A →ₗ[R] A)
    (h : toConv T * toConv (LinearMap.id : A →ₗ[R] A) = 1) :
    T = HopfAlgebra.antipode R :=
  HopfAlgebra.eq_antipode_of_convMul_id_eq_one (R := R) (f := T) h

/-- The Hopf antipode fixes the multiplicative unit. -/
@[book_ref "p4-il-prop-antipode"]
theorem antipode_one (R A : Type*) [CommSemiring R] [Semiring A] [HopfAlgebra R A] :
    HopfAlgebra.antipode R (1 : A) = 1 := HopfAlgebra.antipode_one

/-- The Hopf antipode reverses multiplication: `S(ab)=S(b)S(a)`. -/
@[book_ref "p4-il-prop-antipode"]
theorem antipode_mul_antidistrib (R A : Type*) [CommSemiring R] [Semiring A]
    [HopfAlgebra R A] (a b : A) :
    HopfAlgebra.antipode R (a * b) = HopfAlgebra.antipode R b * HopfAlgebra.antipode R a :=
  HopfAlgebra.antipode_mul_antidistrib a b

/-- Two standard evaluations of `(id ⊗ Δᵒᵖ)(R)` in a group of invertible tensor-cube elements.
The first is the quasitriangular conjugation identity and the second comes from flipping tensor
legs and `(id ⊗ Δ)(R)=R₁₃R₁₂`. This record explicitly assumes those two consequences rather than
encoding the ambient Hopf algebra, its tensor products, and coproduct maps. -/
@[book_ref "p4-il-thm-qtr-ybe"]
structure QuasitriangularRExpansions (G : Type*) [Group G] (r12 r13 r23 : G) where
  commonValue : G
  quasitriangularExpansion : commonValue = r23 * r13 * r12 * r23⁻¹
  flippedExpansion : commonValue = r12 * r13

/-- The quasitriangular expansions imply the quantum Yang–Baxter equation in the group of
invertible tensor-cube elements. -/
@[book_ref "p4-il-thm-qtr-ybe"]
theorem quasitriangular_yang_baxter {G : Type*} [Group G] {r12 r13 r23 : G}
    (h : QuasitriangularRExpansions G r12 r13 r23) :
    r12 * r13 * r23 = r23 * r13 * r12 := by
  calc
    r12 * r13 * r23 = h.commonValue * r23 := by rw [h.flippedExpansion]
    _ = (r23 * r13 * r12 * r23⁻¹) * r23 := by rw [h.quasitriangularExpansion]
    _ = r23 * r13 * r12 := by group

end AlgebraAndRepresentation.InfiniteLieAndQuantumGroups

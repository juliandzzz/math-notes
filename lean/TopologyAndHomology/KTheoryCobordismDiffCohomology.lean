module

public import Mathlib
public import Mathlib.RingTheory.PowerSeries.Exp
public meta import WebMeta

@[expose] public section
namespace TopologyAndHomology.KTheoryCobordismDiffCohomology

/-!
Algebraic models for the constructions in the topological K-theory,
cobordism, and differential-cohomology chapter.
-/

/-- Additive topological K-theory's Grothendieck completion, encoded as the
multiplicative localization of the additive monoid. -/
@[book_ref "p5-kcd-def-ktheory"]
abbrev additiveGrothendieckGroup (M : Type*) [AddCommMonoid M] :=
  Algebra.GrothendieckGroup (Multiplicative M)

/-- The universal mapping property of the Grothendieck group. Multiplicative
wrappers encode the additive monoid and group homomorphisms without changing
their underlying elements. -/
@[book_ref "p5-kcd-prop-grothendieck"]
noncomputable def grothendieckUniversalProperty
    (M A : Type*) [AddCommMonoid M] [AddCommGroup A] :
    (Multiplicative M →* Multiplicative A) ≃
      (additiveGrothendieckGroup M →* Multiplicative A) :=
  Algebra.GrothendieckGroup.lift

/-- In a cancellative commutative monoid, the canonical map into the
Grothendieck group is injective. -/
@[book_ref "p5-kcd-prop-grothendieck"]
theorem grothendieck_inclusion_injective
    (M : Type*) [AddCancelCommMonoid M] :
    Function.Injective (Algebra.GrothendieckGroup.of (M := Multiplicative M)) :=
  Algebra.GrothendieckGroup.of_injective

/-- Equality in group completion is equivalent to stable equality for a
cancellative commutative monoid. The multiplicative notation on `M` encodes
its original addition. -/
@[book_ref "p5-kcd-prop-grothendieck"]
theorem grothendieck_equality_iff_stable
    {M : Type*} [AddCancelCommMonoid M] (x y : M) :
    Algebra.GrothendieckGroup.of (M := Multiplicative M) x =
      Algebra.GrothendieckGroup.of (M := Multiplicative M) y ↔
      ∃ c : M, x + c = y + c := by
  constructor
  · intro h
    have hxy : x = y := grothendieck_inclusion_injective M h
    exact ⟨0, by simp [hxy]⟩
  · rintro ⟨c, h⟩
    have h' : c + x = c + y := by simpa [add_comm] using h
    have hxy : x = y := add_left_cancel h'
    exact congrArg (Algebra.GrothendieckGroup.of (M := Multiplicative M)) hxy

/-- A degree indexed only by residues modulo two is unchanged by a
two-degree shift, the indexing algebra underlying complex Bott periodicity. -/
@[book_ref "p5-kcd-thm-bott"]
theorem complex_bott_degree_indexing (n : ℤ) :
    ((n + 2 : ℤ) : ZMod 2) = (n : ZMod 2) := by
  push_cast
  simp
  exact ZMod.natCast_self 2

/-- A degree indexed only by residues modulo eight is unchanged by an
eight-degree shift, the real Bott-periodicity indexing pattern. -/
@[book_ref "p5-kcd-thm-bott"]
theorem real_bott_degree_indexing (n : ℤ) :
    ((n + 8 : ℤ) : ZMod 8) = (n : ZMod 8) := by
  push_cast
  simp
  exact ZMod.natCast_self 8

/-- The formal Chern character of a single Chern root, represented by
the exponential power series after rescaling its variable. -/
@[book_ref "p5-kcd-def-chern-char"]
noncomputable def formalChernRoot (x : ℚ) : PowerSeries ℚ :=
  PowerSeries.rescale x (PowerSeries.exp ℚ)

/-- The exponential Chern-root assignment turns addition of roots into
multiplication of their formal Chern characters. -/
@[book_ref "p5-kcd-prop-ch-ring"]
theorem formalChernRoot_add (x y : ℚ) :
    formalChernRoot x * formalChernRoot y = formalChernRoot (x + y) := by
  exact PowerSeries.exp_mul_exp_eq_exp_add x y

private theorem neg_self_zmodTwo (x : ZMod 2) : -x = x := by
  have hdouble : x + x = 0 := by
    calc
      x + x = (2 : ZMod 2) * x := by rw [two_mul]
      _ = 0 := by
        have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
        rw [htwo, zero_mul]
  have h := congrArg (fun t : ZMod 2 => -x + t) hdouble
  simp


/-- In the mod-two coefficient ring, the degree-one and degree-two
Whitney-product equations force the tangent/normal Stiefel--Whitney
relations used to exchange Pin signs. -/
@[book_ref "p5-kcd-lem-pin-sw"]
theorem pin_tangent_normal_stiefel_whitney
    (w₁ w₂ v₁ v₂ : ZMod 2)
    (h₁ : w₁ + v₁ = 0)
    (h₂ : w₂ + w₁ * v₁ + v₂ = 0) :
    v₁ = w₁ ∧ v₂ = w₂ + w₁ ^ 2 := by
  have hvNeg : v₁ = -w₁ := by linear_combination h₁
  have hv₁ : v₁ = w₁ := hvNeg.trans (neg_self_zmodTwo w₁)
  refine ⟨hv₁, ?_⟩
  have hvNeg₂ : v₂ = -(w₂ + w₁ * w₁) := by
    have h₂' := h₂
    rw [hv₁] at h₂'
    linear_combination h₂'
  simpa [pow_two, add_comm, add_left_comm, add_assoc] using hvNeg₂

/-- Integer multiples give all additive characters out of the infinite
cyclic group. -/
def integerMultipleHom {A : Type*} [AddCommGroup A]
    (x : A) : ℤ →+ A where
  toFun n := n • x
  map_zero' := by simp
  map_add' m n := by simp [add_zsmul]

/-- Characters of a cyclic group of order `n` are exactly the `n`-torsion
elements of their target. This is the cyclic Pontryagin-dual calculation
appearing in the torsion part of Anderson duality. -/
@[book_ref "p5-kcd-prop-anderson-ucs"]
noncomputable def cyclicCharacterEquiv (n : ℕ) (A : Type*) [AddCommGroup A] :
    (ZMod n →+ A) ≃ {x : A // n • x = 0} where
  toFun f := ⟨f 1, by
    simpa using (map_nsmul f n (1 : ZMod n)).symm⟩
  invFun x := ZMod.lift n ⟨integerMultipleHom x.1, by
    simpa [integerMultipleHom] using x.2⟩
  left_inv f := by
    ext z
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
    simp only [ZMod.lift_coe, integerMultipleHom]
    change m • f 1 = f (m : ZMod n)
    rw [← map_zsmul f m (1 : ZMod n)]
    simp
  right_inv x := by
    apply Subtype.ext
    dsimp
    rw [show (1 : ZMod n) = ((1 : ℤ) : ZMod n) by simp]
    rw [ZMod.lift_coe]
    simp [integerMultipleHom]

/-- The rational quotient by integer periods, used to record holonomy
values of a differential character. -/
@[book_ref "p5-kcd-def-cs"]
abbrev RationalModuloIntegers := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

def rationalModuloIntegers : ℚ →+ RationalModuloIntegers :=
  QuotientAddGroup.mk' _

/-- A three-term portion of a chain complex, with its square-zero law. -/
structure DegreeChain (C₂ C₁ C₀ : Type*)
    [AddCommGroup C₂] [AddCommGroup C₁] [AddCommGroup C₀] where
  boundary : C₂ →+ C₁
  lowerBoundary : C₁ →+ C₀
  boundary_squared : lowerBoundary.comp boundary = 0

/-- The boundary of a chain is a cycle, by the chain-complex law. -/
def DegreeChain.boundaryCycle {C₂ C₁ C₀ : Type*}
    [AddCommGroup C₂] [AddCommGroup C₁] [AddCommGroup C₀]
    (C : DegreeChain C₂ C₁ C₀) (c : C₂) : C.lowerBoundary.ker := by
  refine ⟨C.boundary c, ?_⟩
  change C.lowerBoundary (C.boundary c) = 0
  exact DFunLike.congr_fun C.boundary_squared c

/-- The algebraic differential-character data consists of a character
on cycles and a curvature functional whose boundary values are its
holonomies modulo integral periods. -/
@[book_ref "p5-kcd-def-cs"]
structure DifferentialCharacter {C₂ C₁ C₀ : Type*}
    [AddCommGroup C₂] [AddCommGroup C₁] [AddCommGroup C₀]
    (C : DegreeChain C₂ C₁ C₀) where
  value : C.lowerBoundary.ker →+ RationalModuloIntegers
  curvature : C₂ →+ ℚ
  boundary_formula : ∀ c, value (C.boundaryCycle c) =
    rationalModuloIntegers (curvature c)

/-- The curvature functional of a differential character has integral
periods on every cycle. -/
@[book_ref "p5-kcd-lem-cs-curv"]
theorem differentialCurvature_integralOnCycles
    {C₂ C₁ C₀ : Type*} [AddCommGroup C₂] [AddCommGroup C₁] [AddCommGroup C₀]
    {C : DegreeChain C₂ C₁ C₀} (χ : DifferentialCharacter C)
    (z : C.boundary.ker) : χ.curvature z.1 ∈ AddSubgroup.zmultiples (1 : ℚ) := by
  have hcycle : C.boundaryCycle z.1 = 0 := by
    apply Subtype.ext
    exact z.2
  have hzero : rationalModuloIntegers (χ.curvature z.1) = 0 := by
    rw [← χ.boundary_formula z.1, hcycle]
    simp
  exact (QuotientAddGroup.eq_zero_iff _).mp hzero

/-- Compatible characteristic/curvature pairs form the fiber product
over real cohomology. -/
def differentialFiberProduct
    {C Ω B : Type*} [AddCommGroup C] [AddCommGroup Ω] [AddCommGroup B]
    (r : C →+ B) (deRham : Ω →+ B) : AddSubgroup (C × Ω) where
  carrier := {p | r p.1 = deRham p.2}
  zero_mem' := by
    change r 0 = deRham 0
    simp
  add_mem' := by
    rintro ⟨c₁, ω₁⟩ ⟨c₂, ω₂⟩ h₁ h₂
    change r (c₁ + c₂) = deRham (ω₁ + ω₂)
    simp only [AddMonoidHom.map_add]
    rw [h₁, h₂]
  neg_mem' := by
    rintro ⟨c, ω⟩ h
    change r (-c) = deRham (-ω)
    simp only [AddMonoidHom.map_neg]
    rw [h]

/-- A split abstract differential diamond: a flat group together with
the fiber product of compatible characteristic and curvature data. -/
@[book_ref "p5-kcd-thm-diamond"]
abbrev AbstractDifferentialDiamond
    (F C Ω B : Type*) [AddCommGroup F] [AddCommGroup C] [AddCommGroup Ω] [AddCommGroup B]
    (r : C →+ B) (deRham : Ω →+ B) : Type _ :=
  F × differentialFiberProduct r deRham

/-- The first map of the abstract differential diamond is the flat
inclusion. -/
def abstractDiamondFlatMap
    {F C Ω B : Type*} [AddCommGroup F] [AddCommGroup C] [AddCommGroup Ω] [AddCommGroup B]
    (r : C →+ B) (deRham : Ω →+ B) :
    F →+ AbstractDifferentialDiamond F C Ω B r deRham where
  toFun f := (f, 0)
  map_zero' := by simp
  map_add' := by intro x y; simp

/-- The last map of the abstract differential diamond remembers the
compatible characteristic/curvature pair. -/
def abstractDiamondPairMap
    {F C Ω B : Type*} [AddCommGroup F] [AddCommGroup C] [AddCommGroup Ω] [AddCommGroup B]
    (r : C →+ B) (deRham : Ω →+ B) :
    AbstractDifferentialDiamond F C Ω B r deRham →+
      differentialFiberProduct r deRham where
  toFun x := x.2
  map_zero' := by rfl
  map_add' := by intro x y; rfl

/-- The fiber-product row of the abstract differential diamond is
short exact: the flat classes embed, and every compatible pair lifts. -/
@[book_ref "p5-kcd-thm-diamond"]
theorem abstract_differential_diamond_exact
    {F C Ω B : Type*} [AddCommGroup F] [AddCommGroup C] [AddCommGroup Ω] [AddCommGroup B]
    (r : C →+ B) (deRham : Ω →+ B) :
    Function.Injective (abstractDiamondFlatMap (F := F) r deRham) ∧
      Function.Surjective (abstractDiamondPairMap (F := F) r deRham) ∧
      (∀ x : AbstractDifferentialDiamond F C Ω B r deRham,
        abstractDiamondPairMap (F := F) r deRham x =
          (0 : differentialFiberProduct r deRham) →
        ∃ f, abstractDiamondFlatMap r deRham f = x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f g h
    exact congrArg Prod.fst h
  · intro p
    exact ⟨(0, p), rfl⟩
  · intro x hx
    refine ⟨x.1, ?_⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact (congrArg Subtype.val hx).symm
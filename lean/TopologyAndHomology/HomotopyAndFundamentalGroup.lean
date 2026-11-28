module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib
public meta import WebMeta


/-
Copyright: Part IV notes.
-/


@[expose]
public section

/-!
# Topological invariants and the fundamental group

Checked companions for Part IV, Unit 1. The regions below are displayed in the textbook; every
claim the prose makes about what Lean accepts is a claim `lake build
TopologyAndHomology.HomotopyAndFundamentalGroup` has verified.

Mathlib defines `FundamentalGroup X x` as the vertex group of the fundamental groupoid
`FundamentalGroupoid X`, so the group law is composition of homotopy classes of loops. The two
nontrivial facts displayed are the computation `π₁(S¹) ≅ ℤ` (as winding numbers) and the
vanishing of `π₁` for a contractible space.
-/

namespace TopologyAndHomology.HomotopyAndFundamentalGroup

open _root_.CategoryTheory

universe u

/-! ## The fundamental group, functorially and for the circle -/

-- BEGIN: co4-pi1
/-- A continuous map induces a homomorphism of fundamental groups at every basepoint. -/
noncomputable def pi1Map {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) : FundamentalGroup X x →* FundamentalGroup Y (f x) :=
  FundamentalGroup.map f x

/-- **`π₁` is a functor**: the identity law, stated for the fundamental groupoid functor `π` of
which `pi1Map` is the vertex-group shadow. -/
@[book_ref "co4-u1-thm-functor"]
theorem fundamentalGroupoid_map_id (X : Type u) [TopologicalSpace X] :
    FundamentalGroupoid.map (ContinuousMap.id X) = 𝟭 (FundamentalGroupoid X) :=
  FundamentalGroupoid.map_id

/-- **`π₁` is a functor**: the composition law `π (g ∘ f) = π f ⋙ π g`, again for the
fundamental groupoid functor. -/
@[book_ref "co4-u1-thm-functor"]
theorem fundamentalGroupoid_map_comp {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) :
    FundamentalGroupoid.map (g.comp f) =
      FundamentalGroupoid.map f ⋙ FundamentalGroupoid.map g :=
  FundamentalGroupoid.map_comp g f

/-- **`π₁(S¹) ≅ ℤ`**: for `p > 0` and any basepoint `x` of `AddCircle p = ℝ / pℤ`, the
fundamental group is infinite cyclic, the isomorphism being the winding number. -/
noncomputable def circleFundamentalGroupEquiv (p : ℝ) [Fact (0 < p)] (x : AddCircle p) :
    FundamentalGroup (AddCircle p) x ≃* Multiplicative ℤ :=
  AddCircle.windingNumberIso x

/-- The loop `t ↦ n • (t * p) + x` has winding number `n`, so every integer occurs as a winding
number: `π₁(S¹)` is infinite cyclic, not a proper quotient of `ℤ`. -/
theorem windingNumber_zsmulLoop (p : ℝ) [Fact (0 < p)] (x : ℝ) (n : ℤ) :
    AddCircle.windingNumber (x := x) (.of (.mk (AddCircle.zsmulLoop p x n))) = n :=
  AddCircle.windingNumber_zsmulLoop x n
-- END: co4-pi1

/-! ## Homotopy invariance -/

-- BEGIN: co4-homotopy
/-- A homotopy of continuous maps, written out: a continuous `H : I × X → Y` with
`H (0, x) = f₀ x` and `H (1, x) = f₁ x`. -/
def straightLineHomotopy : ContinuousMap.Homotopy (ContinuousMap.id ℝ) (ContinuousMap.const ℝ 0) where
  toFun p := (1 - p.1) * p.2
  continuous_toFun := by fun_prop
  map_zero_left _ := by simp
  map_one_left _ := by simp

/-- The straight-line homotopy exhibits `ℝ` as contractible: the identity is homotopic to a
constant map. -/
theorem homotopic_id_const :
    ContinuousMap.Homotopic (ContinuousMap.id ℝ) (ContinuousMap.const ℝ 0) :=
  ⟨straightLineHomotopy⟩

/-- A contractible space is simply connected (mathlib states this as the instance
`SimplyConnectedSpace.ofContractible`), hence all of its loops are null-homotopic: its
fundamental group is trivial, here as `Subsingleton (FundamentalGroup X x)`. -/
theorem subsingleton_fundamentalGroup_of_contractible (X : Type u) [TopologicalSpace X]
    [ContractibleSpace X] (x : X) : Subsingleton (FundamentalGroup X x) :=
  inferInstance
-- END: co4-homotopy

end TopologyAndHomology.HomotopyAndFundamentalGroup



@[expose] public section

namespace TopologyAndHomology.HomotopyAndFundamentalGroup

open scoped ContinuousMap unitInterval
open CategoryTheory

universe u v w

/-! ## Homotopies and homotopy equivalence -/

/-- A homotopy of continuous maps, with the time variable first. -/
@[book_ref "co4-u1-def-homotopy"]
abbrev homotopy {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f g : C(X, Y)) := ContinuousMap.Homotopy f g

/-- A homotopy relative to a specified subspace, fixing it at every time. -/
@[book_ref "co4-u1-def-homotopy"]
abbrev homotopyRel {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f g : C(X, Y)) (A : Set X) := ContinuousMap.HomotopyRel f g A

/-- A map is null-homotopic when it is homotopic to some constant map. -/
@[book_ref "co4-u1-def-homotopy"]
abbrev nullHomotopic {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) := f.Nullhomotopic

/-- Homotopy equivalence, represented by continuous maps with homotopy-inverse laws. -/
@[book_ref "co4-u1-def-heq"]
abbrev HomotopyEquivalence (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] :=
  ContinuousMap.HomotopyEquiv X Y

/-- A retraction onto `A` is a continuous map to the subspace that is the identity on `A`. -/
@[book_ref "co4-u1-def-heq"]
def IsRetraction {X : Type u} [TopologicalSpace X] (A : Set X) (r : C(X, A)) : Prop :=
  ∀ a : A, r a = a

/-- A deformation retraction is a retraction whose inclusion-retraction composite is
homotopic to the identity relative to the retracted subspace. -/
@[book_ref "co4-u1-def-heq"]
def IsDeformationRetract {X : Type u} [TopologicalSpace X] (A : Set X) (r : C(X, A)) : Prop :=
  IsRetraction A r ∧
    ((ContinuousMap.subtypeVal A).comp r).HomotopicRel (ContinuousMap.id X) A

/-- A space is contractible when its identity is homotopic to a constant map. -/
@[book_ref "co4-u1-def-heq"]
def IsContractible (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ p : X, (ContinuousMap.id X).Homotopic (ContinuousMap.const X p)

/-- Mathlib's contractibility predicate is equivalent to the chapter's homotopy definition. -/
theorem contractibleSpace_iff_isContractible (X : Type u) [TopologicalSpace X] :
    ContractibleSpace X ↔ IsContractible X := by
  simpa [IsContractible, ContinuousMap.Nullhomotopic] using
    (contractible_iff_id_nullhomotopic X)

/-! ## Paths and their concatenation -/

/-- A path is a continuous map from the unit interval with specified endpoints. -/
@[book_ref "co4-u1-def-path"]
abbrev ContinuousPath {X : Type u} [TopologicalSpace X] (x y : X) := _root_.Path x y

/-- A path homotopy keeps both endpoints fixed throughout the deformation. -/
@[book_ref "co4-u1-def-path"]
abbrev PathHomotopy {X : Type u} [TopologicalSpace X] {x y : X}
    (p q : _root_.Path x y) := p.Homotopy q

/-- The equivalence relation of endpoint-fixing homotopy on paths. -/
@[book_ref "co4-u1-def-path"]
abbrev PathHomotopic {X : Type u} [TopologicalSpace X] {x y : X}
    (p q : _root_.Path x y) := _root_.Path.Homotopic p q

/-- Path concatenation, with the first path traversed on the first half of the interval. -/
@[book_ref "co4-u1-def-concatenation"]
noncomputable abbrev concatenate {X : Type u} [TopologicalSpace X] {x y z : X}
    (p : _root_.Path x y) (q : _root_.Path y z) := p.trans q

/-- The inverse path traverses a path in reverse. -/
@[book_ref "co4-u1-def-concatenation"]
abbrev inversePath {X : Type u} [TopologicalSpace X] {x y : X} (p : _root_.Path x y) := p.symm

/-- The constant path at a point. -/
@[book_ref "co4-u1-def-concatenation"]
abbrev constantPath {X : Type u} [TopologicalSpace X] (x : X) := _root_.Path.refl x

/-- The three displayed affine paths witness that strict path concatenation is not associative. -/
def path01 : _root_.Path (0 : ℝ) 1 :=
  _root_.Path.ofLine (f := fun t => t) (by fun_prop) (by norm_num) (by norm_num)

def path12 : _root_.Path (1 : ℝ) 2 :=
  _root_.Path.ofLine (f := fun t => 1 + t) (by fun_prop) (by norm_num) (by norm_num)

def path23 : _root_.Path (2 : ℝ) 3 :=
  _root_.Path.ofLine (f := fun t => 2 + t) (by fun_prop) (by norm_num) (by norm_num)

/-- For the three unit-speed paths in `ℝ`, the two bracketings have different values at `1/4`. -/
@[book_ref "co4-u1-ex-nonassoc"]
theorem concatenation_not_strictly_associative :
    (path01.trans path12).trans path23 ≠ path01.trans (path12.trans path23) := by
  intro h
  have hval := congrArg (fun p : _root_.Path 0 3 => p ⟨(1 / 4 : ℝ), by norm_num, by norm_num⟩) h
  norm_num [path01, path12, path23, Path.ofLine, Path.trans_apply] at hval

/-- Reparametrizing a path by a continuous endpoint-fixing map preserves its path class. -/
@[book_ref "co4-u1-lem-reparam"]
theorem reparametrization_homotopic {X : Type u} [TopologicalSpace X] {x y : X}
    (p : _root_.Path x y) (u : unitInterval → unitInterval) (hu : Continuous u)
    (hu0 : u 0 = 0) (hu1 : u 1 = 1) :
    _root_.Path.Homotopic (p.reparam u hu hu0 hu1) p :=
  ⟨(_root_.Path.Homotopy.reparam p u hu hu0 hu1).symm⟩

/-- Concatenating two pairs of endpoint-relative homotopic paths preserves path homotopy. -/
@[book_ref "co4-u1-lem-concat-homotopy"]
theorem concatenation_respects_path_homotopy {X : Type u} [TopologicalSpace X]
    {x y z : X} {p p' : _root_.Path x y} {q q' : _root_.Path y z}
    (hp : p.Homotopic p') (hq : q.Homotopic q') :
    (p.trans q).Homotopic (p'.trans q') :=
  _root_.Path.Homotopic.hcomp hp hq

/-! ## The fundamental group and induced maps -/

/-- The based fundamental group is the vertex group of the fundamental groupoid. -/
@[book_ref "co4-u1-thm-pi1-group"]
abbrev fundamentalGroup (X : Type u) [TopologicalSpace X] (x : X) :=
  FundamentalGroup X x

/-- Mathlib provides the group structure on homotopy classes of based loops. -/
@[book_ref "co4-u1-thm-pi1-group"]
theorem fundamentalGroup_isGroup (X : Type u) [TopologicalSpace X] (x : X) :
    Nonempty (Group (fundamentalGroup X x)) := ⟨inferInstance⟩

/-- The based fundamental group is trivial exactly when every based loop contracts relative to its endpoints. -/
@[book_ref "co4-u1-thm-pi1-group"]
theorem fundamentalGroup_subsingleton_iff_loops_nullhomotopic (X : Type u) [TopologicalSpace X]
    (x : X) :
    Subsingleton (FundamentalGroup X x) ↔
      ∀ γ : _root_.Path x x, γ.Homotopic (.refl x) := by
  constructor
  · intro h γ
    have hfg : (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) : FundamentalGroup X x) = 1 :=
      Subsingleton.elim _ _
    have hq : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.refl x := by
      have hpath := congrArg FundamentalGroup.toPath hfg
      simpa [FundamentalGroup.toPath, FundamentalGroup.toArrow, FundamentalGroup.one_def] using hpath
    exact Path.Homotopic.Quotient.eq.mp hq
  · intro h
    constructor
    intro a b
    ext
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective a.asHom
    obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective b.asHom
    calc
      a.asHom = Path.Homotopic.Quotient.mk p := hp.symm
      _ = Path.Homotopic.Quotient.mk q := Path.Homotopic.Quotient.eq.mpr ((h p).trans (h q).symm)
      _ = b.asHom := hq

/-- A continuous based map induces a homomorphism of fundamental groups. -/
@[book_ref "co4-u1-def-induced"]
noncomputable abbrev inducedHom {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) := FundamentalGroup.map f x



/-- The induced map on fundamental groups respects composition. -/
@[book_ref "co4-u1-thm-functor"]
theorem inducedHom_comp {X : Type u} {Y : Type v} {Z : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (x : X) :
    inducedHom (g.comp f) x = (inducedHom g (f x)).comp (inducedHom f x) := by
  ext γ
  change Path.Homotopic.Quotient.map γ.asHom (g.comp f) =
    (Path.Homotopic.Quotient.map γ.asHom f).map g
  exact Path.Homotopic.Quotient.map_comp

/-- A homotopy induces a natural isomorphism of the corresponding maps on fundamental groupoids. -/
@[book_ref "co4-u1-thm-functor"]
noncomputable def fundamentalGroupoid_homotopy_invariance {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)} (H : f.Homotopy g) :
    FundamentalGroupoid.map f ≅ FundamentalGroupoid.map g :=
  asIso (FundamentalGroupoidFunctor.homotopicMapsNatIso H)

/-- The square traced by a path and a homotopy gives the basepoint-change relation on path classes. -/
@[book_ref "co4-u1-lem-basepoint-homotopy"]
theorem path_homotopy_transport {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : f.Homotopy g) {x₁ x₂ : X} (p : _root_.Path x₁ x₂) :
    ((p.map f.continuous).trans (H.evalAt x₂)).Homotopic
      ((H.evalAt x₁).trans (p.map g.continuous)) :=
  Path.Homotopic.map_trans_evalAt H p

theorem pathQuotient_symm_eq_inv {X : Type u} [TopologicalSpace X] {x y : X}
    (p : Path.Homotopic.Quotient x y) :
    p.symm = @CategoryTheory.Groupoid.inv (FundamentalGroupoid X) _
      (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk y) p := by
  induction p using Path.Homotopic.Quotient.ind with
  | _ γ => rfl

/-- Changing basepoint along a path gives the conjugation isomorphism of fundamental groups. -/
@[book_ref "co4-u1-prop-basepoint"]
noncomputable def basepointChange {X : Type u} [TopologicalSpace X] {x₀ x₁ : X}
    (h : _root_.Path x₀ x₁) : FundamentalGroup X x₁ ≃* FundamentalGroup X x₀ :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath h).symm

/-- Path-homotopic choices of the connecting path give the same basepoint isomorphism. -/
@[book_ref "co4-u1-prop-basepoint"]
theorem basepointChange_eq_of_pathHomotopic {X : Type u} [TopologicalSpace X]
    {x₀ x₁ : X} {h h' : _root_.Path x₀ x₁} (hh : h.Homotopic h') :
    basepointChange h = basepointChange h' := by
  have hq : Path.Homotopic.Quotient.mk h = Path.Homotopic.Quotient.mk h' :=
    Path.Homotopic.Quotient.eq.mpr hh
  ext γ
  simp [basepointChange, FundamentalGroup.fundamentalGroupMulEquivOfPath, hq]

/-- Reversing the connecting path inverts the basepoint-change isomorphism. -/
@[book_ref "co4-u1-prop-basepoint"]
theorem basepointChange_symm {X : Type u} [TopologicalSpace X] {x₀ x₁ : X}
    (h : _root_.Path x₀ x₁) :
    basepointChange h.symm = (basepointChange h).symm := by
  ext γ
  simp [basepointChange, FundamentalGroup.fundamentalGroupMulEquivOfPath,
    pathQuotient_symm_eq_inv]

/-- A homotopy equivalence induces an equivalence of fundamental groupoids, hence isomorphisms on vertex groups. -/
@[book_ref "co4-u1-cor-heq-iso"]
noncomputable abbrev fundamentalGroupoidEquivOfHomotopyEquiv {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) :
    FundamentalGroupoid X ≌ FundamentalGroupoid Y :=
  FundamentalGroupoidFunctor.equivOfHomotopyEquiv e

/-! ## Contractible spaces -/

/-- Every based fundamental group of a contractible space is trivial. -/
@[book_ref "co4-u1-cor-contractible"]
theorem fundamentalGroup_subsingleton_of_isContractible (X : Type u) [TopologicalSpace X]
    (hX : IsContractible X) (x : X) : Subsingleton (FundamentalGroup X x) := by
  exact @TopologyAndHomology.HomotopyAndFundamentalGroup.subsingleton_fundamentalGroup_of_contractible X inferInstance
    ((contractibleSpace_iff_isContractible X).2 hX) x

/-! ## Covering spaces and deck transformations -/

/-- A covering map is continuous and surjective and evenly covers every point. -/
@[book_ref "co4-u1-def-covering"]
def IsCoveringSpaceMap {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) : Prop :=
  Continuous p ∧ Function.Surjective p ∧ IsCoveringMap p

/-- A lift of a continuous map is a continuous map whose composite with the cover is the given map. -/
@[book_ref "co4-u1-def-covering"]
def IsLift {Z : Type u} {E : Type v} {X : Type w} [TopologicalSpace Z] [TopologicalSpace E]
    [TopologicalSpace X] (p : E → X) (f : C(Z, X)) (F : Z → E) : Prop :=
  Continuous F ∧ p ∘ F = f

/-- Two lifts of a map from a connected source agree everywhere if they agree at one point. -/
@[book_ref "co4-u1-lem-lift-unique"]
theorem coveringLift_unique {Z : Type u} {E : Type v} {X : Type w}
    [TopologicalSpace Z] [TopologicalSpace E] [TopologicalSpace X] [ConnectedSpace Z]
    {p : E → X} (cov : IsCoveringMap p) (f : C(Z, X)) (F G : C(Z, E))
    (hF : p ∘ F = f) (hG : p ∘ G = f) (z₀ : Z) (hz₀ : F z₀ = G z₀) : F = G := by
  have h := cov.eq_of_comp_eq F.continuous G.continuous (hF.trans hG.symm) z₀ hz₀
  ext z
  exact congrFun h z

/-- Every path in the base has a unique lift from a prescribed lift of its initial point. -/
@[book_ref "co4-u1-thm-path-lifting"]
theorem coveringPathLift_existsUnique {E : Type u} {X : Type v} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (cov : IsCoveringMap p) (γ : C(unitInterval, X))
    (e : E) (h₀ : γ 0 = p e) :
    ∃! Γ : C(unitInterval, E), p ∘ Γ = γ ∧ Γ 0 = e := by
  refine ⟨cov.liftPath γ e h₀, ⟨cov.liftPath_lifts γ e h₀, cov.liftPath_zero γ e h₀⟩, ?_⟩
  intro Γ hΓ
  exact (cov.eq_liftPath_iff' (γ := γ) (e := e) (γ_0 := h₀) (Γ := Γ)).2 hΓ

/-- Every homotopy in the base has a unique lift from a lift of its initial slice. -/
@[book_ref "co4-u1-thm-homotopy-lifting"]
theorem coveringHomotopyLift_existsUnique {A : Type u} {E : Type v} {X : Type w}
    [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (cov : IsCoveringMap p) (H : C(unitInterval × A, X)) (f : C(A, E))
    (h₀ : ∀ a, H (0, a) = p (f a)) :
    ∃! F : C(unitInterval × A, E), p ∘ F = H ∧ ∀ a, F (0, a) = f a := by
  refine ⟨cov.liftHomotopy H f h₀, ⟨cov.liftHomotopy_lifts H f h₀,
    cov.liftHomotopy_zero H f h₀⟩, ?_⟩
  intro F hF
  exact (cov.eq_liftHomotopy_iff' h₀ F).2 hF

/-- The deck transformation group consists of self-homeomorphisms commuting with the covering map. -/
@[book_ref "co4-u1-def-deck"]
abbrev deckTransformationGroup {E : Type u} {X : Type v} [TopologicalSpace E]
    (p : E → X) := _root_.deck p

/-- A covering is regular when its deck group acts transitively on each fiber. -/
@[book_ref "co4-u1-def-deck"]
def IsRegularCover {E : Type u} {X : Type v} [TopologicalSpace E] (p : E → X) : Prop :=
  ∀ x y z, p y = x → p z = x → ∃ τ : deckTransformationGroup p, (τ : E ≃ₜ E) y = z

/-! ## The fundamental group of a circle -/

/-- For every positive period, the fundamental group of the quotient circle is infinite cyclic,
with the isomorphism given by Mathlib's winding number. -/
@[book_ref "co4-u1-thm-winding"]
noncomputable abbrev circleFundamentalGroupIso (p : ℝ) [Fact (0 < p)] (x : AddCircle p) :
    FundamentalGroup (AddCircle p) x ≃* Multiplicative ℤ :=
  AddCircle.windingNumberIso x

/-- The chapter's nonconstant-speed loop, expressed in the quotient-circle model. -/
def polynomialFiveTurnLoop (p : ℝ) : _root_.Path (0 : AddCircle p) 0 where
  toFun t := (((3 * (t : ℝ) ^ 2 + 2 * (t : ℝ)) * p : ℝ) : AddCircle p)
  source' := by simp
  target' := by
    change (((3 * (1 : ℝ) ^ 2 + 2 * 1) * p : ℝ) : AddCircle p) = 0
    have h : (3 * (1 : ℝ) ^ 2 + 2 * 1) * p = (5 : ℤ) • p := by norm_num
    rw [h, AddCircle.coe_zsmul, AddCircle.coe_period]
    simp
  continuous_toFun := by fun_prop

/-- The lift `t ↦ (3t² + 2t)p` computes winding number five. -/
@[book_ref "co4-u1-ex-winding"]
theorem windingNumber_polynomialFiveTurnLoop (p : ℝ) [hp : Fact (0 < p)] :
    AddCircle.windingNumber (x := (0 : AddCircle p))
      (.of (.mk (polynomialFiveTurnLoop p))) = 5 := by
  let lift : C(unitInterval, ℝ) :=
    ⟨fun t => (3 * (t : ℝ) ^ 2 + 2 * (t : ℝ)) * p, by fun_prop⟩
  have hlift : (fun y : ℝ => (y : AddCircle p)) ∘ lift = polynomialFiveTurnLoop p := by
    funext t
    rfl
  have hw := AddCircle.windingNumber_eq_div (polynomialFiveTurnLoop p) lift hlift
  have hreal : (AddCircle.windingNumber (x := (0 : AddCircle p))
      (.of (.mk (polynomialFiveTurnLoop p))) : ℝ) = 5 := by
    rw [hw]
    norm_num [lift, hp.out.ne']
  exact_mod_cast hreal

end TopologyAndHomology.HomotopyAndFundamentalGroup

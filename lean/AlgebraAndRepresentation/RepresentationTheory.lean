module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib
public meta import WebMeta
public import AlgebraAndRepresentation.AlgebraicStructures
public import AlgebraAndRepresentation.RingsAndFields
public import AlgebraAndRepresentation.ModulesAndVectorSpaces

/-
Copyright: Part IV notes.
-/


@[expose]
public section

/-!
# Representation theory

Checked companions for Part IV, Unit 5. Mathlib defines a representation of a monoid `G` on a
`k`-module `V` as a monoid homomorphism `G →* (V →ₗ[k] V)`; the group algebra `k[G]` then acts on
the type synonym `ρ.asModule` of `V`, so a representation *is* a module over `k[G]`; Maschke's
The formalization includes the group-hom, group-algebra-module, and one-object-functor descriptions
of representations, full arbitrary-field Schur's lemma, and its algebraically closed scalar corollary.
-/

namespace AlgebraAndRepresentation.RepresentationTheory

open _root_.Representation

/-! ## Representations and modules over the group algebra -/

-- BEGIN: co4-rep
section rep
variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- The trivial representation: every group element acts as the identity. -/
def trivialRepresentation : Representation k G V :=
  Representation.trivial k G V

/-- On the trivial representation every group element acts by the identity map
(mathlib `Representation.trivial_apply`). -/
theorem trivialRepresentation_apply (g : G) (v : V) :
    trivialRepresentation (k := k) (G := G) (V := V) g v = v :=
  Representation.trivial_apply (k := k) g v

/-- A representation `ρ` makes `V` a module over the group algebra `k[G]`, and the canonical
`k`-linear identification `ρ.asModule ≃ₗ[k] V` intertwines the `k[G]`-action with `ρ`: the basis
element `g` acts as `ρ g`. -/
theorem asModule_smul_of (ρ : Representation k G V) (g : G) (v : ρ.asModule) :
    ρ.asModuleEquiv (MonoidAlgebra.of k G g • v) = ρ g (ρ.asModuleEquiv v) := by
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
end rep

/-! Maschke's theorem, inside the same displayed region: complete reducibility. -/
section maschke
open scoped MonoidAlgebra
variable {k G V : Type*} [Field k] [Group G] [Finite G] [NeZero (Nat.card G : k)]
  [AddCommGroup V] [Module k V]

/-- **Maschke's theorem.** If `G` is finite of order invertible in `k`, every `k[G]`-submodule of
`ρ.asModule` has a `k[G]`-stable complement: representations are completely reducible, i.e. every
subrepresentation has a stable complement (mathlib `MonoidAlgebra.Submodule.exists_isCompl`). -/
theorem maschke_exists_compl (ρ : Representation k G V)
    (p : Submodule k[G] ρ.asModule) : ∃ q : Submodule k[G] ρ.asModule, IsCompl p q :=
  MonoidAlgebra.Submodule.exists_isCompl p
end maschke
-- END: co4-rep

/-! ## Schur's lemma -/

-- BEGIN: co4-schur
section schur
variable {k G V W : Type*} [Field k] [Monoid G]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : Representation k G V) (σ : Representation k G W)
  [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]

/-- **Schur's lemma.** An intertwining map between irreducible finite-dimensional
representations over an algebraically closed field is either bijective or zero. -/
theorem schur_bijective_or_eq_zero [FiniteDimensional k V] [IsAlgClosed k]
    (f : Representation.IntertwiningMap ρ σ) : Function.Bijective f ∨ f = 0 :=
  Representation.IsIrreducible.bijective_or_eq_zero f

/-- **Scalar endomorphisms.** The endomorphism algebra of an irreducible finite-dimensional
representation over an algebraically closed field is one-dimensional: it consists of scalars. -/
theorem schur_finrank_intertwiningMap_self [FiniteDimensional k V] [IsAlgClosed k] :
    Module.finrank k (Representation.IntertwiningMap ρ ρ) = 1 :=
  Representation.IsIrreducible.finrank_intertwiningMap_self ρ
end schur
-- END: co4-schur

end AlgebraAndRepresentation.RepresentationTheory



@[expose] public section

namespace AlgebraAndRepresentation.RepresentationTheory

open scoped MonoidAlgebra TensorProduct

/-! # Representation theory -/

/-- A representation of a group on a vector space, encoded as its action by linear maps. -/
@[book_ref "co4-u5-def-representation"]
abbrev RepresentationData (k G V : Type*) [Field k] [Group G] [AddCommGroup V] [Module k V] :=
  _root_.Representation k G V

/-- The group algebra, with its standard finitely supported basis indexed by the group. -/
@[book_ref "co4-u5-def-group-algebra"]
abbrev GroupAlgebra (k G : Type*) [Field k] [Group G] := MonoidAlgebra k G

section Morphisms

variable {k G V W : Type*} [Field k] [Group G]
variable [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable (ρ : RepresentationData k G V) (σ : RepresentationData k G W)

/-- Equivariant linear maps between two representations. -/
@[book_ref "co4-u5-def-intertwiner"]
abbrev Intertwiner := _root_.Representation.IntertwiningMap ρ σ

/-- Two representations are isomorphic when an equivariant linear map is bijective. -/
@[book_ref "co4-u5-def-intertwiner"]
def IsomorphicRepresentations : Prop := ∃ f : Intertwiner ρ σ, Function.Bijective f

/-- The subrepresentation consisting of vectors stable under every group element. -/
@[book_ref "co4-u5-def-irreducible"]
abbrev Subrepresentation := _root_.Subrepresentation ρ

end Morphisms

section Irreducibility

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
variable (ρ : RepresentationData k G V)

/-- Irreducibility means the representation is nonzero and has no proper nonzero subrepresentation. -/
@[book_ref "co4-u5-def-irreducible"]
abbrev IsIrreducible := _root_.Representation.IsIrreducible ρ

/-- In finite dimension, semisimplicity can be expressed by invariant complements; over the group
algebra this is equivalent to being a finite direct sum of irreducibles. -/
@[book_ref "co4-u5-def-semisimple"]
abbrev IsCompletelyReducible [FiniteDimensional k V] :=
  _root_.Representation.IsSemisimpleRepresentation ρ

theorem completelyReducible_finite_direct_sum [FiniteDimensional k V]
    [IsCompletelyReducible ρ] :
    ∃ n : ℕ, ∃ S : Fin n → Submodule (MonoidAlgebra k G) ρ.asModule,
      Nonempty (ρ.asModule ≃ₗ[MonoidAlgebra k G] (Π₀ i, S i)) ∧
        ∀ i, IsSimpleModule (MonoidAlgebra k G) (S i) := by
  let : IsSemisimpleModule (MonoidAlgebra k G) ρ.asModule :=
    (_root_.Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
      inferInstance
  let : Module.Finite k ρ.asModule := inferInstance
  let : Module.Finite (MonoidAlgebra k G) ρ.asModule :=
    Module.Finite.of_restrictScalars_finite k (MonoidAlgebra k G) ρ.asModule
  obtain ⟨n, S, e, hS⟩ :=
    IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp (MonoidAlgebra k G) ρ.asModule
  exact ⟨n, S, ⟨e⟩, hS⟩

end Irreducibility

section Constructions

variable {k G V W : Type*} [Field k] [Group G]
variable [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable (ρ : RepresentationData k G V) (σ : RepresentationData k G W)

/-- The binary direct sum, represented on the product (canonically the finite direct sum). -/
@[book_ref "co4-u5-def-constructions"]
noncomputable abbrev directSumRepresentation := _root_.Representation.prod ρ σ

/-- The tensor product representation, with the diagonal action on pure tensors. -/
@[book_ref "co4-u5-def-constructions"]
noncomputable abbrev tensorProductRepresentation := _root_.Representation.tprod ρ σ

/-- The dual representation, on which `g` acts by precomposition with the action of `g⁻¹`. -/
@[book_ref "co4-u5-def-constructions"]
abbrev dualRepresentation := _root_.Representation.dual ρ

/-- The representation on linear maps, with the conjugation action. -/
@[book_ref "co4-u5-def-constructions"]
abbrev homRepresentation := _root_.Representation.linHom ρ σ

/-- Invariants of the conjugation action on `Homₖ(V,W)` are exactly the intertwiners. -/
@[book_ref "co4-u5-def-constructions"]
noncomputable def invariantHomEquivIntertwiner :
    (homRepresentation ρ σ).invariants ≃ₗ[k] Intertwiner ρ σ :=
  _root_.Representation.invariantsEquivIntertwiningMap ρ σ

end Constructions

section Regular

variable (k G : Type*) [Field k] [Group G]

/-- The left regular representation of a group on its group algebra. -/
@[book_ref "co4-u5-def-regular"]
noncomputable abbrev regularRepresentation := _root_.Representation.leftRegular k G

theorem regularRepresentation_on_basis (g h : G) :
    regularRepresentation k G g (MonoidAlgebra.of k G h) = MonoidAlgebra.of k G (g * h) := by
  simp [regularRepresentation, _root_.Representation.leftRegular, _root_.Representation.ofMulAction_single]

@[book_ref "co4-u5-def-regular"]
theorem groupAlgebra_finrank_eq_card [Finite G] :
    Module.finrank k (GroupAlgebra k G) = Nat.card G := by
  classical
  let fintypeG : Fintype G := Fintype.ofFinite G
  rw [(MonoidAlgebra.coeffLinearEquiv k).finrank_eq,
    Module.finrank_eq_card_basis (Finsupp.basisSingleOne (R := k) (ι := G)),
    Fintype.card_eq_nat_card]

end Regular

section Schur

variable {k G V W : Type*} [Field k] [Group G]
variable [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable (ρ : RepresentationData k G V) (σ : RepresentationData k G W)
variable [IsIrreducible ρ] [IsIrreducible σ]

/-- Schur's first conclusion: an intertwiner between irreducibles is zero or bijective. -/
theorem schur_bijective_or_zero (f : Intertwiner ρ σ) : Function.Bijective f ∨ f = 0 :=
  _root_.Representation.IsIrreducible.bijective_or_eq_zero f

variable [FiniteDimensional k V] [IsAlgClosed k]

/-- Over an algebraically closed field, every endomorphism intertwiner of an irreducible finite-dimensional representation is scalar. -/
@[book_ref "co4-u5-cor-schur-scalar"]
theorem schur_scalar_algebraMap_bijective :
    Function.Bijective (algebraMap k (_root_.Representation.IntertwiningMap ρ ρ)) :=
  _root_.Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
    (ρ := ρ)

theorem schur_endomorphism_is_scalar (f : _root_.Representation.IntertwiningMap ρ ρ) :
    ∃ c : k, f = algebraMap k (_root_.Representation.IntertwiningMap ρ ρ) c := by
  obtain ⟨c, hc⟩ := (schur_scalar_algebraMap_bijective ρ).2 f
  exact ⟨c, hc.symm⟩

end Schur

section AbelianIrreducibles

variable {k G V : Type*} [Field k] [IsAlgClosed k] [Group G] [IsMulCommutative G]
variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Every finite-dimensional irreducible representation of an abelian group over an algebraically closed field is one-dimensional. -/
@[book_ref "co4-u5-ex-abelian-irreps"]
theorem abelian_irreducible_finrank_eq_one
    (ρ : RepresentationData k G V) [IsIrreducible ρ] : Module.finrank k V = 1 :=
  _root_.Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ

end AbelianIrreducibles

section TraceAndCharacter

variable {k G V W : Type*} [Field k] [Group G]
variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]
variable [AddCommGroup W] [Module k W] [FiniteDimensional k W]
variable (ρ : RepresentationData k G V) (σ : RepresentationData k G W)

/-- The trace of a linear endomorphism of a finite-dimensional vector space. -/
@[book_ref "co4-u5-def-trace"]
noncomputable abbrev endomorphismTrace (T : V →ₗ[k] V) : k := LinearMap.trace k V T

/-- The character of a finite-dimensional representation is the trace of each action map. -/
@[book_ref "co4-u5-def-character"]
noncomputable abbrev character (ρ : RepresentationData k G V) : G → k :=
  _root_.Representation.character ρ

/-- A class function is constant on conjugacy classes. -/
@[book_ref "co4-u5-def-character"]
def IsClassFunction (f : G → k) : Prop := ∀ g h, f (h * g * h⁻¹) = f g

omit [FiniteDimensional k V] in
theorem character_isClassFunction : IsClassFunction (character ρ) := by
  intro g h
  exact _root_.Representation.char_conj ρ g h

/-- Characters of the binary direct sum, tensor product, and dual. -/
@[book_ref "co4-u5-lem-character-formulas"]
theorem character_standard_constructions (g : G) :
    character (directSumRepresentation ρ σ) g = character ρ g + character σ g ∧
      character (tensorProductRepresentation ρ σ) g = character ρ g * character σ g ∧
      character (dualRepresentation ρ) g = character ρ g⁻¹ := by
  refine ⟨?_, ?_, ?_⟩
  · change LinearMap.trace k (V × W) ((ρ g).prodMap (σ g)) =
      LinearMap.trace k V (ρ g) + LinearMap.trace k W (σ g)
    exact LinearMap.trace_prodMap' (ρ g) (σ g)
  · change (_root_.Representation.tprod ρ σ).character g =
      ρ.character g * σ.character g
    exact congrFun (_root_.Representation.char_tensor ρ σ) g
  · change (_root_.Representation.dual ρ).character g = ρ.character g⁻¹
    exact _root_.Representation.char_dual ρ g

/-- Trace is additive on a finite direct sum, using its coordinate inclusions and projections. -/
private theorem trace_directSum_lmap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V i)] (f : (i : ι) → V i →ₗ[ℂ] V i) :
    LinearMap.trace ℂ (DirectSum ι V) (DirectSum.lmap f) =
      ∑ i, LinearMap.trace ℂ (V i) (f i) := by
  classical
  let iota : (i : ι) → V i →ₗ[ℂ] DirectSum ι V := DirectSum.lof ℂ ι V
  let proj : (i : ι) → DirectSum ι V →ₗ[ℂ] V i := DirectSum.component ℂ ι V
  have hid : (∑ i, (iota i).comp (proj i)) =
      (LinearMap.id : DirectSum ι V →ₗ[ℂ] DirectSum ι V) := by
    apply LinearMap.ext
    intro z
    apply DirectSum.ext_component ℂ
    intro j
    simp [iota, proj, DirectSum.component.of]
  calc
    LinearMap.trace ℂ (DirectSum ι V) (DirectSum.lmap f) =
        LinearMap.trace ℂ (DirectSum ι V) ((DirectSum.lmap f).comp LinearMap.id) := by simp
    _ = LinearMap.trace ℂ (DirectSum ι V)
        ((DirectSum.lmap f).comp (∑ i, (iota i).comp (proj i))) := by rw [hid]
    _ = ∑ i, LinearMap.trace ℂ (DirectSum ι V)
        ((DirectSum.lmap f).comp ((iota i).comp (proj i))) := by
      calc
        LinearMap.trace ℂ (DirectSum ι V)
            ((DirectSum.lmap f).comp (∑ i, (iota i).comp (proj i))) =
            LinearMap.trace ℂ (DirectSum ι V)
              (∑ i, (DirectSum.lmap f).comp ((iota i).comp (proj i))) := by
          congr 1
          apply LinearMap.ext
          intro z
          simp
        _ = ∑ i, LinearMap.trace ℂ (DirectSum ι V)
              ((DirectSum.lmap f).comp ((iota i).comp (proj i))) := by rw [map_sum]
    _ = ∑ i, LinearMap.trace ℂ (V i)
        ((proj i).comp ((DirectSum.lmap f).comp (iota i))) := by
      apply Finset.sum_congr rfl
      intro i hi
      calc
        LinearMap.trace ℂ (DirectSum ι V)
            ((DirectSum.lmap f).comp ((iota i).comp (proj i))) =
            LinearMap.trace ℂ (DirectSum ι V)
              (((DirectSum.lmap f).comp (iota i)).comp (proj i)) := by rw [LinearMap.comp_assoc]
        _ = LinearMap.trace ℂ (V i)
              ((proj i).comp ((DirectSum.lmap f).comp (iota i))):=
          LinearMap.trace_comp_comm' (proj i) ((DirectSum.lmap f).comp (iota i))
    _ = ∑ i, LinearMap.trace ℂ (V i) (f i) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      ext x
      simp [iota, proj]

/-- The character of a finite direct sum of representations is the sum of the characters. -/
private theorem representation_character_directSum {G ι : Type*} [Group G]
    [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]
    (ρ : (i : ι) → _root_.Representation ℂ G (V i)) :
    (_root_.Representation.directSum ρ).character = ∑ i, (ρ i).character := by
  ext g
  simp only [_root_.Representation.character, _root_.Representation.directSum, Fintype.sum_apply]
  exact trace_directSum_lmap (fun i => ρ i g)


end TraceAndCharacter

section Maschke

variable {k G V : Type*} [Field k] [Group G] [Finite G] [NeZero (Nat.card G : k)]
variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]
variable (ρ : RepresentationData k G V)

/-- Maschke's theorem: finite group representations are semisimple when the group order is nonzero in the field, and the group algebra is semisimple. -/
@[book_ref "co4-u5-thm-maschke"]
theorem maschke : IsCompletelyReducible ρ ∧ IsSemisimpleRing (MonoidAlgebra k G) := by
  exact ⟨inferInstance, inferInstance⟩

/-- Under Maschke's hypotheses, invariant subrepresentations split and the regular module is semisimple. -/
@[book_ref "co4-u5-cor-complete-reducibility"]
theorem completeReducibility : IsCompletelyReducible ρ ∧ IsSemisimpleRing (MonoidAlgebra k G) :=
  maschke ρ

end Maschke

section SchurPackage

variable {k G V W : Type*} [Field k] [Group G]
variable [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
variable (ρ : RepresentationData k G V) (σ : RepresentationData k G W)
variable [IsIrreducible ρ] [IsIrreducible σ]

/-- If two irreducible representations are not isomorphic, their intertwining space is zero. -/
theorem schur_hom_zero_of_not_isomorphic
    (h : ¬ IsomorphicRepresentations ρ σ) : ∀ f : Intertwiner ρ σ, f = 0 := by
  intro f
  rcases schur_bijective_or_zero ρ σ f with hbij | hz
  · exact False.elim (h ⟨f, hbij⟩)
  · exact hz

/-- The full arbitrary-field Schur statement: nonzero maps are isomorphisms, nonisomorphic
irreducibles have zero Hom, and every nonzero intertwining endomorphism is a unit for the
existing multiplication. The scalar field embeds centrally. -/
@[book_ref "co4-u5-prop-schur"]
theorem schur :
    (∀ f : Intertwiner ρ σ, Function.Bijective f ∨ f = 0) ∧
      (¬ IsomorphicRepresentations ρ σ → ∀ f : Intertwiner ρ σ, f = 0) ∧
      (∀ f : Intertwiner ρ ρ, f ≠ 0 → IsUnit f) ∧
      (Function.Injective (algebraMap k (Intertwiner ρ ρ)) ∧
        ∀ c : k, ∀ f : Intertwiner ρ ρ,
          algebraMap k (Intertwiner ρ ρ) c * f = f * algebraMap k (Intertwiner ρ ρ) c) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    exact schur_bijective_or_zero ρ σ f
  · intro h
    exact schur_hom_zero_of_not_isomorphic ρ σ h
  · intro f hf
    classical
    letI : IsSimpleModule (MonoidAlgebra k G) ρ.asModule := inferInstance
    let e := _root_.Representation.IntertwiningMap.equivAlgEnd (ρ := ρ)
    have hne : e f ≠ 0 := fun h => hf (e.injective (h.trans e.map_zero.symm))
    have hu : IsUnit (e f) := isUnit_iff_ne_zero.mpr hne
    simpa using hu.map e.symm
  · constructor
    · intro a b hab
      classical
      letI : IsSimpleModule (MonoidAlgebra k G) ρ.asModule := inferInstance
      letI : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra k G) ρ.asModule
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      have hEval : a • v = b • v := by
        simpa using congrArg (fun f : Intertwiner ρ ρ => f v) hab
      have hzero : (a - b) • v = 0 := by
        rw [sub_smul, hEval, sub_self]
      rcases smul_eq_zero.mp hzero with hab' | hv'
      · exact sub_eq_zero.mp hab'
      · exact (hv hv').elim
    · intro c f
      exact Algebra.commutes c f

end SchurPackage

section DescriptionEquivalences

open CategoryTheory

universe uK uG uV
variable {k : Type uK} {G : Type uG} {V : Type uV} [Field k] [Group G] [AddCommGroup V] [Module k V]

/-- A representation homomorphism is equivalent to a group homomorphism into the units of
the linear endomorphism ring (the general-linear-group description). -/
def representationGroupHomEquiv :
    RepresentationData k G V ≃ (G →* Units (V →ₗ[k] V)) where
  toFun := _root_.Representation.asGroupHom
  invFun f := {
    toFun := fun g => (f g).val
    map_one' := by simp
    map_mul' := by intro g h; simp
  }
  left_inv ρ := by
    apply MonoidHom.ext
    intro g
    change ↑(_root_.Representation.asGroupHom ρ g) = ρ g
    exact _root_.Representation.asGroupHom_apply ρ g
  right_inv f := by
    apply MonoidHom.ext
    intro g
    apply Units.ext
    rw [_root_.Representation.asGroupHom_apply]
    rfl

/-- The three standard models of a representation are equivalent: group homomorphisms into
linear automorphisms, modules over the group algebra, and functors from the one-object group
category to `ModuleCat k`. The category equivalences include morphisms: in the third model these
are natural transformations, corresponding exactly to intertwiners. -/
@[book_ref "co4-u5-prop-descriptions"]
theorem descriptions :
    Nonempty (RepresentationData k G V ≃ (G →* Units (V →ₗ[k] V))) ∧
      Nonempty (Rep.{uV} k G ≌ ModuleCat.{uV} (MonoidAlgebra k G)) ∧
      Nonempty (Rep.{uV} k G ≌ (SingleObj G ⥤ ModuleCat.{uV} k)) := by
  exact ⟨⟨representationGroupHomEquiv (k := k) (G := G) (V := V)⟩,
    ⟨Rep.equivalenceModuleMonoidAlgebra (k := k) (G := G)⟩,
    ⟨(Rep.repIsoAction k G).trans (Action.functorCategoryEquivalence (ModuleCat.{uV} k) G)⟩⟩

end DescriptionEquivalences

section CharacterPairing

variable {k G V W : Type*} [Field k] [Group G]
variable [AddCommGroup V] [Module k V] [FiniteDimensional k V]
variable [AddCommGroup W] [Module k W] [FiniteDimensional k W]
variable (ρ : RepresentationData k G V) (σ : RepresentationData k G W)
variable [Fintype G] [Invertible (Nat.card G : k)]

/-- The inverse-index character pairing computes the dimension of the equivariant Hom space.
This is deliberately untagged: the textbook's Hermitian pairing additionally needs the complex
identity `χ(g⁻¹) = star (χ(g))`. -/
theorem character_inverse_pairing_eq_finrank :
    (Nat.card G : k)⁻¹ * ∑ g : G, character ρ g * character σ g⁻¹ =
      Module.finrank k (Intertwiner σ ρ) := by
  simpa [character] using
    (_root_.Representation.card_inv_mul_sum_char_mul_char_eq_finrank (ρ := σ) (σ := ρ))

end CharacterPairing

open scoped ComplexOrder Matrix in
/-- The character of a finite-dimensional complex representation satisfies the conjugation identity
  `χ(g⁻¹) = star (χ(g))`. The proof averages the standard Hermitian form over the finite group,
  making every action matrix unitary with respect to the resulting Gram matrix. -/
theorem complex_character_inverse_eq_star
    {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : RepresentationData ℂ G V) (g : G) :
    character ρ g⁻¹ = star (character ρ g) := by
  classical
  let b := Module.finBasis ℂ V
  let A : G → Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    fun x => LinearMap.toMatrix b b (ρ x)
  let term : G → Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    fun x => (A x)ᴴ * A x
  let H : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    ∑ x : G, term x
  have hA_mul (x y : G) : A (x * y) = A x * A y := by
    change LinearMap.toMatrix b b (ρ (x * y)) = _
    rw [map_mul, LinearMap.toMatrix_mul]
  have hA_one : A 1 = 1 := by
    simp [A, LinearMap.toMatrix_one]
  have hA_mul_inv (x : G) : A x * A x⁻¹ = 1 := by
    calc
      A x * A x⁻¹ = A (x * x⁻¹) := (hA_mul x x⁻¹).symm
      _ = A 1 := by rw [mul_inv_cancel]
      _ = 1 := hA_one
  have hA_inv_mul (x : G) : A x⁻¹ * A x = 1 := by
    calc
      A x⁻¹ * A x = A (x⁻¹ * x) := (hA_mul x⁻¹ x).symm
      _ = A 1 := by rw [inv_mul_cancel]
      _ = 1 := hA_one
  have hA_inj (x : G) : Function.Injective (A x).mulVec := by
    intro v w h
    have h' := congrArg (fun z => (A x⁻¹) *ᵥ z) h
    simpa only [Matrix.mulVec_mulVec, hA_inv_mul x, Matrix.one_mulVec] using h'
  have hterm (x : G) : term x |>.PosDef := by
    exact Matrix.PosDef.conjTranspose_mul_self (A x) (hA_inj x)
  have hH : H.PosDef := by
    refine Matrix.posDef_sum (s := Finset.univ) ?_ ?_
    · exact ⟨1, Finset.mem_univ _⟩
    · intro x hx
      exact hterm x
  have hInvariant (x : G) : (A x)ᴴ * H * A x = H := by
    calc
      (A x)ᴴ * H * A x =
          ∑ y : G, ((A y) * (A x))ᴴ * ((A y) * (A x)) := by
            simp [H, term, Matrix.mul_sum, Finset.sum_mul, Matrix.conjTranspose_mul, mul_assoc]
      _ = ∑ y : G, term (y * x) := by
            simp only [term, hA_mul]
      _ = H := by
            simpa [H] using Equiv.sum_comp (Equiv.mulRight x) term
  have hHdet : IsUnit H.det := (Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit
  have hHinv : H⁻¹ * H = 1 := Matrix.nonsing_inv_mul H hHdet
  have hAleft (x : G) : (A x)ᴴ * H = H * A x⁻¹ := by
    calc
      (A x)ᴴ * H = ((A x)ᴴ * H * A x) * A x⁻¹ := by
        simp [Matrix.mul_assoc, hA_mul_inv x]
      _ = H * A x⁻¹ := by rw [hInvariant x]
  have hConj (x : G) : H⁻¹ * (A x)ᴴ * H = A x⁻¹ := by
    calc
      H⁻¹ * (A x)ᴴ * H = H⁻¹ * ((A x)ᴴ * H) := by rw [Matrix.mul_assoc]
      _ = H⁻¹ * (H * A x⁻¹) := by rw [hAleft x]
      _ = A x⁻¹ := by rw [← Matrix.mul_assoc, hHinv, one_mul]
  have htrace (x : G) : Matrix.trace (A x⁻¹) = star (Matrix.trace (A x)) := by
    calc
      Matrix.trace (A x⁻¹) = Matrix.trace (H⁻¹ * (A x)ᴴ * H) := by rw [hConj x]
      _ = Matrix.trace (H * H⁻¹ * (A x)ᴴ) := by rw [Matrix.trace_mul_cycle]
      _ = Matrix.trace ((A x)ᴴ) := by
        rw [Matrix.mul_nonsing_inv H hHdet]
        simp
      _ = star (Matrix.trace (A x)) := Matrix.trace_conjTranspose (A x)
  have hchar (x : G) : character ρ x = Matrix.trace (A x) := by
    change LinearMap.trace ℂ V (ρ x) = _
    rw [LinearMap.trace_eq_matrix_trace ℂ b]
  rw [hchar (g⁻¹), hchar g]
  exact htrace g
open scoped Classical

/-- The normalized Hermitian pairing of complex characters is the dimension of the equivariant
  Hom space. For irreducibles it is `1` exactly when the representations are isomorphic and
  `0` otherwise. -/
@[book_ref "co4-u5-thm-orthogonality"]
theorem complex_character_orthogonality
    {G V W : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : RepresentationData ℂ G V) (σ : RepresentationData ℂ G W) :
    ((Nat.card G : ℂ)⁻¹ * ∑ g : G, character ρ g * star (character σ g) =
        Module.finrank ℂ (Intertwiner σ ρ)) ∧
      (∀ (hρ : IsIrreducible ρ) (hσ : IsIrreducible σ),
        (Nat.card G : ℂ)⁻¹ * ∑ g : G, character ρ g * star (character σ g) =
          if Nonempty (_root_.Representation.Equiv σ ρ) then (1 : ℂ) else 0) := by
  letI : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  constructor
  · simpa only [complex_character_inverse_eq_star] using
      (character_inverse_pairing_eq_finrank (ρ := ρ) (σ := σ))
  · intro hρ hσ
    letI : IsIrreducible ρ := hρ
    letI : IsIrreducible σ := hσ
    simpa only [complex_character_inverse_eq_star] using
      (_root_.Representation.char_orthonormal (ρ := ρ) (σ := σ))
/-- Pairing any complex character with the regular character recovers the representation's
  dimension, via the canonical equivalence between maps out of the regular representation and
  vectors. -/
theorem character_regular_pairing_eq_finrank
    {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : RepresentationData ℂ G V) :
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, character ρ g *
        star (character (regularRepresentation ℂ G) g) = Module.finrank ℂ V := by
  calc
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, character ρ g *
        star (character (regularRepresentation ℂ G) g) =
      Module.finrank ℂ (Intertwiner (regularRepresentation ℂ G) ρ) :=
      (complex_character_orthogonality ρ (regularRepresentation ℂ G)).1
    _ = Module.finrank ℂ V := by
      exact_mod_cast (_root_.Representation.leftRegularMapEquiv ρ).finrank_eq
/-- Every finite-dimensional irreducible complex representation occurs as a submodule of the
  regular representation. The regular module is semisimple, and the canonical nonzero map from it
  to an irreducible representation splits through a simple summand. -/
theorem irreducible_occurs_in_regular_representation
    {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : RepresentationData ℂ G V) [IsIrreducible ρ] :
    ∃ S : Submodule (MonoidAlgebra ℂ G) (regularRepresentation ℂ G).asModule,
      Nonempty (ρ.asModule ≃ₗ[MonoidAlgebra ℂ G] S) := by
  letI : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  let reg := regularRepresentation ℂ G
  let R := MonoidAlgebra ℂ G
  letI : IsSemisimpleModule R reg.asModule :=
    (_root_.Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule reg).mp
      inferInstance
  letI : IsSimpleModule R ρ.asModule :=
    (_root_.Representation.irreducible_iff_isSimpleModule_asModule ρ).mp inferInstance
  letI : Nontrivial V := IsSimpleModule.nontrivial R ρ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let e : Intertwiner reg ρ ≃ₗ[ℂ] V :=
    _root_.Representation.leftRegularMapEquiv ρ
  let f : Intertwiner reg ρ := e.symm v
  have hf : f ≠ 0 := by
    intro hzero
    have hv' : e f = v := e.apply_symm_apply v
    rw [hzero, e.map_zero] at hv'
    exact hv hv'.symm
  let eM :=
    _root_.Representation.IntertwiningMap.equivLinearMapAsModule reg ρ
  have heM : eM f ≠ 0 := by
    intro hzero
    exact hf (eM.injective (hzero.trans eM.map_zero.symm))
  obtain ⟨S, hS⟩ :=
    LinearMap.linearEquiv_of_ne_zero (f := eM f) heM
  exact ⟨S, hS⟩

/-- The finite family of simple summands in a Maschke decomposition of the regular module
  contains a representative of every finite-dimensional irreducible complex representation. -/
theorem regular_simple_submodule_representatives_exhaust_irreducibles
    {G : Type*} [Group G] [Fintype G] :
    ∃ s : Set (Submodule (MonoidAlgebra ℂ G) (regularRepresentation ℂ G).asModule),
      s.Finite ∧
        (∀ S ∈ s, IsSimpleModule (MonoidAlgebra ℂ G) S) ∧
        (∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
          (ρ : RepresentationData ℂ G V) [IsIrreducible ρ],
          ∃ S ∈ s, Nonempty (ρ.asModule ≃ₗ[MonoidAlgebra ℂ G] S)) := by
  classical
  letI : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  let reg := regularRepresentation ℂ G
  let R := MonoidAlgebra ℂ G
  letI : IsSemisimpleModule R reg.asModule :=
    (_root_.Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule reg).mp
      inferInstance
  letI : Module.Finite ℂ reg.asModule := inferInstance
  letI : Module.Finite R reg.asModule := Module.Finite.of_restrictScalars_finite ℂ R reg.asModule
  obtain ⟨s, hIndep, hTop, hSimple⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top R reg.asModule
  have hFinite : Finite s := WellFoundedGT.finite_of_iSupIndep
      ((sSupIndep_iff s).mp hIndep) fun S =>
        (S.1.nontrivial_iff_ne_bot).mp (hSimple S.1 S.2).nontrivial
  letI : Finite s := hFinite
  refine ⟨s, Set.toFinite s, ?_⟩
  constructor
  · exact fun S hS => hSimple S hS
  · intro V _ _ _ ρ hρ
    letI : IsIrreducible ρ := hρ
    obtain ⟨U, ⟨e₁⟩⟩ := irreducible_occurs_in_regular_representation ρ
    letI : IsSimpleModule R ρ.asModule :=
      (_root_.Representation.irreducible_iff_isSimpleModule_asModule ρ).mp inferInstance
    letI : IsSimpleModule R U := IsSimpleModule.congr e₁.symm
    letI : ∀ m : s, IsSimpleModule R m.1 := fun m => hSimple m.1 m.2
    have hUle : U ≤ sSup s := by rw [hTop]; exact le_top
    obtain ⟨T, hT, ⟨e₂⟩⟩ := Submodule.linearEquiv_of_le_sSup U s hUle
    exact ⟨T, hT, ⟨e₁.trans e₂⟩⟩

universe uGroup

/-- A finite pairwise non-isomorphic family of simple regular submodules represents every finite-
  dimensional irreducible complex representation. -/
theorem finite_regular_irreducible_representatives
    {G : Type uGroup} [Group G] [Fintype G] :
    ∃ (ι : Type uGroup)
      (S : ι → Submodule (MonoidAlgebra ℂ G) (regularRepresentation ℂ G).asModule),
      Finite ι ∧
        (∀ i, IsSimpleModule (MonoidAlgebra ℂ G) (S i)) ∧
        (∀ i j, Nonempty (S i ≃ₗ[MonoidAlgebra ℂ G] S j) → i = j) ∧
        (∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
          (ρ : RepresentationData ℂ G V) [IsIrreducible ρ],
          ∃ i, Nonempty (ρ.asModule ≃ₗ[MonoidAlgebra ℂ G] S i)) := by
  classical
  obtain ⟨s, hFinite, hSimple, hExhaust⟩ :=
    regular_simple_submodule_representatives_exhaust_irreducibles (G := G)
  letI : Finite (↑s) := (Set.finite_coe_iff).2 hFinite
  letI : Fintype (↑s) := Fintype.ofFinite (↑s)
  let setoidS : Setoid (↑s) := {
    r := fun a b => Nonempty (a.1 ≃ₗ[MonoidAlgebra ℂ G] b.1)
    iseqv := ⟨
      fun a => ⟨LinearEquiv.refl (MonoidAlgebra ℂ G) a.1⟩,
      fun {a b} h => h.elim fun e => ⟨e.symm⟩,
      fun {a b c} h₁ h₂ => h₁.elim fun e₁ => h₂.elim fun e₂ => ⟨e₁.trans e₂⟩⟩ }
  letI : Setoid (↑s) := setoidS
  let ι : Type uGroup := Quotient setoidS
  let S : ι → Submodule (MonoidAlgebra ℂ G) (regularRepresentation ℂ G).asModule :=
    fun q => (Quotient.out q).1
  have hFiniteι : Finite ι :=
    Finite.of_surjective (Quotient.mk' : (↑s) → ι) Quotient.mk'_surjective
  letI : Finite ι := hFiniteι
  refine ⟨ι, S, hFiniteι, ?_⟩
  constructor
  · intro i
    exact hSimple (Quotient.out i).1 (Quotient.out i).2
  constructor
  · intro i j hij
    rw [← Quotient.out_eq i, ← Quotient.out_eq j]
    exact Quotient.sound hij
  · intro V _ _ _ ρ hρ
    letI : IsIrreducible ρ := hρ
    obtain ⟨T, hT, ⟨e₁⟩⟩ := hExhaust ρ
    let q : ι := Quotient.mk' ⟨T, hT⟩
    have hrel : Nonempty ((Quotient.out q).1 ≃ₗ[MonoidAlgebra ℂ G] T) := by
      have hq : Quotient.mk' (Quotient.out q) = Quotient.mk' ⟨T, hT⟩ := by
        change Quotient.mk' (Quotient.out q) = q
        exact Quotient.out_eq q
      change setoidS.r (Quotient.out q) ⟨T, hT⟩
      exact (Quotient.eq (r := setoidS)).mp hq
    obtain ⟨e₂⟩ := hrel
    exact ⟨q, ⟨e₁.trans e₂.symm⟩⟩

/-- A class function determines a central element of the complex group algebra by summing its
  values against inverse group elements. -/
theorem classFunction_groupAlgebraElement_central
    {G : Type*} [Group G] [Fintype G] {f : G → ℂ}
    (hf : IsClassFunction f) :
    (∑ g : G, f g • MonoidAlgebra.of ℂ G g⁻¹) ∈
      Submonoid.center (MonoidAlgebra ℂ G) := by
  classical
  let z : MonoidAlgebra ℂ G :=
    ∑ g : G, f g • MonoidAlgebra.of ℂ G g⁻¹
  have hconj (h g : G) : f (h⁻¹ * g * h) = f g := by
    simpa [mul_assoc] using hf g h⁻¹
  have hbase (h : G) :
      z * MonoidAlgebra.of ℂ G h = MonoidAlgebra.of ℂ G h * z := by
    let e : G ≃ G := MulAut.conj h⁻¹
    let F : G → MonoidAlgebra ℂ G :=
      fun x => f x • MonoidAlgebra.of ℂ G (h * x⁻¹)
    calc
      z * MonoidAlgebra.of ℂ G h =
          ∑ g : G, f g • MonoidAlgebra.of ℂ G (g⁻¹ * h) := by
            simp [z, Finset.sum_mul, smul_mul_assoc]
      _ = ∑ g : G, F (e g) := by
            apply Finset.sum_congr rfl
            intro g hg
            dsimp only [F]
            have he : e g = h⁻¹ * g * h := by
              simp [e, MulAut.conj_apply]
            rw [he, ← hconj h g]
            congr 1 <;> simp [mul_assoc]
      _ = ∑ g : G, F g := Equiv.sum_comp e F
      _ = MonoidAlgebra.of ℂ G h * z := by
            simp [F, z, Finset.mul_sum, mul_smul_comm]
  have hcomm : ∀ a : MonoidAlgebra ℂ G, z * a = a * z := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mul_add, add_mul, hx, hy]
    | single g c =>
        have hs : MonoidAlgebra.single g c = c • MonoidAlgebra.of ℂ G g := by
          simp [MonoidAlgebra.smul_single]
        rw [hs]
        calc
          z * (c • MonoidAlgebra.of ℂ G g) =
              c • (z * MonoidAlgebra.of ℂ G g) := by rw [mul_smul_comm]
          _ = c • (MonoidAlgebra.of ℂ G g * z) := by rw [hbase g]
          _ = (c • MonoidAlgebra.of ℂ G g) * z := by rw [smul_mul_assoc]
  exact Submonoid.mem_center_iff.mpr fun a => (hcomm a).symm
/-- If a class function is orthogonal to an irreducible character, its associated central group
  algebra element acts by zero on that irreducible representation. -/
theorem classFunction_orthogonal_irreducible_action_eq_zero
    {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : RepresentationData ℂ G V) [IsIrreducible ρ]
    {f : G → ℂ} (hf : IsClassFunction f)
    (horth : ∑ g : G, f g * star (character ρ g) = 0) :
    _root_.Representation.IntertwiningMap.centralAlgebraMul ρ
      (classFunction_groupAlgebraElement_central hf) = 0 := by
  classical
  let z : MonoidAlgebra ℂ G := ∑ g : G, f g • MonoidAlgebra.of ℂ G g⁻¹
  have hz : z ∈ Submonoid.center (MonoidAlgebra ℂ G) := by
    simpa [z] using classFunction_groupAlgebraElement_central hf
  let u : Intertwiner ρ ρ := _root_.Representation.IntertwiningMap.centralAlgebraMul ρ hz
  have htraceAction :
      LinearMap.trace ℂ V u.toLinearMap =
        ∑ g : G, f g * character ρ g⁻¹ := by
    change LinearMap.trace ℂ V (ρ.asAlgebraHom z) =
      ∑ g : G, f g * LinearMap.trace ℂ V (ρ g⁻¹)
    simp [z, _root_.Representation.asAlgebraHom_of]
  have htraceZero : LinearMap.trace ℂ V u.toLinearMap = 0 := by
    rw [htraceAction]
    simpa only [complex_character_inverse_eq_star] using horth
  obtain ⟨c, hc⟩ := schur_endomorphism_is_scalar ρ u
  have htraceScalar :
      LinearMap.trace ℂ V u.toLinearMap = c * (Module.finrank ℂ V : ℂ) := by
    rw [hc, _root_.Representation.IntertwiningMap.algebraMap_apply]
    rw [_root_.Representation.IntertwiningMap.toLinearMap_smul]
    change LinearMap.trace ℂ V (c • LinearMap.id) = _
    rw [map_smul, LinearMap.trace_id]
    simp [smul_eq_mul]
  letI : IsSimpleModule (MonoidAlgebra ℂ G) ρ.asModule :=
    (_root_.Representation.irreducible_iff_isSimpleModule_asModule ρ).mp inferInstance
  letI : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  have hdim : (Module.finrank ℂ V : ℂ) ≠ 0 := by
    exact_mod_cast Module.finrank_pos.ne'
  have hprod : c * (Module.finrank ℂ V : ℂ) = 0 := by
    rw [← htraceScalar, htraceZero]
  have hc0 : c = 0 := (mul_eq_zero.mp hprod).resolve_right hdim
  change u = 0
  rw [hc, hc0]
  simp

/-- If a class function is orthogonal to an irreducible character, its associated group-algebra
  element acts by zero on every vector. This scalar-action form keeps the representation's
  module instances fixed while evaluating the central intertwiner. -/
theorem classFunction_orthogonal_irreducible_action_apply_eq_zero
    {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : RepresentationData ℂ G V) [IsIrreducible ρ]
    {f : G → ℂ} (hf : IsClassFunction f)
    (horth : ∑ g : G, f g * star (character ρ g) = 0) (v : V) :
    ρ.asAlgebraHom (∑ g : G, f g • MonoidAlgebra.of ℂ G g⁻¹) v = 0 := by
  have hzero := classFunction_orthogonal_irreducible_action_eq_zero ρ hf horth
  have heval := congrArg (fun q : _root_.Representation.IntertwiningMap ρ ρ => q v) hzero
  calc
    ρ.asAlgebraHom (∑ g : G, f g • MonoidAlgebra.of ℂ G g⁻¹) v =
        (0 : _root_.Representation.IntertwiningMap ρ ρ) v := by
      simpa only [_root_.Representation.IntertwiningMap.centralAlgebraMul_apply] using heval
    _ = 0 := by simp

universe uRep

private noncomputable def regularSubmoduleRepresentation
    (k G : Type*) [Field k] [Group G]
    (S : Submodule k[G] (regularRepresentation k G).asModule) :=
  _root_.Representation.ofModule (k := k) (G := G) S

set_option backward.isDefEq.respectTransparency false in
private theorem regularSubmoduleRepresentation_apply
    (k G : Type*) [Field k] [Group G]
    (S : Submodule k[G] (regularRepresentation k G).asModule) (z : k[G]) (s : S) :
    (RestrictScalars.addEquiv k k[G] S)
      ((regularSubmoduleRepresentation k G S).asAlgebraHom z
        ((RestrictScalars.addEquiv k k[G] S).symm s)) = z • s := by
  rw [regularSubmoduleRepresentation, _root_.Representation.ofModule_asAlgebraHom_apply_apply]
  simp

private noncomputable def regularSubmoduleRepresentation_moduleEquiv
    (k G : Type*) [Field k] [Group G]
    (S : Submodule k[G] (regularRepresentation k G).asModule) :
    (regularSubmoduleRepresentation k G S).asModule ≃ₗ[k[G]] S := by
  let τ := regularSubmoduleRepresentation k G S
  let b := RestrictScalars.addEquiv k k[G] S
  let f : τ.asModule →ₗ[k[G]] S := {
    toFun := fun x => b (τ.asModuleEquiv x)
    map_add' := by intro x y; simp [b]
    map_smul' := by
      intro z x
      calc
        b (τ.asModuleEquiv (z • x)) = b (τ.asAlgebraHom z (τ.asModuleEquiv x)) := by
          rw [_root_.Representation.asModuleEquiv_map_smul]
        _ = z • b (τ.asModuleEquiv x) := by
          simpa [b, τ, regularSubmoduleRepresentation] using
            (regularSubmoduleRepresentation_apply k G S z (b (τ.asModuleEquiv x))) }
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    exact τ.asModuleEquiv.injective (b.injective h)
  · intro y
    refine ⟨τ.asModuleEquiv.symm (b.symm y), ?_⟩
    simp [f]

private noncomputable def regularSubmoduleRepresentation_equiv_of_moduleEquiv
    {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V]
    (ρ : RepresentationData k G V)
    (S : Submodule (MonoidAlgebra k G) (regularRepresentation k G).asModule)
    (e : ρ.asModule ≃ₗ[MonoidAlgebra k G] S) :
    ρ.Equiv (regularSubmoduleRepresentation k G S) := by
  let τ := regularSubmoduleRepresentation k G S
  let eS := regularSubmoduleRepresentation_moduleEquiv k G S
  let eM : ρ.asModule ≃ₗ[MonoidAlgebra k G] τ.asModule := e.trans eS.symm
  let eV : V ≃ₗ[k] RestrictScalars k (MonoidAlgebra k G) S :=
    ρ.asModuleEquiv.symm.trans ((eM.restrictScalars k).trans τ.asModuleEquiv)
  apply _root_.Representation.Equiv.mk eV
  intro g
  ext v
  change τ.asModuleEquiv (eM (ρ.asModuleEquiv.symm (ρ g v))) =
    τ g (τ.asModuleEquiv (eM (ρ.asModuleEquiv.symm v)))
  have hρg : ρ.asModuleEquiv.symm (ρ g v) =
      MonoidAlgebra.of k G g • ρ.asModuleEquiv.symm v :=
    _root_.Representation.asModuleEquiv_symm_map_rho ρ g v
  calc
    τ.asModuleEquiv (eM (ρ.asModuleEquiv.symm (ρ g v))) =
        τ.asModuleEquiv (MonoidAlgebra.of k G g • eM (ρ.asModuleEquiv.symm v)) := by
          rw [hρg, eM.map_smul]
    _ = τ g (τ.asModuleEquiv (eM (ρ.asModuleEquiv.symm v))) := by
          simpa using (_root_.Representation.asModuleEquiv_map_smul τ
            (MonoidAlgebra.of k G g) (eM (ρ.asModuleEquiv.symm v)))

private theorem regularSubmoduleRepresentation_equiv_implies_moduleEquiv
    {G : Type*} [Group G]
    (S T : Submodule (MonoidAlgebra ℂ G) (regularRepresentation ℂ G).asModule)
    (h : Nonempty ((regularSubmoduleRepresentation ℂ G S).Equiv
      (regularSubmoduleRepresentation ℂ G T))) :
    Nonempty (S ≃ₗ[MonoidAlgebra ℂ G] T) := by
  obtain ⟨φ⟩ := h
  let ρS := regularSubmoduleRepresentation ℂ G S
  let ρT := regularSubmoduleRepresentation ℂ G T
  let f : ρS.asModule →ₗ[MonoidAlgebra ℂ G] ρT.asModule :=
    (_root_.Representation.IntertwiningMap.equivLinearMapAsModule ρS ρT) φ.toIntertwiningMap
  have hfun (x : ρS.asModule) :
      ρT.asModuleEquiv (f x) = φ.toLinearEquiv (ρS.asModuleEquiv x) := rfl
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hxy' := congrArg ρT.asModuleEquiv hxy
      rw [hfun x, hfun y] at hxy'
      exact ρS.asModuleEquiv.injective (φ.toLinearEquiv.injective hxy')
    · intro y
      let x := ρS.asModuleEquiv.symm (φ.toLinearEquiv.symm (ρT.asModuleEquiv y))
      refine ⟨x, ?_⟩
      apply ρT.asModuleEquiv.injective
      rw [hfun x]
      simpa [x] using φ.toLinearEquiv.apply_symm_apply (ρT.asModuleEquiv y)
  let e := LinearEquiv.ofBijective f hf
  let eS := regularSubmoduleRepresentation_moduleEquiv ℂ G S
  let eT := regularSubmoduleRepresentation_moduleEquiv ℂ G T
  exact ⟨eS.symm.trans (e.trans eT)⟩


set_option backward.isDefEq.respectTransparency false in
private theorem simpleRegularSubmodule_irreducible
    (k G : Type*) [Field k] [Group G]
    (S : Submodule k[G] (regularRepresentation k G).asModule)
    (hS : IsSimpleModule k[G] S) :
    @Representation.IsIrreducible G k (RestrictScalars k k[G] S) _ _ _ _
      (regularSubmoduleRepresentation k G S) :=
  (Representation.isSimpleModule_iff_irreducible_ofModule (k := k) (G := G) S).mp hS



set_option backward.isDefEq.respectTransparency false in
private theorem regularSubmodule_restrictScalars_finiteDimensional
    {k G : Type*} [Field k] [Group G] [Fintype G]
    (S : Submodule k[G] (regularRepresentation k G).asModule) :
    FiniteDimensional k (RestrictScalars k k[G] S) := by
  let j : RestrictScalars k k[G] S →ₗ[k] (regularRepresentation k G).asModule :=
    { toFun := fun x => (RestrictScalars.addEquiv k k[G] S x : S)
      map_add' := by intro x y; rfl
      map_smul' := by
        intro c x
        rw [RingHom.id_apply, RestrictScalars.addEquiv_map_smul, Submodule.coe_smul,
          algebraMap_smul] }
  exact FiniteDimensional.of_injective j (fun _ _ h =>
    (RestrictScalars.addEquiv k k[G] S).injective (Subtype.ext h))

private noncomputable def representationOnSubmodule
    {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : RepresentationData k G V)
    (S : Submodule (MonoidAlgebra k G) ρ.asModule) :
    RepresentationData k G (S.restrictScalars k) :=
  _root_.Representation.ofModule' (k := k) (G := G) (S.restrictScalars k)

set_option backward.isDefEq.respectTransparency false in
private theorem representationOnSubmodule_apply
    {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : RepresentationData k G V)
    (S : Submodule (MonoidAlgebra k G) ρ.asModule)
    (z : MonoidAlgebra k G) (s : S.restrictScalars k) :
    (representationOnSubmodule ρ S).asAlgebraHom z s = z • s := by
  simp [representationOnSubmodule, _root_.Representation.asAlgebraHom_def,
    _root_.Representation.ofModule']

set_option backward.isDefEq.respectTransparency false in
private noncomputable def representationOnSubmodule_moduleEquiv
    {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : RepresentationData k G V)
    (S : Submodule (MonoidAlgebra k G) ρ.asModule) :
    (representationOnSubmodule ρ S).asModule ≃ₗ[MonoidAlgebra k G] S := by
  let τ := representationOnSubmodule ρ S
  let f : τ.asModule →ₗ[MonoidAlgebra k G] S.restrictScalars k := {
    toFun := τ.asModuleEquiv
    map_add' := by intro x y; exact τ.asModuleEquiv.map_add x y
    map_smul' := by
      intro z x
      rw [_root_.Representation.asModuleEquiv_map_smul]
      exact representationOnSubmodule_apply ρ S z (τ.asModuleEquiv x) }
  let e := LinearEquiv.ofBijective f ⟨τ.asModuleEquiv.injective, τ.asModuleEquiv.surjective⟩
  exact e.trans (Submodule.restrictScalarsEquiv (S := k) (p := S))

set_option backward.isDefEq.respectTransparency false in
private theorem representationOnSubmodule_finiteDimensional
    {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : RepresentationData ℂ G V)
    (S : Submodule (MonoidAlgebra ℂ G) ρ.asModule) :
    FiniteDimensional ℂ (S.restrictScalars ℂ) := by
  let j : S.restrictScalars ℂ →ₗ[ℂ] ρ.asModule := (S.restrictScalars ℂ).subtype
  exact FiniteDimensional.of_injective j (fun _ _ h => Subtype.ext h)

set_option backward.isDefEq.respectTransparency false in
private theorem representationOnSubmodule_irreducible
    {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] (ρ : RepresentationData ℂ G V)
    (S : Submodule (MonoidAlgebra ℂ G) ρ.asModule)
    (hS : IsSimpleModule (MonoidAlgebra ℂ G) S) :
    IsIrreducible (representationOnSubmodule ρ S) := by
  let τ := representationOnSubmodule ρ S
  letI : IsSimpleModule (MonoidAlgebra ℂ G) S := hS
  have hτ : IsSimpleModule (MonoidAlgebra ℂ G) τ.asModule :=
    IsSimpleModule.congr (representationOnSubmodule_moduleEquiv ρ S)
  exact (_root_.Representation.irreducible_iff_isSimpleModule_asModule τ).mpr hτ

set_option backward.isDefEq.respectTransparency false in
private noncomputable def representationDirectSumModuleEquiv
    {k G ι : Type*} [Field k] [Group G] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (τ : ∀ i, RepresentationData k G (V i)) :
    (_root_.Representation.directSum τ).asModule ≃ₗ[MonoidAlgebra k G]
      (DFinsupp (fun i : ι => (τ i).asModule)) := by
  let e₀ : (_root_.Representation.directSum τ).asModule ≃ₗ[k]
      DFinsupp (fun i : ι => (τ i).asModule) :=
    (_root_.Representation.directSum τ).asModuleEquiv.trans
      (DFinsupp.mapRange.linearEquiv (fun i : ι => (τ i).asModuleEquiv.symm))
  have he₀_apply (y : (_root_.Representation.directSum τ).asModule) (i : ι) :
      e₀ y i = (τ i).asModuleEquiv.symm ((_root_.Representation.directSum τ).asModuleEquiv y i) := by
    change ((DFinsupp.mapRange.linearEquiv
      (fun j : ι => (τ j).asModuleEquiv.symm))
        ((_root_.Representation.directSum τ).asModuleEquiv y)) i = _
    rw [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_apply]
  have he₀_g (y : (_root_.Representation.directSum τ).asModule) (g : G) (i : ι) :
      e₀ (((_root_.Representation.directSum τ) g)
        ((_root_.Representation.directSum τ).asModuleEquiv y)) i =
      (τ i) g (e₀ y i) := by
    rw [he₀_apply, he₀_apply]
    rfl
  let f : (_root_.Representation.directSum τ).asModule →ₗ[MonoidAlgebra k G]
      DFinsupp (fun i : ι => (τ i).asModule) := {
    toFun := e₀
    map_add' := e₀.map_add
    map_smul' := by
      intro z x
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp [add_smul, map_add, ha, hb]
      | single g c =>
        ext i
        rw [_root_.Representation.single_smul, e₀.map_smul]
        rw [DirectSum.smul_apply]
        rw [he₀_g]
        rw [DirectSum.smul_apply]
        simp only [RingHom.id_apply]
        rw [_root_.Representation.single_smul]
        rfl }
  exact LinearEquiv.ofBijective f ⟨e₀.injective, e₀.surjective⟩


set_option backward.isDefEq.respectTransparency false in
private noncomputable def representation_equiv_of_moduleEquiv
    {k G V W : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : RepresentationData k G V) (σ : RepresentationData k G W)
    (e : ρ.asModule ≃ₗ[MonoidAlgebra k G] σ.asModule) : ρ.Equiv σ := by
  let eV : V ≃ₗ[k] W :=
    ρ.asModuleEquiv.symm.trans ((e.restrictScalars k).trans σ.asModuleEquiv)
  apply _root_.Representation.Equiv.mk eV
  intro g
  ext v
  change σ.asModuleEquiv (e (ρ.asModuleEquiv.symm (ρ g v))) =
    σ g (σ.asModuleEquiv (e (ρ.asModuleEquiv.symm v)))
  have hρg : ρ.asModuleEquiv.symm (ρ g v) =
      MonoidAlgebra.of k G g • ρ.asModuleEquiv.symm v :=
    _root_.Representation.asModuleEquiv_symm_map_rho ρ g v
  calc
    σ.asModuleEquiv (e (ρ.asModuleEquiv.symm (ρ g v))) =
        σ.asModuleEquiv (MonoidAlgebra.of k G g • e (ρ.asModuleEquiv.symm v)) := by
          rw [hρg, e.map_smul]
    _ = σ g (σ.asModuleEquiv (e (ρ.asModuleEquiv.symm v))) := by
          simpa using (_root_.Representation.asModuleEquiv_map_smul σ
            (MonoidAlgebra.of k G g) (e (ρ.asModuleEquiv.symm v)))

private theorem representation_equiv_implies_moduleEquiv
    {k G V W : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (ρ : RepresentationData k G V) (σ : RepresentationData k G W)
    (h : Nonempty (ρ.Equiv σ)) :
    Nonempty (ρ.asModule ≃ₗ[MonoidAlgebra k G] σ.asModule) := by
  obtain ⟨φ⟩ := h
  let f : ρ.asModule →ₗ[MonoidAlgebra k G] σ.asModule :=
    _root_.Representation.IntertwiningMap.equivLinearMapAsModule ρ σ φ.toIntertwiningMap
  have hfun (x : ρ.asModule) :
      σ.asModuleEquiv (f x) = φ.toLinearEquiv (ρ.asModuleEquiv x) := rfl
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hxy' := congrArg σ.asModuleEquiv hxy
      rw [hfun x, hfun y] at hxy'
      exact ρ.asModuleEquiv.injective (φ.toLinearEquiv.injective hxy')
    · intro y
      let x := ρ.asModuleEquiv.symm (φ.toLinearEquiv.symm (σ.asModuleEquiv y))
      refine ⟨x, ?_⟩
      apply σ.asModuleEquiv.injective
      rw [hfun x]
      simpa [x] using φ.toLinearEquiv.apply_symm_apply (σ.asModuleEquiv y)
  exact ⟨LinearEquiv.ofBijective f hf⟩
/-- The representation on a regular summand with its base scalar structure retained. -/
noncomputable def regularSubmoduleSubspaceRepresentation
    (k G : Type*) [Field k] [Group G]
    (S : Submodule (MonoidAlgebra k G) (regularRepresentation k G).asModule) :
    RepresentationData k G (S.restrictScalars k) :=
  _root_.Representation.ofModule' (k := k) (G := G) (S.restrictScalars k)

theorem regularSubmoduleSubspaceRepresentation_apply
    (k G : Type*) [Field k] [Group G]
    (S : Submodule (MonoidAlgebra k G) (regularRepresentation k G).asModule)
    (z : MonoidAlgebra k G) (s : S.restrictScalars k) :
    (regularSubmoduleSubspaceRepresentation k G S).asAlgebraHom z s = z • s := by
  simp [regularSubmoduleSubspaceRepresentation, _root_.Representation.asAlgebraHom_def,
    _root_.Representation.ofModule']

noncomputable def regularSubmoduleSubspaceRepresentation_moduleEquiv
    (k G : Type*) [Field k] [Group G]
    (S : Submodule (MonoidAlgebra k G) (regularRepresentation k G).asModule) :
    (regularSubmoduleSubspaceRepresentation k G S).asModule ≃ₗ[MonoidAlgebra k G] S := by
  let τ := regularSubmoduleSubspaceRepresentation k G S
  let f : τ.asModule →ₗ[MonoidAlgebra k G] S.restrictScalars k := {
    toFun := τ.asModuleEquiv
    map_add' := by intro x y; exact τ.asModuleEquiv.map_add x y
    map_smul' := by
      intro z x
      rw [_root_.Representation.asModuleEquiv_map_smul]
      exact regularSubmoduleSubspaceRepresentation_apply k G S z (τ.asModuleEquiv x) }
  let e := LinearEquiv.ofBijective f ⟨τ.asModuleEquiv.injective, τ.asModuleEquiv.surjective⟩
  exact e.trans (Submodule.restrictScalarsEquiv (S := k) (p := S))

set_option backward.isDefEq.respectTransparency false in
private theorem regularSubmoduleSubspaceRepresentation_traceCharacter_eq
    (k G : Type*) [Field k] [Group G]
    (S : Submodule (MonoidAlgebra k G) (regularRepresentation k G).asModule) :
    @_root_.Representation.character G k (S.restrictScalars k) _ _ _ _
        (regularSubmoduleSubspaceRepresentation k G S) =
      @_root_.Representation.character G k (RestrictScalars k k[G] S) _ _ _ _
        (regularSubmoduleRepresentation k G S) := by
  exact _root_.Representation.char_iso
    (regularSubmoduleRepresentation_equiv_of_moduleEquiv
      (regularSubmoduleSubspaceRepresentation k G S) S
      (regularSubmoduleSubspaceRepresentation_moduleEquiv k G S))

set_option backward.isDefEq.respectTransparency false in
private theorem regularSubmoduleSubspaceRepresentation_traceCharacter_eq_complex
    {G : Type*} [Group G]
    (S : Submodule (MonoidAlgebra ℂ G) (regularRepresentation ℂ G).asModule) :
    @_root_.Representation.character G ℂ (S.restrictScalars ℂ) _ _ _ _
        (regularSubmoduleSubspaceRepresentation ℂ G S) =
      @_root_.Representation.character G ℂ (RestrictScalars ℂ (MonoidAlgebra ℂ G) S) _ _ _ _
        (regularSubmoduleRepresentation ℂ G S) := by
  exact regularSubmoduleSubspaceRepresentation_traceCharacter_eq ℂ G S








/-! The class functions are the scalar-valued functions on the finite conjugacy-class quotient. -/
def classFunctionSpace (G : Type*) [Group G] : Submodule ℂ (G → ℂ) where
  carrier := {f | IsClassFunction f}
  zero_mem' := by intro g h; simp [IsClassFunction]
  add_mem' := by
    intro f g hf hg
    change IsClassFunction f at hf
    change IsClassFunction g at hg
    change IsClassFunction (f + g)
    intro x y
    simp [IsClassFunction, hf x y, hg x y]
  smul_mem' := by
    intro c f hf
    change IsClassFunction f at hf
    change IsClassFunction (c • f)
    intro x y
    simp [IsClassFunction, hf x y]

/-- The character of a simple regular submodule, regarded as a class function. -/
noncomputable def regularSubmoduleCharacter
    {G : Type*} [Group G] [Fintype G]
    (S : Submodule (MonoidAlgebra ℂ G) (regularRepresentation ℂ G).asModule) :
    ↥(classFunctionSpace G) := by
  let ρ := regularSubmoduleSubspaceRepresentation ℂ G S
  letI : FiniteDimensional ℂ (S.restrictScalars ℂ) := inferInstance
  exact ⟨character ρ, character_isClassFunction (ρ := ρ)⟩



/-- The normalized Hermitian pairing on class functions. -/
noncomputable def classFunctionInnerProduct
    {G : Type*} [Group G] [Fintype G]
    (f g : classFunctionSpace G) : ℂ :=
  (Nat.card G : ℂ)⁻¹ * ∑ x : G, f.1 x * star (g.1 x)

set_option backward.isDefEq.respectTransparency false in
/-- Characters of simple regular submodules have the expected Hermitian pairing, with
the representation-theoretic equivalence condition on the restricted-scalar representations. -/
private theorem regularSubmoduleCharacter_innerProduct_eq_if_repEquiv
    {G : Type*} [Group G] [Fintype G]
    (S T : Submodule (MonoidAlgebra ℂ G) (regularRepresentation ℂ G).asModule)
    (hS : IsSimpleModule (MonoidAlgebra ℂ G) S)
    (hT : IsSimpleModule (MonoidAlgebra ℂ G) T) :
    classFunctionInnerProduct (regularSubmoduleCharacter S) (regularSubmoduleCharacter T) =
      if Nonempty ((regularSubmoduleRepresentation ℂ G T).Equiv
        (regularSubmoduleRepresentation ℂ G S)) then 1 else 0 := by
  classical
  change (Nat.card G : ℂ)⁻¹ * ∑ g : G,
    character (regularSubmoduleSubspaceRepresentation ℂ G S) g *
      star (character (regularSubmoduleSubspaceRepresentation ℂ G T) g) =
    if Nonempty ((regularSubmoduleRepresentation ℂ G T).Equiv
      (regularSubmoduleRepresentation ℂ G S)) then 1 else 0
  simp only [character]
  rw [regularSubmoduleSubspaceRepresentation_traceCharacter_eq_complex S,
    regularSubmoduleSubspaceRepresentation_traceCharacter_eq_complex T]
  have hpair := (@complex_character_orthogonality G
    (RestrictScalars ℂ (MonoidAlgebra ℂ G) S)
    (RestrictScalars ℂ (MonoidAlgebra ℂ G) T) _ _ _ _
    (regularSubmodule_restrictScalars_finiteDimensional (k := ℂ) (G := G) S) _ _
    (regularSubmodule_restrictScalars_finiteDimensional (k := ℂ) (G := G) T)
    (regularSubmoduleRepresentation ℂ G S) (regularSubmoduleRepresentation ℂ G T)).2
    (simpleRegularSubmodule_irreducible ℂ G S hS)
    (simpleRegularSubmodule_irreducible ℂ G T hT)
  exact hpair

/-- A pairwise inequivalent family of simple regular submodules gives an orthonormal family
of class functions. -/
private theorem regularSubmoduleCharacters_orthonormal
    {G ι : Type*} [Group G] [Fintype G]
    (S : ι → Submodule (MonoidAlgebra ℂ G) (regularRepresentation ℂ G).asModule)
    (hS : ∀ i, IsSimpleModule (MonoidAlgebra ℂ G) (S i))
    (hPairwise : ∀ i j, i ≠ j →
      ¬ Nonempty (S j ≃ₗ[MonoidAlgebra ℂ G] S i)) :
    ∀ i j, classFunctionInnerProduct (regularSubmoduleCharacter (S i))
      (regularSubmoduleCharacter (S j)) = if i = j then 1 else 0 := by
  classical
  intro i j
  have hpair := regularSubmoduleCharacter_innerProduct_eq_if_repEquiv
    (S i) (S j) (hS i) (hS j)
  by_cases hij : i = j
  · subst j
    have hself : Nonempty ((regularSubmoduleRepresentation ℂ G (S i)).Equiv
        (regularSubmoduleRepresentation ℂ G (S i))) := by
      exact ⟨_root_.Representation.Equiv.mk
        (LinearEquiv.refl ℂ (RestrictScalars ℂ (MonoidAlgebra ℂ G) (S i)))
        (fun g => by simp)⟩
    simpa [hself] using hpair
  · have hnot : ¬ Nonempty ((regularSubmoduleRepresentation ℂ G (S j)).Equiv
        (regularSubmoduleRepresentation ℂ G (S i))) := by
      intro he
      exact hPairwise i j hij
        (regularSubmoduleRepresentation_equiv_implies_moduleEquiv (S j) (S i) he)
    simpa [hij, hnot] using hpair



private noncomputable def classFunctionInnerProductLinearMap
    {G : Type*} [Group G] [Fintype G] (g : classFunctionSpace G) :
    classFunctionSpace G →ₗ[ℂ] ℂ := {
  toFun := fun f => classFunctionInnerProduct f g
  map_add' := by
    intro f h
    simp [classFunctionInnerProduct, Finset.sum_add_distrib, add_mul, mul_add]
  map_smul' := by
    intro c f
    change classFunctionInnerProduct (c • f) g = c • classFunctionInnerProduct f g
    simp only [classFunctionInnerProduct, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hsum :
        (∑ x : G, (c * f.1 x) * star (g.1 x)) =
          c * ∑ x : G, f.1 x * star (g.1 x) := by
      calc
        (∑ x : G, (c * f.1 x) * star (g.1 x)) =
            ∑ x : G, c * (f.1 x * star (g.1 x)) := by
              apply Finset.sum_congr rfl
              intro x hx
              ring
        _ = c * ∑ x : G, f.1 x * star (g.1 x) := by rw [← Finset.mul_sum]
    calc
      (Nat.card G : ℂ)⁻¹ * ∑ x : G, (c * f.1 x) * star (g.1 x) =
          (Nat.card G : ℂ)⁻¹ * (c * ∑ x : G, f.1 x * star (g.1 x)) := by
        rw [hsum]
      _ = c * ((Nat.card G : ℂ)⁻¹ * ∑ x : G, f.1 x * star (g.1 x)) := by ring }

/-- The inner-product coordinate functionals isolate coefficients of the representative
characters, so their orthonormality implies linear independence. -/
private theorem regularSubmoduleCharacters_linearIndependent
    {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    (S : ι → Submodule (MonoidAlgebra ℂ G) (regularRepresentation ℂ G).asModule)
    (hS : ∀ i, IsSimpleModule (MonoidAlgebra ℂ G) (S i))
    (hPairwise : ∀ i j, i ≠ j →
      ¬ Nonempty (S j ≃ₗ[MonoidAlgebra ℂ G] S i)) :
    LinearIndependent ℂ (fun i => regularSubmoduleCharacter (S i)) := by
  classical
  let χ : ι → classFunctionSpace G := fun i => regularSubmoduleCharacter (S i)
  change LinearIndependent ℂ χ
  rw [Fintype.linearIndependent_iff]
  intro c h i
  have horth : ∀ j k, classFunctionInnerProduct (χ j) (χ k) =
      if j = k then 1 else 0 := by
    simpa [χ] using regularSubmoduleCharacters_orthonormal S hS hPairwise
  have hmap := congrArg (classFunctionInnerProductLinearMap (χ i)) h
  rw [map_sum, map_zero] at hmap
  simp only [map_smul, classFunctionInnerProductLinearMap, smul_eq_mul] at hmap
  have hsumCoeff :
      (∑ j, c j * classFunctionInnerProduct (χ j) (χ i)) = c i := by
    calc
      (∑ j, c j * classFunctionInnerProduct (χ j) (χ i)) =
          ∑ j, if j = i then c i else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [horth j i]
        by_cases hji : j = i
        · subst j; simp
        · simp [hji]
      _ = c i := by simp
  calc
    c i = ∑ j, c j * classFunctionInnerProduct (χ j) (χ i) := hsumCoeff.symm
    _ = 0 := hmap




private theorem classFunction_value_at_conjugacy_representative
    {G : Type*} [Group G] {f : G → ℂ} (hf : IsClassFunction f) (g : G) :
    f (Quotient.out (ConjClasses.mk g)) = f g := by
  have hconj : IsConj (Quotient.out (ConjClasses.mk g)) g :=
    (ConjClasses.mk_eq_mk_iff_isConj).mp (Quotient.out_eq (ConjClasses.mk g))
  obtain ⟨h, hh⟩ := isConj_iff.mp hconj
  have hval := hf (Quotient.out (ConjClasses.mk g)) h
  rw [hh] at hval
  exact hval.symm

private noncomputable def classFunction_evalConjugacyRepresentative
    {G : Type*} [Group G] :
    classFunctionSpace G →ₗ[ℂ] ConjClasses G → ℂ := {
  toFun := fun f c => f.1 (Quotient.out c)
  map_add' := by intro f g; funext c; rfl
  map_smul' := by intro c f; funext x; rfl }

private theorem classFunction_evalConjugacyRepresentative_injective
    {G : Type*} [Group G] :
    Function.Injective (classFunction_evalConjugacyRepresentative (G := G)) := by
  intro f g h
  ext x
  have hx := congrFun h (ConjClasses.mk x)
  change f.1 (Quotient.out (ConjClasses.mk x)) =
    g.1 (Quotient.out (ConjClasses.mk x)) at hx
  rw [classFunction_value_at_conjugacy_representative f.2 x,
    classFunction_value_at_conjugacy_representative g.2 x] at hx
  exact hx

private theorem classFunction_evalConjugacyRepresentative_surjective
    {G : Type*} [Group G] :
    Function.Surjective (classFunction_evalConjugacyRepresentative (G := G)) := by
  classical
  intro F
  let f : classFunctionSpace G := ⟨fun g => F (ConjClasses.mk g), by
    intro g h
    change F (ConjClasses.mk (h * g * h⁻¹)) = F (ConjClasses.mk g)
    apply congrArg F
    apply (ConjClasses.mk_eq_mk_iff_isConj).2
    apply IsConj.symm
    exact isConj_iff.mpr ⟨h, rfl⟩⟩
  refine ⟨f, ?_⟩
  funext c
  change F (ConjClasses.mk (Quotient.out c)) = F c
  exact congrArg F (Quotient.out_eq c)

private noncomputable def classFunctionSpace_equiv_conjugacyClasses
    {G : Type*} [Group G] : classFunctionSpace G ≃ₗ[ℂ] (ConjClasses G → ℂ) :=
  LinearEquiv.ofBijective (classFunction_evalConjugacyRepresentative (G := G))
    ⟨classFunction_evalConjugacyRepresentative_injective,
      classFunction_evalConjugacyRepresentative_surjective⟩

theorem classFunctionSpace_finrank_eq_conjugacyClasses
    {G : Type*} [Group G] [Fintype G] :
    Module.finrank ℂ (classFunctionSpace G) = Fintype.card (ConjClasses G) := by
  classical
  rw [(classFunctionSpace_equiv_conjugacyClasses (G := G)).finrank_eq,
    Module.finrank_fintype_fun_eq_card (R := ℂ) (η := ConjClasses G)]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- A class function orthogonal to every irreducible character is zero. Maschke decomposition
  reduces the central action to irreducible summands, and left multiplication on the regular module
  is faithful by evaluation at the group-algebra unit. -/
theorem classFunction_orthogonal_to_irreducibles_eq_zero
    {G : Type uRep} [Group G] [Fintype G] {f : G → ℂ}
    (hf : IsClassFunction f)
    (horth : ∀ {V : Type uRep} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : RepresentationData ℂ G V), IsIrreducible ρ →
        ∑ g : G, f g * star (character ρ g) = 0) :
    f = 0 := by
  classical
  letI : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  let z : @MonoidAlgebra ℂ G (Field.toSemifield.toSemiring) := ∑ g : G, f g •
    @MonoidAlgebra.of ℂ G (Field.toSemifield.toSemiring) (inferInstance : MulOneClass G) g⁻¹
  let reg := regularRepresentation ℂ G
  obtain ⟨n, S, he, hSimple⟩ := completelyReducible_finite_direct_sum reg
  let e : reg.asModule ≃ₗ[MonoidAlgebra ℂ G] (Π₀ i : Fin n, S i) := Classical.choice he
  have hSaction (i : Fin n) (s : S i) : z • s = 0 := by
    let V : Type uRep := RestrictScalars ℂ (MonoidAlgebra ℂ G) (S i)
    let τ := regularSubmoduleRepresentation ℂ G (S i)
    have hτ : @_root_.Representation.IsIrreducible G ℂ (RestrictScalars ℂ (MonoidAlgebra ℂ G) (S i)) _ _ _ _ τ :=
      simpleRegularSubmodule_irreducible ℂ G (S i) (hSimple i)
    let b := RestrictScalars.addEquiv ℂ (MonoidAlgebra ℂ G) (S i)
    let v := b.symm s
    have hfinite := regularSubmodule_restrictScalars_finiteDimensional (k := ℂ) (G := G) (S i)
    have horthτ := @horth V _ _ hfinite τ hτ
    have hvz := @classFunction_orthogonal_irreducible_action_apply_eq_zero G V _ _ _ _
      hfinite τ hτ f hf horthτ v
    calc
      z • s = b (τ.asAlgebraHom z v) := by
        simpa [b, v, τ] using (regularSubmoduleRepresentation_apply ℂ G (S i) z s).symm
      _ = b 0 := congrArg b (by simpa only [z] using hvz)
      _ = 0 := by simp
  have hregular : ∀ x : reg.asModule, z • x = 0 := by
    intro x
    apply e.injective
    calc
      e (z • x) = z • e x := e.map_smul _ _
      _ = 0 := by
        ext i
        simpa using congrArg (fun y : S i => (y : reg.asModule))
          (hSaction i (e x i))
      _ = e 0 := by simp
  have hregularOne : reg.asAlgebraHom z 1 = 0 := by
    have h := congrArg reg.asModuleEquiv (hregular (reg.asModuleEquiv.symm 1))
    simpa using h
  have hmul : z * (1 : @MonoidAlgebra ℂ G (Field.toSemifield.toSemiring)) = 0 := by
    simpa [reg, regularRepresentation, _root_.Representation.leftRegular] using hregularOne
  have hz : z = 0 := by simpa using hmul
  funext g
  have hcoeff := congrArg
    (fun q : @MonoidAlgebra ℂ G (Field.toSemifield.toSemiring) => q.coeff g⁻¹) hz
  have hcoeffz : z.coeff g⁻¹ = f g := by
    calc
      z.coeff g⁻¹ = ∑ c : G, (Finsupp.single c⁻¹ (f c)) g⁻¹ := by simp [z]
      _ = ∑ c : G, (Finsupp.single c (f c⁻¹)) g⁻¹ := by
        simpa using (Equiv.sum_comp (Equiv.inv G)
          (fun c : G => (Finsupp.single c (f c⁻¹)) g⁻¹))
      _ = f g := by simp [Finsupp.single_apply]
  rw [hcoeffz] at hcoeff
  exact hcoeff

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
/-- The characters of an exhaustive family of pairwise inequivalent simple regular submodules
span all class functions. Subtracting the orthogonal projection leaves a class function
orthogonal to every irreducible character, hence zero by the central annihilator theorem. -/
theorem regularSubmoduleCharacters_span_eq_top
    {G : Type uRep} [Group G] [Fintype G] [Fintype ι]
    (S : ι → Submodule (MonoidAlgebra ℂ G) (regularRepresentation ℂ G).asModule)
    (hS : ∀ i, IsSimpleModule (MonoidAlgebra ℂ G) (S i))
    (hPairwise : ∀ i j, i ≠ j →
      ¬ Nonempty (S j ≃ₗ[MonoidAlgebra ℂ G] S i))
    (hExhaust : ∀ {V : Type uRep} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : RepresentationData ℂ G V) [IsIrreducible ρ],
        ∃ i, Nonempty (ρ.asModule ≃ₗ[MonoidAlgebra ℂ G] S i)) :
    Submodule.span ℂ (Set.range (fun i => regularSubmoduleCharacter (S i))) = ⊤ := by
  classical
  apply le_antisymm
  · exact le_top
  · intro f hf
    let χ : ι → classFunctionSpace G := fun i => regularSubmoduleCharacter (S i)
    let coeff : ι → ℂ := fun i => classFunctionInnerProduct f (χ i)
    let residual : classFunctionSpace G := f - ∑ i, coeff i • χ i
    have horthChars : ∀ i j, classFunctionInnerProduct (χ i) (χ j) =
        if i = j then 1 else 0 := by
      simpa [χ] using regularSubmoduleCharacters_orthonormal S hS hPairwise
    have hsumCoeff (i : ι) :
        (∑ j, coeff j * classFunctionInnerProduct (χ j) (χ i)) = coeff i := by
      calc
        (∑ j, coeff j * classFunctionInnerProduct (χ j) (χ i)) =
            ∑ j, if j = i then coeff i else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [horthChars j i]
          by_cases hji : j = i
          · subst j; simp
          · simp [hji]
        _ = coeff i := by simp
    have hpairResidual (i : ι) : classFunctionInnerProduct residual (χ i) = 0 := by
      calc
        classFunctionInnerProduct residual (χ i) =
            (classFunctionInnerProductLinearMap (χ i)) residual := rfl
        _ = classFunctionInnerProduct f (χ i) -
            ∑ j, coeff j * classFunctionInnerProduct (χ j) (χ i) := by
          change (classFunctionInnerProductLinearMap (χ i))
            (f - ∑ j, coeff j • χ j) = _
          rw [map_sub, map_sum]
          simp only [map_smul]
          rfl
        _ = 0 := by
          rw [hsumCoeff i]
          simp [coeff]
    have hresSum (i : ι) :
        ∑ g : G, residual.1 g * star ((χ i).1 g) = 0 := by
      have hp := hpairResidual i
      change (Nat.card G : ℂ)⁻¹ *
        (∑ g : G, residual.1 g * star ((χ i).1 g)) = 0 at hp
      have hcard : (Nat.card G : ℂ) ≠ 0 := by
        exact_mod_cast Nat.card_pos.ne'
      have hinv : (Nat.card G : ℂ)⁻¹ ≠ 0 := inv_ne_zero hcard
      exact (mul_eq_zero.mp hp).resolve_left hinv
    have horth : ∀ {V : Type uRep} [AddCommGroup V] [Module ℂ V]
        [FiniteDimensional ℂ V] (ρ : RepresentationData ℂ G V), IsIrreducible ρ →
        ∑ g : G, residual.1 g * star (character ρ g) = 0 := by
      intro V _ _ _ ρ hρ
      letI : IsIrreducible ρ := hρ
      obtain ⟨i, ⟨e⟩⟩ := hExhaust ρ
      have hchar : character ρ = (χ i).1 := by
        have eρ : ρ.Equiv (regularSubmoduleRepresentation ℂ G (S i)) :=
          regularSubmoduleRepresentation_equiv_of_moduleEquiv ρ (S i) e
        change @_root_.Representation.character G ℂ V _ _ _ _ ρ =
          @_root_.Representation.character G ℂ ((S i).restrictScalars ℂ) _ _ _ _
            (regularSubmoduleSubspaceRepresentation ℂ G (S i))
        calc
          @_root_.Representation.character G ℂ V _ _ _ _ ρ =
              @_root_.Representation.character G ℂ (RestrictScalars ℂ (MonoidAlgebra ℂ G) (S i)) _ _ _ _
                (regularSubmoduleRepresentation ℂ G (S i)) :=
            _root_.Representation.char_iso eρ
          _ = @_root_.Representation.character G ℂ ((S i).restrictScalars ℂ) _ _ _ _
                (regularSubmoduleSubspaceRepresentation ℂ G (S i)) :=
            (regularSubmoduleSubspaceRepresentation_traceCharacter_eq_complex (S i)).symm
          _ = (χ i).1 := rfl
      simpa only [hchar] using hresSum i
    have hresFun : residual.1 = 0 :=
      classFunction_orthogonal_to_irreducibles_eq_zero residual.2 horth
    have hres : residual = 0 := by
      ext g
      exact congrFun hresFun g
    have hdecomp : f = ∑ i, coeff i • χ i := by
      change f - ∑ i, coeff i • χ i = 0 at hres
      exact sub_eq_zero.mp hres
    have hsumMem : (∑ i, coeff i • χ i) ∈ Submodule.span ℂ (Set.range χ) :=
      Submodule.sum_mem _ fun i hi =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [hdecomp]
    exact hsumMem

/-- An exhaustive finite family of pairwise inequivalent simple regular submodules has
characters forming a basis of the class functions, indexed by the conjugacy classes. -/
theorem exists_regular_irreducible_character_basis
    {G : Type uGroup} [Group G] [Fintype G] :
    ∃ (ι : Type uGroup)
      (S : ι → Submodule (MonoidAlgebra ℂ G) (regularRepresentation ℂ G).asModule),
      Finite ι ∧
        (∀ i, IsSimpleModule (MonoidAlgebra ℂ G) (S i)) ∧
        (∀ i j, Nonempty (S i ≃ₗ[MonoidAlgebra ℂ G] S j) → i = j) ∧
        ∃ b : Module.Basis ι ℂ (classFunctionSpace G),
          (∀ i, b i = regularSubmoduleCharacter (S i)) ∧
            Nat.card ι = Fintype.card (ConjClasses G) := by
  classical
  obtain ⟨ι, S, hFinite, hSimple, hDistinct, hExhaust⟩ :=
    finite_regular_irreducible_representatives (G := G)
  letI : Finite ι := hFinite
  letI : Fintype ι := Fintype.ofFinite ι
  have hPairwise : ∀ i j, i ≠ j →
      ¬ Nonempty (S j ≃ₗ[MonoidAlgebra ℂ G] S i) := by
    intro i j hij he
    exact hij (hDistinct j i he).symm
  have hlin := regularSubmoduleCharacters_linearIndependent S hSimple hPairwise
  have hspan := regularSubmoduleCharacters_span_eq_top S hSimple hPairwise hExhaust
  let b : Module.Basis ι ℂ (classFunctionSpace G) := Module.Basis.mk hlin hspan.ge
  have hcard : Nat.card ι = Fintype.card (ConjClasses G) := by
    rw [Nat.card_eq_fintype_card, ← Module.finrank_eq_card_basis b,
      classFunctionSpace_finrank_eq_conjugacyClasses]
  refine ⟨ι, S, hFinite, hSimple, hDistinct, ?_⟩
  refine ⟨b, ?_, hcard⟩
  intro i
  change Module.Basis.mk hlin hspan.ge i = regularSubmoduleCharacter (S i)
  exact Module.Basis.mk_apply hlin hspan.ge i











private theorem isSimpleModule_of_equiv
    {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M ≃ N)
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (r : R) x, f (r • x) = r • f x)
    (hN : IsSimpleModule R N) : IsSimpleModule R M := by
  let e : M ≃ₗ[R] N := { toEquiv := f, map_add' := hadd, map_smul' := hsmul }
  letI : IsSimpleModule R N := hN
  exact IsSimpleModule.congr e

private def linearEquiv_of_equiv
    {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] (f : M ≃ N)
    (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (r : R) x, f (r • x) = r • f x) : M ≃ₗ[R] N :=
  { toEquiv := f, map_add' := hadd, map_smul' := hsmul }

/-- Every finite-dimensional complex representation is a direct sum of members of the finite
  pairwise inequivalent family of irreducible regular summands. For each representative `i`, its
  copies are indexed by the fiber of `κ` over `i`; that fiber has cardinality `m i`. The normalized
  character pairing and the equivariant Hom dimension both equal this multiplicity. -/
@[book_ref "co4-u5-cor-decomposition"]
theorem complex_representation_decomposition
    {G : Type uGroup} {V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : RepresentationData ℂ G V) :
    ∃ (ι : Type uGroup)
      (S : ι → Submodule (MonoidAlgebra ℂ G) (regularRepresentation ℂ G).asModule),
      Finite ι ∧
        (∀ i, IsSimpleModule (MonoidAlgebra ℂ G) (S i)) ∧
          (∀ i j, Nonempty (S i ≃ₗ[MonoidAlgebra ℂ G] S j) → i = j) ∧
            ∃ (n : ℕ) (κ : Fin n → ι) (m : ι → ℕ),
              (∀ i, m i = Fintype.card {j : Fin n // κ j = i}) ∧
                Nonempty (ρ.Equiv (_root_.Representation.directSum
                  (fun p : Σ i : ι, {j : Fin n // κ j = i} =>
                    regularSubmoduleSubspaceRepresentation ℂ G (S p.1)))) ∧
                  (∀ i, (Nat.card G : ℂ)⁻¹ * ∑ g : G, character ρ g *
                    star (character (regularSubmoduleSubspaceRepresentation ℂ G (S i)) g) = (m i : ℂ) ∧
                    Module.finrank ℂ
                      (Intertwiner (regularSubmoduleSubspaceRepresentation ℂ G (S i)) ρ) = m i) := by
  classical
  letI : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  letI : IsCompletelyReducible ρ := (maschke ρ).1
  obtain ⟨N, U, ⟨eMaschke⟩, hU⟩ := completelyReducible_finite_direct_sum ρ
  obtain ⟨ι, S, hFinite, hSimple, hDistinct, hExhaust⟩ :=
    finite_regular_irreducible_representatives (G := G)
  letI : Finite ι := hFinite
  letI : Fintype ι := Fintype.ofFinite ι
  let τSub : (i : ι) → RepresentationData ℂ G ((S i).restrictScalars ℂ) :=
    fun i => regularSubmoduleSubspaceRepresentation ℂ G (S i)
  let τU : (j : Fin N) → RepresentationData ℂ G ((U j).restrictScalars ℂ) :=
    fun j => representationOnSubmodule ρ (U j)
  letI : (j : Fin N) → FiniteDimensional ℂ ((U j).restrictScalars ℂ) :=
    fun j => representationOnSubmodule_finiteDimensional ρ (U j)
  letI : (j : Fin N) → IsIrreducible (τU j) :=
    fun j => representationOnSubmodule_irreducible ρ (U j) (hU j)
  have hτIrred (i : ι) : IsIrreducible (τSub i) := by
    letI : AddCommGroup (τSub i).asModule := by
      change AddCommGroup ((S i).restrictScalars ℂ)
      infer_instance
    let moduleInst : Module (MonoidAlgebra ℂ G) (τSub i).asModule :=
      Module.compHom ((S i).restrictScalars ℂ) ((τSub i).asAlgebraHom).toRingHom
    letI : Module (MonoidAlgebra ℂ G) (τSub i).asModule := moduleInst
    let e := regularSubmoduleSubspaceRepresentation_moduleEquiv ℂ G (S i)
    have hs : @IsSimpleModule (MonoidAlgebra ℂ G) inferInstance
        ((τSub i).asModule) inferInstance moduleInst :=
      @isSimpleModule_of_equiv (MonoidAlgebra ℂ G) ((τSub i).asModule) (S i)
        inferInstance inferInstance inferInstance
        moduleInst
        inferInstance e.toEquiv
        (fun x y => by
          change e (x + y) = e x + e y
          exact e.map_add x y)
        (fun r x => by
          dsimp [e, regularSubmoduleSubspaceRepresentation_moduleEquiv,
            LinearEquiv.ofBijective, Submodule.restrictScalarsEquiv]
          change (τSub i).asModuleEquiv (r • x) = r • (τSub i).asModuleEquiv x
          change (τSub i).asAlgebraHom r ((τSub i).asModuleEquiv x) =
            r • (τSub i).asModuleEquiv x
          exact regularSubmoduleSubspaceRepresentation_apply ℂ G (S i) r
            ((τSub i).asModuleEquiv x)) (hSimple i)
    change IsIrreducible (regularSubmoduleSubspaceRepresentation ℂ G (S i))
    exact (@_root_.Representation.irreducible_iff_isSimpleModule_asModule
      G ℂ ((S i).restrictScalars ℂ) inferInstance inferInstance inferInstance inferInstance
      (regularSubmoduleSubspaceRepresentation ℂ G (S i))).2 hs
  let κ : Fin N → ι := fun j => Classical.choose (hExhaust (τU j))
  have hκ (j : Fin N) : Nonempty ((τU j).asModule ≃ₗ[MonoidAlgebra ℂ G] S (κ j)) :=
    Classical.choose_spec (hExhaust (τU j))
  let m : ι → ℕ := fun i => Fintype.card {j : Fin N // κ j = i}
  let τK := fun j : Fin N => τSub (κ j)
  let τF : (p : Σ i : ι, {j : Fin N // κ j = i}) → RepresentationData ℂ G ((S p.1).restrictScalars ℂ) :=
    fun p => τSub p.1
  let eIndexModule (j : Fin N) : (τU j).asModule ≃ₗ[MonoidAlgebra ℂ G] (τK j).asModule :=
    (Classical.choice (hκ j)).trans
      (regularSubmoduleSubspaceRepresentation_moduleEquiv ℂ G (S (κ j))).symm
  let eIndexD : DFinsupp (fun j : Fin N => (τU j).asModule) ≃ₗ[MonoidAlgebra ℂ G]
      DFinsupp (fun j : Fin N => (τK j).asModule) :=
    DFinsupp.mapRange.linearEquiv eIndexModule
  let eMaschkeD : ρ.asModule ≃ₗ[MonoidAlgebra ℂ G]
      DFinsupp (fun j : Fin N => (τU j).asModule) :=
    eMaschke.trans (DFinsupp.mapRange.linearEquiv fun j =>
      (representationOnSubmodule_moduleEquiv ρ (U j)).symm)
  let eDirectSum := representationDirectSumModuleEquiv τK
  let eRawEquiv : ρ.asModule ≃ (_root_.Representation.directSum τK).asModule :=
    eMaschkeD.toEquiv.trans (eIndexD.toEquiv.trans eDirectSum.symm.toEquiv)
  have hRawAdd (x y : ρ.asModule) : eRawEquiv (x + y) = eRawEquiv x + eRawEquiv y := by
    dsimp [eRawEquiv]
    rw [eMaschkeD.map_add, eIndexD.map_add, eDirectSum.symm.map_add]
  have hRawSmul (z : MonoidAlgebra ℂ G) (x : ρ.asModule) :
      eRawEquiv (z • x) = z • eRawEquiv x := by
    dsimp [eRawEquiv]
    rw [eMaschkeD.map_smul, eIndexD.map_smul, eDirectSum.symm.map_smul]
  let eRawModule : ρ.asModule ≃ₗ[MonoidAlgebra ℂ G] (_root_.Representation.directSum τK).asModule :=
    linearEquiv_of_equiv eRawEquiv hRawAdd hRawSmul
  let eRawRep : ρ.Equiv (_root_.Representation.directSum τK) := by
    let σ := _root_.Representation.directSum τK
    let eV : V ≃ₗ[ℂ] _ :=
      ρ.asModuleEquiv.symm.trans ((eRawModule.restrictScalars ℂ).trans σ.asModuleEquiv)
    apply _root_.Representation.Equiv.mk eV
    intro g
    apply LinearMap.ext
    intro v
    dsimp [eV]
    change σ.asModuleEquiv ((eRawModule.restrictScalars ℂ) (ρ.asModuleEquiv.symm (ρ g v))) =
      σ g (σ.asModuleEquiv ((eRawModule.restrictScalars ℂ) (ρ.asModuleEquiv.symm v)))
    have hρg : ρ.asModuleEquiv.symm (ρ g v) =
        MonoidAlgebra.of ℂ G g • ρ.asModuleEquiv.symm v :=
      _root_.Representation.asModuleEquiv_symm_map_rho ρ g v
    calc
      σ.asModuleEquiv ((eRawModule.restrictScalars ℂ) (ρ.asModuleEquiv.symm (ρ g v))) =
          σ.asModuleEquiv ((eRawModule.restrictScalars ℂ)
            (MonoidAlgebra.of ℂ G g • ρ.asModuleEquiv.symm v)) := by
        rw [hρg]
      _ = σ.asModuleEquiv (MonoidAlgebra.of ℂ G g • eRawModule (ρ.asModuleEquiv.symm v)) := by
        congr 1
        change eRawModule (MonoidAlgebra.of ℂ G g • ρ.asModuleEquiv.symm v) =
          MonoidAlgebra.of ℂ G g • eRawModule (ρ.asModuleEquiv.symm v)
        exact eRawModule.map_smul _ _
      _ = σ g (σ.asModuleEquiv (eRawModule (ρ.asModuleEquiv.symm v))) := by
        simpa using (_root_.Representation.asModuleEquiv_map_smul σ
          (MonoidAlgebra.of ℂ G g) (eRawModule (ρ.asModuleEquiv.symm v)))
  let eFiber : (Σ i : ι, {j : Fin N // κ j = i}) ≃ Fin N := Equiv.sigmaFiberEquiv κ
  have hFiber (p : Σ i : ι, {j : Fin N // κ j = i}) : κ (eFiber p) = p.1 := by
    change κ p.2.val = p.1
    exact p.2.property
  let eFiberFamily : ∀ p : Σ i : ι, {j : Fin N // κ j = i},
      (τSub (κ (eFiber p))).asModule ≃ₗ[MonoidAlgebra ℂ G] (τF p).asModule := by
    intro p
    rw [hFiber p]
  let eReindex : DFinsupp (fun j : Fin N => (τK j).asModule) ≃ₗ[MonoidAlgebra ℂ G]
      DFinsupp (fun p : Σ i : ι, {j : Fin N // κ j = i} => (τF p).asModule) :=
    (DFinsupp.domLCongr (R := MonoidAlgebra ℂ G) eFiber.symm).trans
      (DFinsupp.mapRange.linearEquiv eFiberFamily)
  let eFinalModule : ρ.asModule ≃ₗ[MonoidAlgebra ℂ G]
      (_root_.Representation.directSum τF).asModule :=
    eRawModule.trans ((representationDirectSumModuleEquiv τK).trans
      (eReindex.trans (representationDirectSumModuleEquiv τF).symm))
  let eFinalRep : ρ.Equiv (_root_.Representation.directSum τF) := by
    let σ := _root_.Representation.directSum τF
    let eV : V ≃ₗ[ℂ] _ :=
      ρ.asModuleEquiv.symm.trans ((eFinalModule.restrictScalars ℂ).trans σ.asModuleEquiv)
    apply _root_.Representation.Equiv.mk eV
    intro g
    apply LinearMap.ext
    intro v
    dsimp [eV]
    change σ.asModuleEquiv ((eFinalModule.restrictScalars ℂ) (ρ.asModuleEquiv.symm (ρ g v))) =
      σ g (σ.asModuleEquiv ((eFinalModule.restrictScalars ℂ) (ρ.asModuleEquiv.symm v)))
    have hρg : ρ.asModuleEquiv.symm (ρ g v) =
        MonoidAlgebra.of ℂ G g • ρ.asModuleEquiv.symm v :=
      _root_.Representation.asModuleEquiv_symm_map_rho ρ g v
    calc
      σ.asModuleEquiv ((eFinalModule.restrictScalars ℂ) (ρ.asModuleEquiv.symm (ρ g v))) =
          σ.asModuleEquiv ((eFinalModule.restrictScalars ℂ)
            (MonoidAlgebra.of ℂ G g • ρ.asModuleEquiv.symm v)) := by
        rw [hρg]
      _ = σ.asModuleEquiv (MonoidAlgebra.of ℂ G g • eFinalModule (ρ.asModuleEquiv.symm v)) := by
        congr 1
        change eFinalModule (MonoidAlgebra.of ℂ G g • ρ.asModuleEquiv.symm v) =
          MonoidAlgebra.of ℂ G g • eFinalModule (ρ.asModuleEquiv.symm v)
        exact eFinalModule.map_smul _ _
      _ = σ g (σ.asModuleEquiv (eFinalModule (ρ.asModuleEquiv.symm v))) := by
        simpa using (_root_.Representation.asModuleEquiv_map_smul σ
          (MonoidAlgebra.of ℂ G g) (eFinalModule (ρ.asModuleEquiv.symm v)))
  have hchar : character ρ = ∑ j : Fin N, character (τK j) := by
    calc
      character ρ = character (_root_.Representation.directSum τK) :=
        _root_.Representation.char_iso eRawRep
      _ = ∑ j : Fin N, character (τK j) := by
        simpa [character] using representation_character_directSum τK
  have hcharAt (g : G) : character ρ g = ∑ j : Fin N, character (τK j) g :=
    by simpa using congrFun hchar g
  have hIso (j : Fin N) (i : ι) : Nonempty ((τSub i).Equiv (τK j)) ↔ κ j = i := by
    constructor
    · intro h
      obtain ⟨e⟩ := representation_equiv_implies_moduleEquiv (τSub i) (τK j) h
      have hS : Nonempty (S i ≃ₗ[MonoidAlgebra ℂ G] S (κ j)) :=
        ⟨(regularSubmoduleSubspaceRepresentation_moduleEquiv ℂ G (S i)).symm.trans
          (e.trans (regularSubmoduleSubspaceRepresentation_moduleEquiv ℂ G (S (κ j))))⟩
      exact (hDistinct i (κ j) hS).symm
    · intro h
      subst i
      exact ⟨_root_.Representation.Equiv.mk
        (LinearEquiv.refl ℂ ((S (κ j)).restrictScalars ℂ))
        (fun _ => rfl)⟩
  have horth (j : Fin N) (i : ι) :
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, character (τK j) g * star (character (τSub i) g) =
        if κ j = i then (1 : ℂ) else 0 := by
    letI : FiniteDimensional ℂ ((S (κ j)).restrictScalars ℂ) := inferInstance
    letI : FiniteDimensional ℂ ((S i).restrictScalars ℂ) := inferInstance
    simpa only [hIso j i] using
      (complex_character_orthogonality (τK j) (τSub i)).2 (hτIrred (κ j)) (hτIrred i)
  have hpair (i : ι) :
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, character ρ g * star (character (τSub i) g) = (m i : ℂ) := by
    calc
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, character ρ g * star (character (τSub i) g) =
          (Nat.card G : ℂ)⁻¹ * ∑ g : G, (∑ j : Fin N, character (τK j) g) * star (character (τSub i) g) := by
        congr 1
        apply Finset.sum_congr rfl
        intro g hg
        rw [hcharAt g, Finset.sum_mul]
      _ = (Nat.card G : ℂ)⁻¹ * ∑ g : G, ∑ j : Fin N,
            character (τK j) g * star (character (τSub i) g) := by
        congr 1
        apply Finset.sum_congr rfl
        intro g hg
        exact Finset.sum_mul Finset.univ (fun j : Fin N => character (τK j) g)
          (star (character (τSub i) g))
      _ = (Nat.card G : ℂ)⁻¹ * ∑ j : Fin N, ∑ g : G,
            character (τK j) g * star (character (τSub i) g) := by
        congr 1
        exact Finset.sum_comm
      _ = ∑ j : Fin N, (Nat.card G : ℂ)⁻¹ * ∑ g : G,
            character (τK j) g * star (character (τSub i) g) := by
        exact Finset.mul_sum Finset.univ
          (fun j : Fin N => ∑ g : G, character (τK j) g * star (character (τSub i) g))
          (Nat.card G : ℂ)⁻¹
      _ = ∑ j : Fin N, if κ j = i then (1 : ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        exact horth j i
      _ = (m i : ℂ) := by
        dsimp [m]
        rw [Finset.sum_boole, ← Fintype.card_subtype (fun j : Fin N => κ j = i)]
  have hhom (i : ι) : Module.finrank ℂ (Intertwiner (τSub i) ρ) = m i := by
    have hcast : (Module.finrank ℂ (Intertwiner (τSub i) ρ) : ℂ) = (m i : ℂ) := by
      calc
        (Module.finrank ℂ (Intertwiner (τSub i) ρ) : ℂ) =
            (Nat.card G : ℂ)⁻¹ * ∑ g : G, character ρ g * star (character (τSub i) g) :=
          (complex_character_orthogonality ρ (τSub i)).1.symm
        _ = (m i : ℂ) := hpair i
    exact_mod_cast hcast
  refine ⟨ι, S, hFinite, hSimple, hDistinct, N, κ, m, ?_, ?_, ?_⟩
  · intro i
    rfl
  · exact ⟨eFinalRep⟩
  · intro i
    exact ⟨hpair i, hhom i⟩
/-! ## Deliberately unformalized chapter material

The finite regular list, orthonormal character basis, conjugacy-class count, and decomposition of arbitrary
finite-dimensional complex representations with character-pairing and equivariant Hom multiplicities are
formalized above. The concrete matrix examples and the five exercises require separate calculations
beyond the general APIs formalized here.
- There is no Typst correction: the mathematical statements checked against the worked solutions are consistent.
-/

end AlgebraAndRepresentation.RepresentationTheory

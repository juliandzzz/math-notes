module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace Categories.DerivedModelInfinityHoTT

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

/-! ## Representable exactness for distinguished triangles -/

section TriangulatedExactness

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [HasZeroObject C] [∀ (n : ℤ), (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]

/-- The covariant representable functor `Hom(W, -)` is exact at the middle term
of every distinguished triangle. -/
@[book_ref "p2-dih-prop-les"]
theorem representable_exact_at_middle {T : Triangle C} (hT : T ∈ distTriang C)
    (W : C) (φ : W ⟶ T.obj₂) (hφ : φ ≫ T.mor₂ = 0) :
    ∃ ψ : W ⟶ T.obj₁, φ = ψ ≫ T.mor₁ :=
  T.coyoneda_exact₂ hT φ hφ

/-- `Hom(W, -)` sends the short complex of a distinguished triangle to an exact
short complex of abelian groups. This is the representable instance of the
homological-functor exactness theorem in Mathlib. -/
@[book_ref "p2-dih-prop-les"]
theorem representable_triangle_short_exact (T : Triangle C)
    (hT : T ∈ distTriang C) (W : C) :
    ((shortComplexOfDistTriangle T hT).map
      (preadditiveCoyoneda.obj (Opposite.op W))).Exact := by
  exact (preadditiveCoyoneda.obj (Opposite.op W)).map_distinguished_exact T hT

end TriangulatedExactness

/-! ## Lifting properties: the algebraic core of Quillen's axioms -/

section LiftingProperties

universe u

variable {C : Type u} [Category C]

/-- A morphism `i` has the left lifting property with respect to `p` if every
commutative square with `i` on the left and `p` on the right admits a diagonal. -/
@[book_ref "p2-dih-def-model"]
def HasLLP {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y) : Prop :=
  ∀ (u : A ⟶ X) (v : B ⟶ Y), u ≫ p = i ≫ v →
    ∃ d : B ⟶ X, i ≫ d = u ∧ d ≫ p = v

/-- Left lifting properties are closed under composition of the left-hand maps. -/
@[book_ref "p2-dih-def-model"]
theorem hasLLP_comp {A B D X Y : C} (i : A ⟶ B) (j : B ⟶ D) (p : X ⟶ Y)
    (hi : HasLLP i p) (hj : HasLLP j p) : HasLLP (i ≫ j) p := by
  intro u v huv
  have hsq : u ≫ p = i ≫ (j ≫ v) := by simpa [Category.assoc] using huv
  obtain ⟨d₁, h₁, h₂⟩ := hi u (j ≫ v) hsq
  obtain ⟨d₂, h₃, h₄⟩ := hj d₁ v h₂
  refine ⟨d₂, ?_, h₄⟩
  calc
    (i ≫ j) ≫ d₂ = i ≫ (j ≫ d₂) := Category.assoc _ _ _
    _ = i ≫ d₁ := by rw [h₃]
    _ = u := h₁

/-- A pushout square, with its universal factorization and uniqueness properties.
This definition records exactly the data needed to transport a lifting problem. -/
structure PushoutSquare {A B X D : C} (i : A ⟶ B) (f : A ⟶ X)
    (g : B ⟶ D) (j : X ⟶ D) where
  condition : i ≫ g = f ≫ j
  desc : ∀ {Z : C} (b : B ⟶ Z) (c : X ⟶ Z), i ≫ b = f ≫ c →
    ∃ d : D ⟶ Z, g ≫ d = b ∧ j ≫ d = c
  uniq : ∀ {Z : C} (b : B ⟶ Z) (c : X ⟶ Z) (_h : i ≫ b = f ≫ c)
    (d₁ d₂ : D ⟶ Z), g ≫ d₁ = b → j ≫ d₁ = c →
    g ≫ d₂ = b → j ≫ d₂ = c → d₁ = d₂

/-- The left lifting property is preserved by pushout. -/
@[book_ref "p2-dih-def-model"]
theorem hasLLP_pushout {A B X D Y Z : C} {i : A ⟶ B} {f : A ⟶ X}
    {g : B ⟶ D} {j : X ⟶ D} (sq : PushoutSquare i f g j)
    {p : Y ⟶ Z} (hi : HasLLP i p) : HasLLP j p := by
  intro u v huv
  have hsq : (f ≫ u) ≫ p = i ≫ (g ≫ v) := by
    calc
      (f ≫ u) ≫ p = f ≫ (u ≫ p) := Category.assoc _ _ _
      _ = f ≫ (j ≫ v) := by rw [huv]
      _ = (f ≫ j) ≫ v := (Category.assoc _ _ _).symm
      _ = (i ≫ g) ≫ v := by rw [← sq.condition]
      _ = i ≫ (g ≫ v) := Category.assoc _ _ _
  obtain ⟨b, hib, hbp⟩ := hi (f ≫ u) (g ≫ v) hsq
  obtain ⟨d, hdg, hdj⟩ := sq.desc b u hib
  have hcomp : i ≫ (g ≫ v) = f ≫ (j ≫ v) := by
    calc
      i ≫ (g ≫ v) = (i ≫ g) ≫ v := (Category.assoc _ _ _).symm
      _ = (f ≫ j) ≫ v := by rw [sq.condition]
      _ = f ≫ (j ≫ v) := Category.assoc _ _ _
  have hgd : g ≫ (d ≫ p) = g ≫ v := by
    calc
      g ≫ (d ≫ p) = (g ≫ d) ≫ p := (Category.assoc _ _ _).symm
      _ = b ≫ p := by rw [hdg]
      _ = g ≫ v := hbp
  have hjd : j ≫ (d ≫ p) = j ≫ v := by
    calc
      j ≫ (d ≫ p) = (j ≫ d) ≫ p := (Category.assoc _ _ _).symm
      _ = u ≫ p := by rw [hdj]
      _ = j ≫ v := huv
  refine ⟨d, hdj, ?_⟩
  exact sq.uniq (g ≫ v) (j ≫ v) hcomp (d ≫ p) v hgd hjd rfl rfl

/-- The arrow-category retract data saying that `i` is a retract of `j`. -/
structure ArrowRetract {A B A' B' : C} (i : A ⟶ B) (j : A' ⟶ B') where
  sourceTo : A ⟶ A'
  targetTo : B ⟶ B'
  sourceFrom : A' ⟶ A
  targetFrom : B' ⟶ B
  commTo : i ≫ targetTo = sourceTo ≫ j
  commFrom : j ≫ targetFrom = sourceFrom ≫ i
  sourceRetract : sourceTo ≫ sourceFrom = 𝟙 A
  targetRetract : targetTo ≫ targetFrom = 𝟙 B

/-- Left lifting properties are closed under retracts in the arrow category. -/
@[book_ref "p2-dih-def-model"]
theorem hasLLP_of_arrowRetract {A B A' B' X Y : C} {i : A ⟶ B}
    {j : A' ⟶ B'} (r : ArrowRetract i j) {p : X ⟶ Y}
    (hj : HasLLP j p) : HasLLP i p := by
  intro u v huv
  have hsq : (r.sourceFrom ≫ u) ≫ p = j ≫ (r.targetFrom ≫ v) := by
    calc
      (r.sourceFrom ≫ u) ≫ p = r.sourceFrom ≫ (u ≫ p) := Category.assoc _ _ _
      _ = r.sourceFrom ≫ (i ≫ v) := by rw [huv]
      _ = (r.sourceFrom ≫ i) ≫ v := (Category.assoc _ _ _).symm
      _ = (j ≫ r.targetFrom) ≫ v := by rw [← r.commFrom]
      _ = j ≫ (r.targetFrom ≫ v) := Category.assoc _ _ _
  obtain ⟨d, hd₁, hd₂⟩ := hj (r.sourceFrom ≫ u) (r.targetFrom ≫ v) hsq
  refine ⟨r.targetTo ≫ d, ?_, ?_⟩
  · calc
      i ≫ (r.targetTo ≫ d) = (i ≫ r.targetTo) ≫ d := (Category.assoc _ _ _).symm
      _ = (r.sourceTo ≫ j) ≫ d := by rw [r.commTo]
      _ = r.sourceTo ≫ (j ≫ d) := Category.assoc _ _ _
      _ = r.sourceTo ≫ (r.sourceFrom ≫ u) := by rw [hd₁]
      _ = (r.sourceTo ≫ r.sourceFrom) ≫ u := (Category.assoc _ _ _).symm
      _ = u := by rw [r.sourceRetract]; simp
  · calc
      (r.targetTo ≫ d) ≫ p = r.targetTo ≫ (d ≫ p) := Category.assoc _ _ _
      _ = r.targetTo ≫ (r.targetFrom ≫ v) := by rw [hd₂]
      _ = (r.targetTo ≫ r.targetFrom) ≫ v := (Category.assoc _ _ _).symm
      _ = v := by rw [r.targetRetract]; simp

/-- Isomorphisms, used as a basic weak-equivalence class, satisfy 2-out-of-3. -/
@[book_ref "p2-dih-def-model"]
def HasTwoOutOfThree {C : Type*} [Category C]
    (W : ∀ {X Y : C}, (X ⟶ Y) → Prop) : Prop :=
  ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    (W f → W g → W (f ≫ g)) ∧
    (W f → W (f ≫ g) → W g) ∧
    (W g → W (f ≫ g) → W f)

@[book_ref "p2-dih-def-model"]
theorem isIso_hasTwoOutOfThree {C : Type*} [Category C] :
    HasTwoOutOfThree (fun {X Y : C} (f : X ⟶ Y) => IsIso f) := by
  intro X Y Z f g
  constructor
  · intro hf hg
    letI : IsIso f := hf
    letI : IsIso g := hg
    infer_instance
  constructor
  · intro hf hfg
    letI : IsIso f := hf
    letI : IsIso (f ≫ g) := hfg
    exact IsIso.of_isIso_comp_left f g
  · intro hg hfg
    letI : IsIso g := hg
    letI : IsIso (f ≫ g) := hfg
    exact IsIso.of_isIso_comp_right f g

end LiftingProperties

/-! ## A precise Brown-style factorization criterion -/

/-! ## Quillen model-category axioms, Whitehead, and Ken Brown -/

section ModelCategoryAxioms

open HomotopicalAlgebra MorphismProperty

/-- Mathlib's Quillen model-category structure packages the 2-out-of-3 axiom for weak equivalences. -/
@[book_ref "p2-dih-def-model"]
theorem modelCategory_weakEquivalences_two_out_of_three {C : Type*} [Category C]
    [ModelCategory C] : (weakEquivalences C).HasTwoOutOfThreeProperty := by
  infer_instance

/-- Weak equivalences in a model category are closed under arrow-category retracts. -/
@[book_ref "p2-dih-def-model"]
theorem modelCategory_weakEquivalence_retract_closed {C : Type*} [Category C]
    [ModelCategory C] {A B X Y : C} {f : A ⟶ B} {g : X ⟶ Y}
    (h : RetractArrow f g) [WeakEquivalence g] : WeakEquivalence f := by
  exact ⟨(weakEquivalences C).of_retract h WeakEquivalence.mem⟩

/-- The full CM3 retract-closure axiom for weak equivalences, fibrations, and cofibrations. -/
@[book_ref "p2-dih-def-model"]
theorem modelCategory_retract_axioms {C : Type*} [Category C] [ModelCategory C] :
    (weakEquivalences C).IsStableUnderRetracts ∧
      (fibrations C).IsStableUnderRetracts ∧ (cofibrations C).IsStableUnderRetracts := by
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The acyclic-cofibration/fibration lifting axiom (MC4a). -/
@[book_ref "p2-dih-def-model"]
theorem modelCategory_trivialCofibration_lifts {C : Type*} [Category C]
    [ModelCategory C] {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y)
    [Cofibration i] [WeakEquivalence i] [Fibration p] :
    HasLiftingProperty i p := ModelCategory.cm4a i p

/-- The cofibration/acyclic-fibration lifting axiom (MC4b). -/
@[book_ref "p2-dih-def-model"]
theorem modelCategory_trivialFibration_lifts {C : Type*} [Category C]
    [ModelCategory C] {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y)
    [Cofibration i] [Fibration p] [WeakEquivalence p] :
    HasLiftingProperty i p := ModelCategory.cm4b i p

/-- Whitehead's theorem: between cofibrant-fibrant objects, a weak equivalence has a
homotopy inverse. This is Mathlib's model-categorical Whitehead theorem. -/
@[book_ref "p2-dih-thm-whitehead"]
theorem modelCategory_whitehead {C : Type*} [Category C] [ModelCategory C]
    {X Y : C} [IsCofibrant X] [IsCofibrant Y] [IsFibrant X] [IsFibrant Y]
    (f : X ⟶ Y) [WeakEquivalence f] :
    ∃ (g : Y ⟶ X), RightHomotopyRel (f ≫ g) (𝟙 X) ∧
      RightHomotopyRel (g ≫ f) (𝟙 Y) :=
  RightHomotopyClass.whitehead f

end ModelCategoryAxioms

section BrownLemma

open HomotopicalAlgebra MorphismProperty

/-- Ken Brown's lemma in a Quillen model category. Mathlib's cofibrant Brown factorization
writes the weak equivalence as a cofibration followed by a trivial fibration and supplies
a cofibration section of that fibration. A functor sends the first map and the section to
weak equivalences; 2-out-of-3 then gives preservation of the fibration and of the composite. -/
@[book_ref "p2-dih-lem-ken-brown"]
theorem kenBrown_map_weakEquivalence
    {C D : Type*} [Category C] [Category D]
    [ModelCategory C] [ModelCategory D] (F : C ⥤ D)
    (hF : ∀ {A B : C} (i : A ⟶ B) [IsCofibrant A] [IsCofibrant B]
      [Cofibration i] [WeakEquivalence i], WeakEquivalence (F.map i))
    {X Y : C} [IsCofibrant X] [IsCofibrant Y] (f : X ⟶ Y)
    [WeakEquivalence f] : WeakEquivalence (F.map f) := by
  obtain ⟨h⟩ : Nonempty (CofibrantBrownFactorization f) := inferInstance
  haveI : Cofibration h.i := ⟨h.hi⟩
  haveI : WeakEquivalence h.i := by infer_instance
  haveI : IsCofibrant h.Z := isCofibrant_of_cofibration h.i
  have hFi : WeakEquivalence (F.map h.i) := hF h.i
  haveI : Cofibration h.s := h.cofibration_s
  haveI : WeakEquivalence h.s := by infer_instance
  have hFs : WeakEquivalence (F.map h.s) := hF h.s
  have hComp : WeakEquivalence (F.map h.s ≫ F.map h.p) := by
    rw [← F.map_comp, h.s_p, F.map_id]
    infer_instance
  have hFpProp : (weakEquivalences D) (F.map h.p) :=
    MorphismProperty.of_precomp (weakEquivalences D)
      (F.map h.s) (F.map h.p) hFs.mem hComp.mem
  have hFp : WeakEquivalence (F.map h.p) := ⟨hFpProp⟩
  have hFcompProp : (weakEquivalences D) (F.map h.i ≫ F.map h.p) :=
    (weakEquivalences D).comp_mem (F.map h.i) (F.map h.p) hFi.mem hFp.mem
  have hFactor : F.map h.i ≫ F.map h.p = F.map f := by
    calc
      F.map h.i ≫ F.map h.p = F.map (h.i ≫ h.p) := by rw [F.map_comp]
      _ = F.map f := by rw [h.fac]
  rw [← hFactor]
  exact ⟨hFcompProp⟩

end BrownLemma

/-! ## The unique inner 2-horn filler in the ordinary nerve -/

section NerveHorn

variable {C : Type*} [Category C]

/-- The data of an inner 2-horn `Λ²₁`: a composable pair of edges. -/
@[book_ref "p2-dih-exer-nerve-horn"]
structure InnerHornTwo (C : Type*) [Category C] where
  x : C
  y : C
  z : C
  edge₀₁ : x ⟶ y
  edge₁₂ : y ⟶ z

/-- In the ordinary nerve, the missing edge of `Λ²₁` must be the composite. -/
@[book_ref "p2-dih-exer-nerve-horn"]
theorem nerve_inner_two_horn_has_unique_filler (H : InnerHornTwo C) :
    ∃! edge₀₂ : H.x ⟶ H.z, H.edge₀₁ ≫ H.edge₁₂ = edge₀₂ := by
  refine ⟨H.edge₀₁ ≫ H.edge₁₂, rfl, ?_⟩
  intro edge hEdge
  exact hEdge.symm

/-- The ordinary nerve of every category is a quasicategory. The explicit theorem above
also identifies the unique filler for the `Λ²₁` horn directly as composition. -/
@[book_ref "p2-dih-prop-ho-cat"]
theorem ordinary_nerve_is_quasicategory :
    SSet.Quasicategory (CategoryTheory.nerve C) := by
  infer_instance

end NerveHorn

/-! ## Integer deck translations and the monodromy law

This is a computation in the integer-translation model; it does not construct the circle or prove its fundamental-group theorem. -/

namespace IntegerDeck

/-- Translation by an integer, the algebraic deck-transformation model of the
universal cover of the circle. -/
def translate (n : ℤ) : ℤ ≃ ℤ where
  toFun k := k + n
  invFun k := k + (-n)
  left_inv := by intro k; simp [add_assoc]
  right_inv := by intro k; simp [add_assoc]

/-- Composition of deck translations adds their integer monodromies. -/
@[book_ref "p2-dih-thm-pi1-s1"]
theorem translate_comp (m n : ℤ) :
    (translate m).trans (translate n) = translate (m + n) := by
  ext k
  simp [translate, add_assoc]

/-- The integer deck action is faithful: its translation parameter is recoverable at zero. -/
@[book_ref "p2-dih-thm-pi1-s1"]
theorem translate_eq_iff (m n : ℤ) : translate m = translate n ↔ m = n := by
  constructor
  · intro h
    have h0 := congrArg (fun e : ℤ ≃ ℤ => e 0) h
    simpa [translate] using h0
  · rintro rfl
    rfl

end IntegerDeck

/-! ## Scope boundary: Lean equality versus a HoTT identity type -/

namespace LeanPropEquality

universe u

/-- Transport along Lean's ordinary, Prop-valued equality. This is deliberately
not a Type-valued HoTT identity eliminator. -/
@[book_ref "p2-dih-def-univalence"]
def idtoEquiv {A B : Type u} (h : A = B) : A ≃ B := by
  cases h
  exact Equiv.refl A

def boolSwap (b : Bool) : Bool := !b

/-- Boolean complement is an involution. -/
@[book_ref "p2-dih-def-univalence"]
theorem boolSwap_involutive (b : Bool) : boolSwap (boolSwap b) = b := by
  cases b <;> rfl

/-- The nontrivial Boolean permutation is not the identity function. -/
@[book_ref "p2-dih-def-univalence"]
theorem boolSwap_ne_id : boolSwap ≠ id := by
  intro h
  have h0 : true = false := by simpa [boolSwap] using congrArg (fun f : Bool → Bool => f false) h
  cases h0

def boolSwapEquiv : Bool ≃ Bool where
  toFun := boolSwap
  invFun := boolSwap
  left_inv := boolSwap_involutive
  right_inv := boolSwap_involutive

theorem boolSwapEquiv_ne_refl : boolSwapEquiv ≠ Equiv.refl Bool := by
  intro h
  have h0 : true = false := by
    simpa [boolSwapEquiv, boolSwap] using congrArg (fun e : Bool ≃ Bool => e false) h
  cases h0

/-- Lean's Prop-valued equality cannot be univalent on `Bool`: proof irrelevance
identifies any two witnesses of `Bool = Bool`, whereas the complement and identity
equivalences are distinct. This is a scope check, not a HoTT theorem. -/
@[book_ref "p2-dih-prop-not-uip"]
theorem propEquality_idtoEquiv_not_surjective :
    ¬ Function.Surjective (idtoEquiv (A := Bool) (B := Bool)) := by
  intro hsurj
  obtain ⟨p, hp⟩ := hsurj boolSwapEquiv
  obtain ⟨q, hq⟩ := hsurj (Equiv.refl Bool)
  have hpq : p = q := Subsingleton.elim p q
  have hpq' := congrArg (idtoEquiv (A := Bool) (B := Bool)) hpq
  apply boolSwapEquiv_ne_refl
  calc
    boolSwapEquiv = idtoEquiv p := hp.symm
    _ = idtoEquiv q := hpq'
    _ = Equiv.refl Bool := hq

end LeanPropEquality

end Categories.DerivedModelInfinityHoTT

module

public import Mathlib
public meta import WebMeta



@[expose] public section

namespace AlgebraicGeometryAndNumberTheory.SchemeConstructions

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct

universe u v

/-- For affine schemes over `Spec R`, the pullback is the spectrum of the tensor product.
This is the scheme-theoretic fiber product, including its universal projections. -/
@[book_ref "ag-extA-thm-affine-fiber-product" "ag-extA-ex-foundational"]
noncomputable def affineFiberProductSpecIso (R A B : Type u) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] :=
  AlgebraicGeometry.pullbackSpecIso R A B

/-- The coordinate ring of the product of two affine lines is the polynomial ring in the
disjoint union of their variables. -/
@[book_ref "ag-extA-ex-affine-plane" "ag-extA-ex-foundational"]
noncomputable def affinePlaneTensorEquiv (k : Type u) [Field k] :
    MvPolynomial (Fin 1) k ⊗[k] MvPolynomial (Fin 1) k ≃ₐ[k]
      MvPolynomial (Fin 1 ⊕ Fin 1) k :=
  MvPolynomial.tensorEquivSum k (Fin 1) (Fin 1) k

/-- Tensoring a quotient by an ideal along an algebra map gives the quotient by the extended ideal. -/
noncomputable def closedSubschemeTensorQuotientEquiv (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] (I : Ideal A) :
    (A ⧸ I) ⊗[A] B ≃+* B ⧸ I.map (algebraMap A B) := by
  let J : Ideal (A ⊗[A] B) := I.map (algebraMap A (A ⊗[A] B))
  let e := Algebra.TensorProduct.lid A B
  have he : J.map e.toRingHom = I.map (algebraMap A B) := by
    rw [Ideal.map_map]
    congr 1
    ext a
    simp [e, Algebra.TensorProduct.lid_tmul, Algebra.smul_def]
  exact
    ((Algebra.TensorProduct.quotientTensorEquiv (R := A) A B A I).toRingEquiv).trans
      (Ideal.quotientEquiv J (I.map (algebraMap A B)) e.toRingEquiv he.symm)

/-- Pulling back `Spec (A/I)` to `Spec B` is the closed subscheme defined by the extended ideal. -/
@[book_ref "ag-extA-prop-base-change-closed" "ag-extA-ex-base-change"]
noncomputable def affineClosedSubschemeBaseChangeIso (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] (I : Ideal A) :=
  (AlgebraicGeometry.pullbackSpecIso A (A ⧸ I) B) ≪≫
    AlgebraicGeometry.Scheme.Spec.mapIso
      (closedSubschemeTensorQuotientEquiv A B I).toCommRingCatIso.symm.op

/-- The affine-line factors map into the two respective variable summands. -/
@[book_ref "ag-extA-ex-affine-plane" "ag-extA-ex-foundational"]
theorem affinePlaneTensorEquiv_leftVariable (k : Type u) [Field k] (i : Fin 1) :
    affinePlaneTensorEquiv k (MvPolynomial.X i ⊗ₜ[k] (1 : MvPolynomial (Fin 1) k)) =
      MvPolynomial.X (Sum.inl i) := by
  simp [affinePlaneTensorEquiv, MvPolynomial.tensorEquivSum_X_tmul_one]

/-- The second affine-line factor maps into the second variable summand. -/
@[book_ref "ag-extA-ex-affine-plane" "ag-extA-ex-foundational"]
theorem affinePlaneTensorEquiv_rightVariable (k : Type u) [Field k] (i : Fin 1) :
    affinePlaneTensorEquiv k ((1 : MvPolynomial (Fin 1) k) ⊗ₜ[k] MvPolynomial.X i) =
      MvPolynomial.X (Sum.inr i) := by
  simp [affinePlaneTensorEquiv, MvPolynomial.tensorEquivSum_one_tmul_X]

/-- The affine module--quasicoherent-sheaf correspondence on `Spec R`.
The target is the full subcategory of quasicoherent sheaves of modules. -/
@[book_ref "ag-extA-thm-affine-qcoh"]
noncomputable def affineModuleQuasicoherentEquivalence (R : Type u) [CommRing R] :
    ModuleCat R ≌
      (SheafOfModules.isQuasicoherent
        (AlgebraicGeometry.Spec (CommRingCat.of R)).ringCatSheaf).FullSubcategory :=
  AlgebraicGeometry.tildeEquiv (R := CommRingCat.of R)

/-- The sheaf associated to an ideal module is quasicoherent. -/
@[book_ref "ag-extA-ex-ideal-sheaf"]
theorem idealSheaf_isQuasicoherent (R : Type u) [CommRing R] (I : Ideal R) :
    (AlgebraicGeometry.tilde (R := CommRingCat.of R) (ModuleCat.of R I)).IsQuasicoherent := by
  infer_instance

variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The projective spectrum of a commutative nonnegatively graded ring, with its scheme structure. -/
@[book_ref "ag-extA-def-proj"]
noncomputable def ProjOfGradedRing : AlgebraicGeometry.Scheme := AlgebraicGeometry.Proj 𝒜

/-- A positive-degree homogeneous element gives the standard affine chart of `Proj`,
whose coordinate ring is the degree-zero homogeneous localization. -/
@[book_ref "ag-extA-thm-proj-scheme"]
noncomputable def projStandardChartIso (f : A) {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m) :=
  AlgebraicGeometry.Proj.basicOpenIsoSpec 𝒜 f hf hm

/-- Standard projective basic opens intersect by multiplying their defining elements. -/
@[book_ref "ag-extA-thm-proj-scheme"]
theorem projBasicOpen_inter (f g : A) :
    AlgebraicGeometry.Proj.basicOpen 𝒜 (f * g) =
      AlgebraicGeometry.Proj.basicOpen 𝒜 f ⊓ AlgebraicGeometry.Proj.basicOpen 𝒜 g :=
  AlgebraicGeometry.Proj.basicOpen_mul 𝒜 f g

/-- Affine test points over `Spec C` are the corresponding `C`-algebra maps. -/
@[book_ref "ag-extA-ex-functor-points"]
noncomputable def affineFunctorPointsEquiv {C A B : Type u} [CommRing C] [CommRing A]
    [CommRing B] [Algebra C A] [Algebra C B] :
    {f : AlgebraicGeometry.Spec (CommRingCat.of B) ⟶ AlgebraicGeometry.Spec (CommRingCat.of A) //
      f ≫ AlgebraicGeometry.Spec.algebraMap C A =
        AlgebraicGeometry.Spec.algebraMap C B} ≃ (A →ₐ[C] B) :=
  AlgebraicGeometry.Spec.homEquivAlgHom (R := C)

/-- Yoneda's bijection for the category of schemes over a fixed base scheme. -/
@[book_ref "ag-extA-thm-yoneda"]
noncomputable def schemeYonedaEquiv {S : AlgebraicGeometry.Scheme} (X Y : CategoryTheory.Over S) :
    (CategoryTheory.yoneda.obj X ⟶ CategoryTheory.yoneda.obj Y) ≃ (X ⟶ Y) :=
  CategoryTheory.yonedaEquiv

/-- Naturally isomorphic functors of points have isomorphic representing schemes over the base. -/
@[book_ref "ag-extA-thm-yoneda"]
theorem schemesOver_iso_of_yonedaIso {S : AlgebraicGeometry.Scheme} (X Y : CategoryTheory.Over S)
    (e : CategoryTheory.yoneda.obj X ≅ CategoryTheory.yoneda.obj Y) : Nonempty (X ≅ Y) := by
  let f : X ⟶ Y := schemeYonedaEquiv X Y e.hom
  let g : Y ⟶ X := schemeYonedaEquiv Y X e.inv
  have hf : CategoryTheory.yoneda.map f = e.hom := by
    apply CategoryTheory.yonedaEquiv.injective
    rw [CategoryTheory.yonedaEquiv_yoneda_map]
    rfl
  have hg : CategoryTheory.yoneda.map g = e.inv := by
    apply CategoryTheory.yonedaEquiv.injective
    rw [CategoryTheory.yonedaEquiv_yoneda_map]
    rfl
  have hfg : f ≫ g = 𝟙 X := by
    apply CategoryTheory.yoneda.map_injective
    simp [hf, hg]
  have hgf : g ≫ f = 𝟙 Y := by
    apply CategoryTheory.yoneda.map_injective
    simp [hf, hg]
  exact ⟨⟨f, g, hfg, hgf⟩⟩

/-- Naturality determines the value of a transformation of functors of points on every test scheme. -/
@[book_ref "ag-extA-ex-yoneda"]
theorem schemeYoneda_naturality {S : AlgebraicGeometry.Scheme} (X Y T : CategoryTheory.Over S)
    (η : CategoryTheory.yoneda.obj X ⟶ CategoryTheory.yoneda.obj Y) (g : T ⟶ X) :
    (CategoryTheory.yoneda.obj Y).map g.op (schemeYonedaEquiv X Y η) = η.app (op T) g := by
  simpa [schemeYonedaEquiv] using CategoryTheory.map_yonedaEquiv η g

end AlgebraicGeometryAndNumberTheory.SchemeConstructions

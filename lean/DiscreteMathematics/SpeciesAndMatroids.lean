module

public import Mathlib
public meta import WebMeta

@[expose] public section

namespace DiscreteMathematics.SpeciesAndMatroids

universe v

/-- A species is a covariant action of finite-set bijections on finite structures. -/
@[book_ref "p12-sm-def-species"]
structure Species where
  obj : (α : Type) → [Fintype α] → Type v
  fintypeObj : ∀ (α : Type) [Fintype α], Fintype (obj α)
  map : ∀ {α β : Type} [Fintype α] [Fintype β], (α ≃ β) → obj α ≃ obj β
  map_refl : ∀ {α : Type} [Fintype α] (x : obj α), map (Equiv.refl α) x = x
  map_trans : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (e₁ : α ≃ β) (e₂ : β ≃ γ) (x : obj α),
    map (e₁.trans e₂) x = map e₂ (map e₁ x)

namespace Species

/-- The exponential generating function records structure counts on the standard finite sets. -/
noncomputable def egf (F : Species.{v}) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    letI : Fintype (F.obj (Fin n)) := F.fintypeObj (Fin n)
    (Fintype.card (F.obj (Fin n)) : ℚ) / (n.factorial : ℚ)

@[book_ref "p12-sm-def-ops"]
def add (F G : Species.{v}) : Species.{v} where
  obj α := Sum (F.obj α) (G.obj α)
  fintypeObj := fun α _ => by
    letI := F.fintypeObj α
    letI := G.fintypeObj α
    infer_instance
  map e := Equiv.sumCongr (F.map e) (G.map e)
  map_refl := by
    intro α _ x
    cases x <;> simp [F.map_refl, G.map_refl]
  map_trans := by
    intro α β γ _ _ _ e₁ e₂ x
    cases x <;> simp [F.map_trans, G.map_trans]

def boolPrecomp {α β : Type} (e : α ≃ β) : (α → Bool) ≃ (β → Bool) where
  toFun p := p ∘ e.symm
  invFun q := q ∘ e
  left_inv p := by funext x; simp
  right_inv q := by funext x; simp

def boolTrueSubtypeMap {α β : Type} (e : α ≃ β) (p : α → Bool) :
    {x : α // p x = true} ≃ {y : β // (p ∘ e.symm) y = true} :=
  e.subtypeEquiv fun x => by simp

def boolFalseSubtypeMap {α β : Type} (e : α ≃ β) (p : α → Bool) :
    {x : α // p x = false} ≃ {y : β // (p ∘ e.symm) y = false} :=
  e.subtypeEquiv fun x => by simp

@[simp] theorem boolPrecomp_refl {α : Type} (p : α → Bool) :
    boolPrecomp (Equiv.refl α) p = p := by
  funext x
  rfl

@[simp] theorem boolPrecomp_trans {α β γ : Type} (e₁ : α ≃ β) (e₂ : β ≃ γ) (p : α → Bool) :
    boolPrecomp e₂ (boolPrecomp e₁ p) = boolPrecomp (e₁.trans e₂) p := by
  funext x
  rfl

@[simp] theorem boolPrecompEquiv_refl {α : Type} :
    boolPrecomp (Equiv.refl α) = Equiv.refl _ := by
  apply Equiv.ext
  intro p
  exact boolPrecomp_refl p

@[simp] theorem boolPrecompEquiv_trans {α β γ : Type} (e₁ : α ≃ β) (e₂ : β ≃ γ) :
    (boolPrecomp e₁).trans (boolPrecomp e₂) = boolPrecomp (e₁.trans e₂) := by
  apply Equiv.ext
  intro p
  exact boolPrecomp_trans e₁ e₂ p

@[simp] theorem boolTrueSubtypeMap_refl {α : Type} (p : α → Bool) :
    boolTrueSubtypeMap (Equiv.refl α) p = Equiv.refl _ := by
  apply Equiv.ext
  intro x
  rfl

@[simp] theorem boolFalseSubtypeMap_refl {α : Type} (p : α → Bool) :
    boolFalseSubtypeMap (Equiv.refl α) p = Equiv.refl _ := by
  apply Equiv.ext
  intro x
  rfl

@[simp] theorem boolTrueSubtypeMap_trans {α β γ : Type} (e₁ : α ≃ β) (e₂ : β ≃ γ) (p : α → Bool) :
    (boolTrueSubtypeMap e₁ p).trans (boolTrueSubtypeMap e₂ (boolPrecomp e₁ p)) =
      boolTrueSubtypeMap (e₁.trans e₂) p := by
  apply Equiv.ext
  intro x
  rfl

@[simp] theorem boolFalseSubtypeMap_trans {α β γ : Type} (e₁ : α ≃ β) (e₂ : β ≃ γ) (p : α → Bool) :
    (boolFalseSubtypeMap e₁ p).trans (boolFalseSubtypeMap e₂ (boolPrecomp e₁ p)) =
      boolFalseSubtypeMap (e₁.trans e₂) p := by
  apply Equiv.ext
  intro x
  rfl

def boolFunFinsetEquiv {α : Type} [Fintype α] [DecidableEq α] :
    (α → Bool) ≃ Finset α where
  toFun p := Finset.univ.filter fun a => p a = true
  invFun s := fun a => decide (a ∈ s)
  left_inv p := by
    funext a
    by_cases h : p a = true <;> simp [h]
  right_inv s := by
    ext a
    simp


@[book_ref "p12-sm-def-ops"]
noncomputable def mul (F G : Species.{v}) : Species.{v} where
  obj α := Σ p : α → Bool, F.obj {x : α // p x = true} × G.obj {x : α // p x = false}
  fintypeObj := fun α _ => by
    classical
    letI : ∀ p : α → Bool, Fintype (F.obj {x : α // p x = true}) := fun p => F.fintypeObj _
    letI : ∀ p : α → Bool, Fintype (G.obj {x : α // p x = false}) := fun p => G.fintypeObj _
    infer_instance
  map {α β} _ _ e := Equiv.sigmaCongr (boolPrecomp e) fun p =>
    Equiv.prodCongr (F.map (boolTrueSubtypeMap e p)) (G.map (boolFalseSubtypeMap e p))
  map_refl := by
    intro α _ z
    rcases z with ⟨p, x, y⟩
    change (⟨boolPrecomp (Equiv.refl α) p,
      (F.map (boolTrueSubtypeMap (Equiv.refl α) p) x,
        G.map (boolFalseSubtypeMap (Equiv.refl α) p) y)⟩ :
      Σ q : α → Bool, F.obj {x : α // q x = true} × G.obj {x : α // q x = false}) =
      (⟨p, (x, y)⟩ : Σ q : α → Bool, F.obj {x : α // q x = true} × G.obj {x : α // q x = false})
    have hp : boolPrecomp (Equiv.refl α) p = p := boolPrecomp_refl p
    refine Sigma.eq hp ?_
    cases hp
    exact Prod.ext (F.map_refl x) (G.map_refl y)
  map_trans := by
    intro α β γ _ _ _ e₁ e₂ z
    rcases z with ⟨p, x, y⟩
    change (⟨boolPrecomp (e₁.trans e₂) p,
      (F.map (boolTrueSubtypeMap (e₁.trans e₂) p) x,
        G.map (boolFalseSubtypeMap (e₁.trans e₂) p) y)⟩ :
      Σ q : γ → Bool, F.obj {x : γ // q x = true} × G.obj {x : γ // q x = false}) =
      (⟨boolPrecomp e₂ (boolPrecomp e₁ p),
        (F.map (boolTrueSubtypeMap e₂ (boolPrecomp e₁ p))
            (F.map (boolTrueSubtypeMap e₁ p) x),
          G.map (boolFalseSubtypeMap e₂ (boolPrecomp e₁ p))
            (G.map (boolFalseSubtypeMap e₁ p) y))⟩ :
        Σ q : γ → Bool, F.obj {x : γ // q x = true} × G.obj {x : γ // q x = false})
    have hp : boolPrecomp (e₁.trans e₂) p = boolPrecomp e₂ (boolPrecomp e₁ p) :=
      (boolPrecomp_trans e₁ e₂ p).symm
    refine Sigma.eq hp ?_
    cases hp
    rw [← boolTrueSubtypeMap_trans, ← boolFalseSubtypeMap_trans]
    exact Prod.ext (F.map_trans _ _ x) (G.map_trans _ _ y)
  
theorem card_mul_obj (F G : Species.{v}) (α : Type) [Fintype α] [DecidableEq α] :
    @Fintype.card ((mul F G).obj α) ((mul F G).fintypeObj α) =
      ∑ p : α → Bool,
        @Fintype.card
          (F.obj {x : α // p x = true} × G.obj {x : α // p x = false})
          (@instFintypeProd _ _ (F.fintypeObj _) (G.fintypeObj _)) := by
  classical
  let fiber : (α → Bool) → Type v := fun p =>
    F.obj {x : α // p x = true} × G.obj {x : α // p x = false}
  let hfiber : ∀ p, Fintype (fiber p) := fun p =>
    @instFintypeProd _ _ (F.fintypeObj _) (G.fintypeObj _)
  let hbool : Fintype (α → Bool) := inferInstance
  let hsigma : Fintype (Σ p, fiber p) := @Sigma.instFintype _ _ hfiber hbool
  calc
    _ = @Fintype.card (Σ p, fiber p) hsigma :=
      @Fintype.card_congr _ _ ((mul F G).fintypeObj α) hsigma (Equiv.refl _)
    _ = ∑ p : α → Bool, @Fintype.card (fiber p) (hfiber p) :=
      @Fintype.card_sigma _ fiber hbool hfiber

theorem card_mul_fiber (F G : Species.{v}) (α : Type) [Fintype α] [DecidableEq α]
    (p : α → Bool) :
    @Fintype.card
        (F.obj {x : α // p x = true} × G.obj {x : α // p x = false})
        (@instFintypeProd _ _ (F.fintypeObj _) (G.fintypeObj _)) =
      @Fintype.card (F.obj (Fin (Finset.univ.filter (fun x => p x = true)).card))
        (F.fintypeObj _) *
        @Fintype.card
          (G.obj (Fin (Fintype.card α - (Finset.univ.filter (fun x => p x = true)).card)))
          (G.fintypeObj _) := by
  classical
  let s : Finset α := Finset.univ.filter fun x => p x = true
  have hTrueCard : Fintype.card {x : α // p x = true} = s.card := by
    simpa [s] using (Fintype.card_subtype (fun x : α => p x = true))
  have hFalseCard : Fintype.card {x : α // p x = false} = Fintype.card α - s.card := by
    have h := Fintype.card_subtype_compl (fun x : α => p x = true)
    simpa [hTrueCard] using h
  let eTrue : {x : α // p x = true} ≃ Fin s.card :=
    Fintype.equivFinOfCardEq hTrueCard
  let eFalse : {x : α // p x = false} ≃ Fin (Fintype.card α - s.card) :=
    Fintype.equivFinOfCardEq hFalseCard
  calc
    _ = @Fintype.card
          (F.obj (Fin s.card) × G.obj (Fin (Fintype.card α - s.card)))
          (@instFintypeProd _ _ (F.fintypeObj _) (G.fintypeObj _)) :=
      @Fintype.card_congr _ _
        (@instFintypeProd _ _ (F.fintypeObj _) (G.fintypeObj _))
        (@instFintypeProd _ _ (F.fintypeObj _) (G.fintypeObj _))
        (Equiv.prodCongr (F.map eTrue) (G.map eFalse))
    _ = @Fintype.card (F.obj (Fin s.card)) (F.fintypeObj _) *
          @Fintype.card (G.obj (Fin (Fintype.card α - s.card))) (G.fintypeObj _) :=
      @Fintype.card_prod _ _ (F.fintypeObj _) (G.fintypeObj _)

theorem card_mul_fin (F G : Species.{v}) (n : ℕ) :
    @Fintype.card ((mul F G).obj (Fin n)) ((mul F G).fintypeObj (Fin n)) =
      ∑ s : Finset (Fin n),
        @Fintype.card (F.obj (Fin s.card)) (F.fintypeObj _) *
          @Fintype.card (G.obj (Fin (n - s.card))) (G.fintypeObj _) := by
  classical
  let e := boolFunFinsetEquiv (α := Fin n)
  let f : Finset (Fin n) → ℕ := fun s =>
    @Fintype.card (F.obj (Fin s.card)) (F.fintypeObj _) *
      @Fintype.card (G.obj (Fin (n - s.card))) (G.fintypeObj _)
  calc
    _ = ∑ p : Fin n → Bool,
          @Fintype.card
            (F.obj {x : Fin n // p x = true} × G.obj {x : Fin n // p x = false})
            (@instFintypeProd _ _ (F.fintypeObj _) (G.fintypeObj _)) :=
      card_mul_obj F G (Fin n)
    _ = ∑ p : Fin n → Bool, f (e p) := by
      apply Finset.sum_congr rfl
      intro p hp
      have h := card_mul_fiber F G (Fin n) p
      rw [Fintype.card_fin] at h
      simpa [e, f, boolFunFinsetEquiv] using h
    _ = ∑ s : Finset (Fin n), f s := e.sum_comp f

theorem sum_finset_card {α : Type} [Fintype α] (f : ℕ → ℚ) :
    ∑ s : Finset α, f s.card =
      ∑ k ∈ Finset.range (Fintype.card α + 1), (Fintype.card α).choose k • f k := by
  classical
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card]
  simp [Finset.card_univ]

theorem choose_factorial_cancel {n k : ℕ} (hk : k ≤ n) (a b : ℚ) :
    ((n.choose k : ℚ) * a * b) / (n.factorial : ℚ) =
      (a / (k.factorial : ℚ)) * (b / ((n - k).factorial : ℚ)) := by
  have hchoose : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hn : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hkf : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hnkf : ((n - k).factorial : ℚ) ≠ 0 :=
    by exact_mod_cast Nat.factorial_ne_zero (n - k)
  field_simp [hn, hkf, hnkf]
  rw [← hchoose]
  ring
@[book_ref "p12-sm-def-ops"]
def deriv (F : Species.{v}) : Species.{v} where
  obj α := F.obj (Option α)
  fintypeObj := fun α _ => F.fintypeObj (Option α)
  map e := F.map (Equiv.optionCongr e)
  map_refl := by
    intro α _ x
    have h : Equiv.optionCongr (Equiv.refl α) = Equiv.refl (Option α) := by
      apply Equiv.ext
      intro o
      cases o <;> rfl
    rw [h]
    exact F.map_refl x
  map_trans := by
    intro α β γ _ _ _ e₁ e₂ x
    have h : Equiv.optionCongr (e₁.trans e₂) =
        (Equiv.optionCongr e₁).trans (Equiv.optionCongr e₂) := by
      apply Equiv.ext
      intro o
      cases o <;> rfl
    rw [h]
    exact F.map_trans (Equiv.optionCongr e₁) (Equiv.optionCongr e₂) x




@[book_ref "p12-sm-thm-egf-hom"]
theorem egf_add (F G : Species.{v}) :
    egf (add F G) = egf F + egf G := by
  apply PowerSeries.ext
  intro n
  have hF : Fintype (F.obj (Fin n)) := F.fintypeObj (Fin n)
  have hG : Fintype (G.obj (Fin n)) := G.fintypeObj (Fin n)
  have hAdd : Fintype ((add F G).obj (Fin n)) := (add F G).fintypeObj (Fin n)
  have hFcard : @Fintype.card (F.obj (Fin n)) hF =
      @Fintype.card (F.obj (Fin n)) (F.fintypeObj (Fin n)) :=
    @Fintype.card_congr _ _ hF (F.fintypeObj (Fin n)) (Equiv.refl _)
  have hGcard : @Fintype.card (G.obj (Fin n)) hG =
      @Fintype.card (G.obj (Fin n)) (G.fintypeObj (Fin n)) :=
    @Fintype.card_congr _ _ hG (G.fintypeObj (Fin n)) (Equiv.refl _)
  have hcard : Fintype.card ((add F G).obj (Fin n)) =
      Fintype.card (F.obj (Fin n)) + Fintype.card (G.obj (Fin n)) := by
    calc
      Fintype.card ((add F G).obj (Fin n)) =
          Fintype.card (F.obj (Fin n) ⊕ G.obj (Fin n)) :=
        Fintype.card_congr (Equiv.refl _)
      _ = _ := Fintype.card_sum
  have hAddcard : @Fintype.card ((add F G).obj (Fin n))
      ((add F G).fintypeObj (Fin n)) = @Fintype.card ((add F G).obj (Fin n)) hAdd :=
    @Fintype.card_congr _ _ ((add F G).fintypeObj (Fin n)) hAdd (Equiv.refl _)
  have hcardField :
      @Fintype.card ((add F G).obj (Fin n)) ((add F G).fintypeObj (Fin n)) =
        @Fintype.card (F.obj (Fin n)) (F.fintypeObj (Fin n)) +
          @Fintype.card (G.obj (Fin n)) (G.fintypeObj (Fin n)) :=
    hAddcard.trans (hcard.trans (congrArg₂ Nat.add hFcard hGcard))
  simp only [PowerSeries.coeff_mk, egf, map_add]
  calc
    _ = ((@Fintype.card (F.obj (Fin n)) (F.fintypeObj (Fin n)) +
        @Fintype.card (G.obj (Fin n)) (G.fintypeObj (Fin n)) : ℕ) : ℚ) /
        (n.factorial : ℚ) := by
      exact congrArg (fun c : ℕ => (c : ℚ) / (n.factorial : ℚ)) hcardField
    _ = _ := by
      push_cast
      rw [add_div]

@[book_ref "p12-sm-thm-egf-hom"]
theorem egf_deriv (F : Species.{v}) :
    egf (deriv F) = PowerSeries.derivative (egf F) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative]
  simp only [PowerSeries.coeff_mk, egf, deriv]
  let e : Option (Fin n) ≃ Fin (n + 1) := Fintype.equivFinOfCardEq (by simp)
  have hcard :
      @Fintype.card (F.obj (Option (Fin n))) ((deriv F).fintypeObj (Fin n)) =
        @Fintype.card (F.obj (Fin (n + 1))) (F.fintypeObj (Fin (n + 1))) :=
    @Fintype.card_congr _ _ ((deriv F).fintypeObj (Fin n))
      (F.fintypeObj (Fin (n + 1))) (F.map e)
  rw [hcard, Nat.factorial_succ]
  push_cast
  field_simp

@[book_ref "p12-sm-thm-egf-hom"]
theorem egf_mul (F G : Species.{v}) :
    egf (mul F G) = egf F * egf G := by
  classical
  apply PowerSeries.ext
  intro n
  simp only [egf, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  let cF : ℕ → ℚ := fun k => (@Fintype.card (F.obj (Fin k)) (F.fintypeObj _) : ℚ)
  let cG : ℕ → ℚ := fun k => (@Fintype.card (G.obj (Fin k)) (G.fintypeObj _) : ℚ)
  let f : ℕ → ℚ := fun k => cF k * cG (n - k)
  rw [card_mul_fin]
  simp only [Nat.cast_sum, Nat.cast_mul]
  rw [sum_finset_card (α := Fin n) (fun k => cF k * cG (n - k))]
  simp only [Fintype.card_fin, nsmul_eq_mul, cF, cG]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (cF i / (i.factorial : ℚ)) * (cG j / (j.factorial : ℚ))) n]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simpa [f, cF, cG, nsmul_eq_mul, mul_assoc] using
    choose_factorial_cancel hk' (cF k) (cG (n - k))


end Species

@[book_ref "p12-sm-def-matroid"]
theorem indep_is_subset_of_base {α : Type*} (M : Matroid α) (I : Set α) :
    M.Indep I ↔ ∃ B, M.IsBase B ∧ I ⊆ B :=
  M.indep_iff

@[book_ref "p12-sm-thm-basis-card"]
theorem bases_encard_eq {α : Type*} (M : Matroid α) {B₁ B₂ : Set α}
    (h₁ : M.IsBase B₁) (h₂ : M.IsBase B₂) : B₁.encard = B₂.encard :=
  h₁.encard_eq_eRank.trans h₂.encard_eq_eRank.symm

@[book_ref "p12-sm-thm-basis-card"]
theorem eRk_union_add_inter_le {α : Type*} (M : Matroid α) (X Y : Set α) :
    M.eRk (X ∪ Y) + M.eRk (X ∩ Y) ≤ M.eRk X + M.eRk Y := by
  simpa [add_comm] using M.eRk_inter_add_eRk_union_le X Y

@[book_ref "p12-sm-thm-dual"]
theorem dual_isBase_iff {α : Type*} (M : Matroid α) {B : Set α}
    (hB : B ⊆ M.E) : M✶.IsBase B ↔ M.IsBase (M.E \ B) :=
  Matroid.dual_isBase_iff hB

@[book_ref "p12-sm-thm-dual"]
theorem dual_dual_eq {α : Type*} (M : Matroid α) : M✶✶ = M :=
  Matroid.dual_dual M

@[book_ref "p12-sm-thm-dual"]
theorem dual_rank_formula {α : Type*} (M : Matroid α) (X : Set α)
    (hX : X ⊆ M.E) : M✶.eRk X + M.eRank = M.eRk (M.E \ X) + X.encard :=
  M.eRk_dual_add_eRank X hX

@[book_ref "p12-sm-exer-uniform"]
noncomputable def unifOn {α : Type*} (E : Set α) (r : ℕ) (hE : E.Finite) : Matroid α :=
  (IndepMatroid.ofFinite hE
    (fun I : Set α => I ⊆ E ∧ I.ncard ≤ r)
    (by simp)
    (by
      intro I J hJ hIJ
      exact ⟨hIJ.trans hJ.1, (Set.ncard_le_ncard hIJ (hE.subset hJ.1)).trans hJ.2⟩)
    (by
      intro I J hI hJ hlt
      obtain ⟨e, heJ, heI⟩ :=
        Set.exists_mem_notMem_of_ncard_lt_ncard hlt (hE.subset hI.1)
      refine ⟨e, heJ, heI, ?_⟩
      constructor
      · exact Set.insert_subset (hJ.1 heJ) hI.1
      · rw [Set.ncard_insert_of_notMem heI (hE.subset hI.1)]
        omega)
    (by intro I hI; exact hI.1)).matroid

@[book_ref "p12-sm-exer-uniform"]
theorem unifOn_indep_iff {α : Type*} (E : Set α) (r : ℕ) (hE : E.Finite) (I : Set α) :
    (unifOn E r hE).Indep I ↔ I ⊆ E ∧ I.ncard ≤ r := Iff.rfl

@[book_ref "p12-sm-exer-uniform"]
theorem unifOn_eRk {α : Type*} {E : Set α} {r : ℕ} (hE : E.Finite)
    {X : Set α} (hXE : X ⊆ E) :
    (unifOn E r hE).eRk X = (min r X.ncard : ℕ∞) := by
  by_cases h : r ≤ X.ncard
  · have hc : (r : ℕ∞) ≤ (X.ncard : ℕ∞) := by exact_mod_cast h
    rw [min_eq_left hc]
    apply le_antisymm
    · apply (Matroid.eRk_le_iff).2
      intro I hIX hI
      rcases (unifOn_indep_iff E r hE I).mp hI with ⟨_, hIr⟩
      have hIfin := hE.subset (hIX.trans hXE)
      rw [← hIfin.cast_ncard_eq]
      exact_mod_cast hIr
    · apply (Matroid.le_eRk_iff).2
      have hXfin := hE.subset hXE
      have hk : (r : ℕ∞) ≤ X.encard := by
        rw [← hXfin.cast_ncard_eq]
        exact_mod_cast h
      obtain ⟨I, hIX, hIenc⟩ := Set.exists_subset_encard_eq hk
      refine ⟨I, hIX, ?_, hIenc⟩
      apply (unifOn_indep_iff E r hE I).2
      refine ⟨hIX.trans hXE, ?_⟩
      have hIfin := hXfin.subset hIX
      have hc' : (I.ncard : ℕ∞) = (r : ℕ∞) := by
        rw [hIfin.cast_ncard_eq, hIenc]
      exact_mod_cast hc'.le
  · have hlt : X.ncard < r := Nat.lt_of_not_ge h
    have hc : (X.ncard : ℕ∞) ≤ (r : ℕ∞) := by exact_mod_cast hlt.le
    rw [min_eq_right hc]
    have hXfin := hE.subset hXE
    have hXind : (unifOn E r hE).Indep X := by
      apply (unifOn_indep_iff E r hE X).2
      exact ⟨hXE, hlt.le⟩
    rw [hXind.eRk_eq_encard, ← hXfin.cast_ncard_eq]

@[book_ref "p12-sm-exer-uniform"]
theorem unifOn_eRank {α : Type*} {E : Set α} {r : ℕ} (hE : E.Finite)
    (hr : r ≤ E.ncard) : (unifOn E r hE).eRank = (r : ℕ∞) := by
  rw [Matroid.eRank_def]
  apply le_antisymm
  · apply (Matroid.eRk_le_iff).2
    intro I hIE hI
    rcases (unifOn_indep_iff E r hE I).mp hI with ⟨_, hIr⟩
    rw [← (hE.subset hIE).cast_ncard_eq]
    exact_mod_cast hIr
  · apply (Matroid.le_eRk_iff).2
    have hk : (r : ℕ∞) ≤ E.encard := by
      rw [← hE.cast_ncard_eq]
      exact_mod_cast hr
    obtain ⟨I, hIE, hIenc⟩ := Set.exists_subset_encard_eq hk
    refine ⟨I, hIE, ?_, hIenc⟩
    apply (unifOn_indep_iff E r hE I).2
    refine ⟨hIE, ?_⟩
    have hIfin := hE.subset hIE
    have hc : (I.ncard : ℕ∞) = (r : ℕ∞) := by
      rw [hIfin.cast_ncard_eq, hIenc]
    exact_mod_cast hc.le

@[book_ref "p12-sm-exer-uniform"]
theorem unifOn_dual {α : Type*} [Fintype α] (r : ℕ)
    (hr : r ≤ Fintype.card α) :
    (unifOn (Set.univ : Set α) r Set.finite_univ)✶ =
      unifOn (Set.univ : Set α) (Fintype.card α - r) Set.finite_univ := by
  let M := unifOn (Set.univ : Set α) r Set.finite_univ
  have hRank : M.eRank = (r : ℕ∞) :=
    unifOn_eRank Set.finite_univ (by simpa using hr)
  apply Matroid.ext_indep
  · rfl
  · intro I hI
    rw [Matroid.dual_indep_iff_exists', unifOn_indep_iff]
    constructor
    · rintro ⟨hI, B, hB, hIB⟩
      have hBenc : B.encard = (r : ℕ∞) := by
        rw [hB.encard_eq_eRank, hRank]
      have hIfin : I.Finite := Set.finite_univ.subset hI
      have hsum : I.ncard + r ≤ Fintype.card α := by
        have hc : (I.ncard : ℕ∞) + (r : ℕ∞) ≤ (Fintype.card α : ℕ∞) := by
          calc
            _ = I.encard + B.encard := by rw [hIfin.cast_ncard_eq, hBenc]
            _ = (I ∪ B).encard := (Set.encard_union_eq hIB).symm
            _ ≤ (Set.univ : Set α).encard :=
              Set.encard_mono (Set.union_subset hI hB.subset_ground)
            _ = Fintype.card α := by simp
        exact_mod_cast hc
      exact ⟨hI, by omega⟩
    · rintro ⟨hI, hIr⟩
      have hDcard : (Set.univ \ I).ncard + I.ncard = Fintype.card α := by
        simpa using (Set.ncard_sdiff_add_ncard_of_subset hI)
      have hrD : r ≤ (Set.univ \ I).ncard := by omega
      have hDfin : (Set.univ \ I).Finite := Set.finite_univ.subset Set.sdiff_subset
      have hDenc : (r : ℕ∞) ≤ (Set.univ \ I).encard := by
        rw [← hDfin.cast_ncard_eq]
        exact_mod_cast hrD
      obtain ⟨B, hBD, hBenc⟩ := Set.exists_subset_encard_eq hDenc
      have hBE : B ⊆ (Set.univ : Set α) := hBD.trans Set.sdiff_subset
      have hBfin : B.Finite := Set.finite_univ.subset hBE
      have hBn : B.ncard = r := by
        have hc : (B.ncard : ℕ∞) = (r : ℕ∞) := by
          rw [hBfin.cast_ncard_eq, hBenc]
        exact_mod_cast hc
      have hBind : M.Indep B := by
        exact (unifOn_indep_iff _ _ _ _).2 ⟨hBE, hBn.le⟩
      have hBbase : M.IsBase B := by
        apply hBind.isBase_of_eRk_ge hBfin
        rw [hBind.eRk_eq_encard, hBenc, hRank]
      have hDisj : Disjoint I B := by
        apply Set.disjoint_left.mpr
        intro x hxI hxB
        exact (hBD hxB).2 hxI
      exact ⟨hI, B, hBbase, hDisj⟩

def Hereditary {α : Type*} (I : Finset α → Prop) : Prop :=
  ∀ ⦃s t⦄, I t → s ⊆ t → I s

def Augment {α : Type*} [DecidableEq α] (I : Finset α → Prop) : Prop :=
  ∀ ⦃s t⦄, I s → I t → s.card < t.card →
    ∃ x, x ∈ t ∧ x ∉ s ∧ I (insert x s)

noncomputable def gstep {α : Type*} [DecidableEq α] (I : Finset α → Prop)
    (s : Finset α) (x : α) : Finset α := by
  classical
  exact if I (insert x s) then insert x s else s

noncomputable def gfold {α : Type*} [DecidableEq α] (I : Finset α → Prop)
    (s : Finset α) (xs : List α) : Finset α := xs.foldl (gstep I) s

theorem gfold_feasible {α : Type*} [DecidableEq α] (I : Finset α → Prop) {s : Finset α}
    (hs : I s) (xs : List α) : I (gfold I s xs) := by
  classical
  induction xs generalizing s with
  | nil => simpa [gfold] using hs
  | cons x xs ih =>
      change I (gfold I (gstep I s x) xs)
      by_cases h : I (insert x s)
      · simpa [gstep, h] using ih h
      · simpa [gstep, h] using ih hs

theorem gstep_mono {α : Type*} [DecidableEq α] (I : Finset α → Prop) (s : Finset α) (x : α) :
    s ⊆ gstep I s x := by
  classical
  unfold gstep
  split_ifs <;> intro y hy <;> simp [hy]

theorem gfold_mono {α : Type*} [DecidableEq α] (I : Finset α → Prop) (s : Finset α) (xs : List α) :
    s ⊆ gfold I s xs := by
  induction xs generalizing s with
  | nil => simp [gfold]
  | cons x xs ih =>
      simp only [gfold, List.foldl_cons]
      exact (gstep_mono I s x).trans (ih (gstep I s x))

theorem gfold_rejected {α : Type*} [DecidableEq α] (I : Finset α → Prop)
    (hher : Hereditary I) (xs : List α) (s : Finset α) (hs : I s) :
    ∀ x ∈ xs, x ∉ gfold I s xs → ¬ I (insert x (gfold I s xs)) := by
  classical
  induction xs generalizing s with
  | nil => simp [gfold]
  | cons a xs ih =>
      intro x hx hnot hnew
      simp only [gfold, List.foldl_cons] at hnot hnew ⊢
      rcases List.mem_cons.mp hx with hxa | hxt
      · subst x
        have hsub : insert a s ⊆ insert a (List.foldl (gstep I) (gstep I s a) xs) := by
          intro y hy
          simp only [Finset.mem_insert] at hy ⊢
          rcases hy with rfl | hy
          · exact Or.inl rfl
          · exact Or.inr ((gstep_mono I s a).trans (gfold_mono I (gstep I s a) xs) hy)
        have hrejected : ¬ I (insert a s) := by
          intro hi
          apply hnot
          have ha : a ∈ gstep I s a := by simp [gstep, hi]
          exact (gfold_mono I (gstep I s a) xs) ha
        exact hrejected (hher hnew hsub)
      · exact ih (gstep I s a) (gfold_feasible I hs [a]) x hxt hnot hnew

theorem gfold_card_max {α : Type*} [DecidableEq α] (I : Finset α → Prop)
    (hher : Hereditary I) (haug : Augment I) (xs : List α) (hempty : I ∅)
    (t : Finset α) (ht : I t) (htsub : t ⊆ xs.toFinset) :
    t.card ≤ (gfold I ∅ xs).card := by
  classical
  by_contra hnot
  have hlt : (gfold I ∅ xs).card < t.card := by omega
  obtain ⟨x, hxt, hxnot, hix⟩ := haug (gfold_feasible I hempty xs) ht hlt
  have hxList : x ∈ xs := by simpa using htsub hxt
  exact (gfold_rejected I hher xs ∅ hempty x hxList hxnot) hix

def counterWeight {α : Type*} [DecidableEq α] (A B : Finset α) (x : α) : ℕ :=
  if x ∈ A then (B \ A).card + 1 else if x ∈ B then (A \ B).card + 1 else 0

def natScore {α : Type*} (w : α → ℕ) (s : Finset α) : ℕ :=
  ∑ x ∈ s, w x

lemma counterWeight_score_A {α : Type*} [DecidableEq α] (A B : Finset α) :
    natScore (counterWeight A B) A = A.card * ((B \ A).card + 1) := by
  classical
  unfold natScore
  apply Finset.sum_const_nat
  intro x hx
  simp [counterWeight, hx]

lemma counterWeight_score_B {α : Type*} [DecidableEq α] (A B : Finset α) :
    natScore (counterWeight A B) B =
      (B \ A).card * ((A \ B).card + 1) + (A ∩ B).card * ((B \ A).card + 1) := by
  classical
  have hsub : A ∩ B ⊆ B := by intro x hx; exact (Finset.mem_inter.mp hx).2
  have hdiff : B \ (A ∩ B) = B \ A := by ext x; simp
  unfold natScore
  rw [← Finset.sum_sdiff hsub, hdiff]
  have hlow : (∑ x ∈ B \ A, counterWeight A B x) =
      (B \ A).card * ((A \ B).card + 1) := by
    apply Finset.sum_const_nat
    intro x hx
    have hx' := Finset.mem_sdiff.mp hx
    simp [counterWeight, hx'.1, hx'.2]
  have hhigh : (∑ x ∈ A ∩ B, counterWeight A B x) =
      (A ∩ B).card * ((B \ A).card + 1) := by
    apply Finset.sum_const_nat
    intro x hx
    simp [counterWeight, (Finset.mem_inter.mp hx).1]
  rw [hlow, hhigh]

theorem failed_augmentation_has_counterweight {α : Type*} [DecidableEq α]
    (A B : Finset α) (hcard : A.card < B.card) :
    natScore (counterWeight A B) A < natScore (counterWeight A B) B := by
  classical
  have hA := Finset.card_sdiff_add_card_inter A B
  have hB : (B \ A).card + (A ∩ B).card = B.card := by
    simpa [Finset.inter_comm] using Finset.card_sdiff_add_card_inter B A
  have hsep : (A \ B).card < (B \ A).card := by omega
  rw [counterWeight_score_A, counterWeight_score_B, ← hA]
  nlinarith

theorem failed_augmentation_has_real_counterweight {α : Type*} [DecidableEq α]
    (A B : Finset α) (hcard : A.card < B.card) :
    ((natScore (counterWeight A B) A : ℕ) : ℝ) <
      ((natScore (counterWeight A B) B : ℕ) : ℝ) := by
  exact_mod_cast failed_augmentation_has_counterweight A B hcard


def gscore {α : Type*} (w : α → ℝ) (s : Finset α) : ℝ :=
  ∑ x ∈ s, w x

def IsGreedyOrder {α : Type*} [Fintype α] [DecidableEq α] (w : α → ℝ) (xs : List α) : Prop :=
  xs.Nodup ∧ xs.toFinset = Finset.univ ∧ xs.Pairwise (fun x y => w y ≤ w x)

def weightBefore {α : Type*} (w : α → ℝ) (a b : α) : Prop := w b ≤ w a

noncomputable def sortByWeight {α : Type*} (s : Finset α) (w : α → ℝ) : List α := by
  classical
  exact s.toList.mergeSort (fun a b => decide (weightBefore w a b))

theorem sortByWeight_sorted {α : Type*} (s : Finset α) (w : α → ℝ) :
    List.Pairwise (weightBefore w) (sortByWeight s w) := by
  classical
  have htrans : IsTrans α (weightBefore w) := ⟨by
    intro a b c hab hbc
    exact le_trans hbc hab⟩
  have htotal : Std.Total (weightBefore w) := ⟨by
    intro a b
    exact le_total (w b) (w a)⟩
  change List.Pairwise (weightBefore w)
    (s.toList.mergeSort (fun a b => decide (weightBefore w a b)))
  exact List.pairwise_mergeSort' (weightBefore w) s.toList

theorem sortByWeight_nodup {α : Type*} [DecidableEq α] (s : Finset α) (w : α → ℝ) :
    (sortByWeight s w).Nodup := by
  classical
  unfold sortByWeight
  exact (List.mergeSort_perm s.toList _).nodup_iff.mpr s.nodup_toList

theorem sortByWeight_toFinset {α : Type*} [DecidableEq α]
    (s : Finset α) (w : α → ℝ) : (sortByWeight s w).toFinset = s := by
  classical
  unfold sortByWeight
  have hperm : List.Perm (s.toList.mergeSort (fun a b => decide (weightBefore w a b))) s.toList :=
    List.mergeSort_perm _ _
  ext x
  simp [hperm.mem_iff]


noncomputable def greedy {α : Type*} [DecidableEq α] (I : Finset α → Prop)
    (w : α → ℝ) (s : Finset α) : Finset α := gfold I ∅ (sortByWeight s w)

theorem greedy_feasible {α : Type*} [DecidableEq α] (I : Finset α → Prop)
    (hEmpty : I ∅) (w : α → ℝ) (s : Finset α) : I (greedy I w s) := by
  exact gfold_feasible I hEmpty (sortByWeight s w)


theorem greedy_card_max {α : Type*} [DecidableEq α] (I : Finset α → Prop)
    (hher : Hereditary I) (haug : Augment I) (w : α → ℝ) (s : Finset α)
    (hempty : I ∅) (t : Finset α) (ht : I t) (hts : t ⊆ s) :
    t.card ≤ (greedy I w s).card := by
  unfold greedy
  apply gfold_card_max I hher haug (sortByWeight s w) hempty t ht
  simpa only [sortByWeight_toFinset] using hts

theorem gfold_append {α : Type*} [DecidableEq α] (I : Finset α → Prop)
    (s : Finset α) (xs ys : List α) :
    gfold I s (xs ++ ys) = gfold I (gfold I s xs) ys := by
  simp [gfold, List.foldl_append]

theorem gfold_subset {α : Type*} [DecidableEq α] (I : Finset α → Prop)
    (s : Finset α) (xs : List α) : gfold I s xs ⊆ s ∪ xs.toFinset := by
  classical
  induction xs generalizing s with
  | nil => simp [gfold]
  | cons x xs ih =>
      change gfold I (gstep I s x) xs ⊆ s ∪ (x :: xs).toFinset
      intro y hy
      have hstate := ih (s := gstep I s x) hy
      rcases Finset.mem_union.mp hstate with hyStep | hyTail
      · have hstep : gstep I s x ⊆ insert x s := by
          unfold gstep
          split_ifs <;> intro z hz <;> simp_all
        have hyInsert := hstep hyStep
        rcases Finset.mem_insert.mp hyInsert with hyx | hyS
        · subst y
          simp
        · exact Finset.mem_union_left _ hyS
      · exact Finset.mem_union_right _ (by simpa using Or.inr hyTail)

theorem gfold_inter_of_notMem {α : Type*} [DecidableEq α]
    (I : Finset α → Prop) (P : Finset α) (xs : List α) (s : Finset α)
    (hnot : ∀ e ∈ xs, e ∉ P) : gfold I s xs ∩ P = s ∩ P := by
  classical
  induction xs generalizing s with
  | nil => simp [gfold]
  | cons e xs ih =>
      have he : e ∉ P := hnot e (by simp)
      have htail : ∀ x ∈ xs, x ∉ P := by
        intro x hx
        exact hnot x (by simp [hx])
      change gfold I (gstep I s e) xs ∩ P = s ∩ P
      rw [ih (gstep I s e) htail]
      by_cases hacc : I (insert e s)
      · simp [gstep, hacc, he]
      · simp [gstep, hacc]

theorem gfold_prefix_card_le {α : Type*} [DecidableEq α]
    (I : Finset α → Prop) (h0 : I ∅) (hher : Hereditary I) (haug : Augment I)
    (l : List α) (hnd : l.Nodup) (k : ℕ)
    (J : Finset α) (hJ : I J) :
    (J ∩ (l.take k).toFinset).card ≤
      ((gfold I ∅ l) ∩ (l.take k).toFinset).card := by
  classical
  let p := l.take k
  let rest := l.drop k
  let P := p.toFinset
  have happ : (p ++ rest).Nodup := by
    simpa [p, rest, List.take_append_drop] using hnd
  have hdis : List.Disjoint p rest := List.disjoint_of_nodup_append happ
  have hnot : ∀ e ∈ rest, e ∉ P := by
    intro e he hEP
    exact hdis (List.mem_toFinset.mp (by simpa [P] using hEP)) he
  have hconcat : p ++ rest = l := by simp [p, rest, List.take_append_drop]
  have hrun : gfold I ∅ l = gfold I (gfold I ∅ p) rest := by
    rw [← hconcat, gfold_append]
  have hQsub : gfold I ∅ p ⊆ P := by
    have h := gfold_subset I (∅ : Finset α) p
    simpa [P] using h
  have hinter : gfold I ∅ l ∩ P = gfold I ∅ p := by
    rw [hrun, gfold_inter_of_notMem I P rest (gfold I ∅ p) hnot]
    exact Finset.inter_eq_left.mpr hQsub
  have hJind : I (J ∩ P) := hher hJ Finset.inter_subset_left
  have hcard := gfold_card_max I hher haug p h0 (J ∩ P) hJind Finset.inter_subset_right
  change (J ∩ P).card ≤ (gfold I ∅ l ∩ P).card
  rw [hinter]
  exact hcard



theorem countPrefix {α : Type*} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (k : ℕ) (hk : k ≤ l.length) (S : Finset α) :
    (∑ i ∈ Finset.range k,
      (if hi : i < l.length then if l[i] ∈ S then (1 : ℝ) else 0 else 0)) =
      (↑(S ∩ (l.take k).toFinset).card : ℝ) := by
  classical
  let p := l.take k
  have hlen : p.length = k := by simp [p, Nat.min_eq_left hk]
  have hndp : p.Nodup := List.Nodup.sublist (List.take_sublist k l) hnd
  let f : α → ℝ := fun x => if x ∈ S then 1 else 0
  let g : ℕ → ℝ := fun i => if hi : i < l.length then f l[i] else 0
  change (∑ i ∈ Finset.range k, g i) = _
  rw [← Fin.sum_univ_eq_sum_range g k]
  have hterms (i : Fin k) : g i = f p[i] := by
    have hli : (i : ℕ) < l.length := lt_of_lt_of_le i.isLt hk
    have hpi : (i : ℕ) < p.length := by simp [hlen]
    have htake : p[i] = l[i] := by simp [p, List.getElem_take]
    simp [g, f, hli, htake]
  simp_rw [hterms]
  calc
    (∑ i : Fin k, f p[i]) = ∑ i : Fin p.length, f p[i] := by
      exact Fintype.sum_equiv (Fin.castOrderIso hlen.symm) _ _ (by intro i; simp)
    _ = (p.map f).sum := Fin.sum_univ_fun_getElem p f
    _ = p.toFinset.sum f := (List.sum_toFinset f hndp).symm
    _ = (↑(S ∩ p.toFinset).card : ℝ) := by
      simp [f, Finset.sum_ite_mem, Finset.inter_comm]

theorem weightedByOrder {α : Type*} [DecidableEq α] (l : List α)
    (hnd : l.Nodup) (S : Finset α) (hS : S ⊆ l.toFinset) (w : α → ℝ) :
    (∑ i ∈ Finset.range l.length,
      (if hi : i < l.length then if l[i] ∈ S then w l[i] else 0 else 0)) =
      ∑ x ∈ S, w x := by
  classical
  let f : α → ℝ := fun x => if x ∈ S then w x else 0
  let g : ℕ → ℝ := fun i => if hi : i < l.length then f l[i] else 0
  change (∑ i ∈ Finset.range l.length, g i) = _
  calc
    (∑ i ∈ Finset.range l.length, g i) = ∑ i : Fin l.length, g i :=
      (Fin.sum_univ_eq_sum_range g l.length).symm
    _ = ∑ i : Fin l.length, f l[i] := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [g, f, i.isLt]
    _ = (l.map f).sum := Fin.sum_univ_fun_getElem l f
    _ = l.toFinset.sum f := (List.sum_toFinset f hnd).symm
    _ = ∑ x ∈ S, w x := by
      dsimp [f]
      rw [Finset.sum_ite_mem]
      rw [Finset.inter_eq_right.mpr hS]

theorem greedy_order_optimal {α : Type*} [DecidableEq α]
    (I : Finset α → Prop) (h0 : I ∅) (hher : Hereditary I) (haug : Augment I)
    (order : List α) (hnd : order.Nodup) (w : α → ℝ)
    (hw : ∀ e ∈ order, 0 ≤ w e) (hsort : order.Pairwise (weightBefore w)) :
    ∀ J, I J → J ⊆ order.toFinset →
      (∑ e ∈ J, w e) ≤ ∑ e ∈ gfold I ∅ order, w e := by
  classical
  intro J hJ hJsubset
  let G := gfold I ∅ order
  let ind : Finset α → ℕ → ℝ := fun S i =>
    if hi : i < order.length then if order[i] ∈ S then 1 else 0 else 0
  let f : ℕ → ℝ := fun i => ind J i - ind G i
  let g : ℕ → ℝ := fun i =>
    if hi : i < order.length then w order[i] else 0
  have hfc : ∀ k ≤ order.length,
      (∑ i ∈ Finset.range k, f i) ≤ ∑ i ∈ Finset.range k, (0 : ℝ) := by
    intro k hk
    change (∑ i ∈ Finset.range k, (ind J i - ind G i)) ≤ _
    rw [Finset.sum_sub_distrib]
    have hJcnt := countPrefix order hnd k hk J
    have hGcnt := countPrefix order hnd k hk G
    have hcard := gfold_prefix_card_le I h0 hher haug order hnd k J hJ
    rw [show (∑ i ∈ Finset.range k, ind J i) =
        (∑ i ∈ Finset.range k, (if hi : i < order.length then if order[i] ∈ J then (1 : ℝ) else 0 else 0)) by rfl, hJcnt]
    rw [show (∑ i ∈ Finset.range k, ind G i) =
        (∑ i ∈ Finset.range k, (if hi : i < order.length then if order[i] ∈ G then (1 : ℝ) else 0 else 0)) by rfl, hGcnt]
    have hreal : (↑(J ∩ (order.take k).toFinset).card : ℝ) ≤
        (↑(G ∩ (order.take k).toFinset).card : ℝ) := by exact_mod_cast hcard
    have hzero : (∑ i ∈ Finset.range k, (0 : ℝ)) = 0 := by simp
    rw [hzero]
    linarith
  have hg0 : ∀ i, 0 ≤ g i := by
    intro i
    by_cases hi : i < order.length
    · have hwi : 0 ≤ w order[i] := hw _ (by simp)
      simp [g, hi, hwi]
    · simp [g, hi]
  have hg : AntitoneOn g (Set.Iio order.length) := by
    intro i hi j hj hij
    have hi' : i < order.length := by simpa using hi
    have hj' : j < order.length := by simpa using hj
    have gi : g i = w order[i] := by simp [g, hi']
    have gj : g j = w order[j] := by simp [g, hj']
    rw [gj, gi]
    by_cases hEq : i = j
    · subst j
      exact le_rfl
    · have hlt : i < j := lt_of_le_of_ne hij hEq
      have hrel := hsort.rel_get_of_lt (a := ⟨i, hi'⟩) (b := ⟨j, hj'⟩) hlt
      change w order[j] ≤ w order[i] at hrel
      exact hrel
  have habel : (∑ i ∈ Finset.range order.length, f i * g i) ≤ 0 := by
    have h := Finset.sum_mul_le_sum_mul_of_sum_range_le
      (n := order.length) (f := f) (c := fun _ => (0 : ℝ)) hfc hg0 hg
    simpa using h
  have hGsubset : G ⊆ order.toFinset := by
    have h := gfold_subset I (∅ : Finset α) order
    simpa [G] using h
  have hJidx := weightedByOrder order hnd J hJsubset w
  have hGidx := weightedByOrder order hnd G hGsubset w
  have hdecomp :
      (∑ i ∈ Finset.range order.length, f i * g i) =
        (∑ e ∈ J, w e) - (∑ e ∈ G, w e) := by
    calc
      (∑ i ∈ Finset.range order.length, f i * g i) =
          ∑ i ∈ Finset.range order.length, (ind J i * g i - ind G i * g i) := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [f]
        ring
      _ = (∑ i ∈ Finset.range order.length, ind J i * g i) -
          (∑ i ∈ Finset.range order.length, ind G i * g i) := by rw [Finset.sum_sub_distrib]
      _ = (∑ i ∈ Finset.range order.length,
          (if hi : i < order.length then if order[i] ∈ J then w order[i] else 0 else 0)) -
          (∑ i ∈ Finset.range order.length,
          (if hi : i < order.length then if order[i] ∈ G then w order[i] else 0 else 0)) := by
        congr 1
        · apply Finset.sum_congr rfl
          intro i hi
          have hin : i < order.length := Finset.mem_range.mp hi
          simp [ind, g, hin]
        · apply Finset.sum_congr rfl
          intro i hi
          have hin : i < order.length := Finset.mem_range.mp hi
          simp [ind, g, hin]
      _ = (∑ e ∈ J, w e) - (∑ e ∈ G, w e) := by rw [hJidx, hGidx]
  rw [hdecomp] at habel
  exact sub_nonpos.mp habel

theorem greedy_optimal {α : Type*} [DecidableEq α]
    (I : Finset α → Prop) (h0 : I ∅) (hher : Hereditary I) (haug : Augment I)
    (w : α → ℝ) (s : Finset α) (hw : ∀ e ∈ s, 0 ≤ w e) :
    ∀ J, I J → J ⊆ s → gscore w J ≤ gscore w (greedy I w s) := by
  intro J hJ hJs
  change (∑ e ∈ J, w e) ≤ ∑ e ∈ gfold I ∅ (sortByWeight s w), w e
  apply greedy_order_optimal I h0 hher haug (sortByWeight s w)
    (sortByWeight_nodup s w) w
    (by
      intro e he
      apply hw e
      simpa [sortByWeight_toFinset] using List.mem_toFinset.mpr he)
    (sortByWeight_sorted s w) J hJ
  simpa only [sortByWeight_toFinset] using hJs

theorem gfold_eq_union_of_feasible_union {α : Type*} [DecidableEq α]
    (I : Finset α → Prop) (hher : Hereditary I) (s : Finset α) (xs : List α)
    (hs : I s) (hunion : I (s ∪ xs.toFinset)) :
    gfold I s xs = s ∪ xs.toFinset := by
  classical
  induction xs generalizing s with
  | nil => simp [gfold]
  | cons x xs ih =>
      have hsub : insert x s ⊆ s ∪ (x :: xs).toFinset := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · simp
        · exact Finset.mem_union_left _ hyS
      have hacc : I (insert x s) := hher hunion hsub
      have heq : insert x s ∪ xs.toFinset = s ∪ (x :: xs).toFinset := by
        ext y
        simp [Finset.mem_union, Finset.mem_insert]
      have hunion' : I (insert x s ∪ xs.toFinset) := by rw [heq]; exact hunion
      have hstep : gstep I s x = insert x s := by simp [gstep, hacc]
      have hrec := ih (s := insert x s) hacc hunion'
      change gfold I (gstep I s x) xs = s ∪ (x :: xs).toFinset
      rw [hstep]
      calc
        gfold I (insert x s) xs = insert x s ∪ xs.toFinset := hrec
        _ = s ∪ (x :: xs).toFinset := heq

theorem gfold_eq_of_rejected {α : Type*} [DecidableEq α]
    (I : Finset α → Prop) (xs : List α) (s : Finset α)
    (hnot : ∀ e ∈ xs, ¬ I (insert e s)) : gfold I s xs = s := by
  classical
  induction xs generalizing s with
  | nil => simp [gfold]
  | cons e xs ih =>
      have he : ¬ I (insert e s) := hnot e (by simp)
      have htail : ∀ x ∈ xs, ¬ I (insert x s) := by
        intro x hx
        exact hnot x (by simp [hx])
      have hstep : gstep I s e = s := by simp [gstep, he]
      change gfold I (gstep I s e) xs = s
      rw [hstep]
      exact ih s htail

theorem pairwise_filter_split {α : Type*} (R : α → α → Prop) (p : α → Prop) [DecidablePred p]
    (xs : List α) (hpair : List.Pairwise R xs)
    (hcross : ∀ a ∈ xs, ∀ b ∈ xs, ¬ p a → p b → ¬ R a b) :
    xs = xs.filter (fun x => decide (p x)) ++ xs.filter (fun x => !(decide (p x))) := by
  classical
  induction xs with
  | nil => simp
  | cons a xs ih =>
      rcases List.pairwise_cons.mp hpair with ⟨hhead, htail⟩
      by_cases ha : p a
      · have hcrossTail : ∀ x ∈ xs, ∀ y ∈ xs, ¬ p x → p y → ¬ R x y := by
          intro x hx y hy hnx hpy
          exact hcross x (by simp [hx]) y (by simp [hy]) hnx hpy
        have hsplit := ih htail hcrossTail
        simp [ha]
        rw [hsplit]
        simp
      · have hnoTail : ∀ b ∈ xs, ¬ p b := by
          intro b hb hp
          exact hcross a (by simp) b (by simp [hb]) ha hp (hhead b hb)
        have hfalse : xs.filter (fun x => decide (p x)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro b hb
          simp [hnoTail b hb]
        have htrue : xs.filter (fun x => !(decide (p x))) = xs := by
          apply List.filter_eq_self.mpr
          intro b hb
          simp [hnoTail b hb]
        simp [ha, hfalse, htrue]

@[book_ref "p12-sm-thm-greedy"]
theorem greedy_iff_augment {α : Type*} [DecidableEq α]
    (I : Finset α → Prop) (h0 : I ∅) (hher : Hereditary I) :
    Augment I ↔
      ∀ (w : α → ℝ) (s : Finset α), (∀ e ∈ s, 0 ≤ w e) →
        ∀ J, I J → J ⊆ s → gscore w J ≤ gscore w (greedy I w s) := by
  classical
  constructor
  · intro haug w s hw J hJ hJs
    exact greedy_optimal I h0 hher haug w s hw J hJ hJs
  · intro hoptimal
    by_contra hNoAug
    have hWitness : ∃ A B : Finset α, I A ∧ I B ∧ A.card < B.card ∧
        ∀ x, x ∈ B → x ∉ A → ¬ I (insert x A) := by
      unfold Augment at hNoAug
      push Not at hNoAug
      exact hNoAug
    obtain ⟨A, B, hA, hB, hcard, hbad⟩ := hWitness
    let s := A ∪ B
    let w : α → ℝ := fun x => (counterWeight A B x : ℝ)
    let order := sortByWeight s w
    have hsep : (A \ B).card < (B \ A).card := by
      have hAcard := Finset.card_sdiff_add_card_inter A B
      have hBcard : (B \ A).card + (A ∩ B).card = B.card := by
        simpa [Finset.inter_comm] using Finset.card_sdiff_add_card_inter B A
      omega
    have hgap : ((A \ B).card + 1 : ℝ) < (B \ A).card + 1 := by
      exact_mod_cast Nat.add_lt_add_right hsep 1
    have hwA : ∀ x ∈ A, w x = ((B \ A).card + 1 : ℝ) := by
      intro x hx
      simp [w, counterWeight, hx]
    have hwD : ∀ x ∈ B \ A, w x = ((A \ B).card + 1 : ℝ) := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxB, hxA⟩
      simp [w, counterWeight, hxA, hxB]
    have hw : ∀ x ∈ s, 0 ≤ w x := by
      intro x hx
      change 0 ≤ (counterWeight A B x : ℝ)
      exact_mod_cast (Nat.zero_le (counterWeight A B x))
    have hcover : order.toFinset = s := by
      simpa [order] using sortByWeight_toFinset s w
    have hsort : List.Pairwise (weightBefore w) order := by
      simpa [order] using sortByWeight_sorted s w
    have hcross : ∀ x ∈ order, ∀ y ∈ order, x ∉ A → y ∈ A →
        ¬ weightBefore w x y := by
      intro x hx y hy hxA hyA hxy
      have hxS : x ∈ s := by
        have hxFin : x ∈ order.toFinset := List.mem_toFinset.mpr hx
        simpa [hcover] using hxFin
      have hxD : x ∈ B \ A := by
        have hxUnion : x ∈ A ∪ B := by simpa [s] using hxS
        rcases Finset.mem_union.mp hxUnion with hxLeft | hxRight
        · exact (hxA hxLeft).elim
        · exact Finset.mem_sdiff.mpr ⟨hxRight, hxA⟩
      have hwx := hwD x hxD
      have hwy := hwA y hyA
      change w y ≤ w x at hxy
      rw [hwy, hwx] at hxy
      exact (not_le_of_gt hgap) hxy
    let high := order.filter (fun x => decide (x ∈ A))
    let low := order.filter (fun x => !(decide (x ∈ A)))
    have hsplit : order = high ++ low := by
      simpa [high, low] using
        pairwise_filter_split (weightBefore w) (fun x => x ∈ A) order hsort hcross
    have hhigh : high.toFinset = A := by
      ext x
      constructor
      · intro hx
        have hxList := List.mem_toFinset.mp hx
        exact (List.mem_filter.mp hxList).2 |> of_decide_eq_true
      · intro hxA
        have hxS : x ∈ s := by simp [s, hxA]
        have hxFin : x ∈ order.toFinset := by simpa [hcover] using hxS
        have hxList := List.mem_toFinset.mp hxFin
        apply List.mem_toFinset.mpr
        exact List.mem_filter.mpr ⟨hxList, by simp [hxA]⟩
    have hlow : low.toFinset = B \ A := by
      ext x
      constructor
      · intro hx
        have hxList := List.mem_toFinset.mp hx
        rcases List.mem_filter.mp hxList with ⟨hxOrder, hxNotA⟩
        have hxNot : x ∉ A := by simpa using hxNotA
        have hxFin : x ∈ order.toFinset := List.mem_toFinset.mpr hxOrder
        have hxS : x ∈ s := by simpa [hcover] using hxFin
        have hxB : x ∈ B := by
          rcases Finset.mem_union.mp (by simpa [s] using hxS) with hxA | hxB
          · exact (hxNot hxA).elim
          · exact hxB
        exact Finset.mem_sdiff.mpr ⟨hxB, hxNot⟩
      · intro hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxB, hxNot⟩
        have hxS : x ∈ s := by simp [s, hxB]
        have hxFin : x ∈ order.toFinset := by simpa [hcover] using hxS
        have hxOrder := List.mem_toFinset.mp hxFin
        apply List.mem_toFinset.mpr
        exact List.mem_filter.mpr ⟨hxOrder, by simp [hxNot]⟩
    have hprefix : gfold I ∅ high = A := by
      have hunion : I ((∅ : Finset α) ∪ high.toFinset) := by
        simpa [hhigh] using hA
      have hfold := gfold_eq_union_of_feasible_union I hher ∅ high h0 hunion
      simpa [hhigh] using hfold
    have hreject : ∀ e ∈ low, ¬ I (insert e A) := by
      intro e he
      have heDiff : e ∈ B \ A := by
        have heFin : e ∈ low.toFinset := List.mem_toFinset.mpr he
        simpa [hlow] using heFin
      rcases Finset.mem_sdiff.mp heDiff with ⟨heB, heA⟩
      exact hbad e heB heA
    have htail : gfold I A low = A := gfold_eq_of_rejected I low A hreject
    have hgreedy : greedy I w s = A := by
      change gfold I ∅ order = A
      rw [hsplit, gfold_append, hprefix, htail]
    have hscore : gscore w A < gscore w B := by
      simpa [gscore, natScore, w] using failed_augmentation_has_real_counterweight A B hcard
    have hopt := hoptimal w s hw B hB (Finset.subset_union_right)
    rw [hgreedy] at hopt
    exact (not_le_of_gt hscore) hopt

end DiscreteMathematics.SpeciesAndMatroids

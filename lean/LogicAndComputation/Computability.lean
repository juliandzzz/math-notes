module

public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Tactic
public meta import WebMeta
public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.Halting
public import Mathlib.Computability.RE
public import Mathlib.Computability.Reduce
public import Mathlib.Computability.TuringMachine.ToPartrec



@[expose]
public section

/-!
# Computability and primitive recursion

This module formalizes selected definitions, examples, and theorems from the
computability chapter. It includes primitive-recursive constructions, the
evaluation-not-primitive-recursive theorem, c.e. characterizations, and results
on partial computability, halting, and reductions. The general equivalence
between partial computability and finite-state Turing-machine computation
remains open here.

* `tri` is the sequence of triangular numbers; it is introduced by the same
  recursion schema that defines the primitive recursive functions, and we check
  both its closed form and its membership in mathlib's `Nat.Primrec`.
* `bsearchAux` is bounded search. Its specification lemma says that a
  successful search returns a genuine witness inside the search window, and the
  completeness lemma says that the search finds a witness whenever one exists.
  This is the mathematical content behind bounded search being primitive
  recursive and behind the decision procedures in the chapter.
* `isPrimeB` turns that search into a Boolean decision procedure, and the last
  lemmas check concrete instances by evaluation (`by decide`).
* `c.e._characterizations` proves the equivalent range, domain, semidecision,
  and existential-projection characterizations of c.e. sets.
-/

namespace LogicAndComputation.Computability

/-! ## The triangular numbers -/

-- BEGIN: ch05-primrec
/-- The triangular number `tri n = 0 + 1 + ⋯ + n`.  This is the shape of a
definition by primitive recursion: one clause for `0` and one clause for
`n + 1` that may use the previous value `tri n`. -/
def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + (n + 1)

@[simp]
theorem tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := rfl

/-- The closed form of the triangular numbers, by induction on `n`.  This is
the "checked characterization" of the function defined by the recursion
schema. -/
theorem two_mul_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri_succ]
    nlinarith

/-- `tri` is primitive recursive.  The proof exhibits the primitive recursion:
the previous value and the counter are combined by the primitive recursive
function `(x, y) ↦ y + (x + 1)`, applied to the pair `(n, tri n)` supplied by
the recursor `Nat.rec`. -/
theorem primrec_tri : Nat.Primrec tri := by
  -- The same function, written with the recursor instead of pattern matching.
  have hrec_eq : ∀ n : ℕ, n.rec 0 (fun y ih => ih + (y + 1)) = tri n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [ih, tri_succ]
  -- The step function, read off the constructor `Nat.Primrec.prec`: it receives
  -- `pair n (pair y ih)` and must return `ih + (y + 1)`.
  have hleft : Nat.Primrec fun m : ℕ => m.unpair.2.unpair.1 :=
    Nat.Primrec.left.comp Nat.Primrec.right
  have hright : Nat.Primrec fun m : ℕ => m.unpair.2.unpair.2 :=
    Nat.Primrec.right.comp Nat.Primrec.right
  have hsucc : Nat.Primrec fun m : ℕ => m.unpair.2.unpair.1 + 1 :=
    Nat.Primrec.succ.comp hleft
  have hstep : Nat.Primrec fun m : ℕ => m.unpair.2.unpair.2 + (m.unpair.2.unpair.1 + 1) := by
    have hpair : Nat.Primrec fun m : ℕ =>
        Nat.pair (m.unpair.2.unpair.1 + 1) m.unpair.2.unpair.2 :=
      Nat.Primrec.pair hsucc hright
    refine (Nat.Primrec.add.comp hpair).of_eq fun m => ?_
    simp only [Nat.unpaired, Nat.unpair_pair]
    omega
  -- Feed the base `0` and the step function to the recursion schema.
  have hrec := Nat.Primrec.prec (Nat.Primrec.const 0) hstep
  -- Recover `tri` by evaluating the unpaired function at `pair 0 n`.
  have hpair0 : Nat.Primrec fun n : ℕ => Nat.pair 0 n :=
    Nat.Primrec.pair (Nat.Primrec.const 0) Nat.Primrec.id
  refine (hrec.comp hpair0).of_eq fun n => ?_
  simp only [Nat.unpaired, Nat.unpair_pair]
  exact hrec_eq n
-- END: ch05-primrec

/-! ## Bounded search -/

-- BEGIN: ch05-decidable
/-- Bounded search from a starting point: `bsearchAux p n s` looks for the first
`k` with `s ≤ k < s + n` and `p k = true`.  The definition is a primitive
recursion on the fuel `n`, with the starting point `s` carried as a parameter. -/
def bsearchAux (p : ℕ → Bool) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | n + 1, s =>
    match p s with
    | true => some s
    | false => bsearchAux p n (s + 1)

/-- Bounded search over `0, …, n - 1`. -/
def bsearch (p : ℕ → Bool) (n : ℕ) : Option ℕ := bsearchAux p n 0

/-- Soundness of bounded search: a returned index is a witness inside the
search window, so the search never invents an answer. -/
theorem bsearchAux_sound {p : ℕ → Bool} :
    ∀ {n s k : ℕ}, bsearchAux p n s = some k → s ≤ k ∧ k < s + n ∧ p k = true
  | 0, s, k, h => by simp [bsearchAux] at h
  | n + 1, s, k, h => by
      rw [bsearchAux] at h
      split at h
      · rename_i hps
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨le_rfl, by omega, hps⟩
      · rename_i hps
        obtain ⟨h1, h2, h3⟩ := bsearchAux_sound (p := p) (n := n) (s := s + 1) (k := k) h
        exact ⟨by omega, by omega, h3⟩

/-- Primality as a bounded search: `n` is prime when `n ≥ 2` and no `d` with
`2 ≤ d < n` divides `n`. -/
def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && (bsearch (fun d => decide (2 ≤ d) && decide (d ∣ n)) n).isNone

/-- The decision procedure computes: 13 is prime. -/
theorem isPrimeB_13 : isPrimeB 13 = true := by decide

/-- The decision procedure computes: 15 is not prime. -/
theorem isPrimeB_15 : isPrimeB 15 = false := by decide

-- END: ch05-decidable


/-- Completeness of bounded search: if a witness exists in the window, the
search finds one.  This is what makes bounded search a decision procedure. -/
theorem bsearchAux_complete {p : ℕ → Bool} :
    ∀ {n s j : ℕ}, s ≤ j → j < s + n → p j = true → ∃ k, bsearchAux p n s = some k
  | 0, s, j, hsj, hjn, _ => by omega
  | n + 1, s, j, hsj, hjn, hp => by
      rw [bsearchAux]
      cases hps : p s with
      | true => exact ⟨s, rfl⟩
      | false =>
          have hlt : s < j := by
            rcases lt_or_ge s j with h' | h'
            · exact h'
            · exfalso
              have hsj' : s = j := le_antisymm hsj h'
              rw [← hsj', hps] at hp
              exact absurd hp (by decide)
          exact bsearchAux_complete (n := n) (s := s + 1) (by omega) (by omega) hp

theorem bsearch_isSome {p : ℕ → Bool} {n : ℕ} (h : ∃ j, j < n ∧ p j = true) :
    ∃ k, bsearch p n = some k := by
  obtain ⟨j, hj, hp⟩ := h
  exact bsearchAux_complete (Nat.zero_le j) (by simpa using hj) hp

/-- A checked enumeration: the divisors of 12 below 13, obtained by filtering
a decidable predicate over a range.  Enumerations of this kind are how a
decidable set is listed by a computable function. -/
theorem divisors_twelve :
    (List.range 13).filter (fun d => decide (d ∣ 12)) = [1, 2, 3, 4, 6, 12] := by
  decide

end LogicAndComputation.Computability



@[expose]
public section

/-! # Computability -/

namespace LogicAndComputation.Computability

open Nat.Partrec (Code)
open Nat.Partrec.Code
open scoped symmDiff

/-- A finite program in Mathlib's partial-recursive code language computes `f` when its evaluator is `f`.
Inputs of arity greater than one use the standard primitive-recursive tuple coding, so a unary code represents the chapter's `ℕ^k` programs as well. This is one precise model of the informal finite-instruction notion of algorithm. -/
@[book_ref "ch05-def-algorithm"]
def Algorithm (f : ℕ →. ℕ) : Prop := ∃ c : Code, Nat.Partrec.Code.eval c = f

/-- A partial natural-number function is computable when some finite code computes it.
The code model is equivalent to Mathlib's canonical partial-recursive predicate. -/
@[book_ref "ch05-def-computable"]
def ComputableFunction (f : ℕ →. ℕ) : Prop := Algorithm f

/-- The code semantics agree exactly with Mathlib's definition of partial recursiveness. -/
theorem algorithm_iff_partrec (f : ℕ →. ℕ) : Algorithm f ↔ Nat.Partrec f := by
  simpa [Algorithm] using (Nat.Partrec.Code.exists_code (f := f)).symm

/-- The chapter's partial-computability class, identified with Mathlib's canonical `Nat.Partrec`. -/
@[book_ref "ch05-def-partial-computable"]
def PartialComputable (f : ℕ →. ℕ) : Prop := Nat.Partrec f

/-- A computable predicate is a decidable set whose characteristic function is computable. -/
@[book_ref "ch05-def-decidable"]
def DecidableSet {α : Type*} [Primcodable α] (S : Set α) : Prop := ComputablePred (fun a => a ∈ S)

/-- The chapter's range-based definition of a computably enumerable set. -/
@[book_ref "ch05-def-ce"]
def ComputablyEnumerable (S : Set ℕ) : Prop :=
  S = ∅ ∨ ∃ f : ℕ → ℕ, Computable f ∧ Set.range f = S

/-- A semidecision procedure has domain exactly `S` and returns `1` when it halts. -/
@[book_ref "ch05-def-semidecidable"]
def Semidecidable (S : Set ℕ) : Prop :=
  ∃ f : ℕ →. ℕ, Partrec f ∧
    (∀ n, n ∈ S ↔ (f n).Dom) ∧ (∀ n y, y ∈ f n → y = 1)

/-- The range-based primitive-recursive enumeration characterization of c.e. sets. -/
def PrimitiveRecursiveEnumerable (S : Set ℕ) : Prop :=
  S = ∅ ∨ ∃ f : ℕ → ℕ, Nat.Primrec f ∧ Set.range f = S

/-- A set is a partial-computable domain when it is the domain of a partial recursive map. -/
def PartialComputableDomain (S : Set ℕ) : Prop :=
  ∃ f : ℕ →. ℕ, Partrec f ∧ S = {n | (f n).Dom}

/-- An existential projection of a decidable relation. -/
def ExistentialProjection (S : Set ℕ) : Prop :=
  ∃ R : ℕ → ℕ → Prop, DecidableSet {p : ℕ × ℕ | R p.1 p.2} ∧
    S = {n | ∃ m, R n m}

/-- A many-one reduction is Mathlib's computable membership-preserving map. -/
@[book_ref "ch05-def-many-one"]
def ManyOneReducibleChapter (A B : Set ℕ) : Prop :=
  ManyOneReducible (fun n => n ∈ A) (fun n => n ∈ B)

/-- The even and odd naturals, used to illustrate reduction direction. -/
def EvenNaturals : Set ℕ := {n | n % 2 = 0}
def OddNaturals : Set ℕ := {n | n % 2 = 1}

/- A code together with its proof of nowhere-definedness. -/
noncomputable def nowhereDefinedCodeWithSpec : {c : Code // Nat.Partrec.Code.eval c = fun _ => Part.none} := by
  let h := (Nat.Partrec.Code.exists_code).mp Nat.Partrec.none
  exact ⟨Classical.choose h, Classical.choose_spec h⟩

noncomputable def nowhereDefinedCode : Code := nowhereDefinedCodeWithSpec.1

private theorem nowhereDefinedCode_spec (n : ℕ) :
    Nat.Partrec.Code.eval nowhereDefinedCode n = Part.none := by
  exact congrFun nowhereDefinedCodeWithSpec.2 n


/-- A class-complete set belongs to the class and receives a many-one reduction from every member. -/
@[book_ref "ch05-def-complete"]
def CompleteFor (C : Set (Set ℕ)) (A : Set ℕ) : Prop :=
  A ∈ C ∧ ∀ B ∈ C, ManyOneReducible (fun n => n ∈ B) (fun n => n ∈ A)

/-- Computable preimages of computable predicates are computable. -/
theorem ComputablePred.preimage {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} (hp : ComputablePred p) (f : β → α) (hf : Computable f) :
    ComputablePred (fun b => p (f b)) := by
  obtain ⟨g, hg, hEq⟩ := ComputablePred.computable_iff.mp hp
  have hcomp : Computable (fun b => g (f b)) := hg.comp hf
  have hpred : ComputablePred (fun b => (g (f b) : Prop)) :=
    Computable.computablePred hcomp
  exact hpred.of_eq fun b => by simp [hEq]

/-- Computable predicates are closed under conjunction. -/
theorem ComputablePred.and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred (fun a => p a ∧ q a) := by
  obtain ⟨f, hf, hfp⟩ := ComputablePred.computable_iff.mp hp
  obtain ⟨g, hg, hgq⟩ := ComputablePred.computable_iff.mp hq
  have hab : Computable₂ (fun x y : Bool => x && y) :=
    Primrec₂.to_comp (Primrec.dom_bool₂ fun x y => x && y)
  have hpair : Computable fun a : α => (f a, g a) := Computable.pair hf hg
  have hout : Computable (fun a => f a && g a) := (hab.comp Computable.fst Computable.snd).comp hpair
  have hpred : ComputablePred (fun a => ((f a && g a) : Prop)) := Computable.computablePred hout
  exact hpred.of_eq fun a => by simp [hfp, hgq]

/-- Computable predicates are closed under disjunction. -/
theorem ComputablePred.or {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) : ComputablePred (fun a => p a ∨ q a) := by
  obtain ⟨f, hf, hfp⟩ := ComputablePred.computable_iff.mp hp
  obtain ⟨g, hg, hgq⟩ := ComputablePred.computable_iff.mp hq
  have hor : Computable₂ (fun x y : Bool => x || y) :=
    Primrec₂.to_comp (Primrec.dom_bool₂ fun x y => x || y)
  have hpair : Computable fun a : α => (f a, g a) := Computable.pair hf hg
  have hout : Computable (fun a => f a || g a) := (hor.comp Computable.fst Computable.snd).comp hpair
  have hpred : ComputablePred (fun a => ((f a || g a) : Prop)) := Computable.computablePred hout
  exact hpred.of_eq fun a => by simp [hfp, hgq]

/-- A range of a total computable map is semidecidable by searching for its preimage. -/
theorem computablyEnumerable_to_re (S : Set ℕ) (hS : ComputablyEnumerable S) :
    REPred (fun n => n ∈ S) := by
  classical
  rcases hS with hEmpty | ⟨f, hf, hRange⟩
  · subst S
    have hFalse : ComputablePred (fun _ : ℕ => False) := by
      apply Computable.computablePred
      exact Computable.const false
    exact hFalse.to_re
  · subst S
    let p : ℕ → ℕ →. Bool := fun n k => Part.some (decide (f k = n))
    have hEq : ComputablePred (fun z : ℕ × ℕ => f z.2 = z.1) := by
      have hEqNat : ComputablePred (fun z : ℕ × ℕ => z.1 = z.2) :=
        (Primrec.eq.comp Primrec.fst Primrec.snd).computablePred
      have hPair : Computable fun z : ℕ × ℕ => (f z.2, z.1) :=
        Computable.pair (hf.comp Computable.snd) Computable.fst
      exact (ComputablePred.preimage hEqNat (fun z => (f z.2, z.1)) hPair).of_eq fun z => by simp
    have hp : Partrec₂ p := by
      change Partrec (fun z : ℕ × ℕ => Part.some (decide (f z.2 = z.1)))
      exact hEq.decide.partrec
    have hsearch : Partrec fun n : ℕ => Nat.rfind (p n) := Partrec.rfind hp
    have hdom : ∀ n, (Nat.rfind (p n)).Dom ↔ ∃ k, f k = n := by
      intro n
      rw [Nat.rfind_dom]
      constructor
      · rintro ⟨k, hk, _⟩
        change true ∈ Part.some (decide (f k = n)) at hk
        exact ⟨k, by simpa using hk⟩
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_, ?_⟩
        · change true ∈ Part.some (decide (f k = n))
          simpa using hk
        · intro j hj
          change (Part.some (decide (f j = n))).Dom
          simp
    exact hsearch.dom_re.of_eq fun n => by
      simpa only [Set.mem_range] using hdom n

/-- Every domain of a partial-recursive function has a total computable enumeration. -/
private theorem rePred_to_computablyEnumerable (S : Set ℕ)
    (hS : REPred (fun n => n ∈ S)) :
    S = ∅ ∨ ∃ f : ℕ → ℕ, Nat.Primrec f ∧ Computable f ∧ Set.range f = S := by
  classical
  by_cases hEmpty : S = ∅
  · exact Or.inl hEmpty
  · obtain ⟨n₀, hn₀⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
    have hMap : Partrec fun n : ℕ =>
        (Part.assert (n ∈ S) fun _ => Part.some ()).map (fun _ => 0) :=
      hS.map (Primrec₂.to_comp (Primrec₂.const (α := ℕ) (β := Unit) 0))
    have hNat : Nat.Partrec fun n : ℕ =>
        (Part.assert (n ∈ S) fun _ => Part.some ()).map (fun _ => 0) :=
      Partrec.nat_iff.mp hMap
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hNat
    have hSdom : ∀ n, n ∈ S ↔ (Nat.Partrec.Code.eval c n).Dom := by
      intro n
      rw [hc]
      simp [Part.assert]
    let enum : ℕ → ℕ := fun k =>
      let q := Nat.unpair k
      if (Nat.Partrec.Code.evaln q.2 c q.1).isSome then q.1 else n₀
    have hUnpair : Primrec Nat.unpair := Primrec.unpair
    have hArgs : Primrec fun k : ℕ => (((Nat.unpair k).2, c), (Nat.unpair k).1) := by
      exact Primrec.pair
        (Primrec.pair (Primrec.snd.comp hUnpair) (Primrec.const c))
        (Primrec.fst.comp hUnpair)
    have hEvaln : Primrec fun k : ℕ =>
        Nat.Partrec.Code.evaln (Nat.unpair k).2 c (Nat.unpair k).1 :=
      Nat.Partrec.Code.primrec_evaln.comp hArgs
    have hTest : Primrec fun k : ℕ =>
        (Nat.Partrec.Code.evaln (Nat.unpair k).2 c (Nat.unpair k).1).isSome :=
      Primrec.option_isSome.comp hEvaln
    have hEnum : Primrec enum := by
      simpa [enum] using Primrec.cond hTest (Primrec.fst.comp hUnpair) (Primrec.const n₀)
    have hRange : Set.range enum = S := by
      ext n
      constructor
      · rintro ⟨k, rfl⟩
        dsimp [enum]
        by_cases htest : (Nat.Partrec.Code.evaln (Nat.unpair k).2 c (Nat.unpair k).1).isSome = true
        · have hsome : (Nat.Partrec.Code.evaln (Nat.unpair k).2 c (Nat.unpair k).1).isSome := by simpa using htest
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
          have hyEval := Nat.Partrec.Code.evaln_sound hy
          have hdom : (Nat.Partrec.Code.eval c (Nat.unpair k).1).Dom := Part.dom_iff_mem.mpr ⟨y, hyEval⟩
          simpa [htest] using (hSdom (Nat.unpair k).1).2 hdom
        · simpa [htest] using hn₀
      · intro hn
        have hzero : 0 ∈ Nat.Partrec.Code.eval c n := by
          rw [hc]
          simp [Part.assert, hn]
        obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hzero
        have htest : (Nat.Partrec.Code.evaln t c n).isSome :=
          Option.isSome_iff_exists.mpr ⟨0, ht⟩
        refine ⟨Nat.pair n t, ?_⟩
        simp [enum, Nat.unpair_pair, htest]
    have hNatEnum : Nat.Primrec enum := Primrec.nat_iff.mp hEnum
    exact Or.inr ⟨enum, hNatEnum, hEnum.to_comp, hRange⟩

/-- The range-c.e. and primitive-recursive-range characterizations agree. -/
private theorem rePred_to_primitiveRecursiveEnumerable (S : Set ℕ)
    (hS : REPred (fun n => n ∈ S)) : PrimitiveRecursiveEnumerable S := by
  rcases rePred_to_computablyEnumerable S hS with hEmpty | ⟨f, hf, _, hRange⟩
  · exact Or.inl hEmpty
  · exact Or.inr ⟨f, hf, hRange⟩

private theorem primitiveRecursiveEnumerable_to_computablyEnumerable (S : Set ℕ)
    (hS : PrimitiveRecursiveEnumerable S) : ComputablyEnumerable S := by
  rcases hS with hEmpty | ⟨f, hf, hRange⟩
  · exact Or.inl hEmpty
  · exact Or.inr ⟨f, (Primrec.nat_iff.mpr hf).to_comp, hRange⟩

/-- A semidecidable set is exactly the domain of a partial-recursive map. -/
private theorem semidecidable_to_rePred (S : Set ℕ) (hS : Semidecidable S) :
    REPred (fun n => n ∈ S) := by
  rcases hS with ⟨f, hf, hdom, _⟩
  have hMap : Partrec fun n : ℕ => (f n).map (fun _ => ()) :=
    hf.map (Primrec₂.to_comp (Primrec₂.const (α := ℕ) (β := ℕ) (σ := Unit) ()))
  exact hMap.dom_re.of_eq fun n => by simpa using hdom n |>.symm

/-- A partial-recursive semidecision procedure returns the required output `1` on members. -/
private theorem rePred_to_semidecidable (S : Set ℕ) (hS : REPred (fun n => n ∈ S)) :
    Semidecidable S := by
  let f : ℕ →. ℕ := fun n => (Part.assert (n ∈ S) fun _ => Part.some ()).map (fun _ => 1)
  have hf : Partrec f :=
    hS.map (Primrec₂.to_comp (Primrec₂.const (α := ℕ) (β := Unit) (σ := ℕ) 1))
  refine ⟨f, hf, ?_, ?_⟩
  · intro n
    simp [f, Part.assert]
  · intro n y hy
    simp [f, Part.assert] at hy
    exact hy.2.symm

/-- Domains of partial-recursive functions are semidecidable sets. -/
private theorem rePred_to_partialDomain (S : Set ℕ) (hS : REPred (fun n => n ∈ S)) :
    PartialComputableDomain S := by
  let f : ℕ →. ℕ := fun n => (Part.assert (n ∈ S) fun _ => Part.some ()).map (fun _ => 1)
  have hf : Partrec f :=
    hS.map (Primrec₂.to_comp (Primrec₂.const (α := ℕ) (β := Unit) (σ := ℕ) 1))
  refine ⟨f, hf, ?_⟩
  ext n
  simp [f, Part.assert]

private theorem partialDomain_to_rePred (S : Set ℕ) (hS : PartialComputableDomain S) :
    REPred (fun n => n ∈ S) := by
  rcases hS with ⟨f, hf, hEq⟩
  exact hf.dom_re.of_eq fun n => by simp [hEq]

/-- An existential projection of a decidable relation is semidecidable by unbounded search. -/
private theorem existentialProjection_to_rePred (S : Set ℕ) (hS : ExistentialProjection S) :
    REPred (fun n => n ∈ S) := by
  classical
  rcases hS with ⟨R, hR, hEq⟩
  let p : ℕ → ℕ →. Bool := fun n m => Part.some (decide (R n m))
  have hp : Partrec₂ p := by
    change Partrec (fun z : ℕ × ℕ => Part.some (decide (R z.1 z.2)))
    exact hR.decide.partrec
  have hSearch : Partrec fun n : ℕ => Nat.rfind (p n) := Partrec.rfind hp
  have hdom : ∀ n, (Nat.rfind (p n)).Dom ↔ ∃ m, R n m := by
    intro n
    rw [Nat.rfind_dom]
    constructor
    · rintro ⟨m, hm, _⟩
      change true ∈ Part.some (decide (R n m)) at hm
      exact ⟨m, by simpa using hm⟩
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_, ?_⟩
      · change true ∈ Part.some (decide (R n m))
        simpa using hm
      · intro j hj
        change (Part.some (decide (R n j))).Dom
        simp
  exact hSearch.dom_re.of_eq fun n => by
    have heq : n ∈ S ↔ ∃ m, R n m := by rw [hEq]; rfl
    exact (hdom n).trans heq.symm

/-- A semidecidable set is the existential projection of its decidable halting-certificate relation. -/
private theorem rePred_to_existentialProjection (S : Set ℕ)
    (hS : REPred (fun n => n ∈ S)) : ExistentialProjection S := by
  classical
  have hPart : Partrec fun n : ℕ =>
      (Part.assert (n ∈ S) fun _ => Part.some ()).map (fun _ => 0) :=
    hS.map (Primrec₂.to_comp (Primrec₂.const (α := ℕ) (β := Unit) (σ := ℕ) 0))
  have hNat : Nat.Partrec fun n : ℕ =>
      (Part.assert (n ∈ S) fun _ => Part.some ()).map (fun _ => 0) := Partrec.nat_iff.mp hPart
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hNat
  let R : ℕ → ℕ → Prop := fun n t => (Nat.Partrec.Code.evaln t c n).isSome
  have hArgs : Primrec fun p : ℕ × ℕ => ((p.2, c), p.1) := by
    exact Primrec.pair (Primrec.pair Primrec.snd (Primrec.const c)) Primrec.fst
  have hEvaln : Primrec fun p : ℕ × ℕ =>
      Nat.Partrec.Code.evaln p.2 c p.1 := Nat.Partrec.Code.primrec_evaln.comp hArgs
  have hR : DecidableSet {p : ℕ × ℕ | R p.1 p.2} := by
    have hp : PrimrecPred (fun p : ℕ × ℕ => (Nat.Partrec.Code.evaln p.2 c p.1).isSome) :=
      Primrec.option_isSome.comp hEvaln |>.primrecPred
    exact hp.computablePred
  have hSdom : ∀ n, n ∈ S ↔ (Nat.Partrec.Code.eval c n).Dom := by
    intro n
    rw [hc]
    simp [Part.assert]
  refine ⟨R, hR, ?_⟩
  ext n
  constructor
  · intro hn
    have hzero : 0 ∈ Nat.Partrec.Code.eval c n := by
      rw [hc]
      simp [Part.assert, hn]
    obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp hzero
    exact ⟨t, by exact Option.isSome_iff_exists.mpr ⟨0, ht⟩⟩
  · rintro ⟨t, ht⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ht
    have hyEval := Nat.Partrec.Code.evaln_sound hy
    have hdom : (Nat.Partrec.Code.eval c n).Dom := Part.dom_iff_mem.mpr ⟨y, hyEval⟩
    exact (hSdom n).2 hdom

/-- Every decidable set is either empty or the range of a total computable enumerator. -/
theorem decidableSet_to_ce (S : Set ℕ) (hS : DecidableSet S) : ComputablyEnumerable S := by
  classical
  by_cases hEmpty : S = ∅
  · exact Or.inl hEmpty
  · obtain ⟨n₀, hn₀⟩ : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hEmpty
    let f : ℕ → ℕ := fun n => if n ∈ S then n else n₀
    have hf : Computable f := ComputablePred.ite Computable.id (Computable.const n₀) hS
    refine Or.inr ⟨f, hf, ?_⟩
    ext n
    constructor
    · rintro ⟨m, rfl⟩
      by_cases hm : m ∈ S
      · simp [f, hm]
      · simpa [f, hm] using hn₀
    · intro hn
      exact ⟨n, by simp [f, hn]⟩

/-- Decidable exactly when a set and its complement are computably enumerable. -/
@[book_ref "ch05-cor-decidable-iff"]
theorem decidable_iff_ce_and_coce (S : Set ℕ) :
    DecidableSet S ↔ ComputablyEnumerable S ∧ ComputablyEnumerable Sᶜ := by
  constructor
  · intro hS
    have hNot : DecidableSet Sᶜ := by simpa [DecidableSet] using ComputablePred.not hS
    exact ⟨decidableSet_to_ce S hS, decidableSet_to_ce Sᶜ hNot⟩
  · rintro ⟨hS, hNot⟩
    exact ComputablePred.computable_iff_re_compl_re'.2
      ⟨computablyEnumerable_to_re S hS, by
        simpa [DecidableSet] using computablyEnumerable_to_re Sᶜ hNot⟩

/-- A computable preimage of a range-c.e. set is range-c.e., by dovetailing candidate pairs. -/
theorem computablyEnumerable_preimage (S : Set ℕ) (hS : ComputablyEnumerable S)
    (g : ℕ → ℕ) (hg : Computable g) : ComputablyEnumerable (g ⁻¹' S) := by
  classical
  rcases hS with hEmpty | ⟨f, hf, hRange⟩
  · subst S
    exact Or.inl (by ext n; simp)
  · by_cases hPreEmpty : g ⁻¹' Set.range f = ∅
    · exact Or.inl (by simpa [hRange] using hPreEmpty)
    · obtain ⟨n₀, hn₀⟩ := Set.nonempty_iff_ne_empty.mpr hPreEmpty
      let h : ℕ → ℕ := fun k =>
        if g (Nat.unpair k).1 = f (Nat.unpair k).2 then (Nat.unpair k).1 else n₀
      have hunpair : Computable Nat.unpair := Primrec.unpair.to_comp
      have hfirst : Computable (fun k : ℕ => (Nat.unpair k).1) := Computable.fst.comp hunpair
      have hsecond : Computable (fun k : ℕ => (Nat.unpair k).2) := Computable.snd.comp hunpair
      have hvals : Computable (fun k : ℕ => (g (Nat.unpair k).1, f (Nat.unpair k).2)) :=
        Computable.pair (hg.comp hfirst) (hf.comp hsecond)
      have hEq : ComputablePred (fun z : ℕ × ℕ => z.1 = z.2) :=
        (Primrec.eq.comp Primrec.fst Primrec.snd).computablePred
      have htest : ComputablePred (fun k : ℕ => g (Nat.unpair k).1 = f (Nat.unpair k).2) :=
        ComputablePred.preimage hEq (fun k => (g (Nat.unpair k).1, f (Nat.unpair k).2)) hvals
      have hh : Computable h := ComputablePred.ite hfirst (Computable.const n₀) htest
      refine Or.inr ⟨h, hh, ?_⟩
      ext n
      constructor
      · rintro ⟨k, rfl⟩
        change g (h k) ∈ S
        rw [← hRange]
        have hn₀' : g n₀ ∈ Set.range f := by simpa using hn₀
        by_cases heq : g (Nat.unpair k).1 = f (Nat.unpair k).2
        · simp [h, heq]
        · simp [h, heq]
          exact hn₀'
      · intro hn
        change g n ∈ S at hn
        rw [← hRange] at hn
        rcases hn with ⟨j, hj⟩
        refine ⟨Nat.pair n j, ?_⟩
        simp [h, hj, Nat.unpair_pair]

private theorem halving_computable : Computable (fun n : ℕ => n / 2) := by
  have hp : Primrec (fun n : ℕ => n / 2) := by
    exact Primrec₂.comp (f := Nat.div) (g := id) (h := fun _ : ℕ => 2)
      Primrec.nat_div Primrec.id (Primrec.const 2)
  exact hp.to_comp

private theorem even_predicate_computable : ComputablePred (fun n : ℕ => n % 2 = 0) := by
  have hmod : Primrec (fun n : ℕ => n % 2) := by
    exact Primrec₂.comp (f := Nat.mod) (g := id) (h := fun _ : ℕ => 2)
      Primrec.nat_mod Primrec.id (Primrec.const 2)
  exact (Primrec.eq.comp hmod (Primrec.const 0)).computablePred

/-- The union of two range-c.e. sets is range-c.e., by alternating their enumerations. -/
private theorem computablyEnumerable_union (A B : Set ℕ)
    (hA : ComputablyEnumerable A) (hB : ComputablyEnumerable B) : ComputablyEnumerable (A ∪ B) := by
  classical
  rcases hA with hAEmpty | ⟨f, hf, hfr⟩
  · simpa [hAEmpty] using hB
  · rcases hB with hBEmpty | ⟨g, hg, hgr⟩
    · simpa [hBEmpty, ComputablyEnumerable] using Or.inr ⟨f, hf, hfr⟩
    · let h : ℕ → ℕ := fun n => if n % 2 = 0 then f (n / 2) else g (n / 2)
      have hh : Computable h := ComputablePred.ite
        (hf.comp halving_computable) (hg.comp halving_computable) even_predicate_computable
      refine Or.inr ⟨h, hh, ?_⟩
      ext n
      constructor
      · rintro ⟨k, rfl⟩
        by_cases hk : k % 2 = 0
        · left
          rw [← hfr]
          exact ⟨k / 2, by simp [h, hk]⟩
        · right
          rw [← hgr]
          exact ⟨k / 2, by simp [h, hk]⟩
      · intro hn
        rcases hn with hA_n | hB_n
        · rw [← hfr] at hA_n
          rcases hA_n with ⟨k, rfl⟩
          refine ⟨2 * k, ?_⟩
          have hmod : (2 * k) % 2 = 0 := by omega
          have hdiv : (2 * k) / 2 = k := by omega
          simp [h, hmod, hdiv]
        · rw [← hgr] at hB_n
          rcases hB_n with ⟨k, rfl⟩
          refine ⟨2 * k + 1, ?_⟩
          have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * k + 1) / 2 = k := by omega
          simp [h, hdiv]

/-- The intersection of two range-c.e. sets is range-c.e., by dovetailing pairs of outputs. -/
private theorem computablyEnumerable_inter (A B : Set ℕ)
    (hA : ComputablyEnumerable A) (hB : ComputablyEnumerable B) : ComputablyEnumerable (A ∩ B) := by
  classical
  rcases hA with hAEmpty | ⟨f, hf, hfr⟩
  · exact Or.inl (by simp [hAEmpty])
  · rcases hB with hBEmpty | ⟨g, hg, hgr⟩
    · exact Or.inl (by simp [hBEmpty])
    · by_cases hEmpty : A ∩ B = ∅
      · exact Or.inl hEmpty
      · obtain ⟨n₀, hn₀⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
        let h : ℕ → ℕ := fun k =>
          if f (Nat.unpair k).1 = g (Nat.unpair k).2 then f (Nat.unpair k).1 else n₀
        have hunpair : Computable Nat.unpair := Primrec.unpair.to_comp
        have hfirst : Computable (fun k : ℕ => (Nat.unpair k).1) := Computable.fst.comp hunpair
        have hsecond : Computable (fun k : ℕ => (Nat.unpair k).2) := Computable.snd.comp hunpair
        have hvals : Computable (fun k : ℕ => (f (Nat.unpair k).1, g (Nat.unpair k).2)) :=
          Computable.pair (hf.comp hfirst) (hg.comp hsecond)
        have hEq : ComputablePred (fun z : ℕ × ℕ => z.1 = z.2) :=
          (Primrec.eq.comp Primrec.fst Primrec.snd).computablePred
        have htest : ComputablePred (fun k : ℕ => f (Nat.unpair k).1 = g (Nat.unpair k).2) :=
          ComputablePred.preimage hEq (fun k => (f (Nat.unpair k).1, g (Nat.unpair k).2)) hvals
        have hh : Computable h := ComputablePred.ite (hf.comp hfirst) (Computable.const n₀) htest
        refine Or.inr ⟨h, hh, ?_⟩
        ext n
        constructor
        · rintro ⟨k, rfl⟩
          by_cases heq : f (Nat.unpair k).1 = g (Nat.unpair k).2
          · simp only [h, ite_eq_left heq]
            constructor
            · rw [← hfr]; exact ⟨(Nat.unpair k).1, rfl⟩
            · rw [← hgr]; exact ⟨(Nat.unpair k).2, heq.symm⟩
          · simpa [h, heq] using hn₀
        · intro hn
          rcases hn with ⟨hnA, hnB⟩
          rw [← hfr] at hnA
          rw [← hgr] at hnB
          rcases hnA with ⟨i, hi⟩
          rcases hnB with ⟨j, hj⟩
          refine ⟨Nat.pair i j, ?_⟩
          simp [h, hi, hj, Nat.unpair_pair]

/-- Range-c.e. sets are closed under union, intersection, and computable preimages. -/
@[book_ref "ch05-prop-ce-closure"]
theorem computablyEnumerable_closure (A B : Set ℕ)
    (hA : ComputablyEnumerable A) (hB : ComputablyEnumerable B) :
    ComputablyEnumerable (A ∪ B) ∧ ComputablyEnumerable (A ∩ B) ∧
      (∀ f : ℕ → ℕ, Computable f → ComputablyEnumerable (f ⁻¹' A)) := by
  refine ⟨computablyEnumerable_union A B hA hB, computablyEnumerable_inter A B hA hB, ?_⟩
  intro f hf
  exact computablyEnumerable_preimage A hA f hf

/-- Range enumeration, primitive-recursive listing, partial-computable domains, semidecision, and existential projection characterize the same c.e. sets. -/
@[book_ref "ch05-thm-ce-characterizations"]
theorem ce_characterizations (S : Set ℕ) :
    PrimitiveRecursiveEnumerable S ↔
      ComputablyEnumerable S ∧ PartialComputableDomain S ∧ Semidecidable S ∧ ExistentialProjection S := by
  constructor
  · intro hPR
    have hCE := primitiveRecursiveEnumerable_to_computablyEnumerable S hPR
    have hRE := computablyEnumerable_to_re S hCE
    exact ⟨hCE, rePred_to_partialDomain S hRE, rePred_to_semidecidable S hRE,
      rePred_to_existentialProjection S hRE⟩
  · rintro ⟨hCE, _, _, _⟩
    exact rePred_to_primitiveRecursiveEnumerable S (computablyEnumerable_to_re S hCE)

/-- Backwards-compatible dotted alias for `ce_characterizations`. -/
theorem c.e._characterizations (S : Set ℕ) :
    PrimitiveRecursiveEnumerable S ↔
      ComputablyEnumerable S ∧ PartialComputableDomain S ∧ Semidecidable S ∧ ExistentialProjection S :=
  ce_characterizations S

/-- Codes for primitive-recursive definitions, recognized inside Mathlib's partial-recursive code language. -/
def codeIsPR (c : Code) : Bool :=
  Nat.Partrec.Code.recOn (motive := fun _ : Code => Bool) c true true true true
    (fun _ _ a b => a && b) (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun _ _ => false)

theorem primrec_codeIsPR : Primrec codeIsPR := by
  have hAnd : Primrec fun p : Bool × Bool => p.1 && p.2 := Primrec.and
  have hLeft : Primrec (fun p : Code × Code × Code × Bool × Bool => p.2.2.2.1) := by
    exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.id)))
  have hRight : Primrec (fun p : Code × Code × Code × Bool × Bool => p.2.2.2.2) := by
    exact Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.id)))
  have hStep : Primrec (fun p : Code × Code × Code × Bool × Bool => p.2.2.2.1 && p.2.2.2.2) :=
    hAnd.comp (hLeft.pair hRight)
  have hRec : Primrec (fun c : Code =>
      Nat.Partrec.Code.recOn (motive := fun _ : Code => Bool) c true true true true
        (fun _ _ a b => a && b) (fun _ _ a b => a && b) (fun _ _ a b => a && b)
        (fun _ _ => false)) := by
    exact Nat.Partrec.Code.primrec_recOn
      (c := fun c : Code => c) Primrec.id
      (z := fun _ : Code => true) (Primrec.const true)
      (s := fun _ : Code => true) (Primrec.const true)
      (l := fun _ : Code => true) (Primrec.const true)
      (r := fun _ : Code => true) (Primrec.const true)
      (pr := fun _ _ _ a b => a && b) hStep
      (co := fun _ _ _ a b => a && b) hStep
      (pc := fun _ _ _ a b => a && b) hStep
      (rf := fun _ _ _ => false) (Primrec.const false)
  change Primrec (fun c : Code =>
    Nat.Partrec.Code.recOn (motive := fun _ : Code => Bool) c true true true true
      (fun _ _ a b => a && b) (fun _ _ a b => a && b) (fun _ _ a b => a && b)
      (fun _ _ => false))
  exact hRec

def isPRCodeProp (c : Code) : Prop := codeIsPR c = true

instance instDecidableIsPRCode : DecidablePred isPRCodeProp := fun c => by
  unfold isPRCodeProp
  infer_instance

theorem primrecPred_isPRCode : PrimrecPred isPRCodeProp :=
  Primrec.eq.comp primrec_codeIsPR (Primrec.const true)

/-- The primitive-recursive fragment of Mathlib's code language. -/
abbrev PRCode := {c : Code // isPRCodeProp c}

instance instPrimcodablePRCode : Primcodable PRCode :=
  Primcodable.subtype primrecPred_isPRCode

theorem codeEval_dom_of_pr : ∀ c : Code, isPRCodeProp c → ∀ n, (Code.eval c n).Dom := by
  intro c
  induction c with
  | zero =>
      intro _ n
      change (Part.some 0).Dom
      simp
  | succ =>
      intro _ n
      simp [Nat.Partrec.Code.eval]
  | left =>
      intro _ n
      simp [Nat.Partrec.Code.eval]
  | right =>
      intro _ n
      simp [Nat.Partrec.Code.eval]
  | pair c d ihc ihd =>
      intro h n
      have hcd : codeIsPR c = true ∧ codeIsPR d = true := by
        simpa [isPRCodeProp, codeIsPR] using h
      have hc := ihc hcd.1 n
      have hd := ihd hcd.2 n
      change (Part.bind (Code.eval c n) (fun a => Part.map (Nat.pair a) (Code.eval d n))).Dom
      rw [Part.bind_dom]
      refine ⟨hc, ?_⟩
      simpa [Part.map] using hd
  | comp c d ihc ihd =>
      intro h n
      have hcd : codeIsPR c = true ∧ codeIsPR d = true := by
        simpa [isPRCodeProp, codeIsPR] using h
      change (Part.bind (Code.eval d n) (fun x => Code.eval c x)).Dom
      rw [Part.bind_dom]
      exact ⟨ihd hcd.2 n, ihc hcd.1 _⟩
  | prec c d ihc ihd =>
      intro h n
      have hcd : codeIsPR c = true ∧ codeIsPR d = true := by
        simpa [isPRCodeProp, codeIsPR] using h
      let a := n.unpair.1
      have hrec : ∀ k, (Nat.rec (motive := fun _ : ℕ => Part ℕ) (Code.eval c a) (fun y IH => do
          let i ← IH
          Code.eval d (Nat.pair a (Nat.pair y i))) k).Dom := by
        intro k
        induction k with
        | zero => exact ihc hcd.1 a
        | succ k hk =>
            change (Part.bind (Nat.rec (motive := fun _ : ℕ => Part ℕ) (Code.eval c a) (fun y IH => do
              let i ← IH
              Code.eval d (Nat.pair a (Nat.pair y i))) k)
              (fun i => Code.eval d (Nat.pair a (Nat.pair k i)))).Dom
            rw [Part.bind_dom]
            refine ⟨hk, ?_⟩
            exact ihd hcd.2 <| Nat.pair a <| Nat.pair k <|
              (Nat.rec (motive := fun _ : ℕ => Part ℕ) (Code.eval c a) (fun y IH => do
                let i ← IH
                Code.eval d (Nat.pair a (Nat.pair y i))) k).get hk
      change (Nat.rec (motive := fun _ : ℕ => Part ℕ) (Code.eval c a) (fun y IH => do
        let i ← IH
        Code.eval d (Nat.pair a (Nat.pair y i))) n.unpair.2).Dom
      exact hrec n.unpair.2
  | rfind' c ih =>
      intro h n
      simp [isPRCodeProp, codeIsPR] at h

/-- The Gödel number of a primitive-recursive definition. -/
def encodePR (c : PRCode) : ℕ := Encodable.encode c

/-- Decode a Gödel number, rejecting codes containing unbounded minimization. -/
def decodePR (e : ℕ) : Option PRCode := Encodable.decode e

theorem decodePR_encodePR (c : PRCode) : decodePR (encodePR c) = some c := by
  simp [decodePR, encodePR]

/-- The value of a primitive-recursive definition on a natural input. -/
def evalPRCode (c : PRCode) (n : ℕ) : ℕ :=
  (Code.eval c.1 n).get (codeEval_dom_of_pr c.1 c.2 n)

private theorem evalPRCode_spec (c : PRCode) (n : ℕ) :
    Code.eval c.1 n = Part.some (evalPRCode c n) := by
  exact (Part.some_get (codeEval_dom_of_pr c.1 c.2 n)).symm

private theorem evalPRCode_eq_of_codeEval {c : PRCode} {n value : ℕ}
    (h : Code.eval c.1 n = Part.some value) : evalPRCode c n = value := by
  have hs := evalPRCode_spec c n
  rw [h] at hs
  exact Part.some_inj.mp hs.symm

private theorem computable_evalPRCode :
    Computable (fun p : PRCode × ℕ => evalPRCode p.1 p.2) := by
  have hCodeVal : Computable (fun c : PRCode => c.1) := by
    exact (Primrec.subtype_val (hp := primrecPred_isPRCode)).to_comp
  have hVal : Computable (fun p : PRCode × ℕ => p.1.1) := hCodeVal.comp Computable.fst
  have hPart : Partrec (fun p : PRCode × ℕ => Code.eval p.1.1 p.2) :=
    Nat.Partrec.Code.eval_part.comp hVal Computable.snd
  exact hPart.of_eq_tot fun p => Part.get_mem _

/-- The total evaluator for natural codes of primitive-recursive definitions. -/
def evalPR (e n : ℕ) : ℕ :=
  ((decodePR e).map fun c => evalPRCode c n).getD 0

theorem evalPR_computable :
    Computable (fun p : ℕ × ℕ => evalPR p.1 p.2) := by
  have hDecode : Computable (fun p : ℕ × ℕ => decodePR p.1) :=
    Computable.decode.comp Computable.fst
  have hEval₂ : Computable₂ evalPRCode := computable_evalPRCode.to₂
  have hArgs : Computable₂ (fun p : ℕ × ℕ => fun c : PRCode => evalPRCode c p.2) := by
    have h : Computable (fun q : (ℕ × ℕ) × PRCode => evalPRCode q.2 q.1.2) :=
      hEval₂.comp Computable.snd (Computable.snd.comp Computable.fst)
    exact h.to₂
  have hMap : Computable (fun p : ℕ × ℕ =>
      (decodePR p.1).map fun c => evalPRCode c p.2) :=
    Computable.option_map hDecode hArgs
  exact Computable.option_getD hMap (Computable.const 0)

/-- Every Mathlib primitive-recursive function has a valid program code. -/
private theorem exists_PRCode_of_primrec {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ c : PRCode, ∀ n, evalPRCode c n = f n := by
  induction hf with
  | zero =>
      refine ⟨⟨Code.zero, by simp [isPRCodeProp, codeIsPR]⟩, ?_⟩
      intro n
      apply evalPRCode_eq_of_codeEval
      rfl
  | succ =>
      refine ⟨⟨Code.succ, by simp [isPRCodeProp, codeIsPR]⟩, ?_⟩
      intro n
      apply evalPRCode_eq_of_codeEval
      simp [Nat.Partrec.Code.eval]
  | left =>
      refine ⟨⟨Code.left, by simp [isPRCodeProp, codeIsPR]⟩, ?_⟩
      intro n
      apply evalPRCode_eq_of_codeEval
      simp [Nat.Partrec.Code.eval]
  | right =>
      refine ⟨⟨Code.right, by simp [isPRCodeProp, codeIsPR]⟩, ?_⟩
      intro n
      apply evalPRCode_eq_of_codeEval
      simp [Nat.Partrec.Code.eval]
  | pair f g hf hg =>
      rcases hf with ⟨cf, hcf⟩
      rcases hg with ⟨cg, hcg⟩
      let c : PRCode := ⟨Code.pair cf.1 cg.1, by
        change (codeIsPR cf.1 && codeIsPR cg.1) = true
        have hcf' : codeIsPR cf.1 = true := cf.2
        have hcg' : codeIsPR cg.1 = true := cg.2
        simp [hcf', hcg']⟩
      refine ⟨c, ?_⟩
      intro n
      apply evalPRCode_eq_of_codeEval
      have hcfEval := evalPRCode_spec cf
      have hcgEval := evalPRCode_spec cg
      apply Part.ext
      intro value
      simp [Nat.Partrec.Code.eval, c, hcfEval, hcgEval, hcf, hcg, Seq.seq, Part.bind, Part.assert, eq_comm]
  | comp f g hf hg =>
      rcases hf with ⟨cf, hcf⟩
      rcases hg with ⟨cg, hcg⟩
      let c : PRCode := ⟨Code.comp cf.1 cg.1, by
        change (codeIsPR cf.1 && codeIsPR cg.1) = true
        have hcf' : codeIsPR cf.1 = true := cf.2
        have hcg' : codeIsPR cg.1 = true := cg.2
        simp [hcf', hcg']⟩
      refine ⟨c, ?_⟩
      intro n
      apply evalPRCode_eq_of_codeEval
      have hcfEval := evalPRCode_spec cf
      have hcgEval := evalPRCode_spec cg
      apply Part.ext
      intro value
      change value ∈ Part.bind (Code.eval cg.1 n) (fun x => Code.eval cf.1 x) ↔ _
      rw [hcgEval n, Part.mem_bind_iff]
      simp [hcfEval, hcf, hcg, Part.mem_some_iff]
  | prec f g hf hg =>
      rcases hf with ⟨cf, hcf⟩
      rcases hg with ⟨cg, hcg⟩
      let c : PRCode := ⟨Code.prec cf.1 cg.1, by
        change (codeIsPR cf.1 && codeIsPR cg.1) = true
        have hcf' : codeIsPR cf.1 = true := cf.2
        have hcg' : codeIsPR cg.1 = true := cg.2
        simp [hcf', hcg']⟩
      refine ⟨c, ?_⟩
      intro n
      apply evalPRCode_eq_of_codeEval
      have hcfEval := evalPRCode_spec cf
      have hcgEval := evalPRCode_spec cg
      have hrec : ∀ a k : ℕ,
          Nat.rec (motive := fun _ : ℕ => Part ℕ) (Part.some (evalPRCode cf a))
            (fun y IH => do
              let i ← IH
              Part.some (evalPRCode cg (Nat.pair a (Nat.pair y i)))) k =
          Part.some (Nat.rec (motive := fun _ : ℕ => ℕ) (evalPRCode cf a)
            (fun y ih => evalPRCode cg (Nat.pair a (Nat.pair y ih))) k) := by
        intro a k
        induction k with
        | zero => rfl
        | succ k ih =>
            change Part.bind _ _ = _
            rw [ih, Part.bind_some]
      have hEvalCode :
          Code.eval (Code.prec cf.1 cg.1) n =
            Part.some (Nat.unpaired (fun a k =>
              Nat.rec (motive := fun _ : ℕ => ℕ) (evalPRCode cf a)
                (fun y ih => evalPRCode cg (Nat.pair a (Nat.pair y ih))) k) n) := by
        simp only [Nat.Partrec.Code.eval, Nat.unpaired, hcfEval, hcgEval]
        exact hrec n.unpair.1 n.unpair.2
      simpa [c, hcf, hcg] using hEvalCode

/-- The universal evaluator for primitive-recursive definitions is computable but not primitive recursive. -/
@[book_ref "ch05-thm-eval"]
theorem eval_not_primitive_recursive :
    Computable₂ evalPR ∧ ¬ Nat.Primrec (Nat.unpaired evalPR) := by
  refine ⟨evalPR_computable.to₂, ?_⟩
  intro heval
  let diagonal (n : ℕ) : ℕ := evalPR n n + 1
  have hDiagonal : Nat.Primrec diagonal := by
    have hPair : Nat.Primrec (fun n : ℕ => Nat.pair n n) :=
      Nat.Primrec.id.pair Nat.Primrec.id
    have hEvalDiagonal : Nat.Primrec (fun n : ℕ => Nat.unpaired evalPR (Nat.pair n n)) :=
      heval.comp hPair
    have hSucc : Nat.Primrec (fun n : ℕ => Nat.succ (Nat.unpaired evalPR (Nat.pair n n))) :=
      Nat.Primrec.succ.comp hEvalDiagonal
    exact hSucc.of_eq fun n => by simp [diagonal, Nat.unpaired, Nat.unpair_pair]
  obtain ⟨c, hc⟩ := exists_PRCode_of_primrec hDiagonal
  have hCode : ∀ n, evalPR (encodePR c) n = diagonal n := by
    intro n
    simp [evalPR, decodePR_encodePR, hc n]
  have hContradiction := hCode (encodePR c)
  simp [diagonal] at hContradiction

/-- Membership in a fixed finite subset of `ℕ` is computable. -/
private theorem finiteSet_decidable (S : Set ℕ) (hS : S.Finite) : DecidableSet S := by
  classical
  let F := hS.toFinset
  have hF : ∀ n, n ∈ S ↔ n ∈ F := by simp [F]
  have hmem : ComputablePred (fun n : ℕ => n ∈ F) := by
    induction F using Finset.induction_on with
    | empty =>
        apply ComputablePred.computable_iff.mpr
        refine ⟨fun _ => false, Computable.const false, ?_⟩
        funext n
        simp
    | @insert a F ha ih =>
        have heq : ComputablePred (fun n : ℕ => n = a) := by
          have hp : PrimrecPred (fun n : ℕ => n = a) := Primrec.eq.comp Primrec.id (Primrec.const a)
          exact hp.computablePred
        exact (ComputablePred.or heq ih).of_eq fun n => by simp [Finset.mem_insert, eq_comm]
  exact hmem.of_eq fun n => (hF n).symm

/-- Decidable sets are closed under complement, the Boolean operations, computable preimages, and finite modifications. -/
@[book_ref "ch05-prop-decidable-closure"]
theorem decidableSet_closure (A B : Set ℕ) (hA : DecidableSet A) (hB : DecidableSet B) :
    DecidableSet Aᶜ ∧ DecidableSet (A ∪ B) ∧ DecidableSet (A ∩ B) ∧
      DecidableSet (A ∆ B) ∧
      (∀ f : ℕ → ℕ, Computable f → DecidableSet (f ⁻¹' A)) ∧
      (∀ S : Set ℕ, S.Finite → DecidableSet S ∧ DecidableSet Sᶜ) := by
  classical
  have hNot : DecidableSet Aᶜ := by
    simpa [DecidableSet] using ComputablePred.not hA
  have hUnion : DecidableSet (A ∪ B) := by
    simpa [DecidableSet] using ComputablePred.or hA hB
  have hInter : DecidableSet (A ∩ B) := by
    simpa [DecidableSet] using ComputablePred.and hA hB
  have hSym : DecidableSet (A ∆ B) := by
    have h₁ : DecidableSet (A \ B) := by
      simpa [DecidableSet] using ComputablePred.and hA (ComputablePred.not hB)
    have h₂ : DecidableSet (B \ A) := by
      simpa [DecidableSet] using ComputablePred.and hB (ComputablePred.not hA)
    have hOr : DecidableSet ((A \ B) ∪ (B \ A)) := by
      simpa [DecidableSet] using ComputablePred.or h₁ h₂
    simpa [Set.symmDiff_def] using hOr
  refine ⟨hNot, hUnion, hInter, hSym, ?_, ?_⟩
  · intro f hf
    simpa [DecidableSet] using ComputablePred.preimage hA f hf
  · intro S hS
    have hfinite := finiteSet_decidable S hS
    exact ⟨hfinite, by simpa [DecidableSet] using ComputablePred.not hfinite⟩

/-- The halting predicate for a code and its natural-number input. -/
def HaltsOnPair (p : Code × ℕ) : Prop := (Nat.Partrec.Code.eval p.1 p.2).Dom

/-- The diagonal halting predicate. -/
def DiagonalHalts (c : Code) : Prop := (Nat.Partrec.Code.eval c (Encodable.encode c)).Dom

/-- Both the ordinary and diagonal halting predicates are semidecidable. -/
@[book_ref "ch05-thm-halting-ce"]
theorem haltingSet_semidecidable : REPred HaltsOnPair ∧ REPred DiagonalHalts := by
  have hp : Partrec (fun p : Code × ℕ => Nat.Partrec.Code.eval p.1 p.2) := by
    simpa [Partrec₂] using Nat.Partrec.Code.eval_part
  have hd : Partrec (fun c : Code => Nat.Partrec.Code.eval c (Encodable.encode c)) :=
    Partrec₂.comp Nat.Partrec.Code.eval_part Computable.id Computable.encode
  exact ⟨hp.dom_re, hd.dom_re⟩

/-- The full and diagonal halting sets in the program-code representation. -/
def HaltingSet : Set (Code × ℕ) := {p | HaltsOnPair p}
def DiagonalHaltingSet : Set Code := {c | DiagonalHalts c}

/-- Neither the full nor the diagonal halting set is decidable. -/
@[book_ref "ch05-thm-halting-undecidable"]
theorem halting_not_decidable :
    ¬ DecidableSet HaltingSet ∧ ¬ DecidableSet DiagonalHaltingSet := by
  constructor
  · intro hH
    have hSlice := ComputablePred.preimage hH (fun c : Code => (c, 0))
      (Computable.pair Computable.id (Computable.const 0))
    have hFixed : ComputablePred (fun c : Code => (Nat.Partrec.Code.eval c 0).Dom) := by
      simpa [DecidableSet, HaltingSet, HaltsOnPair] using hSlice
    exact ComputablePred.halting_problem 0 hFixed
  · intro hK
    let d : Code → Code := fun c => Nat.Partrec.Code.comp c (Nat.Partrec.Code.const 0)
    have hcodeComp : Computable₂ Nat.Partrec.Code.comp :=
      Primrec₂.to_comp Nat.Partrec.Code.primrec₂_comp
    have hconst : Computable (fun _ : Code => Nat.Partrec.Code.const 0) := Computable.const _
    have hd : Computable d := hcodeComp.comp Computable.id hconst
    have hpre : ComputablePred (fun c : Code => DiagonalHalts (d c)) :=
      ComputablePred.preimage hK d hd
    have heval : ∀ c : Code,
        Nat.Partrec.Code.eval (d c) (Encodable.encode (d c)) =
          Nat.Partrec.Code.eval c 0 := by
      intro c
      simp only [d, Nat.Partrec.Code.eval, Nat.Partrec.Code.eval_const]
      change (Part.some 0).bind (fun n => Nat.Partrec.Code.eval c n) =
        Nat.Partrec.Code.eval c 0
      rw [Part.bind_some]
    have hFixed : ComputablePred (fun c : Code => (Nat.Partrec.Code.eval c 0).Dom) :=
      hpre.of_eq fun c => by simp [DiagonalHalts, heval c]
    exact ComputablePred.halting_problem 0 hFixed

/-- The no-universal-relation diagonal argument. -/
@[book_ref "ch05-cor-no-universal"]
theorem no_universal_computable_relation :
    ¬ ∃ R : ℕ → ℕ → Prop, ComputablePred (fun p : ℕ × ℕ => R p.1 p.2) ∧
      ∀ S : ℕ → Prop, ComputablePred S → ∃ e, ∀ n, S n ↔ R e n := by
  intro h
  rcases h with ⟨R, hR, hIndex⟩
  let diagonal : ℕ → Prop := fun n => ¬ R n n
  have hMap : Computable (fun n : ℕ => (n, n)) :=
    Primrec.to_comp (Primrec.pair Primrec.id Primrec.id)
  have hDiag : ComputablePred diagonal :=
    ComputablePred.preimage (ComputablePred.not hR) (fun n => (n, n)) hMap
  obtain ⟨e, he⟩ := hIndex diagonal hDiag
  have hee := he e
  simp [diagonal] at hee

/-- The s-m-n specialization theorem for one fixed parameter and one remaining encoded input. -/
@[book_ref "ch05-thm-smn"]
theorem smn_parameterization :
    ∃ s : Code → ℕ → Code, Computable₂ s ∧
      ∀ c a x, Nat.Partrec.Code.eval (s c a) x =
        Nat.Partrec.Code.eval c (Nat.pair a x) := Nat.Partrec.Code.smn

/-- A code for two-argument addition in the standard paired-input convention. -/
noncomputable def additionProgram : Code :=
  Classical.choose <| (Nat.Partrec.Code.exists_code).mp (Nat.Partrec.of_primrec Nat.Primrec.add)

private theorem additionProgram_spec (a x : ℕ) :
    Nat.Partrec.Code.eval additionProgram (Nat.pair a x) = Part.some (a + x) := by
  have hcode := Classical.choose_spec <|
    (Nat.Partrec.Code.exists_code).mp (Nat.Partrec.of_primrec Nat.Primrec.add)
  unfold additionProgram
  rw [hcode]
  simp [Nat.unpaired, Nat.unpair_pair]

/-- Specializing the addition program at `5` by code transformation computes `x ↦ 5 + x`. -/
@[book_ref "ch05-ex-smn-concrete"]
theorem smn_specializes_addition :
    Computable₂ Nat.Partrec.Code.curry ∧
      ∀ x, Nat.Partrec.Code.eval (Nat.Partrec.Code.curry additionProgram 5) x = Part.some (5 + x) := by
  refine ⟨Primrec₂.to_comp Nat.Partrec.Code.primrec₂_curry, fun x => ?_⟩
  rw [Nat.Partrec.Code.eval_curry]
  exact additionProgram_spec 5 x

/-- Every partial recursive function is a coded universal evaluation; `eval_eq_rfindOpt` is its Kleene-style least-stage normal form, with bounded simulation primitive recursive. -/
@[book_ref "ch05-thm-normal-form"]
theorem kleene_normal_form (f : ℕ →. ℕ) (hf : Nat.Partrec f) :
    ∃ c : Code, f = Nat.Partrec.Code.eval c ∧
      Primrec (fun a : (ℕ × Code) × ℕ =>
        Nat.Partrec.Code.evaln a.1.1 a.1.2 a.2) ∧
      ∀ x, Nat.Partrec.Code.eval c x =
        Nat.rfindOpt (fun s => Nat.Partrec.Code.evaln s c x) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
  exact ⟨c, hc.symm, Nat.Partrec.Code.primrec_evaln, Nat.Partrec.Code.eval_eq_rfindOpt c⟩

/-- The primitive-recursive functions of arity `k`, represented on `k`-tuples.
`Nat.Primrec'` is Mathlib's arity-aware inductive class with zero, successor, projections, composition, and primitive recursion. -/
@[book_ref "ch05-def-primrec"]
def PrimitiveRecursive (k : ℕ) (f : List.Vector ℕ k → ℕ) : Prop := Nat.Primrec' f

/-- Addition and multiplication are primitive recursive, via Mathlib's arity-aware constructors. -/
@[book_ref "ch05-ex-arith"]
theorem addition_and_multiplication_primitiveRecursive :
    PrimitiveRecursive 2 (fun v => v.head + v.tail.head) ∧
    PrimitiveRecursive 2 (fun v => v.head * v.tail.head) := by
  exact ⟨Nat.Primrec'.add, Nat.Primrec'.mul⟩

/-- The factorial recursion is primitive recursion with base value `1` and step `y * (n + 1)`. -/
@[book_ref "ch05-ex-factorial"]
theorem factorial_primitiveRecursive :
    PrimitiveRecursive 1 (fun v : List.Vector ℕ 1 => Nat.factorial v.head) := by
  let step : List.Vector ℕ 3 → ℕ := fun v => v.tail.head * v.head.succ
  have hstep : Nat.Primrec' step := by
    exact Nat.Primrec'.mul.comp₂ _ (Nat.Primrec'.tail Nat.Primrec'.head)
      (Nat.Primrec'.succ.comp₁ _ Nat.Primrec'.head)
  have hrec : Nat.Primrec' (fun v : List.Vector ℕ 1 =>
      v.head.rec 1 (fun n ih => ih * (n + 1))) :=
    Nat.Primrec'.prec' Nat.Primrec'.head (Nat.Primrec'.const 1) hstep
  exact hrec.of_eq fun v => by
    induction v.head with
    | zero => rfl
    | succ n ih => simp [Nat.factorial_succ, ih, Nat.mul_comm]

def squareSearchPredicate (n : ℕ) : ℕ →. Bool :=
  fun y => Part.some (decide (y * y + y = n))

/-- The sequential search for the least `y` solving `y² + y = n`. -/
def squareRootLikeSearch (n : ℕ) : Part ℕ :=
  Nat.rfind (squareSearchPredicate n)

/-- The hand-run searches halt at `2` for `6` and `3` for `12`, and diverge on `4`. -/
@[book_ref "ch05-ex-total-partial"]
theorem squareSearch_examples :
    squareRootLikeSearch 6 = Part.some 2 ∧
    squareRootLikeSearch 12 = Part.some 3 ∧
    squareRootLikeSearch 4 = Part.none := by
  constructor
  · apply Part.eq_some_iff.2
    change 2 ∈ Nat.rfind (squareSearchPredicate 6)
    rw [Nat.mem_rfind]
    constructor
    · simp [squareSearchPredicate]
    · intro y hy
      interval_cases y <;> norm_num [squareSearchPredicate]
  constructor
  · apply Part.eq_some_iff.2
    change 3 ∈ Nat.rfind (squareSearchPredicate 12)
    rw [Nat.mem_rfind]
    constructor
    · simp [squareSearchPredicate]
    · intro y hy
      interval_cases y <;> norm_num [squareSearchPredicate]
  · apply Part.eq_none_iff.mpr
    intro y hy
    rw [squareRootLikeSearch] at hy
    have heq := (Nat.mem_rfind.mp hy).1
    have heq' : y * y + y = 4 := by simpa [squareSearchPredicate] using heq
    by_cases hsmall : y < 2
    · interval_cases y <;> norm_num at heq'
    · have hsq : 2 * 2 ≤ y * y := Nat.mul_le_mul (by omega) (by omega)
      omega

def subtractionSearchPredicate (x y : ℕ) : ℕ →. Bool :=
  fun z => Part.some (decide (y + z = x))

/-- Unbounded search for the least `z` with `y + z = x` is partial subtraction. -/
def partialSubtraction (x y : ℕ) : Part ℕ :=
  Nat.rfind (subtractionSearchPredicate x y)

/-- Unbounded search yields `5 - 2 = 3` and diverges when the subtrahend exceeds the minuend. -/
@[book_ref "ch05-ex-partial-subtraction"]
theorem partialSubtraction_examples :
    partialSubtraction 5 2 = Part.some 3 ∧ partialSubtraction 2 5 = Part.none := by
  constructor
  · apply Part.eq_some_iff.2
    change 3 ∈ Nat.rfind (subtractionSearchPredicate 5 2)
    rw [Nat.mem_rfind]
    constructor
    · simp [subtractionSearchPredicate]
    · intro z hz
      interval_cases z <;> norm_num [subtractionSearchPredicate]
  · apply Part.eq_none_iff.mpr
    intro z hz
    rw [partialSubtraction] at hz
    have heq := (Nat.mem_rfind.mp hz).1
    have heq' : 5 + z = 2 := by simpa [subtractionSearchPredicate] using heq
    omega

/-- A bounded search returns the least witness below `b a`, or returns `b a` when none exists.
The reverse index turns the least witness into a bounded maximum; its default value also correctly represents failure. -/
@[book_ref "ch05-def-bounded-search"]
def boundedSearch {α : Type*} (b : α → ℕ) (R : α → ℕ → Prop) [DecidableRel R] (a : α) : ℕ :=
  b a - Nat.findGreatest (fun j => R a (b a - j)) (b a)

/-- A bounded search returns a value below its bound exactly when a witness exists. -/
theorem boundedSearch_lt_iff {α : Type*} (b : α → ℕ) (R : α → ℕ → Prop)
    [DecidableRel R] (a : α) :
    boundedSearch b R a < b a ↔ ∃ i < b a, R a i := by
  classical
  let B := b a
  let Q : ℕ → Prop := fun j => R a (B - j)
  change B - Nat.findGreatest Q B < B ↔ ∃ i < B, R a i
  constructor
  · intro h
    have hmpos : 0 < Nat.findGreatest Q B := by omega
    have hQ := Nat.findGreatest_of_ne_zero (P := Q) (n := B) (m := Nat.findGreatest Q B)
      rfl (by omega)
    exact ⟨B - Nat.findGreatest Q B, by omega, by simpa [Q] using hQ⟩
  · rintro ⟨i, hi, hRi⟩
    have hji : 0 < B - i := by omega
    have hjiB : B - i ≤ B := Nat.sub_le _ _
    have hQi : Q (B - i) := by
      dsimp [Q]
      have hEq : B - (B - i) = i := by omega
      simpa [hEq] using hRi
    have hmpos : 0 < Nat.findGreatest Q B :=
      Nat.findGreatest_pos.mpr ⟨B - i, hji, hjiB, hQi⟩
    omega

/-- The bounded search result satisfies the relation and is its least witness, when one exists. -/
theorem boundedSearch_minimal {α : Type*} (b : α → ℕ) (R : α → ℕ → Prop)
    [DecidableRel R] (a : α) (h : boundedSearch b R a < b a) :
    R a (boundedSearch b R a) ∧ ∀ j < boundedSearch b R a, ¬ R a j := by
  classical
  let B := b a
  let Q : ℕ → Prop := fun j => R a (B - j)
  have hsmall : B - Nat.findGreatest Q B < B := by simpa [boundedSearch, B, Q] using h
  have hmpos : 0 < Nat.findGreatest Q B := by omega
  have hQ : Q (Nat.findGreatest Q B) :=
    Nat.findGreatest_of_ne_zero (P := Q) (n := B) (m := Nat.findGreatest Q B) rfl (by omega)
  constructor
  · simpa [boundedSearch, B, Q] using hQ
  · intro j hj hRj
    change j < B - Nat.findGreatest Q B at hj
    have hji : Nat.findGreatest Q B < B - j := by omega
    have hjiB : B - j ≤ B := Nat.sub_le _ _
    have hQji : Q (B - j) := by
      dsimp [Q]
      have hEq : B - (B - j) = j := by omega
      simpa [hEq] using hRj
    exact (Nat.findGreatest_is_greatest (P := Q) hji hjiB) hQji

/-- Bounded search over a primitive-recursive relation with a primitive-recursive bound is primitive recursive. -/
@[book_ref "ch05-thm-bounded-search"]
theorem boundedSearch_primitiveRecursive {α : Type*} [Primcodable α]
    (b : α → ℕ) (R : α → ℕ → Prop) [DecidableRel R]
    (hb : Primrec b) (hR : PrimrecRel R) :
    Primrec (boundedSearch b R) ∧
      ∀ a, (boundedSearch b R a < b a ↔ ∃ i < b a, R a i) ∧
        (boundedSearch b R a < b a →
          R a (boundedSearch b R a) ∧ ∀ j < boundedSearch b R a, ¬ R a j) := by
  classical
  let Q : α → ℕ → Prop := fun a j => R a (b a - j)
  have hB : Primrec (fun z : α × ℕ => b z.1 - z.2) := by
    exact Primrec₂.comp (f := Nat.sub) (g := fun z : α × ℕ => b z.1)
      (h := Prod.snd) Primrec.nat_sub (hb.comp Primrec.fst) Primrec.snd
  have hQ : PrimrecRel Q := hR.comp Primrec.fst hB
  have hmax : Primrec fun a => Nat.findGreatest (Q a) (b a) :=
    Primrec.nat_findGreatest hb hQ
  have hsearch : Primrec (boundedSearch b R) := by
    exact Primrec₂.comp (f := Nat.sub) (g := b) (h := fun a => Nat.findGreatest (Q a) (b a))
      Primrec.nat_sub hb hmax
  refine ⟨hsearch, fun a => ?_⟩
  exact ⟨boundedSearch_lt_iff b R a, fun hh => boundedSearch_minimal b R a hh⟩

/-- A computable reduction may go from a decidable set to an undecidable one. -/
@[book_ref "ch05-ex-reduction-direction"]
theorem reduction_direction_examples :
    ManyOneReducibleChapter EvenNaturals OddNaturals ∧
      ManyOneReducible (fun _ : ℕ => False) DiagonalHalts := by
  constructor
  · refine ⟨Nat.succ, Computable.succ, ?_⟩
    intro n
    simp [EvenNaturals, OddNaturals]
    omega
  · refine ⟨fun _ : ℕ => nowhereDefinedCode, Computable.const _, ?_⟩
    intro n
    simp [DiagonalHalts, nowhereDefinedCode_spec]

/-- Reflexivity, composition, decidability transfer, and c.e. preimages for many-one reductions. -/
@[book_ref "ch05-prop-reduction"]
theorem manyOne_reducibility_properties (A B C : Set ℕ) :
    ManyOneReducibleChapter A A ∧
      (ManyOneReducibleChapter A B → ManyOneReducibleChapter B C → ManyOneReducibleChapter A C) ∧
      (ManyOneReducibleChapter A B → DecidableSet B → DecidableSet A) ∧
      (ManyOneReducibleChapter A B → ¬ DecidableSet A → ¬ DecidableSet B) ∧
      (ManyOneReducibleChapter A B → ComputablyEnumerable B → ComputablyEnumerable A) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact manyOneReducible_refl (fun n => n ∈ A)
  · intro hAB hBC
    exact ManyOneReducible.trans hAB hBC
  · intro hAB hB
    exact ComputablePred.computable_of_manyOneReducible hAB hB
  · intro hAB hA hB
    apply hA
    exact ComputablePred.computable_of_manyOneReducible hAB hB
  · intro hAB hB
    rcases hAB with ⟨f, hf, hiff⟩
    have hPre := computablyEnumerable_preimage B hB f hf
    have hEq : A = f ⁻¹' B := Set.ext fun n => hiff n
    simpa [hEq] using hPre

/-- Programs that halt on the fixed input zero. -/
def HaltsAtZero (c : Code) : Prop := (Nat.Partrec.Code.eval c 0).Dom

/-- The full halting problem many-one reduces to halting on input zero via input hard-coding. -/
@[book_ref "ch05-ex-reduction-zero"]
theorem halting_reduces_fixed_input : ManyOneReducible HaltsOnPair HaltsAtZero := by
  let red : Code × ℕ → Code := fun p => Nat.Partrec.Code.comp p.1 (Nat.Partrec.Code.const p.2)
  have hconst : Computable (fun p : Code × ℕ => Nat.Partrec.Code.const p.2) :=
    (Primrec.to_comp Nat.Partrec.Code.primrec_const).comp Computable.snd
  have hred : Computable red :=
    (Primrec₂.to_comp Nat.Partrec.Code.primrec₂_comp).comp Computable.fst hconst
  refine ⟨red, hred, ?_⟩
  intro p
  have heval : Nat.Partrec.Code.eval (red p) 0 = Nat.Partrec.Code.eval p.1 p.2 := by
    simp only [red, Nat.Partrec.Code.eval, Nat.Partrec.Code.eval_const]
    change (Part.some p.2).bind (fun x => Nat.Partrec.Code.eval p.1 x) =
      Nat.Partrec.Code.eval p.1 p.2
    rw [Part.bind_some]
  simpa [HaltsOnPair, HaltsAtZero] using (congrArg Part.Dom heval).symm

private theorem computablyEnumerable_has_program (A : Set ℕ) (hA : ComputablyEnumerable A) :
    ∃ c : Code, ∀ n, (Nat.Partrec.Code.eval c n).Dom ↔ n ∈ A := by
  have hRE := computablyEnumerable_to_re A hA
  have hPart : Partrec fun n : ℕ =>
      (Part.assert (n ∈ A) fun _ => Part.some ()).map (fun _ => 0) :=
    hRE.map (Primrec₂.to_comp (Primrec₂.const (α := ℕ) (β := Unit) (σ := ℕ) 0))
  have hNat : Nat.Partrec fun n : ℕ =>
      (Part.assert (n ∈ A) fun _ => Part.some ()).map (fun _ => 0) := Partrec.nat_iff.mp hPart
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hNat
  refine ⟨c, fun n => ?_⟩
  rw [hc]
  simp [Part.assert]

private theorem computablyEnumerable_reduces_halting (A : Set ℕ) (hA : ComputablyEnumerable A) :
    ManyOneReducible (fun n => n ∈ A) HaltsOnPair := by
  obtain ⟨c, hc⟩ := computablyEnumerable_has_program A hA
  refine ⟨fun n => (c, n), Computable.pair (Computable.const c) Computable.id, ?_⟩
  intro n
  exact (hc n).symm

private theorem halting_reduces_diagonal : ManyOneReducible HaltsOnPair DiagonalHalts := by
  let d : Code × ℕ → Code := fun p => Nat.Partrec.Code.comp p.1 (Nat.Partrec.Code.const p.2)
  have hconst : Computable (fun p : Code × ℕ => Nat.Partrec.Code.const p.2) :=
    (Primrec.to_comp Nat.Partrec.Code.primrec_const).comp Computable.snd
  have hd : Computable d :=
    (Primrec₂.to_comp Nat.Partrec.Code.primrec₂_comp).comp Computable.fst hconst
  refine ⟨d, hd, ?_⟩
  intro p
  have heval : Nat.Partrec.Code.eval (d p) (Encodable.encode (d p)) =
      Nat.Partrec.Code.eval p.1 p.2 := by
    simp only [d, Nat.Partrec.Code.eval, Nat.Partrec.Code.eval_const]
    change (Part.some p.2).bind (fun x => Nat.Partrec.Code.eval p.1 x) =
      Nat.Partrec.Code.eval p.1 p.2
    rw [Part.bind_some]
  simpa [HaltsOnPair, DiagonalHalts] using (congrArg Part.Dom heval).symm

/-- The halting relation, diagonal halting set, and fixed-input halting set are c.e.-complete. -/
@[book_ref "ch05-thm-halting-complete"]
theorem halting_sets_are_complete :
    (REPred HaltsOnPair ∧ ∀ A : Set ℕ, ComputablyEnumerable A →
      ManyOneReducible (fun n => n ∈ A) HaltsOnPair) ∧
    (REPred DiagonalHalts ∧ ∀ A : Set ℕ, ComputablyEnumerable A →
      ManyOneReducible (fun n => n ∈ A) DiagonalHalts) ∧
    (REPred HaltsAtZero ∧ ∀ A : Set ℕ, ComputablyEnumerable A →
      ManyOneReducible (fun n => n ∈ A) HaltsAtZero) := by
  have hHre := haltingSet_semidecidable.1
  have hKre := haltingSet_semidecidable.2
  have hSre := ComputablePred.halting_problem_re 0
  refine ⟨⟨hHre, ?_⟩, ⟨hKre, ?_⟩, ⟨hSre, ?_⟩⟩
  · intro A hA
    exact computablyEnumerable_reduces_halting A hA
  · intro A hA
    exact ManyOneReducible.trans (computablyEnumerable_reduces_halting A hA) halting_reduces_diagonal
  · intro A hA
    exact ManyOneReducible.trans (computablyEnumerable_reduces_halting A hA) halting_reduces_fixed_input

/-- A finite-state machine with blank symbol `0` and partial transition table. The actions `0,…,m-1` write a symbol, `m` moves left, and `m+1` moves right. -/
@[book_ref "ch05-def-turing-machine"]
structure TuringMachine where
  stateCount : ℕ
  symbolCount : ℕ
  states_nonempty : 0 < stateCount
  symbols_nonempty : 0 < symbolCount
  instruction : Fin stateCount → Fin symbolCount → Option (Fin (symbolCount + 2) × Fin stateCount)

/-- A configuration stores the state, scanned symbol, and nearest-first finite tape stacks. -/
structure Configuration (M : TuringMachine) where
  state : Fin M.stateCount
  left : List (Fin M.symbolCount)
  head : Fin M.symbolCount
  right : List (Fin M.symbolCount)
  deriving DecidableEq, Repr

private def configurationEquiv (M : TuringMachine) :
    Configuration M ≃
      (Fin M.stateCount ×
        (List (Fin M.symbolCount) × (Fin M.symbolCount × List (Fin M.symbolCount))) ) where
  toFun c := (c.state, (c.left, (c.head, c.right)))
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨state, left, head, right⟩; rfl

private instance configurationPrimcodable (M : TuringMachine) :
    Primcodable (Configuration M) :=
  Primcodable.ofEquiv _ (configurationEquiv M)

def blankSymbol (M : TuringMachine) : Fin M.symbolCount := ⟨0, M.symbols_nonempty⟩

/-- One transition, with empty tape tails read as blank cells. -/
def tmStep (M : TuringMachine) (c : Configuration M) : Option (Configuration M) :=
  match M.instruction c.state c.head with
  | none => none
  | some (action, nextState) =>
      if hwrite : action.val < M.symbolCount then
        some ⟨nextState, c.left, ⟨action.val, hwrite⟩, c.right⟩
      else if _hleft : action.val = M.symbolCount then
        some ⟨nextState, c.left.tail, c.left.headD (blankSymbol M), c.head :: c.right⟩
      else
        some ⟨nextState, c.head :: c.left, c.right.headD (blankSymbol M), c.right.tail⟩

private def tm0Stmt (M : TuringMachine) (action : Fin (M.symbolCount + 2)) :
    Turing.TM0.Stmt (Fin M.symbolCount) :=
  if hwrite : action.val < M.symbolCount then
    Turing.TM0.Stmt.write ⟨action.val, hwrite⟩
  else if hleft : action.val = M.symbolCount then
    Turing.TM0.Stmt.move Turing.Dir.left
  else
    Turing.TM0.Stmt.move Turing.Dir.right

private def tm0Machine (M : TuringMachine) [Inhabited (Fin M.stateCount)] :
    Turing.TM0.Machine (Fin M.symbolCount) (Fin M.stateCount) :=
  fun q a => (M.instruction q a).map fun (action, q') => (q', tm0Stmt M action)

private def toTM0Configuration (M : TuringMachine) [Inhabited (Fin M.symbolCount)]
    (c : Configuration M) : Turing.TM0.Cfg (Fin M.symbolCount) (Fin M.stateCount) :=
  ⟨c.state, Turing.Tape.mk₂ c.left (c.head :: c.right)⟩

private theorem tmStep_toTM0 (M : TuringMachine) (c : Configuration M)
    [Inhabited (Fin M.stateCount)] :
    letI : Inhabited (Fin M.symbolCount) := ⟨blankSymbol M⟩
    (tmStep M c).map (toTM0Configuration M) =
      Turing.TM0.step (tm0Machine M) (toTM0Configuration M c) := by
  letI : Inhabited (Fin M.symbolCount) := ⟨blankSymbol M⟩
  have hhead (l : List (Fin M.symbolCount)) :
      l.head?.getD (blankSymbol M) = l.headI := by
    cases l <;> rfl
  cases h : M.instruction c.state c.head with
  | none =>
    simp [tmStep, tm0Machine, toTM0Configuration, Turing.TM0.step, Turing.Tape.mk₂,
      Turing.Tape.mk', h]
  | some result =>
    rcases result with ⟨action, nextState⟩
    by_cases hwrite : action.val < M.symbolCount
    · simp [tmStep, tm0Machine, tm0Stmt, toTM0Configuration, Turing.TM0.step, h, hwrite,
        Turing.Tape.mk₂, Turing.Tape.mk', Turing.Tape.write, hhead]
    · by_cases hleft : action.val = M.symbolCount
      · simp [tmStep, tm0Machine, tm0Stmt, toTM0Configuration, Turing.TM0.step, h, hwrite, hleft,
          Turing.Tape.mk₂, Turing.Tape.mk', Turing.Tape.move, hhead]
      · simp [tmStep, tm0Machine, tm0Stmt, toTM0Configuration, Turing.TM0.step, h, hwrite, hleft,
          Turing.Tape.mk₂, Turing.Tape.mk', Turing.Tape.move, hhead]

@[instance_reducible] private noncomputable def supportStateFintype {Λ : Type*} (S : Finset Λ) :
    Fintype {q : Λ // q ∈ S} := by
  classical
  exact S.finite_toSet.fintype

private noncomputable def tm0RestrictStates {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (S : Finset Λ)
    (ss : Turing.TM0.Supports M (S : Set Λ)) :
    letI : Inhabited {q : Λ // q ∈ S} := ⟨⟨default, by simpa using ss.1⟩⟩
    Turing.TM0.Machine Γ {q : Λ // q ∈ S} := by
  classical
  letI : Inhabited {q : Λ // q ∈ S} := ⟨⟨default, by simpa using ss.1⟩⟩
  let g : Λ → {q : Λ // q ∈ S} := fun q => if hq : q ∈ S then ⟨q, hq⟩ else default
  let f : Turing.PointedMap Γ Γ := ⟨id, rfl⟩
  exact M.map f f g Subtype.val

universe u v w

private theorem tm0Map_eval {Γ Γ' : Type u} {Λ : Type v} {Λ' : Type w}
    [Inhabited Γ] [Inhabited Γ']
    [Inhabited Λ] [Inhabited Λ'] (M : Turing.TM0.Machine Γ Λ)
    (f₁ : Turing.PointedMap Γ Γ') (f₂ : Turing.PointedMap Γ' Γ)
    (g₁ : Turing.PointedMap Λ Λ') (g₂ : Λ' → Λ) {S : Set Λ}
    (ss : Turing.TM0.Supports M S)
    (hf : Function.RightInverse f₁ f₂)
    (hg : ∀ q ∈ S, g₂ (g₁ q) = q) (l : List Γ) :
    Turing.TM0.eval (M.map f₁ f₂ g₁ g₂) (l.map f₁) =
      (fun x : Turing.ListBlank Γ => Turing.ListBlank.map (Γ := Γ) (Γ' := Γ') f₁ x) <$>
        Turing.TM0.eval M l := by
  classical
  have hstep : StateTransition.Respects (Turing.TM0.step M)
      (Turing.TM0.step (M.map f₁ f₂ g₁ g₂))
      (fun a b => a.q ∈ S ∧ a.map f₁ g₁ = b) :=
    Turing.TM0.Machine.map_respects (M := M) (f₁ := f₁) (f₂ := f₂)
      (g₁ := g₁) (g₂ := g₂) ss hf hg
  have hinit : (Turing.TM0.init l).map f₁ g₁ = Turing.TM0.init (l.map f₁) :=
    Turing.TM0.map_init (f₁ := f₁) (g₁ := g₁) l
  have hstart : (Turing.TM0.init l).q ∈ S ∧
      (Turing.TM0.init l).map f₁ g₁ = Turing.TM0.init (l.map f₁) := ⟨ss.1, hinit⟩
  have hmapOut (c : Turing.TM0.Cfg Γ Λ) :
      (c.map f₁ g₁).Tape.right₀ = (c.Tape.right₀).map f₁ := by
    cases c with
    | mk q T =>
      cases T with
      | mk a L R =>
        simp [Turing.TM0.Cfg.map, Turing.Tape.right₀, Turing.Tape.map]
  change Part.map (fun c : Turing.TM0.Cfg Γ' Λ' => c.Tape.right₀)
      (StateTransition.eval (Turing.TM0.step (M.map f₁ f₂ g₁ g₂))
        (Turing.TM0.init (l.map f₁))) =
    Part.map (fun c : Turing.TM0.Cfg Γ Λ => (c.Tape.right₀).map f₁)
      (StateTransition.eval (Turing.TM0.step M) (Turing.TM0.init l))
  apply Part.ext
  intro out
  simp only [Part.mem_map_iff]
  constructor
  · rintro ⟨c', hc', hout⟩
    obtain ⟨c, hrel, hc⟩ := StateTransition.tr_eval_rev hstep hstart hc'
    rcases hrel with ⟨_, hmap⟩
    refine ⟨c, hc, ?_⟩
    calc
      (c.Tape.right₀).map f₁ = (c.map f₁ g₁).Tape.right₀ := (hmapOut c).symm
      _ = c'.Tape.right₀ := by rw [hmap]
      _ = out := hout
  · rintro ⟨c, hc, hout⟩
    obtain ⟨c', hrel, hc'⟩ := StateTransition.tr_eval hstep hstart hc
    rcases hrel with ⟨_, hmap⟩
    refine ⟨c', hc', ?_⟩
    calc
      c'.Tape.right₀ = (c.map f₁ g₁).Tape.right₀ := by rw [hmap]
      _ = (c.Tape.right₀).map f₁ := hmapOut c
      _ = out := hout

private noncomputable def fintypeEquivFinDefault {α : Type*} [Fintype α] [Inhabited α]
    (h : 0 < Fintype.card α) : α ≃ Fin (Fintype.card α) := by
  let e := Fintype.equivFin α
  exact e.trans (Equiv.swap (e default) ⟨0, h⟩)

private theorem fintypeEquivFinDefault_default {α : Type*} [Fintype α] [Inhabited α]
    (h : 0 < Fintype.card α) : fintypeEquivFinDefault (α := α) h default = ⟨0, h⟩ := by
  simp [fintypeEquivFinDefault, Equiv.swap_apply_left]

private noncomputable def fintypePointedMapFin {α : Type*} [Fintype α] [Inhabited α]
    (h : 0 < Fintype.card α) :
    letI : Inhabited (Fin (Fintype.card α)) := ⟨⟨0, h⟩⟩
    Turing.PointedMap α (Fin (Fintype.card α)) := by
  letI : Inhabited (Fin (Fintype.card α)) := ⟨⟨0, h⟩⟩
  refine ⟨fintypeEquivFinDefault (α := α) h, ?_⟩
  rw [fintypeEquivFinDefault_default]
  rfl

private noncomputable def fintypePointedMapFinSymm {α : Type*} [Fintype α] [Inhabited α]
    (h : 0 < Fintype.card α) :
    letI : Inhabited (Fin (Fintype.card α)) := ⟨⟨0, h⟩⟩
    Turing.PointedMap (Fin (Fintype.card α)) α := by
  letI : Inhabited (Fin (Fintype.card α)) := ⟨⟨0, h⟩⟩
  let e := fintypeEquivFinDefault (α := α) h
  refine ⟨e.symm, ?_⟩
  apply e.injective
  rw [e.apply_symm_apply]
  exact (fintypeEquivFinDefault_default (α := α) h).symm

private def tm0ActionOfStmt {m : ℕ} (stmt : Turing.TM0.Stmt (Fin m)) : Fin (m + 2) :=
  match stmt with
  | Turing.TM0.Stmt.write a => ⟨a.val, by omega⟩
  | Turing.TM0.Stmt.move Turing.Dir.left => ⟨m, by omega⟩
  | Turing.TM0.Stmt.move Turing.Dir.right => ⟨m + 1, by omega⟩

private def tm0FinToLocal {m n : ℕ} [Inhabited (Fin n)]
    (M : Turing.TM0.Machine (Fin m) (Fin n)) (hm : 0 < m) (hn : 0 < n) : TuringMachine :=
  { stateCount := n
    symbolCount := m
    states_nonempty := hn
    symbols_nonempty := hm
    instruction := fun q a => (M q a).map fun (q', stmt) => (tm0ActionOfStmt stmt, q') }

private theorem tm0FinToLocal_tm0Machine {m n : ℕ} [Inhabited (Fin n)]
    (M : Turing.TM0.Machine (Fin m) (Fin n)) (hm : 0 < m) (hn : 0 < n) :
    letI : Inhabited (Fin (tm0FinToLocal M hm hn).stateCount) :=
      ⟨⟨0, by simpa [tm0FinToLocal] using hn⟩⟩
    tm0Machine (tm0FinToLocal M hm hn) = M := by
  letI : Inhabited (Fin (tm0FinToLocal M hm hn).stateCount) :=
    ⟨⟨0, by simpa [tm0FinToLocal] using hn⟩⟩
  funext q a
  cases h : M q a with
  | none => simp [tm0FinToLocal, tm0Machine, h]
  | some result =>
    rcases result with ⟨q', stmt⟩
    cases stmt with
    | write b => simp [tm0FinToLocal, tm0Machine, tm0Stmt, tm0ActionOfStmt, h]
    | move d => cases d <;> simp [tm0FinToLocal, tm0Machine, tm0Stmt, tm0ActionOfStmt, h]

private theorem tm0FinToLocal_eval {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    letI : Inhabited (Fin m) := ⟨⟨0, hm⟩⟩
    letI : Inhabited (Fin n) := ⟨⟨0, hn⟩⟩
    ∀ (M : Turing.TM0.Machine (Fin m) (Fin n)) (l : List (Fin m)),
      letI : Inhabited (Fin (tm0FinToLocal M hm hn).symbolCount) :=
        ⟨⟨0, by simpa [tm0FinToLocal] using hm⟩⟩
      letI : Inhabited (Fin (tm0FinToLocal M hm hn).stateCount) :=
        ⟨⟨0, by simpa [tm0FinToLocal] using hn⟩⟩
      Turing.TM0.eval (tm0Machine (tm0FinToLocal M hm hn)) l = Turing.TM0.eval M l := by
  intro M l
  letI : Inhabited (Fin m) := ⟨⟨0, hm⟩⟩
  letI : Inhabited (Fin n) := ⟨⟨0, hn⟩⟩
  letI : Inhabited (Fin (tm0FinToLocal M hm hn).symbolCount) :=
    ⟨⟨0, by simpa [tm0FinToLocal] using hm⟩⟩
  letI : Inhabited (Fin (tm0FinToLocal M hm hn).stateCount) :=
    ⟨⟨0, by simpa [tm0FinToLocal] using hn⟩⟩
  rw [tm0FinToLocal_tm0Machine M hm hn]
  rfl

private noncomputable def tm0FiniteSupportToLocal {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    [Fintype Γ] (M : Turing.TM0.Machine Γ Λ) (S : Finset Λ)
    (ss : Turing.TM0.Supports M (S : Set Λ)) : TuringMachine := by
  classical
  let Q := {q : Λ // q ∈ S}
  have hdefault : default ∈ S := by simpa using ss.1
  let q₀ : Q := ⟨default, hdefault⟩
  letI : Inhabited Q := ⟨q₀⟩
  letI : Fintype Q := supportStateFintype S
  have hΓ : 0 < Fintype.card Γ := Fintype.card_pos_iff.mpr ⟨default⟩
  have hQ : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q₀⟩
  letI : Inhabited (Fin (Fintype.card Γ)) := ⟨⟨0, hΓ⟩⟩
  letI : Inhabited (Fin (Fintype.card Q)) := ⟨⟨0, hQ⟩⟩
  let f₁ : Turing.PointedMap Γ (Fin (Fintype.card Γ)) := fintypePointedMapFin (α := Γ) hΓ
  let f₂ : Turing.PointedMap (Fin (Fintype.card Γ)) Γ := fintypePointedMapFinSymm (α := Γ) hΓ
  let g₁ : Turing.PointedMap Q (Fin (Fintype.card Q)) := fintypePointedMapFin (α := Q) hQ
  let g₂ : Fin (Fintype.card Q) → Q := (fintypeEquivFinDefault (α := Q) hQ).symm
  let N : Turing.TM0.Machine (Fin (Fintype.card Γ)) (Fin (Fintype.card Q)) :=
    (tm0RestrictStates M S ss).map f₁ f₂ g₁ g₂
  exact tm0FinToLocal N hΓ hQ

private theorem tm0RestrictStates_eval {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    (M : Turing.TM0.Machine Γ Λ) (S : Finset Λ)
    (ss : Turing.TM0.Supports M (S : Set Λ)) (l : List Γ) :
    letI : Inhabited {q : Λ // q ∈ S} := ⟨⟨default, by simpa using ss.1⟩⟩
    Turing.TM0.eval (tm0RestrictStates M S ss) l = Turing.TM0.eval M l := by
  classical
  letI : Inhabited {q : Λ // q ∈ S} := ⟨⟨default, by simpa using ss.1⟩⟩
  let f : Turing.PointedMap Γ Γ := ⟨id, rfl⟩
  let g : Λ → {q : Λ // q ∈ S} := fun q => if hq : q ∈ S then ⟨q, hq⟩ else default
  have hdefault : default ∈ S := by simpa using ss.1
  have hg : g default = default := by
    dsimp [g]
    rw [dite_eq_left hdefault]
    apply Subtype.ext
    rfl
  let g₁ : Turing.PointedMap Λ {q : Λ // q ∈ S} := ⟨g, hg⟩
  have hstep : StateTransition.Respects (Turing.TM0.step M)
      (Turing.TM0.step (tm0RestrictStates M S ss))
      (fun a b => a.q ∈ (S : Set Λ) ∧ a.map f g₁ = b) := by
    exact Turing.TM0.Machine.map_respects (M := M) (f₁ := f) (f₂ := f)
      (g₁ := g₁) (g₂ := Subtype.val) ss (by intro x; rfl) (by
        intro q hq
        have hq' : q ∈ S := by simpa using hq
        change Subtype.val (g q) = q
        dsimp [g]
        rw [dite_eq_left hq']
        )
  have hinit : (Turing.TM0.init l).map f g₁ = Turing.TM0.init l := by
    simpa [f, g₁] using (Turing.TM0.map_init (f₁ := f) (g₁ := g₁) l)
  have hstart : (Turing.TM0.init l).q ∈ (S : Set Λ) ∧
      (Turing.TM0.init l).map f g₁ = Turing.TM0.init l := ⟨ss.1, hinit⟩
  have hmapList (L : Turing.ListBlank Γ) : L.map f = L := by
    refine L.induction_on ?_
    intro xs
    simp [f]
  have hmapTape (T : Turing.Tape Γ) : T.map f = T := by
    cases T with
    | mk head left right =>
      simp [Turing.Tape.map, f, hmapList]
  have hmapOut (c : Turing.TM0.Cfg Γ Λ) :
      (c.map f g₁).Tape.right₀ = c.Tape.right₀ := by
    cases c
    simp [Turing.TM0.Cfg.map, hmapTape]
  apply Part.ext
  intro out
  simp only [Turing.TM0.eval, Part.mem_map_iff]
  constructor
  · rintro ⟨c', hc', hout⟩
    obtain ⟨c, hrel, hc⟩ := StateTransition.tr_eval_rev hstep hstart hc'
    rcases hrel with ⟨_, hmap⟩
    refine ⟨c, hc, ?_⟩
    calc
      c.Tape.right₀ = (c.map f g₁).Tape.right₀ := (hmapOut c).symm
      _ = c'.Tape.right₀ := by rw [hmap]
      _ = out := hout
  · rintro ⟨c, hc, hout⟩
    obtain ⟨c', hrel, hc'⟩ := StateTransition.tr_eval hstep hstart hc
    rcases hrel with ⟨_, hmap⟩
    refine ⟨c', hc', ?_⟩
    calc
      c'.Tape.right₀ = (c.map f g₁).Tape.right₀ := by rw [hmap]
      _ = c.Tape.right₀ := hmapOut c
      _ = out := hout


private theorem tm0FiniteSupportToLocal_eval {Γ : Type} {Λ : Type*} [Inhabited Γ] [Inhabited Λ]
    [Fintype Γ] (M : Turing.TM0.Machine Γ Λ) (S : Finset Λ)
    (ss : Turing.TM0.Supports M (S : Set Λ)) (l : List Γ) :
    let Q := {q : Λ // q ∈ S}
    let hdefault : default ∈ S := by simpa using ss.1
    let q₀ : Q := ⟨default, hdefault⟩
    letI : Inhabited Q := ⟨q₀⟩
    letI : Fintype Q := supportStateFintype S
    let hΓ : 0 < Fintype.card Γ := Fintype.card_pos_iff.mpr ⟨default⟩
    let hQ : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q₀⟩
    letI : Inhabited (Fin (Fintype.card Γ)) := ⟨⟨0, hΓ⟩⟩
    letI : Inhabited (Fin (Fintype.card Q)) := ⟨⟨0, hQ⟩⟩
    let f₁ : Turing.PointedMap Γ (Fin (Fintype.card Γ)) := fintypePointedMapFin (α := Γ) hΓ
    letI : Inhabited (Fin (tm0FiniteSupportToLocal M S ss).symbolCount) :=
      ⟨⟨0, by simpa [tm0FiniteSupportToLocal, tm0FinToLocal] using hΓ⟩⟩
    letI : Inhabited (Fin (tm0FiniteSupportToLocal M S ss).stateCount) :=
      ⟨⟨0, by change 0 < Fintype.card Q; exact hQ⟩⟩
    Turing.TM0.eval (tm0Machine (tm0FiniteSupportToLocal M S ss)) (l.map f₁) =
      (fun x : Turing.ListBlank Γ => Turing.ListBlank.map f₁ x) <$> Turing.TM0.eval M l := by
  classical
  let Q := {q : Λ // q ∈ S}
  have hdefault : default ∈ S := by simpa using ss.1
  let q₀ : Q := ⟨default, hdefault⟩
  letI : Inhabited Q := ⟨q₀⟩
  letI : Fintype Q := supportStateFintype S
  have hΓ : 0 < Fintype.card Γ := Fintype.card_pos_iff.mpr ⟨default⟩
  have hQ : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q₀⟩
  letI : Inhabited (Fin (Fintype.card Γ)) := ⟨⟨0, hΓ⟩⟩
  letI : Inhabited (Fin (Fintype.card Q)) := ⟨⟨0, hQ⟩⟩
  let f₁ : Turing.PointedMap Γ (Fin (Fintype.card Γ)) := fintypePointedMapFin (α := Γ) hΓ
  let f₂ : Turing.PointedMap (Fin (Fintype.card Γ)) Γ := fintypePointedMapFinSymm (α := Γ) hΓ
  let g₁ : Turing.PointedMap Q (Fin (Fintype.card Q)) := fintypePointedMapFin (α := Q) hQ
  let g₂ : Fin (Fintype.card Q) → Q := (fintypeEquivFinDefault (α := Q) hQ).symm
  let N : Turing.TM0.Machine (Fin (Fintype.card Γ)) (Fin (Fintype.card Q)) :=
    (tm0RestrictStates M S ss).map f₁ f₂ g₁ g₂
  letI : Inhabited (Fin (tm0FiniteSupportToLocal M S ss).symbolCount) :=
    ⟨⟨0, by change 0 < Fintype.card Γ; exact hΓ⟩⟩
  letI : Inhabited (Fin (tm0FiniteSupportToLocal M S ss).stateCount) :=
    ⟨⟨0, by change 0 < Fintype.card Q; exact hQ⟩⟩
  have hlocal : tm0Machine (tm0FiniteSupportToLocal M S ss) = N := by
    letI : Inhabited (Fin (tm0FinToLocal N hΓ hQ).stateCount) := ⟨⟨0, hQ⟩⟩
    change tm0Machine (tm0FinToLocal N hΓ hQ) = N
    exact tm0FinToLocal_tm0Machine N hΓ hQ
  have hf : Function.RightInverse f₁ f₂ := by
    intro x
    change (fintypeEquivFinDefault (α := Γ) hΓ).symm
      (fintypeEquivFinDefault (α := Γ) hΓ x) = x
    exact (fintypeEquivFinDefault (α := Γ) hΓ).symm_apply_apply x
  have hg : ∀ q ∈ (Set.univ : Set Q), g₂ (g₁ q) = q := by
    intro q _
    change (fintypeEquivFinDefault (α := Q) hQ).symm
      ((fintypeEquivFinDefault (α := Q) hQ) q) = q
    simp
  have hmap := @tm0Map_eval Γ (Fin (Fintype.card Γ)) Q (Fin (Fintype.card Q))
    _ _ _ _ (tm0RestrictStates M S ss) f₁ f₂ g₁ g₂ (Set.univ : Set Q)
    (Turing.TM0.univ_supports (tm0RestrictStates M S ss)) hf hg l
  rw [tm0RestrictStates_eval M S ss l] at hmap
  dsimp
  rw [hlocal]
  exact hmap

/-- The TM2 emulator's four stack indices are finite, even though Mathlib only
exports their equality and default instances. -/
private def partrecCompilerStackIndexEquiv :
    Turing.PartrecToTM2.K' ≃ Fin 4 where
  toFun
    | .main => 0
    | .rev => 1
    | .aux => 2
    | .stack => 3
  invFun
    | 0 => .main
    | 1 => .rev
    | 2 => .aux
    | _ => .stack
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl

private instance partrecCompilerStackIndexFintype :
    Fintype Turing.PartrecToTM2.K' :=
  Fintype.ofEquiv (Fin 4) partrecCompilerStackIndexEquiv.symm



/-- The Mathlib code evaluator's TM0 translation has finite support once its initial
label is chosen to be the code-specific entry state. -/
private noncomputable def partrecCompilerTM0Support (c : Turing.ToPartrec.Code) :=
  Turing.TM1to0.trStmts (Turing.TM2to1.tr Turing.PartrecToTM2.tr)
    (Turing.TM2to1.trSupp Turing.PartrecToTM2.tr
      (Turing.PartrecToTM2.codeSupp c Turing.PartrecToTM2.Cont'.halt))

private theorem partrecCompilerTM0_supports (c : Turing.ToPartrec.Code)
    [Inhabited Turing.PartrecToTM2.Λ']
    (hstart : (default : Turing.PartrecToTM2.Λ') =
      Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt) :
    Turing.TM0.Supports
      (Turing.TM1to0.tr (Turing.TM2to1.tr Turing.PartrecToTM2.tr))
      (partrecCompilerTM0Support c : Set _) := by
  have hcode := Turing.PartrecToTM2.tr_supports c Turing.PartrecToTM2.Cont'.halt
  have h2 : Turing.TM2.Supports Turing.PartrecToTM2.tr
      (Turing.PartrecToTM2.codeSupp c Turing.PartrecToTM2.Cont'.halt) := by
    refine ⟨?_, hcode.2⟩
    rw [hstart]
    exact hcode.1
  exact Turing.TM1to0.tr_supports
    (Turing.TM2to1.tr Turing.PartrecToTM2.tr)
    (Turing.TM2to1.tr_supports Turing.PartrecToTM2.tr h2)

/-- Applying the finite-support transport to the actual compiler serialization
preserves its complete terminal tape up to the pointed alphabet reindexing. -/
private theorem partrecCompilerTM0_localEval (c : Turing.ToPartrec.Code)
    [Inhabited Turing.PartrecToTM2.Λ']
    (hstart : (default : Turing.PartrecToTM2.Λ') =
      Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt)
    (v : List ℕ) :
    let Γ := Turing.TM2to1.Γ' Turing.PartrecToTM2.K'
      (fun _ => Turing.PartrecToTM2.Γ')
    let M := Turing.TM1to0.tr (Turing.TM2to1.tr Turing.PartrecToTM2.tr)
    let S := partrecCompilerTM0Support c
    let ss := partrecCompilerTM0_supports c hstart
    let l := Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main
      (Turing.PartrecToTM2.trList v)
    let Q := {q : Turing.TM1to0.Λ' (Turing.TM2to1.tr Turing.PartrecToTM2.tr) // q ∈ S}
    let hdefault : default ∈ S := by simpa using ss.1
    let q₀ : Q := ⟨default, hdefault⟩
    letI : Inhabited Q := ⟨q₀⟩
    letI : Fintype Q := supportStateFintype S
    let hΓ : 0 < Fintype.card Γ := Fintype.card_pos_iff.mpr ⟨default⟩
    let hQ : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨q₀⟩
    letI : Inhabited (Fin (Fintype.card Γ)) := ⟨⟨0, hΓ⟩⟩
    letI : Inhabited (Fin (Fintype.card Q)) := ⟨⟨0, hQ⟩⟩
    let f₁ : Turing.PointedMap Γ (Fin (Fintype.card Γ)) :=
      fintypePointedMapFin (α := Γ) hΓ
    letI : Inhabited (Fin (tm0FiniteSupportToLocal M S ss).symbolCount) :=
      ⟨⟨0, by simpa [tm0FiniteSupportToLocal, tm0FinToLocal] using hΓ⟩⟩
    letI : Inhabited (Fin (tm0FiniteSupportToLocal M S ss).stateCount) :=
      ⟨⟨0, by change 0 < Fintype.card Q; exact hQ⟩⟩
    Turing.TM0.eval (tm0Machine (tm0FiniteSupportToLocal M S ss)) (l.map f₁) =
      (fun x : Turing.ListBlank Γ => Turing.ListBlank.map f₁ x) <$> Turing.TM0.eval M l := by
  exact tm0FiniteSupportToLocal_eval
    (Turing.TM1to0.tr (Turing.TM2to1.tr Turing.PartrecToTM2.tr))
    (partrecCompilerTM0Support c) (partrecCompilerTM0_supports c hstart)
    (Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main
      (Turing.PartrecToTM2.trList v))

private noncomputable def partrecCompilerTM0LocalMachine (c : Turing.ToPartrec.Code)
    [Inhabited Turing.PartrecToTM2.Λ']
    (hstart : (default : Turing.PartrecToTM2.Λ') =
      Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt) : TuringMachine := by
  classical
  exact tm0FiniteSupportToLocal
    (Turing.TM1to0.tr (Turing.TM2to1.tr Turing.PartrecToTM2.tr))
    (partrecCompilerTM0Support c) (partrecCompilerTM0_supports c hstart)



/-- The exact raw TM2 result is the main stack extracted from the code evaluator's
terminal configuration; this keeps the binary list representation visible. -/
private theorem partrecCompilerTM2_eval (c : Turing.ToPartrec.Code) (v : List ℕ)
    [Inhabited Turing.PartrecToTM2.Λ']
    (hstart : (default : Turing.PartrecToTM2.Λ') =
      Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt) :
    Turing.TM2.eval Turing.PartrecToTM2.tr Turing.PartrecToTM2.K'.main
        (Turing.PartrecToTM2.trList v) =
      (Turing.PartrecToTM2.halt <$> Turing.ToPartrec.Code.eval c v).map
        (fun cfg => cfg.stk Turing.PartrecToTM2.K'.main) := by
  have hstartCfg :
      Turing.TM2.init Turing.PartrecToTM2.K'.main (Turing.PartrecToTM2.trList v) =
        Turing.PartrecToTM2.init c v := by
    have hstk :
        Function.update (fun _ : Turing.PartrecToTM2.K' => []) Turing.PartrecToTM2.K'.main
          (Turing.PartrecToTM2.trList v) =
          Turing.PartrecToTM2.K'.elim (Turing.PartrecToTM2.trList v) [] [] [] := by
      funext k
      cases k <;> simp [Function.update, Turing.PartrecToTM2.K'.elim]
    simp [Turing.TM2.init, Turing.PartrecToTM2.init, hstart, hstk]
    rfl
  dsimp [Turing.TM2.eval]
  rw [hstartCfg]
  exact congrArg (fun p : Part Turing.PartrecToTM2.Cfg' =>
    p.map (fun cfg => cfg.stk Turing.PartrecToTM2.K'.main))
    (Turing.PartrecToTM2.tr_eval c v)

/-- A successful code result is stored on the compiler's main stack as the exact
binary list serialization `trList [output]`. -/
private theorem partrecCompilerTM2_eval_of_code_result
    (c : Turing.ToPartrec.Code) (v : List ℕ) (output : ℕ)
    [Inhabited Turing.PartrecToTM2.Λ']
    (hstart : (default : Turing.PartrecToTM2.Λ') =
      Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt)
    (hresult : Turing.ToPartrec.Code.eval c v = Part.some [output]) :
    Turing.TM2.eval Turing.PartrecToTM2.tr Turing.PartrecToTM2.K'.main
        (Turing.PartrecToTM2.trList v) =
      Part.some (Turing.PartrecToTM2.trList [output]) := by
  rw [partrecCompilerTM2_eval c v hstart, hresult]
  rfl

/-- The positive binary natural with `n + 1` low-order one bits. -/
private def partrecCompilerAllOnesPosNum : ℕ → PosNum
  | 0 => 1
  | n + 1 => PosNum.bit1 (partrecCompilerAllOnesPosNum n)

/-- The unary length `n` viewed as a natural whose little-endian binary word is `n` ones. -/
private def partrecCompilerUnaryCode : ℕ → ℕ
  | 0 => 0
  | n + 1 => ((Num.pos (partrecCompilerAllOnesPosNum n) : Num) : ℕ)

private theorem partrecCompilerAllOnesPosNum_toNat (n : ℕ) :
    (partrecCompilerAllOnesPosNum n : ℕ) = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => simp [partrecCompilerAllOnesPosNum]
  | succ n ih =>
      calc
        (partrecCompilerAllOnesPosNum (n + 1) : ℕ) =
            (partrecCompilerAllOnesPosNum n : ℕ) +
              (partrecCompilerAllOnesPosNum n : ℕ) + 1 := by
          simp [partrecCompilerAllOnesPosNum, PosNum.cast_bit1]
        _ = (2 ^ (n + 1) - 1) + (2 ^ (n + 1) - 1) + 1 := by rw [ih]
        _ = 2 ^ (n + 2) - 1 := by
          rw [show n + 2 = (n + 1) + 1 by omega]
          have hpow : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
          simp only [Nat.pow_succ]
          omega

private theorem partrecCompilerTrPosNum_allOnes (n : ℕ) :
    Turing.PartrecToTM2.trPosNum (partrecCompilerAllOnesPosNum n) =
      List.replicate (n + 1) Turing.PartrecToTM2.Γ'.bit1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [partrecCompilerAllOnesPosNum, Turing.PartrecToTM2.trPosNum,
        List.replicate_succ, ih]

private theorem partrecCompilerUnaryCode_eq_pow_sub (n : ℕ) :
    partrecCompilerUnaryCode n = 2 ^ n - 1 := by
  cases n with
  | zero => simp [partrecCompilerUnaryCode]
  | succ n => simp [partrecCompilerUnaryCode, partrecCompilerAllOnesPosNum_toNat]

private theorem partrecCompilerUnaryCode_succ (n : ℕ) :
    partrecCompilerUnaryCode (n + 1) = 2 * partrecCompilerUnaryCode n + 1 := by
  calc
    partrecCompilerUnaryCode (n + 1) = 2 ^ (n + 1) - 1 :=
      partrecCompilerUnaryCode_eq_pow_sub _
    _ = 2 * (2 ^ n - 1) + 1 := by
      rw [Nat.pow_succ]
      have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
      omega
    _ = 2 * partrecCompilerUnaryCode n + 1 := by
      rw [partrecCompilerUnaryCode_eq_pow_sub n]

private theorem partrecCompilerUnaryCode_strictMono :
    StrictMono partrecCompilerUnaryCode :=
  strictMono_nat_of_lt_succ fun n => by
    rw [partrecCompilerUnaryCode_succ]
    omega

private theorem partrecCompilerUnaryCode_primrec : Primrec partrecCompilerUnaryCode := by
  have hstep : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => 2 * p.2 + 1) := by
    change Primrec (fun p : ℕ × (ℕ × ℕ) => 2 * p.2.2 + 1)
    exact Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
      (Primrec.const 1)
  have hrec : Primrec (fun n : ℕ => Nat.rec (motive := fun _ => ℕ) 0
      (fun _ ih => 2 * ih + 1) n) :=
    Primrec.nat_rec' Primrec.id (Primrec.const 0) hstep
  exact hrec.of_eq fun n => by
    induction n with
    | zero => simp [partrecCompilerUnaryCode]
    | succ n ih =>
        change 2 * (Nat.rec (motive := fun _ => ℕ) 0 (fun _ ih => 2 * ih + 1) n) + 1 =
          partrecCompilerUnaryCode (n + 1)
        rw [ih, partrecCompilerUnaryCode_succ]

/-- Mathlib's serialized little-endian representation of this code is exactly a unary run. -/
private theorem partrecCompilerTrNat_unaryCode (n : ℕ) :
    Turing.PartrecToTM2.trNat (partrecCompilerUnaryCode n) =
      List.replicate n Turing.PartrecToTM2.Γ'.bit1 := by
  cases n with
  | zero => simp [partrecCompilerUnaryCode, Turing.PartrecToTM2.trNat_zero]
  | succ n =>
      rw [Turing.PartrecToTM2.trNat.eq_1]
      simp [partrecCompilerUnaryCode, Turing.PartrecToTM2.trNum,
        partrecCompilerTrPosNum_allOnes]

private theorem partrecCompilerTrList_unaryCode (n : ℕ) :
    Turing.PartrecToTM2.trList [partrecCompilerUnaryCode n] =
      List.replicate n Turing.PartrecToTM2.Γ'.bit1 ++ [Turing.PartrecToTM2.Γ'.cons] := by
  simp [Turing.PartrecToTM2.trList, partrecCompilerTrNat_unaryCode]

private def partrecCompilerUnaryCodeTest (v : List.Vector ℕ 2) : ℕ :=
  if partrecCompilerUnaryCode v.head = v.tail.head then 0 else 1

private theorem partrecCompilerUnaryCodeTest_primrec :
    Primrec partrecCompilerUnaryCodeTest := by
  have hEq : PrimrecPred (fun v : List.Vector ℕ 2 =>
      partrecCompilerUnaryCode v.head = v.tail.head) := by
    exact Primrec.eq.comp
      (partrecCompilerUnaryCode_primrec.comp Primrec.vector_head)
      (Primrec.vector_head.comp Primrec.vector_tail)
  exact Primrec.ite hEq (Primrec.const 0) (Primrec.const 1)

/-- Search for the unique unary length whose all-one code is the supplied value. -/
private def partrecCompilerUnaryDecode (v : List.Vector ℕ 1) : Part ℕ :=
  Nat.rfind fun n => Part.some (decide (partrecCompilerUnaryCode n = v.head))

private theorem partrecCompilerUnaryDecode_partrec' :
    Nat.Partrec' partrecCompilerUnaryDecode := by
  have hTest : Nat.Partrec'
      (fun v : List.Vector ℕ 2 => Part.some (partrecCompilerUnaryCodeTest v)) :=
    Nat.Partrec'.of_prim partrecCompilerUnaryCodeTest_primrec
  have hFind : Nat.Partrec' (fun v : List.Vector ℕ 1 =>
      Nat.rfind fun n => Part.some (partrecCompilerUnaryCodeTest (n ::ᵥ v) = 0)) :=
    Nat.Partrec'.rfind hTest
  exact hFind.of_eq fun v => by
    simp [partrecCompilerUnaryDecode, partrecCompilerUnaryCodeTest]

private theorem partrecCompilerUnaryDecode_spec (n : ℕ) :
    partrecCompilerUnaryDecode
      (List.Vector.ofFn fun _ : Fin 1 => partrecCompilerUnaryCode n) = Part.some n := by
  apply Part.eq_some_iff.mpr
  have hmem : n ∈ Nat.rfind (fun m =>
      Part.some (decide (partrecCompilerUnaryCode m = partrecCompilerUnaryCode n))) := by
    apply Nat.mem_rfind.mpr
    constructor
    · simp
    · intro m hm
      have hlt : partrecCompilerUnaryCode m < partrecCompilerUnaryCode n :=
        partrecCompilerUnaryCode_strictMono hm
      simp [ne_of_lt hlt]
  simpa [partrecCompilerUnaryDecode] using hmem

private def partrecCompilerUnaryDecodeAt {k : ℕ} (i : Fin k)
    (v : List.Vector ℕ k) : Part ℕ :=
  partrecCompilerUnaryDecode (List.Vector.ofFn fun _ : Fin 1 => v.get i.rev)

private theorem partrecCompilerUnaryDecodeAt_partrec' {k : ℕ} (i : Fin k) :
    Nat.Partrec' (fun v : List.Vector ℕ k => partrecCompilerUnaryDecodeAt i v) := by
  have hProj : Nat.Primrec'.Vec (fun v : List.Vector ℕ k =>
      List.Vector.ofFn fun _ : Fin 1 => v.get i.rev) := by
    intro j
    have hj : j = (⟨0, by omega⟩ : Fin 1) := by
      ext
      omega
    subst j
    simpa using (Nat.Primrec'.get i.rev)
  exact (partrecCompilerUnaryDecode_partrec'.comp' (Nat.Partrec'.Vec.prim hProj)).of_eq
    fun _ => rfl

/-- Reverse vector coordinates before serialization so TM2's reversed stack tape
is oriented in the textbook's forward tuple order. -/
private def partrecCompilerUnaryEncodeVector {k : ℕ} (input : Fin k → ℕ) :
    List.Vector ℕ k :=
  List.Vector.ofFn fun i => partrecCompilerUnaryCode (input i.rev)

private theorem partrecCompilerUnaryDecodeAt_encodeVector {k : ℕ}
    (input : Fin k → ℕ) (i : Fin k) :
    partrecCompilerUnaryDecodeAt i (partrecCompilerUnaryEncodeVector input) =
      Part.some (input i) := by
  simp [partrecCompilerUnaryDecodeAt, partrecCompilerUnaryEncodeVector,
    partrecCompilerUnaryDecode_spec, Fin.rev_rev]

private theorem partrecCompilerOfFn_reverse_rev {α : Type*} {n : ℕ} (f : Fin n → α) :
    (List.ofFn fun i : Fin n => f i.rev).reverse = List.ofFn f := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ, Fin.rev_zero, List.ofFn_succ']
      simp only [Fin.rev_succ]
      rw [List.reverse_cons, ih (fun i => f i.castSucc)]
      simp

private theorem partrecCompilerVector_toList {α : Type*} {k : ℕ} (f : Fin k → α) :
    (List.Vector.ofFn f).1 = List.ofFn f := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.Vector.ofFn, List.ofFn_succ, ih]

private theorem partrecCompilerEncodeVector_toList {k : ℕ} (input : Fin k → ℕ) :
    (partrecCompilerUnaryEncodeVector input).1 =
      List.ofFn fun i : Fin k => partrecCompilerUnaryCode (input i.rev) := by
  change (List.Vector.ofFn fun i : Fin k => partrecCompilerUnaryCode (input i.rev)).1 = _
  exact partrecCompilerVector_toList _

private theorem partrecCompilerTrList_flatMap (l : List ℕ) :
    Turing.PartrecToTM2.trList l =
      l.flatMap (fun n => Turing.PartrecToTM2.trNat n ++ [Turing.PartrecToTM2.Γ'.cons]) := by
  induction l with
  | nil => rfl
  | cons n ns ih => simp [Turing.PartrecToTM2.trList, ih, List.flatMap]

/-- Reversing the compiler's input word restores tuple-coordinate order and turns each
all-one number into a bottom/separator `cons` followed by its unary bits. -/
private theorem partrecCompilerTrList_encodeVector_reverse {k : ℕ}
    (input : Fin k → ℕ) :
    (Turing.PartrecToTM2.trList ((partrecCompilerUnaryEncodeVector input).1)).reverse =
      List.flatMap
        (fun n => Turing.PartrecToTM2.Γ'.cons ::
          List.replicate n Turing.PartrecToTM2.Γ'.bit1) (List.ofFn input) := by
  rw [partrecCompilerEncodeVector_toList, partrecCompilerTrList_flatMap,
    List.reverse_flatMap]
  have hrev :
      (List.ofFn fun i : Fin k =>
        partrecCompilerUnaryCode (input i.rev)).reverse =
      List.ofFn (fun i : Fin k => partrecCompilerUnaryCode (input i)) :=
    partrecCompilerOfFn_reverse_rev (fun i => partrecCompilerUnaryCode (input i))
  rw [hrev]
  change List.flatMap
      (List.reverse ∘ fun n => Turing.PartrecToTM2.trNat n ++
        [Turing.PartrecToTM2.Γ'.cons])
      (List.ofFn (partrecCompilerUnaryCode ∘ input)) = _
  rw [← List.map_ofFn, List.flatMap_map]
  simp [partrecCompilerTrNat_unaryCode, List.reverse_append]

private theorem partrecCompilerTM1_trInit_of_reverse_cons
    {l : List Turing.PartrecToTM2.Γ'} {a : Turing.PartrecToTM2.Γ'}
    {rest : List Turing.PartrecToTM2.Γ'} (h : l.reverse = a :: rest) :
    Turing.TM2to1.trInit (K := Turing.PartrecToTM2.K')
      (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main l =
      (true, Function.update (fun _ : Turing.PartrecToTM2.K' => none)
        Turing.PartrecToTM2.K'.main (some a)) ::
        rest.map (fun b => (false, Function.update
          (fun _ : Turing.PartrecToTM2.K' => none) Turing.PartrecToTM2.K'.main
          (some b))) := by
  rw [Turing.TM2to1.trInit, h]
  rfl

/-- For zero input coordinates, TM2to1 starts with only its bottom marker and an
empty main-stack track. -/
private theorem partrecCompilerTM1_initial_layout_zero (input : Fin 0 → ℕ) :
    Turing.TM2to1.trInit (K := Turing.PartrecToTM2.K')
      (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
      (Turing.PartrecToTM2.trList ((partrecCompilerUnaryEncodeVector input).1)) =
      [(true, fun _ : Turing.PartrecToTM2.K' => none)] := by
  rfl

/-- For positive arity, the first tape cell is the bottom-cons marker; the rest is
the first unary block followed by cons-delimited unary blocks in textbook order. -/
private theorem partrecCompilerTM1_initial_layout_succ {k : ℕ}
    (input : Fin (k + 1) → ℕ) :
    Turing.TM2to1.trInit (K := Turing.PartrecToTM2.K')
      (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
      (Turing.PartrecToTM2.trList ((partrecCompilerUnaryEncodeVector input).1)) =
      (true, Function.update (fun _ : Turing.PartrecToTM2.K' => none)
        Turing.PartrecToTM2.K'.main (some Turing.PartrecToTM2.Γ'.cons)) ::
        (List.replicate (input 0) Turing.PartrecToTM2.Γ'.bit1 ++
          List.flatMap (fun n => Turing.PartrecToTM2.Γ'.cons ::
            List.replicate n Turing.PartrecToTM2.Γ'.bit1)
            (List.ofFn fun i : Fin k => input i.succ)).map
          (fun b => (false, Function.update
            (fun _ : Turing.PartrecToTM2.K' => none) Turing.PartrecToTM2.K'.main
            (some b))) := by
  apply partrecCompilerTM1_trInit_of_reverse_cons
  rw [partrecCompilerTrList_encodeVector_reverse]
  simp [List.ofFn_succ, List.flatMap]

private theorem partrecCompilerDecodeInput_partrec' {k : ℕ}
    {f : List.Vector ℕ k →. ℕ} (hf : Nat.Partrec' f) :
    Nat.Partrec' (fun v =>
      (List.Vector.mOfFn fun i => partrecCompilerUnaryDecodeAt i v) >>= f) := by
  exact Nat.Partrec'.comp (fun i v => partrecCompilerUnaryDecodeAt i v) hf
    partrecCompilerUnaryDecodeAt_partrec'

private theorem partrecCompilerEncodedFunction_partrec' {k : ℕ}
    {f : List.Vector ℕ k →. ℕ} (hf : Nat.Partrec' f) :
    Nat.Partrec' (fun v =>
      ((List.Vector.mOfFn fun i => partrecCompilerUnaryDecodeAt i v) >>= f).map
        partrecCompilerUnaryCode) := by
  have hEncode : Nat.Partrec'
      (fun v : List.Vector ℕ (k + 1) => partrecCompilerUnaryCode v.head) := by
    apply Nat.Partrec'.of_prim
    exact partrecCompilerUnaryCode_primrec.comp Primrec.vector_head
  exact Nat.Partrec'.map (partrecCompilerDecodeInput_partrec' hf) hEncode

/-- A successful code result yields a terminal single-tape compiler layout whose
bottom-padded tracks are exactly the four stack encodings. -/
private theorem partrecCompilerTM1_terminal_layout
    (c : Turing.ToPartrec.Code) (v : List ℕ) (output : ℕ)
    [Inhabited Turing.PartrecToTM2.Λ']
    (hstart : (default : Turing.PartrecToTM2.Λ') =
      Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt)
    (hresult : Turing.ToPartrec.Code.eval c v = Part.some [output]) :
    ∃ (L₀ : Turing.ListBlank (Turing.TM2to1.Γ' Turing.PartrecToTM2.K'
      (fun _ => Turing.PartrecToTM2.Γ'))),
      L₀ ∈ Turing.TM0.eval
        (Turing.TM1to0.tr (Turing.TM2to1.tr Turing.PartrecToTM2.tr))
        (Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main
          (Turing.PartrecToTM2.trList v)) ∧
      ∃ (S : ∀ k : Turing.PartrecToTM2.K', List Turing.PartrecToTM2.Γ')
          (L' : Turing.ListBlank
            (∀ k : Turing.PartrecToTM2.K', Option Turing.PartrecToTM2.Γ')),
        Turing.TM2to1.addBottom L' = L₀ ∧
          (∀ k, L'.map (Turing.proj k) =
            Turing.ListBlank.mk ((S k).map some).reverse) ∧
          S Turing.PartrecToTM2.K'.main = Turing.PartrecToTM2.trList [output] := by
  have hDom' :
      (Turing.TM1.eval (Turing.TM2to1.tr Turing.PartrecToTM2.tr)
        (Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main
          (Turing.PartrecToTM2.trList v))).Dom ↔
      (Turing.TM2.eval Turing.PartrecToTM2.tr Turing.PartrecToTM2.K'.main
        (Turing.PartrecToTM2.trList v)).Dom := by
    simpa only [Turing.PartrecToTM2.Stmt'] using
      (Turing.TM2to1.tr_eval_dom Turing.PartrecToTM2.tr
        Turing.PartrecToTM2.K'.main (Turing.PartrecToTM2.trList v))
  have hDom :
      (Turing.TM1.eval (Turing.TM2to1.tr Turing.PartrecToTM2.tr)
        (Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main
          (Turing.PartrecToTM2.trList v))).Dom := by
    apply hDom'.mpr
    rw [partrecCompilerTM2_eval_of_code_result c v output hstart hresult]
    exact Part.some_dom _
  let L₁ := (Turing.TM1.eval (Turing.TM2to1.tr Turing.PartrecToTM2.tr)
    (Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main
      (Turing.PartrecToTM2.trList v))).get hDom
  have hL₁ : L₁ ∈ Turing.TM1.eval
      (Turing.TM2to1.tr Turing.PartrecToTM2.tr)
      (Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main
        (Turing.PartrecToTM2.trList v)) := Part.get_mem hDom
  have hL₀ : L₁ ∈ Turing.TM0.eval
      (Turing.TM1to0.tr (Turing.TM2to1.tr Turing.PartrecToTM2.tr))
      (Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main
        (Turing.PartrecToTM2.trList v)) := by
    rw [Turing.TM1to0.tr_eval]
    exact hL₁
  have h2 : Turing.PartrecToTM2.trList [output] ∈
      Turing.TM2.eval Turing.PartrecToTM2.tr Turing.PartrecToTM2.K'.main
        (Turing.PartrecToTM2.trList v) := by
    rw [partrecCompilerTM2_eval_of_code_result c v output hstart hresult]
    exact Part.mem_some _
  obtain ⟨S, L', hAdd, hProj, hS⟩ :=
    Turing.TM2to1.tr_eval Turing.PartrecToTM2.tr Turing.PartrecToTM2.K'.main
      (Turing.PartrecToTM2.trList v) hL₁ h2
  exact ⟨L₁, hL₀, S, L', hAdd, hProj, hS⟩
private def partrecCompilerTM1MainProj :
    Turing.PointedMap (Turing.TM2to1.Γ' Turing.PartrecToTM2.K'
      (fun _ => Turing.PartrecToTM2.Γ')) (Option Turing.PartrecToTM2.Γ') :=
  ⟨fun a => a.2 Turing.PartrecToTM2.K'.main, rfl⟩

/-- The terminal compiler tape exposes the result on the main stack track: its
origin cell stores `cons`, followed by exactly the unary all-one run. -/
private theorem partrecCompilerTM1_terminal_main_track
    (c : Turing.ToPartrec.Code) (v : List ℕ) (output : ℕ)
    [Inhabited Turing.PartrecToTM2.Λ']
    (hstart : (default : Turing.PartrecToTM2.Λ') =
      Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt)
    (hresult : Turing.ToPartrec.Code.eval c v =
      Part.some [partrecCompilerUnaryCode output]) :
    ∃ L₀, L₀ ∈ Turing.TM0.eval
        (Turing.TM1to0.tr (Turing.TM2to1.tr Turing.PartrecToTM2.tr))
        (Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main
          (Turing.PartrecToTM2.trList v)) ∧
      L₀.map partrecCompilerTM1MainProj =
        Turing.ListBlank.mk ([some Turing.PartrecToTM2.Γ'.cons] ++
          List.replicate output (some Turing.PartrecToTM2.Γ'.bit1)) ∧
      L₀.head.1 = true ∧
      L₀.head.2 Turing.PartrecToTM2.K'.main = some Turing.PartrecToTM2.Γ'.cons := by
  obtain ⟨L₀, hL₀, S, L', hAdd, hProj, hS⟩ :=
    partrecCompilerTM1_terminal_layout c v (partrecCompilerUnaryCode output)
      hstart hresult
  have hMain :
      L₀.map partrecCompilerTM1MainProj =
        Turing.ListBlank.mk ([some Turing.PartrecToTM2.Γ'.cons] ++
          List.replicate output (some Turing.PartrecToTM2.Γ'.bit1)) := by
    have hProjection :
        (Turing.TM2to1.addBottom L').map partrecCompilerTM1MainProj =
          L'.map (Turing.proj (Γ := fun _ : Turing.PartrecToTM2.K' =>
            Option Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main) := by
      apply Turing.ListBlank.ext
      intro n
      simp only [Turing.ListBlank.nth_map, partrecCompilerTM1MainProj,
        Turing.TM2to1.addBottom_nth_snd, Turing.proj]
    rw [← hAdd, hProjection, hProj, hS, partrecCompilerTrList_unaryCode]
    simp [List.reverse_append]
  refine ⟨L₀, hL₀, hMain, ?_, ?_⟩
  · rw [← hAdd, Turing.TM2to1.addBottom_head_fst]
  · have hHead := congrArg Turing.ListBlank.head hMain
    simpa [partrecCompilerTM1MainProj] using hHead

/-- On the binary stack serialization expected by `PartrecToTM2`, the composed
TM0 evaluator halts exactly when the code evaluator is defined. This is a
code-level result, not the chapter's unary tuple/left-of-head I/O convention. -/
private theorem partrecCompilerTM0_dom (c : Turing.ToPartrec.Code) (v : List ℕ)
    [Inhabited Turing.PartrecToTM2.Λ']
    (hstart : (default : Turing.PartrecToTM2.Λ') =
      Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt) :
    (Turing.TM0.eval
      (Turing.TM1to0.tr (Turing.TM2to1.tr Turing.PartrecToTM2.tr))
      (Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main
        (Turing.PartrecToTM2.trList v))).Dom ↔
      (Turing.ToPartrec.Code.eval c v).Dom := by
  rw [Turing.TM1to0.tr_eval]
  have hdom :
      (Turing.TM1.eval (Turing.TM2to1.tr Turing.PartrecToTM2.tr)
        (Turing.TM2to1.trInit Turing.PartrecToTM2.K'.main
          (Turing.PartrecToTM2.trList v))).Dom ↔
        (Turing.TM2.eval Turing.PartrecToTM2.tr Turing.PartrecToTM2.K'.main
          (Turing.PartrecToTM2.trList v)).Dom := by
    simpa only [Turing.PartrecToTM2.Stmt'] using
      (Turing.TM2to1.tr_eval_dom Turing.PartrecToTM2.tr
        Turing.PartrecToTM2.K'.main (Turing.PartrecToTM2.trList v))
  exact hdom.trans (by rw [partrecCompilerTM2_eval c v hstart]; simp)

/-- `Nat.Partrec'` code is already a fixed-vector input code for Mathlib's
TM evaluator; physical unary-tape adapters are a separate obligation. -/
private theorem partrecCompilerCode_exists {k : ℕ}
    {f : List.Vector ℕ k →. ℕ} (hf : Nat.Partrec' f) :
    ∃ c : Turing.ToPartrec.Code, ∀ v : List.Vector ℕ k,
      c.eval v.1 = pure <$> f v :=
  Turing.ToPartrec.Code.exists_code hf

/-- A fixed-vector partial recursive function can be compiled to return the
all-ones binary code of its result, whose tape word is unary. -/
private theorem partrecCompilerUnaryOutputCode_exists {k : ℕ}
    {f : List.Vector ℕ k →. ℕ} (hf : Nat.Partrec' f) :
    ∃ c : Turing.ToPartrec.Code, ∀ v : List.Vector ℕ k,
      c.eval v.1 = pure <$> (f v).map partrecCompilerUnaryCode := by
  have hEncode : Nat.Partrec'
      (fun v : List.Vector ℕ (k + 1) => partrecCompilerUnaryCode v.head) := by
    apply Nat.Partrec'.of_prim
    exact partrecCompilerUnaryCode_primrec.comp Primrec.vector_head
  exact partrecCompilerCode_exists (Nat.Partrec'.map hf hEncode)

private theorem partrecCompilerEncodedFunction_result {k : ℕ}
    {f : List.Vector ℕ k →. ℕ} (input : Fin k → ℕ) (output : ℕ)
    (hresult : f (List.Vector.ofFn input) = Part.some output) :
    ((List.Vector.mOfFn fun i =>
      partrecCompilerUnaryDecodeAt i (partrecCompilerUnaryEncodeVector input)) >>= f).map
        partrecCompilerUnaryCode = Part.some (partrecCompilerUnaryCode output) := by
  have hdecoded :
      List.Vector.mOfFn (fun i =>
        partrecCompilerUnaryDecodeAt i (partrecCompilerUnaryEncodeVector input)) =
        Part.some (List.Vector.ofFn input) := by
    simp [partrecCompilerUnaryDecodeAt_encodeVector]
  rw [hdecoded]
  change Part.map partrecCompilerUnaryCode
      (Part.bind (Part.some (List.Vector.ofFn input)) (fun v => f v)) = _
  rw [Part.bind_some, hresult]
  rfl

/-- Compiler code expects reversed all-one-encoded coordinates and returns an
all-one-encoded output, so only finite symbol transducers are left for physical I/O. -/
private theorem partrecCompilerEncodedCode_exists {k : ℕ}
    {f : List.Vector ℕ k →. ℕ} (hf : Nat.Partrec' f) :
    ∃ c : Turing.ToPartrec.Code, ∀ input : Fin k → ℕ,
      c.eval (partrecCompilerUnaryEncodeVector input).1 =
        pure <$> (((List.Vector.mOfFn fun i =>
          partrecCompilerUnaryDecodeAt i (partrecCompilerUnaryEncodeVector input)) >>= f).map
            partrecCompilerUnaryCode) := by
  obtain ⟨c, hc⟩ := partrecCompilerCode_exists (partrecCompilerEncodedFunction_partrec' hf)
  exact ⟨c, fun input => hc (partrecCompilerUnaryEncodeVector input)⟩

private theorem partrecCompilerEncodedCode_result {k : ℕ}
    {f : List.Vector ℕ k →. ℕ} {c : Turing.ToPartrec.Code}
    (hc : ∀ v : List.Vector ℕ k, c.eval v.1 = pure <$>
      (((List.Vector.mOfFn fun i => partrecCompilerUnaryDecodeAt i v) >>= f).map
        partrecCompilerUnaryCode))
    (input : Fin k → ℕ) (output : ℕ)
    (hresult : f (List.Vector.ofFn input) = Part.some output) :
    c.eval (partrecCompilerUnaryEncodeVector input).1 =
      Part.some [partrecCompilerUnaryCode output] := by
  calc
    c.eval (partrecCompilerUnaryEncodeVector input).1 = pure <$>
        (((List.Vector.mOfFn fun i =>
          partrecCompilerUnaryDecodeAt i (partrecCompilerUnaryEncodeVector input)) >>= f).map
            partrecCompilerUnaryCode) := hc (partrecCompilerUnaryEncodeVector input)
    _ = pure <$> Part.some (partrecCompilerUnaryCode output) :=
      congrArg (fun p : Part ℕ => pure <$> p)
        (partrecCompilerEncodedFunction_result input output hresult)
    _ = Part.some [partrecCompilerUnaryCode output] := rfl
private abbrev partrecCompilerTapeAlphabet :=
  Turing.TM2to1.Γ' Turing.PartrecToTM2.K' (fun _ => Turing.PartrecToTM2.Γ')

private instance partrecCompilerTapeAlphabetFintype : Fintype partrecCompilerTapeAlphabet := by
  letI : Fintype Turing.PartrecToTM2.K' := partrecCompilerStackIndexFintype
  infer_instance

private theorem partrecCompilerTapeAlphabet_card_ge_two :
    2 ≤ Fintype.card partrecCompilerTapeAlphabet := by
  let f : Bool → partrecCompilerTapeAlphabet := fun b =>
    (b, fun _ : Turing.PartrecToTM2.K' => (none : Option Turing.PartrecToTM2.Γ'))
  have hf : Function.Injective f := by
    intro b₁ b₂ h
    exact congrArg Prod.fst h
  have hcard := Fintype.card_le_of_injective f hf
  simpa using hcard

private theorem partrecCompilerTM0LocalMachine_symbolCount_ge_two
    (c : Turing.ToPartrec.Code) [Inhabited Turing.PartrecToTM2.Λ']
    (hstart : (default : Turing.PartrecToTM2.Λ') =
      Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt) :
    2 ≤ (partrecCompilerTM0LocalMachine c hstart).symbolCount := by
  simpa [partrecCompilerTM0LocalMachine, tm0FiniteSupportToLocal, tm0FinToLocal]
    using partrecCompilerTapeAlphabet_card_ge_two

private noncomputable def partrecCompilerTM0LocalEncode
    (c : Turing.ToPartrec.Code) [Inhabited Turing.PartrecToTM2.Λ']
    (hstart : (default : Turing.PartrecToTM2.Λ') =
      Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt) :
    partrecCompilerTapeAlphabet → Fin (partrecCompilerTM0LocalMachine c hstart).symbolCount := by
  classical
  let hΓ : 0 < Fintype.card partrecCompilerTapeAlphabet :=
    Fintype.card_pos_iff.mpr ⟨default⟩
  change partrecCompilerTapeAlphabet → Fin (Fintype.card partrecCompilerTapeAlphabet)
  exact fun cell => fintypePointedMapFin (α := partrecCompilerTapeAlphabet) hΓ cell

private noncomputable def partrecCompilerTM0LocalDecode
    (c : Turing.ToPartrec.Code) [Inhabited Turing.PartrecToTM2.Λ']
    (hstart : (default : Turing.PartrecToTM2.Λ') =
      Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt) :
    Fin (partrecCompilerTM0LocalMachine c hstart).symbolCount → partrecCompilerTapeAlphabet := by
  classical
  let hΓ : 0 < Fintype.card partrecCompilerTapeAlphabet :=
    Fintype.card_pos_iff.mpr ⟨default⟩
  change Fin (Fintype.card partrecCompilerTapeAlphabet) → partrecCompilerTapeAlphabet
  exact fun index => (fintypeEquivFinDefault (α := partrecCompilerTapeAlphabet) hΓ).symm index

private theorem partrecCompilerTM0LocalDecode_encode
    (c : Turing.ToPartrec.Code) [Inhabited Turing.PartrecToTM2.Λ']
    (hstart : (default : Turing.PartrecToTM2.Λ') =
      Turing.PartrecToTM2.trNormal c Turing.PartrecToTM2.Cont'.halt)
    (cell : partrecCompilerTapeAlphabet) :
    partrecCompilerTM0LocalDecode c hstart (partrecCompilerTM0LocalEncode c hstart cell) = cell := by
  classical
  let hΓ : 0 < Fintype.card partrecCompilerTapeAlphabet :=
    Fintype.card_pos_iff.mpr ⟨default⟩
  change (fintypeEquivFinDefault (α := partrecCompilerTapeAlphabet) hΓ).symm
      (fintypeEquivFinDefault (α := partrecCompilerTapeAlphabet) hΓ cell) = cell
  exact (fintypeEquivFinDefault (α := partrecCompilerTapeAlphabet) hΓ).symm_apply_apply cell


private def partrecCompilerTM1StackCell (bottom : Bool)
    (symbol : Turing.PartrecToTM2.Γ') : partrecCompilerTapeAlphabet :=
  (bottom, Function.update (fun _ : Turing.PartrecToTM2.K' => none)
    Turing.PartrecToTM2.K'.main (some symbol))

private def partrecCompilerTM1BottomBlank : partrecCompilerTapeAlphabet :=
  (true, fun _ : Turing.PartrecToTM2.K' => none)

private def partrecCompilerTM1Blank : partrecCompilerTapeAlphabet :=
  (false, fun _ : Turing.PartrecToTM2.K' => none)

private inductive partrecCompilerAdapterState (M : TuringMachine) (k : ℕ) where
  | inputStart
  | writeBottomEmpty
  | writeBottomNonempty (coordinate : Fin k)
  | enterInput (coordinate : Fin k)
  | scanInput (coordinate : Fin k)
  | scanInputRight (coordinate : Fin k)
  | returnToOrigin
  | run (state : Fin M.stateCount)
  | postStart
  | enterOutput
  | scanOutput
  | scanOutputRight
  deriving DecidableEq, Fintype

private instance partrecCompilerAdapterStateInhabited (M : TuringMachine) (k : ℕ) :
    Inhabited (partrecCompilerAdapterState M k) := ⟨.inputStart⟩

private def partrecCompilerAdapterWrite {m : ℕ} (symbol : Fin m) : Fin (m + 2) :=
  ⟨symbol.val, by omega⟩

private def partrecCompilerAdapterMoveLeft (m : ℕ) : Fin (m + 2) :=
  ⟨m, by omega⟩

private def partrecCompilerAdapterMoveRight (m : ℕ) : Fin (m + 2) :=
  ⟨m + 1, by omega⟩

/-- A head-relative transducer: it places the compiler origin just left of the
textbook input, scans the fixed-arity unary tuple into stack symbols, returns to
the bottom marker, runs the compiler there, and emits the unary result leftward. -/
private def partrecCompilerAdapterProgram {k : ℕ} (M : TuringMachine)
    (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet) :
    partrecCompilerAdapterState M k → Fin M.symbolCount →
      Option (Fin (M.symbolCount + 2) × partrecCompilerAdapterState M k) :=
  fun q a =>
    let write (symbol : Fin M.symbolCount)
        (next : partrecCompilerAdapterState M k) :=
      some (partrecCompilerAdapterWrite symbol, next)
    let moveLeft (next : partrecCompilerAdapterState M k) :=
      some (partrecCompilerAdapterMoveLeft M.symbolCount, next)
    let moveRight (next : partrecCompilerAdapterState M k) :=
      some (partrecCompilerAdapterMoveRight M.symbolCount, next)
    match q with
    | .inputStart =>
        if hk : k = 0 then moveLeft .writeBottomEmpty
        else moveLeft (.writeBottomNonempty ⟨0, by omega⟩)
    | .writeBottomEmpty =>
        write (encode partrecCompilerTM1BottomBlank) (.run ⟨0, M.states_nonempty⟩)
    | .writeBottomNonempty coordinate =>
        write (encode (partrecCompilerTM1StackCell true Turing.PartrecToTM2.Γ'.cons))
          (.enterInput coordinate)
    | .enterInput coordinate => moveRight (.scanInput coordinate)
    | .scanInput coordinate =>
        if ha : a = ⟨1, by omega⟩ then
          write (encode (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1))
            (.scanInputRight coordinate)
        else if hnext : coordinate.val + 1 < k then
          write (encode (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.cons))
            (.scanInputRight ⟨coordinate.val + 1, hnext⟩)
        else
          moveLeft .returnToOrigin
    | .scanInputRight coordinate => moveRight (.scanInput coordinate)
    | .returnToOrigin =>
        if (decode a).1 then write a (.run ⟨0, M.states_nonempty⟩)
        else moveLeft .returnToOrigin
    | .run state =>
        match M.instruction state a with
        | some (action, next) => some (action, .run next)
        | none => write a .postStart
    | .postStart => write (blankSymbol M) .enterOutput
    | .enterOutput => moveRight .scanOutput
    | .scanOutput =>
        if (decode a).2 Turing.PartrecToTM2.K'.main =
            some Turing.PartrecToTM2.Γ'.bit1 then
          write ⟨1, by omega⟩ .scanOutputRight
        else
          none
    | .scanOutputRight => moveRight .scanOutput

private theorem partrecCompilerAdapterProgram_inputStart_zero (M : TuringMachine)
    (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (a : Fin M.symbolCount) :
    partrecCompilerAdapterProgram (k := 0) M hM encode decode .inputStart a =
      some (partrecCompilerAdapterMoveLeft M.symbolCount, .writeBottomEmpty) := by
  simp [partrecCompilerAdapterProgram]

private theorem partrecCompilerAdapterProgram_inputStart_succ {k : ℕ}
    (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (hk : 0 < k) (a : Fin M.symbolCount) :
    partrecCompilerAdapterProgram M hM encode decode .inputStart a =
      some (partrecCompilerAdapterMoveLeft M.symbolCount,
        .writeBottomNonempty ⟨0, hk⟩) := by
  simp [partrecCompilerAdapterProgram, Nat.ne_of_gt hk]

private theorem partrecCompilerAdapterProgram_scanInput_stroke {k : ℕ}
    (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet) (j : Fin k) :
    partrecCompilerAdapterProgram M hM encode decode (.scanInput j)
        (⟨1, by omega⟩ : Fin M.symbolCount) =
      some (partrecCompilerAdapterWrite
        (encode (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1)),
        .scanInputRight j) := by
  simp [partrecCompilerAdapterProgram]

private theorem partrecCompilerAdapterProgram_scanInput_separator {k : ℕ}
    (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (j : Fin k) (a : Fin M.symbolCount)
    (hstroke : a ≠ (⟨1, by omega⟩ : Fin M.symbolCount))
    (hnext : j.val + 1 < k) :
    partrecCompilerAdapterProgram M hM encode decode (.scanInput j) a =
      some (partrecCompilerAdapterWrite
        (encode (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.cons)),
        .scanInputRight ⟨j.val + 1, hnext⟩) := by
  simp [partrecCompilerAdapterProgram, hstroke, hnext]

private theorem partrecCompilerAdapterProgram_scanInput_finalBlank {k : ℕ}
    (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (j : Fin k) (a : Fin M.symbolCount)
    (hstroke : a ≠ (⟨1, by omega⟩ : Fin M.symbolCount))
    (hlast : j.val + 1 = k) :
    partrecCompilerAdapterProgram M hM encode decode (.scanInput j) a =
      some (partrecCompilerAdapterMoveLeft M.symbolCount, .returnToOrigin) := by
  simp [partrecCompilerAdapterProgram, hstroke, hlast]

private theorem partrecCompilerAdapterProgram_scanInputRight {k : ℕ}
    (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (j : Fin k) (a : Fin M.symbolCount) :
    partrecCompilerAdapterProgram M hM encode decode (.scanInputRight j) a =
      some (partrecCompilerAdapterMoveRight M.symbolCount, .scanInput j) := by
  simp [partrecCompilerAdapterProgram]

private theorem partrecCompilerAdapterProgram_return_bottom {k : ℕ}
    (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (a : Fin M.symbolCount) (hbottom : (decode a).1 = true) :
    partrecCompilerAdapterProgram M hM encode decode .returnToOrigin a =
      some (partrecCompilerAdapterWrite a, .run (M := M) (k := k) ⟨0, M.states_nonempty⟩) := by
  simp [partrecCompilerAdapterProgram, hbottom]

private theorem partrecCompilerAdapterProgram_return_left {k : ℕ}
    (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (a : Fin M.symbolCount) (hnotbottom : (decode a).1 = false) :
    partrecCompilerAdapterProgram M hM encode decode .returnToOrigin a =
      some (partrecCompilerAdapterMoveLeft M.symbolCount, .returnToOrigin (M := M) (k := k)) := by
  simp [partrecCompilerAdapterProgram, hnotbottom]

private theorem partrecCompilerAdapterProgram_run_halts {k : ℕ}
    (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (q : Fin M.stateCount) (a : Fin M.symbolCount)
    (hhalt : M.instruction q a = none) :
    partrecCompilerAdapterProgram M hM encode decode (.run q) a =
      some (partrecCompilerAdapterWrite a, .postStart (M := M) (k := k)) := by
  simp [partrecCompilerAdapterProgram, hhalt]

private theorem partrecCompilerAdapterProgram_scanOutput_bit {k : ℕ}
    (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (a : Fin M.symbolCount)
    (hbit : (decode a).2 Turing.PartrecToTM2.K'.main =
      some Turing.PartrecToTM2.Γ'.bit1) :
    partrecCompilerAdapterProgram M hM encode decode
        (.scanOutput (M := M) (k := k)) a =
      some (partrecCompilerAdapterWrite ⟨1, by omega⟩, .scanOutputRight (M := M) (k := k)) := by
  simp [partrecCompilerAdapterProgram, hbit]

private theorem partrecCompilerAdapterProgram_scanOutput_halts {k : ℕ}
    (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (a : Fin M.symbolCount)
    (hnotbit : (decode a).2 Turing.PartrecToTM2.K'.main ≠
      some Turing.PartrecToTM2.Γ'.bit1) :
    partrecCompilerAdapterProgram M hM encode decode
        (.scanOutput (M := M) (k := k)) a = none := by
  simp [partrecCompilerAdapterProgram, hnotbit]

private theorem partrecCompilerAdapterProgram_scanOutputRight {k : ℕ}
    (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (a : Fin M.symbolCount) :
    partrecCompilerAdapterProgram M hM encode decode
        (.scanOutputRight (M := M) (k := k)) a =
      some (partrecCompilerAdapterMoveRight M.symbolCount, .scanOutput (M := M) (k := k)) := by
  simp [partrecCompilerAdapterProgram]


private noncomputable def partrecCompilerAdapterStateEquiv {k : ℕ} (M : TuringMachine) :
    partrecCompilerAdapterState M k ≃ Fin (Fintype.card (partrecCompilerAdapterState M k)) := by
  classical
  have hQ : 0 < Fintype.card (partrecCompilerAdapterState M k) :=
    Fintype.card_pos_iff.mpr ⟨default⟩
  exact fintypeEquivFinDefault hQ

/-- The abstract adapter state `inputStart` is the local machine's initial state. -/
private theorem partrecCompilerAdapterStateEquiv_inputStart {k : ℕ} (M : TuringMachine) :
    partrecCompilerAdapterStateEquiv M (.inputStart : partrecCompilerAdapterState M k) =
      ⟨0, Fintype.card_pos_iff.mpr ⟨default⟩⟩ := by
  exact fintypeEquivFinDefault_default _
private noncomputable def partrecCompilerAdapterMachine {k : ℕ}
    (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet) : TuringMachine := by
  classical
  let Q := partrecCompilerAdapterState M k
  letI : Inhabited Q := ⟨.inputStart⟩
  have hQ : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨default⟩
  letI : Inhabited (Fin (Fintype.card Q)) := ⟨⟨0, hQ⟩⟩
  let e := partrecCompilerAdapterStateEquiv (k := k) M
  exact
    { stateCount := Fintype.card Q
      symbolCount := M.symbolCount
      states_nonempty := hQ
      symbols_nonempty := M.symbols_nonempty
      instruction := fun state symbol =>
        (partrecCompilerAdapterProgram M hM encode decode (e.symm state) symbol).map
          fun (action, next) => (action, e next) }

private theorem partrecCompilerAdapterMachine_instruction {k : ℕ}
    (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (q : partrecCompilerAdapterState M k) (a : Fin M.symbolCount) :
    (partrecCompilerAdapterMachine M hM encode decode).instruction
        (partrecCompilerAdapterStateEquiv M q) a =
      (partrecCompilerAdapterProgram M hM encode decode q a).map
        (fun (action, next) => (action, partrecCompilerAdapterStateEquiv M next)) := by
  change (partrecCompilerAdapterProgram M hM encode decode
      ((partrecCompilerAdapterStateEquiv M).symm (partrecCompilerAdapterStateEquiv M q)) a).map _ = _
  rw [(partrecCompilerAdapterStateEquiv M).symm_apply_apply]
  rfl

private noncomputable def partrecCompilerAdapterConfig {k : ℕ} (M : TuringMachine)
    (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (q : partrecCompilerAdapterState M k)
    (left : List (Fin M.symbolCount)) (head : Fin M.symbolCount)
    (right : List (Fin M.symbolCount)) :
    Configuration (partrecCompilerAdapterMachine (k := k) M hM encode decode) :=
  ⟨partrecCompilerAdapterStateEquiv M q, left, head, right⟩


private noncomputable def partrecCompilerAdapterRunConfig {k : ℕ}
    (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (c : Configuration M) :
    Configuration (partrecCompilerAdapterMachine (k := k) M hM encode decode) :=
  partrecCompilerAdapterConfig M hM encode decode (.run c.state) c.left c.head c.right

private theorem partrecCompilerAdapterRunStep {k : ℕ} (M : TuringMachine)
    (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (c c' : Configuration M) (hstep : tmStep M c = some c') :
    tmStep (partrecCompilerAdapterMachine (k := k) M hM encode decode)
      (partrecCompilerAdapterRunConfig (k := k) M hM encode decode c) =
    some (partrecCompilerAdapterRunConfig (k := k) M hM encode decode c') := by
  have hcount :
      (partrecCompilerAdapterMachine (k := k) M hM encode decode).symbolCount = M.symbolCount := rfl
  have hhead (l : List (Fin M.symbolCount)) :
      l.head?.getD (blankSymbol M) = l.headD (blankSymbol M) := by
    cases l <;> rfl
  cases hinstr : M.instruction c.state c.head with
  | none => simp [tmStep, hinstr] at hstep
  | some result =>
      rcases result with ⟨action, nextState⟩
      by_cases hwrite : action.val < M.symbolCount
      · have hc' : c' = ⟨nextState, c.left, ⟨action.val, hwrite⟩, c.right⟩ := by
          simpa [tmStep, hinstr, hwrite] using hstep.symm
        subst c'
        have hinstrAdapter := partrecCompilerAdapterMachine_instruction (k := k) M hM encode decode
          (.run (M := M) (k := k) c.state) c.head
        simp only [tmStep, partrecCompilerAdapterRunConfig, partrecCompilerAdapterConfig]
        rw [hinstrAdapter]
        simp [partrecCompilerAdapterProgram, hinstr, hwrite, hcount]
        rfl
      · by_cases hleft : action.val = M.symbolCount
        · have hc' : c' = ⟨nextState, c.left.tail, c.left.headD (blankSymbol M),
              c.head :: c.right⟩ := by
            simpa [tmStep, hinstr, hwrite, hleft, blankSymbol] using hstep.symm
          subst c'
          have hinstrAdapter := partrecCompilerAdapterMachine_instruction (k := k) M hM encode decode
            (.run (M := M) (k := k) c.state) c.head
          simp only [tmStep, partrecCompilerAdapterRunConfig, partrecCompilerAdapterConfig]
          rw [hinstrAdapter]
          simp [partrecCompilerAdapterProgram, hinstr, hwrite, hleft, blankSymbol, hcount, hhead]
          cases c.left <;> rfl
        · have hc' : c' = ⟨nextState, c.head :: c.left,
              c.right.headD (blankSymbol M), c.right.tail⟩ := by
            simpa [tmStep, hinstr, hwrite, hleft, blankSymbol] using hstep.symm
          subst c'
          have hinstrAdapter := partrecCompilerAdapterMachine_instruction (k := k) M hM encode decode
            (.run (M := M) (k := k) c.state) c.head
          simp only [tmStep, partrecCompilerAdapterRunConfig, partrecCompilerAdapterConfig]
          rw [hinstrAdapter]
          simp [partrecCompilerAdapterProgram, hinstr, hwrite, hleft, blankSymbol, hcount, hhead]
          cases c.right <;> rfl

private theorem partrecCompilerAdapterWriteStep {k : ℕ} (M : TuringMachine)
    (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    {q next : partrecCompilerAdapterState M k}
    {left right : List (Fin M.symbolCount)} {head symbol : Fin M.symbolCount}
    (hprog : partrecCompilerAdapterProgram M hM encode decode q head =
      some (partrecCompilerAdapterWrite symbol, next)) :
    tmStep (partrecCompilerAdapterMachine M hM encode decode)
      (partrecCompilerAdapterConfig M hM encode decode q left head right) =
    some (partrecCompilerAdapterConfig M hM encode decode next left symbol right) := by
  have hval : symbol.val < M.symbolCount := symbol.isLt
  cases symbol
  have hcount :
      (partrecCompilerAdapterMachine (k := k) M hM encode decode).symbolCount = M.symbolCount := rfl
  simp [tmStep, partrecCompilerAdapterConfig, partrecCompilerAdapterMachine_instruction,
    hprog, partrecCompilerAdapterWrite, hcount, hval]
  rfl

private theorem partrecCompilerAdapterMoveLeftStep {k : ℕ} (M : TuringMachine)
    (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    {q next : partrecCompilerAdapterState M k}
    {left right : List (Fin M.symbolCount)} {head : Fin M.symbolCount}
    (hprog : partrecCompilerAdapterProgram M hM encode decode q head =
      some (partrecCompilerAdapterMoveLeft M.symbolCount, next)) :
    tmStep (partrecCompilerAdapterMachine M hM encode decode)
      (partrecCompilerAdapterConfig M hM encode decode q left head right) =
    some (partrecCompilerAdapterConfig M hM encode decode next left.tail
      (left.headD (blankSymbol M)) (head :: right)) := by
  have hcount :
      (partrecCompilerAdapterMachine (k := k) M hM encode decode).symbolCount = M.symbolCount := rfl
  have hblank : blankSymbol (partrecCompilerAdapterMachine (k := k) M hM encode decode) =
      blankSymbol M := by
    apply Fin.ext
    rfl
  simp [tmStep, partrecCompilerAdapterConfig, partrecCompilerAdapterMachine_instruction,
    hprog, partrecCompilerAdapterMoveLeft, hcount, hblank]
  cases left <;> rfl

private theorem partrecCompilerAdapterMoveRightStep {k : ℕ} (M : TuringMachine)
    (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    {q next : partrecCompilerAdapterState M k}
    {left right : List (Fin M.symbolCount)} {head : Fin M.symbolCount}
    (hprog : partrecCompilerAdapterProgram M hM encode decode q head =
      some (partrecCompilerAdapterMoveRight M.symbolCount, next)) :
    tmStep (partrecCompilerAdapterMachine M hM encode decode)
      (partrecCompilerAdapterConfig M hM encode decode q left head right) =
    some (partrecCompilerAdapterConfig M hM encode decode next (head :: left)
      (right.headD (blankSymbol M)) right.tail) := by
  have hcount :
      (partrecCompilerAdapterMachine (k := k) M hM encode decode).symbolCount = M.symbolCount := rfl
  have hblank : blankSymbol (partrecCompilerAdapterMachine (k := k) M hM encode decode) =
      blankSymbol M := by
    apply Fin.ext
    rfl
  simp [tmStep, partrecCompilerAdapterConfig, partrecCompilerAdapterMachine_instruction,
    hprog, partrecCompilerAdapterMoveRight, hcount, hblank]

  cases right <;> rfl

private def configurationState (M : TuringMachine) (c : Configuration M) : Fin M.stateCount :=
  (configurationEquiv M c).1

private def configurationLeft (M : TuringMachine) (c : Configuration M) :
    List (Fin M.symbolCount) :=
  (configurationEquiv M c).2.1

private def configurationHead (M : TuringMachine) (c : Configuration M) : Fin M.symbolCount :=
  (configurationEquiv M c).2.2.1

private def configurationRight (M : TuringMachine) (c : Configuration M) :
    List (Fin M.symbolCount) :=
  (configurationEquiv M c).2.2.2

private theorem configurationEquiv_primrec (M : TuringMachine) :
    Primrec (configurationEquiv M) := by
  exact Primrec.of_equiv

private theorem configurationEquiv_symm_primrec (M : TuringMachine) :
    Primrec (configurationEquiv M).symm := by
  exact Primrec.of_equiv_symm

private theorem configurationState_primrec (M : TuringMachine) :
    Primrec (configurationState M) := by
  exact Primrec.fst.comp (configurationEquiv_primrec M)

private theorem configurationLeft_primrec (M : TuringMachine) :
    Primrec (configurationLeft M) := by
  exact Primrec.fst.comp (Primrec.snd.comp (configurationEquiv_primrec M))

private theorem configurationHead_primrec (M : TuringMachine) :
    Primrec (configurationHead M) := by
  exact Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (configurationEquiv_primrec M)))

private theorem configurationRight_primrec (M : TuringMachine) :
    Primrec (configurationRight M) := by
  exact Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (configurationEquiv_primrec M)))

private def instructionTable (M : TuringMachine) :
    Fin M.stateCount × Fin M.symbolCount →
      Option (Fin (M.symbolCount + 2) × Fin M.stateCount) :=
  fun p => M.instruction p.1 p.2

private theorem instructionTable_primrec (M : TuringMachine) :
    Primrec (instructionTable M) := by
  unfold instructionTable
  exact Primrec.dom_finite _

private def actionIsWrite (M : TuringMachine) : Fin (M.symbolCount + 2) → Bool :=
  fun action => decide (action.val < M.symbolCount)

private def actionIsLeft (M : TuringMachine) : Fin (M.symbolCount + 2) → Bool :=
  fun action => decide (action.val = M.symbolCount)

private def actionWriteSymbol (M : TuringMachine) (action : Fin (M.symbolCount + 2)) :
    Fin M.symbolCount :=
  if h : action.val < M.symbolCount then ⟨action.val, h⟩ else blankSymbol M

private theorem actionIsWrite_primrec (M : TuringMachine) :
    Primrec (actionIsWrite M) :=
  Primrec.dom_finite _

private theorem actionIsLeft_primrec (M : TuringMachine) :
    Primrec (actionIsLeft M) :=
  Primrec.dom_finite _

private theorem actionWriteSymbol_primrec (M : TuringMachine) :
    Primrec (actionWriteSymbol M) :=
  Primrec.dom_finite _

private theorem listHeadD_primrec {α : Type*} [Primcodable α] (d : α) :
    Primrec (fun l : List α => l.headD d) := by
  refine (Primrec₂.comp Primrec.option_getD Primrec.list_head? (Primrec.const d)).of_eq ?_
  intro l
  cases l <;> rfl

private def instructionWrite (M : TuringMachine)
    (p : Configuration M × (Fin (M.symbolCount + 2) × Fin M.stateCount)) :
    Configuration M :=
  (configurationEquiv M).symm
    (p.2.2, (configurationLeft M p.1,
      (actionWriteSymbol M p.2.1, configurationRight M p.1)))

private theorem instructionWrite_primrec (M : TuringMachine) :
    Primrec (instructionWrite M) := by
  have hState : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hLeft : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) => configurationLeft M p.1) :=
    (configurationLeft_primrec M).comp Primrec.fst
  have hWritten : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) => actionWriteSymbol M p.2.1) :=
    (actionWriteSymbol_primrec M).comp (Primrec.fst.comp Primrec.snd)
  have hRight : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) => configurationRight M p.1) :=
    (configurationRight_primrec M).comp Primrec.fst
  have hHeadRight : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) =>
        (actionWriteSymbol M p.2.1, configurationRight M p.1)) :=
    Primrec.pair hWritten hRight
  have hLeftHeadRight : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) =>
        (configurationLeft M p.1,
          (actionWriteSymbol M p.2.1, configurationRight M p.1))) :=
    Primrec.pair hLeft hHeadRight
  exact (configurationEquiv_symm_primrec M).comp (Primrec.pair hState hLeftHeadRight)

private def instructionMoveLeft (M : TuringMachine)
    (p : Configuration M × (Fin (M.symbolCount + 2) × Fin M.stateCount)) :
    Configuration M :=
  (configurationEquiv M).symm
    (p.2.2, ((configurationLeft M p.1).tail,
      ((configurationLeft M p.1).headD (blankSymbol M),
        (configurationHead M p.1 :: configurationRight M p.1))))

private theorem instructionMoveLeft_primrec (M : TuringMachine) :
    Primrec (instructionMoveLeft M) := by
  have hState : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hLeft : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) => configurationLeft M p.1) :=
    (configurationLeft_primrec M).comp Primrec.fst
  have hTail : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) => (configurationLeft M p.1).tail) :=
    Primrec.list_tail.comp hLeft
  have hScanned : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) =>
        (configurationLeft M p.1).headD (blankSymbol M)) :=
    (listHeadD_primrec (blankSymbol M)).comp hLeft
  have hHead : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) => configurationHead M p.1) :=
    (configurationHead_primrec M).comp Primrec.fst
  have hRight : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) => configurationRight M p.1) :=
    (configurationRight_primrec M).comp Primrec.fst
  have hRight' : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) =>
        configurationHead M p.1 :: configurationRight M p.1) :=
    Primrec₂.comp Primrec.list_cons hHead hRight
  have hHeadRight : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) =>
        ((configurationLeft M p.1).headD (blankSymbol M),
          configurationHead M p.1 :: configurationRight M p.1)) :=
    Primrec.pair hScanned hRight'
  have hLeftHeadRight : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) =>
        ((configurationLeft M p.1).tail,
          ((configurationLeft M p.1).headD (blankSymbol M),
            configurationHead M p.1 :: configurationRight M p.1))) :=
    Primrec.pair hTail hHeadRight
  exact (configurationEquiv_symm_primrec M).comp (Primrec.pair hState hLeftHeadRight)

private def instructionMoveRight (M : TuringMachine)
    (p : Configuration M × (Fin (M.symbolCount + 2) × Fin M.stateCount)) :
    Configuration M :=
  (configurationEquiv M).symm
    (p.2.2, (configurationHead M p.1 :: configurationLeft M p.1,
      ((configurationRight M p.1).headD (blankSymbol M),
        (configurationRight M p.1).tail)))

private theorem instructionMoveRight_primrec (M : TuringMachine) :
    Primrec (instructionMoveRight M) := by
  have hState : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) => p.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hLeft : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) => configurationLeft M p.1) :=
    (configurationLeft_primrec M).comp Primrec.fst
  have hHead : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) => configurationHead M p.1) :=
    (configurationHead_primrec M).comp Primrec.fst
  have hLeft' : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) =>
        configurationHead M p.1 :: configurationLeft M p.1) :=
    Primrec₂.comp Primrec.list_cons hHead hLeft
  have hRight : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) => configurationRight M p.1) :=
    (configurationRight_primrec M).comp Primrec.fst
  have hScanned : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) =>
        (configurationRight M p.1).headD (blankSymbol M)) :=
    (listHeadD_primrec (blankSymbol M)).comp hRight
  have hTail : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) => (configurationRight M p.1).tail) :=
    Primrec.list_tail.comp hRight
  have hLeftHead : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) =>
        (configurationHead M p.1 :: configurationLeft M p.1,
          (configurationRight M p.1).headD (blankSymbol M))) :=
    Primrec.pair hLeft' hScanned
  have hArgs : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) =>
        (configurationHead M p.1 :: configurationLeft M p.1,
          ((configurationRight M p.1).headD (blankSymbol M),
            (configurationRight M p.1).tail))) :=
    Primrec.pair hLeft' (Primrec.pair hScanned hTail)
  exact (configurationEquiv_symm_primrec M).comp (Primrec.pair hState hArgs)

private def applyInstruction (M : TuringMachine)
    (p : Configuration M × (Fin (M.symbolCount + 2) × Fin M.stateCount)) :
    Configuration M :=
  cond (actionIsWrite M p.2.1) (instructionWrite M p)
    (cond (actionIsLeft M p.2.1) (instructionMoveLeft M p) (instructionMoveRight M p))

private theorem applyInstruction_primrec (M : TuringMachine) :
    Primrec (applyInstruction M) := by
  have hAction : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hWrite := (actionIsWrite_primrec M).comp hAction
  have hLeft := (actionIsLeft_primrec M).comp hAction
  exact Primrec.cond hWrite (instructionWrite_primrec M)
    (Primrec.cond hLeft (instructionMoveLeft_primrec M) (instructionMoveRight_primrec M))

private theorem tmStep_primrec (M : TuringMachine) : Primrec (tmStep M) := by
  have hInput : Primrec (fun c : Configuration M =>
      (configurationState M c, configurationHead M c)) :=
    Primrec.pair (configurationState_primrec M) (configurationHead_primrec M)
  have hInstruction : Primrec (fun c : Configuration M =>
      instructionTable M (configurationState M c, configurationHead M c)) :=
    (instructionTable_primrec M).comp hInput
  have hSome : Primrec (fun p : Configuration M ×
      (Fin (M.symbolCount + 2) × Fin M.stateCount) => some (applyInstruction M p)) :=
    Primrec.option_some.comp (applyInstruction_primrec M)
  have hSome₂ : Primrec₂ (fun c i => some (applyInstruction M (c, i))) :=
    hSome.to₂
  refine (Primrec.option_casesOn hInstruction (Primrec.const none) hSome₂).of_eq ?_
  intro c
  change Option.casesOn (M.instruction c.state c.head) none
    (fun i => some (applyInstruction M (c, i))) = tmStep M c
  cases hinstr : M.instruction c.state c.head with
  | none => simp [tmStep, hinstr]
  | some instruction =>
      rcases instruction with ⟨action, nextState⟩
      by_cases hwrite : action.val < M.symbolCount
      · simp [tmStep, hinstr, applyInstruction, actionIsWrite, actionIsLeft,
          instructionWrite, instructionMoveLeft, instructionMoveRight, actionWriteSymbol,
          configurationEquiv, configurationLeft, configurationHead, configurationRight, hwrite]
      · by_cases hleft : action.val = M.symbolCount
        · simp [tmStep, hinstr, applyInstruction, actionIsWrite, actionIsLeft,
            instructionWrite, instructionMoveLeft, instructionMoveRight, actionWriteSymbol,
            configurationEquiv, configurationLeft, configurationHead, configurationRight, hwrite, hleft]
        · simp [tmStep, hinstr, applyInstruction, actionIsWrite, actionIsLeft,
            instructionWrite, instructionMoveLeft, instructionMoveRight, actionWriteSymbol,
            configurationEquiv, configurationLeft, configurationHead, configurationRight, hwrite, hleft]

private def tmStepD (M : TuringMachine) (c : Configuration M) : Configuration M :=
  (tmStep M c).getD c

private theorem tmStepD_primrec (M : TuringMachine) : Primrec (tmStepD M) := by
  exact (Primrec₂.comp Primrec.option_getD (tmStep_primrec M) Primrec.id).of_eq fun _ => rfl

private def tmRun (M : TuringMachine) (p : Configuration M × ℕ) : Configuration M :=
  Nat.rec p.1 (fun _ c => tmStepD M c) p.2

private theorem tmRun_primrec (M : TuringMachine) : Primrec (tmRun M) := by
  have hStep : Primrec₂ (fun (_ : Configuration M × ℕ) (q : ℕ × Configuration M) =>
      tmStepD M q.2) := by
    change Primrec (fun p : (Configuration M × ℕ) × (ℕ × Configuration M) =>
      tmStepD M p.2.2)
    exact (tmStepD_primrec M).comp (Primrec.snd.comp Primrec.snd)
  exact (Primrec.nat_rec' Primrec.snd Primrec.fst hStep).of_eq fun p => rfl

private theorem tmRun_succ (M : TuringMachine) (start : Configuration M) (n : ℕ) :
    tmRun M (start, n + 1) = tmStepD M (tmRun M (start, n)) :=
  rfl

private theorem tmRun_succ_left (M : TuringMachine) (start : Configuration M) (n : ℕ) :
    tmRun M (start, n + 1) = tmRun M (tmStepD M start, n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      calc
        tmRun M (start, (n + 1) + 1) = tmStepD M (tmRun M (start, n + 1)) :=
          tmRun_succ M start (n + 1)
        _ = tmStepD M (tmRun M (tmStepD M start, n)) := by rw [ih]
        _ = tmRun M (tmStepD M start, n + 1) :=
          (tmRun_succ M (tmStepD M start) n).symm

def initialConfiguration (M : TuringMachine) (input : List (Fin M.symbolCount)) : Configuration M :=
  ⟨⟨0, M.states_nonempty⟩, [], input.headD (blankSymbol M), input.tail⟩

private theorem initialConfiguration_primrec (M : TuringMachine) :
    Primrec (initialConfiguration M) := by
  have hState : Primrec (fun _ : List (Fin M.symbolCount) =>
      (⟨0, M.states_nonempty⟩ : Fin M.stateCount)) :=
    Primrec.const _
  have hLeft : Primrec (fun _ : List (Fin M.symbolCount) => ([] : List (Fin M.symbolCount))) :=
    Primrec.const _
  have hHead : Primrec (fun input : List (Fin M.symbolCount) =>
      input.headD (blankSymbol M)) :=
    listHeadD_primrec (blankSymbol M)
  have hRight : Primrec (fun input : List (Fin M.symbolCount) => input.tail) :=
    Primrec.list_tail
  have hFields : Primrec (fun input : List (Fin M.symbolCount) =>
      ((⟨0, M.states_nonempty⟩ : Fin M.stateCount), ([], (input.headD (blankSymbol M), input.tail)))) :=
    Primrec.pair hState (Primrec.pair hLeft (Primrec.pair hHead hRight))
  exact ((configurationEquiv_symm_primrec M).comp hFields).of_eq fun _ => rfl

inductive FiniteComputation (M : TuringMachine) : Configuration M → List (Configuration M) → Prop
  | singleton (c) : FiniteComputation M c [c]
  | step {c c' cs} : tmStep M c = some c' → FiniteComputation M c' cs →
      FiniteComputation M c (c :: cs)

def InfiniteComputation (M : TuringMachine) (start : Configuration M)
    (seq : ℕ → Configuration M) : Prop :=
  seq 0 = start ∧ ∀ t, tmStep M (seq t) = some (seq (t + 1))

/-- A computation is either a finite trace or an infinite successor sequence from its start configuration. -/
@[book_ref "ch05-def-computation"]
def Computation (M : TuringMachine) (start : Configuration M) : Prop :=
  (∃ trace, FiniteComputation M start trace) ∨
    ∃ seq, InfiniteComputation M start seq

def unaryIncrementer : TuringMachine where
  stateCount := 3
  symbolCount := 2
  states_nonempty := by omega
  symbols_nonempty := by omega
  instruction := fun q a =>
    if hq : q.val = 0 then
      if ha : a.val = 1 then
        some (⟨3, by omega⟩, ⟨0, by omega⟩)
      else
        some (⟨1, by omega⟩, ⟨1, by omega⟩)
    else if h : q.val = 1 ∧ a.val = 1 then
      some (⟨3, by omega⟩, ⟨2, by omega⟩)
    else none

def incrementerBlank : Fin 2 := ⟨0, by omega⟩
def incrementerStroke : Fin 2 := ⟨1, by omega⟩
def incrementerState0 : Fin 3 := ⟨0, by omega⟩
def incrementerState1 : Fin 3 := ⟨1, by omega⟩
def incrementerState2 : Fin 3 := ⟨2, by omega⟩

def incStart : Configuration unaryIncrementer :=
  initialConfiguration unaryIncrementer [incrementerStroke, incrementerStroke]
def incAfterFirst : Configuration unaryIncrementer :=
  ⟨incrementerState0, [incrementerStroke], incrementerStroke, []⟩
def incAfterSecond : Configuration unaryIncrementer :=
  ⟨incrementerState0, [incrementerStroke, incrementerStroke], incrementerBlank, []⟩
def incAfterThird : Configuration unaryIncrementer :=
  ⟨incrementerState1, [incrementerStroke, incrementerStroke], incrementerStroke, []⟩
def incHalt : Configuration unaryIncrementer :=
  ⟨incrementerState2, [incrementerStroke, incrementerStroke, incrementerStroke], incrementerBlank, []⟩

/-- The prescribed unary incrementer trace on input two, ending with three strokes left of the head. -/
@[book_ref "ch05-ex-tm-trace"]
theorem unaryIncrementer_trace :
    tmStep unaryIncrementer incStart = some incAfterFirst ∧
      tmStep unaryIncrementer incAfterFirst = some incAfterSecond ∧
      tmStep unaryIncrementer incAfterSecond = some incAfterThird ∧
      tmStep unaryIncrementer incAfterThird = some incHalt ∧
      tmStep unaryIncrementer incHalt = none := by
  decide

/-- The stroke symbol used in unary input and output encodings. -/
def unaryStroke (M : TuringMachine) (hM : 2 ≤ M.symbolCount) : Fin M.symbolCount :=
  ⟨1, by omega⟩

/-- A natural number encoded as a string of unary strokes. -/
def unaryStrokes (M : TuringMachine) (hM : 2 ≤ M.symbolCount) (n : ℕ) :
    List (Fin M.symbolCount) :=
  List.replicate n (unaryStroke M hM)

private theorem unaryStrokes_primrec (M : TuringMachine) (hM : 2 ≤ M.symbolCount) :
    Primrec (unaryStrokes M hM) := by
  have hCons : Primrec₂ (fun (_ : ℕ) (p : ℕ × List (Fin M.symbolCount)) =>
      unaryStroke M hM :: p.2) := by
    change Primrec (fun p : ℕ × (ℕ × List (Fin M.symbolCount)) =>
      unaryStroke M hM :: p.2.2)
    exact Primrec₂.comp Primrec.list_cons (Primrec.const _)
      (Primrec.snd.comp Primrec.snd)
  have hRep : Primrec (fun n : ℕ =>
      Nat.rec (motive := fun _ : ℕ => List (Fin M.symbolCount)) []
        (fun _ ih => unaryStroke M hM :: ih) n) :=
    Primrec.nat_rec' Primrec.id (Primrec.const _) hCons
  exact hRep.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [unaryStrokes, List.replicate_succ, ih]

/-- A tuple is encoded by unary blocks separated by one blank symbol. -/
def unaryTupleInput (M : TuringMachine) (hM : 2 ≤ M.symbolCount) :
    List ℕ → List (Fin M.symbolCount)
  | [] => []
  | [n] => unaryStrokes M hM n
  | n :: m :: xs => unaryStrokes M hM n ++ (blankSymbol M :: unaryTupleInput M hM (m :: xs))

private theorem unaryTupleInput_length (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (input : List ℕ) :
    (unaryTupleInput M hM input).length = input.sum + input.length - 1 := by
  induction input with
  | nil => simp [unaryTupleInput]
  | cons n input ih =>
      cases input with
      | nil => simp [unaryTupleInput, unaryStrokes]
      | cons m input =>
          simp only [unaryTupleInput, unaryStrokes, List.length_append,
            List.length_replicate, List.length_cons, List.sum_cons]
          rw [ih]
          simp only [List.sum_cons, List.length_cons]
          omega

private theorem unaryTupleInput_ofFn_length (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    {k : ℕ} (input : Fin k → ℕ) :
    (unaryTupleInput M hM (List.ofFn input)).length = (List.ofFn input).sum + k - 1 := by
  simpa [List.length_ofFn] using unaryTupleInput_length M hM (List.ofFn input)

/-- The output is the number of consecutive unary strokes immediately to the left of the head. -/
def unaryOutput (M : TuringMachine) (c : Configuration M) : ℕ :=
  (c.left.takeWhile (fun a => a.val == 1)).length

private theorem unaryOutput_primrec (M : TuringMachine) : Primrec (unaryOutput M) := by
  have hStroke : Primrec (fun a : Fin M.symbolCount => a.val == 1) :=
    Primrec.dom_finite _
  have hTake : Primrec (fun c : Configuration M =>
      configurationLeft M c |>.takeWhile (fun a => a.val == 1)) :=
    (Primrec.list_takeWhile hStroke).comp (configurationLeft_primrec M)
  exact (Primrec.list_length.comp hTake).of_eq fun _ => rfl

private theorem unaryStart_primrec (M : TuringMachine) (hM : 2 ≤ M.symbolCount) :
    Primrec (fun n : ℕ => initialConfiguration M (unaryStrokes M hM n)) :=
  (initialConfiguration_primrec M).comp (unaryStrokes_primrec M hM)

/-- A finite machine run which ends in a configuration with no next transition. -/
inductive HaltingComputation (M : TuringMachine) : Configuration M → Configuration M → Prop
  | halt {c} : tmStep M c = none → HaltingComputation M c c
  | step {c c' final} : tmStep M c = some c' → HaltingComputation M c' final →
      HaltingComputation M c final

private inductive TMReaches (M : TuringMachine) : Configuration M → Configuration M → Prop
  | refl (c) : TMReaches M c c
  | step {c c' final} : tmStep M c = some c' → TMReaches M c' final →
      TMReaches M c final

private theorem tmReaches_trans {M : TuringMachine} {a b c : Configuration M}
    (h₁ : TMReaches M a b) (h₂ : TMReaches M b c) : TMReaches M a c := by
  induction h₁ with
  | refl => exact h₂
  | step hstep _ ih => exact TMReaches.step hstep (ih h₂)

private theorem partrecCompilerAdapterRunToPostStart {k : ℕ} (M : TuringMachine)
    (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    {start final : Configuration M} (h : HaltingComputation M start final) :
    TMReaches (partrecCompilerAdapterMachine (k := k) M hM encode decode)
      (partrecCompilerAdapterRunConfig (k := k) M hM encode decode start)
      (partrecCompilerAdapterConfig (k := k) M hM encode decode
        (.postStart (M := M) (k := k)) final.left final.head final.right) := by
  induction h with
  | @halt c hstop =>
      have hhalt : M.instruction c.state c.head = none := by
        cases hinstr : M.instruction c.state c.head with
        | none => rfl
        | some result =>
            simp only [tmStep, hinstr] at hstop
            split_ifs at hstop <;> cases hstop
      have hprog := partrecCompilerAdapterProgram_run_halts (k := k) M hM encode decode
        c.state c.head hhalt
      have hstep : tmStep (partrecCompilerAdapterMachine (k := k) M hM encode decode)
          (partrecCompilerAdapterRunConfig (k := k) M hM encode decode c) =
        some (partrecCompilerAdapterConfig (k := k) M hM encode decode
          (.postStart (M := M) (k := k)) c.left c.head c.right) := by
        unfold partrecCompilerAdapterRunConfig
        exact partrecCompilerAdapterWriteStep M hM encode decode hprog
      exact TMReaches.step hstep (TMReaches.refl _)
  | @step start next final hstep hrest ih =>
      exact TMReaches.step
        (partrecCompilerAdapterRunStep (k := k) M hM encode decode start next hstep) ih

private def partrecCompilerAdapterInputBlocks : List ℕ → List partrecCompilerTapeAlphabet
  | [] => []
  | [n] => List.replicate n
      (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1)
  | n :: m :: rest =>
      List.replicate n (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1) ++
        (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.cons ::
          partrecCompilerAdapterInputBlocks (m :: rest))

private theorem partrecCompilerAdapterInputBlocks_cons (n : ℕ) (tail : List ℕ) :
    partrecCompilerAdapterInputBlocks (n :: tail) =
      List.replicate n (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1) ++
        List.flatMap
          (fun m => partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.cons ::
            List.replicate m (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1))
          tail := by
  induction tail generalizing n with
  | nil => simp [partrecCompilerAdapterInputBlocks, List.flatMap]
  | cons m tail ih =>
      simp [partrecCompilerAdapterInputBlocks, List.flatMap, ih m, List.append_assoc]

private theorem partrecCompilerAdapterInputBlocks_ofFn_succ {k : ℕ}
    (input : Fin (k + 1) → ℕ) :
    partrecCompilerAdapterInputBlocks (List.ofFn input) =
      List.replicate (input 0)
          (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1) ++
        List.flatMap
          (fun n => partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.cons ::
            List.replicate n (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1))
          (List.ofFn fun i : Fin k => input i.succ) := by
  rw [List.ofFn_succ]
  exact partrecCompilerAdapterInputBlocks_cons (input 0)
    (List.ofFn fun i : Fin k => input i.succ)

private theorem partrecCompilerTM1_initial_layout_succ_blocks {k : ℕ}
    (input : Fin (k + 1) → ℕ) :
    Turing.TM2to1.trInit (K := Turing.PartrecToTM2.K')
      (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
      (Turing.PartrecToTM2.trList ((partrecCompilerUnaryEncodeVector input).1)) =
      partrecCompilerTM1StackCell true Turing.PartrecToTM2.Γ'.cons ::
        partrecCompilerAdapterInputBlocks (List.ofFn input) := by
  rw [partrecCompilerTM1_initial_layout_succ,
    partrecCompilerAdapterInputBlocks_ofFn_succ]
  simp only [partrecCompilerTM1StackCell, List.map_append, List.map_flatMap,
    List.map_replicate, List.map_cons]
  rfl
private theorem partrecCompilerListBlank_drop_last_default {Γ : Type*} [Inhabited Γ]
    (cells : List Γ) :
    Turing.ListBlank.mk (cells ++ [default]) = Turing.ListBlank.mk cells := by
  apply Quotient.sound'
  exact Or.inr ⟨1, by simp⟩

private theorem partrecCompilerTM0_eval_blank_extension {Γ Λ : Type*}
    [Inhabited Γ] [Inhabited Λ] (M : Turing.TM0.Machine Γ Λ) (input : List Γ) :
    Turing.TM0.eval M (input ++ [default]) = Turing.TM0.eval M input := by
  have hList := partrecCompilerListBlank_drop_last_default input
  have hTape : Turing.Tape.mk₁ (input ++ [default]) = Turing.Tape.mk₁ input := by
    change Turing.Tape.mk' (Turing.ListBlank.mk [])
      (Turing.ListBlank.mk (input ++ [default])) =
      Turing.Tape.mk' (Turing.ListBlank.mk []) (Turing.ListBlank.mk input)
    exact congrArg (Turing.Tape.mk' (Turing.ListBlank.mk [])) hList
  have hinit : Turing.TM0.init (Λ := Λ) (input ++ [default]) =
      Turing.TM0.init (Λ := Λ) input := by
    simp only [Turing.TM0.init]
    rw [hTape]
  unfold Turing.TM0.eval
  rw [hinit]


private theorem partrecCompilerAdapterInputTape_succ {k m : ℕ}
    [Inhabited (Fin m)] (input : Fin (k + 1) → ℕ)
    (encode : partrecCompilerTapeAlphabet → Fin m) :
    Turing.ListBlank.mk
        ((encode (partrecCompilerTM1StackCell true Turing.PartrecToTM2.Γ'.cons) ::
          (partrecCompilerAdapterInputBlocks (List.ofFn input)).map encode) ++ [default]) =
      Turing.ListBlank.mk
        ((Turing.TM2to1.trInit (K := Turing.PartrecToTM2.K')
          (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
          (Turing.PartrecToTM2.trList ((partrecCompilerUnaryEncodeVector input).1))).map encode) := by
  rw [partrecCompilerTM1_initial_layout_succ_blocks]
  simp only [List.map_cons]
  exact partrecCompilerListBlank_drop_last_default _

private theorem partrecCompilerAdapterInputTape_zero {m : ℕ}
    [Inhabited (Fin m)] (input : Fin 0 → ℕ)
    (encode : partrecCompilerTapeAlphabet → Fin m) :
    Turing.ListBlank.mk
        ((encode partrecCompilerTM1BottomBlank :: []) ++ [default]) =
      Turing.ListBlank.mk
        ((Turing.TM2to1.trInit (K := Turing.PartrecToTM2.K')
          (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
          (Turing.PartrecToTM2.trList ((partrecCompilerUnaryEncodeVector input).1))).map encode) := by
  rw [partrecCompilerTM1_initial_layout_zero]
  change Turing.ListBlank.mk ([encode partrecCompilerTM1BottomBlank] ++ [default]) =
    Turing.ListBlank.mk [encode partrecCompilerTM1BottomBlank]
  exact partrecCompilerListBlank_drop_last_default _

private theorem partrecCompilerAdapterInputConfig_succ_tm0Init {k : ℕ}
    (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (input : Fin (k + 1) → ℕ) :
    letI : Inhabited (Fin M.symbolCount) := ⟨blankSymbol M⟩
    letI : Inhabited (Fin M.stateCount) := ⟨⟨0, M.states_nonempty⟩⟩
    toTM0Configuration M
      ⟨⟨0, M.states_nonempty⟩, [],
        encode (partrecCompilerTM1StackCell true Turing.PartrecToTM2.Γ'.cons),
        (partrecCompilerAdapterInputBlocks (List.ofFn input)).map encode ++ [blankSymbol M]⟩ =
    Turing.TM0.init
      ((Turing.TM2to1.trInit (K := Turing.PartrecToTM2.K')
        (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
        (Turing.PartrecToTM2.trList ((partrecCompilerUnaryEncodeVector input).1))).map encode) := by
  letI : Inhabited (Fin M.symbolCount) := ⟨blankSymbol M⟩
  letI : Inhabited (Fin M.stateCount) := ⟨⟨0, M.states_nonempty⟩⟩
  have hTape : Turing.Tape.mk₂ []
      (encode (partrecCompilerTM1StackCell true Turing.PartrecToTM2.Γ'.cons) ::
        ((partrecCompilerAdapterInputBlocks (List.ofFn input)).map encode ++ [default])) =
      Turing.Tape.mk₁
        ((Turing.TM2to1.trInit (K := Turing.PartrecToTM2.K')
          (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
          (Turing.PartrecToTM2.trList ((partrecCompilerUnaryEncodeVector input).1))).map encode) := by
    change Turing.Tape.mk' (Turing.ListBlank.mk [])
      (Turing.ListBlank.mk
        ((encode (partrecCompilerTM1StackCell true Turing.PartrecToTM2.Γ'.cons) ::
          (partrecCompilerAdapterInputBlocks (List.ofFn input)).map encode) ++ [default])) =
      Turing.Tape.mk' (Turing.ListBlank.mk [])
        (Turing.ListBlank.mk
          ((Turing.TM2to1.trInit (K := Turing.PartrecToTM2.K')
            (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
            (Turing.PartrecToTM2.trList ((partrecCompilerUnaryEncodeVector input).1))).map encode))
    exact congrArg (Turing.Tape.mk' (Turing.ListBlank.mk []))
      (partrecCompilerAdapterInputTape_succ input encode)
  change (Turing.TM0.Cfg.mk (⟨0, M.states_nonempty⟩ : Fin M.stateCount)
      (Turing.Tape.mk₂ []
        (encode (partrecCompilerTM1StackCell true Turing.PartrecToTM2.Γ'.cons) ::
          ((partrecCompilerAdapterInputBlocks (List.ofFn input)).map encode ++ [default])))) =
    (Turing.TM0.Cfg.mk (default : Fin M.stateCount)
      (Turing.Tape.mk₁
        ((Turing.TM2to1.trInit (K := Turing.PartrecToTM2.K')
          (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
          (Turing.PartrecToTM2.trList ((partrecCompilerUnaryEncodeVector input).1))).map encode)))
  rw [hTape]
  rfl

private theorem partrecCompilerAdapterInputConfig_zero_tm0Init (M : TuringMachine)
    (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (input : Fin 0 → ℕ) :
    letI : Inhabited (Fin M.symbolCount) := ⟨blankSymbol M⟩
    letI : Inhabited (Fin M.stateCount) := ⟨⟨0, M.states_nonempty⟩⟩
    toTM0Configuration M
      ⟨⟨0, M.states_nonempty⟩, [], encode partrecCompilerTM1BottomBlank,
        [blankSymbol M]⟩ =
    Turing.TM0.init
      ((Turing.TM2to1.trInit (K := Turing.PartrecToTM2.K')
        (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
        (Turing.PartrecToTM2.trList ((partrecCompilerUnaryEncodeVector input).1))).map encode) := by
  letI : Inhabited (Fin M.symbolCount) := ⟨blankSymbol M⟩
  letI : Inhabited (Fin M.stateCount) := ⟨⟨0, M.states_nonempty⟩⟩
  have hTape : Turing.Tape.mk₂ []
      (encode partrecCompilerTM1BottomBlank :: [default]) =
      Turing.Tape.mk₁
        ((Turing.TM2to1.trInit (K := Turing.PartrecToTM2.K')
          (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
          (Turing.PartrecToTM2.trList ((partrecCompilerUnaryEncodeVector input).1))).map encode) := by
    change Turing.Tape.mk' (Turing.ListBlank.mk [])
      (Turing.ListBlank.mk ([encode partrecCompilerTM1BottomBlank] ++ [default])) =
      Turing.Tape.mk' (Turing.ListBlank.mk [])
        (Turing.ListBlank.mk
          ((Turing.TM2to1.trInit (K := Turing.PartrecToTM2.K')
            (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
            (Turing.PartrecToTM2.trList ((partrecCompilerUnaryEncodeVector input).1))).map encode))
    exact congrArg (Turing.Tape.mk' (Turing.ListBlank.mk []))
      (partrecCompilerAdapterInputTape_zero input encode)
  change (Turing.TM0.Cfg.mk (⟨0, M.states_nonempty⟩ : Fin M.stateCount)
      (Turing.Tape.mk₂ []
        (encode partrecCompilerTM1BottomBlank :: [default]))) =
    (Turing.TM0.Cfg.mk (default : Fin M.stateCount)
      (Turing.Tape.mk₁
        ((Turing.TM2to1.trInit (K := Turing.PartrecToTM2.K')
          (Γ := fun _ => Turing.PartrecToTM2.Γ') Turing.PartrecToTM2.K'.main
          (Turing.PartrecToTM2.trList ((partrecCompilerUnaryEncodeVector input).1))).map encode)))
  rw [hTape]
  rfl

private noncomputable def partrecCompilerAdapterConfigList {k : ℕ} (M : TuringMachine)
    (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (q : partrecCompilerAdapterState M k) (left : List (Fin M.symbolCount))
    (word : List (Fin M.symbolCount)) :
    Configuration (partrecCompilerAdapterMachine (k := k) M hM encode decode) :=
  partrecCompilerAdapterConfig M hM encode decode q left
    (word.headD (blankSymbol M)) word.tail

private theorem partrecCompilerAdapterConfig_initial {k : ℕ} (M : TuringMachine)
    (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (input : List (Fin M.symbolCount)) :
    initialConfiguration (partrecCompilerAdapterMachine (k := k) M hM encode decode) input =
      partrecCompilerAdapterConfig (k := k) M hM encode decode .inputStart []
        (input.headD (blankSymbol M)) input.tail := by
  cases input <;> simp [initialConfiguration, partrecCompilerAdapterConfig,
    partrecCompilerAdapterStateEquiv_inputStart, partrecCompilerAdapterMachine, blankSymbol]


private theorem partrecCompilerAdapterScanStroke_reaches {k : ℕ} (M : TuringMachine)
    (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (j : Fin k) (left right : List (Fin M.symbolCount)) :
    TMReaches (partrecCompilerAdapterMachine M hM encode decode)
      (partrecCompilerAdapterConfig M hM encode decode (.scanInput j) left
        ⟨1, by omega⟩ right)
      (partrecCompilerAdapterConfig M hM encode decode (.scanInput j)
        (encode (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1) :: left)
        (right.headD (blankSymbol M)) right.tail) := by
  have hwrite : tmStep (partrecCompilerAdapterMachine M hM encode decode)
      (partrecCompilerAdapterConfig M hM encode decode (.scanInput j) left
        ⟨1, by omega⟩ right) =
      some (partrecCompilerAdapterConfig M hM encode decode (.scanInputRight j) left
        (encode (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1)) right) := by
    apply partrecCompilerAdapterWriteStep M hM encode decode
    exact partrecCompilerAdapterProgram_scanInput_stroke M hM encode decode j
  have hmove : tmStep (partrecCompilerAdapterMachine M hM encode decode)
      (partrecCompilerAdapterConfig M hM encode decode (.scanInputRight j) left
        (encode (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1)) right) =
      some (partrecCompilerAdapterConfig M hM encode decode (.scanInput j)
        (encode (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1) :: left)
        (right.headD (blankSymbol M)) right.tail) := by
    apply partrecCompilerAdapterMoveRightStep
    exact partrecCompilerAdapterProgram_scanInputRight M hM encode decode j
      (encode (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1))
  exact TMReaches.step hwrite (TMReaches.step hmove (TMReaches.refl _))

private theorem partrecCompilerAdapterScanStrokes {k : ℕ} (M : TuringMachine)
    (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (j : Fin k) (n : ℕ) (left suffix : List (Fin M.symbolCount)) :
    TMReaches (partrecCompilerAdapterMachine M hM encode decode)
      (partrecCompilerAdapterConfigList M hM encode decode (.scanInput j) left
        (List.replicate n ⟨1, by omega⟩ ++ suffix))
      (partrecCompilerAdapterConfigList M hM encode decode (.scanInput j)
        (List.replicate n
          (encode (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1)) ++ left)
        suffix) := by
  induction n generalizing left with
  | zero => exact TMReaches.refl _
  | succ n ih =>
      have hstep := partrecCompilerAdapterScanStroke_reaches M hM encode decode j left
        (List.replicate n ⟨1, by omega⟩ ++ suffix)
      have hrest := ih (left :=
        encode (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1) :: left)
      have hstep' : TMReaches (partrecCompilerAdapterMachine M hM encode decode)
          (partrecCompilerAdapterConfigList M hM encode decode (.scanInput j) left
            (List.replicate (n + 1) ⟨1, by omega⟩ ++ suffix))
          (partrecCompilerAdapterConfigList M hM encode decode (.scanInput j)
            (encode (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1) :: left)
            (List.replicate n ⟨1, by omega⟩ ++ suffix)) := by
        simpa [partrecCompilerAdapterConfigList, List.replicate_succ, List.cons_append] using hstep
      have hrest' : TMReaches (partrecCompilerAdapterMachine M hM encode decode)
          (partrecCompilerAdapterConfigList M hM encode decode (.scanInput j)
            (encode (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1) :: left)
            (List.replicate n ⟨1, by omega⟩ ++ suffix))
          (partrecCompilerAdapterConfigList M hM encode decode (.scanInput j)
            (List.replicate (n + 1)
              (encode (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1)) ++ left) suffix) := by
        simpa [partrecCompilerAdapterConfigList, List.replicate_succ', List.append_assoc] using hrest
      exact tmReaches_trans hstep' hrest'


private theorem partrecCompilerAdapterBlank_ne_stroke (M : TuringMachine)
    (hM : 2 ≤ M.symbolCount) :
    blankSymbol M ≠ (⟨1, by omega⟩ : Fin M.symbolCount) := by
  intro h
  have hv := congrArg Fin.val h
  simp [blankSymbol] at hv

/-- The fixed-arity input pass writes each unary block as stack bits and each
nonfinal separator as a stack cons. It ends by stepping left from the final blank,
ready to follow the unique bottom marker back to the compiler origin. -/
private theorem partrecCompilerAdapterScanTuple {k : ℕ} (M : TuringMachine)
    (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (input : List ℕ) (coordinate : Fin k)
    (hcoord : coordinate.val + input.length = k)
    (left : List (Fin M.symbolCount)) :
    TMReaches (partrecCompilerAdapterMachine M hM encode decode)
      (partrecCompilerAdapterConfigList M hM encode decode (.scanInput coordinate) left
        (unaryTupleInput M hM input))
      (partrecCompilerAdapterConfig M hM encode decode
        (.returnToOrigin (M := M) (k := k))
        (((partrecCompilerAdapterInputBlocks input).map encode).reverse ++ left).tail
        (List.headD (((partrecCompilerAdapterInputBlocks input).map encode).reverse ++ left)
          (blankSymbol M)) [blankSymbol M]) := by
  induction input generalizing coordinate left with
  | nil =>
      simp at hcoord
      omega
  | cons n tail ih =>
      cases tail with
      | nil =>
          have hlast : coordinate.val + 1 = k := by simpa using hcoord
          have hscan := partrecCompilerAdapterScanStrokes M hM encode decode coordinate n left []
          have hscan' : TMReaches (partrecCompilerAdapterMachine M hM encode decode)
              (partrecCompilerAdapterConfigList M hM encode decode (.scanInput coordinate) left
                (unaryTupleInput M hM [n]))
              (partrecCompilerAdapterConfigList M hM encode decode (.scanInput coordinate)
                (List.replicate n
                  (encode (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1)) ++ left)
                []) := by
            simpa [partrecCompilerAdapterConfigList, unaryTupleInput, unaryStrokes, unaryStroke]
              using hscan
          have hmove : tmStep (partrecCompilerAdapterMachine M hM encode decode)
              (partrecCompilerAdapterConfig M hM encode decode (.scanInput coordinate)
                (List.replicate n
                  (encode (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1)) ++ left)
                (blankSymbol M) []) =
              some (partrecCompilerAdapterConfig M hM encode decode
                (.returnToOrigin (M := M) (k := k))
                ((List.replicate n
                  (encode (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1)) ++ left).tail)
                ((List.replicate n
                  (encode (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1)) ++ left).headD
                  (blankSymbol M)) [blankSymbol M]) := by
            apply partrecCompilerAdapterMoveLeftStep
            exact partrecCompilerAdapterProgram_scanInput_finalBlank M hM encode decode
              coordinate (blankSymbol M) (partrecCompilerAdapterBlank_ne_stroke M hM) hlast
          have hfinish := TMReaches.step hmove (TMReaches.refl _)
          have hreach := tmReaches_trans hscan' hfinish
          simpa [partrecCompilerAdapterInputBlocks, List.reverse_replicate] using hreach
      | cons m rest =>
          have hcoordLen : coordinate.val + ((m :: rest).length + 1) = k := by
            simpa [List.length_cons] using hcoord
          have hnext : coordinate.val + 1 < k := by
            have hpos : 0 < (m :: rest).length := by simp
            omega
          let nextCoordinate : Fin k := ⟨coordinate.val + 1, hnext⟩
          have hcoord' : nextCoordinate.val + (m :: rest).length = k := by
            calc
              nextCoordinate.val + (m :: rest).length =
                  (coordinate.val + 1) + (m :: rest).length := by simp [nextCoordinate]
              _ = coordinate.val + ((m :: rest).length + 1) := by
                rw [Nat.add_assoc, Nat.add_comm 1 (m :: rest).length]
              _ = k := hcoordLen
          let bitCell := encode
            (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.bit1)
          let consCell := encode
            (partrecCompilerTM1StackCell false Turing.PartrecToTM2.Γ'.cons)
          have hscan := partrecCompilerAdapterScanStrokes M hM encode decode coordinate n left
            (blankSymbol M :: unaryTupleInput M hM (m :: rest))
          have hscan' : TMReaches (partrecCompilerAdapterMachine M hM encode decode)
              (partrecCompilerAdapterConfigList M hM encode decode (.scanInput coordinate) left
                (unaryTupleInput M hM (n :: m :: rest)))
              (partrecCompilerAdapterConfigList M hM encode decode (.scanInput coordinate)
                (List.replicate n bitCell ++ left)
                (blankSymbol M :: unaryTupleInput M hM (m :: rest))) := by
            simpa [partrecCompilerAdapterConfigList, unaryTupleInput, unaryStrokes, unaryStroke,
              bitCell] using hscan
          have hwrite : tmStep (partrecCompilerAdapterMachine M hM encode decode)
              (partrecCompilerAdapterConfig M hM encode decode (.scanInput coordinate)
                (List.replicate n bitCell ++ left) (blankSymbol M)
                (unaryTupleInput M hM (m :: rest))) =
              some (partrecCompilerAdapterConfig M hM encode decode
                (.scanInputRight nextCoordinate) (List.replicate n bitCell ++ left)
                consCell (unaryTupleInput M hM (m :: rest))) := by
            apply partrecCompilerAdapterWriteStep M hM encode decode
            exact partrecCompilerAdapterProgram_scanInput_separator M hM encode decode
              coordinate (blankSymbol M) (partrecCompilerAdapterBlank_ne_stroke M hM) hnext
          have hmove : tmStep (partrecCompilerAdapterMachine M hM encode decode)
              (partrecCompilerAdapterConfig M hM encode decode (.scanInputRight nextCoordinate)
                (List.replicate n bitCell ++ left) consCell
                (unaryTupleInput M hM (m :: rest))) =
              some (partrecCompilerAdapterConfig M hM encode decode (.scanInput nextCoordinate)
                (consCell :: List.replicate n bitCell ++ left)
                ((unaryTupleInput M hM (m :: rest)).headD (blankSymbol M))
                (unaryTupleInput M hM (m :: rest)).tail) := by
            apply partrecCompilerAdapterMoveRightStep
            exact partrecCompilerAdapterProgram_scanInputRight M hM encode decode
              nextCoordinate consCell
          have hsepRaw := TMReaches.step hwrite (TMReaches.step hmove (TMReaches.refl _))
          have hsep : TMReaches (partrecCompilerAdapterMachine M hM encode decode)
              (partrecCompilerAdapterConfigList M hM encode decode (.scanInput coordinate)
                (List.replicate n bitCell ++ left)
                (blankSymbol M :: unaryTupleInput M hM (m :: rest)))
              (partrecCompilerAdapterConfigList M hM encode decode (.scanInput nextCoordinate)
                (consCell :: List.replicate n bitCell ++ left) (unaryTupleInput M hM (m :: rest))) := by
            simpa [partrecCompilerAdapterConfigList] using hsepRaw
          have htail := ih (coordinate := nextCoordinate) hcoord'
            (left := consCell :: List.replicate n bitCell ++ left)
          have hreach := tmReaches_trans (tmReaches_trans hscan' hsep) htail
          simpa [partrecCompilerAdapterInputBlocks, bitCell, consCell, List.reverse_append,
            List.reverse_replicate, List.append_assoc] using hreach

private theorem partrecCompilerAdapterReturnCells {k : ℕ} (M : TuringMachine)
    (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (cells : List (Fin M.symbolCount)) (bottom : Fin M.symbolCount)
    (right : List (Fin M.symbolCount))
    (hfalse : ∀ a ∈ cells, (decode a).1 = false)
    (hbottom : (decode bottom).1 = true) :
    TMReaches (partrecCompilerAdapterMachine M hM encode decode)
      (partrecCompilerAdapterConfig M hM encode decode
        (.returnToOrigin (M := M) (k := k))
        (cells ++ [bottom]).tail (List.headD (cells ++ [bottom]) (blankSymbol M)) right)
      (partrecCompilerAdapterConfig M hM encode decode
        (.run (M := M) (k := k) ⟨0, M.states_nonempty⟩) [] bottom
        (cells.reverse ++ right)) := by
  induction cells generalizing right with
  | nil =>
      have hstep : tmStep (partrecCompilerAdapterMachine M hM encode decode)
          (partrecCompilerAdapterConfig M hM encode decode
            (.returnToOrigin (M := M) (k := k)) [] bottom right) =
          some (partrecCompilerAdapterConfig M hM encode decode
            (.run (M := M) (k := k) ⟨0, M.states_nonempty⟩) [] bottom right) := by
        apply partrecCompilerAdapterWriteStep M hM encode decode
        exact partrecCompilerAdapterProgram_return_bottom M hM encode decode bottom hbottom
      simpa using TMReaches.step hstep (TMReaches.refl _) 
  | cons a cells ih =>
      have ha : (decode a).1 = false := hfalse a (by simp)
      have hfalse' : ∀ b ∈ cells, (decode b).1 = false := by
        intro b hb
        exact hfalse b (by simp [hb])
      have hmove : tmStep (partrecCompilerAdapterMachine M hM encode decode)
          (partrecCompilerAdapterConfig M hM encode decode
            (.returnToOrigin (M := M) (k := k)) (cells ++ [bottom]) a right) =
          some (partrecCompilerAdapterConfig M hM encode decode
            (.returnToOrigin (M := M) (k := k)) (cells ++ [bottom]).tail
            (List.headD (cells ++ [bottom]) (blankSymbol M)) (a :: right)) := by
        apply partrecCompilerAdapterMoveLeftStep
        exact partrecCompilerAdapterProgram_return_left M hM encode decode a ha
      have hfirst := TMReaches.step hmove (TMReaches.refl _)
      have hfirst' : TMReaches (partrecCompilerAdapterMachine M hM encode decode)
          (partrecCompilerAdapterConfig M hM encode decode
            (.returnToOrigin (M := M) (k := k))
            ((a :: cells) ++ [bottom]).tail
            (List.headD ((a :: cells) ++ [bottom]) (blankSymbol M)) right)
          (partrecCompilerAdapterConfig M hM encode decode
            (.returnToOrigin (M := M) (k := k)) (cells ++ [bottom]).tail
            (List.headD (cells ++ [bottom]) (blankSymbol M)) (a :: right)) := by
        simpa [List.cons_append] using hfirst
      simpa [List.reverse_cons, List.append_assoc] using
        tmReaches_trans hfirst' (ih (right := a :: right) hfalse')

private theorem partrecCompilerAdapterInputBlocks_nonbottom (input : List ℕ) :
    ∀ a ∈ partrecCompilerAdapterInputBlocks input, a.1 = false := by
  induction input with
  | nil => simp [partrecCompilerAdapterInputBlocks]
  | cons n tail ih =>
      cases tail with
      | nil =>
          intro a ha
          simp only [partrecCompilerAdapterInputBlocks, List.mem_replicate] at ha
          rcases ha with ⟨_, rfl⟩
          rfl
      | cons m rest =>
          intro a ha
          simp only [partrecCompilerAdapterInputBlocks, List.mem_append, List.mem_replicate,
            List.mem_cons] at ha
          rcases ha with ⟨_, rfl⟩ | rfl | ha
          · rfl
          · rfl
          · exact ih a ha
private theorem partrecCompilerAdapterEnterScanner {k : ℕ} (M : TuringMachine)
    (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (hk : 0 < k) (input : List (Fin M.symbolCount)) :
    TMReaches (partrecCompilerAdapterMachine M hM encode decode)
      (initialConfiguration (partrecCompilerAdapterMachine M hM encode decode) input)
      (partrecCompilerAdapterConfig M hM encode decode (.scanInput ⟨0, hk⟩)
        [encode (partrecCompilerTM1StackCell true Turing.PartrecToTM2.Γ'.cons)]
        (input.headD (blankSymbol M)) input.tail) := by
  rw [partrecCompilerAdapterConfig_initial M hM encode decode input]
  let coordinate : Fin k := ⟨0, hk⟩
  let bottomCell := encode (partrecCompilerTM1StackCell true Turing.PartrecToTM2.Γ'.cons)
  have hleft : tmStep (partrecCompilerAdapterMachine M hM encode decode)
      (partrecCompilerAdapterConfig M hM encode decode .inputStart []
        (input.headD (blankSymbol M)) input.tail) =
      some (partrecCompilerAdapterConfig M hM encode decode
        (.writeBottomNonempty coordinate) [] (blankSymbol M)
        (input.headD (blankSymbol M) :: input.tail)) := by
    apply partrecCompilerAdapterMoveLeftStep
    exact partrecCompilerAdapterProgram_inputStart_succ M hM encode decode hk
      (input.headD (blankSymbol M))
  have hwrite : tmStep (partrecCompilerAdapterMachine M hM encode decode)
      (partrecCompilerAdapterConfig M hM encode decode (.writeBottomNonempty coordinate) []
        (blankSymbol M) (input.headD (blankSymbol M) :: input.tail)) =
      some (partrecCompilerAdapterConfig M hM encode decode (.enterInput coordinate) []
        bottomCell (input.headD (blankSymbol M) :: input.tail)) := by
    apply partrecCompilerAdapterWriteStep M hM encode decode
    simp [partrecCompilerAdapterProgram, bottomCell]
  have hmove : tmStep (partrecCompilerAdapterMachine M hM encode decode)
      (partrecCompilerAdapterConfig M hM encode decode (.enterInput coordinate) []
        bottomCell (input.headD (blankSymbol M) :: input.tail)) =
      some (partrecCompilerAdapterConfig M hM encode decode (.scanInput coordinate)
        [bottomCell] (input.headD (blankSymbol M)) input.tail) := by
    apply partrecCompilerAdapterMoveRightStep
    simp [partrecCompilerAdapterProgram]
  exact TMReaches.step hleft (TMReaches.step hwrite
    (TMReaches.step hmove (TMReaches.refl _)))

private theorem partrecCompilerAdapterScanToOrigin {k : ℕ} (M : TuringMachine)
    (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet)
    (hdecode : ∀ cell, decode (encode cell) = cell)
    (input : List ℕ) (hlen : input.length = k) (hk : 0 < k) :
    TMReaches (partrecCompilerAdapterMachine M hM encode decode)
      (initialConfiguration (partrecCompilerAdapterMachine M hM encode decode)
        (unaryTupleInput M hM input))
      (partrecCompilerAdapterConfig M hM encode decode
        (.run (M := M) (k := k) ⟨0, M.states_nonempty⟩) []
        (encode (partrecCompilerTM1StackCell true Turing.PartrecToTM2.Γ'.cons))
        ((partrecCompilerAdapterInputBlocks input).map encode ++ [blankSymbol M])) := by
  let bottomCell := encode
    (partrecCompilerTM1StackCell true Turing.PartrecToTM2.Γ'.cons)
  let cells := (partrecCompilerAdapterInputBlocks input).map encode
  have hstart := partrecCompilerAdapterEnterScanner M hM encode decode hk
    (unaryTupleInput M hM input)
  have hscan := partrecCompilerAdapterScanTuple M hM encode decode input ⟨0, hk⟩
    (by simpa using hlen) [bottomCell]
  have hscan' : TMReaches (partrecCompilerAdapterMachine M hM encode decode)
      (partrecCompilerAdapterConfig M hM encode decode (.scanInput ⟨0, hk⟩)
        [bottomCell] ((unaryTupleInput M hM input).headD (blankSymbol M))
        (unaryTupleInput M hM input).tail)
      (partrecCompilerAdapterConfig M hM encode decode
        (.returnToOrigin (M := M) (k := k)) (cells.reverse ++ [bottomCell]).tail
        (List.headD (cells.reverse ++ [bottomCell]) (blankSymbol M)) [blankSymbol M]) := by
    simpa [partrecCompilerAdapterConfigList, cells, bottomCell] using hscan
  have hfalse : ∀ a ∈ cells.reverse, (decode a).1 = false := by
    intro a ha
    have ha' : a ∈ cells := by simpa using ha
    rcases List.mem_map.mp ha' with ⟨cell, hcell, rfl⟩
    rw [hdecode cell]
    exact partrecCompilerAdapterInputBlocks_nonbottom input cell hcell
  have hbottom : (decode bottomCell).1 = true := by
    change (decode (encode (partrecCompilerTM1StackCell true Turing.PartrecToTM2.Γ'.cons))).1 = true
    rw [hdecode]
    rfl
  have hreturn := partrecCompilerAdapterReturnCells (k := k) M hM encode decode
    cells.reverse bottomCell [blankSymbol M] hfalse hbottom
  have hreach := tmReaches_trans (tmReaches_trans hstart hscan') hreturn
  simpa [cells, bottomCell, List.reverse_reverse] using hreach


private theorem partrecCompilerAdapterScanToOrigin_zero (M : TuringMachine)
    (hM : 2 ≤ M.symbolCount)
    (encode : partrecCompilerTapeAlphabet → Fin M.symbolCount)
    (decode : Fin M.symbolCount → partrecCompilerTapeAlphabet) :
    TMReaches (partrecCompilerAdapterMachine (k := 0) M hM encode decode)
      (initialConfiguration (partrecCompilerAdapterMachine (k := 0) M hM encode decode)
        (unaryTupleInput M hM []))
      (partrecCompilerAdapterConfig (k := 0) M hM encode decode
        (.run (M := M) (k := 0) ⟨0, M.states_nonempty⟩) []
        (encode partrecCompilerTM1BottomBlank) [blankSymbol M]) := by
  let bottomCell := encode partrecCompilerTM1BottomBlank
  have hinit : initialConfiguration (partrecCompilerAdapterMachine (k := 0) M hM encode decode)
      (unaryTupleInput M hM []) =
      partrecCompilerAdapterConfig (k := 0) M hM encode decode .inputStart []
        (blankSymbol M) [] := by
    simp [unaryTupleInput, partrecCompilerAdapterConfig_initial, partrecCompilerAdapterConfig]
  rw [hinit]
  have hleft : tmStep (partrecCompilerAdapterMachine (k := 0) M hM encode decode)
      (partrecCompilerAdapterConfig (k := 0) M hM encode decode .inputStart []
        (blankSymbol M) []) =
      some (partrecCompilerAdapterConfig (k := 0) M hM encode decode
        .writeBottomEmpty [] (blankSymbol M) [blankSymbol M]) := by
    apply partrecCompilerAdapterMoveLeftStep
    exact partrecCompilerAdapterProgram_inputStart_zero M hM encode decode (blankSymbol M)
  have hwrite : tmStep (partrecCompilerAdapterMachine (k := 0) M hM encode decode)
      (partrecCompilerAdapterConfig (k := 0) M hM encode decode
        .writeBottomEmpty [] (blankSymbol M) [blankSymbol M]) =
      some (partrecCompilerAdapterConfig (k := 0) M hM encode decode
        (.run (M := M) (k := 0) ⟨0, M.states_nonempty⟩) [] bottomCell [blankSymbol M]) := by
    apply partrecCompilerAdapterWriteStep
    simp [partrecCompilerAdapterProgram, bottomCell]
  exact TMReaches.step hleft (TMReaches.step hwrite (TMReaches.refl _))

private theorem tmRun_reaches (M : TuringMachine) (start : Configuration M) (fuel : ℕ) :
    TMReaches M start (tmRun M (start, fuel)) := by
  induction fuel generalizing start with
  | zero => exact TMReaches.refl start
  | succ fuel ih =>
      rw [tmRun_succ_left]
      cases hstep : tmStep M start with
      | none => simpa [tmStepD, hstep] using ih start
      | some next =>
          have hnext : tmStepD M start = next := by simp [tmStepD, hstep]
          rw [hnext]
          exact TMReaches.step hstep (ih next)

private theorem tmReaches_halts {M : TuringMachine} {start final : Configuration M}
    (hreach : TMReaches M start final) (hstop : tmStep M final = none) :
    HaltingComputation M start final := by
  induction hreach with
  | refl c => exact HaltingComputation.halt hstop
  | step hstep _ ih => exact HaltingComputation.step hstep (ih hstop)

private theorem haltingComputation_terminal {M : TuringMachine}
    {start final : Configuration M} (h : HaltingComputation M start final) :
    tmStep M final = none := by
  induction h with
  | halt hstop => exact hstop
  | step _ _ ih => exact ih

private theorem haltingComputation_tmRun {M : TuringMachine}
    {start final : Configuration M} (h : HaltingComputation M start final) :
    ∃ fuel, tmRun M (start, fuel) = final := by
  induction h with
  | halt _ => exact ⟨0, rfl⟩
  | @step c c' final hstep hrest ih =>
      obtain ⟨fuel, hrun⟩ := ih
      refine ⟨fuel + 1, ?_⟩
      calc
        tmRun M (c, fuel + 1) = tmRun M (tmStepD M c, fuel) :=
          tmRun_succ_left M c fuel
        _ = tmRun M (c', fuel) := by rw [show tmStepD M c = c' by simp [tmStepD, hstep]]
        _ = final := hrun

private theorem tmRun_stays_after_halt (M : TuringMachine) (start : Configuration M)
    (fuel : ℕ) (hstop : tmStep M (tmRun M (start, fuel)) = none) :
    ∀ extra, tmRun M (start, fuel + extra) = tmRun M (start, fuel) := by
  intro extra
  induction extra with
  | zero => simp
  | succ extra ih =>
      rw [Nat.add_succ, tmRun_succ, ih]
      simp [tmStepD, hstop]

private theorem haltingComputation_toTM0_evalFrom (M : TuringMachine)
    [Inhabited (Fin M.stateCount)]
    {start final : Configuration M} (h : HaltingComputation M start final) :
    letI : Inhabited (Fin M.symbolCount) := ⟨blankSymbol M⟩
    toTM0Configuration M final ∈
      StateTransition.eval (Turing.TM0.step (tm0Machine M)) (toTM0Configuration M start) := by
  letI : Inhabited (Fin M.symbolCount) := ⟨blankSymbol M⟩
  letI : NeZero M.stateCount := ⟨Nat.ne_of_gt M.states_nonempty⟩
  induction h with
  | @halt c hstop =>
      apply StateTransition.mem_eval.mpr
      have hstop₀ : Turing.TM0.step (tm0Machine M) (toTM0Configuration M c) = none := by
        simpa [hstop] using (tmStep_toTM0 M c).symm
      exact ⟨Relation.ReflTransGen.refl, hstop₀⟩
  | @step c c' final hstep hrest ih =>
      apply StateTransition.mem_eval.mpr
      have hstep₀ : Turing.TM0.step (tm0Machine M) (toTM0Configuration M c) =
          some (toTM0Configuration M c') := by
        simpa [hstep] using (tmStep_toTM0 M c).symm
      have hfinal := StateTransition.mem_eval.mp ih
      have hfirst : toTM0Configuration M c' ∈
          Turing.TM0.step (tm0Machine M) (toTM0Configuration M c) := by
        rw [hstep₀]
        simp
      exact ⟨Relation.ReflTransGen.head hfirst hfinal.1, hfinal.2⟩

private theorem tm0Reaches_lift (M : TuringMachine)
    [Inhabited (Fin M.stateCount)] {start : Configuration M} :
    letI : Inhabited (Fin M.symbolCount) := ⟨blankSymbol M⟩
    ∀ {last : Turing.TM0.Cfg (Fin M.symbolCount) (Fin M.stateCount)},
      StateTransition.Reaches (Turing.TM0.step (tm0Machine M))
        (toTM0Configuration M start) last →
      ∃ final, TMReaches M start final ∧ toTM0Configuration M final = last := by
  letI : Inhabited (Fin M.symbolCount) := ⟨blankSymbol M⟩
  intro last h
  have hLift : ∀ {a}, StateTransition.Reaches (Turing.TM0.step (tm0Machine M)) a last →
      ∀ c : Configuration M, a = toTM0Configuration M c →
        ∃ final, TMReaches M c final ∧ toTM0Configuration M final = last := by
    intro a hab
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl =>
        intro c hc
        exact ⟨c, TMReaches.refl c, hc.symm⟩
    | @head a b hstep hrest ih =>
        intro c hc
        rw [hc] at hstep
        rw [← tmStep_toTM0 M c] at hstep
        cases hlocal : tmStep M c with
        | none => simp [hlocal] at hstep
        | some next =>
            have hnext' : toTM0Configuration M next = b := by
              simpa [hlocal] using hstep
            obtain ⟨final, hreach, hfinal⟩ := ih next hnext'.symm
            exact ⟨final, TMReaches.step hlocal hreach, hfinal⟩
  exact hLift h start rfl

private theorem tm0_eval_to_halting (M : TuringMachine)
    [Inhabited (Fin M.stateCount)] (input : List (Fin M.symbolCount)) :
    letI : Inhabited (Fin M.symbolCount) := ⟨blankSymbol M⟩
    letI : Inhabited (Fin M.stateCount) := ⟨⟨0, M.states_nonempty⟩⟩
    ∀ {output : Turing.ListBlank (Fin M.symbolCount)},
      output ∈ Turing.TM0.eval (tm0Machine M) input →
      ∃ final, HaltingComputation M (initialConfiguration M input) final ∧
        (toTM0Configuration M final).Tape.right₀ = output := by
  letI : Inhabited (Fin M.symbolCount) := ⟨blankSymbol M⟩
  letI : Inhabited (Fin M.stateCount) := ⟨⟨0, M.states_nonempty⟩⟩
  intro output h
  letI : NeZero M.stateCount := ⟨Nat.ne_of_gt M.states_nonempty⟩
  obtain ⟨cfg, hcfg, hout⟩ := (Part.mem_map_iff _).1 h
  have hcfg' := StateTransition.mem_eval.mp hcfg
  have hstart : toTM0Configuration M (initialConfiguration M input) =
      Turing.TM0.init input := by
    cases input with
    | nil => rfl
    | cons a rest => rfl
  have hreach : StateTransition.Reaches (Turing.TM0.step (tm0Machine M))
      (toTM0Configuration M (initialConfiguration M input)) cfg := by
    rw [hstart]
    exact hcfg'.1
  obtain ⟨final, hreachLocal, hfinal⟩ := tm0Reaches_lift M hreach
  have hstop : tmStep M final = none := by
    have hstop₀ := hcfg'.2
    rw [← hfinal, ← tmStep_toTM0 M final] at hstop₀
    cases hlocal : tmStep M final with
    | none => simp [hlocal]
    | some next => simp [hlocal] at hstop₀
  refine ⟨final, tmReaches_halts hreachLocal hstop, ?_⟩
  calc
    (toTM0Configuration M final).Tape.right₀ = cfg.Tape.right₀ := by rw [hfinal]
    _ = output := hout

private theorem haltingComputation_tm0_result (M : TuringMachine)
    [Inhabited (Fin M.stateCount)]
    (input : List (Fin M.symbolCount)) {final : Configuration M}
    (h : HaltingComputation M (initialConfiguration M input) final) :
    letI : Inhabited (Fin M.symbolCount) := ⟨blankSymbol M⟩
    toTM0Configuration M (initialConfiguration M input) = Turing.TM0.init input →
    Turing.TM0.eval (tm0Machine M) input =
      Part.some ((toTM0Configuration M final).Tape.right₀) := by
  intro hstart
  letI : Inhabited (Fin M.symbolCount) := ⟨blankSymbol M⟩
  have hfinal := haltingComputation_toTM0_evalFrom M h
  rw [hstart] at hfinal
  rw [Part.eq_some_iff]
  simp only [Turing.TM0.eval, Part.mem_map_iff]
  exact ⟨toTM0Configuration M final, hfinal, rfl⟩

/-- A run computes an input/output pair according to the chapter's unary convention. -/
def TuringMachineComputesOn (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (input : List ℕ) (output : ℕ) : Prop :=
  ∃ final, HaltingComputation M
    (initialConfiguration M (unaryTupleInput M hM input)) final ∧
    unaryOutput M final = output

/-- The local finite-state machine computes a partial function on fixed-arity tuples
when its halting configurations encode exactly the graph of that function. -/
def TuringMachineComputes (M : TuringMachine) (hM : 2 ≤ M.symbolCount) (k : ℕ)
    (f : (Fin k → ℕ) →. ℕ) : Prop :=
  ∀ input output, f input = Part.some output ↔
    TuringMachineComputesOn M hM (List.ofFn input) output

/-- Unary specialization matching `Nat.Partrec`'s function type. -/
def TuringMachineComputesUnary (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (f : ℕ →. ℕ) : Prop :=
  ∀ input output, f input = Part.some output ↔
    TuringMachineComputesOn M hM [input] output

private def runOut (M : TuringMachine) (hM : 2 ≤ M.symbolCount) (p : ℕ × ℕ) : Option ℕ :=
  let final := tmRun M (initialConfiguration M (unaryStrokes M hM p.1), p.2)
  Option.casesOn (tmStep M final) (some (unaryOutput M final)) (fun _ => none)

private theorem runOut_primrec (M : TuringMachine) (hM : 2 ≤ M.symbolCount) :
    Primrec (runOut M hM) := by
  have hStart : Primrec (fun p : ℕ × ℕ => initialConfiguration M (unaryStrokes M hM p.1)) :=
    (unaryStart_primrec M hM).comp Primrec.fst
  have hFinal : Primrec (fun p : ℕ × ℕ =>
      tmRun M (initialConfiguration M (unaryStrokes M hM p.1), p.2)) :=
    (tmRun_primrec M).comp (Primrec.pair hStart Primrec.snd)
  have hStep : Primrec (fun p : ℕ × ℕ =>
      tmStep M (tmRun M (initialConfiguration M (unaryStrokes M hM p.1), p.2))) :=
    (tmStep_primrec M).comp hFinal
  have hOutput : Primrec (fun p : ℕ × ℕ =>
      unaryOutput M (tmRun M (initialConfiguration M (unaryStrokes M hM p.1), p.2))) :=
    (unaryOutput_primrec M).comp hFinal
  have hSome : Primrec (fun p : ℕ × ℕ =>
      some (unaryOutput M (tmRun M (initialConfiguration M (unaryStrokes M hM p.1), p.2)))) :=
    Primrec.option_some.comp hOutput
  exact (Primrec.option_casesOn hStep hSome (Primrec₂.const (none : Option ℕ))).of_eq fun _ => rfl

private theorem runOut_eq_some_iff (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (input fuel output : ℕ) :
    runOut M hM (input, fuel) = some output ↔
      tmStep M (tmRun M (initialConfiguration M (unaryStrokes M hM input), fuel)) = none ∧
        unaryOutput M (tmRun M (initialConfiguration M (unaryStrokes M hM input), fuel)) = output := by
  dsimp [runOut]
  cases hstep : tmStep M
      (tmRun M (initialConfiguration M (unaryStrokes M hM input), fuel)) <;> simp [hstep]

private theorem runOut_stable (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (input fuel extra output : ℕ)
    (hresult : runOut M hM (input, fuel) = some output) :
    runOut M hM (input, fuel + extra) = some output := by
  have hspec := (runOut_eq_some_iff M hM input fuel output).mp hresult
  have hstay := tmRun_stays_after_halt M
    (initialConfiguration M (unaryStrokes M hM input)) fuel hspec.1 extra
  apply (runOut_eq_some_iff M hM input (fuel + extra) output).2
  rw [hstay]
  exact hspec

private theorem runOut_mono (M : TuringMachine) (hM : 2 ≤ M.symbolCount) (input : ℕ)
    {m n output : ℕ} (hmn : m ≤ n) (hmem : output ∈ runOut M hM (input, m)) :
    output ∈ runOut M hM (input, n) := by
  have hresult : runOut M hM (input, m) = some output := by
    simpa [Option.mem_def] using hmem
  have hstable := runOut_stable M hM input m (n - m) output hresult
  have hresultN : runOut M hM (input, n) = some output := by
    simpa [Nat.add_sub_of_le hmn] using hstable
  rw [hresultN]
  simp

private theorem runOut_witness_iff (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (f : ℕ →. ℕ) (hcomputes : TuringMachineComputesUnary M hM f)
    (input output : ℕ) :
    f input = Part.some output ↔ ∃ fuel, output ∈ runOut M hM (input, fuel) := by
  constructor
  · intro hvalue
    obtain ⟨final, hhalt, houtput⟩ := (hcomputes input output).mp hvalue
    obtain ⟨fuel, hrun⟩ := haltingComputation_tmRun hhalt
    have hstop := haltingComputation_terminal hhalt
    have hrun' : tmRun M (initialConfiguration M (unaryStrokes M hM input), fuel) = final := by
      simpa [unaryTupleInput] using hrun
    have hresult : runOut M hM (input, fuel) = some output := by
      apply (runOut_eq_some_iff M hM input fuel output).2
      constructor
      · simpa [hrun'] using hstop
      · simpa [hrun'] using houtput
    exact ⟨fuel, by simpa [Option.mem_def] using hresult⟩
  · rintro ⟨fuel, hmem⟩
    have hresult : runOut M hM (input, fuel) = some output := by
      simpa [Option.mem_def] using hmem
    obtain ⟨hstop, houtput⟩ := (runOut_eq_some_iff M hM input fuel output).mp hresult
    have hhalt := tmReaches_halts
      (tmRun_reaches M (initialConfiguration M (unaryStrokes M hM input)) fuel) hstop
    apply (hcomputes input output).mpr
    refine ⟨tmRun M (initialConfiguration M (unaryStrokes M hM input), fuel), ?_, houtput⟩
    simpa [unaryTupleInput] using hhalt

/-- A local unary-input machine computing `f` induces a partial-recursive function. -/
theorem turingMachineComputesUnary_partrec (M : TuringMachine) (hM : 2 ≤ M.symbolCount)
    (f : ℕ →. ℕ) (hcomputes : TuringMachineComputesUnary M hM f) : Nat.Partrec f := by
  let boundedOutput : ℕ → ℕ → Option ℕ := fun input fuel => runOut M hM (input, fuel)
  have hBoundedOutput : Computable₂ boundedOutput :=
    (runOut_primrec M hM).to₂.to_comp
  have hSearch : Partrec (fun input => Nat.rfindOpt (boundedOutput input)) :=
    Partrec.rfindOpt hBoundedOutput
  have hEq : f = fun input => Nat.rfindOpt (boundedOutput input) := by
    funext input
    apply Part.ext
    intro output
    have hMachine : output ∈ f input ↔ TuringMachineComputesOn M hM [input] output := by
      rw [← Part.eq_some_iff]
      exact hcomputes input output
    have hWitness : TuringMachineComputesOn M hM [input] output ↔
        ∃ fuel, output ∈ boundedOutput input fuel := by
      exact (hcomputes input output).symm.trans (runOut_witness_iff M hM f hcomputes input output)
    have hMonotone : ∀ {a m n}, m ≤ n → a ∈ boundedOutput input m → a ∈ boundedOutput input n := by
      intro a m n hmn hmem
      exact runOut_mono M hM input hmn hmem
    have hFound : output ∈ Nat.rfindOpt (boundedOutput input) ↔
        ∃ fuel, output ∈ boundedOutput input fuel :=
      Nat.rfindOpt_mono hMonotone
    exact hMachine.trans (hWitness.trans hFound.symm)
  apply Partrec.nat_iff.mp
  rw [hEq]
  exact hSearch

/-- The worked incrementer trace is a genuine input/output computation. -/
theorem unaryIncrementer_computes_two :
    TuringMachineComputesOn unaryIncrementer (by decide) [2] 3 := by
  unfold TuringMachineComputesOn
  refine ⟨incHalt, ?_, ?_⟩
  · have hstart :
        initialConfiguration unaryIncrementer
          (unaryTupleInput unaryIncrementer (by decide) [2]) = incStart := by
      change initialConfiguration unaryIncrementer
        (List.replicate 2 (unaryStroke unaryIncrementer (by decide))) =
        initialConfiguration unaryIncrementer [incrementerStroke, incrementerStroke]
      rfl
    rw [hstart]
    rcases unaryIncrementer_trace with ⟨h₁, h₂, h₃, h₄, hhalt⟩
    exact HaltingComputation.step h₁ <| HaltingComputation.step h₂ <|
      HaltingComputation.step h₃ <| HaltingComputation.step h₄ <|
      HaltingComputation.halt hhalt
  · simp [unaryOutput, incHalt, incrementerStroke, List.takeWhile]
    rfl

private theorem unaryIncrementer_terminal_conventions :
    letI : Inhabited (Fin unaryIncrementer.symbolCount) := ⟨blankSymbol unaryIncrementer⟩
    tmStep unaryIncrementer incHalt = none ∧
      unaryOutput unaryIncrementer incHalt = 3 ∧
        (toTM0Configuration unaryIncrementer incHalt).Tape.right₀ =
          Turing.ListBlank.mk [blankSymbol unaryIncrementer] := by
  letI : Inhabited (Fin unaryIncrementer.symbolCount) := ⟨blankSymbol unaryIncrementer⟩
  rcases unaryIncrementer_trace with ⟨_, _, _, _, hhalt⟩
  refine ⟨hhalt, ?_, ?_⟩
  · simp [unaryOutput, incHalt, incrementerStroke, List.takeWhile]
    rfl
  · simp [toTM0Configuration, incHalt, Turing.Tape.mk₂, Turing.Tape.mk',
      Turing.Tape.right₀, blankSymbol, unaryIncrementer, incrementerBlank]
    exact Turing.ListBlank.cons_head_tail _

private theorem incrementer_halts_from_blank (left : List (Fin 2)) :
    HaltingComputation unaryIncrementer
      ⟨incrementerState0, left, incrementerBlank, []⟩
      ⟨incrementerState2, incrementerStroke :: left, incrementerBlank, []⟩ := by
  refine HaltingComputation.step
    (c' := ⟨incrementerState1, left, incrementerStroke, []⟩) ?_ ?_
  · simp [tmStep, unaryIncrementer, incrementerState0, incrementerState1,
      incrementerBlank, incrementerStroke]
  refine HaltingComputation.step
    (c' := ⟨incrementerState2, incrementerStroke :: left, incrementerBlank, []⟩) ?_ ?_
  · simp [tmStep, unaryIncrementer, incrementerState1,
      incrementerState2, incrementerBlank, incrementerStroke, blankSymbol]
  apply HaltingComputation.halt
  simp [tmStep, unaryIncrementer, incrementerState2, incrementerBlank]

private theorem incrementer_replicate_append_stroke (n : ℕ) :
    List.replicate n incrementerStroke ++ [incrementerStroke] =
      List.replicate (n + 1) incrementerStroke := by
  simpa using (List.replicate_add n 1 incrementerStroke).symm

private theorem incrementer_halts_from_stroke (n : ℕ) (left : List (Fin 2)) :
    HaltingComputation unaryIncrementer
      ⟨incrementerState0, left, incrementerStroke, List.replicate n incrementerStroke⟩
      ⟨incrementerState2, List.replicate (n + 2) incrementerStroke ++ left,
        incrementerBlank, []⟩ := by
  induction n generalizing left with
  | zero =>
      have hscan : tmStep unaryIncrementer
          ⟨incrementerState0, left, incrementerStroke, []⟩ =
            some ⟨incrementerState0, incrementerStroke :: left, incrementerBlank, []⟩ := by
        simp [tmStep, unaryIncrementer, incrementerState0, incrementerState1,
          incrementerBlank, incrementerStroke, blankSymbol]
      refine HaltingComputation.step hscan ?_
      change HaltingComputation unaryIncrementer
        ⟨incrementerState0, incrementerStroke :: left, incrementerBlank, []⟩
        ⟨incrementerState2, incrementerStroke :: incrementerStroke :: left,
          incrementerBlank, []⟩
      exact incrementer_halts_from_blank (incrementerStroke :: left)
  | succ n ih =>
      have hscan : tmStep unaryIncrementer
          ⟨incrementerState0, left, incrementerStroke,
            List.replicate (n + 1) incrementerStroke⟩ =
            some ⟨incrementerState0, incrementerStroke :: left, incrementerStroke,
              List.replicate n incrementerStroke⟩ := by
        simp [tmStep, unaryIncrementer, incrementerState0, incrementerState1,
          incrementerStroke, List.replicate_succ]
      refine HaltingComputation.step hscan ?_
      have htail := ih (incrementerStroke :: left)
      have hleft :
          List.replicate (n + 2) incrementerStroke ++ (incrementerStroke :: left) =
            List.replicate (n + 3) incrementerStroke ++ left := by
        calc
          _ = (List.replicate (n + 2) incrementerStroke ++ [incrementerStroke]) ++ left := by
            simp [List.append_assoc]
          _ = List.replicate (n + 3) incrementerStroke ++ left := by
            rw [incrementer_replicate_append_stroke]
      change HaltingComputation unaryIncrementer
        ⟨incrementerState0, incrementerStroke :: left, incrementerStroke,
          List.replicate n incrementerStroke⟩
        ⟨incrementerState2, List.replicate (n + 3) incrementerStroke ++ left,
          incrementerBlank, []⟩
      rw [← hleft]
      exact htail

private theorem unaryOutput_strokes (n : ℕ) :
    unaryOutput unaryIncrementer
      ⟨incrementerState2, List.replicate n incrementerStroke, incrementerBlank, []⟩ = n := by
  induction n with
  | zero => simp [unaryOutput]
  | succ n _ =>
      change
        ((incrementerStroke :: List.replicate n incrementerStroke).takeWhile
          (fun a => a.val == 1)).length = Nat.succ n
      simp [incrementerStroke]

private theorem unaryIncrementer_run (n : ℕ) :
    ∃ final, HaltingComputation unaryIncrementer
      (initialConfiguration unaryIncrementer
        (unaryStrokes unaryIncrementer (by decide) n)) final ∧
      unaryOutput unaryIncrementer final = n + 1 := by
  cases n with
  | zero =>
      refine ⟨⟨incrementerState2, [incrementerStroke], incrementerBlank, []⟩, ?_, ?_⟩
      · change HaltingComputation unaryIncrementer
          ⟨incrementerState0, [], incrementerBlank, []⟩
          ⟨incrementerState2, incrementerStroke :: [], incrementerBlank, []⟩
        exact incrementer_halts_from_blank []
      · simpa using unaryOutput_strokes 1
  | succ n =>
      refine ⟨⟨incrementerState2, List.replicate (n + 2) incrementerStroke ++ [],
        incrementerBlank, []⟩, ?_, ?_⟩
      · have hstart :
          initialConfiguration unaryIncrementer
            (unaryStrokes unaryIncrementer (by decide) (n + 1)) =
              ⟨incrementerState0, [], incrementerStroke,
                List.replicate n incrementerStroke⟩ := by
          rfl
        rw [hstart]
        exact incrementer_halts_from_stroke n []
      · change
          ((List.replicate (n + 2) incrementerStroke ++ []).takeWhile
            (fun a : Fin 2 => a.val == 1)).length = n + 1 + 1
        rw [List.append_nil]
        change unaryOutput unaryIncrementer
          ⟨incrementerState2, List.replicate (n + 2) incrementerStroke,
            incrementerBlank, []⟩ = n + 1 + 1
        rw [unaryOutput_strokes (n + 2)]

private theorem haltingComputation_final_unique {M : TuringMachine}
    {start final₁ final₂ : Configuration M}
    (h₁ : HaltingComputation M start final₁)
    (h₂ : HaltingComputation M start final₂) : final₁ = final₂ := by
  induction h₁ generalizing final₂ with
  | halt hstop =>
      cases h₂ with
      | halt _ => rfl
      | step hstep _ => rw [hstop] at hstep; cases hstep
  | @step c c' final hstep hrest ih =>
      cases h₂ with
      | halt hstop => rw [hstep] at hstop; cases hstop
      | @step _ c₂ _ hstep₂ hrest₂ =>
          have hcfg : c' = c₂ := Option.some.inj (hstep.symm.trans hstep₂)
          subst c₂
          exact ih hrest₂

/-- The finite-state incrementer computes `n ↦ n + 1` for every unary input. -/
theorem unaryIncrementer_computes :
    TuringMachineComputesUnary unaryIncrementer (by decide)
      (fun n => Part.some (n + 1)) := by
  change ∀ input output, Part.some (input + 1) = Part.some output ↔
    TuringMachineComputesOn unaryIncrementer (by decide) [input] output
  intro input output
  constructor
  · intro h
    have hvalue : input + 1 = output := Part.some_inj.mp h
    subst output
    obtain ⟨final, hrun, houtput⟩ := unaryIncrementer_run input
    refine ⟨final, ?_, houtput⟩
    simpa [unaryTupleInput] using hrun
  · rintro ⟨final, hrun, houtput⟩
    obtain ⟨expected, hexpected, hvalue⟩ := unaryIncrementer_run input
    have hfinal := haltingComputation_final_unique hrun hexpected
    subst final
    have hresult : input + 1 = output := hvalue.symm.trans houtput
    exact congrArg Part.some hresult

/-- The incrementer’s unary function is partial recursive by the machine simulation theorem. -/
theorem unaryIncrementer_is_partrec : Nat.Partrec (fun n => Part.some (n + 1)) :=
  turingMachineComputesUnary_partrec unaryIncrementer (by decide)
    (fun n => Part.some (n + 1)) unaryIncrementer_computes

private def primeDivisorRelation (n d : ℕ) : Prop := 2 ≤ d ∧ d ∣ n

private noncomputable def primeSearch (n : ℕ) : ℕ := by
  classical
  exact boundedSearch (fun x : ℕ => x) primeDivisorRelation n

/-- Bounded divisor search is a total decision procedure for primality. -/
@[book_ref "ch05-ex-primes"]
theorem primes_are_decidable : DecidableSet {n : ℕ | Nat.Prime n} := by
  classical
  let R : ℕ → ℕ → Prop := primeDivisorRelation
  have hMod : Primrec (fun p : ℕ × ℕ => p.1 % p.2) :=
    Primrec₂.comp (f := Nat.mod) (g := Prod.fst) (h := Prod.snd)
      Primrec.nat_mod Primrec.fst Primrec.snd
  have hModZero : PrimrecPred (fun p : ℕ × ℕ => p.1 % p.2 = 0) :=
    Primrec.eq.comp hMod (Primrec.const 0)
  have hDiv : PrimrecPred (fun p : ℕ × ℕ => p.2 ∣ p.1) := by
    exact hModZero.of_eq fun p => by simp [Nat.dvd_iff_mod_eq_zero]
  have hLower : PrimrecPred (fun p : ℕ × ℕ => 2 ≤ p.2) :=
    Primrec.nat_le.comp (Primrec.const 2) Primrec.snd
  have hR : PrimrecRel R :=
    (PrimrecPred.primrecRel (PrimrecPred.and hLower hDiv)).of_eq fun n d => by rfl
  have hBound := boundedSearch_primitiveRecursive (b := fun n : ℕ => n) R
    Primrec.id hR
  have hSearch : Primrec primeSearch := by
    unfold primeSearch
    exact hBound.1
  have hSearchEq : PrimrecPred (fun n : ℕ => primeSearch n = n) :=
    Primrec.eq.comp hSearch Primrec.id
  have hTwo : PrimrecPred (fun n : ℕ => 2 ≤ n) :=
    Primrec.nat_le.comp (Primrec.const 2) Primrec.id
  have hComputed : ComputablePred (fun n : ℕ => 2 ≤ n ∧ primeSearch n = n) :=
    (PrimrecPred.and hTwo hSearchEq).computablePred
  have hCorrect (n : ℕ) : Nat.Prime n ↔ 2 ≤ n ∧ primeSearch n = n := by
    rw [Nat.prime_def_lt']
    constructor
    · rintro ⟨h2, hNoDiv⟩
      refine ⟨h2, ?_⟩
      have hle : primeSearch n ≤ n := by
        unfold primeSearch boundedSearch
        exact Nat.sub_le _ _
      by_contra hne
      have hlt : primeSearch n < n := by omega
      have hlt' : boundedSearch (fun x : ℕ => x) R n < n := by
        simpa [primeSearch, R, primeDivisorRelation] using hlt
      have ⟨d, hdn, hRdn⟩ := (boundedSearch_lt_iff (fun x : ℕ => x) R n).mp hlt'
      exact hNoDiv d hRdn.1 hdn hRdn.2
    · rintro ⟨h2, hEq⟩
      refine ⟨h2, ?_⟩
      intro d hd2 hdn hdiv
      have hlt : primeSearch n < n := by
        have := (boundedSearch_lt_iff (fun x : ℕ => x) R n).2 ⟨d, hdn, ⟨hd2, hdiv⟩⟩
        simpa [primeSearch, R, primeDivisorRelation] using this
      omega
  exact hComputed.of_eq fun n => by simpa only [Set.mem_ofPred_eq] using (hCorrect n).symm

def boundedSum {k : ℕ} (f : List.Vector ℕ (k + 1) → ℕ)
    (v : List.Vector ℕ (k + 1)) : ℕ :=
  v.head.rec 0 (fun i s => s + f (i ::ᵥ v.tail))

def boundedProduct {k : ℕ} (f : List.Vector ℕ (k + 1) → ℕ)
    (v : List.Vector ℕ (k + 1)) : ℕ :=
  v.head.rec 1 (fun i s => s * f (i ::ᵥ v.tail))

private theorem boundedSum_primitiveRecursive {k : ℕ}
    (f : List.Vector ℕ (k + 1) → ℕ) (hf : Nat.Primrec' f) :
    Nat.Primrec' (boundedSum f) := by
  let hInput : @Nat.Primrec'.Vec (k + 3) (k + 1)
      (fun w : List.Vector ℕ (k + 3) => w.head ::ᵥ w.tail.tail.tail) := by
    apply Nat.Primrec'.cons Nat.Primrec'.head
    intro i
    exact Nat.Primrec'.tail (Nat.Primrec'.tail (Nat.Primrec'.tail (Nat.Primrec'.get i)))
  have hF : Nat.Primrec' (fun w : List.Vector ℕ (k + 3) => f (w.head ::ᵥ w.tail.tail.tail)) :=
    Nat.Primrec'.comp' hf hInput
  have hStep : Nat.Primrec' (fun w : List.Vector ℕ (k + 3) =>
      w.tail.head + f (w.head ::ᵥ w.tail.tail.tail)) :=
    Nat.Primrec'.add.comp₂ _ (Nat.Primrec'.tail Nat.Primrec'.head) hF
  have hRec := Nat.Primrec'.prec' Nat.Primrec'.head (Nat.Primrec'.const 0) hStep
  exact hRec.of_eq fun v => rfl

private theorem boundedProduct_primitiveRecursive {k : ℕ}
    (f : List.Vector ℕ (k + 1) → ℕ) (hf : Nat.Primrec' f) :
    Nat.Primrec' (boundedProduct f) := by
  let hInput : @Nat.Primrec'.Vec (k + 3) (k + 1)
      (fun w : List.Vector ℕ (k + 3) => w.head ::ᵥ w.tail.tail.tail) := by
    apply Nat.Primrec'.cons Nat.Primrec'.head
    intro i
    exact Nat.Primrec'.tail (Nat.Primrec'.tail (Nat.Primrec'.tail (Nat.Primrec'.get i)))
  have hF : Nat.Primrec' (fun w : List.Vector ℕ (k + 3) => f (w.head ::ᵥ w.tail.tail.tail)) :=
    Nat.Primrec'.comp' hf hInput
  have hStep : Nat.Primrec' (fun w : List.Vector ℕ (k + 3) =>
      w.tail.head * f (w.head ::ᵥ w.tail.tail.tail)) :=
    Nat.Primrec'.mul.comp₂ _ (Nat.Primrec'.tail Nat.Primrec'.head) hF
  have hRec := Nat.Primrec'.prec' Nat.Primrec'.head (Nat.Primrec'.const 1) hStep
  exact hRec.of_eq fun v => rfl

/-- Primitive-recursive functions are closed under explicit substitution, cases, bounded sums, and bounded products. -/
@[book_ref "ch05-prop-primrec-closure"]
theorem primitive_recursive_closure :
    (∀ {n m : ℕ} {f : List.Vector ℕ m → ℕ}
      {g : List.Vector ℕ n → List.Vector ℕ m}, Nat.Primrec' f → Nat.Primrec'.Vec g →
      Nat.Primrec' (fun v => f (g v))) ∧
    (∀ {k : ℕ} {p : List.Vector ℕ k → Prop} [DecidablePred p]
      {f g : List.Vector ℕ k → ℕ}, PrimrecPred p → Nat.Primrec' f → Nat.Primrec' g →
      Nat.Primrec' (fun v => if p v then f v else g v)) ∧
    (∀ {k : ℕ} {f : List.Vector ℕ (k + 1) → ℕ}, Nat.Primrec' f →
      Nat.Primrec' (boundedSum f) ∧ Nat.Primrec' (boundedProduct f)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n m f g hf hg
    exact Nat.Primrec'.comp' hf hg
  · intro k p _ f g hp hf hg
    exact Nat.Primrec'.of_prim (Primrec.ite hp (Nat.Primrec'.to_prim hf) (Nat.Primrec'.to_prim hg))
  · intro k f hf
    exact ⟨boundedSum_primitiveRecursive f hf, boundedProduct_primitiveRecursive f hf⟩

end LogicAndComputation.Computability

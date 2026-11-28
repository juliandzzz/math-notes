#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, recall, proof, proof-sketch, reference-note, lean-source
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/common/tables.typ": data-table

= Proof Theory: Sequent Calculus and Normal Forms <adv02>

Completeness equates provability with semantic consequence, but says nothing about the internal shape of derivations. Normalization in natural deduction and cut elimination in the sequent calculi LK and LJ establish the subformula property, yielding syntactic consistency proofs and the intuitionistic disjunction property. Proof-term assignment maps these reductions to $beta$-reduction in typed lambda calculus, while proof enumeration separates semidecidability of first-order theoremhood from decidability.

== Normal derivations

Rules come in pairs, and a pair can cancel out: proving $A and B$ and immediately
extracting $A$ is a detour, as is assuming $A$, deriving $B$, concluding $A -> B$,
and then applying the result to a proof of $A$. A derivation without such detours is
normal.

#definition("Normal derivation")[
  A _maximum formula_ is an occurrence that is both the conclusion of an introduction
  rule and the major premise of an elimination rule. A direct reduction removes this
  detour; for example, $and I$ followed by $and E_1$ is replaced by the proof of the
  first conjunct, and $-> I$ followed by $-> E$ is replaced by proof substitution.
  For $or E$ and $exists E$, an elimination of their result can also be a detour;
  the associated permutative conversion moves that elimination into the branch or
  branches. An intuitionistic derivation is _normal_ when it contains neither
  kind of detour.
] <ch03-def-normal>

#theorem("Normal form")[
  Every derivation in intuitionistic natural deduction can be transformed by
  direct reductions and permutative conversions into a normal derivation with
  the same conclusion and no more open assumptions.
] <ch03-thm-normal>

#proof-sketch[
  Direct reductions and permutative conversions preserve the conclusion and
  do not add open assumptions. Reducing an implication detour substitutes the
  argument proof at every discharged occurrence, so it can duplicate other
  detours. Thus counting maximum formulas alone does not prove termination.
  The standard normalization proof chooses reductions by the degrees and
  lengths of maximum formulas and segments, controlling which subderivations
  are duplicated. See MLC #("\u{00A7}")6.8 for the normalization argument; the related
  sequent-calculus result is cut elimination (@ch03-thm-cut-elimination).
] <ch03-thm-normal-sketch>

In normal derivations, elimination chains start from assumptions and no introduction
is immediately undone. A chain can end in a compound formula. The corresponding
restriction on formulas in cut-free sequent proofs is the subformula property
(@ch03-thm-subformula).

== Sequent calculus

A sequent writes the whole state of a derivation as one object: assumptions on the
left, conclusions on the right.

#definition("Sequent")[
  A _sequent_ is an expression $Gamma arrow.r.double Delta$ where $Gamma$ and
  $Delta$ are finite multisets of formulas. It is read as "the conjunction of
  $Gamma$ entails the disjunction of $Delta$". In an _intuitionistic_ sequent
  calculus $Delta$ is required to have at most one formula; in a _classical_ one
  $Delta$ is unrestricted.
] <ch03-def-sequent>

#definition("The classical sequent calculus LK")[
  The rules of *LK* are the following, with $Gamma, Delta$ arbitrary finite
  multisets and $A, B$ formulas; $not A$ abbreviates $A -> perp$.

  #set text(size: 8.5pt)
    #data-table(
    (
      ([Identity], [$A, Gamma arrow.r.double A, Delta$ (Ax), and from $Gamma arrow.r.double Delta, A$ and $A, Gamma arrow.r.double Delta$ infer $Gamma arrow.r.double Delta$ (Cut)]),
      ([Structural], [from $Gamma arrow.r.double Delta$ infer $A, Gamma arrow.r.double Delta$ (WL) and $Gamma arrow.r.double Delta, A$ (WR); from $A, A, Gamma arrow.r.double Delta$ infer $A, Gamma arrow.r.double Delta$ (CL), dually (CR); exchange of two adjacent formulas on either side (XL, XR)]),
      ([$and$], [from $A, B, Gamma arrow.r.double Delta$ infer $A and B, Gamma arrow.r.double Delta$ ($and L$); from $Gamma arrow.r.double Delta, A$ and $Gamma arrow.r.double Delta, B$ infer $Gamma arrow.r.double Delta, A and B$ ($and R$)]),
      ([$or$], [from $A, Gamma arrow.r.double Delta$ and $B, Gamma arrow.r.double Delta$ infer $A or B, Gamma arrow.r.double Delta$ ($or L$); from $Gamma arrow.r.double Delta, A$ infer $Gamma arrow.r.double Delta, A or B$ ($or R_1$), dually ($or R_2$)]),
      ([$->$], [from $Gamma arrow.r.double Delta, A$ and $B, Gamma arrow.r.double Delta$ infer $A -> B, Gamma arrow.r.double Delta$ ($-> L$); from $A, Gamma arrow.r.double Delta, B$ infer $Gamma arrow.r.double Delta, A -> B$ ($-> R$)]),
      ([$perp$], [from nothing infer $perp, Gamma arrow.r.double Delta$ ($perp L$); there is no right rule for $perp$]),
      ([Quantifiers], [from $A[t\/x], Gamma arrow.r.double Delta$ infer $forall x, A, Gamma arrow.r.double Delta$ ($forall L$); from $Gamma arrow.r.double Delta, A$ infer $Gamma arrow.r.double Delta, forall x, A$ ($forall R$, with $x$ not free in $Gamma, Delta$); dually for $exists$, with the eigenvariable condition on the left and a term on the right]),
    ),
    columns: (auto, 1fr),
    header: ([*Group*], [*Rules*]),
    size: 8.5pt,
  )

  The _intuitionistic_ calculus *LJ* keeps the sequent discipline of @ch03-def-sequent,
  so a succedent is empty or a single formula $C$. Most rules are read as in the table
  with $Delta$ specialized to that succedent --- empty for the right rules and $C$ for the
  left rules --- since with that specialization every premise also has at most one formula
  on the right: this covers the axiom, $and R$, $-> R$, $or L$, $forall L$, $forall R$,
  $exists L$, $exists R$, and $perp L$ in the same version. The remaining rules need
  explicit statements. For $or$ on the right, from $Gamma arrow.r.double A$ infer
  $Gamma arrow.r.double A or B$ ($or R_1$), and from $Gamma arrow.r.double B$ infer
  $Gamma arrow.r.double A or B$ ($or R_2$), with no succedent context. For $->$ on the
  left, LK's rule sends $Delta$ into both premises, and its left premise
  $Gamma arrow.r.double Delta, A$ would carry $A$ together with $Delta$, which a
  one-formula succedent cannot express; the rule in LJ is instead: from
  $Gamma arrow.r.double A$ and $B, Gamma arrow.r.double C$ infer
  $A -> B, Gamma arrow.r.double C$, where the left premise has no succedent formula
  beyond $A$ and the succedent $C$ of the conclusion occurs only in the right premise.
  Cut is single-sided for the same reason: from $Gamma arrow.r.double A$ and
  $A, Gamma arrow.r.double C$ infer $Gamma arrow.r.double C$.
  Right contraction has no instance under the at-most-one-formula discipline and is
  absent from LJ; right weakening applies only to an empty succedent (from
  $Gamma arrow.r.double$ infer $Gamma arrow.r.double A$). Left weakening, left
  contraction, exchange, and the eigenvariable restrictions of $forall R$ and
  $exists L$ are as in LK.
] <ch03-def-lk>

#definition("Structural rules, identity, cut")[
  The structural rules have a reading: _weakening_ says extra assumptions and extra
  conclusions may be ignored; _contraction_ says a repeated assumption counts once;
  _exchange_ says the order of the lists is irrelevant; _identity_ (Ax) says every
  formula entails itself; and _cut_ says a proved lemma may be used, i.e. it is
  transitivity of the consequence relation. A derivation that uses no cut is
  _cut-free_.
] <ch03-def-structural>

#definition("Cut-free derivation")[
  A derivation in LK or LJ is _cut-free_ when it contains no instance of Cut. Cut is
  the only rule that makes a formula disappear, and cut-free derivations therefore
  have the subformula property of @ch03-thm-subformula.
] <ch03-def-cutfree>

#proposition("Identity is derivable for arbitrary formulas")[
  For every quantifier-free formula $A$ the sequent $A, Gamma arrow.r.double A, Delta$
  has a cut-free derivation.
] <ch03-prop-identity>

#proof[
  Induction on $A$. For an atom this is the axiom (Ax). If $A = B and C$, take the
  derivations of $B, Gamma arrow.r.double B, Delta$ and
  $C, Gamma arrow.r.double C, Delta$ given by the induction hypothesis, weaken the
  first to $B, C, Gamma arrow.r.double B, Delta$ and the second to
  $B, C, Gamma arrow.r.double C, Delta$, apply $and R$ to obtain
  $B, C, Gamma arrow.r.double B and C, Delta$, and apply $and L$. If $A = B or C$,
  apply $or R_1$ and $or R_2$ to the two derivations and then $or L$. If
  $A = B -> C$, weaken the first derivation to $B, Gamma arrow.r.double B, Delta, C$
  and the second to $C, B, Gamma arrow.r.double C, Delta$, apply $-> L$ with the
  premises $B, Gamma arrow.r.double Delta, B, C$ and $C, B, Gamma arrow.r.double
  Delta, C$ obtained from them by exchange, and conclude
  $B -> C, B, Gamma arrow.r.double C, Delta$; one application of $-> R$ then gives
  $B -> C, Gamma arrow.r.double B -> C, Delta$.
]

#reference-note[
  The quantifier cases of @ch03-prop-identity need a renaming of the eigenvariable
  and are proved in MLC Prop. 6.1.1, which shows in one induction that the axiom
  rule may be restricted to atoms while $Gamma, A arrow.r.double A, Delta$ remains
  derivable for every $A$.
]

#example("A cut-free derivation of excluded middle")[
  In LK the sequent $arrow.r.double A or not A$ has a cut-free derivation. Writing
  $not A$ as $A -> perp$:

  ```text
  1  A => A                          Ax
  2  A => A, Bot                       WR 1
  3  => A, A -> Bot                     ->R 2
  4  => A -> Bot, A                     XR 3
  5  => A -> Bot, A \/ (A -> Bot)           \/R_1 4
  6  => A \/ (A -> Bot), A -> Bot           XR 5
  7  => A \/ (A -> Bot), A \/ (A -> Bot)     \/R_2 6
  8  => A \/ (A -> Bot)                  CR 7
  ```

  Line 7 applies $or R_2$ to the formula $A -> perp$, the right disjunct of the
  disjunction on the right, producing a second copy of the disjunction; contraction then
  removes it.
  This is the standard shape of a classical cut-free proof of a disjunction: the work
  is done by contractions on the right.
] <ch03-ex-cutfree-lem>

#example("A derivation with a cut")[
  Let $A$ and $B$ be distinct propositional letters and $C = A or not A$. Using $arrow.r.double C$ as a lemma, we derive
  $arrow.r.double (A -> B) -> (not A or B)$:

  ```text
  1   A => B, A                           Ax
  2   B, A => B                           Ax
  3   A, A -> B => B                      ->L 1, 2
  4   A, A -> B => ~A \/ B                  \/R_2 3
  5   ~A => ~A                            Ax
  6   ~A, A -> B => ~A                     WL 5
  7   ~A, A -> B => ~A \/ B                 \/R_1 6
  8   A \/ ~A, A -> B => ~A \/ B             \/L 4, 7
  9   => A \/ ~A                           the previous example
  10  A -> B => ~A \/ B                     Cut 9 (weakened), 8
  11  => (A -> B) -> (~A \/ B)               ->R 10
  ```

  The cut formula $C = A or not A$ is not a subformula of the endsequent: it
  mentions a disjunction of $A$ with its negation, and no such formula occurs in
  $(A -> B) -> (not A or B)$. This is exactly why the subformula property
  (@ch03-thm-subformula) is a property of cut-free derivations only. The example also
  shows the intended use of cut: it is the rule that lets one prove a lemma once and
  use it wherever it helps, as in mathematical writing.
] <ch03-ex-lk-cut>

== Cut elimination

Cut elimination shows that every sequent derivable in LK or LJ has a cut-free
derivation, which yields the subformula property (@ch03-thm-subformula). The proof
inducts lexicographically on cut formula size and derivation height: principal cuts
split into cuts on strictly smaller subformulas, while commuting cuts move upward past
other rules at the cost of possible duplication under contraction.

#definition("Size, height, cut rank")[
  The _size_ $|A|$ of a formula is the number of nodes in its formation tree:
  $|P| = 1$ for atoms, $|A and B| = |A| + |B| + 1$, and similarly for the other
  connectives and for the quantifiers, each of which adds one. The _height_ of a
  derivation is the height of its tree. Its _cut rank_ is the maximum of $|C|$ over
  all cut formulas $C$ occurring in it, and $0$ if there is no cut.
] <ch03-def-cut-rank>

#lemma("Reduction lemma")[
  Let $d$ be a derivation of $Gamma arrow.r.double Delta$ whose last inference is a
  cut with cut formula $C$, left premise $Gamma arrow.r.double Delta, C$ and right
  premise $C, Gamma arrow.r.double Delta$, and suppose that both premises have cut
  rank $< |C|$. Then $Gamma arrow.r.double Delta$ has a derivation of cut rank
  $< |C|$.
] <ch03-lem-reduction>

#proof-sketch[
  For noncontracting last rules, reduce a principal cut by formula size or
  permute a nonprincipal cut upward to smaller premise heights. Contraction
  requires the strengthened induction described below.

  _Principal case._ Both premises end in the rule that introduces $C$. Take
  $C = A -> B$: the first premise ends in $-> R$ with premise
  $A, Gamma arrow.r.double Delta, B$, and the second ends in $-> L$ with premises
  $Gamma arrow.r.double Delta, A$ and $B, Gamma arrow.r.double Delta$. Replace the
  cut on $A -> B$ by two cuts of strictly smaller rank: cut $A$ between
  $Gamma arrow.r.double Delta, A$ and $A, Gamma arrow.r.double Delta, B$, obtaining
  $Gamma arrow.r.double Delta, B$, and then cut $B$ between that sequent and
  $B, Gamma arrow.r.double Delta$, obtaining $Gamma arrow.r.double Delta$. The cases
  $C = A and B$ and $C = A or B$ are the same idea with one or two smaller cuts; the
  quantifier cases use the substitution and inversion lemmas (MLC Lemmas 6.4.4 and
  6.4.5) to align the eigenvariable with the term.

  _Axiom cases._ If an initial sequent is witnessed by a formula other than the
  distinguished cut occurrence, that formula persists on both sides of the
  endsequent, which is itself an initial sequent. If the left premise is an
  axiom whose distinguished right occurrence is $C$, then $C$ occurs in $Gamma$;
  contract the extra $C$ in the right premise. Symmetrically, if the right
  premise is an axiom whose distinguished left occurrence is $C$, then $C$
  occurs in $Delta$ and the left premise contracts to the endsequent.

  _Commuting cases._ If $C$ is not principal in one premise, move the cut past
  its last rule, renaming eigenvariables when needed. A contraction on $C$ has
  two occurrences above it; simply performing two separate cuts need not lower
  the height measure for the second cut. The standard proof strengthens the
  induction to a generalized cut that removes all distinguished occurrences of
  $C$ simultaneously, so it can pass contraction in one step. MLC
  #("\u{00A7}")6.4 and #("\u{00A7}")6.5 give the commutations for classical
  and intuitionistic sequent calculi, respectively.
] <ch03-lem-reduction-sketch>

#theorem("Cut elimination for LK and LJ")[
  Every derivation in LK of a sequent has a cut-free derivation of the same sequent,
  and likewise for LJ.
] <ch03-thm-cut-elimination>

#proof-sketch[
  Induct on the cut rank $r$. If $r = 0$ there is nothing to do. Otherwise choose a
  cut of rank $r$ that is uppermost, so every cut above it has rank $< r$; the two
  premises of that cut satisfy the hypothesis of @ch03-lem-reduction, and the lemma
  replaces the cut by a derivation of the same sequent with cut rank $< r$, leaving
  the rest of the derivation unchanged. Doing this to each cut of rank $r$ in turn
  removes them all, so the cut rank has decreased and the induction hypothesis
  finishes the proof. The commutations with $or L$, $and R$, the contractions and the
  weakenings are the routine cases; MLC Theorem 6.4.1 gives them for the one-sided
  classical calculus and Theorem 6.5.3 for minimal and intuitionistic logic.
] <ch03-thm-cut-elimination-sketch>

#theorem("Subformula property")[
  Every formula occurring in a cut-free derivation of $Gamma arrow.r.double Delta$ is
  a _generalized subformula_ of a formula in $Gamma union Delta$: it belongs to the
  least set containing the formulas of $Gamma union Delta$ and closed under taking
  immediate subformulas and under substituting terms for free variables (MLC
  Def. 6.1.3).
] <ch03-thm-subformula>

#proof[
  First, the generalized-subformula relation is transitive: if $B$ is a generalized
  subformula of $A$ and $C$ is one of $B$, then $C$ is one of $A$. This is an
  induction on $B$, checking the definition clause by clause.

  Now induct on the cut-free derivation $d$ of $Gamma arrow.r.double Delta$. If $d$ is
  an axiom $A, Gamma' arrow.r.double A, Delta'$, the formulas occurring are those of
  $Gamma' union Delta'$ together with $A$, and
  and
$
    Gamma' union Delta' union {A} subset.eq Gamma union Delta.
$
  logical rule, its active formulas are immediate subformulas of the principal
  formula of the conclusion and its context formulas are unchanged; by the induction
  hypothesis the formulas of each premise are generalized subformulas of formulas in
  the premise's sequent, which by transitivity are generalized subformulas of formulas
  in the conclusion's sequent. For $forall L$ the instance $A[t\/x]$ is a generalized
  subformula of $forall x, A$ by the definition, and for $forall R$ the eigenvariable
  formula $A$ is one as well. If $d$ ends in a structural rule, every formula of the
  premise already occurs in the conclusion, so the claim
  follows from the induction hypothesis and transitivity. Cut is excluded. Applying
  the result at the root gives the claim for the endsequent.
]

#corollary("Consistency")[
  The empty sequent $arrow.r.double$ (empty antecedent and empty succedent) has no
  derivation in LK, and neither does $arrow.r.double perp$.
] <ch03-cor-consistency>

#proof[
  By @ch03-thm-cut-elimination it suffices to rule out cut-free derivations. We show
  by induction on height that no cut-free derivation concludes in a sequent with no
  Neither the empty sequent nor $arrow.r.double perp$ is an identity axiom or the
  conclusion of a left rule, since neither has an antecedent. No logical
  right rule introduces $perp$. Neither sequent can be the conclusion of a
  weakening or contraction unless there is at least one formula on the side
  where the rule acts. For the empty sequent this rules out both operations.
  For $arrow.r.double perp$, right weakening would require the already excluded
  empty sequent. Right contraction is handled by the same induction for all
  sequents with empty antecedent and any number of copies of $perp$ in the
  succedent: all structural premises are in that family and have shorter
  derivations. Exchange, if written explicitly, also just yields a shorter
  derivation in the same family.
]

#corollary("Disjunction property for LJ")[
  If $arrow.r.double A or B$ is derivable in LJ, then $arrow.r.double A$ or
  $arrow.r.double B$ is derivable in LJ.
] <ch03-cor-disjunction>

#proof[
  Take a cut-free derivation of $arrow.r.double A or B$, which exists by
  @ch03-thm-cut-elimination, and consider its last rule. The rule is not an axiom,
  since the antecedent is empty. It is not a left rule, all of which put a formula in
  the antecedent, nor a right rule other than $or R$, since the succedent formula is
  a disjunction. It is not a right weakening, whose premise would be a derivation of
  the empty sequent, excluded by @ch03-cor-consistency, nor a right contraction, which
  needs two formulas on the right while LJ allows at most one. Exchange on either side
  leaves the sequent unchanged up to order, and the induction hypothesis applies to
  the shorter derivation. Hence the last rule is $or R_1$ or $or R_2$, and its premise
  is $arrow.r.double A$ or $arrow.r.double B$.
]

Classical logic proves $P or not P$ for a propositional letter $P$, but neither
disjunct is a theorem, as opposite valuations of $P$ show. The proof of the
disjunction property for LJ uses a feature of the calculus: the restriction
to one formula on the right.
relation of provability alone.

#remark("The cost of cut elimination")[
  Eliminating cuts can make a derivation vastly longer, and the blow-up is real,
  not an artifact of the proof. A bound for one rank-reduction step is not a
  bound for eliminating cuts of all ranks: the bounds must be iterated. Families
  of formulas exhibit exponential differences in proof length. Cut-free proofs
  support analytic proof search, whereas cuts allow proofs to reuse lemmas.
]

== Proof terms and the correspondence with Lean

A natural-deduction derivation is a tree of rule applications, and a proof term is the
same tree read as an expression. Assumptions become variables, $-> I$ becomes
abstraction, $-> E$ becomes application, and the other connectives have their standard
term constructors. Nothing is lost: the derivation can be recovered from the term.

#definition("Proof term assignment")[
  Fix a context $Gamma = A_0, dots, A_(n-1)$ and distinct variables
  $x_0, dots, x_(n-1)$ with $x_i : A_i$. Each derivation of $A$ from $Gamma$ is
  assigned a term $t$ with $Gamma tack.r t : A$ by the clauses of the table.

  #set text(size: 8.5pt)
    #data-table(
    (
      ([assumption $A_i$], [$x_i$], [a variable `x : A`]),
      ([$-> I$ discharging $A$], [$lambda x, t$], [`fun x => t`]),
      ([$-> E$], [$t u$], [`t u`]),
      ([$and I$], [$lr(chevron.l  t, u  chevron.r)$], [the pair `<t, u>`]),
      ([$and E_1$, $and E_2$], [$t.1$, $t.2$], [`.1`, `.2`]),
      ([$or I_1$, $or I_2$], [$"inl" t$, $"inr" t$], [`Or.inl t`, `Or.inr t`]),
      ([$or E$], [$"cases" t "with" | "inl" x => u | "inr" y => v$], [`Or.elim t (fun x => u) (fun y => v)`]),
      ([$perp E$], [$"exfalso" t$], [`False.elim t`]),
      ([$"(DNE)"$], [$"byContradiction" t$], [`Classical.byContradiction t`]),
    ),
    columns: (auto, auto, 1.4fr),
    header: ([*Rule*], [*Term*], [*Lean*]),
    size: 8.5pt,
  )
] <ch03-def-proof-term>

#key-idea[
  Discharge is binding, and open assumptions are free variables. The context of a
  derivation is the typing context of the term. The use of a lemma is proof-term
  substitution; for an implication introduction immediately followed by elimination
  it is $beta$-reduction. The other connectives have their own computation rules,
  and normalizing disjunction or existential elimination can require permutative
  conversions as well. This is the Curry--Howard correspondence developed in
  Part III #part-ref(<ch07>, [Chapter 5]).
]

Under this correspondence, a Lean proof is a term whose type is the theorem statement,
and Lean's kernel validates the proof by type-checking that term against the inference
rules of dependent type theory.

The module `lean/Foundations/ProofSystems.lean` makes this concrete for the
implicational fragment. Derivability is an inductive family indexed by a list of
assumptions and a conclusion, and its three constructors are the hypothesis rule, the
introduction rule and the elimination rule.

#block(breakable: false)[
  #lean-source("/lean/Foundations/ProofSystems.lean", "ch03-deriv")
  #lean-snippet("/lean/Foundations/ProofSystems.lean", "ch03-deriv")
]

Each `have` in `derives_trans` is a line of a derivation in list form, and the final
`Derives.impE hBC hB` is the last rule application. The weakening lemma proved in the
module by induction on derivations is @ch03-prop-weakening-nd, and the two Hilbert
axioms appear as `derives_K` and `derives_S`, which is @ch03-thm-hilbert-to-nd for
those two schemas.

Soundness for this toy system is checked as well. The semantics interprets atoms by
propositions and implication by the function space, so a derivation becomes a function
from proofs of the assumptions to a proof of the conclusion.

#block(breakable: false)[
  #lean-source("/lean/Foundations/ProofSystems.lean", "ch03-soundness")
  #lean-snippet("/lean/Foundations/ProofSystems.lean", "ch03-soundness")
]

The next region applies `soundness` contrapositively to prove underivability: the
valuation setting $A$ false and $B$ true refutes $(A -> B) -> A$, so no derivation from
the empty context exists.

#block(breakable: false)[
  #lean-source("/lean/Foundations/ProofSystems.lean", "ch03-nonvacuity")
  #lean-snippet("/lean/Foundations/ProofSystems.lean", "ch03-nonvacuity")
]

What is *not* claimed here, and what the module does not formalize, is soundness for
full first-order logic or the general metatheorems of these notes. The module checks
one small system completely; the general statements are proved in the text and in
@co8.


== Proof systems and semantics

Completeness equates the consequence relations of the proof systems in @co8, not the
sizes or proof-search properties of their derivations.

#remark("One relation, many derivations")[
  The relation $T tack.r phi$ is fixed; the derivations that witness it are not. A Hilbert
  derivation is a sequence with one rule, easy to define and hard to find; a
  natural-deduction derivation follows the shape of the conclusion but has no canonical
  form once $or E$ and classical rules are present; a cut-free sequent derivation is built
  bottom-up by decomposing the endsequent, which makes it the right object for proof search
  but can make it exponentially larger than a derivation with cut (@co8). Resolution and
  the propositional decision procedures of LAMR #("\u{00A7}")6--8 are yet other presentations, chosen
  because they are efficient for machines rather than readable for people. All of them
  define the same consequence relation on the same language; what differs is the *proof
  search problem*, and complexity statements must be made about a chosen system, not about
  the relation.
]

#recall("Decidable and semidecidable sets")[
  By #part-ref(<ch05-def-decidable>, [Part III's definition of decidable sets]),
  #part-ref(<ch05-def-semidecidable>, [semidecidability]), and
  #part-ref(<ch05-thm-ce-characterizations>, [the equivalence of c.e. and semidecidable sets]),
  a set $S subset.eq NN$ is *decidable* if an algorithm halts with a yes/no answer on every
  input, and *computably enumerable* (*semidecidable*) if an algorithm halts on $n$
  precisely when $n in S$ (equivalently, $S$ is empty or the range of a computable function).
  Here we use these notions from Part III #part-ref(<ch05>, [Chapter 2]) at the level of
  informal algorithms.
]

Formulas and derivations are finite strings over a finite alphabet, so they can be coded as
natural numbers, and "algorithm" means an algorithm on these codes.

#theorem("Provability is semidecidable")[
  Let $T$ be a computably axiomatized theory in a language with decidable syntax. Then the
  set of codes of sentences $phi$ with $T tack.r phi$ is computably enumerable.
] <ch04-thm-proof-enumeration>

#proof[
  Since formulas and finite sequences of formulas (or derivation trees) are finite strings over a finite alphabet, there are only finitely many strings of each total length $N$. Enumerate all finite strings over this alphabet in order of *total string length* $N = 0, 1, 2, dots$ and lexicographically within each length (equivalently, enumerate natural-number codes $0, 1, 2, dots$). For each candidate string $d$, first check whether it parses as a finite sequence of formulas, and if so decide whether it is a valid derivation: each line must match a rule, a logical axiom, or an axiom of $T$. Because the axiom set of $T$ is decidable by hypothesis, this membership check terminates on every line even when $T$ has infinitely many axioms (no interleaving with an axiom enumeration is required). Whenever $d$ is a valid derivation, output the code of its conclusion.

  This is an algorithm, and it outputs exactly the theorems: if $T tack.r phi$ then some derivation of $phi$ has finite string length $N$ and is visited and output at stage $N$, while conversely every output is the conclusion of a verified derivation. If the hypothesis on $T$ is weakened from a decidable to a *computably enumerable* axiom set, fix an enumerating procedure for $T$ and let $A_k$ be the finite set of axioms it outputs within its first $k$ computation steps; dovetailing over pairs $(d, k)$---testing at stage $d + k$ whether candidate string $d$ is a valid derivation using only axioms from $A_k$---always terminates at each stage (even if $T$ is finite and the enumerator runs forever after its last output) and still discovers every derivation because each derivation uses only finitely many axioms.
] <ch04-thm-proof-enumeration-proof>

#recall("Decidability from semidecidability")[
  By #part-ref(<ch05-cor-decidable-iff>, [Part III's characterization of decidable sets via semidecidability]),
  a set $S subset.eq NN$ is decidable if (and only if) both $S$ and its complement are
  computably enumerable.
] <ch04-thm-both-re>

#recall("Completeness is not a decision procedure")[
  By @ch04-thm-proof-enumeration (and #part-ref(<ch05-ex-semidecidable>, [Part III's proof-enumeration example])),
  first-order validity is computably enumerable; by
  #part-ref(<ch05-thm-validity-undecidable>, [Part III's Church--Turing theorem]), it is
  not decidable (see also #part-ref(<ch05-thm-validity-ce-complete>, [c.e.-completeness of validity])).
  Consequently, by @ch04-thm-both-re, the set of unprovable (equivalently, by completeness,
  invalid) sentences is not computably enumerable: soundness lets a countermodel certify
  unprovability case by case, but no uniform algorithm halts on all and only the
  unprovable sentences.
] <ch04-thm-undecidable>

#remark("What completeness does and does not give")[
  Completeness gives an enumeration of valid sentences by enumerating derivations.
  This gives no decision procedure for validity, because the procedure does not halt
  on invalid sentences. For an effectively axiomatized $T$ and an entailed $phi$,
  one can search for a derivation of $phi$ and recover the finitely many axioms it
  uses. This search is not guaranteed to terminate on non-consequences, and arbitrary
  $T$ need not have an effective axiom enumeration. On the semantic side,
  "true in every structure" quantifies over a proper class of objects, and no algorithm
  inspects them all.

  There is a genuine decision procedure in the *propositional* case --- evaluate the formula
  under all valuations of its variables, of which there are finitely many (MLC Prop. 3.1.2
  makes the finiteness explicit) --- and it is a decision procedure only for propositional
  logic. For first-order logic the finite-atom fragment of the Lean module below is the
  degenerate case where the enumeration terminates; the module's `compactness_finite` rests
  on exactly that finiteness and says nothing about the general theorem.
]

#theorem("The step relation of a derivation system is decidable")[
  Given a finite candidate derivation in one of the systems of @co8, including
  the premise references, rule instances, and discharge annotations where
  relevant, there is an algorithm deciding whether it is correct and, if so,
  computing its conclusion and open assumptions.
] <ch04-thm-decision-step>

#proof-sketch[
  Each rule has a decidable set of instances, because an instance is determined by matching
  finitely many formulas against a schema and, for the quantifier rules, by checking
  finiteness conditions on variables --- all decidable properties of finite syntactic objects. A
  derivation is then a finite sequence in which each line is justified by earlier lines, and
  each such check is a decidable property of finitely many codes. This is why
  @ch04-thm-proof-enumeration needs no hypothesis on the system beyond decidable syntax and a
  decidable axiom set.
] <ch04-thm-decision-step-sketch>

The module `lean/Foundations/ProofSystems.lean` checks the finite case. It fixes a finite atom
type, defines truth-table evaluation, and proves the compactness theorem in the form that
holds when the valuation space is finite: an unsatisfiable set of formulas has an unsatisfiable
finite subset, obtained by collecting one falsifying formula for each of the finitely many
valuations, and consequently a set is satisfiable if and only if all its finite subsets are.

#block(breakable: false)[
  #lean-source("/lean/Foundations/ProofSystems.lean", "ch04-enumeration")
  #lean-snippet("/lean/Foundations/ProofSystems.lean", "ch04-enumeration")
]

The proof is not a dovetail and contains no search. Since there are finitely many
valuations, `choose` selects for each valuation one formula of $Gamma$ that the valuation
falsifies, and `Finset.univ.image f` collects those choices into a finite set; every
valuation falsifies the formula it selected, so the image is an unsatisfiable finite
subset of $Gamma$. The finiteness of the index set `Finset.univ` is what makes the
object finite, and in the general case the same idea yields a finite object only after a
compactness argument or a non-effective search, which is what makes the general theorem
non-effective. The Lean module checks only this finite-valuation case, not general
first-order completeness (@ch04-thm-completeness-fo).

== Exercises

#exercise("A countermodel")[
  (a) Show that $forall x, exists y, R(x,y)$ does not derive $exists y, forall x, R(x,y)$ in
  the empty theory, by giving a structure in which the first sentence is true and the second
  is false. (b) Show that the converse entailment does hold, and give a natural-deduction
  derivation of it, taking care with the eigenvariables.
] <ch04-exer-countermodel>

#exercise("Properties of maximal consistent sets")[
  Complete the proof of @ch04-lem-mcs-properties for the clauses $or$ and $not$. Then show
  that a maximally consistent set is syntactically complete in the sense of
  @ch04-def-theory, and explain where the argument uses the consistency of $Sigma$.
] <ch04-exer-mcs>

#exercise("Lindenbaum details")[
  In the proof of @ch04-lem-lindenbaum, verify in detail that the union of the chain
  $Gamma_0 subset.eq Gamma_1 subset.eq dots$ is consistent. Which property of derivations is
  used, and what fails if the language is uncountable? State the Zorn argument that replaces
  the enumeration.
] <ch04-exer-lindenbaum>

#exercise("Henkin constants")[
  (a) Prove @ch04-lem-henkin-conservative in the special case where $B$ is an atomic formula.
  (b) Identify the exact step at which classical logic is used in the general proof, and
  explain what would have to replace it in an intuitionistic version of the argument.
] <ch04-exer-henkin>

#exercise("Compactness at work")[
  Use @ch04-thm-compactness to show that the class of well-founded binary relations is not
  axiomatizable: suppose $T$ axiomatizes it, add constants $c_0, c_1, c_2, dots$ and the
  sentences $c_(n+1) < c_n$, and derive a contradiction by exhibiting a model of $T$ with an
  infinite descending chain. Compare MLC Theorem 5.5.6.
] <ch04-exer-compactness>

#exercise("The term model")[
  Verify @ch04-lem-term-model for the case of a sentence with two nested quantifiers, and
  explain why the universe must consist of the *closed* terms rather than all terms. What
  goes wrong if the language has no constant symbols and the Henkin extension is omitted?
] <ch04-exer-term-model>

#exercise("Semidecidability")[
  (a) Prove the implication in @ch04-thm-both-re carefully, including the interleaving schedule. (b) Explain why
  @ch04-thm-proof-enumeration does not give a decision procedure for theoremhood, and what
  additional information would be needed to obtain one. (c) Give an example of a computably
  enumerable set that is not decidable (Part III #part-ref(<ch05>, [Chapter 2]) provides the halting set) and explain why the
  existence of an enumeration, by itself, carries no decision procedure.
] <ch04-exer-semidecidability>

#exercise("Non-standard models")[
  In @ch04-ex-nonstandard, show that the copy of $NN$ at the bottom of $M$ is an initial
  segment, i.e. that no element below the value of a numeral fails to be the value of a
  numeral. Then show that $M$ has an element with infinitely many predecessors, and explain
  why this cannot happen in $NN$.
] <ch04-exer-nonstandard>

#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note, solution, lean-source, recall
#import "/notes/parts/03-logic-computability/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet

= Advanced Type Theory <adv05>

Dependent quantification over types requires a universe hierarchy to avoid Girard's paradox ($op("Type") : op("Type")$ is inconsistent). In the simply typed lambda calculus, strong normalization and confluence make $beta$-conversion decidable. Finally, Lean's calculus of inductive constructions separates impredicative, proof-irrelevant `Prop` from predicative `Type u` so that classical axioms coexist with proof erasure.

== Universes <ch07-sec-universes>

With the dependent product formation rules at issue here, closing the only
universe under dependent products over itself makes the theory inconsistent.

#definition("Universe hierarchy")[
  A _universe hierarchy_ is a sequence of sorts
  $op("Type")_0, op("Type")_1, op("Type")_2, dots$ with
  $forall i in NN, op("Type")_i : op("Type")_(i+1)$, closed under the type
  formers: if $A : op("Type")_i$ and $B : op("Type")_j$ then
  $A -> B : op("Type")_(max(i,j))$, and similarly for the dependent formers.
  The hierarchy is _cumulative_ if
  $ forall i in NN, op("Type")_i subset.eq op("Type")_(i+1) $
  as collections of types, so that a type built at one level is available at
  every higher level.
] <ch07-def-universes>

#theorem("Girard's paradox")[
  No type theory with a type of all types closed under impredicative dependent products
  (in particular, the one-sort dependent-product calculus $lambda^*$ with
  $op("Type") : op("Type")$) is consistent. More strongly, Girard's System $U$ (1972)---which
  avoids $op("Type") : op("Type")$ yet permits impredicative quantification over kinds---is
  already inconsistent.
] <ch07-thm-girard>

#reference-note[
  Martin-L#("\u{00F6}")f's 1971 type theory included $op("Type") : op("Type")$; Girard (1972) showed
  that even the weaker System $U$ (with three sorts and no $op("Type") : op("Type")$) is
  inconsistent, and Hurkens (1995) gave a compact simplification for System $U^-$ (and
  hence for $lambda^*$). A full account appears in Girard, Taylor and Lafont, _Proofs and
  Types_. The statement needs care: it is the *closure* of the universe under
  impredicative quantification over itself that is fatal, not the bare existence of a
  type of types.
]

#proof-sketch[
  The argument is a type-theoretic version of Burali-Forti's paradox. One
  encodes well-orderings as types (a well-ordering is a type $A$ together with
  a binary relation that is a well-order), shows that the well-orderings can
  themselves be well-ordered, and that the resulting order type is a type in
  the universe. If $op("Type") : op("Type")$, the universe contains its own
  well-orderings, so the order type of all well-orderings is again a type of
  the universe and is strictly larger than every type --- in particular larger
  than itself. The contradiction is the type-theoretic counterpart of "the set
  of all ordinals is an ordinal". Two ingredients are essential: impredicative
  quantification over the universe, which lets one define the order type
  without leaving the universe, and closure of the universe under the type
  formers, which lets one compare it with its own elements.
]

#remark("Typical ambiguity and Lean universes")[
  In systems with *typical ambiguity* (such as Coq/Rocq), a bare `Type` is
  read as an implicit level variable `Type u` instantiated by constraints. In
  Lean 4, by contrast, bare `Type` always denotes the fixed bottom level
  `Type 0` (matching `#check Type` yielding `Type : Type 1`) inside the
  non-cumulative universe hierarchy of @ch09-def-universe and
  @ch09-ex-universes. Writing `Type _` lets the elaborator introduce a fresh
  universe level variable, which Lean automatically generalizes into a
  universe-polymorphic parameter at declaration sites (so `def id' (alpha : Type _)
  (x : alpha) := x` elaborates as `id'.{u_1}` and accepts `id' Type Nat`). Explicitly
  declaring `universe u` and writing `Type u` lets a declaration name, constrain,
  and share the same level variable across multiple parameters or theorems.
]

Because Lean's universe hierarchy is non-cumulative, universe polymorphism
is essential for library definitions: declaring universe level variables
`universe u` lets a single definition apply at any instantiated level `u`
(with explicit `ULift` when moving a type across fixed levels), avoiding the
inconsistency of a single type of all types.


== Higher-order logic and Lean's dependent type theory <adv05-sec-hol>

As a logic, the simply typed lambda calculus yields higher-order logic,
quantifying over individuals and finite-type functions with propositional
connectives acting on a type of truth values. Lean's dependent type theory
strictly extends this framework with type dependency, primitive inductive
families, and a separate sort `Prop`.

Higher-order logic (HOL) has two base types, a type of individuals and a type
of truth values, closed under function types and (in most presentations)
products. Quantifiers range over the base types and over function types built
from them; there is no quantification over types, no type families, and no
dependency of a type on a term. The logic is usually presented as a many-sorted
first-order theory with a fixed set of axioms, so that proofs are first-order
objects and the semantics is set-theoretic. LAMR #("\u{00A7}")18.3 presents this system,
and #("\u{00A7}")18.4--#("\u{00A7}")18.5 show how inductive and dependent types extend it.

Lean's type theory is the calculus of inductive constructions: a dependent type
theory with a non-cumulative universe hierarchy (universe lifting is explicit via
`ULift`), inductive families, and a separate
sort `Prop` of propositions. Four structural features separate it from HOL:

- *Propositions are a separate sort.* In Lean, `Prop` is not a type of truth
  values inside the universe of data types; it is a sort of its own, with
  `Prop : Type`. Propositions are proof-irrelevant: any two proofs of the same
  proposition are equal, so `Prop` behaves like a subsingleton-valued sort.
- *`Prop` is impredicative.* Quantification over all propositions is again a
  proposition: if $P : op("Prop")$ then
  $(forall Q : op("Prop"), (P -> Q) -> Q) : op("Prop")$. This is what makes the
  impredicative encoding of the connectives possible. By contrast, `Type` is
  predicative: `Type u` lives in `Type (u+1)`, not in itself, which is the
  hierarchy of @ch07-sec-universes.
- *Inductive types are primitive.* Conjunction, disjunction, the natural
  numbers and the type of vectors are all instances of one inductive mechanism,
  with automatically generated recursors. HOL has to simulate inductive
  definitions by encodings or by adding them as axiomatic types.
- *Definitional equality is part of the kernel.* The conversion relation of the
  typed lambda calculus --- $alpha$, $beta$, $delta$, $eta$ (function and
  structure eta), $iota$, $zeta$ --- is what the kernel uses to check that a term
  has a type. In HOL, equality is a defined relation and conversion is not part
  of the logic.

#remark("Why Prop is not Type")[
  It is tempting to identify a proposition with the type of its proofs and so
  to place `Prop` inside `Type`. Lean does not, for three reasons. First, proof
  irrelevance: if `P : Type`, then proofs of `P` would be data, and `P` could
  be a type with many distinct inhabitants, which breaks the reading of a
  proposition as a subsingleton. Second, impredicativity: `Prop` is closed
  under quantification over all types, while `Type u` is not closed under
  quantification over `Type u`; conflating them would reintroduce
  $"Type" : "Type"$ and with it Girard's paradox (@ch07-thm-girard). Third,
  extraction: keeping proofs in `Prop` lets the compiler erase them, which is
  what makes program extraction possible.
]

#definition("Identity elimination and transport")[
  Equality is eliminated by the $J$ rule (path induction):
  $
    J : {A : "Sort" u} -> {a : A} -> \
      (P : (y : A) -> (a = y) -> "Sort" v) -> P a op("rfl") -> \
      (y : A) -> (p : a = y) -> P y p.
  $
  For a family $B : A -> "Sort" v$, transport along equality has type
  $
    op("transport")_B : (x : A) -> (y : A) -> (p : x = y) -> \
      B x -> B y.
  $
  It computes by $op("transport")_B (x, x, op("rfl"), b) = b$. Lean's `Eq.rec` is the kernel recursor
  implementing this eliminator. For example, a proof $p : n = m$ transports a
  vector in `Vector alpha n` to one in `Vector alpha m`.
] <adv05-def-identity-elimination>

Unlike the untyped calculus, where @ch07-ex-omega diverges, the typed calculus
excludes self-application via @ch07-prop-no-self-type and enjoys strong
normalization (@ch07-thm-strong-normalization in @adv05-sec-normalization below), with three consequences:

+ *The typed calculus is a total language.* Every typable term has a normal
  form, and every reduction strategy reaches it in finitely many steps. There
  is no typable fixed-point combinator, hence no typable general recursion and
  no typable self-interpreter. This is not a defect to be patched: it is what
  makes the typed calculus usable as a logic, because an infinite reduction
  would correspond to a proof that never reaches its conclusion.
+ *Termination is uniform, not accidental.* Because strong normalization bounds
  every reduction sequence, the order in which an implementation contracts
  redexes cannot cause divergence. Together with confluence this says that the
  *value* of a typable term is an implementation-independent notion.
+ *Recursion can be added back with a termination argument.* Primitive
  recursion, as in G#("\u{00F6}")del's system T, preserves normalization. In richer
  type theories, well-founded recursion also permits calls that are not on
  direct subterms, provided they decrease in a well-founded relation.


== Interpretation in Lean <lam-sec-lean>

Lean's kernel is a dependently typed lambda calculus with inductive types,
universes and a separate sort `Prop`; @ch09 develops the proof assistant, and
@ch07 develops the type theory. The syntactic objects of @ch07 are directly the
kernel's primitives: `fun x => t` is abstraction,
juxtaposition is application, `->` is the function type, and the typing judgment
is the kernel's judgment. Definitional equality is the conversion relation
generated by $alpha$, $beta$, $delta$, $eta$, $iota$ and $zeta$, which is why
`rfl` can close goals that hold by computation, and why propositions-as-types
is not a metaphor in Lean but the mechanism by which proofs are checked.

The Lean module accompanying @ch07 implements the calculus of @ch07. The
region below defines one-step $beta$-reduction as an inductive relation (one
redex constructor and three congruence constructors) and checks instances: the
identity applied to a free variable reduces to that variable, $omega$ reduces
to itself (the formal counterpart of @ch07-ex-omega), and a term whose
argument collides with a binder forces a renaming. These are the computations
of @ch07-exer-subst and @ch07-exer-reduce, certified by the kernel.

#lean-source("/lean/LogicAndComputation/LambdaCalculus.lean", "ch07-beta")
#lean-snippet("/lean/LogicAndComputation/LambdaCalculus.lean", "ch07-beta")

The same file implements capture-avoiding substitution (displayed in
@adv05-sec-core-proofs below), the simply typed calculus, checked typing
derivations, the Curry--Howard translations of the dictionary table, and a
preservation lemma for a concrete redex; @ch07 displays the typing and
Curry--Howard region (`ch07-curry-howard`). Nothing in the development is
specific to Lean: any proof assistant whose kernel is a typed lambda calculus
with universes gives the same reading.


== Core calculus proofs and Lean implementation <adv05-sec-core-proofs>

The complete proofs of substitution (@ch07-lem-substitution), subject
reduction (@ch07-thm-subject-reduction), non-self-typing
(@ch07-prop-no-self-type), and the untypability of $omega$
(@ch07-cor-omega-untypable), together with the parallel-reduction proof sketch
for the untyped Church--Rosser theorem (@ch07-thm-church-rosser), appear in
@ch07. Here we record the inductive clauses for parallel reduction used in
that sketch together with the Lean formalization of substitution and
one-step $beta$-reduction.

#remark("Inductive rules for parallel reduction")[
  In the proof sketch of @ch07-thm-church-rosser, parallel reduction
  $arrow.r.double$ is defined inductively by four rules: $x arrow.r.double x$;
  if $t arrow.r.double t'$ and $s arrow.r.double s'$ then
  $t s arrow.r.double t' s'$; if $t arrow.r.double t'$ then
  $lambda x. t arrow.r.double lambda x. t'$; and
  $(lambda x. t) s arrow.r.double t' [s' \/ x]$ whenever
  $t arrow.r.double t'$ and $s arrow.r.double s'$. The critical case in the
  diamond property occurs when a redex $(lambda x. t) s$ is contracted by
  one parallel reduction while the other reduces inside $t$ or $s$, which
  requires a substitution lemma for $arrow.r.double$.
]

For capture-avoiding substitution (@ch07-def-substitution), the Lean helper
`substAux` carries an explicit renaming variable, so that the last clause of
the definition is visible in the code.

#lean-source("/lean/LogicAndComputation/LambdaCalculus.lean", "ch07-subst")
#lean-snippet("/lean/LogicAndComputation/LambdaCalculus.lean", "ch07-subst")


== Strong normalization and confluence <adv05-sec-normalization>

Whereas @ch07 (@ch07-thm-weak-normalization) establishes weak normalization by
a lexicographic measure on redex degrees, every reduction path of a simply
typed term terminates by Tait's reducibility method, and combining strong
normalization with local confluence yields decidable conversion.

#theorem("Strong normalization")[
  Every term typable in the simply typed lambda calculus is strongly
  normalizing: there is no infinite sequence of $beta$-reduction steps starting
  from it. The same holds for $beta eta$-reduction.
] <ch07-thm-strong-normalization>

#reference-note[
  For $beta$-reduction, this extends @ch07-thm-weak-normalization in @ch07
  (which already notes strong normalization and Tait's reducibility method
  via MLC #("\u{00A7}")13.2, Theorem 13.2.3). Here we retain the reducibility sketch and
  extend the statement to $beta eta$-reduction; confluence of the typed
  calculus is MLC #("\u{00A7}")13.3 (Theorem 13.3.2), and uniqueness of normal forms is
  Proposition 13.2.2.
]

#proof-sketch[
  The proof assigns to each type $A$ a set $op("Red")(A)$ of terms. For a base
  type $b$, $op("Red")(b)$ is the set of strongly normalizing terms of type
  $b$. For a function type, $t in op("Red")(A -> B)$ means that
  $t s in op("Red")(B)$ for every $s in op("Red")(A)$. Three properties are
  established by induction on types: every term in $op("Red")(A)$ is strongly
  normalizing; $op("Red")(A)$ is closed under reduction; and a neutral term (a
  variable or an application) all of whose one-step reducts are in
  $op("Red")(A)$ is itself in $op("Red")(A)$. Then one shows by induction on
  the typing derivation that a term is in $op("Red")(A)$ whenever its free
  variables are replaced by reducible terms of the corresponding types. The
  abstraction case uses substitution into the body, and application uses the
  definition of reducibility at function types. Each variable is reducible by
  the neutral-term property, so the identity substitution proves reducibility
  of open terms as well as closed ones.
]

#theorem("Confluence of the typed calculus")[
  Extending @ch07-thm-church-rosser in @ch07 (which already gives
  $beta$-confluence by restricting to typed terms), $beta eta$-reduction on
  simply typed terms is confluent.
] <ch07-thm-confluence-typed>

#reference-note[
  For $beta$-reduction alone, confluence follows from @ch07-thm-church-rosser
  (or by Newman's lemma from @ch07-thm-strong-normalization). For
  $beta eta$-reduction, see MLC #("\u{00A7}")13.3: local confluence is established by
  induction on terms and promoted to confluence by Newman's lemma
  (Lemma 13.3.1), which requires strong normalization --- precisely
  @ch07-thm-strong-normalization.
]

#recall("Existence and uniqueness of normal forms")[
  In @ch07, @ch07-thm-weak-normalization guarantees that every simply typed
  term has a $beta$-normal form, and @ch07-thm-church-rosser together with
  @ch07-cor-normal-unique-untyped guarantees that any normal form a term
  reaches is unique up to $alpha$-equivalence.
] <ch07-cor-conversion>

Combining these Core results with @ch07-thm-strong-normalization and
@ch07-thm-confluence-typed makes both $equiv_beta$ and $equiv_(beta eta)$
decidable on simply typed terms: by strong normalization, redexes may be
contracted in *any* order to reach the unique $beta$- or $beta eta$-normal
form in finitely many steps, after which conversion reduces to a finite
syntactic check up to $alpha$-equivalence.


== Constructive content and the double-negation translation <adv05-sec-constructive>

#recall("Double-negation translation")[
  By @ch07-thm-double-negation in @ch07, the G#("\u{00F6}")del--Gentzen translation
  $phi |-> phi^N$ converts any classical derivation into an intuitionistic
  derivation of $phi^N$ from the translated assumptions, using
  double-negation stability $tack.r_i not not phi^N -> phi^N$ and
  substitution invariance $(phi [t \/ x])^N = phi^N [t \/ x]$; as shown in
  @ch07-exer-classical, classical and intuitionistic logic agree on negative
  formulas.
]

Here we examine the consequences of this classical--constructive divide for
program extraction in Lean.

#example("Excluded middle is not refutable")[
  The formula $not not (P or not P)$ is intuitionistically provable, even
  though $P or not P$ is not. Suppose $not (P or not P)$. Then in particular
  $not P$, since a proof of $P$ would give a proof of $P or not P$. But
  $not P$ gives a proof of $P or not P$ directly, and applying the assumption
  again yields a contradiction. So the double negation of excluded middle is a
  theorem of the constructive calculus --- a fact that also follows from
  @ch07-thm-double-negation applied to the classical tautology $P or not P$.
] <ch07-ex-em-not-refutable>

The difference has computational content, though Lean's separation between
`Prop` and `Type` introduces a crucial boundary. In a constructive type theory
with data-level dependent pairs, a term of type
$Pi x : alpha, Sigma y : beta, phi (x, y)$ directly computes a witness $y$
from $x$. In Lean, however, the existential quantifier `forall  x : alpha, exists  y : beta, phi x y`
lives in `Prop`, not `Type`: as @ch09-ex-prop-elim in @ch09 showed, proof
irrelevance prevents `Exists` from eliminating into `Type`, so *even a
constructive proof* of `forall  x : alpha, exists  y : beta, phi x y` does not yield a computable
projection `(x : alpha) -> beta` (extracting a witness requires `Classical.choose`
and marks the function `noncomputable`). To obtain an executable witness
extractor in Lean, one places the witness in a data-level dependent pair
(subtype) `(x : alpha) -> {y : beta // phi x y}`---which lives in `Type` (Lean's ordinary
`Sigma` type `Sigma y : beta, B y` requires its second family `B y` to land in `Type`,
not `Prop`, whereas `Subtype` pairs data in `Type` with a proof in `Prop`):
given `h : (x : alpha) -> {y : beta // phi x y}`, the projection
`fun x => (h x).1` computes `y` from `x`, while the proof field `(h x).2`
  remains in `Prop`. Classical excluded middle does not by itself supply a
  computable choice of branch or witness. Independently of how an existential
  proof is obtained, Lean does not project its witness into data. Two
  consequences follow for formalization.

+ *Proof irrelevance and erasure.* In Lean, propositions live in `Prop`, and
  any two proofs of a proposition are definitionally equal. This allows
  proofs---including the second component `(h x).2` of `{y // phi x y}`---to be
  erased at runtime while the data projection `(h x).1` computes; conversely,
  an ordinary `Prop`-valued existential `forall  x, exists  y, phi x y` hides its witness
  behind proof irrelevance and permits no computable extraction.
+ *Axioms are visible.* A proof that uses `Classical.em` depends on it, and Lean
  will say so: `#print axioms` lists the axioms a theorem depends on. Checking
  the axiom list is the practical counterpart of the classical--constructive
  distinction, and it is the reason a formalization can claim to be
  constructive while living in a classical system.


== Further exercises

#exercise("Why not Type : Type")[
  (a) Explain why a type of all types closed under function spaces would make
  the calculus inconsistent, using the idea of @ch07-thm-girard.
  (b) State precisely which hypothesis fails for `Prop` in Lean, and why that
  failure is harmless.
  (c) Give an example of a library definition that must be universe
  polymorphic, and explain what goes wrong if it is written at `Type`.
] <ch07-exer-universe>


#exercise("Eta and extensionality")[
  (a) Show that the rule $lambda x. t x ->_eta t$ requires the side condition
  $x in.not "fv"(t)$, by exhibiting a term for which the unrestricted rule
  is unsound.
  (b) Show that $lambda x. t x$ and $t$ have the same type whenever
  $x in.not "fv"(t)$.
  (c) Explain why $beta eta$-conversion, rather than $beta$-conversion, is the
  equality that matches the categorical semantics of the simply typed calculus
  and the equational theory of higher-order logic.
] <ch07-exer-eta>

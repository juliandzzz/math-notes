#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note, lean-source, recall
#import "/notes/common/lean.typ": lean-snippet

= The Lean Implementation and Advanced Formalization <adv06>

Between surface Lean syntax and kernel type checking sit elaboration, library imports, and tactics. Some tactics use decision procedures for restricted tasks; others, including `omega` and `aesop`, can fail even on goals in their intended domain. The kernel checks accepted proof terms, not the correctness of the elaborator's interpretation of the author's intent.

== Elaboration

Surface expressions such as `fun x => x + 0` use notation, overloading, and
implicit arguments; the kernel accepts only core terms in which every binder is
explicit, every coercion is an application, and every implicit argument is
supplied.

#definition("Elaboration")[
  _Elaboration_ is the translation from a surface term to a core term together
  with its type. It inserts implicit arguments, resolves notation and
  overloading, inserts coercions, discharges implicit arguments by unification,
  and synthesizes type class instances. Elaboration may create _metavariables_
  for omitted information and solve them later; it succeeds only when every
  metavariable has been assigned.
] <ch09-def-elaboration>

#definition("Metavariable")[
  A _metavariable_ is a placeholder for a term that is not yet known. It is
  created with a type and a local context, and it may be assigned once; the
  assignment must be type-correct in that context. Elaboration fails if a
  metavariable remains unassigned, or if an assignment would be circular.
] <ch09-def-metavariable>

#definition("Unification")[
  _Unification_ is the problem of deciding whether two terms can be made
  definitionally equal by assigning metavariables. Lean's elaborator solves
  equations between types and terms by a combination of first-order
  unification up to reduction, heuristic higher-order unification, and instance
  search; it is a decision procedure for none of these problems in general.
] <ch09-def-unification>

#proposition("Syntactic unification is decidable")[
  Unification of first-order terms without metavariable-dependent types is
  decidable: there is an algorithm that either returns a most general unifier or
  reports that none exists.
] <ch09-prop-unification-decidable>

#proof-sketch[
  Maintain a set of equations between terms. Repeatedly decompose equations
  symbol by symbol, eliminate trivial equations $t = t$, and when an equation
  has the form $?m = t$ with $?m$ an unassigned metavariable, assign $?m := t$
  after an occurs check. Each step reduces the number of unresolved symbols or
  equations, so the procedure terminates; failure of the occurs check or of
  symbol decomposition means that no unifier exists. The omitted verification is
  that the substitution produced is most general.
]

The decidability of the syntactic fragment should not be confused with
decidability of elaboration. Elaboration in dependent type theory must unify
terms modulo beta, delta, and iota reduction, and may need to invent implicit
arguments; the resulting problem is not decidable in general, and the
implemented elaborator is a heuristic that is allowed to fail on a provable
goal. This is the first place where the implementation is *incomplete*: the
kernel guarantees soundness, never completeness.

#definition("Coercion")[
  A _coercion_ is a function that the elaborator inserts automatically to make a
  term fit an expected type, for example the map from $NN$ to $ZZ$. Coercions
  are declared through the `Coe` type class and are elaborated as ordinary
  applications, so the kernel sees no difference between an inserted coercion
  and a function written by the user.
] <ch09-def-coercion>

#recall("Type classes")[
  In @ch09 (@ch09-def-structure-class), a _type class_ is a structure whose
  canonical instances are registered with the elaborator so that instance
  arguments are synthesized automatically from argument types.
] <ch09-def-type-class>

During elaboration, that synthesis proceeds by backward search: the
elaborator tries registered instances, unifying the target type with their
conclusions and recursively synthesizing their own instance arguments.
`OfNat`, `Add`, `DecidableEq`, and `Decidable` are type classes in this
sense.

The declarations below exercise four elaboration mechanisms: an `inductive`
command expanding into multiple kernel constants, a numeric coercion, implicit
argument inference, and type-class synthesis.

#lean-source("/lean/LogicAndComputation/LeanProofAssistant.lean", "ch09-elab")
#lean-snippet("/lean/LogicAndComputation/LeanProofAssistant.lean", "ch09-elab")

The `inductive` command is not primitive. Its elaboration generates the type
`Bit`, its constructors `Bit.zero` and `Bit.one`, the recursor `Bit.rec`, the
case analysis principle `Bit.casesOn`, and a no-confusion principle; `#check
@Bit.rec` displays the generated recursor, whose type is
`(motive : Bit -> Sort u) -> motive Bit.zero -> motive Bit.one -> (t : Bit) -> motive t`. The coercion in `#check ((2 : Nat) : Int)` is `Int.ofNat 2`, inserted
because the expected type is $ZZ$; `#check (fun (alpha : Type) (x : alpha) => [x])`
shows the implicit type argument and the inferred list type
`(alpha : Type) -> alpha -> List alpha`. The final check, `#check (2 + 2 = 4)`, reports a
proposition: `OfNat`, `Add`, and `DecidableEq` have all been resolved by
instance search.

Elaboration failures are the ordinary experience of using a proof assistant,
and their messages are reports about metavariables, coercions, and instances
rather than about truth.

#example("Three elaboration failures")[
  Each of the following declarations is rejected before the kernel ever sees a
  proof term.
  ```lean
  example (P Q : Prop) (h : P) : Q := h
  example (n : Nat) : 0 + n = n := rfl
  example (P : Prop) : Decidable P := inferInstance
  ```
  The first fails with a type mismatch between $P$ and $Q$. The second fails
  because `rfl` requires *definitional* equality, and $0 + n$ does not reduce to
  $n$ when $n$ is a variable: addition matches on its second argument, so the
  reduction is stuck. The third fails because instance search cannot
  manufacture a decision procedure for an arbitrary proposition; such a
  procedure would decide every proposition, contradicting the undecidability
  results of @ch05.
] <ch09-ex-elab-failure>

In the third failure, `Decidable P` is computational *data*---a structure with
constructors `isTrue` and `isFalse` carrying either a proof of $P$ or a proof of
$not P$---so the absence of a uniform instance for arbitrary $P$ reflects
undecidability rather than an incomplete instance database.


== mathlib and the library

Lean's standard mathematical library, mathlib, is a large and continuously
evolving body of definitions and theorems, organized as a directed acyclic graph
of imports. Its scale is possible only because the kernel, not the library,
carries the burden of correctness.

The library is built in layers. The core defines the basic types and the type
class infrastructure; subsequent layers introduce algebraic structures and
prove their elementary properties; later layers build analysis, topology, and
algebra on top. The *algebraic hierarchy* is expressed by type classes: `Mul`,
`Add`, `One`, `Zero`, `Monoid`, `Group`, `Semiring`, `Ring`, `Field`, and so on,
with instances recording that, for example, every field is a ring. A theorem
stated for `Monoid` applies to every instance, and instance search provides the
structure at use sites. Attributes, discussed in TPIL #("\u{00A7}")6.5, tag lemmas for
automation: `@[simp]` adds a rewrite lemma to the simplifier's database,
`@[ext]` registers an extensionality rule, and `@[norm_cast]` registers a
casting lemma.

The simplifier `simp` orients a database of equations and rewrites
left-to-right until no rule applies. The oriented rules are not guaranteed to
form a confluent or terminating system, and `simp`'s behavior can change when
the database changes. It is therefore a pragmatic tool, not a decision
procedure: it proves goals that its database happens to normalize to `True`,
and it can fail, loop, or produce a normal form that is not what the user
expected.

The library is trusted only through the kernel. Every mathlib declaration is a
checked term, and importing mathlib extends the environment with constants whose
bodies were checked when the library was built. A wrong `simp` lemma would have
to be a proved theorem, so it cannot be wrong as a proposition; a wrong
*instance*, by contrast, is a definition that may make a statement mean
something other than intended, because the instance is part of the meaning of
the notation. This is the same statement-fidelity issue as before, now at the
level of library design.

#recall("Library soundness reduces to the kernel")[
  By @ch09-prop-kernel-sound and @ch09-def-trusted-base in @ch09, because an
  imported library environment is a finite sequence of kernel-checked
  declarations, any theorem whose proof term is checked against it is
  derivable from the recorded axioms---provided the build pipeline preserved
  the compiled object files faithfully.
] <ch09-prop-library-trust>


== Checking versus discovering

A proof assistant's kernel certifies; it does not search. This is not a
limitation of Lean but a consequence of the architecture: the kernel receives a
candidate proof term and checks it, and finding that term is a separate problem.

#recall("Elaborated statements versus intended claims")[
  As noted in @ch09 (around @ch09-def-trusted-base), the kernel validates a
  proof term only against the elaborated formal statement $A$, not against the
  intended informal claim $C$; a checked derivation of $A$ establishes $C$
  only if $A$ faithfully represents $C$ under the intended semantics.
] <ch09-def-fidelity>

The kernel checks $A$ rather than the correspondence between $A$ and $C$. Just
as soundness and completeness in Part I #part-ref(<co7>, [Chapter 7]) and Part I #part-ref(<co8>, [Chapter 8]) relate $tack.r$ and $models$
without linking either to informal mathematics, a checked derivation certifies
only the formalized sentence $A$.

#example("A faithful-looking but weaker statement")[
  The claim "there are infinitely many primes" is faithfully formalized as
  $forall n : NN, exists p, p > n and "Prime"(p)$. The weaker statement
  $forall n : NN, exists p, "Prime"(p)$ is trivially true, with witness $p = 2$.
  A kernel-checked proof of the weaker statement is a genuine theorem, but it is
  not a proof of the intended claim. The error is in the statement, and no
  amount of kernel checking can detect it.
] <ch09-ex-fidelity>

Two practical defenses mitigate statement-fidelity errors. First, state sanity checks as
executable or checkable special cases: instantiate the statement at small
numbers, prove the negation of a deliberately weakened version, and check that
the statement is not vacuous. Second, inspect the elaborated statement with
`#check` and `#print`, because the elaborated statement is what the kernel sees;
notation and coercions can make a formal statement differ from its surface
reading.


== Automation and decision procedures

#definition("Decision procedure for a fragment")[
  Let $F$ be a class of goals. A _decision procedure_ for $F$ is an algorithm
  that, given a goal in $F$, terminates with either a proof or a refutation.
  The class $F$ is the _fragment_ of the procedure. Outside $F$, the procedure
  may fail, loop, or return "unknown"; there is no requirement at all.
] <ch09-def-decision-procedure>

Lean's tactics span kernel-checked decision procedures for fixed syntactic
fragments, compiler-trusted evaluation, and incomplete heuristic search:

#table(
  columns: (auto, 1.9fr, 1fr, 1.4fr),
  inset: 5pt,
  align: (left, left, left, left),
  table.header(
    [*Tactic*], [*Typical use*], [*Trusted by*], [*Limits*],
  ),
  [`decide`], [closed `P` with a kernel-reducible `Decidable P` instance], [kernel], [open goals; classical or opaque instances; a false goal is reported, not proved],
  [`native_decide`], [closed decision computation, compiled and executed], [compiler plus an auxiliary axiom], [non-executable instances; compiler correctness is required],
  [`omega`], [linear `Nat`/`Int` arithmetic, including numerals and some division and remainder by constants], [kernel], [incomplete even for linear inequalities; not a general quantifier eliminator],
  [`linarith`], [linear comparison consequences of hypotheses over ordered rings and fields], [kernel], [nonlinear goals; integrality arguments over `Nat` and `Int`],
  [`ring`], [normalization of polynomial identities in commutative semirings and rings], [kernel], [does not use relational hypotheses; does not solve inequalities],
  [`simp`], [no fixed fragment; an oriented rewrite database], [kernel, lemma by lemma], [anything the database does not normalize; may loop],
  [`aesop`], [no fixed fragment; rule-set search], [kernel, rule by rule], [search may diverge or time out],
  [`exact?`, `apply?`], [library search for a closing term or lemma], [kernel, after synthesis], [heuristic; may miss a proof or be slow],
)

The kernel-checked evaluations are the most trustworthy. `decide` attempts to
close a closed goal $P$ when an instance of `Decidable P` is available by
evaluating its decision flag in the kernel; the resulting proof term is
checked by the kernel like any other.

#theorem([Soundness and scope of `decide`])[
  In Lean, `Decidable P` pairs a Boolean decision flag `decide P : Bool`
  with reflection evidence (`Bool.Reflects`, equivalently packaged by
  `Decidable.isTrue : P -> Decidable P` and
  `Decidable.isFalse : ~P -> Decidable P`) certifying that
  `decide P = true` implies $P$ and `decide P = false` implies $not P$.
  Suppose $P$ is a closed proposition whose synthesized `Decidable P`
  instance is kernel-reducible (in particular, free of non-reducible or
  classical axioms such as `Classical.propDecidable`). If `decide P`
  reduces to `true` in the kernel, `by decide` closes the goal $P$ with a
  kernel-checked proof term. If `decide P` reduces to `false`, `by decide`
  *fails with an error* rather than returning a proof of $not P$ to fill the
  goal $P$.
] <ch09-thm-decide>

#proof[
  Under a kernel-reducible instance, the kernel's reduction machine reduces
  `decide P` to a Boolean constructor. When `decide P` reduces to `true`,
  `decide P = true` holds definitionally by `Eq.refl true`, and applying
  `of_decide_eq_true : (decide P = true) -> P` yields a valid kernel proof
  term of type $P$. When `decide P` reduces to `false` (for example on
  `example : 0 = 1 := by decide`), the reflection field gives a proof of
  $not P$, which does not have the goal type $P$; the tactic therefore aborts
  and reports that $P$ is false. To prove the refutation by `decide`, one
  instead poses the negated goal `example : ~ (0 = 1) := by decide`, whose
  derived `Decidable` instance evaluates `decide (~ (0 = 1))` to `true` and
  succeeds. Finally, merely having a `Decidable P` instance in the abstract
  does not guarantee `by decide` succeeds: goals with free variables are
  rejected unless reverted, and noncomputable instances block kernel
  reduction.
]

`native_decide` is the same idea with a different evaluator. It compiles the
decision procedure to native code, runs it, and records the result with an
auxiliary axiom rather than by kernel reduction. It is much faster on large
closed computations, and it is the standard tool for verifying finite
computations, but the `#print axioms` audit in @ch09 shows that it adds an
auxiliary axiom unchecked by kernel reduction: `native_decide` proves the
result relative to compiler correctness, whereas `decide` trusts the kernel
alone.

Presburger arithmetic is decidable (@cmp-undecidability), but Lean's `omega` is
not a complete implementation of Presburger decision. It attempts to prove goals
using linear arithmetic facts about `Nat` and `Int`, and any proof it produces is
checked by the kernel. As implemented, it can miss integer infeasibility when the
real relaxation remains feasible. For example, for integers $x,y$, the constraints

$ 1 <= 2x+3y <= 2, quad -1 <= 3x-2y <= 2 $

are inconsistent: these bounds give $-1 <= 13x <= 10$ and $-1 <= 13y <= 8$, so
integrality gives $x=y=0$, contradicting the first lower bound. On these four
linear hypotheses, `omega` alone can fail to prove `False`.

`linarith` is a Fourier--Motzkin-style procedure for linear arithmetic with
hypotheses. Its linear relaxation can miss integer infeasibility: a system
may be feasible over the reals but not over $NN$ or $ZZ$, and `linarith` does
not directly reason about divisibility or integrality.
`ring` normalizes polynomial expressions and decides the identities that hold in
every commutative semiring; it has no hypotheses and no inequalities, so it
cannot use the assumptions of a goal. `simp` is a rewriting engine, and its
database is a curated set of lemmas rather than a decision procedure. `aesop` is
a rule-based search tactic: each rule is a proved theorem, so it is sound, but
the search space is pruned heuristically and the tactic is incomplete. `exact?`
and `apply?` search the library for a term or lemma that closes the goal; they
are convenient, heuristic, and allowed to fail.


== The limits of proof automation

The preceding list might suggest that enough decision procedures would make
interactive proof unnecessary. Undecidability says otherwise.

#recall("Undecidability of first-order validity")[
  By @ch05-thm-validity-undecidable in @cmp-undecidability, there is no
  algorithm that decides whether an arbitrary first-order sentence $phi$ is
  valid ($models phi$), since a decision procedure for validity would decide
  the halting problem.
] <ch09-prop-no-complete-automation>

The consequence for a proof assistant is structural. Since the set of provable
statements is undecidable, no tactic can be both sound and complete for all
goals; every automation must either restrict its fragment, as `decide` and
`omega` do, or accept incompleteness, as `simp`, `aesop`, and `exact?` do. A
failed tactic is not a refutation; it is a report that the fragment or the
heuristic did not succeed.

Composing decision procedures does not automatically produce a decision
procedure for the union of their fragments. The reason is that the intermediate
goals generated by one procedure may leave the fragment of the next: `simp` may
rewrite a linear goal into a nonlinear one, `linarith` may produce a goal over
$NN$ that requires an integrality argument, and `omega` may be handed a term
containing a product it cannot interpret. Even when each procedure is complete
for its own fragment, the composition is not, because the fragments are
syntactic classes and the intermediate terms are not controlled.

Interactive proof remains necessary whenever a goal falls outside every
decidable fragment, for instance when it involves
induction, quantifier alternation, algebraic structure, or a choice of
construction. The human contribution is the *search*: the sequence of lemmas,
the induction, the auxiliary object. The kernel's contribution is the
*certificate*: once the argument is written as a term, it is checked. The
division of labor is the practical form of the soundness theorem of Part I #part-ref(<co8>, [Chapter 8]): the
proof system guarantees that a checked derivation is valid, and the user
supplies the derivation.


== The implementation pipeline

At runtime, Lean processes declarations in the order parser, elaborator,
kernel, environment; the table maps each stage to the chapter or note where its
underlying formalism is developed.

#table(
  columns: (auto, 2.3fr, auto),
  inset: 5pt,
  align: (left, left, left),
  // The column header already says "Note", so the cells show the number only.
  table.header([*Stage*], [*What happens*], [*Note*]),
  [Concrete syntax], [tokens, grammar, binding, notation, macros], [Part I #part-ref(<co7>, [Chapter 7])],
  [Proof system], [what counts as a derivation before automation], [Part I #part-ref(<co8>, [Chapter 8])],
  [Elaboration], [surface term to core term; holes, coercions, instances], [#ref(<ch07>, supplement: none)],
  [Inductive declarations], [constructors, recursors, induction principles], [Part I],
  [Kernel checking], [type checking against the environment; soundness], [Part I #part-ref(<co8>, [Chapter 8])],
  [Decidability], [which checks and fragments can be decided], [#ref(<ch05>, supplement: none)],
  [Environment and library], [checked constants, imports, mathlib], [these notes],
)

Surface syntax is the part a user writes. The parser turns it into a syntax
tree, and the macro expander removes notation; the elaborator then translates
that tree into a core term, solving metavariables, inserting coercions, and
running type class inference. The kernel checks the core term against the
environment, and accepted declarations extend the environment that later
declarations and imports see. The library is the accumulated environment, not a
separate source of truth.

Each arrow in this pipeline is a place where a bug can cause a *rejection* or a
*mis-elaboration*, and only the kernel step is trusted for soundness. Checking
that the elaborated type matches the intended mathematical claim therefore
remains separate from kernel verification.

== Exercises

#exercise("Definitional or propositional")[
  Classify each of the following equalities as definitional (provable by `rfl`)
  or merely propositional. Justify each answer, and give a proof of each
  propositional one.

  ```lean
  example : 2 + 2 = 4 := by rfl
  example (n : Nat) : n + 0 = n := by rfl
  example (n : Nat) : 0 + n = n := by rfl
  example (n m : Nat) : n + m = m + n := by rfl
  example (xs : List Nat) : xs.map id = xs := by rfl
  example : (fun x : Nat => x) = (fun y : Nat => y) := by rfl
  ```
] <ch09-exer-rfl>

#exercise("What does `omega` decide?")[
  Describe the linear arithmetic goals that `omega` is designed to handle,
  and explain why it is not a complete Presburger decision procedure. Classify
  the matrices of the following formulas as Presburger or not, introduce the
  universal variables, and say which goals `omega` closes:
  $forall n : NN, 2 dot n = n+n$; $forall n : NN, n dot n = n^2$;
  $forall n m : NN, n dot m = m dot n$; and $forall n : NN, n < n+1$.
] <ch09-exer-omega>

#exercise("Find the elaboration error")[
  For each of the following declarations, determine whether Lean accepts or
  rejects it. For each accepted declaration, explain why it succeeds; for each
  rejected declaration, explain why Lean rejects it, identify which part of the
  pipeline reports the error, and give a corrected version.

  ```lean
  example (P Q : Prop) (h : P) : Q := h
  example (n : Nat) : n + 0 = n := rfl
  example (P : Prop) : Decidable P := inferInstance
  ```
] <ch09-exer-elab-error>

#exercise("Statement fidelity")[
  Formalize "there are infinitely many primes" in Lean in two ways: once
  faithfully, and once as the weaker statement $forall n : NN, exists p,
  "Prime"(p)$. Prove the weak statement. Explain why the proof does not
  establish the intended claim, and connect the gap to the distinction between
  $tack.r$ and $models$ developed in Part I #part-ref(<co7>, [Chapter 7]) and Part I #part-ref(<co8>, [Chapter 8]). What checks would you add
  to a formalization project to reduce this risk?
] <ch09-exer-fidelity>

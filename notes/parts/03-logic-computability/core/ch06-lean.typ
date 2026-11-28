#import "/notes/common/references.typ": part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note, lean-source, prerequisites, recall
#import "/notes/parts/03-logic-computability/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet

= Formalization in Lean <ch09>

@ch07 established the Curry--Howard correspondence: propositions are types, proofs are typed lambda terms, and dependent function and pair types express universal and existential quantifiers. In principle, verifying a mathematical proof is just type checking a lambda term. In practice, writing a nontrivial theorem directly as a raw lambda term---recording every implicit type parameter, induction motive, and substitution step explicitly---quickly becomes unmanageable.

Yet letting a computer program synthesize proofs automatically via tactics, coercions, and notation raises an acute question of trust. How can a mathematician rely on a machine-checked theorem without trusting hundreds of thousands of lines of parser, elaborator, and tactic heuristics? How does a proof assistant separate *finding* a proof from *checking* it, isolate erased truth from computable data, and audit classical axioms?

#prerequisites[
  - *Formal Part I Core:* Natural-number and structural recursion and Lean inductive declarations from Part I #part-ref(<co5>, [Chapter 5]) (#part-ref(<co5-def-structural-induction>, [structural induction]), #part-ref(<co5-def-lean-inductive>, [inductive types and recursors])); first-order signatures and proof systems from Part I #part-ref(<co7>, [Chapter 7]) and #part-ref(<co8>, [Chapter 8]).
  - *Formal Part III Core:* Simply typed lambda calculus, Curry--Howard correspondence, dependent function and pair types, and excluded middle from @ch07 (@ch07-def-typing, @ch07-sec-ch, @ch07-def-pi, @ch07-def-sigma, @ch07-def-em).
  - *Informal intuition (for motivation only):* Programming-language compilers, static type checkers, and interactive proof scripts motivate the separation between front-end elaboration and kernel validation without entering Core proofs.
]

#reading-guide((
  ("Dependent type theory, universes, and proof irrelevance", [MLC #("\u{00A7}")17.5], [LAMR #("\u{00A7}")9.1], [TPIL #("\u{00A7}")2.3--2.4]),
  ("Tactics as term constructors and elaboration", [---], [LAMR #("\u{00A7}")9.2--9.4], [TPIL #("\u{00A7}")5.1--5.9]),
  ("Inductive declarations, recursors, and iota reduction", [MLC #("\u{00A7}")17.6], [LAMR #("\u{00A7}")13.1--13.2], [TPIL #("\u{00A7}")7.8]),
  ("Kernel, trusted computing base, and classical axioms", [MLC #("\u{00A7}")17.7], [---], [TPIL #("\u{00A7}")12.1--12.6]),
  ("Structures, type classes, and conversion", [MLC #("\u{00A7}")17.7], [---], [TPIL #("\u{00A7}")6.1, #("\u{00A7}")9.1, #("\u{00A7}")10.8, #("\u{00A7}")11.1]),
))

== Logic and type theory inside Lean

#recall("Curry\u{2013}Howard and dependent types")[
  In @ch07, a context $Gamma$ maps variables to types, a dependent function
  type $Pi x : A, B(x)$ generalizes $A -> B$ by letting the codomain depend on
  $x$ (@ch07-def-pi), and a dependent pair $Sigma x : A, B(x)$ pairs a witness
  $a : A$ with evidence $b : B(a)$ (@ch07-def-sigma). Under Curry--Howard
  (@ch07-sec-ch), proving a proposition $P$ means constructing a term $t : P$.
]

Lean embeds both mathematical objects and proofs in a single dependent type
theory in which types may depend on terms and terms may denote types.

#definition("Dependent type theory")[
  A _dependent type theory_ is a formal system whose basic judgment is
  $Gamma tack.r t : A$, read "in context $Gamma$, the term $t$ has type $A$".
  A context $Gamma$ assigns types to variables. The type formers include a
  dependent function type $(x : A) -> B(x)$; a term of this type is a function
  that sends $a : A$ to a term of $B(a)$. Terms are compared by a _definitional
  equality_ $t equiv u$, and a typing rule may replace a term by a
  definitionally equal one.
] <ch09-def-dtt>

Types themselves have types, called _sorts_, and this stratification is what
prevents the paradoxes of naive type-free abstraction (such as assuming a
universal type $U : U$).

#definition("Universes")[
  Lean's sorts are $"Prop"$ and $"Type" u$ for $u = 0, 1, 2, dots$. The rules are
  $"Type" u : "Type" (u+1)$ and $"Prop" : "Type" 0$. Lean 4's hierarchy is
  non-cumulative: a type in $"Type" u$ is not automatically a type in $"Type" v$
  for $v > u$; moving it up requires `ULift`. $"Prop"$ is _impredicative_: a
  dependent function type whose codomain is a proposition is again a
  proposition, even when its domain ranges over all types. The $"Type"$ hierarchy
  is _predicative_: a type quantifying over $"Type" u$ lives in a strictly larger
  universe.
] <ch09-def-universe>

#example("Sort levels: predicativity versus impredicativity")[
  Consider the universe placement of ordinary and polymorphic types in Lean:
  - `Nat` has sort `Type 0` (written `Type`), and `Type 0` has sort `Type 1`.
  - The polymorphic identity type `(alpha : Type 0) -> alpha -> alpha` quantifies over all
    types in `Type 0`, so predicativity forces it into `Type 1`.
  - By contrast, `(P : Prop) -> P -> P` has codomain `P -> P : Prop`, so
    impredicativity keeps the entire universal proposition inside `Prop` rather
    than lifting it to `Type 0`.
  - Because Lean is non-cumulative, `Nat` does not simultaneously inhabit
    `Type 1`; passing `Nat` to a function expecting `Type 1` uses `ULift.{1, 0} Nat`.
] <ch09-ex-universes>

#key-idea[
  The distinction between $"Prop"$ and $"Type"$ is the distinction between *truth*
  and *data*. A term $p : P$ with $P : "Prop"$ is a proof and carries no
  computational information; a term $a : A$ with $A : "Type"$ is data that a
  program may inspect. Lean enforces this distinction in the kernel, not merely
  by convention.
]

The mechanism enforcing the distinction is proof irrelevance.

#definition("Proof irrelevance")[
  A type theory satisfies _proof irrelevance_ if any two terms of the same
  proposition are definitionally equal:
  $
    forall P : "Prop", forall p, q : P, quad p equiv q.
  $
  In Lean's kernel, any two proofs $p, q : P$ are convertible; consequently the
  propositional equality $p = q$ is proved by `rfl`, and every proposition is a
  subsingleton.
] <ch09-def-proof-irrelevance>

Proof irrelevance is a rule of Lean's type theory, not a theorem derived from
the other rules; it is part of the trusted base. Its practical content is that
proofs are erased: a function whose codomain is a proposition may be used in a
proof without its code mattering, and propositional equality of proofs never
carries mathematical information. The kernel also restricts elimination: a
proof of a general $P : "Prop"$ may be eliminated only into propositions, so one
cannot manufacture data from a proof. The exceptions are the empty proposition,
where `False.elim` inhabits every sort, and equality, where `Eq.rec` transports
data along an equality of data.

#example("Why Prop cannot eliminate into Type")[
  For the fixed proposition `exists  n : Nat, n > 5`, returning a witness is possible:
  the constant function `fun _ => 6` suffices. The restriction is against an
  eliminator that recovers the *particular constructor witness* uniformly. Suppose
  `extract : (P : Nat -> Prop) -> (exists  n, P n) -> Nat` satisfied
  `extract P <n, hp> = n` for every `P`, `n`, and `hp : P n`. For
  `P n := n = 6 \/ n = 7`, the existential proofs built from 6 and 7 are
  definitionally equal by proof irrelevance, so their extracted outputs must agree;
  the stated computation rule would make those outputs 6 and 7, a contradiction.
  (A noncomputable choice function may choose some witness, but cannot recover
  which constructor was used.) This witness-preserving elimination into data is
  why `Sigma` (`Sigma n : Nat, P n : Type`) from @ch07-def-sigma is used instead
  of `Exists` (`exists  n : Nat, P n : Prop`) when the witness must remain accessible.
] <ch09-ex-prop-elim>

Dependent type theory is expressive enough to represent mathematical structures
directly. A group, for instance, is a type equipped with multiplication, unit,
inverse, and the group axioms; MLC #("\u{00A7}")17.7 observes that such a structure can be
presented as an inductive type with one constructor, which is exactly Lean's
`structure` mechanism, and that its recursor and induction principle recover the
components and the axioms. This is the type-theoretic counterpart of the
first-order signature-and-axioms presentation used in Part I #part-ref(<co7>, [Chapter 7]) and Part I #part-ref(<co8>, [Chapter 8]).


== Tactics are term constructors

A tactic script is surface syntax for building a proof term. The elaborator
executes the script, and the resulting term is checked by the kernel in the
usual way.

#definition("Tactic and goal")[
  A _tactic_ is a program in Lean's tactic monad that transforms a list of
  _goals_. A goal consists of a metavariable to be assigned, its type (the
  target), and a local context of hypotheses. A script written after `by` is
  elaborated as a term: the elaborator runs the tactic program and uses the
  term that closes the last goal.
] <ch09-def-tactic>

The basic tactics correspond exactly to proof-term constructors:

- `intro h` transforms a goal `P -> Q` into a goal `Q` with a new hypothesis
  `h : P`; the proof term becomes `fun h => ?_`.
- `apply f` unifies the target with the conclusion of `f`, creating new goals
  for the remaining arguments; the proof term becomes `f ?_1 ... ?_n`.
- `exact t` unifies the target with the type of `t` and assigns the goal to
  `t`.
- `refine t` is `exact` with holes: `?_` in `t` become new goals.
- `have h : A := t` introduces a local definition and continues with `h` in the
  context; the proof term is a `let` or a beta-redex.

#example("Goal stack and partial proof term step by step")[
  To prove `P -> Q -> P /\ Q`, start with goal `|- P -> Q -> P /\ Q` and empty
  term `?_0`. Running `intro hp hq` updates the context to `hp : P, hq : Q`,
  changes the goal to `|- P /\ Q`, and refines the term to `fun hp hq => ?_1`.
  Running `constructor` applies `And.intro`, splitting the goal into `|- P`
  and `|- Q` and refining the term to `fun hp hq => <?_2, ?_3>`. Finally
  `exact hp` and `exact hq` instantiate the two holes, handing the complete
  lambda term `fun hp hq => <hp, hq>` to the kernel.
] <ch09-ex-goal-stack>

The same theorem can therefore be proved in two styles. The module contains
both proofs, and also prints the elaborated terms.

#lean-source("/lean/LogicAndComputation/LeanProofAssistant.lean", "ch09-tactic-term")
#lean-snippet("/lean/LogicAndComputation/LeanProofAssistant.lean", "ch09-tactic-term")

The check `example : and_comm_term = and_comm_tactic := rfl` does *not*
compare the two elaborated terms syntactically. The type
`P /\ Q -> Q /\ P` is a proposition, so the kernel's proof irrelevance makes any
two of its proofs definitionally equal, and `rfl` succeeds for that reason. What
does show that the scripts built the same term is the printed output of the two
`#print` commands: both display

```lean
fun P Q h => <h.right, h.left>
```

and with `pp.all` switched on, the tactic proof is displayed as
`fun (P Q : Prop) (h : And P Q) => @And.intro Q P (@And.right P Q h) (@And.left P Q h)`.
The distinction between *checking that two proofs have the same statement* and
*checking that two scripts produced the same term* is exactly the distinction
between the kernel's proof irrelevance and the elaborator's output; a proof
assistant can check the first cheaply and the second only by inspecting the
elaborated term.

Because the kernel checks only the final elaborated term, tactics are
untrusted: a buggy tactic can fail to close a goal or build an unintended
term, but cannot force the kernel to accept a term of the wrong type.


== Inductive declarations

Lean's third primitive, after functions and universes, is the inductive
declaration. It is what makes the system a *calculus of inductive
constructions* rather than a bare dependent type theory.

#definition("Inductive declaration")[
  An _inductive declaration_ specifies a type former together with a list of
  constructors. Each constructor has a type whose arguments are the data needed
  to build an element and whose result is the type being declared. The
  declaration is accepted only if recursive occurrences in its constructor
  argument types are _strictly positive_. In particular, a direct argument
  of type $T$, or a field of type $A -> T$ with $A$ independent of $T$, is
  permitted; a field of type $T -> A$ is not. Strict positivity also permits
  certain nested occurrences, such as in a field of type `List T`.
] <ch09-def-inductive-decl>

Strict positivity is not an arbitrary syntactic restriction: it guarantees
that every inductive element is built bottom-up from smaller sub-elements,
preventing non-terminating fixed points inside `Type`.

#example("Positive recursion versus a negative self-application")[
  In `inductive BinTree where | leaf : BinTree | node : BinTree -> BinTree -> BinTree`,
  every recursive occurrence of `BinTree` is a direct argument type of `node`
  (strictly positive), so the declaration is accepted. By contrast, Lean
  rejects `inductive Bad where | mk : (Bad -> Nat) -> Bad` because `Bad` occurs
  to the left of `->` in the argument of `mk`. If `Bad` were accepted, defining
  `applySelf : Bad -> Nat` by `| Bad.mk f => f (Bad.mk f)` would allow
  `applySelf (Bad.mk applySelf)` to reduce forever---reproducing the untyped
  divergence of @ch07-ex-omega inside a supposedly terminating calculus.
] <ch09-ex-positivity>

#definition("Recursor")[
  generated with the declaration. For a simple non-indexed data type $T$
  with constructors $c_1, dots, c_k$, the recursor has type
  $
    ("motive" : T -> "Sort" u) -> B_1 -> dots \
    &-> B_k -> (t : T) -> "motive" t,
  $
  where $B_i$ is the type of the $i$-th branch: it says what must be supplied to
  handle a constructor. When the motive lands in $"Prop"$, the same principle is
  the _induction principle_; when it lands in a data sort, it supports
  recursion. Indexed families include their indices in the motive, and
  inductive propositions can have a restricted elimination sort.
] <ch09-def-recursor>

#example("One recursor serving both computation and proof")[
  For `BinTree`, the generated recursor `BinTree.rec` accepts a motive
  `motive : BinTree -> Sort u`, a base case `leaf : motive BinTree.leaf`, and a
  node step `node : (l r : BinTree) -> motive l -> motive r -> motive (BinTree.node l r)`:
  - Taking `motive := fun _ => Nat` in `Type`, `leaf := 0`, and
    `node := fun _ _ sl sr => sl + sr + 1` defines tree size by structural
    recursion.
  - Taking `motive := fun t => (mirror t).size = t.size` in `Prop` produces the
    exact structural induction principle used to prove `size_mirror`.
] <ch09-ex-recursor>

For simple data types a single `inductive` command generates the constructors
and primitive recursor `T.rec`, as well as helpers such as `T.recOn`, `T.casesOn`,
`T.noConfusion`, and constructor injectivity lemmas. The helpers are checked by
the kernel, not additional axioms. This is the precise sense
in which an inductive type differs from a type postulated by an axiom. An axiom
could postulate a recursor with the right type, but it would have no computation
rule; the inductive declaration's recursor reduces definitionally on
constructors, and that reduction is what makes proofs by computation possible.

#proposition("The iota rule")[
  Let $T$ be an inductive type with constructor $c$ of arguments
  $a_1, dots, a_n$. The recursor `T.rec`, applied to a motive $M$, branches
  $b_1, dots, b_k$, and the constructed element `c a_1 ... a_n`, is
  definitionally equal to the branch for $c$ applied to $a_1, dots, a_n$ and to
  the recursive results for the recursive arguments.
] <ch09-prop-iota>

#proof[
  This is the computation rule of the recursor, built into the kernel's
  conversion checker for inductive declarations. It is not an equation that has
  to be proved by induction; it holds by definitional equality, and `rfl`
  accepts it. The rule is what distinguishes a genuine inductive definition from
  an axiomatic presentation.
]

The declarations in `lean/LogicAndComputation/LeanProofAssistant.lean` illustrate this
pipeline concretely: `Bit` is a strictly positive enumeration, and `BinTree`
has a nullary and a binary constructor. Structural recursion defines `size`
and `mirror`; the theorem `size_mirror` is proved by `induction t`, which is
the generated induction principle (the recursor with motive into `Prop`);
`BinTree.node.inj` is the injectivity lemma derived from no-confusion; and
`BinTree.noConfusion` refutes an equation between distinct constructors. All
of this is available because the declaration was elaborated, not because
anything was assumed.


== The kernel and the trusted basis

Lean separates a large untrusted front end (parser, elaborator, tactics) from
a small trusted kernel that validates every constant entering the environment.

#definition("Kernel")[
  The _kernel_ is the component that receives a candidate declaration
  $c : A := t$ together with the current environment $E$. Writing $"fv"(t)$
  for the set of free variables of $t$, it verifies that $A$ has a sort, that
  $t$ has type $A$ in $E$, that $t$ is closed ($"fv"(t) = emptyset$),
  $
    &(E tack.r A : "Prop" or exists u in NN, E tack.r A : "Type" u) \
    &quad and (E tack.r t : A) and "fv"(t) = emptyset,
  $
  together with the side conditions on universes and inductive declarations,
  and then either rejects the declaration or adds $c$ with type $A$ and body
  $t$ to $E$.
] <ch09-def-kernel>

#definition("Environment")[
  An _environment_ is a finite sequence of checked declarations. It records, for
  each constant, its type, its body (if any), and its universe parameters.
  Importing a module extends the environment by the constants recorded in that
  module's compiled object file.
] <ch09-def-environment>

#example("What the elaborator fills in before the kernel checks")[
  When a user writes `def double (n : Nat) : Nat := n + n`, the surface syntax
  omits type-class instances. The elaborator resolves `+` to
  `@HAdd.hAdd Nat Nat Nat instHAddNat n n` and hands that explicit term to
  the kernel. The kernel never runs type-class search; it verifies in $E$ that
  `instHAddNat` has the required type, adds `double` to $E$, and then checks
  `theorem double_two : double 2 = 4 := rfl` by unfolding `double` in $E$.
] <ch09-ex-kernel-elab>

The kernel is deliberately small. In Lean 4 it is a C++ program of a few
thousand lines, and it knows nothing about notation, implicit arguments,
tactics, or libraries. Everything that makes Lean usable is outside it.

#definition("Trusted computing base")[
  The _trusted computing base_ of a Lean development is the set of components
  whose incorrect behavior could make a false theorem pass the checker. It
  consists of the kernel, the axioms that the development uses, and --- because
  compiled imports are not re-checked --- the pipeline that produced the imported
  object files. The parser, macro expander, elaborator, tactic framework,
  notation, the `simp` set, and the whole of mathlib are *not* part of it in
  this sense: a bug in any of them may cause a rejection or a mis-elaborated
  statement, but the kernel still checks the term it is handed.
] <ch09-def-trusted-base>

Because the kernel checks a proof term only against the *elaborated* type, a
front-end or notation bug can alter which mathematical statement was proved,
even though it cannot make an ill-typed proof term pass. For example, if a
user intends integer subtraction $2 - 5 = -3$ but omits a type annotation so
the elaborator defaults to `Nat` subtraction (`2 - 5 = 0`), the kernel
validates `theorem bad : (2 - 5 : Nat) = 0 := rfl` with complete fidelity---to
the elaborated statement, not the human intention.

#proposition("Kernel acceptance implies derivability")[
  Suppose that $E$ is an environment obtained by the kernel, and that the kernel
  accepts $E tack.r t : A$. Then $A$ is inhabited in the type theory generated
  by the axioms recorded in $E$, and the derivation uses only the rules of that
  theory.
] <ch09-prop-kernel-sound>

#proof[
  Induct on the construction of $E$. The empty environment is sound vacuously.
  When the kernel accepts a new declaration $c : A := t$, the inductive
  hypothesis says that every earlier constant is derivable from the axioms;
  the kernel has checked that $t : A$ using only earlier constants and the
  primitive rules, so $t$ is a derivation of $A$ in the extended theory. Adding
  a constant with a checked body is therefore conservative over derivability.
  Declarations without bodies are exactly the axioms, and they are recorded as
  assumptions.
]

@ch09-prop-kernel-sound has two limitations. First, the kernel is a *checker*
rather than a proof searcher, so a rejection does not show $A$ unprovable.
Second, soundness is relative to the axioms recorded in $E$: consistency of
Lean's type theory is a metatheorem rather than a Lean theorem, repeating the
object-theory versus metatheory separation of Part I #part-ref(<co8>, [Chapter 8]).

=== Axioms and unfinished proofs

#definition("Axiom")[
  An _axiom_ is a constant with a type but no body. The kernel accepts it as an
  assumption; the resulting development proves theorems relative to that
  assumption. Lean's `axiom` command introduces such constants, and the three
  standard classical axioms are introduced in the same way.
] <ch09-def-axiom>

Lean's kernel treats a proof containing `sorry` as a proof of the goal: `sorry`
elaborates to an application of the axiom `sorryAx`, whose type is
$(alpha : "Sort" u) -> "Bool" -> alpha$. The front end emits a warning, but the kernel has
no reason to reject the term, because it really is a well-typed application of
an axiom. This is why `sorry` is "only a warning" in Lean itself. It is not a
warning in this project: the build script runs a separate check that fails on
any occurrence of `sorry` or `admit` in `lean/`, so an unfinished proof
cannot reach the PDF. The audit described later makes the same point from the
other direction: a theorem proved with `sorry` has `sorryAx` in its axiom list.

`#print axioms` reports the transitive set of axioms on which any checked
declaration depends.

#reference-note[
  These notes describe the calculus of inductive constructions as Lean
  implements it and illustrate each mechanism with checked examples; they do
  not prove the metatheorems of that calculus. The results referred to without
  proof are: strong normalization and the decidability of type checking for the
  core calculus (MLC #("\u{00A7}")17.5), the description of inductive types and their
  recursors together with the positivity condition (MLC #("\u{00A7}")17.6), and the
  interpretation of structures as inductive types with one constructor
  (MLC #("\u{00A7}")17.7). Two further facts used in these notes are assumptions about the
  toolchain rather than theorems: that the kernel faithfully implements the
  specification of @ch09-def-kernel, and that the elaborator emits terms the
  kernel then checks. The claims verified in these notes are the ones displayed in Lean and
  cited in prose from `lean/LogicAndComputation/LeanProofAssistant.lean`, whose proofs are
  checked by `lake build`.
]



== Definitional equality and reduction

The equality that the kernel uses during type checking is not the propositional
equality of Part I #part-ref(<co8>, [Chapter 8])\; it is a stronger, syntactic relation generated by
computation.

#definition("Definitional equality")[
  _Definitional equality_ $t equiv u$ in Lean is the smallest congruence on
  terms generated by the kernel's computational rules:
  - _alpha_: renaming of bound variables;
  - _beta_: `(fun x => t) u` is definitionally equal to `t[u/x]`;
  - _delta_: unfolding of a defined constant;
  - _zeta_: `let x := t; u` is definitionally equal to `u[t/x]`;
  - _iota_: a recursor applied to a constructor reduces to the corresponding
    branch;
  - _quotient computation_: `Quot.lift f hf (Quot.mk r a)` is definitionally
    equal to `f a` (a primitive kernel rule, distinct from inductive recursors);
  - _eta_: `fun x => f x` is definitionally equal to `f` (when `x` is not
    free in `f`), and analogously for structures;
  together with judgmental *proof irrelevance* (@ch09-def-proof-irrelevance):
  for any $P : "Prop"$ and any proofs $p, q : P$, we have $p equiv q$.
] <ch09-def-defeq>

The kernel's *conversion* check decides $t equiv u$ not solely by reducing
both sides to a common normal form---which would already miss proof irrelevance
on irreducible proof variables---but by combining kernel reduction ($beta delta
zeta iota$ together with quotient computation) with structural $eta$-comparison
and type-directed
proof irrelevance. For instance, in context `P : Prop, p q : P`, the variables
`p` and `q` admit no reductions at all and are distinct syntactic normal
forms, yet Lean accepts `example (P : Prop) (p q : P) : p = q := rfl` because
conversion inspects their common type `P : Prop` and identifies any two
inhabitants of a proposition. On fully elaborated terms reduction is
normalizing, because Lean requires definitions to be structurally recursive
or justified by well-founded recursion, and unfolding therefore terminates;
this is why type checking is a terminating procedure. Conversion is not a
decision procedure for arbitrary equations between open terms, and it says
nothing about whether two terms are merely *propositionally* equal.

#theorem("Definitional equality implies propositional equality")[
  Let $Gamma tack.r t : A$ and $Gamma tack.r u : A$. If $t equiv u$ then
  $ Gamma tack.r t = u. $
] <ch09-thm-defeq-sound>

*Proof strategy.* Induct on the derivation of the congruence $t equiv u$. By
the type-conversion rule of @ch09-def-dtt, once $t equiv u$ holds at type
$A$, the equality type $t = t$ is definitionally equal to $t = u$, so
`Eq.refl t` (`rfl`) inhabits $t = u$ for every generating rule ($alpha, beta,
delta, zeta, iota$, quotient computation, $eta$, and proof irrelevance), while
congruence follows
from substitution of propositional equality.

#proof[
  Induct on the derivation of $t equiv u$. Reflexivity is `rfl`, and symmetry
  and transitivity of propositional equality follow from `Eq.symm` and
  `Eq.trans`. In each generating case---$alpha$-renaming, $beta$-reduction,
  $delta$-unfolding, $zeta$-let-expansion, $iota$-recursor computation, quotient
  computation, $eta$-equivalence, and proof irrelevance ($p equiv q$ for $p, q : P$ with
  $P : "Prop"$)---the kernel's conversion rule gives $(t = t) equiv (t = u)$,
  so `Eq.refl t : t = t` also has type $t = u$ and is accepted by `rfl`.
  (Concretely, `example (P : Prop) (p q : P) : p = q := rfl` succeeds by
  proof irrelevance even though neither variable reduces.) Finally,
  congruence is preserved by the induction hypothesis: equal subterms may be
  replaced in a context using the substitution property of propositional
  equality (`congrArg` and `Eq.subst`).
]

#example("Definitional versus propositional equality")[
  Numerals are closed terms, so $2 + 2$ reduces via $delta$-unfolding and
  $iota$-reduction to $4$, and `example : 2 + 2 = 4 := rfl` is accepted.
  Similarly, defining addition via `Nat.rec`:
  ```lean
  def addRec (m n : Nat) : Nat := Nat.rec n (fun _ ih => ih + 1) m
  example : addRec 2 2 = 4 := rfl
  ```
  reduces `addRec 2 2` by $delta$ to `Nat.rec 2 (fun _ ih => ih + 1) 2`,
  then twice by $iota$ and $beta$ to `(2 + 1) + 1 === 4`, closing by `rfl`.
  By contrast, $n + m = m + n$ is *not* definitional: both arguments are
  variables, so reduction of addition is stuck and the proof requires
  induction. Even argument placement matters: $n + 0 = n$ *is* definitional
  (accepted by `rfl`) because `Nat.add` matches on its second argument,
  whereas $0 + n = n$ is stuck on the variable $n$ and requires induction.
] <ch09-ex-defeq>

The `conv` mode is the user-facing control for conversion. A script
`conv => lhs; change 4` enters the left-hand side, checks that `2 + 2` is
definitionally equal to `4`, and replaces it; the surrounding goal is then
closed by conversion. More generally, `conv` provides navigation (`lhs`, `rhs`,
`arg`), rewriting with `rw`, and simplification inside a selected subterm, which
is how one directs reduction without accepting the default behavior of
`simp`. To see the terms on which conversion operates, `set_option pp.all true`
prints every implicit argument, universe level, and coercion; `#reduce t` prints
the normal form of a closed term.



== Axioms and classical reasoning

Lean's type theory is constructive, but classical mathematics is available by
adding axioms. Three are standard.

#definition("The classical axioms")[
  Lean's kernel provides three axiom constants:
  - `propext : (P <-> Q) -> P = Q`: logically equivalent propositions are equal;
  - `Classical.choice : Nonempty alpha -> alpha`: every nonempty type has an element;
  - `Quot.sound : r a b -> Quot.mk r a = Quot.mk r b`: related elements have
    equal equivalence classes.
  Function extensionality is derived from quotient soundness, and the law of
  the excluded middle is derived from all three.
] <ch09-def-classical-axioms>

None of these axioms is provable in the constructive core, but all have
standard set-theoretic interpretations: `propext` identifies logically
equivalent propositions, `funext` (derived from `Quot.sound`) identifies
pointwise-equal functions, and `Classical.choice` extracts data from a
nonemptiness proof. (Excluded middle follows from choice and propositional
extensionality via Diaconescu's argument.)

The consequence for computation is precise. Adding `propext`, `funext`, and
excluded middle only adds *propositions*: because proofs are erased and cannot
be eliminated into data, definitions that produce data still compute. Choice is
different: it produces data from a proof of existence, and a definition that
uses it to produce data cannot be evaluated. Lean marks such definitions
`noncomputable`, which is a directive to the code generator and evaluator, not a
restriction imposed by the kernel. MLC #("\u{00A7}")17.7 puts the point well: avoiding
choice endows definitions with computational meaning, while reasoning
classically remains available.

#example("A noncomputable definition")[
  The module defines
  ```lean
  noncomputable def natOfExists (P : Nat -> Prop) (h : exists  n, P n) : Nat :=
    Classical.choose h
  ```
  The value is a natural number, but there is no algorithm that extracts it from
  the proof `h`; the definition is a classical object. Its specification
  `P (natOfExists P h)` is proved by `Classical.choose_spec h`. By contrast, a
  definition that returns a *proof* may use classical axioms freely without
  becoming noncomputable, because proofs are erased.
] <ch09-ex-noncomputable>

The audit that makes all of this visible is `#print axioms`, which lists the
axioms on which a declaration depends, transitively.

#lean-source("/lean/LogicAndComputation/LeanProofAssistant.lean", "ch09-axioms")
#lean-snippet("/lean/LogicAndComputation/LeanProofAssistant.lean", "ch09-axioms")

The output recorded when the module is built is

```text
'em_demo' depends on axioms: [propext, Classical.choice, Quot.sound]
'two_add_two' does not depend on any axioms
'native_prime' depends on axioms: [propext, Classical.choice, Quot.sound,
 native_prime._native.native_decide.ax_1_1]
```

`em_demo` depends on the three standard axioms because excluded middle is
derived from them; `two_add_two` uses reduction alone and requires no axioms;
and `native_prime` adds a compiler-generated auxiliary axiom because
`native_decide` runs compiled native code outside the kernel's reduction
machine.

Reading an audit requires care in both directions. A nonempty list does not
mean that the theorem is unproved or doubtful: it means that the proof is
relative to the listed assumptions, which is exactly what a mathematician
working in ZFC expects. An empty list is stronger, but only in the sense of
being constructive; it says nothing about whether the statement is the intended
one. And the audit is only as good as the kernel's bookkeeping: it reports
dependencies of the *elaborated* term, so a mis-elaborated statement would be
audited as written, not as intended.



== Structures and type classes

Mathematical libraries bundle operations and axioms together and share lemmas
across structures without repeating proofs for every concrete type.

#definition("Structure and type class")[
  A _structure_ declaration in Lean is a one-constructor inductive type
  whose fields pack data operations together with their propositional laws
  (yielding projection accessors such as `.op` and `.assoc`). A _type class_
  is a structure whose canonical instances are registered with the elaborator
  so that type-class resolution automatically synthesizes the matching instance
  from argument types.
] <ch09-def-structure-class>

#example("Bundling algebraic laws in structures and classes")[
  A `structure` declaration defines a one-constructor inductive type bundling
  operations with their laws, and a `class` registers canonical instances that
  the elaborator synthesizes automatically from argument types:

  ```lean
  structure SemigroupLike (alpha : Type) where
    op : alpha -> alpha -> alpha
    assoc : forall  a b c : alpha, op (op a b) c = op a (op b c)

  #check SemigroupLike.op
  #check SemigroupLike.assoc
  ```

  A bundled group adds unit and inverse fields with their laws; mathlib
  organizes these in a shared type-class hierarchy so generic lemmas apply
  across concrete types once an instance is registered:

  ```lean
  #check (1 + 2 : Int)
  #check mul_comm
  example (a b : Int) : a * b = b * a := by
    exact mul_comm a b
  ```

  The notation and theorem are available because integers carry the
  appropriate additive and multiplicative instances. A theorem stated with a
  class constraint is generic: Lean searches for an instance matching the
  type at each use.
] <ch09-ex-structures>

== Declarations, parameters, and proof terms

A theorem declaration names a proposition and provides its proof. Parameters
before the colon are local assumptions, and the expression after the colon is
the target type. The body may be a term directly or a tactic block introduced
by `by`; both elaborate to a term of that type:

```lean
theorem modus_ponens (P Q : Prop) (hpq : P -> Q) (hp : P) : Q :=
  hpq hp

theorem modus_ponens_script (P Q : Prop) (hpq : P -> Q) (hp : P) : Q := by
  exact hpq hp
```

The first body gives the proof term directly; in the second, `exact` assigns
that term to the goal. A `theorem` adds a named constant to the environment
for reuse (`modus_ponens hpq hp`), whereas `example` type-checks a term without
extending the environment.

Definitions introduce computational content; theorems introduce evidence in
`Prop`. For example, a recursive definition follows the constructors of natural
numbers:

#example("Recursive definition and base reduction")[
  ```lean
  def sumTo : Nat -> Nat
    | 0 => 0
    | n + 1 => sumTo n + (n + 1)

  theorem sumTo_zero : sumTo 0 = 0 := by
    rfl
  ```
  Because `sumTo 0` reduces definitionally to `0`, `rfl` closes `sumTo_zero`;
  general identities over an arbitrary variable `n` cannot be closed by
  closed-term reduction and require induction on `n`. During development,
  `#check` queries a declaration's inferred type and `#print` displays its
  elaborated body.
] <ch09-ex-sumto>

== Worked formalizations

Formalization begins by making the quantifiers and hypotheses explicit. For a
propositional tautology, the propositions themselves are types and an
implication is a function; for algebraic identities, decision tactics assemble
ring-axiom proof terms automatically.

#example("Propositional and algebraic tactic proofs")[
  ```lean
  theorem implication_chain (P Q R : Prop) :
      (P -> Q) -> (Q -> R) -> P -> R := by
    intro hpq hqr hp
    exact hqr (hpq hp)

  example (x y : Int) : (x + y)^2 = x^2 + 2*x*y + y^2 := by
    ring
  ```
  In `implication_chain`, the elaborated proof term composes the two functions
  in succession (`fun hpq hqr hp => hqr (hpq hp)`). In the polynomial identity,
  `ring` constructs a proof term from the commutative-ring axioms rather than
  merely testing numerals. The kernel validates the resulting proof term against
  the elaborated type; confirming that the elaborated statement matches the
  intended mathematical claim remains outside the kernel.
] <ch09-ex-worked-tactics>

== Quantifiers and inductive proofs in practice

Under Curry--Howard, a universal statement is proved by abstracting an
arbitrary element, while an existential statement requires pairing a witness
with evidence:

#example("Existentials, list induction, and conjunction splitting")[
  ```lean
  def EvenByDouble (n : Nat) : Prop := exists  k, n = 2 * k

  theorem four_even : EvenByDouble 4 := by
    unfold EvenByDouble
    exact <2, by norm_num>

  theorem add_zero_right (n : Nat) : n + 0 = n := by
    rfl
  ```
  In `four_even`, `<2, ...>` provides both the witness and the arithmetic
  proof. As noted in @ch09-ex-defeq, `add_zero_right` closes by `rfl` because
  `Nat.add` matches on its second argument, whereas `0 + n = n` is stuck on a
  variable and requires induction (`Nat.zero_add`).

  The standard induction pattern appears in a proof of a list property. A list
  is generated by `nil` and `cons`; its recursor supplies the induction
  hypothesis for the tail:
  ```lean
  theorem length_append_singleton (xs : List alpha) (a : alpha) :
      (xs ++ [a]).length = xs.length + 1 := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  ```
  The `nil` branch reduces definitionally to `rfl`, while the `cons` branch
  receives `ih` directly from `List.rec`. Connective equivalences split by
  constructor and pair elimination in the same way:
  ```lean
  theorem and_comm (P Q : Prop) : P /\ Q <-> Q /\ P := by
    constructor
    . rintro <hp, hq>
      exact <hq, hp>
    . rintro <hq, hp>
      exact <hp, hq>
  ```
  `constructor` splits the biconditional into its two implication subgoals,
  and `rintro <hp, hq>` eliminates each conjunction pair into its components.
] <ch09-ex-quantifiers-induction>

Returning to our opening questions, Lean resolves the tension between proof
ergonomics and mathematical certainty by architectural separation. Tactic
scripts, notations, and type-class search belong to the untrusted front end
and build candidate proof terms; only the small kernel checks dependent types,
strict positivity, $iota$-reduction, and universe levels before admitting a
declaration (@ch09-prop-kernel-sound). Proof irrelevance erases proofs in
`Prop` so computational definitions in `Type` stay executable unless they
invoke `Classical.choice`, and `#print axioms` exposes every classical
assumption explicitly.

#key-idea[Lean trusts only its kernel, its universe/positivity rules, and the
explicit axioms recorded in the environment: tactics and automation are free
to search arbitrarily because every proof they produce must elaborate to a
kernel-checked dependent lambda term whose axiom dependencies remain auditable
via `#print axioms`.]

== Exercises

#exercise("A proof as a term and as a script")[
  Prove $(P -> Q) -> (Q -> R) -> P -> R$ in Lean twice: once as an explicit
  term and once as a tactic script. Then check whether the two proofs are equal
  by `rfl`, and explain precisely what the outcome of that check does and does
  not establish. (Hint: the type is a proposition.)
] <ch09-exer-term-proof>

#exercise("What an inductive declaration generates")[
  Consider the declaration

  ```lean
  inductive Tree (alpha : Type) where
    | leaf : Tree alpha
    | node : Tree alpha -> alpha -> Tree alpha -> Tree alpha
  ```

  (a) Write down the type of `Tree.rec`. (b) List the other constants generated
  by the declaration and say what each is used for. (c) Explain why Lean rejects
  `inductive Bad where | mk : (Bad -> Nat) -> Bad`, and why the positivity
  condition is not a mere convenience.
] <ch09-exer-inductive>

#exercise("Reading an axiom audit")[
  The module produces the following audits:

  ```text
  'em_demo' depends on axioms: [propext, Classical.choice, Quot.sound]
  'two_add_two' does not depend on any axioms
  'native_prime' depends on axioms: [propext, Classical.choice, Quot.sound,
   native_prime._native.native_decide.ax_1_1]
  ```

  Interpret each line. Why is a nonempty list not a defect? Why is an empty list
  stronger in one respect but not in another? Which of the three theorems can be
  evaluated by `#eval`, and why?
] <ch09-exer-axioms>

#exercise("`decide` versus `native_decide`")[
  What does `decide` decide, and why can it not prove $forall n : NN, n + 0 = n$?
  The module proves `Nat.Prime 7` both by `decide` and by `native_decide`.
  Compare the two `#print axioms` audits and state the precise trust cost of the
  second proof. When is that cost acceptable?
] <ch09-exer-decide>

#import "/notes/common/references.typ": note-ref, part-ref
#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note, solution, lean-source, prerequisites, recall
#import "/notes/parts/03-logic-computability/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet

= Lambda Calculus and Type Theory <ch07>

In Part I #part-ref(<co4>, [Chapter 4]), a function $f : A -> B$ is a static subset of ordered pairs in $A times B$: knowing $f$ means knowing its input--output table, with no notion of step-by-step computation or distinct algorithms computing the same values. Meanwhile, in Part I #part-ref(<co8>, [Chapter 8]), natural deduction builds finite proof trees for logical propositions, yet leaves open how a proof of $P -> Q$ acts mechanically on a proof of $P$.

What happens if we treat functions not as set-theoretic graphs, but as syntactic terms evaluated by substitution---writing $lambda x. t$ for a rule and $(lambda x. t) s$ for applying it? Immediately a sharp tension appears: unrestricted self-application lets syntactic terms compute every partial computable function (@ch05), yet introduces infinite loops and makes the system inconsistent as a logic. How can types discipline application to restore termination and align programs with constructive proofs?

#prerequisites[
  - *Formal Part I Core:* Set-theoretic functions from Part I #part-ref(<co4>, [Chapter 4]) (#part-ref(<co4-def-function>, [functions as graphs])); capture-avoiding substitution and $alpha$-equivalence for binders from Part I #part-ref(<co7>, [Chapter 7]) (#part-ref(<ch01-def-substitution>, [substitution]), #part-ref(<ch01-def-alpha>, [$alpha$-equivalence])); and intuitionistic and classical natural deduction, discharge, and weakening from Part I #part-ref(<co8>, [Chapter 8]) (#part-ref(<ch03-def-nd>, [natural deduction]), #part-ref(<ch03-def-discharge>, [discharge]), #part-ref(<ch03-prop-weakening-nd>, [weakening])).
  - *Formal Part III Core:* Partial computable functions from @ch05 (@ch05-def-partial-computable).
  - *Informal intuition (for motivation only):* Anonymous functions (`fun x => ...`) and local parameter substitution in programming languages motivate $lambda$-abstraction and $beta$-reduction without entering Core proofs.
]

#reading-guide((
  ("Functions as objects; intension versus extension",
    [#("\u{00A7}")11.7; #("\u{00A7}")13.5], [#("\u{00A7}")18.2], [#("\u{00A7}")2.3]),
  ("Untyped lambda terms, binding, $alpha$-conversion, substitution",
    [#("\u{00A7}")11.7], [#("\u{00A7}")18.2], [#("\u{00A7}")2.3]),
  ("$beta$- and $eta$-reduction, normal forms, non-termination",
    [#("\u{00A7}")11.7; #("\u{00A7}")13.1], [---], [#("\u{00A7}")2.3]),
  ("Confluence (Church\u{2013}Rosser) and normalization",
    [#("\u{00A7}")13.2--#("\u{00A7}")13.3], [---], [---]),
  ("Simply typed lambda calculus: types, contexts, typing rules",
    [#("\u{00A7}")13.1], [#("\u{00A7}")18.2--#("\u{00A7}")18.3], [#("\u{00A7}")2.1--#("\u{00A7}")2.2]),
  ("Combinatory logic, equational theories, finite-type models",
    [#("\u{00A7}")13.4--#("\u{00A7}")13.6], [---], [---]),
  ("Primitive recursive functionals", [#("\u{00A7}")13.7], [---], [---]),
  ("Propositions as types (Curry\u{2013}Howard)",
    [#("\u{00A7}")13.8], [#("\u{00A7}")18.3], [#("\u{00A7}")3.1]),
  ("Dependent function types and dependent pairs",
    [#("\u{00A7}")17.5], [#("\u{00A7}")18.5], [#("\u{00A7}")2.8; #("\u{00A7}")4.1; #("\u{00A7}")4.4]),
  ("Inductive types and the structure of Lean's kernel",
    [#("\u{00A7}")17.5--#("\u{00A7}")17.6], [#("\u{00A7}")18.4], [#("\u{00A7}")7.1--#("\u{00A7}")7.6; #("\u{00A7}")7.8]),
  ("Universes and the type of all types", [#("\u{00A7}")17.5], [---], [#("\u{00A7}")2.2]),
  ("Classical versus constructive reasoning in type theory",
    [#("\u{00A7}")13.8], [#("\u{00A7}")18.3], [#("\u{00A7}")3.1]),
))

The type-theoretic reading of the connectives builds on natural deduction in
Part I #part-ref(<co8>, [Chapter 8]), and the computability encodings in
@ch07-sec-untyped connect directly to @ch05. The propositions-as-types table
in @ch07-sec-ch synthesizes the Lean type formers and constructors
corresponding to those inference rules.

== Functions as mathematical objects <ch07-sec-functions>

In the set-theoretic framework of Part I #part-ref(<co4>, [Chapter 4]), a
function $f : A -> B$ is a total, single-valued subset of $A times B$. Under
this reading, $f (a) = b$ abbreviates the membership relation $(a, b) in f$
rather than an evaluation step.

#definition("Function, set-theoretic reading")[
  Let $A$ and $B$ be sets. A _function from $A$ to $B$_ is a subset
  $f subset.eq A times B$ such that the following two conditions hold:
  $ forall a in A, exists b in B, (a, b) in f. $
  $ forall a in A, forall b,c in B,
    (((a, b) in f and (a, c) in f) ==> b = c). $
  We then write $f (a)$ for that $b$, and $A -> B$
  for the set of all such $f$.
] <ch07-def-graph>

#definition("Function, intensional reading")[
  Fix a countable supply of variables. The _lambda terms_ are generated by the
  grammar $t := x | (t t) | (lambda x. t)$. A _function_ is a term
  $lambda x. t$, and the application of $lambda x. t$ to $s$ is the term
  $(lambda x. t) s$, which computes by substitution.
] <ch07-def-term-function>

These two definitions describe different objects. In the first, a function is
determined solely by its values: two functions with the same domain, the same
codomain, and the same values are literally the same set, so
$ f = g quad <==> quad forall a in A, f (a) = g (a) $
holds by definition. In the second, a function is a piece of syntax, and two
terms that compute the same values may still be different terms.

#example("Same behavior, distinct algorithms")[
  Compare the identity term $lambda x. x$ with the term
  $lambda x. (lambda y. y) x$. On every input $s$, both evaluate to $s$---yet the
  first returns $s$ immediately, whereas the second invokes the identity once
  more on $x$. As set-theoretic graphs over any domain, both represent the
  same diagonal subset ${(a, a) | a in A}$; as lambda terms, they are distinct
  syntactic objects linked only by computation.
] <ch07-ex-intensional>

#remark("Two notions of equality")[
  Set-theoretic equality of functions is _extensional_: it is decided by
  behavior on arguments. Equality of lambda terms is _intensional_: it is
  generated by the computation rules of the calculus, and it distinguishes
  algorithms. The extensional principle
  $ forall f, g, (forall x, f x = g x) -> f = g $
  is not a theorem of the pure typed lambda calculus; it has to be postulated,
  as Lean does, or built into the definition of equality, as set theory does.
  MLC #("\u{00A7}")13.5 analyzes the resulting equational theories and the intermediate
  $zeta$-rule.
]

Treating functions as syntactic terms changes four logical properties:

+ *Not every set-theoretic function is a term.* There are uncountably many
  functions $NN -> NN$ but only countably many lambda terms, so a logic whose
  objects are terms has a smaller universe of functions than set theory.
+ *Computation becomes part of the meaning.* From a term we can read off a
  procedure: reduce it until no rule applies. From a set of pairs we cannot;
  membership is not an algorithm.
+ *Self-application becomes meaningful.* In set theory $f (f)$ is a typing
  error, since the domain of $f$ is a set of arguments, not a function. In the
  untyped calculus $t t$ is always a term, which makes the calculus
  Turing-complete and simultaneously inconsistent as a logic.
+ *Equality becomes decidable in fragments.* The typed calculus has a normal
  form property, so conversion of terms can be decided by computation; the
  set-theoretic equality of functions cannot be decided at all.

#key-idea[
  A function can be read as a *set of input--output pairs* or as an *algorithm*.
  The first reading gives extensional equality and a static universe of
  functions; the second gives intensional equality, computation, and a much
  closer match between logic and programming. Type theory is the systematic
  study of the second reading.
]

== The untyped lambda calculus <ch07-sec-untyped>

In the untyped lambda calculus, application is unrestricted: any term may be
applied to any other term, including itself.

#definition("Lambda terms")[
  Let $x, y, z, dots$ range over a countable set of _variables_. The _terms_ of
  the untyped lambda calculus are generated by
  $ t := x | (t t) | (lambda x. t) $
  where $t t$ is _application_ and $lambda x. t$ is _abstraction_. We use the
  conventions that application associates to the left, so that $r s t u$
  abbreviates $(((r s) t) u)$, and that a lambda abstraction extends as far to
  the right as possible, so that $lambda x. r s$ abbreviates
  $lambda x. (r s)$.
] <ch07-def-terms>

The variable $x$ in $lambda x. t$ is _bound_; an occurrence of $x$ in $t$ that
is not inside a further abstraction binding $x$ is _free_. The set $"fv"(t)$
of free variables is defined by recursion on the structure of $t$:
$"fv"(x) = {x}$, $"fv"(t u) = "fv"(t) union "fv"(u)$ and
$"fv"(lambda x. t) = "fv"(t) without {x}$. A term with no free variables
is _closed_.

#recall("Capture-avoiding substitution from Part I")[
  In Part I #part-ref(<co7>, [Chapter 7]), the definition of $alpha$-equivalence
  (#part-ref(<ch01-def-alpha>, [Part I Chapter 7])) identifies bound-variable
  renamings, and capture-avoiding substitution
  (#part-ref(<ch01-def-substitution>, [Part I Chapter 7])) avoids variable
  capture under $forall y$ and $exists y$ by renaming $y$ to a fresh variable
  whenever $y$ occurs free in the substituted expression. Lambda abstraction
  $lambda y. t$ obeys the exact same binder discipline.
]

Terms differing only in bound variable names (such as $lambda x. x$ and
$lambda y. y$) are _$alpha$-equivalent_ and identified by choosing
representatives whose bound variables are fresh for the context. Identifying
$alpha$-equivalent terms requires substitution to rename binders whenever a
free variable of the substituted term would otherwise be captured.

#definition("Capture-avoiding substitution")[
  For terms $t$ and $s$ and a variable $x$, the term $t [s / x]$ is defined by
  recursion on $t$:
  $
    x [s / x] &= s \
    y [s / x] &= y quad (y != x) \
    (t_1 t_2) [s / x] &= (t_1 [s / x]) (t_2 [s / x]) \
    (lambda y. t) [s / x] &= lambda y. t
      quad (y = x) \
    (lambda y. t) [s / x] &= lambda y. t [s / x]
      quad (y != x, y in.not "fv"(s)) \
    (lambda y. t) [s / x] &= lambda z. (t [z / y]) [s / x]
      quad (y != x, y in "fv"(s))
  $
  where in the last clause $z$ is any variable not in
  $"fv"(t) union "fv"(s) union {x}$.
] <ch07-def-substitution>

Without the renaming clause, substituting a term with free variable $y$ under
$lambda y$ captures $y$ and changes the denoted function:

#example("The naive substitution is wrong")[
  Let $t = lambda y. x y$ and $s = y$. Substituting $s$ for $x$ without renaming
  gives $lambda y. y y$, the function that applies its argument to itself. But
  $t$ denotes the function $a |-> x a$, and after substituting the *variable*
  $y$ for $x$ it should denote $a |-> y a$, in which $y$ remains free. The
  correct result is $lambda z. y z$ for a fresh $z$. The naive substitution has
  captured the free variable $y$ and changed the meaning of the term.
] <ch07-ex-capture>

#definition("Beta- and eta-reduction")[
  A _$beta$-redex_ is a term of the form $(lambda x. t) s$, and its _contractum_
  is $t [s / x]$. _One-step $beta$-reduction_ $t ->_beta t'$ is the smallest
  relation satisfying the contraction rule and compatibility under term
  constructors:
  $
    &(lambda x. t) s ->_beta t [s / x], \
    &t_1 ->_beta t'_1 ==> t_1 t_2 ->_beta t'_1 t_2, \
    &t_2 ->_beta t'_2 ==> t_1 t_2 ->_beta t_1 t'_2, \
    &t ->_beta t' ==> lambda x. t ->_beta lambda x. t'.
  $
  We write $t ->_beta^* t'$ for the reflexive-transitive closure of $->_beta$,
  and $t equiv_beta t'$ for the equivalence relation it generates.
] <ch07-def-beta>

There is a second, less primitive rule. A term $lambda x. t x$ in which $x$ is
not free in $t$ is an _$eta$-redex_, and it contracts to $t$: the functions
$lambda x. t x$ and $t$ behave identically on every argument. Adding this rule
gives $beta eta$-reduction. In the untyped calculus $eta$ is optional for
computability; in the typed calculus it expresses the uniqueness principle
for arrow types.

#example("Tracing beta-steps and checking the eta side condition")[
  Consider $(lambda f. lambda x. f (f x)) (lambda y. y) z$. Contracting the
  outer redex first replaces $f$ by $lambda y. y$:
  $
    (lambda f. lambda x. f (f x)) (lambda y. y) z
    &->_beta (lambda x. (lambda y. y) ((lambda y. y) x)) z \
    &->_beta (lambda y. y) ((lambda y. y) z)
    ->_beta (lambda y. y) z
    ->_beta z.
  $
  For $eta$-reduction, $lambda x. (g x) ->_eta g$ is valid because
  $x in.not "fv"(g)$. By contrast, $lambda x. (x x)$ is *not* an $eta$-redex,
  since $x$ occurs free in the function position $x$.
] <ch07-ex-beta-eta>

#definition("Normal forms")[
  A term $t$ is _$beta$-normal_ (or in $beta$-normal form) if it contains no
  $beta$-redex---that is, no subterm has the form $(lambda x. r) s$, so no
  one-step reduction starts at $t$. A term $t$ _has_ a normal form (is
  _normalizing_) if $t ->_beta^* u$ for some $beta$-normal $u$, and is
  _strongly normalizing_ if every reduction sequence starting from it is
  finite:
  $
    t "is" beta"-normal" &<=> not exists t', t ->_beta t', \
    t "is normalizing" &<=> exists u, t ->_beta^* u and u "is" beta"-normal", \
    t "is strongly normalizing" &<=> not exists (t_0, t_1, dots), \
      &quad t_0 = t and forall i in NN, t_i ->_beta t_(i+1).
  $
] <ch07-def-normal-form>

Not every term has a normal form, and the simplest witness applies a term to
itself.

#example("Omega diverges")[
  Let $omega = (lambda x. x x) (lambda x. x x)$. Contracting the only redex
  substitutes the argument for $x$ in $x x$, which reproduces $omega$:
  $
    omega ->_beta (lambda x. x x) (lambda x. x x) = omega
  $
  So $omega$ reduces to itself and has no normal form. The same phenomenon can
  be packaged as a fixed-point combinator: with
  $Y = lambda f. (lambda x. f (x x)) (lambda x. f (x x))$ one computes
  $ Y f ->_beta (lambda x. f (x x)) (lambda x. f (x x))
        ->_beta f ((lambda x. f (x x)) (lambda x. f (x x)))
        = f (Y f) $
  So $Y f$ satisfies the fixed-point equation $Y f = f (Y f)$, allowing
  general recursive definitions to be expressed directly as lambda terms.
] <ch07-ex-omega>

A subtle term such as $(lambda x. y) omega$ illustrates the difference between
normalization and strong normalization: reducing the outer redex yields $y$ in
one step (so the term is normalizing), whereas repeatedly reducing $omega$
inside the argument diverges (so it is not strongly normalizing). When a term
*does* reach a normal form along two different paths, confluence guarantees
that both paths arrive at the exact same normal form.

#definition("Confluence")[
  A binary relation $->$ on terms is _confluent_, or has the _Church--Rosser
  property_, if
  $ forall t,u,v,
    ((t ->^* u and t ->^* v) ==> exists w, (u ->^* w and v ->^* w)). $
  It is _locally confluent_ if
  $ forall t,u,v,
    ((t -> u and t -> v) ==> exists w, (u ->^* w and v ->^* w)). $
] <ch07-def-confluence>

Confluence makes evaluation deterministic in final value despite
non-deterministic redex selection: whenever a term has a normal form, every
terminating reduction sequence reaches the same one.

#theorem("Church\u{2013}Rosser")[
  $beta$-reduction on untyped lambda terms is confluent.
] <ch07-thm-church-rosser>

#proof-sketch[
  One cannot prove confluence by a single-step diamond check on $->_beta$,
  because contracting one redex inside a term can duplicate an argument
  containing another redex. Instead, introduce _parallel reduction_
  $arrow.r.double$, which contracts any collection of disjoint redexes
  simultaneously. Three steps yield confluence: (i) $->_beta subset.eq arrow.r.double subset.eq ->_beta^*$,
  so their reflexive-transitive closures coincide; (ii) $arrow.r.double$ is
  preserved by substitution; and (iii) $arrow.r.double$ satisfies the one-step
  diamond property, proved by induction on $t arrow.r.double u$. Tiling diamonds
  across multi-step sequences then yields confluence of $->_beta$. What is
  omitted is the routine structural induction checking the substitution lemma
  and diamond cases for $arrow.r.double$; see MLC #("\u{00A7}")13.3 for the analogous
  typed argument and references to the untyped proof.
]

#corollary("Uniqueness of normal forms")[
  If a term has a normal form, it is unique up to $alpha$-equivalence.
] <ch07-cor-normal-unique-untyped>

#proof[
  Suppose $t ->^* u$ and $t ->^* v$ with $u$ and $v$ normal. Confluence gives
  $w$ with $u ->^* w$ and $v ->^* w$. Since $u$ is normal and $u ->^* w$, we
  must have $u = w$: a normal term admits no reduction step, so a reduction
  sequence starting at it has length zero. Symmetrically $v = w$, hence
  $u = v$.
]

=== Encoding data

Although the untyped calculus has no primitive data types, booleans, numerals,
and pairs can be represented by their elimination behavior---each value is a
function that dispatches on its observers.

#definition("Church encodings")[
  Define
  $
    op("tt") &= lambda t. lambda f. t, quad
    op("ff") = lambda t. lambda f. f, \
    op("and") &= lambda p. lambda q. p q op("ff"), quad
    op("not") = lambda p. p op("ff") op("tt"), \
    c_n &= lambda f. lambda x. underbrace(f (f (dots (f) x)), n "times"), \
    op("plus") &= lambda m. lambda n. lambda f. lambda x. m f (n f x), \
    op("pair") &= lambda x. lambda y. lambda f. f x y, quad
    op("fst") = lambda p. p op("tt"), quad
    op("snd") = lambda p. p op("ff").
  $
  Here $c_0 = lambda f. lambda x. x$ and $c_1 = lambda f. lambda x. f x$; the
  numeral $c_n$ is the operation that iterates its first argument $n$ times.
] <ch07-def-encodings>

#example("Worked reductions")[
  Conjunction of truth and falsity computes to falsity:
  $
    op("and") op("tt") op("ff")
    &->_beta (lambda q. op("tt") q op("ff")) op("ff")
    ->_beta op("tt") op("ff") op("ff") \
    &->_beta (lambda f. op("ff")) op("ff")
    ->_beta op("ff")
  $
  Addition of one and one computes to two:
  $
    op("plus") c_1 c_1
    &->_beta lambda f. lambda x. c_1 f (c_1 f x)
    ->_beta lambda f. lambda x. f (f x) = c_2
  $
  The first projection of a pair recovers its first component:
  $
    op("fst") (op("pair") a b)
    ->_beta (op("pair") a b) op("tt")
    ->_beta op("tt") a b
    ->_beta (lambda f. a) b
    ->_beta a
  $
] <ch07-ex-encodings>

#theorem("Lambda-definable functions are partial computable")[
  A partial function $f : NN arrow.r NN$ is _lambda-definable_ if there is a
  closed term $M$ such that
  $ forall n,m in NN, (f(n) = m <=> M c_n ->_beta^* c_m). $
  The lambda-definable partial functions are exactly the partial computable
  functions.
] <ch07-thm-lambda-computable>

#proof-sketch[
  Confluence and the distinct normal forms $c_m$ make any output numeral unique.
  To compute a lambda-definable function, dovetail all finite $beta$-reduction
  sequences from $M c_n$ and output $m$ when one reaches $c_m$. Conversely, Church
  numerals represent zero, successor and projections; composition is application,
  iteration represents primitive recursion, and the fixed-point combinator $Y$
  implements unbounded search. Induction on the partial-recursive construction
  of @ch05-def-partial-computable therefore gives a lambda term for every partial
  computable function. What is omitted is the detailed predecessor/search
  coding via pairs; see MLC #("\u{00A7}")11.7 for the full simulation.
]

These encodings satisfy their defining equations up to $beta$-equivalence,
which is how MLC #("\u{00A7}")11.7 proves that lambda-definable functions coincide with
partial computable functions. Because every value is an untyped function, no
syntactic barrier separates booleans from numerals (for example, $op("ff")$
and $c_0$ are $alpha$-equivalent), and the choice of encoding is non-unique.

== The simply typed lambda calculus <ch07-sec-stlc>

Unrestricted self-application gives the untyped calculus fixed-point
combinators and non-terminating terms, making it inconsistent as a logic.
Disciplining application with simple types eliminates self-application.

#definition("Simple types and contexts")[
  Fix a set of _base types_ $b$. The _simple types_ over $b$ are generated by
  $ A := b | A -> A $
  (with $->$ associating to the right, so $A -> B -> C$ abbreviates
  $A -> (B -> C)$). A _context_ $Gamma$ is a finite set of assignments
  $x : A$ of distinct variables to types; we write $Gamma, x : A$ for the
  context obtained by adding $x : A$ (renaming if $x$ is already declared), and
  $Gamma (x) = A$ when $x : A$ belongs to $Gamma$. The _domain_ of $Gamma$ is
  the set of variables it declares.
] <ch07-def-simple-types>

#example("A context and an arrow type")[
  Over base types $A$ and $B$, the expression $(A -> B) -> A -> B$ is a
  simple type standing for $(A -> B) -> (A -> B)$. Under the context
  $Gamma = {f : A -> B, x : A}$, we have $Gamma(f) = A -> B$ and $Gamma(x) = A$,
  so $f$ expects an input of type $A$ and produces an output of type $B$.
] <ch07-ex-simple-types>

#definition("The typing judgment")[
  The judgment $Gamma tack.r t : A$ is defined inductively by the rules
  $ (Gamma (x) = A) / (Gamma tack.r x : A) quad ("var") $
  $ (Gamma, x : A tack.r t : B) / (Gamma tack.r lambda x. t : A -> B) quad ("imp intro") $
  $ (Gamma tack.r s : A -> B quad Gamma tack.r t : A) / (Gamma tack.r s t : B) quad ("imp elim") $
  A term $t$ is _typable at_ $A$ in $Gamma$ when $Gamma tack.r t : A$ is
  derivable, and _typable_ if it is typable at some type in some context.
] <ch07-def-typing>

These three rules are the implication rules of Part I #part-ref(<co8>, [Chapter 8]) annotated with proof
terms and contexts (@ch07-sec-ch). The variable rule fixes a single type per
variable in $Gamma$, and (imp elim) requires the argument type to match the
function's domain exactly, blocking self-application.

#example("Typing derivations")[
  In any context, $lambda x. x : A -> A$, since $x : A tack.r x : A$ and one
  application of (imp intro) gives $tack.r lambda x. x : A -> A$. More
  interestingly, $lambda f. lambda x. f (f x) : (A -> A) -> A -> A$: from
  $f : A -> A$ and $x : A$ we deduce $f x : A$ twice, then abstract. And
  $lambda x. x x$ is typable at no type: if $Gamma tack.r lambda x. x x : C$
  then the (imp intro) rule would require $Gamma, x : A tack.r x x : B$ with
  $C = A -> B$, and the (imp elim) rule would require $x$ to have both type
  $A -> B$ and type $A$, that is $A = A -> B$, which
  @ch07-prop-no-self-type shows to be impossible.
] <ch07-ex-derivations>

The untypability of $lambda x. x x$ in @ch07-ex-derivations reflects that
simple types restrict terms to a total fragment. To establish that
evaluation never destroys typing (subject reduction) and never gets stuck
(progress), we first show that substitution respects typing.

#lemma("Substitution")[
  If $Gamma, x : A tack.r t : B$ and $Gamma tack.r s : A$, then
  $ Gamma tack.r t [s / x] : B. $
] <ch07-lem-substitution>

*Proof strategy.* Induct on the typing derivation of $Gamma, x : A tack.r t : B$.
At the variable rule, either $t = x$ (replaced by $s : A$) or $t = y != x$
(already in $Gamma$). At abstraction $lambda y. u$, $alpha$-rename $y$ fresh
for $s$ and weaken $Gamma tack.r s : A$ to $Gamma, y : C tack.r s : A$
(extending Part I's weakening lemma, #part-ref(<ch03-prop-weakening-nd>, [Chapter 8]), to typed terms)
before applying the induction hypothesis.

#proof[
  First note by a straightforward structural induction on derivations that
  weakening holds: if $Gamma tack.r r : T$ and $Gamma subset.eq Delta$, then
  $Delta tack.r r : T$. Now induct on the derivation of $Gamma, x : A tack.r t : B$.
  - *(var):* If $t = x$, then $(Gamma, x : A)(x) = A$ forces $B = A$ and
    $t [s / x] = s$, so $Gamma tack.r s : A$ is the second hypothesis. If
    $t = y != x$, then $y : B$ lies in $Gamma$ and $t [s / x] = y$, so
    $Gamma tack.r y : B$ by (var).
  - *(imp elim):* Write $t = t_1 t_2$, with $Gamma, x : A tack.r t_1 : C -> B$
    and $Gamma, x : A tack.r t_2 : C$. By the induction hypothesis,
    $Gamma tack.r t_1 [s / x] : C -> B$ and $Gamma tack.r t_2 [s / x] : C$,
    so (imp elim) gives $Gamma tack.r (t_1 t_2) [s / x] : B$.
  - *(imp intro):* Write $t = lambda y. u$ with $B = C -> D$ and
    $Gamma, x : A, y : C tack.r u : D$. By $alpha$-equivalence, assume
    $y != x$ and $y in.not "fv"(s)$. Weakening $Gamma tack.r s : A$ gives
    $Gamma, y : C tack.r s : A$. Applying the induction hypothesis to
    $(Gamma, y : C), x : A tack.r u : D$ gives
    $Gamma, y : C tack.r u [s / x] : D$, and (imp intro) yields
    $Gamma tack.r lambda y. u [s / x] : C -> D$. Since $y != x$ and
    $y in.not "fv"(s)$, $(lambda y. u)[s / x] = lambda y. u [s / x]$.
]

#theorem("Subject reduction")[
  If $Gamma tack.r t : A$ and $t ->_beta t'$, then $Gamma tack.r t' : A$.
] <ch07-thm-subject-reduction>

#proof[
  Induct on the definition of $t ->_beta t'$. If $t = (lambda x. u) s$ and
  $t' = u [s / x]$ is a top-level redex, inverting (imp elim) on
  $Gamma tack.r (lambda x. u) s : A$ gives $Gamma tack.r lambda x. u : C -> A$
  and $Gamma tack.r s : C$ for some type $C$, and inverting (imp intro) on
  the function gives $Gamma, x : C tack.r u : A$. Applying
  @ch07-lem-substitution yields $Gamma tack.r u [s / x] : A$.

  For the congruence rules: if $t = t_1 t_2 ->_beta t'_1 t_2$ with
  $t_1 ->_beta t'_1$, inverting (imp elim) gives $Gamma tack.r t_1 : C -> A$
  and $Gamma tack.r t_2 : C$, the induction hypothesis gives
  $Gamma tack.r t'_1 : C -> A$, and (imp elim) gives $Gamma tack.r t'_1 t_2 : A$.
  The cases $t_1 t_2 ->_beta t_1 t'_2$ and $lambda x. u ->_beta lambda x. u'$
  follow symmetrically by inversion, the induction hypothesis, and the same
  typing rule.
]

#example("Subject reduction preserves types step by step")[
  In the context $Gamma = {a : A}$, take the term
  $t = ((lambda f. lambda x. f (f x)) (lambda y. y)) a$, which has type $A$
  via @ch07-ex-derivations and (imp elim). Contracting the inner redex
  reduces $t$ to $(lambda x. (lambda y. y) ((lambda y. y) x)) a$, which still
  has type $A$; contracting further yields $(lambda y. y) ((lambda y. y) a) : A$,
  then $(lambda y. y) a : A$, and finally $a : A$. At every stage the type $A$
  remains invariant.
] <ch07-ex-subject-reduction>

#theorem("Progress for the simply typed lambda calculus")[
  For a closed term $t$ and type $A$, progress says
  $ (emptyset tack.r t : A) ==>
    ((exists x,u, t = lambda x. u) or exists t', t ->_beta t'). $
] <ch07-thm-progress>

#proof[
  Induct on the typing derivation of $emptyset tack.r t : A$. The (var) rule
  cannot apply in the empty context $emptyset$. If the last rule is
  (imp intro), then $t = lambda x. u$ is already an abstraction. If the last
  rule is (imp elim), write $t = s u$ with $emptyset tack.r s : B -> A$ and
  $emptyset tack.r u : B$. By the induction hypothesis on $s$, either
  $s ->_beta s'$ (so $s u ->_beta s' u$), or $s = lambda x. r$ is an
  abstraction, in which case $(lambda x. r) u ->_beta r [u / x]$.
]

#corollary("Type safety for closed terms")[
  For any reduct $u$ of such a $t$, subject reduction gives
  $ (emptyset tack.r t : A and t ->_beta^* u) ==> emptyset tack.r u : A. $
  By progress, $u$ is an abstraction or has a one-step $beta$-reduct. Thus a
  closed, well-typed term cannot get stuck.
] <ch07-cor-type-safety>

Even better than not getting stuck: every well-typed term can be reduced to
a normal form in finitely many steps! Unlike the untyped calculus---where
$omega$ loops forever---simple types force termination because every
redex has a finite function type $A -> B$, and contracting an innermost
redex of maximum type size creates only strictly smaller types.

#theorem("Weak normalization for simple types")[
  Every typable term $t$ in the simply typed lambda calculus has a
  $beta$-normal form.
] <ch07-thm-weak-normalization>

*Proof strategy.* Define the size of a type by $|b| = 1$ and
$|A -> B| = |A| + |B| + 1$. Given a typing derivation $cal(D)$ of
$Gamma tack.r t : C$, measure $cal(D)$ by $(d, c)$ where $d$ is the maximum
type size $|A -> B|$ among all $beta$-redexes in $t$ ($0$ if $t$ is normal)
and $c$ is the count of redexes of degree $d$. Always contract a redex $R$
of degree $d$ whose own body and argument contain no redex of degree $d$:
any newly created redex has degree $|A| < d$ or $|B| < d$, dropping $(d, c)$
lexicographically.

#proof[
  Define $|b| = 1$ and $|A -> B| = |A| + |B| + 1$. Fix a typing derivation
  $cal(D)$ of $Gamma tack.r t : C$. Each $beta$-redex occurrence
  $R = (lambda x. u) s$ inside $t$ receives a unique abstraction type
  $A -> B$ in $cal(D)$ (with $s : A$ and $u : B$); call $|A -> B|$ the
  _degree_ of $R$ in $cal(D)$. Let $d(cal(D))$ be the maximum degree of any
  $beta$-redex in $t$ ($0$ if $t$ is normal), and let $c(cal(D))$ be the
  number of redex occurrences in $t$ of degree $d(cal(D))$.

  We show that if $d(cal(D)) > 0$, there is a one-step reduction $t ->_beta t'$
  whose induced derivation $cal(D)'$ from @ch07-thm-subject-reduction satisfies
  $d(cal(D)') < d(cal(D))$, or $d(cal(D)') = d(cal(D))$ and
  $c(cal(D)') < c(cal(D))$. Choose a redex occurrence $R = (lambda x. u) s$
  of degree $d = d(cal(D))$ with minimal syntactic term size among all redexes
  of degree $d$ in $t$; then neither $u$ nor $s$ contains a redex of degree
  $>= d$. Contract $R$ to $u [s / x]$, obtaining $t'$ and derivation
  $cal(D)'$ (built by replacing $R$'s subderivation with @ch07-lem-substitution).

  Inspect all redexes in $t'$:
  - Any redex outside the replaced occurrence of $R$---including any enclosing
    redex whose body or argument contained $R$---keeps the same abstraction
    subderivation and degree; $R$ itself was eliminated.
  - Any redex inside a substituted copy of $s$ had degree $< d$ by minimality
    of $R$.
  - Any redex formed inside $u [s / x]$ either came from a redex already in
    $u$ (degree $< d$), or came from $x w$ inside $u$ when $s$ is an
    abstraction (so its abstraction type is $A$, with $|A| < |A -> B| = d$),
    or formed at the boundary $u [s / x] v$ when $R$ was the left child of an
    application and $u [s / x]$ is an abstraction (whose type is $B$, with
    $|B| < |A -> B| = d$).

  Hence $R$ disappears, no redex of degree $>= d$ is added or duplicated, and
  either $d(cal(D)') < d$ or ($d(cal(D)') = d$ and $c(cal(D)') = c(cal(D)) - 1$).
  By lexicographic induction on $(d(cal(D)), c(cal(D))) in NN times NN$,
  iterating this reduction reaches a $beta$-normal form in finitely many
  steps.
]

#reference-note[Every typable term in the simply typed lambda calculus is in
fact *strongly normalizing*---no infinite reduction sequence exists in any
order---proved by Tait's reducibility method (MLC #("\u{00A7}")13.2--13.3, Theorem 13.2.3).
@ch07-thm-weak-normalization already suffices for syntactic consistency
(@ch07-cor-consistency) below.]

@ch07-thm-subject-reduction guarantees type preservation during evaluation;
simple types also block the self-application behind @ch07-ex-omega because no
finite type can equal an arrow type whose domain is itself:

#proposition("No type is its own function type")[
  For all simple types $A$ and $B$, $A != A -> B$.
] <ch07-prop-no-self-type>

#proof[
  Define type size by $|b| = 1$ and $|X -> Y| = |X| + |Y| + 1$. Then
  $|A -> B| = |A| + |B| + 1 > |A|$, so $A$ and $A -> B$ have different sizes
  and cannot be equal.
]

#corollary("Omega is untypable")[
  The term $omega = (lambda x. x x) (lambda x. x x)$ of @ch07-ex-omega is not
  typable.
] <ch07-cor-omega-untypable>

#proof[
  Suppose $Gamma tack.r omega : C$. Inverting (imp elim) requires
  $Gamma tack.r lambda x. x x : A -> C$ for some type $A$, and inverting
  (imp intro) gives $Gamma, x : A tack.r x x : C$. Inverting (imp elim) on
  $x x$ requires $x$ to have both type $B -> C$ and type $B$ for some $B$, so
  $A = B -> C$ and $A = B$, yielding $B = B -> C$ and contradicting
  @ch07-prop-no-self-type.
]

== The Curry--Howard correspondence <ch07-sec-ch>

#recall("Implicational natural deduction")[
  In Part I #part-ref(<co8>, [Chapter 8]) (#part-ref(<ch03-def-nd>, [natural deduction]), #part-ref(<ch03-def-discharge>, [discharge and scope])),
  intuitionistic natural deduction for implication derives $Gamma tack.r phi$
  from assumption leaves $phi in Gamma$, implication introduction $-> I$
  (discharging assumptions $phi$ to infer $phi -> psi$), and modus ponens
  $-> E$ (inferring $psi$ from $phi -> psi$ and $phi$).
]

The implication rules of natural deduction (Part I #part-ref(<co8>, [Chapter 8])) and the typing rules of the
simply typed lambda calculus (@ch07-def-typing) have identical inductive
structure, yielding a bijection between derivations and typing trees.

#theorem("Propositions as types, implicational fragment")[
  Let $phi^*$ be the simple type obtained from a formula $phi$ of
  implicational propositional logic by replacing each atom by a base type and
  each implication by the function type, $(phi -> psi)^* = phi^* -> psi^*$;
  and let $Gamma^*$ assign to each assumption $phi in Gamma$ a distinct
  variable of type $phi^*$. Then
  $
    (Gamma tack.r phi "in intuitionistic ND")
    quad <=> quad exists t, (Gamma^* tack.r t : phi^*),
  $
  meaning $Gamma tack.r phi$ is derivable in intuitionistic natural deduction
  for implication if and only if $phi^*$ is inhabited in context $Gamma^*$ in
  the simply typed lambda calculus.
] <ch07-thm-props-as-types>

*Proof strategy.* Proceed by induction in each direction because the three
natural-deduction rules (assumption, $-> I$, $-> E$) match the three typing
rules `(var)`, `(imp intro)`, and `(imp elim)` constructor for constructor.

#proof[
  From left to right, induction on the derivation of $Gamma tack.r phi$. An
  assumption $phi in Gamma$ is read as the variable assigned to it. An
  application of (imp intro) that discharges an assumption $phi$ and concludes
  $phi -> psi$ is read as $lambda x. t$, where $x$ is the variable assigned to
  the discharged assumption and $t$ is the term read off from the
  subderivation; its type is $phi^* -> psi^* = (phi -> psi)^*$ by the
  (imp intro) typing rule. An application of modus ponens concluding $psi$ from
  $phi -> psi$ and $phi$ is read as the application of the term for
  $phi -> psi$ to the term for $phi$, typed by (imp elim).

  From right to left, induction on the typing derivation. The variable rule
  corresponds to an assumption, the (imp intro) rule to implication
  introduction, discharging the assumption corresponding to the bound
  variable, and the (imp elim) rule to modus ponens.
]

Extending @ch07-thm-props-as-types beyond implication matches each logical
connective and quantifier to a type former whose introduction and elimination
rules are term constructors and destructors:

#block(width: 100%)[
  *The propositions-as-types dictionary.* Each row matches a logical rule to a
  type former and its term constructors; the left column is logic, the right
  three columns are Lean.
  #v(0.4em)
  #set text(size: 9.5pt)
  #table(
    columns: (1.15fr, 1.75fr, 1.75fr, 1.55fr),
    inset: 5pt,
    align: (left, left, left, left),
    table.header(
      [*Connective*], [*Lean type*], [*Introduction*], [*Elimination*],
    ),
    [implication], [`P -> Q`], [`fun h : P => t`], [`f a`],
    [conjunction], [`P /\ Q`], [`<hp, hq>`], [`h.1`, `h.2`],
    [disjunction], [`P \/ Q`], [`Or.inl hp`, `Or.inr hq`],
      [`Or.elim h (fun hp => ...) (fun hq => ...)`],
    [truth], [`True`], [`True.intro`], [---],
    [falsity], [`False`], [---], [`False.elim h`],
    [universal], [`(x : A) -> P x`], [`fun x => t`], [`h a`],
    [existential], [`exists  x, P x`], [`<a, h>`],
      [`h.1`, `h.2`; `Exists.elim h ...`],
  )
]

The quantifier rows go beyond simple types and require the dependent type
formers of @ch07-sec-dependent: universal quantification maps to a dependent
function type whose codomain $P x$ depends on the argument $x$, and
existential quantification maps to a dependent pair whose second component has
type $P a$ depending on the witness $a$. In Lean, `Exists P` (`exists  x, P x`)
lives in `Prop` (eliminated via `Exists.elim`), whereas `Sigma P` (`Sigma x, P x`)
lives in `Type` and carries computational data.

#key-idea[
  A proposition is a type; a proof of it is a term of that type; a formula is
  provable exactly when the corresponding type is inhabited. Under this
  reading, proof normalization is program evaluation: a proof containing a
  detour --- an introduction immediately followed by the matching elimination ---
  corresponds to a redex, and reducing it simplifies the proof.
]

Combining normalization with subject reduction yields a syntactic consistency
proof for the implicational fragment:

#corollary("Consistency of the constructive fragment")[
  In the fragment with arrow types alone there is no closed term of type $bot$,
  where $bot$ is a type with no introduction rule and no elimination rule:
  $
    not exists t, (emptyset tack.r t : bot).
  $
  Consequently the corresponding implicational logic does not prove falsity,
  and no formula and its negation are both provable.
] <ch07-cor-consistency>

*Proof strategy.* Reduce any putative closed inhabitant of $bot$ to a normal
form via @ch07-thm-weak-normalization, preserve its type $bot$ via
@ch07-thm-subject-reduction, and examine the head of that normal closed term
to see that neither a variable, an abstraction, nor an application can have
type $bot$.

#proof[
  Suppose $t$ is a closed term of type $bot$ and, by
  @ch07-thm-weak-normalization, choose a normal $t'$ with $t ->_beta^* t'$;
  subject reduction (@ch07-thm-subject-reduction) gives $tack.r t' : bot$. A
  normal closed term is a variable, an abstraction, or an application of normal
  terms. It is not a variable, since it is closed; it is not an abstraction,
  whose type would be a function type and not $bot$; and if it is an application,
  descending repeatedly to the function position writes $t' = u_0 v_1 dots v_k$
  ($k >= 1$) for a head term $u_0$ that is not an application. Since $t'$ is
  closed and no binders are crossed along the application spine, $u_0$ cannot be
  a variable; and $u_0$ cannot be an abstraction, since $u_0 v_1$ would then be
  a $beta$-redex inside $t'$, contradicting normality. This is a contradiction, so
  no such term exists.
  The last claim follows because a proof of $phi$ and a proof of
  $phi -> bot$ would compose to a proof of $bot$.
]

The dictionary above captures *intuitionistic* natural deduction; classical
tautologies such as Peirce's law $((P -> Q) -> P) -> P$ have no closed
inhabitant in the pure typed calculus (@ch07-sec-classical). Inhabiting
Peirce's law computationally requires adding a control operator such as
`call/cc : ((P -> Q) -> P) -> P` that saves and restores continuations (Griffin's
theorem).

== Dependent types <ch07-sec-dependent>

Simple types cannot express some of the most basic mathematical statements.
"The set of vectors of length $n$" is not a single type but a family of types
indexed by $n$; "for every $n$ there is a set of size $n$" quantifies over a
type, not over the elements of a fixed type. Dependent type theory adds the two
type formers needed for such statements: the dependent function type and the
dependent pair type.

#definition("Dependent function type")[
  Let $Gamma tack.r A : op("Type")_i$ and
  $Gamma, x : A tack.r B : op("Type")_j$. The _dependent function type_
  $Pi x : A, B$ is a type in $op("Type")_(max(i,j))$. Its rules are
  $
    (Gamma, x : A tack.r t : B) / (Gamma tack.r lambda x. t : Pi x : A, B)
    quad (Pi "intro")
  $
  $
    (Gamma tack.r f : Pi x : A, B quad Gamma tack.r a : A) /
    (Gamma tack.r f a : B [a / x]) quad (Pi "elim")
  $
  When $B$ does not depend on $x$, $Pi x : A, B$ is the ordinary function type
  $A -> B$.
] <ch07-def-pi>

#example("A polymorphic identity via dependent functions")[
  Because the output type $B$ may mention the input variable $x$, a single term
  can take a type $alpha : op("Type")_0$ as input and return the identity
  function on $alpha$:
  $ op("id") := lambda alpha. lambda x. x : Pi alpha : op("Type")_0, (alpha -> alpha). $
  Applying $op("id")$ to $NN$ specializes its return type by substitution to
  $NN -> NN$, so $op("id") NN 3$ evaluates to $3 : NN$.
] <ch07-ex-pi-poly>

#definition("Dependent pair type")[
  With $A$ and $B$ as above, the _dependent pair type_ $Sigma x : A, B$ is a
  type in $op("Type")_(max(i,j))$, with rules
  $
    (Gamma tack.r a : A quad Gamma tack.r b : B [a / x]) /
    (Gamma tack.r lr(chevron.l  a, b  chevron.r) : Sigma x : A, B) quad (Sigma "intro")
  $
  $
    (Gamma tack.r p : Sigma x : A, B) / (Gamma tack.r p.1 : A)
    quad (Sigma "elim left")
  $
  $
    (Gamma tack.r p : Sigma x : A, B) /
    (Gamma tack.r p.2 : B [p.1 / x]) quad (Sigma "elim right")
  $
  The second projection has a dependent type: the type of $p.2$ mentions
  $p.1$, and this is precisely what makes the pair *dependent*.
] <ch07-def-sigma>

#example("Vectors and finite sets")[
  The family $op("Fin") : NN -> op("Type")$ assigns to $n$ a type with exactly
  $n$ elements, $op("Fin") n = {0, dots, n - 1}$. It is a genuine type family:
  the type depends on the value of the index, and one cannot ask whether
  $op("Fin") 2$ and $op("Fin") 3$ are equal without first fixing the index. A
  dependent function of type $Pi n : NN, op("Fin") (n + 1)$ returns an element
  of $op("Fin") (n + 1)$ for each $n$, for example the one returning $0$. A
  dependent pair of type $Sigma n : NN, op("Fin") n$ is a number together with
  an element of that number's type; a dependent pair of type
  $Sigma n : NN, (op("Fin") n -> op("Bool"))$ is a length together with a vector of
  that length. Writing $X tilde.eq op("Fin") n$ for the type of bijections
  between $X$ and $op("Fin") n$, the statement "for every $n$ there is a set of
  size $n$" is the dependent function type
  $ Pi n : NN, Sigma X : op("Type"), (X tilde.eq op("Fin") n), $
  while "there is a family of sets, one of each size" is the dependent pair
  type
  $ Sigma f : (NN -> op("Type")), Pi n : NN, (f n tilde.eq op("Fin") n), $
  witnessed by the type family $n |-> op("Fin") n$. Notice how changing the
  quantifier order matches moving from $Pi Sigma$ to $Sigma Pi$.
] <ch07-ex-dependent>

The Lean snippet below formalizes the typed calculus of @ch07-sec-stlc and
checks concrete inhabitants from the propositions-as-types dictionary. Notice
how Lean's `HasType` inductive predicate encodes the three typing rules of
@ch07-def-typing directly, `hasType_id` and `hasType_comp` inhabit $A -> A$
and transitivity of implication, and the inversion lemmas unpack `HasType` by
pattern matching (`cases h`).

#lean-source("/lean/LogicAndComputation/LambdaCalculus.lean", "ch07-curry-howard")
#lean-snippet("/lean/LogicAndComputation/LambdaCalculus.lean", "ch07-curry-howard")

== Classical and constructive reasoning <ch07-sec-classical>

The constructive reading of the connectives is forced by the term calculus: a
proof of $P or Q$ is either a proof of $P$ or a proof of $Q$, since the
introduction rules are the only way to build a term of a sum type. Excluded
middle, $P or not P$, is not a theorem of this calculus, and it cannot be added
as a term of the empty context without changing the meaning of the connectives.

#definition("Excluded middle as an axiom")[
  _Excluded middle_ is the schema assigning to each proposition $P$ a term of
  type $P or not P$. In a dependent type theory it is added as a constant
  #raw("em : (P : Prop) \u{2192} P \u{2228} \u{00AC}P") or as an axiom of the same type. Lean
  provides it as `Classical.em` and exposes classical reasoning through the
  `Classical` namespace; propositional extensionality (`propext`), the axiom of
  choice and function extensionality are the other classical principles in
  common use.
] <ch07-def-em>

Adding excluded middle is conservative over intuitionistic logic for *negative*
formulas: the G#("\u{00F6}")del--Gentzen double-negation translation converts any classical
derivation into an intuitionistic derivation of its translated formula.

#theorem("Double-negation translation")[
  Define the G#("\u{00F6}")del--Gentzen translation $phi^N$ by recursion on $phi$ (for
  atoms $P$):
  $
    P^N &= not not P, quad
    bot^N = bot, \
    (phi and psi)^N &= phi^N and psi^N, quad
    (phi -> psi)^N = phi^N -> psi^N, \
    (phi or psi)^N &= not not (phi^N or psi^N), \
    (forall x, phi)^N &= forall x, phi^N, quad
    (exists x, phi)^N = not not (exists x, phi^N).
  $
  Then every classical derivation yields an intuitionistic derivation of the
  translated statement:
  $
    Gamma tack.r_c phi quad ==> quad Gamma^N tack.r_i phi^N,
  $
  where $Gamma^N = {psi^N | psi in Gamma}$; in particular, if $tack.r_c phi$
  then $tack.r_i phi^N$.
] <ch07-thm-double-negation>

*Proof strategy.* First verify by induction on $phi$ that $tack.r_i not not phi^N -> phi^N$
(double negation stability holds for every translated formula). Then induct on
the classical natural-deduction derivation of Part I #part-ref(<co8>, [Chapter 8]):
intuitionistic rules translate directly---with $or$ and $exists$ elimination
using stability of the translated conclusion---while the classical rule (DNE)
concluding $phi$ from $not not phi$ reduces to stability $not not phi^N -> phi^N$.

#proof-sketch[
  Every translated formula $phi^N$ is built from $bot$, doubly negated atoms,
  $and$, $->$, and $forall$, together with doubly negated formulas $not not (dots)$
  for $or$ and $exists$. An elementary induction on $phi$ using the
  intuitionistic tautologies
  $
    not not not psi -> not psi, quad
    not not (A and B) <-> (not not A and not not B), quad
    not not (A -> B) -> (A -> not not B)
  $
  (noting that $forall x, phi^N$ inherits stability directly from $phi^N$, and
  $not not (exists x, phi^N)$ inherits it from $not not not psi -> not psi$)
  shows $tack.r_i not not phi^N -> phi^N$.
  Inducting on the classical natural-deduction derivation
  (#part-ref(<ch03-def-nd>, [Part I Chapter 8]) and
  #part-ref(<co8-def-nd-fo>, [first-order rules])), and using
  $(phi [t / x])^N = phi^N [t / x]$: assumptions, $-> I$, $-> E$, $and I$,
  $and E$, $forall I$, $forall E$, and $bot E$ preserve translations directly;
  $or I$ and $exists I$ follow from intuitionistic $or I$ and $exists I$
  together with double-negation introduction $A -> not not A$; $or E$ and
  $exists E$ pass through $not not (A or B)$ and $not not (exists x, phi^N)$
  using stability of the translated conclusion $chi^N$ (keeping the same
  eigenvariable, since $"fv"(A^N) = "fv"(A)$); the equality rules ($= I$ and $= E$) hold
  by double-negation introduction and stability of the target formula; and the
  sole classical rule (DNE) translates to stability $not not phi^N -> phi^N$,
  which already holds intuitionistically. What is omitted is the case-by-case
  verification of $or E$, $exists E$, $= E$, and the $forall$ stability step;
  see MLC #("\u{00A7}")13.8.
]

Returning to our opening question, syntactic lambda terms resolve the divide
between algorithms and proofs. In the untyped calculus, unrestricted
self-application yields $Y$ and captures all partial computable functions,
at the cost of non-termination ($omega$) and logical triviality. Imposing
simple types bans self-application, guarantees weak and strong normalization,
and aligns typed programs bijectively with intuitionistic natural deduction
under Curry--Howard. Dependent types then extend that correspondence to
quantifiers and type families.

#key-idea[Imposing simple types turns syntactic lambda terms into a normalizing
programming language whose typing judgment is literally intuitionistic natural
deduction (@ch07-thm-props-as-types). Extending simple types with $Pi$- and
$Sigma$-types gives the core type theory that Lean's kernel checks directly
in @ch09.]

#remark("Categorical semantics: the Curry\u{2013}Howard\u{2013}Lambek triangle")[
  The simply typed $lambda$-calculus and intuitionistic natural deduction form two vertices of a three-way equivalence completed by Cartesian closed categories (where $beta$- and $eta$-conversion are the adjunction identities of currying and evaluation, and the untyped $Y$-combinator arises directly from Lawvere's fixed-point theorem); see #note-ref(<p3-note-lawvere-lambek>, [Part III Extended Note 3]).
]

== Exercises

#exercise("Reduction to normal form")[
  For each term, either exhibit a normal form together with the reduction
  sequence leading to it, or explain why no normal form exists:
  (a) $(lambda x. x x) (lambda y. y)$;
  (b) $(lambda x. lambda y. y x) (lambda z. z)$;
  (c) $(lambda x. x x) (lambda x. x x)$;
  (d) $(lambda x. lambda y. x) (lambda z. z z)$.
] <ch07-exer-reduce>

#exercise("Capture and renaming")[
  Compute the following substitutions, renaming bound variables where
  necessary and stating the side condition used:
  (a) $(lambda y. x y) [y / x]$;
  (b) $(lambda x. lambda y. x y) [y / x]$;
  (c) $(lambda y. lambda x. y x) [x / y]$;
  (d) $(lambda x. lambda x. x) [y / x]$;
  (e) $(lambda x. lambda y. x) [y / x]$;
  (f) $(x (lambda x. x)) [lambda z. z / x]$.
  In each case state whether naive substitution, which ignores the side
  condition, would give a different term, and explain what the difference
  means for the functions denoted.
] <ch07-exer-subst>

#exercise("Church arithmetic")[
  Using the encodings of @ch07-def-encodings, define multiplication and
  exponentiation on Church numerals, and verify that
  $op("mult") c_2 c_3 ->_beta^* c_6$ and
  $op("exp") c_2 c_2 ->_beta^* c_4$. Define a test for zero and check that it
  returns $op("tt")$ on $c_0$ and $op("ff")$ on $c_1$.
] <ch07-exer-church>

#exercise("Typing derivations")[
  (a) Give a full typing derivation for
  $ lambda f. lambda x. f (f x) : (A -> A) -> A -> A. $
  (b) Give a full typing derivation for the composition combinator
  $ lambda f. lambda g. lambda x. g (f x). $
  (c) Give the type of $lambda x. lambda y. y$ together with a full typing
  derivation.
  (d) Show that $lambda x. x x$ is not typable, explain which typing rule
  fails and why, and explain why that obstruction disappears in the untyped
  calculus.
] <ch07-exer-typing>

#exercise("Propositions as types")[
  Using the dictionary table of @ch07-sec-ch, write terms inhabiting the
  following types, and say which formulas of propositional logic they prove:
  (a)
  $
    (P -> Q -> R) -> (P -> Q) -> P -> R;
  $
  (b) $P and Q -> Q and P$;
  (c) $not (P and not P)$;
  (d) $(forall x : A, P x) -> P a$ for $a : A$.
  Then explain why Peirce's law $((P -> Q) -> P) -> P$ has no proof in the
  intuitionistic calculus even though it is a classical tautology.
] <ch07-exer-curry-howard>

#exercise("Classical reasoning by translation")[
  (a) Give an intuitionistic proof of $not not (P or not P)$.
  (b) Apply the double-negation translation of @ch07-thm-double-negation to
  the formula $P or not P$ and simplify the result.
  (c) Show that if $psi$ is a _negative_ formula --- built from $bot$, negated
  atoms, $and$, $->$ and $forall$ --- then $psi <-> psi^N$ is intuitionistically
  provable, and conclude that a classical proof of a negative formula can be
  converted into a constructive one.
] <ch07-exer-classical>

#exercise("Curry\u{2013}Howard translations")[
  Translate into types the formulas $(P -> Q) -> (Q -> R) -> P -> R$ and
  $P and Q -> Q and P$. Give terms inhabiting the translations and identify,
  for each term constructor used, the natural-deduction rule it corresponds
  to. Then explain why no term inhabits the translation of Peirce's law.
] <lam-exer-ch>
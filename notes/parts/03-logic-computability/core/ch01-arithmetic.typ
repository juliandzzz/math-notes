#import "/notes/common/template.typ": definition, theorem, proposition, lemma, corollary, example, exercise, remark, key-idea, proof, proof-sketch, reference-note, solution, lean-source, prerequisites, recall
#import "/notes/parts/03-logic-computability/lib.typ": reading-guide
#import "/notes/common/lean.typ": lean-snippet
#import "/notes/common/references.typ": part-ref

= Arithmetic, Syntax, and Effective Coding <ch06>

Part I #part-ref(<co8>, [Chapter 8]) established that first-order proof systems derive exactly the consequences that hold in every model, yet compactness (#part-ref(<ch04-thm-compactness>, [Part I's compactness theorem])) already revealed a sharp limit on expressive power: no collection of first-order sentences can rule out nonstandard elements larger than every numeral. Now suppose we ask a more ambitious question. Can a formal theory of arithmetic express facts about *finite strings of symbols*---formulas and derivations themselves---and decide which numerical equations and bounded searches hold?

Answering this forces a trade-off between logical strength and finite axiomatizability. Second-order induction pins down the natural numbers up to isomorphism, but lies outside first-order logic; Peano arithmetic keeps induction only as an infinite schema over first-order formulas. How much induction is actually needed to verify concrete computations and encode syntax---and what breaks if we restrict induction to quantifier-free equations, or discard the induction schema altogether in favor of a finite list of axioms?

#prerequisites[
  - *Formal Part I Core:* Signatures, terms, formulas, structures, and Tarski satisfaction from Part I #part-ref(<co7>, [Chapter 7]) (#part-ref(<ch02-def-structure>, [structures]), #part-ref(<ch02-def-satisfies>, [satisfaction]), #part-ref(<ch02-def-theory>, [semantic theories])); Hilbert and natural-deduction derivations, soundness, completeness, and compactness from Part I #part-ref(<co8>, [Chapter 8]) (#part-ref(<ch04-def-provability>, [provability]), #part-ref(<ch04-thm-completeness-fo>, [completeness]), #part-ref(<ch04-thm-compactness>, [compactness])); and natural-number induction and recursion from Part I #part-ref(<co5>, [Chapter 5]) (#part-ref(<co5-thm-induction>, [induction]), #part-ref(<co5-thm-recursion>, [recursion])).
  - *Informal intuition (for motivation only):* Elementary arithmetic on $NN$ and bounded `for`-loop computation motivate numeral calculation and effective syntax, and are never used as logical justifications inside Core proofs.
]

#reading-guide((
  ("Theories, axiomatizability, effective syntax", [MLC #("\u{00A7}")8.1, #("\u{00A7}")12.2], [LAMR #("\u{00A7}")8.1], [---]),
  ("Primitive recursive arithmetic: language and axioms", [MLC #("\u{00A7}")9.1], [LAMR #("\u{00A7}")13.1--13.2], [---]),
  ("Basic laws and recursion schemas in PRA", [MLC #("\u{00A7}")9.2--9.3], [LAMR #("\u{00A7}")2.1--2.2], [TPIL #("\u{00A7}")8.5]),
  ("Universal axiomatization of PRA; PRA inside intuitionistic arithmetic", [MLC #("\u{00A7}")9.4, #("\u{00A7}")10.4], [---], [---]),
  ("Peano arithmetic, Heyting arithmetic, the induction schema", [MLC #("\u{00A7}")10.1], [LAMR #("\u{00A7}")13.2], [---]),
  ([Robinson arithmetic $Q$ and representability], [MLC #("\u{00A7}")12.1], [---], [---]),
))

== Theories, Models, and Effective Syntax

#recall("Satisfaction versus derivability")[
  In Part I #part-ref(<co7>, [Chapter 7]) and #part-ref(<co8>, [Chapter 8]), $M models A$ asserts that sentence $A$ is true in the structure $M$ (Tarski semantics), while $Gamma tack.r A$ asserts that a finite derivation of $A$ exists from assumptions $Gamma$. Completeness equates $T models A$ with $T tack.r A$ across *all* models of $T$, not in a single fixed structure.
]

In metamathematics, theories are taken to be deductively closed so that
decidability and completeness become properties of the set of theorems, while
axiomatizability measures the complexity of a generating axiom set. Informally,
we call a set of numbers "decidable" when a mechanical yes/no procedure always
terminates on it and "computably enumerable" when a mechanical procedure can
list its elements; @ch05 replaces these informal phrases with exact
mathematical classes.

#definition("Theory, axiomatizability, decidability")[
  A _theory_ in a language $L$ is a set $T$ of $L$-sentences closed under
  derivability; a set $Gamma$ of sentences _axiomatizes_ $T$ if
  $T = {A | Gamma tack.r A}$. The theory $T$ is _computably axiomatized_ if
  some computably enumerable $Gamma$ axiomatizes it, _finitely axiomatized_ if
  some finite $Gamma$ does, _decidable_ if the set of codes of its theorems is
  a decidable set of natural numbers, and _complete_ if every $L$-sentence $A$
  or its negation lies in $T$:
  $
    T "closed under" tack.r &<=> forall A, (T tack.r A ==> A in T), \
    Gamma "axiomatizes" T &<=> T = {A | Gamma tack.r A}, \
    T "computably axiomatized" &<=> exists Gamma "c.e.", (T = {A | Gamma tack.r A}), \
    T "finitely axiomatized" &<=> exists Gamma "finite", (T = {A | Gamma tack.r A}), \
    T "complete" &<=> forall A, (A in T or not A in T),
  $
  where $A$ ranges over $L$-sentences. If $T subset.eq T'$ then $T'$ _extends_
  $T$; if every theorem of $T$ becomes provable in $T'$ after translating
  formulas along a fixed syntactic translation, then $T'$ _interprets_ $T$.
] <ch06-def-theory>

Two distinctions in @ch06-def-theory deserve special care. First, an
*axiomatization* $Gamma$ need not equal $T$: for example, $Gamma$ may be a
handful of algebraic axioms whose deductive closure $T$ is infinite. Second,
decidability and computable axiomatizability are properties of subsets of $NN$
and therefore depend on how formulas are coded as numbers: an arbitrary
non-computable bijection could turn an undecidable theory into a decidable set
of codes.

#remark("The effectiveness convention")[
  Fix once and for all an injective, computable assignment of natural numbers to
  terms, formulas and finite sequences of formulas, with computable inverses on
  their ranges and with the usual syntactic operations --- substitution, negation,
  counting of free variables --- computable, indeed primitive recursive. The
  convention MLC adopts in #("\u{00A7}")12.2, and which we follow, is stronger: the basic
  properties of these operations are provable in primitive recursive arithmetic.
  Without such a convention, "$T$ is decidable" has no content, and the
  representability results of Chapter 3 have no subject matter.
]

#definition("The language of arithmetic")[
  The language $L_A$ has a constant $0$, a unary function symbol $"succ"$, binary
  function symbols $+$ and $dot$, and a binary relation symbol $<=$. Its
  _standard model_ is $NN = (NN, 0, "succ", +, dot, <=)$ with the usual
  operations. For $n in NN$ we write $overline(n)$ for the numeral
  $"succ"(dots "succ"(0))$ with $n$ applications of $"succ"$; more generally, for
  a syntactic object $s$ we write $overline(s)$ for the numeral denoting the code of
  $s$.
] <ch06-def-arith-language>

The notation $overline(dot)$ for the numeral of a code matches MLC's corner-bracket
notation $corner.l.t A corner.r.t$. Notice the sharp syntactic distinction
between a closed term such as $overline(2) + overline(3)$ (which uses the function symbol
$+$ applied to two numerals) and the numeral $overline(5) = "succ"("succ"("succ"("succ"("succ"(0)))))$
  itself: the terms are syntactically different, even though both denote $5$ in
  $NN$. A theory may prove the equality $overline(2) + overline(3) = overline(5)$,
  but that does not make the two expressions identical strings.

#example("Numerals, theories, and truth versus provability")[
  In $L_A$, let $T_0 = {A | emptyset tack.r A}$ be pure first-order logic with
  equality over $L_A$ (no arithmetic axioms). The sentence $overline(2) = overline(2)$ is
  in $T_0$, because equality is reflexive. By contrast, $overline(2) + overline(3) = overline(5)$
  is true in the standard model $NN$, yet lies *outside* $T_0$: without axioms
  constraining $+$, one can interpret $0$ and $"succ"$ as usual on $NN$ while
  interpreting $+$ as constant $0$, falsifying $overline(2) + overline(3) = overline(5)$. Adding
  the defining recursion equations for $+$ brings $overline(2) + overline(3) = overline(5)$
  into the theory.
] <ch06-ex-numerals-theory>

Below, "true" always means true in the standard model $NN$. A theory $T$ in
$L_A$ is _sound_ if $T subset.eq "Th"(NN)$, where $"Th"(NN) = {A | NN models A}$
is the set of all $L_A$-sentences true in $NN$. Soundness implies consistency
(because $NN$ models $T$), but the converse fails: a consistent theory can still
prove sentences false in $NN$ (for instance, adding $exists x, (x != overline(0) and 0 + x != x)$
to a weak arithmetic remains consistent if it holds in some nonstandard model).
The sharper incompleteness theorems in Chapter 3 assume only consistency rather
than soundness, at the cost of needing an extra hypothesis (such as
$omega$-consistency or Rosser's construction) to prevent $T$ from proving the
negation of the G#("\u{00F6}")del sentence.

#key-idea[A theory $T$ is a syntactic set of derivable sentences, whereas $NN$
is a semantic structure. Unprovability in $T$ does not imply falsity in $NN$:
when $T$ is sound and incomplete, a sentence true in $NN$ can still be neither
provable nor refutable in $T$.]

== Primitive Recursive Arithmetic

#recall("Natural-number recursion from Part I")[
  By #part-ref(<co5-thm-recursion>, [Part I Chapter 5's recursion theorem]),
  given a base value $g(vec(x))$ and a step rule $h(n, y, vec(x))$, there is a
  unique function $f$ satisfying $f(0, vec(x)) = g(vec(x))$ and
  $f(n+1, vec(x)) = h(n, f(n, vec(x)), vec(x))$. Functions generated from $0$,
  $"succ"$, and projections by composition and this single-predecessor schema
  are studied systematically as the *primitive recursive* functions in @ch05.
]

Primitive recursive arithmetic (PRA) turns this class of terminating computations
into an axiom system: every primitive recursive definition receives its own
function symbol and defining equations, while induction is restricted to
quantifier-free formulas. It avoids full first-order induction while remaining
strong enough to verify the computations on syntax codes required by
arithmetization.

#definition("Primitive recursive arithmetic")[
  The language of PRA has $0$, $"succ"$, $+$, $dot$, and a function symbol for
  every primitive recursive definition. Its axioms include those definitions
  and the successor axioms $"succ"(x) != 0$ and
  $"succ"(x) = "succ"(y) -> x = y$. The _equational_ presentation uses
  quantifier-free formulas, with free variables read universally. The
  _first-order_ presentation takes first-order logic with equality and the
  universally closed axioms above. Induction is restricted to quantifier-free
  $A(x, vec(z))$: from $A(0, vec(z))$ and the general step
  $forall x, (A(x, vec(z)) -> A("succ"(x), vec(z)))$, infer $A(t, vec(z))$
  for any term $t$. In the quantifier-free presentation, the general step is
  a premise with $x$ arbitrary.
] <ch06-def-pra>

The equational and first-order presentations prove the same equations (MLC #("\u{00A7}")9.5,
Theorem 9.5.1), and the first-order presentation admits a universal
axiomatization (MLC #("\u{00A7}")9.4, Lemma 9.4.2). Notice why PRA stays finitary in
spirit: its induction rule applies only to quantifier-free formulas $A(x)$---that
is, Boolean combinations of equations $s = t$ between computable terms---so it
never reasons inductively over an uncheckable infinite search.

#example("Computing and proving laws in PRA")[
  Introduce the predecessor function by $"pred"(0) = 0$ and
  $"pred"("succ"(x)) = x$, and truncated subtraction by $x minus.dot 0 = x$ and
  $x minus.dot "succ"(y) = "pred"(x minus.dot y)$. Both are primitive recursive
  definitions, so their defining equations are axioms of PRA. Now verify the
  identity $0 + x = x$ inside PRA using quantifier-free induction on
  $A(x) := (0 + x = x)$:
  - *Base case:* $0 + 0 = 0$ is an instance of the defining axiom $x + 0 = x$.
  - *Step:* assuming $0 + x = x$, the defining axiom
    $0 + "succ"(x) = "succ"(0 + x)$ gives $0 + "succ"(x) = "succ"(x)$.
  Quantifier-free induction therefore derives $0 + t = t$ for every term $t$.
  By contrast, if a property were expressed as an unbounded existential
  $exists y, B(x, y)$, PRA's induction rule could not be applied to it directly.
] <ch06-ex-pra-laws>

#proposition("What PRA proves")[
  PRA proves, for every primitive recursive definition, the defining equations of
  the defined function, and it is closed under explicit definition: for every
  term $t(x_0, dots, x_(n-1))$ of the language of PRA there is a function symbol
  $f$ with
  $
    "PRA" tack.r f(x_0, dots, x_(n-1)) = t(x_0, dots, x_(n-1)).
  $
  Moreover PRA proves the usual laws of $+$, $dot$, order and truncated
  subtraction; the existence of quotients and remainders for positive divisors;
  and the elementary facts about primes and greatest common divisors.
] <ch06-prop-pra-laws>

#reference-note[See MLC #("\u{00A7}")9.1, Proposition 9.1.1 for explicit-definition closure;
MLC #("\u{00A7}")9.2, Propositions 9.2.1--9.2.6 for the arithmetic laws; MLC #("\u{00A7}")9.3,
Propositions 9.3.1--9.3.6 for division, remainders and primes. MLC #("\u{00A7}")9.1,
  Proposition 9.1.4 also shows that PRA proves excluded middle for
  quantifier-free formulas, even over intuitionistic logic.]

Single-predecessor recursion lets a step at $n + 1$ consult only the value at
$n$. Syntactic algorithms---such as substituting into a formula or evaluating a
term---must instead combine values at the codes of *proper subformulas*, which
need not equal $n - 1$ even though their numerical codes or tree depths are
strictly smaller. Measure recursion packages that finite descent inside PRA:

#theorem("Recursion along a measure")[
  Let $u(x)$, $m(x)$, and $g(x, s)$ be primitive recursive functions (given as PRA
  terms), where $u(x)$ codes a finite list $chevron.l x_0, dots, x_(k-1) chevron.r$
  of immediate sub-arguments at $x$ (with $x' in u(x)$ denoting list membership), and
  suppose PRA proves the descent condition $forall x' in u(x), (m(x') < m(x))$.
  + *Function definition:* There is a primitive recursive function $f$ (defined
    by bounded iteration along $m$) such that PRA proves the defining equation
    $
      f(x) = g(x, chevron.l f(x_0), dots, f(x_(k-1)) chevron.r),
    $
    where $u(x) = chevron.l chevron.r$ passes the empty list $chevron.l chevron.r$
    (and likewise with extra parameters $z_1, dots, z_r$).
  + *Induction rule:* For any quantifier-free formula $A(x)$---or any bounded
    formula already reduced to a quantifier-free formula in PRA, such as
    $forall x' in u(x), A(x')$---the following is a derived rule of PRA:
    $
      "from " &forall x, forall x' in u(x), (m(x') < m(x)) \
      "and " &forall x, ((forall x' in u(x), A(x')) -> A(x)), quad "infer " A(t),
    $
    for any term $t$.
] <ch06-thm-measure-recursion>

#reference-note[This packages MLC #("\u{00A7}")9.3, Theorem 9.3.8 (measure induction)
together with the corresponding primitive-recursive definition schema; the
companion Theorem 9.3.7 gives the single-predecessor form. Neither requires a
new axiom: because $u$, $m$, and $g$ are all primitive recursive, the recursion is
simulated in PRA by bounding the finite tree of calls reachable in at most $m(x)$
steps, and bounded quantifiers over the finite list $u(x)$ reduce to quantifier-free
equations.]

Restricting $A(x)$ in part (2) to quantifier-free formulas (and bounded formulas
reducible to them) is essential. If $A(x)$ could contain unbounded quantifiers,
taking $m(n) = n$, $u(0) = chevron.l chevron.r$, and $u(n+1) = chevron.l n chevron.r$
would collapse the rule into ordinary induction for arbitrary formulas, which
goes strictly beyond PRA. Here $u(x)$ returns the finite list of immediate
sub-arguments needed at $x$ and $m(x)$ measures their complexity (such as
formula height or code size); since $m(x') < m(x)$ drops by at least $1$ at
each call, every chain of calls terminates in at most $m(x)$ steps.

#example("Closed computations are provable")[
  For every closed term $t$ of the language of PRA there is exactly one $n$ with
  $"PRA" tack.r t = overline(n)$, namely the value of $t$ in the standard model.
  For instance, evaluating $(overline(2) + overline(1)) dot overline(2)$ proceeds inside PRA
  by reducing $overline(2) + overline(1) = overline(3)$ from the addition equations and then
  $overline(3) dot overline(2) = overline(6)$ from the multiplication equations.
  In general, uniqueness is immediate from the axioms of equality and the fact
  that distinct numerals are provably distinct. Existence is an induction on the
  construction of $t$: a numeral proves itself, and if $"PRA" tack.r t_i = overline(n_i)$
  for all arguments of a function symbol $f$ whose defining equations PRA proves,
  then those equations at those arguments yield
  $"PRA" tack.r f(t_1, dots, t_k) = overline(m)$ where $m = f^NN (n_1, dots, n_k)$.
  This is the sense in which PRA "verifies computations": it does not merely
  accept that a computation terminates, it proves the resulting equation.
] <ch06-ex-pra-closed>

== Peano Arithmetic and the Induction Schema

PRA restricts induction to quantifier-free formulas and enriches the language
with infinitely many primitive recursive function symbols. If we stay inside
the small fixed signature $L_A = {0, "succ", +, dot, <=}$ and allow induction
over *all* first-order $L_A$-formulas---including quantified ones---we obtain
Peano arithmetic.

#definition("Peano arithmetic")[
  _Peano arithmetic_ PA is the theory in $L_A$ with classical first-order logic
  and equality whose axioms are the universal closures of
  + $"succ"(x) != 0$ and $"succ"(x) = "succ"(y) -> x = y$;
  + $x + 0 = x$ and $x + "succ"(y) = "succ"(x + y)$;
  + $x dot 0 = 0$ and $x dot "succ"(y) = x dot y + x$;
  + $x <= y <-> exists z, (z + x = y)$;
  together with the _induction schema_: for every formula $A(x, vec(z))$ of
  $L_A$, the universal closure of
  $
    A(0, vec(z)) and (forall x, (A(x, vec(z)) -> A("succ"(x), vec(z)))) \
    &-> forall x, A(x, vec(z)).
  $
  _Heyting arithmetic_ HA is the same theory over intuitionistic logic.
] <ch06-def-pa>

Every axiom group in @ch06-def-pa plays an essential structural role. Without
the two successor axioms in (1), arithmetic collapses onto finite rings: for
example, in $ZZ slash 2 ZZ$ with $0 = [0]_2$ and $"succ"(x) = x + [1]_2$,
axioms (2) and (3) and even the induction schema hold, yet $"succ"(1) = 0$
violates $"succ"(x) != 0$. Moreover, first-order induction is a *schema*---one
axiom per formula $A$ of $L_A$---rather than a single second-order axiom
quantifying over arbitrary subsets of the universe. That countability of
formulas leaves room for elements outside $NN$.

#recall("Compactness and nonstandard models")[
  By #part-ref(<ch04-thm-compactness>, [Part I Chapter 8's compactness theorem]),
  a set of first-order sentences has a model whenever every finite subset of it
  has a model. Inequalities requiring one element to exceed each standard numeral
  are jointly satisfied in $NN$ for each finite selection. They therefore force
  a new model with an element above all the numerals.
]

#example("A nonstandard model")[
  The induction schema does not capture the second-order induction *axiom*, which
  says that every subset of the universe containing $0$ and closed under
  successor is the whole universe. To see the difference, let $c$ be a new
  constant and let $T$ be PA together with the sentences $c != overline(n)$ for
  $n = 0, 1, 2, dots$. Every finite subset of $T$ is satisfiable in $NN$ by
  interpreting $c$ as a large enough numeral, so by compactness (Part I #part-ref(<co8>, [Chapter 8])) $T$ has
  a model $M$. In $M$ the element $c^M$ is not the value of any numeral. Now let
  $S$ be the set of standard elements of $M$, that is, the set of values of the
  numerals. The set $S$ contains $0^M$ and is closed under $"succ"^M$, because
  each numeral is standard, so $S$ is a subset witnessing the failure of the
  second-order induction axiom; but every instance of the first-order schema
  holds in $M$, since $M$ is a model of PA. The schema constrains only those
  subsets of the universe that happen to be definable by a formula of $L_A$, and
  $S$ is not one of them. The induction schema implies *overspill*: if an
  $L_A$-formula $A(x, vec(z))$ holds in $M$ at every standard numeral (for fixed
  parameters $vec(a)$), then it also holds at some nonstandard element. Hence no
  formula can define a set containing every standard element and no nonstandard
  element, so $S$ is not definable in $M$.
] <ch06-ex-nonstandard>

Because $L_A$ has only countably many formulas, the first-order induction
schema constrains only definable subsets of $M$ and cannot exclude nonstandard
elements (MLC #("\u{00A7}")10.1).

#reference-note[MLC #("\u{00A7}")10.1 gives the axioms of PA and HA in the form used above
and observes that a nonstandard model satisfies the schema while failing the
second-order principle. MLC #("\u{00A7}")10.4, Theorem 10.4.6 proves that PA is conservative
over HA for $Pi_2$ sentences, so the classical and intuitionistic theories are
not far apart at this level.]

Lean's type theory resolves the limitation of first-order schemas in a
completely different way: it internalizes induction as a single recursor
generated from the constructors of an inductive type---quantifying over an
arbitrary predicate or type family `P : Nat -> Prop`---rather than as an infinite
list of first-order sentences indexed by formulas. Notice how the snippet
matches the prose: `pow2` is built directly from `Nat.rec` in the sense of
#part-ref(<co5-thm-recursion>, [Part I Chapter 5]), whereas `even_induction`
packages the recursor of the inductive predicate `Even` rather than numeral
induction on $NN$.

#lean-source("/lean/LogicAndComputation/Arithmetic.lean", "ch06-induction")
#lean-snippet("/lean/LogicAndComputation/Arithmetic.lean", "ch06-induction")

Here `even_induction` follows the two constructors generating `Even` (`zero` and
`add_two`), receiving the proof hypothesis `Even n` at the step, while
`pow2` matches the primitive-recursion schema formalized in @ch05.

== Robinson Arithmetic and Its Weakness

PA has an infinite axiom schema, which prevents us from packing all its axioms
into a single first-order sentence---an obstacle when reducing the halting
problem to first-order validity in Chapter 4. Remarkably, representing
computable relations and proving G#("\u{00F6}")del's first incompleteness theorem does not
require PA's induction schema at all; a finitely axiomatized fragment with no
induction suffices.

#definition("Robinson arithmetic Q")[
  _Robinson arithmetic_ Q is the theory in $L_A$ with classical first-order logic
  and equality whose axioms are the universal closures of
  + $"succ"(x) = "succ"(y) -> x = y$;
  + $0 != "succ"(x)$;
  + $x != 0 -> exists y, (x = "succ"(y))$;
  + $x + 0 = x$ and $x + "succ"(y) = "succ"(x + y)$;
  + $x dot 0 = 0$ and $x dot "succ"(y) = x dot y + x$;
  + $x <= y <-> exists z, (z + x = y)$.
] <ch06-def-q>

Q is obtained from PA by deleting the infinite induction schema and adding
axiom 3 (every nonzero element has a predecessor). Deleting the schema makes Q
finitely axiomatized, while axiom 3 retains the $0$-versus-successor case split
needed in @ch06-lem-q-numerals (iv) without restoring induction. If axiom 3
were dropped as well, Q could no longer even rule out nonzero numbers below
$overline(0)$: on $NN union {a_0, a_1, dots}$ with $"succ"(a_k) = a_(k+1)$ and
$0 + a_0 = 0$ (extending $+$ and $dot$ by recursion on the indices in each
copy), axioms 1, 2, 4, 5, and 6 all hold while $a_0 <= overline(0)$ and $a_0 != overline(0)$
are simultaneously true.

With axiom 3 present, Q cannot prove universal arithmetic laws like
$forall x, (0 + x = x)$, yet it still computes every concrete numeral equation
and splits bounded inequalities $x <= overline(n)$ into finite disjunctions.

#lemma("Q computes numerals")[
  For all $m, n in NN$: (i) $Q tack.r overline(m) + overline(n) = overline(m+n)$ and
  $Q tack.r overline(m) dot overline(n) = overline(m dot n)$; (ii) $Q tack.r overline(m) = overline(n)$ if
  $m = n$, and $Q tack.r overline(m) != overline(n)$ if $m != n$; (iii)
  $Q tack.r overline(m) <= overline(n)$ whenever $m <= n$; and (iv)
  $
    Q tack.r x <= overline(n) <-> x = overline(0) or dots or x = overline(n).
  $
] <ch06-lem-q-numerals>

*Proof strategy.* Even though Q contains no internal induction axiom, each part
is a separate theorem schema proved by induction on $m, n in NN$ in the
metalanguage (#part-ref(<co5-thm-induction>, [Part I Chapter 5])). Axioms 4 and 5
step numeral equations upward, axioms 1 and 2 separate distinct numerals, and
axiom 3 peels off successors in (iv) one unit at a time from $n$ down to $0$.

#proof[
  (i) Fix $m in NN$ and induct on $n in NN$ in the metalanguage. For $n = 0$,
  axiom 4 gives $Q tack.r overline(m) + overline(0) = overline(m) = overline(m+0)$. Assuming
  $Q tack.r overline(m) + overline(k) = overline(m+k)$, axiom 4 gives
  $
    overline(m) + overline(k+1) &= overline(m) + "succ"(overline(k)) \
    &= "succ"(overline(m) + overline(k)) \
    &= "succ"(overline(m+k)) = overline(m+k+1),
  $
  completing the step for $+$. For multiplication, $n = 0$ gives
  $Q tack.r overline(m) dot overline(0) = overline(0)$ by axiom 5; assuming
  $Q tack.r overline(m) dot overline(k) = overline(m dot k)$, axiom 5 and the addition claim give
  $
    overline(m) dot overline(k+1) &= overline(m) dot "succ"(overline(k)) \
    &= overline(m) dot overline(k) + overline(m) = overline(m dot k) + overline(m) = overline(m dot (k+1)).
  $

  (ii) If $m = n$, reflexivity of equality gives $Q tack.r overline(m) = overline(n)$.
  For $m != n$, induct on $min(m, n)$ in the metalanguage. If one of $m, n$ is
  $0$ and the other is $k + 1$, then $overline(k+1) = "succ"(overline(k))$, so axiom 2
  gives $Q tack.r overline(m) != overline(n)$. If $m = m' + 1$ and $n = n' + 1$ with
  $m' != n'$, the inductive hypothesis gives $Q tack.r overline(m') != overline(n')$,
  and contraposing axiom 1 yields $Q tack.r "succ"(overline(m')) != "succ"(overline(n'))$,
  i.e. $Q tack.r overline(m) != overline(n)$.

  (iii) If $m <= n$, let $k = n - m in NN$. By (i),
  $Q tack.r overline(k) + overline(m) = overline(k+m) = overline(n)$, so existential introduction
  gives $Q tack.r exists z, (z + overline(m) = overline(n))$, which is
  $Q tack.r overline(m) <= overline(n)$ by axiom 6.

  (iv) Fix $n in NN$. The right-to-left implication follows from (iii) by
  equality substitution and disjunction elimination. We prove the converse by
  metalanguage induction on $n$. For $n = 0$, reason in Q and assume $x <= overline(0)$,
  so $z + x = 0$ for some $z$. If $x != 0$, axiom 3 supplies $y$ with
  $x = "succ"(y)$, whence $z + x = z + "succ"(y) = "succ"(z + y) = 0$ by axiom 4,
  contradicting axiom 2; thus $x = overline(0)$.

  For the step from $n$ to $n+1$, assume $x <= overline(n+1)$, so
  $z + x = overline(n+1) = "succ"(overline(n))$ for some $z$. Split on $x = 0$ versus
  $x != 0$: if $x = 0$ then $x = overline(0)$ holds; if $x != 0$, axiom 3 yields $y$
  with $x = "succ"(y)$. Then $"succ"(z + y) = z + "succ"(y) = "succ"(overline(n))$
  by axiom 4, so axiom 1 gives $z + y = overline(n)$, i.e. $y <= overline(n)$. By the
  inductive hypothesis at $n$, $y = overline(0) or dots or y = overline(n)$, and applying
  $"succ"$ to each disjunct yields $x = overline(1) or dots or x = overline(n+1)$. Hence
  $
    Q tack.r x <= overline(n+1) -> (x = overline(0) or dots or x = overline(n+1)),
  $
  as claimed.
]

#reference-note[MLC #("\u{00A7}")12.1 proves these statements as Lemmas 12.1.1 and 12.1.5.
Part (iv) is a separate theorem of Q for each fixed numeral $overline(n)$: Q cannot
prove the universally quantified statement with $n$ as a variable because it
lacks induction.]

Item (iv) is the workhorse of Chapters 3 and 4: it turns a bounded quantifier
over a numeral into a finite disjunction, which is why Q can decide bounded
claims without having induction. The next model confirms how weak Q remains on
unbounded universal statements.

#example("A model of Q where a trivial law fails")[
  Q does not prove $forall x, (0 + x = x)$. A model refuting it is built as
  follows. Let the universe be the disjoint union $NN union ZZ$ --- a standard copy
  of the natural numbers and a separate copy of the integers. Let $"succ"$ be the
  usual successor on each copy, and let $0$ be the element $0$ of the natural
  copy. Then $"succ"$ is injective, $0$ is not a value of $"succ"$, and every
  nonzero element has a predecessor: the three successor axioms hold.
  Define $+$ by four cases, writing $"succ"^k$ for $k$-fold iteration:
  $ x + y = cases(
      x + y & x in NN "and" y in NN,
      "succ"(y) & x in NN "and" y in ZZ,
      "succ"^y (x) & x in ZZ "and" y in NN,
      "succ"(y) & x in ZZ "and" y in ZZ) $
  where "$x + y$" in the first line is the ordinary sum. Then $x + 0 = x$ for
  every $x$: on the natural copy this is the ordinary law, and on the integer
  copy the third line with $y = 0$ gives $"succ"^0 (x) = x$. A check of the four
  cases shows $x + "succ"(y) = "succ"(x + y)$: for $x in ZZ$ and $y in NN$ both
  sides equal $"succ"^(y+1)(x)$, and in the other three cases both sides equal
  the same successor, because the second argument enters only through
  $"succ"(y)$. For multiplication, take the ordinary product on $NN$, set
  $0_NN dot y = 0_NN$ when $y in ZZ$, take $n dot y$ to be the integer product
  $n y in ZZ$ when $n >= 1$ lies in $NN$ and $y in ZZ$, set $x dot 0_NN = 0_NN$
  for $x in ZZ$, and set $x dot y = "succ"(x)$ when $x in ZZ$ and $y != 0_NN$.
  Then $x dot 0_NN = 0_NN$ by construction, and $x dot "succ"(y) = x dot y + x$
  holds in every case: for $n >= 1$ in $NN$ and $y in ZZ$ both sides equal
  $n y + n in ZZ$ (since $n y + n_NN = "succ"^n (n y) = n y + n$), for
  $x = 0_NN$ and $y in ZZ$ both sides equal $0_NN$, and in the remaining cases
  with $x in ZZ$ both sides equal $"succ"(x)$. Finally interpret $<=$ by the
  formula $exists z, (z + x = y)$, which is a definition rather than an extra
  piece of structure. In this model, for a nonstandard integer $z$, we have
  $z + 0 = z$ but $0 + z = "succ"(z) != z$, so $forall x, (0 + x = x)$ is
  false. The model is infinite, as it must be: the first three axioms forbid a
  finite universe, because an injective operation on a finite set is surjective,
  contradicting the existence of an element that is not a value of $"succ"$.
] <ch06-ex-q-model>

Returning to our opening question, the three systems calibrated in this chapter
occupy complementary positions. PRA verifies all primitive recursive
computations on syntax codes using quantifier-free induction; PA captures
first-order arithmetic induction at the cost of an infinite axiom schema; and
Robinson arithmetic Q discards induction entirely yet still proves every closed
numeral calculation and bounded-quantifier split.

#key-idea[Because Q has finitely many axioms, verifying that a theory $T$
extends or interprets Q requires checking only finitely many sentences; because
Q already computes numeral arithmetic and settles bounded quantifiers, Chapter 3
will show that Q represents every computable relation and function---making
G#("\u{00F6}")del's first incompleteness theorem apply to every consistent, computably
axiomatized extension of Q without any induction schema. Induction enters only
when proving the derivability conditions for the second incompleteness theorem.]
